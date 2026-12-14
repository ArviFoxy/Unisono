/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightEpoch

/-!
# Deterministic Held Non-Eviction, LQR Resume-Ball Preservation & Pathwise Mute/Discontinuity Bounds (`UnifiedTightMutes`)

Bridges `UnifiedTightEpoch` to unconditional full-prior moment and mute/discontinuity probability
bounds (`UnifiedTightLevelProb`), 100% parametric in `dep`, `lookahead`, all 6 weights `c : Weights`,
and all knobs `knobs : TightKnobs ℝ`:

1. **Section 1 (`HeldNonEviction`):**
   - Block-aligned separation invariant `AlignedSepHeld cb held` for `coalesceInterval` / `addHeldFrames`.
   - Exact deterministic non-eviction (`tightHeldInv_run` & `tightHeld_mem_of_stHeld`):
     every frame `q ∈ st.held h` satisfying `handedNext ≤ q / capBlock + 2 * tp.cacheCap` is
     guaranteed held in `stH.held` (`frameHeld = true`).
   - Joint `candPlayableK` & `playable` sufficiency from held capture blocks.
2. **Section 2 (`PlaySampleBallAndAlgebra`):**
   - `playSampleStep_resume_ball`: proves the LQR tracking ball `|x - f(k)| ≤ R_B` is **permanently
     self-preserving across arbitrary mute gaps `k > kLast + 1`** (`gap ≥ 2`, `0 < u ≤ 1/2`), so
     network outages, packet drops, Cox pauses, and xruns NEVER break the tracking ball or cause
     wait-for-target mutes on resume!
   - `empProb_le_linear_split`: 3-line deterministic ratio inequality bounding empirical miss
     probability `B / N ≤ (1 / α) * (B / N_comp) + (1 / (1 - α)) * (U / N_comp)` for any `α ∈ (0, 1)`.
   - `chooseLevelsHyst_sync_le_of_max`: `pEmp`-free, `pPred`-free `L_max` cancellation proving
     `c.sync * ∑ (e.lv r - L_bar)^2 ≤ ∑ (c.lat * (L_max - e.lv r) + c.trk * ((L_max - tgt)^2 - (e.lv r - tgt)^2)) + jumpThresh`
     identically for all `c.sync ≥ 0`.
3. **Section 3 (`AlgPlayedAndMutePathwise`):**
   - `unifiedTightSolution_exists_asked_step` & `unifiedTightSolution_exists_handed_step` (from
     `unifiedTightSolution_nonZeno`).
   - Exact per-sample `stepAsked` tracking invariant (`TightLastPlayedInv`, `tightLastPlayedInv_run`)
     linking `assocGet stH.lastPlayed r none`, `playSampleStep`, and `CodedSolution.plays`.
   - Pathwise discontinuity and mute-count bounds (`sum_discontinuityAt_and_muted_of_ball`) splitting
     every horizon `K` into `BadSample`, `BallBreak`, and bounded wait-for-target recoveries.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (fecGroup codedSendOf playAt playAt_mem
  exists_asked_step_of_plays asked_step_eq asked_step_lt askedNext_monotone
  askedNext_succ askedNext_succ_of_asked states_succ_cases step_eq_cases)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_out_sub_bounds
  unifiedWorld_capture_sub_bounds)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Block-Aligned Held Intervals & Deterministic Non-Eviction -/

section HeldNonEviction

/-- Block-aligned strictly-separated interval list invariant: every `(a, b) ∈ l` has `cb ∣ a`,
`cb ∣ b`, `a < b`, and consecutive intervals `(a_i, b_i), (a_{i+1}, b_{i+1})` are separated by at
least one missing block (`b_i + cb ≤ a_{i+1}`). -/
def AlignedSepHeld (cb : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (a, b) :: rest =>
      cb ∣ a ∧ cb ∣ b ∧ a < b
        ∧ (∀ p ∈ rest, b + cb ≤ p.1)
        ∧ AlignedSepHeld cb rest

/-- Every interval in an `AlignedSepHeld cb` list has `cb ∣ p.1`, `cb ∣ p.2`, `p.1 < p.2`. -/
theorem AlignedSepHeld.mem_props {cb : ℕ} {l : List (ℕ × ℕ)} (h : AlignedSepHeld cb l) :
    ∀ p ∈ l, cb ∣ p.1 ∧ cb ∣ p.2 ∧ p.1 < p.2 := by
  induction l with
  | nil => intro p hp; cases hp
  | cons iv rest ih =>
      rcases iv with ⟨a, b⟩
      obtain ⟨ha, hb, hab, _, hrest⟩ := h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact ⟨ha, hb, hab⟩
      · exact ih hrest p htl

/-- Suffix of an `AlignedSepHeld` list is `AlignedSepHeld`. -/
theorem AlignedSepHeld.drop {cb : ℕ} : ∀ {l : List (ℕ × ℕ)},
    AlignedSepHeld cb l → ∀ k : ℕ, AlignedSepHeld cb (l.drop k)
  | [], _, _ => by simp [AlignedSepHeld]
  | _ :: _, h, 0 => h
  | (_, _) :: rest, h, k + 1 => AlignedSepHeld.drop h.2.2.2.2 k

/-- Every element in `coalesceInterval lo hi l` satisfies any upper bound `p.2 ≤ hiMax` satisfied
by `hi` and all elements of `l`. -/
theorem coalesceInterval_ub {lo hi hiMax : ℕ} (hhi : hi ≤ hiMax) :
    ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, p.2 ≤ hiMax) →
      ∀ p ∈ coalesceInterval lo hi l, p.2 ≤ hiMax := by
  intro l
  induction l generalizing lo hi with
  | nil =>
      intro _ p hp
      simp only [coalesceInterval, List.mem_singleton] at hp
      subst hp; exact hhi
  | cons iv rest ih =>
      rcases iv with ⟨a, b⟩
      intro hall p hp
      have hab := hall (a, b) List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.2 ≤ hiMax := fun q hq => hall q (List.mem_cons_of_mem _ hq)
      unfold coalesceInterval at hp
      split_ifs at hp with h1 h2
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact hhi
        · exact hall p htl
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact hab
        · exact ih hhi hrest p htl
      · exact ih (max_le hhi hab) hrest p hp

/-- Every element in `coalesceInterval lo hi l` satisfies any lower bound `loMin ≤ p.1` satisfied
by `lo` and all elements of `l`. -/
theorem coalesceInterval_lb {lo hi loMin : ℕ} (hlo : loMin ≤ lo) :
    ∀ {l : List (ℕ × ℕ)}, (∀ p ∈ l, loMin ≤ p.1) →
      ∀ p ∈ coalesceInterval lo hi l, loMin ≤ p.1 := by
  intro l
  induction l generalizing lo hi with
  | nil =>
      intro _ p hp
      simp only [coalesceInterval, List.mem_singleton] at hp
      subst hp; exact hlo
  | cons iv rest ih =>
      rcases iv with ⟨a, b⟩
      intro hall p hp
      have hab := hall (a, b) List.mem_cons_self
      have hrest : ∀ q ∈ rest, loMin ≤ q.1 := fun q hq => hall q (List.mem_cons_of_mem _ hq)
      unfold coalesceInterval at hp
      split_ifs at hp with h1 h2
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact hlo
        · exact hall p htl
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact hab
        · exact ih hlo hrest p htl
      · exact ih (le_min hlo hab) hrest p hp

/-- `coalesceInterval` preserves `AlignedSepHeld cb` whenever `[lo, hi)` is block-aligned (`cb ∣ lo`,
`cb ∣ hi`, `lo < hi`) and `0 < cb`. -/
theorem coalesceInterval_alignedSep {cb : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, AlignedSepHeld cb l →
      ∀ {lo hi : ℕ}, cb ∣ lo → cb ∣ hi → lo < hi →
        AlignedSepHeld cb (coalesceInterval lo hi l) := by
  intro l hl
  induction l with
  | nil =>
      intro lo hi hlo hhi hlt
      exact ⟨hlo, hhi, hlt, (fun _ h => by cases h), trivial⟩
  | cons iv rest ih =>
      rcases iv with ⟨a, b⟩
      obtain ⟨ha, hb, hab, hsep, hrest⟩ := hl
      intro lo hi hlo hhi hlt
      unfold coalesceInterval
      split_ifs with h1 h2
      · have hgap : hi + cb ≤ a := by
          obtain ⟨k1, rfl⟩ := hhi; obtain ⟨k2, rfl⟩ := ha
          have hk : k1 < k2 := by nlinarith
          nlinarith
        refine ⟨hlo, hhi, hlt, fun p hp => ?_, ha, hb, hab, hsep, hrest⟩
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hgap
        · have := hsep p htl; omega
      · have hgap : b + cb ≤ lo := by
          obtain ⟨k1, rfl⟩ := hb; obtain ⟨k2, rfl⟩ := hlo
          have hk : k1 < k2 := by nlinarith
          nlinarith
        exact ⟨ha, hb, hab, fun p hp => coalesceInterval_lb hgap hsep p hp, ih hrest hlo hhi hlt⟩
      · have hlo' : cb ∣ min lo a := by
          rcases le_total lo a with h | h
          · rw [min_eq_left h]; exact hlo
          · rw [min_eq_right h]; exact ha
        have hhi' : cb ∣ max hi b := by
          rcases le_total hi b with h | h
          · rw [max_eq_right h]; exact hb
          · rw [max_eq_left h]; exact hhi
        have hlt' : min lo a < max hi b :=
          lt_of_le_of_lt (min_le_left lo a) (lt_of_lt_of_le hlt (le_max_left hi b))
        exact ih hrest hlo' hhi' hlt'

/-- Indexing bound on an `AlignedSepHeld cb` list: every later interval `j ≥ i` satisfies
`l[i].2 + 2 * (j - i) * cb ≤ l[j].2` (at least one gap block + one held block per step!). -/
theorem AlignedSepHeld.end_growth {cb : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, AlignedSepHeld cb l →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j →
        l[i].2 + 2 * (j - i) * cb ≤ l[j].2 := by
  intro l
  induction l with
  | nil => intro _ i _ hi; cases hi
  | cons iv rest ih =>
      rcases iv with ⟨a, b⟩
      intro hl i j hi hj hij
      obtain ⟨_, _, _, hsep, hrest⟩ := hl
      rcases i with _ | i'
      · rcases j with _ | j'
        · simp
        · have hj' : j' < rest.length := by simpa using hj
          have hstep0 : b + 2 * cb ≤ rest[0].2 := by
            have hmem : rest[0] ∈ rest := List.getElem_mem (by omega)
            have h1 := hsep rest[0] hmem
            obtain ⟨hd1, hd2, hlt12⟩ := hrest.mem_props rest[0] hmem
            obtain ⟨k1, hk1⟩ := hd1; obtain ⟨k2, hk2⟩ := hd2
            have hk : k1 + 1 ≤ k2 := by nlinarith
            have hwidth : rest[0].1 + cb ≤ rest[0].2 := by nlinarith
            omega
          have htail := ih hrest (by omega : 0 < rest.length) hj' (Nat.zero_le j')
          simp only [Nat.sub_zero, List.getElem_cons_zero, List.getElem_cons_succ] at htail ⊢
          have hmul : 2 * (j' + 1) * cb = 2 * cb + 2 * j' * cb := by ring
          omega
      · rcases j with _ | j'
        · omega
        · have hi' : i' < rest.length := by simpa using hi
          have hj' : j' < rest.length := by simpa using hj
          have hsub : j' + 1 - (i' + 1) = j' - i' := by omega
          simpa [hsub] using ih hrest hi' hj' (by omega)

/-- **Deterministic non-eviction under `List.drop` (`alignedSepHeld_drop_pres`):**
if `l` satisfies `AlignedSepHeld cb l`, every interval in `l` ends at `≤ bMax * cb`, and
`frameHeld l q = true` with `bMax ≤ q / cb + 2 * cap`, then dropping to the latest `cap`
intervals (`l.drop (l.length - cap)`) NEVER evicts `q`! -/
theorem alignedSepHeld_drop_pres {cb bMax cap q : ℕ} {l : List (ℕ × ℕ)}
    (hal : AlignedSepHeld cb l) (hub : ∀ p ∈ l, p.2 ≤ bMax * cb)
    (hfh : frameHeld l q = true) (hgap : bMax ≤ q / cb + 2 * cap) :
    frameHeld (l.drop (l.length - cap)) q = true := by
  unfold frameHeld at hfh ⊢
  rw [List.any_eq_true] at hfh ⊢
  obtain ⟨p, hp_mem, hp_q⟩ := hfh
  obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hp_mem
  have hle_drop : l.length - cap ≤ j := by
    by_contra hlt
    push Not at hlt
    have hq_bounds : l[j].1 ≤ q ∧ q < l[j].2 := of_decide_eq_true hp_q
    obtain ⟨_, hd2, _⟩ := hal.mem_props l[j] (List.getElem_mem hj_lt)
    have hq_ge : (q / cb) * cb ≤ q := Nat.div_mul_le_self q cb
    have hlj_ge : (q / cb + 1) * cb ≤ l[j].2 := by
      obtain ⟨k, hk⟩ := hd2
      have hk_gt : q / cb < k := by nlinarith
      nlinarith
    have hlast_lt : l.length - 1 < l.length := by omega
    have hgrow := hal.end_growth hj_lt hlast_lt (by omega)
    have hlast_ub := hub l[l.length - 1] (List.getElem_mem hlast_lt)
    have hk_ge : cap ≤ l.length - 1 - j := by omega
    nlinarith
  refine ⟨l[j], ?_, hp_q⟩
  have hidx : j - (l.length - cap) < (l.drop (l.length - cap)).length := by
    rw [List.length_drop]; omega
  have hget : (l.drop (l.length - cap))[j - (l.length - cap)] = l[j] := by
    rw [List.getElem_drop]; congr 1; omega
  rw [← hget]
  exact List.getElem_mem hidx

private theorem blockEnd_bounds {cb : ℕ} (hcb : 0 < cb) (q : ℕ) :
    q / cb * cb ≤ q ∧ q < (q / cb + 1) * cb := by
  exact ⟨Nat.div_mul_le_self q cb, (Nat.div_lt_iff_lt_mul hcb).mp (Nat.lt_succ_self _)⟩

/-- For a union of whole blocks, the last frame determines membership.
This also accounts for reordering or repetition of the observation. -/
private theorem blockEnd_mem_iff {cb : ℕ} (hcb : 0 < cb) {frames : List ℕ}
    (hall : ∀ q ∈ frames, ∀ x, q / cb * cb ≤ x → x < (q / cb + 1) * cb → x ∈ frames)
    (q : ℕ) : (q / cb + 1) * cb - 1 ∈ frames ↔ q ∈ frames := by
  obtain ⟨hl, hu⟩ := blockEnd_bounds hcb q
  have he : ((q / cb + 1) * cb - 1) / cb = q / cb :=
    le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hcb).mpr (by rw [Nat.succ_eq_add_one]; omega)))
      ((Nat.le_div_iff_mul_le hcb).mpr (by omega))
  constructor
  · intro h
    apply hall _ h q <;> rw [he] <;> assumption
  · exact fun h => hall q h _ (by omega) (by omega)

/-- Coalescing preserves holes. Prior to eviction an index is present exactly
when it was already held or its block end was in this observation. -/
private theorem mergeHeldBlocks_spec {cb M : ℕ} (hcb : 0 < cb)
    {held : List (ℕ × ℕ)} {frames : List ℕ} (hal : AlignedSepHeld cb held)
    (hub : ∀ iv ∈ held, iv.2 ≤ M) (hfr : ∀ q ∈ frames, q < M) :
    AlignedSepHeld cb (mergeHeldBlocks cb held frames) ∧
    (∀ iv ∈ mergeHeldBlocks cb held frames, iv.2 ≤ M) ∧
    ∀ q, frameHeld (mergeHeldBlocks cb held frames) q = true ↔
      frameHeld held q = true ∨ (q / cb + 1) * cb - 1 ∈ frames := by
  unfold mergeHeldBlocks
  induction frames generalizing held with
  | nil => exact ⟨hal, hub, fun _ => by simp⟩
  | cons f fs ih =>
      have htail : ∀ q ∈ fs, q < M := fun q h => hfr q (List.mem_cons_of_mem _ h)
      rw [List.foldl_cons]
      split
      next h =>
        have hd : cb ∣ f + 1 := Nat.dvd_of_mod_eq_zero (by simpa using h)
        have hlo : cb ∣ f + 1 - cb := Nat.dvd_sub hd (dvd_refl _)
        obtain ⟨ha, hb, hm⟩ := ih (coalesceInterval_alignedSep hal hlo hd (by omega))
          (coalesceInterval_ub (hfr f List.mem_cons_self) hub) htail
        refine ⟨ha, hb, fun q => ?_⟩
        rw [hm, frameHeld_coalesceInterval, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
        obtain ⟨hl, hu⟩ := blockEnd_bounds hcb q
        have iff_end : (f + 1 - cb ≤ q ∧ q < f + 1) ↔ (q / cb + 1) * cb - 1 = f := by
          constructor
          · intro hq
            obtain ⟨k, hk⟩ := hd
            have hk0 : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk
            have he : q / cb + 1 = k := by
              have h1 : q / cb < k := (Nat.div_lt_iff_lt_mul hcb).mpr (by rw [mul_comm, ← hk]; omega)
              have h2 : k - 1 ≤ q / cb := (Nat.le_div_iff_mul_le hcb).mpr (by
                rw [Nat.sub_mul, one_mul, mul_comm k, ← hk]; omega)
              omega
            rw [he, mul_comm, ← hk]; omega
          · intro he
            rw [add_mul, one_mul] at he hu
            omega
        rw [iff_end]
        tauto
      next h =>
        obtain ⟨ha, hb, hm⟩ := ih hal hub htail
        refine ⟨ha, hb, fun q => ?_⟩
        have hne : (q / cb + 1) * cb - 1 ≠ f := by
          intro he
          have hu := (blockEnd_bounds hcb q).2
          have eq : f + 1 = (q / cb + 1) * cb := by omega
          exact h (by simp [eq])
        rw [hm, List.mem_cons, or_iff_right hne]

/-- If a list `frames : List ℕ` is a union of whole `cb`-blocks (every `q ∈ frames` belongs to
some `[b * cb, (b + 1) * cb)` completely contained in `frames`, with `b < bMax`), then
`addHeldFrames cb cap held frames` preserves `AlignedSepHeld cb`, preserves `p.2 ≤ bMax * cb`, and
keeps every `q` (either already in `held` or newly in `frames`) whenever `bMax ≤ q / cb + 2 * cap`! -/
theorem addHeldFrames_blockUnion_pres {cb bMax cap : ℕ} (hcb : 0 < cb)
    {held : List (ℕ × ℕ)} {frames : List ℕ}
    (hal : AlignedSepHeld cb held) (hub : ∀ p ∈ held, p.2 ≤ bMax * cb)
    (hblks : ∀ q ∈ frames,
      q / cb < bMax ∧ ∀ x, (q / cb) * cb ≤ x → x < (q / cb + 1) * cb → x ∈ frames) :
    AlignedSepHeld cb (addHeldFrames cb cap held frames)
      ∧ (∀ p ∈ addHeldFrames cb cap held frames, p.2 ≤ bMax * cb)
      ∧ (∀ q, frameHeld (addHeldFrames cb cap held frames) q = true →
          frameHeld held q = true ∨ q ∈ frames)
      ∧ ∀ q, (frameHeld held q = true ∨ q ∈ frames) → bMax ≤ q / cb + 2 * cap →
          frameHeld (addHeldFrames cb cap held frames) q = true := by
  cases frames with
  | nil => exact ⟨hal, hub, fun _ h => Or.inl h, fun _ hq _ => by simpa [addHeldFrames] using hq⟩
  | cons f fs =>
      have hfr : ∀ q ∈ f :: fs, q < bMax * cb :=
        fun q h => (Nat.div_lt_iff_lt_mul hcb).mp (hblks q h).1
      obtain ⟨ha, hb, hm⟩ := mergeHeldBlocks_spec hcb hal hub hfr
      unfold addHeldFrames
      have hexact (q : ℕ) : frameHeld (mergeHeldBlocks cb held (f :: fs)) q = true ↔
          frameHeld held q = true ∨ q ∈ f :: fs := by
        rw [hm, blockEnd_mem_iff hcb (fun x hx => (hblks x hx).2)]
      refine ⟨ha.drop _, fun p hp => hb p (List.mem_of_mem_drop hp), ?_,
        fun q hq hgap => alignedSepHeld_drop_pres ha hb ((hexact q).mpr hq) hgap⟩
      intro q hq
      apply (hexact q).mp
      unfold frameHeld at hq ⊢
      rw [List.any_eq_true] at hq ⊢
      obtain ⟨iv, hiv, hq⟩ := hq
      exact ⟨iv, List.mem_of_mem_drop hiv, hq⟩

open scoped Classical
variable [DecidableEq H]

/-- Inductive invariant proving block-aligned held intervals and deterministic non-eviction at
every run step `n` for every host `h`! -/
structure TightHeldInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  inFlight_fec_aligned : ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states
      (unifiedWorld dep p) la n).inFlight,
    ∀ g i, m.contents.2 = .fec g i →
      ∃ grpId, g = fecGroup (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
        (AlgConfig.ofDeployment dep).capBlock grpId
  held_aligned : ∀ h : H,
    AlignedSepHeld (AlgConfig.ofDeployment dep).capBlock
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).held
  held_ub : ∀ h : H, ∀ iv ∈ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).held,
    iv.2 ≤ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
      * (AlgConfig.ofDeployment dep).capBlock
  held_sound : ∀ h : H, ∀ q : ℕ,
    frameHeld (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).held q = true →
    q ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).held h
  held_nonEvict : ∀ h : H, ∀ q : ℕ,
    q ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).held h →
    ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
      ≤ q / (AlgConfig.ofDeployment dep).capBlock
        + 2 * (tightParamsOfDeployment dep lookahead c knobs).cacheCap →
    frameHeld (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).held q = true

private theorem inFlight_fec_aligned_handle (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (h : H) (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv0 : st0.views = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).views)
    (hold_aligned : ∀ m ∈ st0.inFlight, ∀ g i, m.contents.2 = .fec g i →
      ∃ grpId, g = fecGroup (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
        (AlgConfig.ofDeployment dep).capBlock grpId) :
    ∀ m ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) (unifiedWorld dep p) la h t obs).inFlight,
      ∀ g i, m.contents.2 = .fec g i →
        ∃ grpId, g = fecGroup (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
          (AlgConfig.ofDeployment dep).capBlock grpId := by
  intro m hm g i hgi
  rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs (unifiedWorld dep p) la n
      h t obs st0 hv0 hm with hold | ⟨dst, msg, sym?, _, _, _, _, hm2⟩
  · exact hold_aligned m hold g i hgi
  · rw [hm2] at hgi
    cases sym? with
    | none => simp [codedSendOf, CodedSend.authorize] at hgi
    | some gi =>
        simp only [codedSendOf, CodedSend.authorize] at hgi
        by_cases hsub : (fecGroup (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
            (AlgConfig.ofDeployment dep).capBlock gi.1).needs gi.2 ⊆ st0.held h ∪ obs.frames
        · rw [ite_eq_left hsub] at hgi
          injection hgi with hg _
          exact ⟨gi.1, hg.symm⟩
        · rw [ite_eq_right hsub] at hgi; cases hgi
          -- (already impossible since `.raw ∅ ≠ .fec g i`)

private theorem stepReceived_held_eq (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (o : H) (msg : AlgMsg H R ℝ)
    (br : List ℕ) (stamp : ℝ) :
    (stepHost cfg tp h st ⟨now, .received o msg br stamp⟩).1.held
      = addHeldFrames cfg.capBlock tp.cacheCap st.held br := by
  unfold stepHost; dsimp only; unfold stepReceived; dsimp only
  cases msg with
  | ping _ => dsimp only; split_ifs <;> rfl
  | pong _ _ _ =>
      dsimp only
      generalize updatePeerSync tp.knobs tp.syncSlopeCap now _ _ _ stamp (assocGet st.peerSync o PeerSyncState.empty) = up
      rcases up with ⟨ps1, est?⟩
      by_cases hs : h = cfg.sender
      · simp only [hs, ↓reduceIte]; cases est? <;> rfl
      · simp only [hs, ↓reduceIte]; split_ifs <;> rfl
  | sync _ => dsimp only; split_ifs <;> rfl
  | audio _ _ _ _ _ _ =>
      dsimp only; split_ifs
      · rfl
      · unfold receiveAudio; dsimp only; rfl
  | feedback _ _ _ =>
      dsimp only; split_ifs
      · unfold receiveFeedback; rfl
      · rfl

/-- **Deterministic held non-eviction invariant (`tightHeldInv_run`):** holds at EVERY run step `n`
for EVERY outcome `p : UnifiedSpace H R`! -/
theorem tightHeldInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) :
    ∀ n : ℕ, TightHeldInv dep lookahead c knobs p la n := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  have hcb_pos : 0 < cfg.capBlock := by rw [capBlock_eq dep]; exact dep.devBlockSize_pos none
  intro n
  induction n with
  | zero =>
      have hst0 : ∀ h, tightHostStateAt dep lookahead c knobs w la h 0 = AlgState.init knobs.latGrid :=
        fun h => by
          simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]; rfl
      exact
        { inFlight_fec_aligned := fun _ hm => by cases hm
          held_aligned := fun h => by rw [hst0]; trivial
          held_ub := fun h _ hm => by rw [hst0] at hm; cases hm
          held_sound := fun h _ hq => by rw [hst0] at hq; cases hq
          held_nonEvict := fun h _ hq => by cases hq }
  | succ n ih =>
      set st := σ.states w la n
      have hinvE := tightEpochInv_run dep lookahead c hk p la hR n
      cases he : earliest (st.toState.key w) st.toState.due with
      | none =>
          have hsame : σ.states w la (n + 1) = st := by
            change st.step σ w la = st; unfold CodedState.step; rw [he]
          have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
              = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
            unfold tightHostStateAt; rw [hsame]
          dsimp only [σ, w, st] at hsame hv
          exact
            { inFlight_fec_aligned := by rw [hsame]; exact ih.inFlight_fec_aligned
              held_aligned := fun h => by rw [hv h]; exact ih.held_aligned h
              held_ub := fun h => by rw [hv h, hsame]; exact ih.held_ub h
              held_sound := fun h => by rw [hv h, hsame]; exact ih.held_sound h
              held_nonEvict := fun h => by rw [hv h, hsame]; exact ih.held_nonEvict h }
      | some ev =>
          cases ev with
          | handed b =>
              have hbn : st.handedNext = b := by
                have hmem := (earliest_spec _ _ _ he).1
                simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
                rcases hmem with ((h1 | ⟨_, _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
                · cases h1; rfl
                · cases h2
                · cases h3
                · cases h4
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .handed ((w.source.brings b).map fun m => (m, w.target m)) (w.source.reported b)
              have hstep : σ.states w la (n + 1)
                  = { st.handle σ w la dep.sender (w.source.handed b) obs with handedNext := b + 1 } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              have hhc1 : (σ.states w la (n + 1)).handedNext = b + 1 := by rw [hstep]
              have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
                  = if h' = dep.sender then
                      (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                        ⟨(w.clock dep.sender).read (w.source.handed b), toAlgObs obs⟩).1
                    else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
                unfold tightHostStateAt; rw [hstep]
                exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h'
                  (w.source.handed b) obs st rfl
              have hheld_next : ∀ h', (σ.states w la (n + 1)).held h'
                  = if h' = dep.sender then st.held dep.sender ∪ obs.frames else st.held h' := fun h' => by
                rw [hstep]; dsimp only [CodedState.handle]
                rw [sendAll_held_eq]; dsimp only [CodedState.observe]
                by_cases hEq : h' = dep.sender
                · subst hEq; simp
                · simp [hEq]
              have hbr_blks : ∀ q ∈ ((w.source.brings b).map fun m => (m, w.target m)).map Prod.fst,
                  q / cfg.capBlock < b + 1 ∧ ∀ x, (q / cfg.capBlock) * cfg.capBlock ≤ x →
                    x < (q / cfg.capBlock + 1) * cfg.capBlock →
                    x ∈ ((w.source.brings b).map fun m => (m, w.target m)).map Prod.fst := by
                rw [List.map_map]; simp only [Function.comp_def, List.map_id']
                intro q hq
                unfold CaptureDevice.brings CaptureDevice.block at hq ⊢
                by_cases hkp : w.source.kept b = true
                · simp only [hkp, ↓reduceIte, List.mem_range'_1] at hq ⊢
                  have hf1 : w.source.first b = b * cfg.capBlock := by rw [capBlock_eq dep]; rfl
                  have hf2 : w.source.first (b + 1) = (b + 1) * cfg.capBlock := by rw [capBlock_eq dep]; rfl
                  rw [hf1, hf2] at hq ⊢
                  have hqb : q / cfg.capBlock = b := by
                    have h1 : b * cfg.capBlock ≤ q := hq.1
                    have h2 : q < (b + 1) * cfg.capBlock := by
                      have : b * cfg.capBlock ≤ (b + 1) * cfg.capBlock := Nat.mul_le_mul_right _ (Nat.le_succ b)
                      omega
                    exact le_antisymm
                      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hcb_pos).mpr h2))
                      ((Nat.le_div_iff_mul_le hcb_pos).mpr h1)
                  rw [hqb]
                  refine ⟨Nat.lt_succ_self b, fun x hx1 hx2 => ?_⟩
                  have hle : b * cfg.capBlock ≤ (b + 1) * cfg.capBlock := Nat.mul_le_mul_right _ (Nat.le_succ b)
                  omega
                · simp [hkp] at hq
              have hadd_s := addHeldFrames_blockUnion_pres (bMax := b + 1) (cap := tp.cacheCap)
                hcb_pos (ih.held_aligned dep.sender)
                (fun iv hiv => (ih.held_ub dep.sender iv hiv).trans
                  (by rw [hbn]; exact Nat.mul_le_mul_right _ (Nat.le_succ b)))
                hbr_blks
              dsimp only [σ, w, st] at hhc1 hv hheld_next
              refine
                { inFlight_fec_aligned := fun m hm => by
                    rw [hstep] at hm
                    exact inFlight_fec_aligned_handle dep lookahead c knobs p la n dep.sender
                      (w.source.handed b) obs st rfl ih.inFlight_fec_aligned m hm
                  held_aligned := fun h' => by
                    rw [hv h']
                    by_cases hEq : h' = dep.sender
                    · subst hEq; rw [ite_eq_left rfl]; exact hadd_s.1
                    · rw [ite_eq_right hEq]; exact ih.held_aligned h'
                  held_ub := fun h' iv hiv => by
                    rw [hhc1]; rw [hv h'] at hiv
                    by_cases hEq : h' = dep.sender
                    · subst hEq; rw [ite_eq_left rfl] at hiv; exact hadd_s.2.1 iv hiv
                    · rw [ite_eq_right hEq] at hiv
                      exact (ih.held_ub h' iv hiv).trans
                        (by rw [hbn]; exact Nat.mul_le_mul_right _ (Nat.le_succ b))
                  held_sound := fun h' q hq => by
                    rw [hv h'] at hq
                    rw [hheld_next h']
                    by_cases hEq : h' = dep.sender
                    · subst hEq; rw [ite_eq_left rfl] at hq ⊢
                      apply Finset.mem_union.mpr
                      rcases hadd_s.2.2.1 q hq with hold | hnew
                      · exact Or.inl (ih.held_sound dep.sender q hold)
                      · exact Or.inr (List.mem_toFinset.mpr hnew)
                    · rw [ite_eq_right hEq] at hq ⊢
                      exact ih.held_sound h' q hq
                  held_nonEvict := fun h' q hq hgap => by
                    rw [hhc1] at hgap; rw [hheld_next h'] at hq; rw [hv h']
                    by_cases hEq : h' = dep.sender
                    · subst hEq; rw [ite_eq_left rfl] at hq ⊢
                      refine hadd_s.2.2.2 q ?_ hgap
                      rcases Finset.mem_union.mp hq with hold | hnew
                      · exact Or.inl (ih.held_nonEvict dep.sender q hold (by rw [hbn]; omega))
                      · refine Or.inr ?_
                        dsimp only [obs, Observation.frames] at hnew
                        rw [List.mem_toFinset, List.mem_map] at hnew
                        obtain ⟨⟨q', _⟩, hmem', rfl⟩ := hnew
                        exact List.mem_map.mpr ⟨(q', _), hmem', rfl⟩
                    · rw [ite_eq_right hEq] at hq ⊢
                      exact ih.held_nonEvict h' q hq (by rw [hbn]; omega) }
          | asked r b =>
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
              have hstep : σ.states w la (n + 1)
                  = { st.handle σ w la (dep.host r) ((w.speaker r).asked b) obs with
                      askedNext := Function.update st.askedNext r (b + 1) } := by
                change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
              have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
                rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
              have hheld_eq : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
                rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_held_eq]
                dsimp only [CodedState.observe, obs, Observation.frames]
                by_cases hEq : h' = dep.host r <;> simp [hEq]
              have hstH_held : ∀ h',
                  (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).held
                    = (tightHostStateAt dep lookahead c knobs w la h' n).held := fun h' => by
                unfold tightHostStateAt; rw [hstep]
                rw [tightHostStateAt_handle_eq dep lookahead c knobs w la n (dep.host r) h'
                  ((w.speaker r).asked b) obs st rfl]
                by_cases hEq : h' = dep.host r
                · subst hEq; rw [ite_eq_left rfl]; rfl
                · rw [ite_eq_right hEq]; rfl
              dsimp only [σ, w, st] at hhc hheld_eq hstH_held
              exact
                { inFlight_fec_aligned := fun m hm => by
                    rw [hstep] at hm
                    exact inFlight_fec_aligned_handle dep lookahead c knobs p la n (dep.host r)
                      ((w.speaker r).asked b) obs st rfl ih.inFlight_fec_aligned m hm
                  held_aligned := fun h' => by rw [hstH_held h']; exact ih.held_aligned h'
                  held_ub := fun h' => by rw [hstH_held h', hhc]; exact ih.held_ub h'
                  held_sound := fun h' => by rw [hstH_held h', hheld_eq h']; exact ih.held_sound h'
                  held_nonEvict := fun h' => by
                    rw [hstH_held h', hheld_eq h', hhc]; exact ih.held_nonEvict h' }
          | timer idx =>
              cases hget : st.timers[idx]? with
              | none =>
                  have hsame : σ.states w la (n + 1) = st := by
                    change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hget]
                  have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hsame]
                  dsimp only [σ, w, st] at hsame hv
                  exact
                    { inFlight_fec_aligned := by rw [hsame]; exact ih.inFlight_fec_aligned
                      held_aligned := fun h => by rw [hv h]; exact ih.held_aligned h
                      held_ub := fun h => by rw [hv h, hsame]; exact ih.held_ub h
                      held_sound := fun h => by rw [hv h, hsame]; exact ih.held_sound h
                      held_nonEvict := fun h => by rw [hv h, hsame]; exact ih.held_nonEvict h }
              | some tm =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
                  have hstep : σ.states w la (n + 1) = st0.handle σ w la tm.host tm.time .timer := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
                  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
                    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
                  have hheld_eq : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
                    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_held_eq]
                    dsimp only [CodedState.observe, Observation.frames]
                    by_cases hEq : h' = tm.host <;> simp [hEq, st0]
                  have hstH_held : ∀ h',
                      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).held
                        = (tightHostStateAt dep lookahead c knobs w la h' n).held := fun h' => by
                    unfold tightHostStateAt; rw [hstep]
                    rw [tightHostStateAt_handle_eq dep lookahead c knobs w la n tm.host h' tm.time
                      .timer st0 rfl]
                    by_cases hEq : h' = tm.host
                    · subst hEq; rw [ite_eq_left rfl]; unfold stepHost stepTimer; dsimp only
                      split_ifs <;> rfl
                    · rw [ite_eq_right hEq]; rfl
                  dsimp only [σ, w, st] at hhc hheld_eq hstH_held
                  exact
                    { inFlight_fec_aligned := fun m hm => by
                        rw [hstep] at hm
                        exact inFlight_fec_aligned_handle dep lookahead c knobs p la n tm.host
                          tm.time .timer st0 rfl ih.inFlight_fec_aligned m hm
                      held_aligned := fun h' => by rw [hstH_held h']; exact ih.held_aligned h'
                      held_ub := fun h' => by rw [hstH_held h', hhc]; exact ih.held_ub h'
                      held_sound := fun h' => by rw [hstH_held h', hheld_eq h']; exact ih.held_sound h'
                      held_nonEvict := fun h' => by
                        rw [hstH_held h', hheld_eq h', hhc]; exact ih.held_nonEvict h' }
          | arrival idx =>
              cases hget : st.inFlight[idx]? with
              | none =>
                  have hsame : σ.states w la (n + 1) = st := by
                    change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hget]
                  have hv : ∀ h, tightHostStateAt dep lookahead c knobs w la h (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la h n := fun h => by
                    unfold tightHostStateAt; rw [hsame]
                  dsimp only [σ, w, st] at hsame hv
                  exact
                    { inFlight_fec_aligned := by rw [hsame]; exact ih.inFlight_fec_aligned
                      held_aligned := fun h => by rw [hv h]; exact ih.held_aligned h
                      held_ub := fun h => by rw [hv h, hsame]; exact ih.held_ub h
                      held_sound := fun h => by rw [hv h, hsame]; exact ih.held_sound h
                      held_nonEvict := fun h => by rw [hv h, hsame]; exact ih.held_nonEvict h }
              | some m0 =>
                  set h := m0.destination; set t_ev := m0.arrival
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                    .received m0.origin m0.contents (st.brought m0) ((w.clock h).read m0.reached)
                  set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
                  have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hget
                  have hm0_inv := hinvE.inFlight_inv m0 hm0_mem
                  have hstep : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
                    change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
                  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
                    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
                  have hheld_next : ∀ h', (σ.states w la (n + 1)).held h'
                      = if h' = h then st.held h ∪ st.brought m0 else st.held h' := fun h' => by
                    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_held_eq]
                    dsimp only [CodedState.observe, obs, Observation.frames]
                    by_cases hEq : h' = h <;> simp [hEq, st0]
                  have hstH_held : ∀ h',
                      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).held
                        = if h' = h then
                            addHeldFrames cfg.capBlock tp.cacheCap
                              (tightHostStateAt dep lookahead c knobs w la h n).held
                              ((st.brought m0).sort (· ≤ ·))
                          else (tightHostStateAt dep lookahead c knobs w la h' n).held := fun h' => by
                    unfold tightHostStateAt; rw [hstep]
                    rw [tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl]
                    by_cases hEq : h' = h
                    · subst hEq; rw [ite_eq_left rfl, ite_eq_left rfl]
                      exact stepReceived_held_eq cfg tp h _ _ _ _ _ _
                    · rw [ite_eq_right hEq, ite_eq_right hEq]; rfl
                  have hbr_blks : ∀ q ∈ (st.brought m0).sort (· ≤ ·),
                      q / cfg.capBlock < st.handedNext ∧ ∀ x, (q / cfg.capBlock) * cfg.capBlock ≤ x →
                        x < (q / cfg.capBlock + 1) * cfg.capBlock → x ∈ (st.brought m0).sort (· ≤ ·) := by
                    intro q hq
                    rw [Finset.mem_sort] at hq
                    unfold CodedState.brought at hq
                    cases hc2 : m0.contents.2 with
                    | raw F =>
                        rw [hc2] at hq
                        rw [hm0_inv.2.2.2.1 F hc2] at hq; cases hq
                    | fec g i =>
                        rw [hc2] at hq
                        obtain ⟨grpId, rfl⟩ := ih.inFlight_fec_aligned m0 hm0_mem g i hc2
                        set g0 := fecGroup (DerivedParams.fecKPos tp) cfg.capBlock grpId
                        have hq_lt : q < st.handedNext * cfg.capBlock := by
                          obtain ⟨j, hj, hqj⟩ := FecGroup.exists_needs_of_mem_recovered hq
                          by_cases hji : j = i
                          · subst hji
                            obtain ⟨_, _, _, _, _, _, _, _, _, hqall⟩ := hm0_inv.2.2.2.2 g0 j hc2
                            exact (hqall q hqj).1
                          · have hj_old : j ∈ st.symbols h g0 := by
                              rw [Finset.mem_insert] at hj; exact hj.resolve_left hji
                            exact (hinvE.symbols_inv h g0 j hj_old q hqj).1
                        have hq_div_lt : q / cfg.capBlock < st.handedNext :=
                          (Nat.div_lt_iff_lt_mul hcb_pos).mpr hq_lt
                        refine ⟨hq_div_lt, fun x hx1 hx2 => ?_⟩
                        rw [Finset.mem_sort]
                        unfold CodedState.brought; rw [hc2]; dsimp only at hq ⊢
                        -- `g0.recovered S` is a union of whole `cfg.capBlock`-blocks `Ico (j * cb) ((j+1) * cb)`!
                        unfold FecGroup.recovered at hq ⊢
                        by_cases hcard : (g0.k : ℕ) ≤ (insert i (st.symbols h g0)).card
                        · rw [ite_eq_left hcard] at hq ⊢
                          rw [FecGroup.frames, Finset.mem_biUnion] at hq ⊢
                          obtain ⟨j, _, hqj⟩ := hq
                          refine ⟨j, Finset.mem_univ j, ?_⟩
                          simp only [g0, fecGroup, Finset.mem_Ico] at hqj ⊢
                          have hqb : q / cfg.capBlock = grpId * (DerivedParams.fecKPos tp : ℕ) + j.val := by
                            exact le_antisymm
                              (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hcb_pos).mpr hqj.2))
                              ((Nat.le_div_iff_mul_le hcb_pos).mpr hqj.1)
                          rw [hqb] at hx1 hx2; exact ⟨hx1, hx2⟩
                        · rw [ite_eq_right hcard] at hq ⊢
                          rw [Finset.mem_biUnion] at hq ⊢
                          obtain ⟨j, hj, hqj⟩ := hq
                          refine ⟨j, hj, ?_⟩
                          have hj_lt : j < (g0.k : ℕ) := (Finset.mem_filter.mp hj).2
                          unfold FecGroup.needs at hqj ⊢
                          rw [dite_eq_left hj_lt] at hqj ⊢
                          simp only [g0, fecGroup, Finset.mem_Ico] at hqj ⊢
                          have hqb : q / cfg.capBlock = grpId * (DerivedParams.fecKPos tp : ℕ) + j := by
                            exact le_antisymm
                              (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hcb_pos).mpr hqj.2))
                              ((Nat.le_div_iff_mul_le hcb_pos).mpr hqj.1)
                          rw [hqb] at hx1 hx2; exact ⟨hx1, hx2⟩
                  have hadd_h := addHeldFrames_blockUnion_pres (bMax := st.handedNext) (cap := tp.cacheCap)
                    hcb_pos (ih.held_aligned h) (ih.held_ub h) hbr_blks
                  dsimp only [σ, w, st] at hhc hheld_next hstH_held
                  refine
                    { inFlight_fec_aligned := fun m hm => by
                        rw [hstep] at hm
                        exact inFlight_fec_aligned_handle dep lookahead c knobs p la n h t_ev obs
                          st0 rfl (fun m' hm' => ih.inFlight_fec_aligned m' (List.mem_of_mem_eraseIdx hm')) m hm
                      held_aligned := fun h' => by
                        rw [hstH_held h']
                        by_cases hEq : h' = h
                        · subst hEq; rw [ite_eq_left rfl]; exact hadd_h.1
                        · rw [ite_eq_right hEq]; exact ih.held_aligned h'
                      held_ub := fun h' iv hiv => by
                        rw [hhc]; rw [hstH_held h'] at hiv
                        by_cases hEq : h' = h
                        · subst hEq; rw [ite_eq_left rfl] at hiv; exact hadd_h.2.1 iv hiv
                        · rw [ite_eq_right hEq] at hiv; exact ih.held_ub h' iv hiv
                      held_sound := fun h' q hq => by
                        rw [hstH_held h'] at hq
                        rw [hheld_next h']
                        by_cases hEq : h' = h
                        · subst hEq; rw [ite_eq_left rfl] at hq ⊢
                          apply Finset.mem_union.mpr
                          rcases hadd_h.2.2.1 q hq with hold | hnew
                          · exact Or.inl (ih.held_sound h q hold)
                          · exact Or.inr ((Finset.mem_sort (· ≤ ·)).mp hnew)
                        · rw [ite_eq_right hEq] at hq ⊢
                          exact ih.held_sound h' q hq
                      held_nonEvict := fun h' q hq hgap => by
                        rw [hhc] at hgap; rw [hheld_next h'] at hq; rw [hstH_held h']
                        by_cases hEq : h' = h
                        · subst hEq; rw [ite_eq_left rfl] at hq ⊢
                          refine hadd_h.2.2.2 q ?_ hgap
                          rcases Finset.mem_union.mp hq with hold | hnew
                          · exact Or.inl (ih.held_nonEvict h q hold hgap)
                          · exact Or.inr (Finset.mem_sort (· ≤ ·) |>.mpr hnew)
                        · rw [ite_eq_right hEq] at hq ⊢
                          exact ih.held_nonEvict h' q hq hgap }

/-- Helper: `candPlayableLoop held base d = true` iff `∀ j ≤ d, frameHeld held (base + j) = true`. -/
theorem candPlayableLoop_eq_true_iff (held : List (ℕ × ℕ)) (base d : ℕ) :
    candPlayableLoop held base d = true ↔ ∀ j ≤ d, frameHeld held (base + j) = true := by
  induction d with
  | zero =>
      simp only [candPlayableLoop, Nat.le_zero, forall_eq, Nat.add_zero]
  | succ d ih =>
      simp only [candPlayableLoop, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact h1
        · exact h2 j (Nat.lt_succ_iff.mp hlt)
      · intro h
        exact ⟨h (d + 1) le_rfl, fun j hj => h j (Nat.le_succ_of_le hj)⟩

/-- On every run a positive controller check suffices for the transport's
strict lookahead test. Neither delivery nor cache retention is assumed. -/
theorem playable_of_candPlayableK_run (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (hR : 0 < R) (h : H) (n : ℕ) {x : ℝ}
    (hc : candPlayableK (max 1 (la : ℕ))
      (tightHostStateAt dep la c knobs (unifiedWorld dep p) la h n).held x = true) :
    playable la (((unifiedTightSolution dep la c knobs).states (unifiedWorld dep p) la n).held h)
      (some x) = some x := by
  have hla : 1 ≤ (la : ℕ) := la.pos
  rw [max_eq_right hla] at hc
  unfold candPlayableK at hc
  split at hc
  next => contradiction
  next hn =>
    have hx : 0 ≤ x := not_lt.mp (fun hlt => hn (decide_eq_true hlt))
    have hf : AlgScalar.floorNat x = ⌊x⌋₊ := rfl
    rw [hf] at hc
    unfold candWindow at hc
    rw [candPlayableLoop_eq_true_iff] at hc
    unfold playable
    simp only
    apply ite_eq_left
    refine ⟨hx, fun q hq => ?_⟩
    rw [abs_lt] at hq
    have hl : ⌊x⌋₊ < q + (la : ℕ) := by
      exact_mod_cast (show (⌊x⌋₊ : ℝ) < (q : ℝ) + (la : ℕ) by linarith [Nat.floor_le hx])
    let lo := ⌊x⌋₊ - ((la : ℕ) - 1)
    have he : lo + (q - lo) = q := by unfold lo; omega
    apply (tightHeldInv_run dep la c hk p la hR n).held_sound h q
    rw [← he]
    apply hc (q - lo)
    unfold lo
    split
    · have hu : q < ⌊x⌋₊ + (la : ℕ) + 1 := by
        exact_mod_cast (show (q : ℝ) < (⌊x⌋₊ : ℝ) + (la : ℕ) + 1 by
          linarith [Nat.lt_floor_add_one x])
      omega
    next hnf =>
      have hle : x ≤ (⌊x⌋₊ : ℝ) := not_lt.mp (fun hlt => hnf (decide_eq_true hlt))
      have hu : q < ⌊x⌋₊ + (la : ℕ) := by
        exact_mod_cast (show (q : ℝ) < (⌊x⌋₊ : ℝ) + (la : ℕ) by linarith)
      omega

/-- Every position proposed by the real-valued controller on a run passes
the transport's held-frame check. This does not imply that a callback was
on time or that the controller proposed any playback. -/
theorem stepAsked_proposed_playable (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (n : ℕ) (now : ℝ) (outs : List ℕ) (rep : ℝ) {k : ℕ} {x : ℝ}
    (hmem : (k, x) ∈ (stepAsked (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c knobs) (dep.host r)
      (tightHostStateAt dep la c knobs (unifiedWorld dep p) la (dep.host r) n)
      now r outs rep).plays) :
    playable la (((unifiedTightSolution dep la c knobs).states (unifiedWorld dep p) la n).held
      (dep.host r)) (some x) = some x := by
  obtain ⟨_, _, _, _, _, _, hg⟩ := stepAsked_mem_plays_guard _ _ _ _ _ _ _ _ hmem
  unfold stepAskedGuard at hg
  rw [Bool.and_eq_true] at hg
  exact playable_of_candPlayableK_run dep la c hk p (lt_of_le_of_lt
    (Nat.zero_le r.val) r.isLt) (dep.host r) n hg.1

/-- **Joint `candPlayableK` + `playable` sufficiency (`candPlayableK_and_playable_of_stHeld`):**
at any run step `n` and host `h`, if `0 ≤ x` and every frame `q` in `[⌊x⌋₊ - (la - 1), ⌊x⌋₊ + la]`
is in `(σ.states w la n).held h` with `handedNext ≤ q / capBlock + 2 * cacheCap`, then BOTH
`candPlayableK la stH.held x = true` AND `playable la (st.held h) (some x) = some x`! -/
theorem candPlayableK_and_playable_of_stHeld (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) (h : H) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hwin : ∀ q : ℕ, ⌊x⌋₊ - ((la : ℕ) - 1) ≤ q → q ≤ ⌊x⌋₊ + (la : ℕ) →
      q ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).held h
        ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
            ≤ q / (AlgConfig.ofDeployment dep).capBlock
              + 2 * (tightParamsOfDeployment dep lookahead c knobs).cacheCap) :
    candPlayableK (max 1 (la : ℕ))
        (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).held x = true
      ∧ playable la (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).held h)
          (some x) = some x := by
  have hinv := tightHeldInv_run dep lookahead c hk p la hR n
  have hmax_eq : max 1 (la : ℕ) = (la : ℕ) := max_eq_right la.pos
  constructor
  · unfold candPlayableK
    have hnotlt : AlgScalar.lt x (s0 : ℝ) = false := decide_eq_false (not_lt.mpr hx0)
    simp only [hnotlt, Bool.false_eq_true, ↓reduceIte, hmax_eq]
    unfold candWindow
    rw [candPlayableLoop_eq_true_iff]
    intro j hj
    have hfl_eq : AlgScalar.floorNat x = ⌊x⌋₊ := by
      change (Int.floor x).toNat = ⌊x⌋₊
      have h0 : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx0
      have hcast : ((Int.floor x).toNat : ℝ) = (Int.floor x : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h0
      have h1 : ((Int.floor x).toNat : ℝ) ≤ x := by rw [hcast]; exact Int.floor_le x
      have h2 : x < ((Int.floor x).toNat : ℝ) + 1 := by rw [hcast]; exact Int.lt_floor_add_one x
      exact ((Nat.floor_eq_iff hx0).mpr ⟨h1, h2⟩).symm
    rw [hfl_eq] at hj ⊢
    let q := ⌊x⌋₊ - ((la : ℕ) - 1) + j
    have hq := hwin q (by unfold q; omega) (by unfold q; split at hj <;> omega)
    exact hinv.held_nonEvict h q hq.1 hq.2
  · unfold playable; dsimp only
    have hcond : 0 ≤ x ∧ ∀ q : ℕ, |(q : ℝ) - x| < (la : ℕ) →
        q ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).held h := by
      refine ⟨hx0, fun q hq => ?_⟩
      have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
      have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      rw [abs_lt] at hq
      have hq_hi : q ≤ ⌊x⌋₊ + (la : ℕ) := by
        have : (q : ℝ) < ((⌊x⌋₊ + (la : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith
        have := Nat.cast_lt (α := ℝ) |>.mp this
        omega
      have hq_lo : ⌊x⌋₊ - ((la : ℕ) - 1) ≤ q := by
        by_cases hsub : ⌊x⌋₊ ≤ (la : ℕ) - 1
        · omega
        · have hla1 : 1 ≤ (la : ℕ) := la.pos
          have : ((⌊x⌋₊ - ((la : ℕ) - 1) : ℕ) : ℝ) < (q : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub hla1]; push_cast; linarith
          have hlt' : ⌊x⌋₊ - ((la : ℕ) - 1) < q + 1 := by exact_mod_cast this
          omega
      exact (hwin q hq_lo hq_hi).1
    rw [ite_eq_left hcond]

end HeldNonEviction

/-! ## Section 2: LQR Resume-Ball Preservation, Ratio Split & `L_max` Sync Cancellation -/

section PlaySampleBallAndAlgebra

/-- **Permanent resume-ball preservation across arbitrary mute gaps (`playSampleStep_resume_ball`):**
if the last played sample `(kLast, xLast)` satisfies `|xLast - f kLast| ≤ R_B`, `gap := k - kLast ≥ 2`,
`0 < u ≤ 1 / 2`, the true smooth reference satisfies `|f (j + 1) - f j - 1| ≤ u / 2` on `[kLast, k)`,
and `|target - f k| ≤ R_ball ≤ R_B`, then `lockCand` satisfies **`|lockCand - f k| ≤ R_B`**
(hence `|lockCand - target| ≤ R_B + R_ball` and `guard lockCand = true`), so ANY mute gap caused by
missing blocks, Cox outages, packet drops, or xruns resumes on the VERY FIRST good sample with ZERO
wait-for-target mutes and stays strictly inside the tracking ball forever! -/
theorem playSampleStep_resume_ball {u gain R_ball R_B target xLast : ℝ} {f : ℕ → ℝ}
    {guard : ℝ → Bool} {kLast k : ℕ}
    (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2)
    (hgap : kLast + 2 ≤ k)
    (hR : R_ball ≤ R_B)
    (hlast : |xLast - f kLast| ≤ R_B)
    (htgt : |target - f k| ≤ R_ball)
    (hf_step : ∀ j, kLast ≤ j → j < k → |f (j + 1) - f j - 1| ≤ u / 2)
    (hguard : ∀ x, |x - f k| ≤ R_B → guard x = true) :
    ∃ x : ℝ,
      playSampleStep u gain guard target (some (kLast, xLast)) k = (some (k, x), some x)
      ∧ |x - f k| ≤ R_B := by
  have hne : (k == kLast + 1) = false := beq_false_of_ne (by omega)
  -- Telescope `f k - f kLast ∈ [gap * (1 - u / 2), gap * (1 + u / 2)]`
  have htele : ∀ m : ℕ, kLast + m ≤ k →
      (m : ℝ) * (1 - u / 2) ≤ f (kLast + m) - f kLast
        ∧ f (kLast + m) - f kLast ≤ (m : ℝ) * (1 + u / 2) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        have hs := abs_le.mp (hf_step (kLast + m) (by omega) (by omega))
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast, ← Nat.add_assoc]
        constructor <;> linarith
  have hfk := htele (k - kLast) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at hfk
  set gapF : ℝ := ((k - kLast : ℕ) : ℝ)
  have hgap2 : (2 : ℝ) ≤ gapF := by
    dsimp only [gapF]; exact_mod_cast (show 2 ≤ k - kLast by omega)
  have hlast_b := abs_le.mp hlast
  have htgt_b := abs_le.mp htgt
  -- Key bounds for `minMono` and `lockHi`
  have hminMono_hi : xLast + (1 + u) ≤ f k + R_B := by nlinarith
  have hlockHi_lo : f k - R_B ≤ xLast + gapF * (1 + u) := by nlinarith
  set minMono := xLast + (1 + u)
  set lockHi := xLast + gapF * (1 + u)
  set lockCand := max minMono (min lockHi target)
  have hlc_lo : f k - R_B ≤ lockCand :=
    (le_min hlockHi_lo (by linarith)).trans (le_max_right minMono _)
  have hlc_hi : lockCand ≤ f k + R_B :=
    max_le hminMono_hi ((min_le_right lockHi target).trans (by linarith))
  have hlc_ball : |lockCand - f k| ≤ R_B := abs_le.mpr ⟨by linarith, by linarith⟩
  have hgd : guard lockCand = true := hguard lockCand hlc_ball
  refine ⟨lockCand, ?_, hlc_ball⟩
  unfold playSampleStep
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change (if guard lockCand = true then (some (k, lockCand), some lockCand) else _) = _
  simp only [hgd, ↓reduceIte]

/-- **Unified single-step tracking-ball preservation (`playSampleStep_inBall_of_good`):**
if `last` is either `none` or `some (kLast, xLast)` with `kLast < k` and `|xLast - f kLast| ≤ R_B`,
and sample `k` is good (`|target - f k| ≤ R_ball`, `|f (j+1) - f j - 1| ≤ δ_max ≤ u/2`,
`R_ball + δ_max / gain ≤ R_B`, and `guard` accepts the whole ball `[f k - R_B, f k + R_B]`), then
`playSampleStep` ALWAYS plays `some x` with `|x - f k| ≤ R_B`! -/
theorem playSampleStep_inBall_of_good {u gain R_ball δ_max R_B target : ℝ} {f : ℕ → ℝ}
    {guard : ℝ → Bool} {last : Option (ℕ × ℝ)} {k : ℕ}
    (hu0 : 0 < u) (hu_half : u ≤ 1 / 2) (hg0 : 0 < gain) (hg1 : gain ≤ 1)
    (hδ0 : 0 ≤ δ_max) (hδu : δ_max ≤ u / 2)
    (hR : R_ball + δ_max / gain ≤ R_B)
    (hlast : match last with
      | none => 0 ≤ target
      | some (kLast, xLast) => kLast < k ∧ |xLast - f kLast| ≤ R_B
          ∧ ∀ j, kLast ≤ j → j < k → |f (j + 1) - f j - 1| ≤ δ_max)
    (htgt : |target - f k| ≤ R_ball)
    (hguard : ∀ x, |x - f k| ≤ R_B → guard x = true) :
    ∃ x : ℝ,
      playSampleStep u gain guard target last k = (some (k, x), some x)
      ∧ |x - f k| ≤ R_B := by
  have hRB_ge : R_ball ≤ R_B := by
    have : 0 ≤ δ_max / gain := div_nonneg hδ0 hg0.le
    linarith
  cases last with
  | none =>
      have ht_ball : |target - f k| ≤ R_B := htgt.trans hRB_ge
      have hgd : guard target = true := hguard target ht_ball
      have hnotlt : AlgScalar.lt target (s0 : ℝ) = false := decide_eq_false (not_lt.mpr hlast)
      refine ⟨target, ?_, ht_ball⟩
      unfold playSampleStep
      simp only [hnotlt, Bool.false_eq_true, ↓reduceIte, hgd]
  | some p0 =>
      rcases p0 with ⟨kLast, xLast⟩
      obtain ⟨hlt, hxB, hfstep⟩ := hlast
      by_cases hsucc : k = kLast + 1
      · subst hsucc
        have hδk := hfstep kLast le_rfl (Nat.lt_succ_self kLast)
        set δ := f (kLast + 1) - f kLast - 1
        have hf1 : f (kLast + 1) = f kLast + 1 + δ := by dsimp only [δ]; ring
        set cand := xLast + 1 + max (-u) (min u (gain * (target - (xLast + 1))))
        have hball0 := playSampleStep_track_ball hu0 hg0 hg1 (hδk.trans hδu)
          (x₀ := xLast) (f₀ := f kLast) (t₁ := target) (δ := δ)
        rw [← hf1] at hball0
        have hcand_B : |cand - f (kLast + 1)| ≤ R_B := by
          have h1 : |target - f (kLast + 1)| + |δ| / gain ≤ R_B := by
            have h2 : |δ| / gain ≤ δ_max / gain := div_le_div_of_nonneg_right hδk hg0.le
            linarith
          exact hball0.trans (max_le hxB h1)
        have hgd : guard cand = true := hguard cand hcand_B
        refine ⟨cand, ?_, hcand_B⟩
        unfold playSampleStep
        simp only [beq_self_eq_true, ↓reduceIte]
        change (if guard cand = true then (some (kLast + 1, cand), some cand) else _) = _
        simp only [hgd, ↓reduceIte]
      · exact playSampleStep_resume_ball hu0.le hu_half (by omega) hRB_ge hxB htgt
          (fun j hj1 hj2 => (hfstep j hj1 hj2).trans hδu) hguard

/-- **Deterministic ratio bound for the raw observed miss fraction (`empProb_le_linear_split`):**
for ANY `0 < α < 1`, ANY reference block count `N_comp > 0`, and ANY counts `B ≤ N` with
`N_comp - N ≤ U` (where `B` is bad blocks and `U` is unrecorded blocks among `N_comp`):
`(if N = 0 then 0 else B / N) ≤ (1 / α) * (B / N_comp) + (1 / (1 - α)) * (U / N_comp)`. -/
theorem empProb_le_linear_split {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {B N N_comp U : ℕ} (hBN : B ≤ N) (hNc : 0 < N_comp) (hU : N_comp - N ≤ U) :
    (if N = 0 then (0 : ℝ) else (B : ℝ) / (N : ℝ))
      ≤ (1 / α) * ((B : ℝ) / (N_comp : ℝ)) + (1 / (1 - α)) * ((U : ℝ) / (N_comp : ℝ)) := by
  have hNc_pos : (0 : ℝ) < (N_comp : ℝ) := Nat.cast_pos.mpr hNc
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hnn1 : 0 ≤ (1 / α) * ((B : ℝ) / (N_comp : ℝ)) := by positivity
  have hnn2 : 0 ≤ (1 / (1 - α)) * ((U : ℝ) / (N_comp : ℝ)) := by positivity
  by_cases hN0 : N = 0
  · simp only [hN0, ↓reduceIte]; linarith
  · simp only [hN0, ↓reduceIte]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    by_cases hbig : α * (N_comp : ℝ) ≤ (N : ℝ)
    · have h1 : (B : ℝ) / (N : ℝ) ≤ (B : ℝ) / (α * (N_comp : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg B) (mul_pos hα0 hNc_pos) hbig
      have h2 : (B : ℝ) / (α * (N_comp : ℝ)) = (1 / α) * ((B : ℝ) / (N_comp : ℝ)) := by
        field_simp [hα0.ne', hNc_pos.ne']
      linarith
    · push Not at hbig
      have hBN1 : (B : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hBN)
      have hU_ge : (1 - α) * (N_comp : ℝ) ≤ (U : ℝ) := by
        have h1 : (N_comp : ℝ) - (N : ℝ) ≤ (U : ℝ) := by
          by_cases hle : N ≤ N_comp
          · have : ((N_comp - N : ℕ) : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr hU
            rwa [Nat.cast_sub hle] at this
          · have : (N_comp : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_not_ge hle)
            linarith [Nat.cast_nonneg (α := ℝ) U]
        nlinarith
      have h2 : 1 ≤ (1 / (1 - α)) * ((U : ℝ) / (N_comp : ℝ)) := by
        rw [show (1 / (1 - α)) * ((U : ℝ) / (N_comp : ℝ)) = (U : ℝ) / ((1 - α) * (N_comp : ℝ)) by
            field_simp [h1α.ne', hNc_pos.ne'],
          one_le_div (mul_pos h1α hNc_pos)]
        exact hU_ge
      linarith

/-- **`pEmp`-free and `pPred`-free `L_max` sync-variance bound (`chooseLevelsHyst_sync_le_of_max`):**
comparing `Lraw := chooseLevelsHystRaw ...` against the common level `L_max := max_r (Lraw r)`
cancels EVERY `pEmp` AND EVERY `pPred` term identically (by antitonicity of both `pEmp` and
`pPred`), and the 1-Lipschitz contraction `x ↦ max x downFloor` transfers the exact same bound
to `chooseLevelsHyst` with ZERO `downFloorSlack`! -/
theorem chooseLevelsHyst_sync_le_of_max [DecidableEq H] (cfg : AlgConfig H R ℝ)
    (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hR : 0 < R) (hmax : 0 < p.knobs.maxLat) (htgt_nn : 0 ≤ tgtLat) (hws : 0 ≤ p.weights.sync)
    (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ)))
    (hjump_nn : 0 ≤ (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound)
    (hpred_anti : ∀ r (j₁ j₂ : ℕ), j₁ ≤ j₂ → j₂ ≤ max 1 p.knobs.latGrid →
      speakerPredProbAt cfg p edges tgtLat r (winStats r) j₂
        ≤ speakerPredProbAt cfg p edges tgtLat r (winStats r) j₁) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let Lch := chooseLevelsHyst cfg p edges tgtLat winStats prevLevels
    ∃ mStar : ℕ, mStar ≤ gN ∧
      ∑ r : Fin R, w.sync * (Lch r - gridPoint gN kn.maxLat mStar) ^ 2
        ≤ (R : ℝ) * (w.latency * kn.maxLat + w.tracking * (kn.maxLat ^ 2 + tgtLat ^ 2))
          + (max 1 R : ℝ) * w.missed * cfg.rate * kn.speedBound := by
  intro kn w gN Lch
  set blkRate := cfg.rate / (cfg.capBlock : ℝ)
  set missPen := w.missed * cfg.rate + w.discontinuities * blkRate
  set probTab : Fin R → List ℝ := fun r => speakerCombMissProb cfg p edges tgtLat r (winStats r)
  set Lraw := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
  obtain ⟨jRaw, hjRaw⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgtLat winStats prevLevels hws
  obtain ⟨mRaw, hmRaw, heq_raw, _⟩ :=
    evalBayesErmScore_grid_eq cfg p probTab tgtLat hjRaw hmax hws
  set jMax : ℕ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hR⟩⟩) jRaw
  have hjMax_ge : ∀ r, jRaw r ≤ jMax := fun r => Finset.le_sup' jRaw (Finset.mem_univ r)
  have hjMax_le : jMax ≤ gN := Finset.sup'_le _ _ fun r _ => (hjRaw r).2
  set Lmax := gridPoint gN kn.maxLat jMax
  have hgp_mono : Monotone (gridPoint gN kn.maxLat) := fun a b hab => by
    unfold gridPoint
    have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
    have hfa : 0 ≤ (a : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
    have hfab : (a : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ (b : ℝ) / ((max 1 gN : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hgN_pos.le
    change kn.maxLat * (((a : ℝ) / _) * ((a : ℝ) / _)) ≤ kn.maxLat * (((b : ℝ) / _) * ((b : ℝ) / _))
    exact mul_le_mul_of_nonneg_left (mul_le_mul hfab hfab hfa (hfa.trans hfab)) hmax.le
  have hgp_bounds : ∀ k ≤ gN, 0 ≤ gridPoint gN kn.maxLat k ∧ gridPoint gN kn.maxLat k ≤ kn.maxLat := by
    intro k hk
    unfold gridPoint
    have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
    have hf0 : 0 ≤ (k : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
    have hf1 : (k : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hgN_pos]; exact Nat.cast_le.mpr (hk.trans (le_max_right 1 gN))
    change 0 ≤ kn.maxLat * (((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)))
      ∧ kn.maxLat * (((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ))) ≤ kn.maxLat
    have hsq : ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg hmax.le (mul_nonneg hf0 hf0), by nlinarith⟩
  have hscore : evalBayesErmScore cfg p probTab tgtLat Lraw
      ≤ ∑ r : Fin R, (w.sync * (Lmax - Lmax) ^ 2 + w.latency * Lmax + w.tracking * (Lmax - tgtLat) ^ 2
            + missPen * (probTab r).getD jMax 1)
        + (max 1 R : ℝ) * w.missed * cfg.rate * kn.speedBound := by
    refine (chooseLevelsHystRaw_score_le cfg p edges tgtLat winStats prevLevels hjump_nn).trans ?_
    gcongr
    exact chooseBayesErm_le_any_grid cfg p edges tgtLat winStats hjMax_le (fun _ => hjMax_le) hmax hws
  rw [heq_raw] at hscore
  have hper : ∀ r : Fin R,
      w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2
        ≤ (w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2 + w.latency * Lraw r
              + w.tracking * (Lraw r - tgtLat) ^ 2 + missPen * (probTab r).getD (jRaw r) 1)
          - (w.sync * (Lmax - Lmax) ^ 2 + w.latency * Lmax + w.tracking * (Lmax - tgtLat) ^ 2
              + missPen * (probTab r).getD jMax 1)
          + (w.latency * kn.maxLat + w.tracking * (kn.maxLat ^ 2 + tgtLat ^ 2)) := by
    intro r
    have hLraw_nn : 0 ≤ Lraw r := by
      dsimp only [Lraw]; rw [(hjRaw r).1]; exact (hgp_bounds (jRaw r) (hjRaw r).2).1
    have hLmax_b := hgp_bounds jMax hjMax_le
    have hprob_le : (probTab r).getD jMax 1 ≤ (probTab r).getD (jRaw r) 1 := by
      dsimp only [probTab]
      rw [speakerCombMissProb_getD_eq cfg p edges tgtLat r (winStats r) hjMax_le,
        speakerCombMissProb_getD_eq cfg p edges tgtLat r (winStats r) (hjRaw r).2]
      exact add_le_add (speakerEmpProbAt_antitone p.knobs.priorBlocks (winStats r) (hjMax_ge r))
        (hpred_anti r (jRaw r) jMax (hjMax_ge r) hjMax_le)
    have hmp_le : missPen * (probTab r).getD jMax 1 ≤ missPen * (probTab r).getD (jRaw r) 1 :=
      mul_le_mul_of_nonneg_left hprob_le hmp
    have hlat_le : w.latency * Lmax ≤ w.latency * kn.maxLat :=
      mul_le_mul_of_nonneg_left hLmax_b.2 hwl
    have htrk_le : w.tracking * (Lmax - tgtLat) ^ 2 ≤ w.tracking * (kn.maxLat ^ 2 + tgtLat ^ 2) := by
      have h1 : (Lmax - tgtLat) ^ 2 ≤ Lmax ^ 2 + tgtLat ^ 2 :=
        sq_sub_le_sq_add_sq_of_nonneg hLmax_b.1 htgt_nn
      have h2 : Lmax ^ 2 ≤ kn.maxLat ^ 2 := sq_le_sq' (by linarith [hLmax_b.1]) hLmax_b.2
      exact mul_le_mul_of_nonneg_left (by linarith) hwt
    have hwl_nn : 0 ≤ w.latency * Lraw r := mul_nonneg hwl hLraw_nn
    have hwt_nn : 0 ≤ w.tracking * (Lraw r - tgtLat) ^ 2 := mul_nonneg hwt (sq_nonneg _)
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
    linarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper r
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hraw_bd : ∑ r : Fin R, w.sync * (Lraw r - gridPoint gN kn.maxLat mRaw) ^ 2
      ≤ (R : ℝ) * (w.latency * kn.maxLat + w.tracking * (kn.maxLat ^ 2 + tgtLat ^ 2))
        + (max 1 R : ℝ) * w.missed * cfg.rate * kn.speedBound := by linarith
  dsimp only [Lch]; unfold chooseLevelsHyst; dsimp only
  split_ifs
  · exact ⟨mRaw, hmRaw, hraw_bd⟩
  · set Lold : Fin R → ℝ := fun r =>
      gridPoint gN kn.maxLat
        (gridFloorIdx gN kn.maxLat (sMax s0 (sMin (assocGet prevLevels r s0) kn.maxLat)))
    set maxStep : ℝ := sMin (sMul (sQ 1 2) (sMul kn.lqrGateFrac p.syncErrGate))
      (sMul (sMul (sQ 1 2) kn.speedBound) kn.ermRoundDur)
    set oldMax : ℝ := (List.finRange R).foldl (fun acc r => sMax acc (Lold r)) s0
    set jFloor : ℕ := min gN (gridBucket gN kn.maxLat (sSub oldMax maxStep))
    set downFloor : ℝ := gridPoint gN kn.maxLat jFloor
    refine ⟨max mRaw jFloor, max_le hmRaw (Nat.min_le_left _ _), ?_⟩
    refine (Finset.sum_le_sum fun r _ => ?_).trans hraw_bd
    refine mul_le_mul_of_nonneg_left ?_ hws
    have h1 : gridPoint gN kn.maxLat (max mRaw jFloor)
        = max (gridPoint gN kn.maxLat mRaw) downFloor := hgp_mono.map_max
    rw [h1]
    have habs : |max (Lraw r) downFloor - max (gridPoint gN kn.maxLat mRaw) downFloor|
        ≤ |Lraw r - gridPoint gN kn.maxLat mRaw| := abs_max_sub_max_le_abs _ _ _
    change (max (Lraw r) downFloor - max (gridPoint gN kn.maxLat mRaw) downFloor) ^ 2 ≤ _
    rw [← sq_abs (max (Lraw r) downFloor - _), ← sq_abs (Lraw r - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2

end PlaySampleBallAndAlgebra

/-! ## Section 3: Non-Zeno Step Existence, Exact `stepAsked` Recursion & Pathwise Mute/Discontinuity Bounds -/

section AlgPlayedAndMutePathwise

variable [DecidableEq H]

/-- Concrete fence-freshness check used by `stepAsked`. -/
def stepAskedFenceOk (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) : Bool :=
  if h = cfg.sender then true
  else match st.pongFence, st.capRef, st.sync with
    | some (_, t3, t4), some (_, refRead, _), some info =>
        AlgScalar.le t4 now
          && AlgScalar.le (sSub now t4) p.fenceAge
          && AlgScalar.le (sSub t3 refRead) (sAdd p.knobs.maxLat p.knobs.syncWin)
          && AlgScalar.le (sSub t3 info.refTime) p.fenceAge
          && AlgScalar.le (sSub info.refTime t3) p.fenceAge
    | _, _, _ => false

/-- Concrete target frame position computed by `stepAsked` at sample `k`. -/
def stepAskedTarget (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (r : Fin R) (orig1 : ℝ) (ref : ℕ) (refRead : ℝ) (k : ℕ) : ℝ :=
  let sp := stepAskedSyncPair cfg h st orig1
  let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
  let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
  let swF : ℝ := AlgScalar.ofNat st.switchFrame
  let invRate := sDiv s1 cfg.rate
  let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) invRate))
  let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
  if AlgScalar.lt tgtOld swF then tgtOld
  else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)

open scoped Classical

/-- Every playback block `b` of every speaker `r` has a unique asked step `n` in
`unifiedTightSolution` on `UnifiedWorld` (for any finite host type `H`). -/
theorem unifiedTightSolution_exists_asked_step [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R) (b : ℕ) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    ∃ n, (σ.states w la n).askedNext r = b
      ∧ earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
        = some (.asked r b) := by
  intro σ w
  obtain ⟨m, hm⟩ := unifiedTightSolution_nonZeno dep lookahead c hk.syncUpdatePeriod_pos p la
    ((w.speaker r).asked b + 1)
  have hdue : σ.eventTime w la m ≤ (w.speaker r).asked ((σ.states w la m).askedNext r) :=
    (σ.eventTime_dueFrom w la m).2.1 r
  have hlt : b < (σ.states w la m).askedNext r := by
    by_contra hge
    have := (w.speaker r).asked_mono (not_lt.1 hge)
    linarith
  have hex : ∃ m', b < (σ.states w la m').askedNext r := ⟨m, hlt⟩
  set m₀ := Nat.find hex
  have hm₀_gt : b < (σ.states w la m₀).askedNext r := Nat.find_spec hex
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
    exact ⟨n, hbn, by rwa [hbn] at he⟩

/-- Pure block-step folding lemma: `stepAsked` equals `foldPlayStep` with `stepAskedGuard` and
`stepAskedTarget` whenever `syncIsFresh`, `stepAskedFenceOk`, and `st.capRef = some _`. -/
theorem stepAsked_eq_foldPlayStep (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    let orig1 := stepAskedOrig1 cfg p st now r outs rep
    let initLast := assocGet st.lastPlayed r none
    let out := stepAsked cfg p h st now r outs rep
    match syncIsFresh cfg p.knobs h st now, stepAskedFenceOk cfg p h st now, st.capRef with
    | true, true, some (ref, refRead, _) =>
        let res := foldPlayStep p.knobs.speedBound p.lqrGain
          (stepAskedGuard cfg p h st r orig1 ref refRead)
          (stepAskedTarget cfg p h st r orig1 ref refRead) (initLast, []) outs
        assocGet out.state.lastPlayed r none = res.1 ∧ out.plays = res.2.reverse
    | _, _, _ =>
        assocGet out.state.lastPlayed r none = initLast ∧ out.plays = [] := by
  intro orig1 initLast out
  have hgen : ∀ (ref : ℕ) (refRead : ℝ) (l : Option (ℕ × ℝ)) (acc2 : List (ℕ × ℝ)) (ls : List ℕ),
      ls.foldl (fun (acc : Option (ℕ × ℝ) × List (ℕ × ℝ)) j =>
        match (playSampleStep p.knobs.speedBound p.lqrGain
            (stepAskedGuard cfg p h st r orig1 ref refRead j)
            (stepAskedTarget cfg p h st r orig1 ref refRead j) acc.1 j).2 with
        | some x => ((playSampleStep p.knobs.speedBound p.lqrGain
            (stepAskedGuard cfg p h st r orig1 ref refRead j)
            (stepAskedTarget cfg p h st r orig1 ref refRead j) acc.1 j).1, (j, x) :: acc.2)
        | none => ((playSampleStep p.knobs.speedBound p.lqrGain
            (stepAskedGuard cfg p h st r orig1 ref refRead j)
            (stepAskedTarget cfg p h st r orig1 ref refRead j) acc.1 j).1, acc.2)) (l, acc2)
      = foldPlayStep p.knobs.speedBound p.lqrGain
          (stepAskedGuard cfg p h st r orig1 ref refRead)
          (stepAskedTarget cfg p h st r orig1 ref refRead) (l, acc2) ls := by
    intro ref refRead l acc2 ls
    induction ls generalizing l acc2 with
    | nil => rfl
    | cons j js ihj =>
        dsimp only [List.foldl_cons, foldPlayStep]
        cases hps : (playSampleStep p.knobs.speedBound p.lqrGain
            (stepAskedGuard cfg p h st r orig1 ref refRead j)
            (stepAskedTarget cfg p h st r orig1 ref refRead j) l j).2 with
        | none => exact ihj _ _
        | some x => exact ihj _ _
  have hbody : assocGet out.state.lastPlayed r none
        = (if (!syncIsFresh cfg p.knobs h st now || !stepAskedFenceOk cfg p h st now) = true then
            (initLast, [])
          else match st.capRef with
            | none => (initLast, [])
            | some (ref, refRead, _) =>
                foldPlayStep p.knobs.speedBound p.lqrGain
                  (stepAskedGuard cfg p h st r orig1 ref refRead)
                  (stepAskedTarget cfg p h st r orig1 ref refRead) (initLast, []) outs).1
      ∧ out.plays
        = (if (!syncIsFresh cfg p.knobs h st now || !stepAskedFenceOk cfg p h st now) = true then
            (initLast, [])
          else match st.capRef with
            | none => (initLast, [])
            | some (ref, refRead, _) =>
                foldPlayStep p.knobs.speedBound p.lqrGain
                  (stepAskedGuard cfg p h st r orig1 ref refRead)
                  (stepAskedTarget cfg p h st r orig1 ref refRead) (initLast, []) outs).2.reverse := by
    have hres_eq : (if (!syncIsFresh cfg p.knobs h st now || !stepAskedFenceOk cfg p h st now) = true then
          (initLast, [])
        else match st.capRef with
          | none => (initLast, [])
          | some (ref, refRead, _) =>
              outs.foldl (fun (acc : Option (ℕ × ℝ) × List (ℕ × ℝ)) j =>
                match (playSampleStep p.knobs.speedBound p.lqrGain
                    (stepAskedGuard cfg p h st r orig1 ref refRead j)
                    (stepAskedTarget cfg p h st r orig1 ref refRead j) acc.1 j).2 with
                | some x => ((playSampleStep p.knobs.speedBound p.lqrGain
                    (stepAskedGuard cfg p h st r orig1 ref refRead j)
                    (stepAskedTarget cfg p h st r orig1 ref refRead j) acc.1 j).1, (j, x) :: acc.2)
                | none => ((playSampleStep p.knobs.speedBound p.lqrGain
                    (stepAskedGuard cfg p h st r orig1 ref refRead j)
                    (stepAskedTarget cfg p h st r orig1 ref refRead j) acc.1 j).1, acc.2)) (initLast, []))
        = (if (!syncIsFresh cfg p.knobs h st now || !stepAskedFenceOk cfg p h st now) = true then
            (initLast, [])
          else match st.capRef with
            | none => (initLast, [])
            | some (ref, refRead, _) =>
                foldPlayStep p.knobs.speedBound p.lqrGain
                  (stepAskedGuard cfg p h st r orig1 ref refRead)
                  (stepAskedTarget cfg p h st r orig1 ref refRead) (initLast, []) outs) := by
      split_ifs
      · rfl
      · cases st.capRef with
        | none => rfl
        | some tri => rcases tri with ⟨ref, refRead, _⟩; exact hgen ref refRead initLast [] outs
    have hstep_pair : (out.state.lastPlayed, out.plays) = (assocSet st.lastPlayed r
        (if (!syncIsFresh cfg p.knobs h st now || !stepAskedFenceOk cfg p h st now) = true then
            (initLast, [])
          else match st.capRef with
            | none => (initLast, [])
            | some (ref, refRead, _) =>
                foldPlayStep p.knobs.speedBound p.lqrGain
                  (stepAskedGuard cfg p h st r orig1 ref refRead)
                  (stepAskedTarget cfg p h st r orig1 ref refRead) (initLast, []) outs).1,
        (if (!syncIsFresh cfg p.knobs h st now || !stepAskedFenceOk cfg p h st now) = true then
            (initLast, [])
          else match st.capRef with
            | none => (initLast, [])
            | some (ref, refRead, _) =>
                foldPlayStep p.knobs.speedBound p.lqrGain
                  (stepAskedGuard cfg p h st r orig1 ref refRead)
                  (stepAskedTarget cfg p h st r orig1 ref refRead) (initLast, []) outs).2.reverse) := by
      rw [← hres_eq]
      dsimp only [out]
      unfold stepAsked stepAskedFenceOk
      dsimp only
      by_cases hs : h = cfg.sender
      · simp only [eq_true hs, ↓reduceIte]
        cases hcr : st.capRef with
        | none => split_ifs <;> rfl
        | some tri =>
            rcases tri with ⟨ref, refRead, _⟩; dsimp only
            split_ifs
            · rfl
            · refine congrArg (fun (q : Option (ℕ × ℝ) × List (ℕ × ℝ)) =>
                (assocSet st.lastPlayed r q.1, q.2.reverse)) ?_
              congr 1; funext acc k
              unfold stepAskedGuard stepAskedTarget stepAskedSyncPair
              simp only [orig1, stepAskedOrig1, eq_true hs, ↓reduceIte]
              split <;> rename_i heq <;> simp [heq]
      · simp only [eq_false hs, ↓reduceIte]
        cases hcr : st.capRef with
        | none => split_ifs <;> rfl
        | some tri =>
            rcases tri with ⟨ref, refRead, _⟩
            cases hsy : st.sync with
            | none =>
                cases st.pongFence <;> simp only [Bool.not_false, Bool.or_true, ↓reduceIte] <;> rfl
            | some info =>
                cases st.pongFence with
                | none => simp only [Bool.not_false, Bool.or_true, ↓reduceIte]; rfl
                | some pf =>
                    rcases pf with ⟨t1, t3, t4⟩; dsimp only
                    split_ifs
                    · rfl
                    · refine congrArg (fun (q : Option (ℕ × ℝ) × List (ℕ × ℝ)) =>
                        (assocSet st.lastPlayed r q.1, q.2.reverse)) ?_
                      congr 1; funext acc k
                      unfold stepAskedGuard stepAskedTarget stepAskedSyncPair
                      simp only [orig1, stepAskedOrig1, eq_false hs, hsy, ↓reduceIte]
                      split <;> rename_i heq <;> simp [heq]
    refine ⟨?_, congrArg Prod.snd hstep_pair⟩
    have hlp : out.state.lastPlayed = _ := congrArg Prod.fst hstep_pair
    rw [hlp, assocGet_assocSet_self]
  rw [hbody.1, hbody.2]
  cases syncIsFresh cfg p.knobs h st now <;>
  cases stepAskedFenceOk cfg p h st now <;>
  cases st.capRef <;>
  exact ⟨rfl, rfl⟩

/-- **Abstract pathwise discontinuity & mute decomposition for ANY ball-tracking playback machine
(`sum_discontinuityAt_and_muted_of_ball`):**
Given a playback sequence `plays : ℕ → Option ℝ`, a reference trajectory `f : ℕ → ℝ`, an underlying
algorithm-emitted sequence `alg : ℕ → Option ℝ` with running last-played state `last : ℕ → Option (ℕ × ℝ)`,
a tracking-ball predicate `inBall : ℕ → Prop` (`last k` is `none` or `some (kL, xL)` with `|xL - f kL| ≤ R_B`),
a local good-sample predicate `Good : ℕ → Prop`, and a ball-break predicate `Break : ℕ → Prop` such that:
1. On every `Good k ∧ ¬ Break k`:
   - If `inBall k`: `alg k = some x`, `plays k = some x` (so NOT muted!), AND `inBall (k + 1)`!
   - If `¬ inBall k` AND `¬ Wait k` (not in a wait-for-target interval): `plays k = some x` AND `inBall (k + 1)`!
2. On every `¬ Break k`: if `alg k = none`, then `inBall k → inBall (k + 1)` (muted steps without a
   ball break NEVER break `inBall`!).
3. Every `discontinuityAt plays k = 1` implies `plays k = some _ ∧ plays (k + 1) = none` (proved in
   `UnifiedTightDecomp.unifiedTightSolution_discontinuityAt_eq_some_none`!).

THEN for EVERY horizon `K : ℕ`:
- **`#{k < K : plays k = none} ≤ #{k < K : ¬ Good k} + #{k < K : Break k} + #{k < K : Wait k ∧ ¬ inBall k}`**, AND
- **`∑ k < K, discontinuityAt plays k ≤ #{k < K : Good k ∧ ¬ Good (k + 1)} + #{k < K : Break (k + 1)} + #{k < K : ¬ inBall (k + 1) ∧ Wait (k + 1)}`**
  (in fact, `discontinuityAt` only triggers on entry into `¬ Good`, `Break`, or `¬ inBall ∧ Wait` —
  at most **1 per bad/break/wait episode**!)! -/
theorem sum_discontinuityAt_and_muted_of_ball
    (plays : ℕ → Option ℝ) (inBall Good Break Wait : ℕ → Prop) (K : ℕ)
    (hdisc_eq : ∀ k, discontinuityAt plays k = 1 → (plays k).isSome ∧ plays (k + 1) = none)
    (hplay_good_ball : ∀ k, Good k → ¬ Break k → inBall k → (plays k).isSome)
    (hplay_good_recover : ∀ k, Good k → ¬ Break k → ¬ inBall k → ¬ Wait k → (plays k).isSome) :
    ((Finset.range K).filter fun k => plays k = none).card
      ≤ ((Finset.range K).filter fun k => ¬ Good k).card
        + ((Finset.range K).filter fun k => Break k).card
        + ((Finset.range K).filter fun k => ¬ inBall k ∧ Wait k).card
    ∧ ∑ k ∈ Finset.range K, discontinuityAt plays k
      ≤ ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1)).card
        + ((Finset.range K).filter fun k => ¬ Good k ∧ (plays k).isSome ∧ plays (k + 1) = none).card
        + ((Finset.range K).filter fun k => Break (k + 1)).card
        + ((Finset.range K).filter fun k => (plays k).isSome ∧ ¬ inBall (k + 1) ∧ Wait (k + 1)).card := by
  constructor
  · -- Part 1: Muted samples `k < K`
    have hsub : ∀ k ∈ Finset.range K,
        (if plays k = none then (1 : ℕ) else 0)
        ≤ (if ¬ Good k then 1 else 0) + (if Break k then 1 else 0)
            + (if ¬ inBall k ∧ Wait k then 1 else 0) := by
      intro k _
      by_cases hnone : plays k = none
      · simp only [hnone, ↓reduceIte]
        by_cases hg : Good k
        · by_cases hb : Break k
          · simp [hb]; omega
          · by_cases hi : inBall k
            · have := hplay_good_ball k hg hb hi; rw [hnone] at this; cases this
            · by_cases hw : Wait k
              · simp [hi, hw]
              · have := hplay_good_recover k hg hb hi hw; rw [hnone] at this; cases this
        · simp [hg]; omega
      · simp [hnone]
    have hsum := Finset.sum_le_sum hsub
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    exact hsum
  · -- Part 2: Discontinuities `k < K`
    have hsub : ∀ k ∈ Finset.range K,
        discontinuityAt plays k
        ≤ (if Good k ∧ ¬ Good (k + 1) then 1 else 0)
            + (if ¬ Good k ∧ (plays k).isSome ∧ plays (k + 1) = none then 1 else 0)
            + (if Break (k + 1) then 1 else 0)
            + (if (plays k).isSome ∧ ¬ inBall (k + 1) ∧ Wait (k + 1) then 1 else 0) := by
      intro k _
      by_cases hd : discontinuityAt plays k = 0
      · rw [hd]; exact Nat.zero_le _
      · have hd1 : discontinuityAt plays k = 1 := by
          unfold discontinuityAt at hd ⊢; split_ifs at hd ⊢ <;> omega
        rw [hd1]
        obtain ⟨hpk, hpk1⟩ := hdisc_eq k hd1
        by_cases hb1 : Break (k + 1)
        · simp [hb1]; omega
        · by_cases hg1 : Good (k + 1)
          · by_cases hi1 : inBall (k + 1)
            · have := hplay_good_ball (k + 1) hg1 hb1 hi1; rw [hpk1] at this; cases this
            · by_cases hw1 : Wait (k + 1)
              · simp [hpk, hi1, hw1]
              · have := hplay_good_recover (k + 1) hg1 hb1 hi1 hw1; rw [hpk1] at this; cases this
          · by_cases hgk : Good k
            · simp [hgk, hg1]; omega
            · simp [hgk, hpk, hpk1]; omega
    have hsum := Finset.sum_le_sum hsub
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    exact hsum

/-- `handedNext` either stays or increments on a `.handed` step. -/
theorem handedNext_succ {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (n : ℕ) :
    (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext
      ∨ (earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          = some (.handed (σ.states w la n).handedNext)
        ∧ (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext + 1) := by
  have hsend_h : ∀ (h0 : H) (t0 : Time) (hd0 : Finset ℕ) (sends : List (H × Msg × CodedSend))
      (st0 : CodedState H R Msg), (st0.sendAll w h0 t0 hd0 sends).handedNext = st0.handedNext := by
    intro h0 t0 hd0 sends
    induction sends with
    | nil => intro st0; rfl
    | cons _ _ ih => intro st0; exact ih _
  obtain ⟨e, he⟩ := earliest_exists ((σ.states w la n).toState.key w) (σ.states w la n).toState.due_ne_nil
  change ((σ.states w la n).step σ w la).handedNext = _ ∨ _
  unfold CodedState.step; rw [he]
  rcases (σ.states w la n).toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r', rfl⟩
    | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inr ⟨rfl, by
      change ((σ.states w la n).step σ w la).handedNext = (σ.states w la n).handedNext + 1
      unfold CodedState.step; rw [he]⟩
  · exact Or.inl (by dsimp only [CodedState.handle]; exact hsend_h _ _ _ _ _)
  · exact Or.inl (by simp only [List.getElem?_eq_getElem hq]; dsimp only [CodedState.handle]; exact hsend_h _ _ _ _ _)
  · exact Or.inl (by simp only [List.getElem?_eq_getElem hq]; dsimp only [CodedState.handle]; exact hsend_h _ _ _ _ _)

/-- Every capture block `b` has a unique handed step `n` in `unifiedTightSolution` on
`UnifiedWorld` (for any finite host type `H`). -/
theorem unifiedTightSolution_exists_handed_step [Fintype H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (la : ℕ+) (b : ℕ) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    ∃ n, (σ.states w la n).handedNext = b
      ∧ earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
        = some (.handed b) := by
  intro σ w
  obtain ⟨m, hm⟩ := unifiedTightSolution_nonZeno dep lookahead c hk.syncUpdatePeriod_pos p la
    (w.source.handed b + 1)
  have hdue : σ.eventTime w la m ≤ w.source.handed (σ.states w la m).handedNext :=
    (σ.eventTime_dueFrom w la m).1
  have hlt : b < (σ.states w la m).handedNext := by
    by_contra hge
    have := w.source.handed_mono (not_lt.1 hge)
    linarith
  have hex : ∃ m', b < (σ.states w la m').handedNext := ⟨m, hlt⟩
  set m₀ := Nat.find hex
  have hm₀_gt : b < (σ.states w la m₀).handedNext := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have heq : m₀ = 0 := by omega
    rw [heq] at hm₀_gt
    simp [CodedSolution.states, CodedState.start, State.start] at hm₀_gt
  set n := m₀ - 1
  have hmn : m₀ = n + 1 := by omega
  have hprev : (σ.states w la n).handedNext ≤ b := not_lt.1 (Nat.find_min hex (by omega))
  rcases handedNext_succ σ w la n with heq | ⟨he, hinc⟩
  · rw [hmn, heq] at hm₀_gt; omega
  · have hbn : (σ.states w la n).handedNext = b := by rw [hmn, hinc] at hm₀_gt; omega
    exact ⟨n, hbn, by rwa [hbn] at he⟩

/-- Sample-by-sample state recursion for `foldPlayStep` on contiguous indices `start + j`. -/
def runPlayStep (u gain : ℝ) (g : ℕ → ℝ → Bool) (t : ℕ → ℝ) (start : ℕ)
    (init : Option (ℕ × ℝ)) : ℕ → Option (ℕ × ℝ)
  | 0 => init
  | j + 1 =>
      (playSampleStep u gain (g (start + j)) (t (start + j))
        (runPlayStep u gain g t start init j) (start + j)).1

private theorem runPlayStep_succ_shift (u gain : ℝ) (g : ℕ → ℝ → Bool) (t : ℕ → ℝ)
    (start : ℕ) (init : Option (ℕ × ℝ)) (j : ℕ) :
    runPlayStep u gain g t start init (j + 1)
      = runPlayStep u gain g t (start + 1)
          (playSampleStep u gain (g start) (t start) init start).1 j := by
  induction j with
  | zero => simp [runPlayStep]
  | succ j ih =>
      unfold runPlayStep
      rw [ih]
      have hadd : start + (j + 1) = start + 1 + j := by omega
      rw [hadd]

private theorem playAt_none_of_gt (ls : List (ℕ × ℝ)) (k : ℕ) (hgt : ∀ e ∈ ls, k < e.1) :
    playAt ls k = none := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
      unfold playAt
      have hne : decide (a.1 = k) = false := decide_eq_false (by have := hgt a List.mem_cons_self; omega)
      simp only [List.find?_cons, hne]
      exact ih fun e he => hgt e (List.mem_cons_of_mem _ he)

/-- Exact correspondence between block `foldPlayStep` on `List.range' start len` and
sample-by-sample `runPlayStep` + `playAt`. -/
theorem foldPlayStep_range' (u gain : ℝ) (g : ℕ → ℝ → Bool) (t : ℕ → ℝ)
    (start len : ℕ) (init : Option (ℕ × ℝ)) (acc2 : List (ℕ × ℝ)) :
    let res := foldPlayStep u gain g t (init, acc2) (List.range' start len)
    res.1 = runPlayStep u gain g t start init len
      ∧ ∃ emitted : List (ℕ × ℝ),
          res.2.reverse = acc2.reverse ++ emitted
          ∧ (∀ e ∈ emitted, start ≤ e.1 ∧ e.1 < start + len)
          ∧ ∀ j < len,
              playAt emitted (start + j)
                = (playSampleStep u gain (g (start + j)) (t (start + j))
                    (runPlayStep u gain g t start init j) (start + j)).2 := by
  induction len generalizing start init acc2 with
  | zero =>
      refine ⟨rfl, [], by simp [foldPlayStep], ?_, ?_⟩
      · intro _ h; cases h
      · intro _ hj; omega
  | succ len ih =>
      set p0 := playSampleStep u gain (g start) (t start) init start
      have hfold_cons : foldPlayStep u gain g t (init, acc2) (List.range' start (len + 1))
          = foldPlayStep u gain g t
              (match p0.2 with | some x => (p0.1, (start, x) :: acc2) | none => (p0.1, acc2))
              (List.range' (start + 1) len) := by
        rw [List.range'_succ]; rfl
      cases hp0 : p0.2 with
      | none =>
          obtain ⟨h1, emitted, hrev, hmem, hpa⟩ := ih (start + 1) p0.1 acc2
          rw [hfold_cons, hp0]
          refine ⟨h1.trans (runPlayStep_succ_shift u gain g t start init len).symm,
            emitted, hrev, fun e he => by have := hmem e he; omega, fun j hj => ?_⟩
          cases j with
          | zero =>
              rw [Nat.add_zero, runPlayStep]
              exact (playAt_none_of_gt emitted start fun e he => by have := hmem e he; omega).trans
                hp0.symm
          | succ j =>
              have hadd : start + (j + 1) = start + 1 + j := by omega
              rw [hadd, hpa j (by omega), ← hadd, runPlayStep_succ_shift]
      | some x =>
          obtain ⟨h1, emitted, hrev, hmem, hpa⟩ := ih (start + 1) p0.1 ((start, x) :: acc2)
          rw [hfold_cons, hp0]
          refine ⟨h1.trans (runPlayStep_succ_shift u gain g t start init len).symm,
            (start, x) :: emitted, ?_, ?_, fun j hj => ?_⟩
          · rw [hrev]; simp [List.reverse_cons]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · omega
            · have := hmem e he'; omega
          · cases j with
            | zero =>
                rw [Nat.add_zero, runPlayStep]
                unfold playAt; simp only [List.find?_cons, decide_true, Option.map_some]
                exact hp0.symm
            | succ j =>
                have hadd : start + (j + 1) = start + 1 + j := by omega
                have hne : decide (start = start + (j + 1)) = false := decide_eq_false (by omega)
                unfold playAt; simp only [List.find?_cons, hne]
                change playAt emitted (start + (j + 1)) = _
                rw [hadd, hpa j (by omega), ← hadd, runPlayStep_succ_shift]

/-- One-step evolution of `lastPlayed` for speaker `r`: ONLY an `.asked r b` step changes
`assocGet stH.lastPlayed r none`! -/
theorem tightHostStateAt_lastPlayed_step (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R) (n : ℕ) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let h := dep.host r
    let stH := tightHostStateAt dep lookahead c knobs w la h n
    let stH' := tightHostStateAt dep lookahead c knobs w la h (n + 1)
    let b := (σ.states w la n).askedNext r
    assocGet stH'.lastPlayed r none
      = if earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
            = some (.asked r b) then
          assocGet (stepAsked cfg tp h stH ((w.clock h).read ((w.speaker r).asked b)) r
            ((w.speaker r).block b) ((w.speaker r).reported b)).state.lastPlayed r none
        else assocGet stH.lastPlayed r none := by
  intro σ w cfg tp h stH stH' b
  have hstep_st : ∀ (st : AlgState H R ℝ) (e : AlgEvent H R ℝ),
      (stepHost cfg tp h st e).1.lastPlayed = match e.obs with
        | .asked r' outs rep => (stepAsked cfg tp h st e.reading r' outs rep).state.lastPlayed
        | _ => st.lastPlayed := by
    intro st e
    rcases e with ⟨t, obs⟩
    cases obs with
    | handed frames rep => rfl
    | asked r' outs rep => rfl
    | received orig contents brought stamp =>
        unfold stepHost stepReceived
        cases contents with
        | ping _ => dsimp only; split_ifs <;> rfl
        | pong _ _ _ =>
            dsimp only
            by_cases hs : h = cfg.sender
            · simp only [eq_true hs, ↓reduceIte]
              cases (updatePeerSync tp.knobs tp.syncSlopeCap t _ _ _ stamp _).2 <;> rfl
            · simp only [eq_false hs, ↓reduceIte]
              split_ifs <;> rfl
        | sync _ => dsimp only; split_ifs <;> [rfl; (unfold applySync; rfl)]
        | feedback _ _ _ => unfold receiveFeedback; dsimp only; split_ifs <;> rfl
        | audio _ _ _ _ _ _ =>
            dsimp only
            split_ifs
            · rfl
            · unfold receiveAudio; dsimp only; rfl
    | timer =>
        unfold stepHost stepTimer; dsimp only
        by_cases hs : h = cfg.sender
        · simp only [eq_true hs, ↓reduceIte]
        · simp only [eq_false hs, ↓reduceIte]
  have hsend_views : ∀ (h0 : H) (t0 : Time) (hd0 : Finset ℕ)
      (sends : List (H × AlgMsg H R ℝ × CodedSend)) (st0 : CodedState H R (AlgMsg H R ℝ)),
      (st0.sendAll w h0 t0 hd0 sends).views = st0.views := by
    intro h0 t0 hd0 sends
    induction sends with
    | nil => intro st0; rfl
    | cons _ _ ih => intro st0; exact ih _
  have hupd_host : ∀ (hEv : H) (tEv : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
      (st0 : CodedState H R (AlgMsg H R ℝ)),
      st0.views = (σ.states w la n).views →
      (st0.handle σ w la hEv tEv obs).views h
        = if h = hEv then (σ.states w la n).views h ++ [⟨(w.clock h).read tEv, obs⟩]
          else (σ.states w la n).views h := by
    intro hEv tEv obs st0 hveq
    unfold CodedState.handle; dsimp only
    rw [hsend_views]
    unfold CodedState.observe; dsimp only
    by_cases heq : h = hEv
    · subst heq; rw [ite_eq_left rfl, Function.update_self, hveq]
    · rw [ite_eq_right heq, Function.update_of_ne heq, hveq]
  obtain ⟨e, he⟩ := earliest_exists ((σ.states w la n).toState.key w) (σ.states w la n).toState.due_ne_nil
  have hstep_def : σ.states w la (n + 1) = (σ.states w la n).step σ w la := rfl
  rcases (σ.states w la n).toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r', rfl⟩
    | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hne : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
        ≠ some (.asked r b) := by rw [he]; intro hq; cases hq
    rw [ite_eq_right hne]
    have hv : (σ.states w la (n + 1)).views h
        = if h = w.sender then (σ.states w la n).views h ++ [⟨(w.clock h).read (w.source.handed (σ.states w la n).handedNext),
            .handed ((w.source.brings (σ.states w la n).handedNext).map fun k => (k, w.target k))
              (w.source.reported (σ.states w la n).handedNext)⟩]
          else (σ.states w la n).views h := by
      rw [hstep_def]; unfold CodedState.step; rw [he]
      exact hupd_host _ _ _ _ rfl
    dsimp only [stH', stH, tightHostStateAt]; rw [hv]
    by_cases hEq : h = w.sender
    · rw [ite_eq_left hEq, List.map_append, List.map_singleton, runTightHost_concat]
      rw [hstep_st]; rfl
    · rw [ite_eq_right hEq]
  · have hv : (σ.states w la (n + 1)).views h
        = if h = w.host r' then (σ.states w la n).views h ++ [⟨(w.clock h).read ((w.speaker r').asked
            ((σ.states w la n).askedNext r')),
            .asked r' ((w.speaker r').block ((σ.states w la n).askedNext r'))
              ((w.speaker r').reported ((σ.states w la n).askedNext r'))⟩]
          else (σ.states w la n).views h := by
      rw [hstep_def]; unfold CodedState.step; rw [he]
      exact hupd_host _ _ _ _ rfl
    by_cases hr : r' = r
    · subst r'
      rw [ite_eq_left he]
      have hwh : h = w.host r := rfl
      dsimp only [stH', stH, tightHostStateAt]; rw [hv, ite_eq_left hwh, List.map_append,
        List.map_singleton, runTightHost_concat]
      rw [hstep_st]; rfl
    · have hne : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
          ≠ some (.asked r b) := by rw [he]; intro hq; injection hq with hq'; cases hq'; exact hr rfl
      rw [ite_eq_right hne]
      dsimp only [stH', stH, tightHostStateAt]; rw [hv]
      by_cases hEq : h = w.host r'
      · rw [ite_eq_left hEq, List.map_append, List.map_singleton, runTightHost_concat]
        rw [hstep_st]
        change assocGet (stepAsked cfg tp h _ _ r' _ _).state.lastPlayed r none = _
        unfold stepAsked; dsimp only
        exact assocGet_assocSet_ne _ hr _ none
      · rw [ite_eq_right hEq]
  · have hne : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
        ≠ some (.asked r b) := by rw [he]; intro hq; cases hq
    rw [ite_eq_right hne]
    have hm := List.getElem?_eq_getElem hq
    have hv : (σ.states w la (n + 1)).views h
        = if h = (σ.states w la n).inFlight[q].destination then
            (σ.states w la n).views h ++ [⟨(w.clock h).read (σ.states w la n).inFlight[q].arrival,
              .received (σ.states w la n).inFlight[q].origin (σ.states w la n).inFlight[q].contents
                ((σ.states w la n).brought (σ.states w la n).inFlight[q])
                ((w.clock (σ.states w la n).inFlight[q].destination).read (σ.states w la n).inFlight[q].reached)⟩]
          else (σ.states w la n).views h := by
      rw [hstep_def]; unfold CodedState.step; rw [he]; simp only [hm]
      exact hupd_host _ _ _ _ rfl
    dsimp only [stH', stH, tightHostStateAt]; rw [hv]
    by_cases hEq : h = (σ.states w la n).inFlight[q].destination
    · rw [ite_eq_left hEq, List.map_append, List.map_singleton, runTightHost_concat]
      rw [hstep_st]; rfl
    · rw [ite_eq_right hEq]
  · have hne : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
        ≠ some (.asked r b) := by rw [he]; intro hq; cases hq
    rw [ite_eq_right hne]
    have hm := List.getElem?_eq_getElem hq
    have hv : (σ.states w la (n + 1)).views h
        = if h = (σ.states w la n).timers[q].host then
            (σ.states w la n).views h ++ [⟨(w.clock h).read (σ.states w la n).timers[q].time, .timer⟩]
          else (σ.states w la n).views h := by
      rw [hstep_def]; unfold CodedState.step; rw [he]; simp only [hm]
      exact hupd_host _ _ _ _ rfl
    dsimp only [stH', stH, tightHostStateAt]; rw [hv]
    by_cases hEq : h = (σ.states w la n).timers[q].host
    · rw [ite_eq_left hEq, List.map_append, List.map_singleton, runTightHost_concat]
      rw [hstep_st]; rfl
    · rw [ite_eq_right hEq]

/-- Exact invariance of `lastPlayed[r]` between consecutive `.asked r b` steps: any two steps with
the same `askedNext r` have identical `assocGet stH.lastPlayed r none`. -/
theorem tightHostStateAt_lastPlayed_eq_of_askedNext (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R)
    {n₁ n₂ : ℕ}
    (heq : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n₁).askedNext r
      = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n₂).askedNext r) :
    assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la (dep.host r) n₁).lastPlayed r none
      = assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la (dep.host r) n₂).lastPlayed r none := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  suffices hmono : ∀ a b : ℕ, a ≤ b →
      (σ.states w la a).askedNext r = (σ.states w la b).askedNext r →
      assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r) a).lastPlayed r none
        = assocGet (tightHostStateAt dep lookahead c knobs w la (dep.host r) b).lastPlayed r none by
    rcases le_total n₁ n₂ with hle | hle
    · exact hmono n₁ n₂ hle heq
    · exact (hmono n₂ n₁ hle heq.symm).symm
  intro a b hle
  induction hle with
  | refl => intro _; rfl
  | @step m hm ih =>
      intro hab
      have hmono1 : (σ.states w la a).askedNext r ≤ (σ.states w la m).askedNext r :=
        askedNext_monotone σ w la r hm
      have hmono2 : (σ.states w la m).askedNext r ≤ (σ.states w la (m + 1)).askedNext r :=
        askedNext_monotone σ w la r (Nat.le_add_right m 1)
      change (σ.states w la a).askedNext r = (σ.states w la (m + 1)).askedNext r at hab
      have hEqm : (σ.states w la m).askedNext r = (σ.states w la a).askedNext r := by omega
      have hEqm1 : (σ.states w la (m + 1)).askedNext r = (σ.states w la m).askedNext r := by omega
      have hne : earliest ((σ.states w la m).toState.key w) (σ.states w la m).toState.due
          ≠ some (.asked r ((σ.states w la m).askedNext r)) := by
        intro he
        have hinc := askedNext_succ_of_asked σ w la he
        omega
      have hstep := tightHostStateAt_lastPlayed_step dep lookahead c knobs p la r m
      dsimp only at hstep
      rw [ite_eq_right hne] at hstep
      exact (ih hEqm.symm).trans hstep.symm

/-- Exact formula for `σ.plays w la r k` at the unique asked step `n` of block `b` containing `k`. -/
theorem unifiedTightSolution_plays_at_asked_step (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R)
    {k b n : ℕ} (hk_blk : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (hbn : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).askedNext r = b)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.asked r b)) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let h := dep.host r
    let stH := tightHostStateAt dep lookahead c knobs w la h n
    σ.plays w la r k
      = if (w.speaker r).asked b < (w.speaker r).out k then
          playable la ((σ.states w la n).held h)
            (playAt (stepAsked cfg tp h stH ((w.clock h).read ((w.speaker r).asked b)) r
              ((w.speaker r).block b) ((w.speaker r).reported b)).plays k)
        else none := by
  intro σ w cfg tp h stH
  change k ∈ (w.speaker r).block b at hk_blk
  have hex : ∃ s, k < (w.speaker r).first ((σ.states w la s).askedNext r) := by
    refine ⟨n + 1, ?_⟩
    rw [askedNext_succ_of_asked σ w la he]
    unfold PlaybackDevice.block at hk_blk
    rw [List.mem_range'_1] at hk_blk
    have hlt : (w.speaker r).first b < (w.speaker r).first (b + 1) :=
      (w.speaker r).first_strictMono (Nat.lt_add_one b)
    omega
  unfold CodedSolution.plays
  rw [dite_eq_left hex]
  set s := Nat.find hex
  have hs : k < (w.speaker r).first ((σ.states w la s).askedNext r) := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs
    simp [CodedSolution.states, CodedState.start, State.start, (w.speaker r).first_zero] at hs
  set m' := s - 1
  have hsm' : s = m' + 1 := by omega
  have hprev : ¬ k < (w.speaker r).first ((σ.states w la m').askedNext r) :=
    Nat.find_min hex (by omega)
  rcases askedNext_succ σ w la m' r with heq | ⟨he', hinc⟩
  · rw [hsm', heq] at hs; exact absurd hs hprev
  · set b' := (σ.states w la m').askedNext r
    have hmem' : k ∈ (w.speaker r).block b' := by
      unfold PlaybackDevice.block; rw [List.mem_range'_1]; rw [hsm', hinc] at hs
      have hlt := (w.speaker r).first_strictMono (Nat.lt_add_one b'); omega
    have hb'_eq : b' = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := (List.mem_range'_1.mp hmem').2
        have h2 := (List.mem_range'_1.mp hk_blk).1
        have h3 : (w.speaker r).first (b' + 1) ≤ (w.speaker r).first b :=
          (w.speaker r).first_strictMono.monotone (Nat.add_one_le_of_lt hlt)
        have hlt_sub : (w.speaker r).first b' ≤ (w.speaker r).first (b' + 1) :=
          (w.speaker r).first_strictMono.monotone (Nat.le_succ b')
        omega
      · have h1 := (List.mem_range'_1.mp hk_blk).2
        have h2 := (List.mem_range'_1.mp hmem').1
        have h3 : (w.speaker r).first (b + 1) ≤ (w.speaker r).first b' :=
          (w.speaker r).first_strictMono.monotone (Nat.add_one_le_of_lt hgt)
        have hlt_sub : (w.speaker r).first b ≤ (w.speaker r).first (b + 1) :=
          (w.speaker r).first_strictMono.monotone (Nat.le_succ b)
        omega
    have hm'_eq : m' = n := asked_step_eq σ w la (hb'_eq ▸ rfl) (hb'_eq ▸ he') hbn he
    rw [hsm', hm'_eq]
    have hsend_plays : ∀ (h0 : H) (t0 : Time) (hd0 : Finset ℕ)
        (sends : List (H × AlgMsg H R ℝ × CodedSend)) (st0 : CodedState H R (AlgMsg H R ℝ)),
        (st0.sendAll w h0 t0 hd0 sends).plays = st0.plays := by
      intro h0 t0 hd0 sends
      induction sends with
      | nil => intro st0; rfl
      | cons _ _ ih => intro st0; exact ih _
    change ((σ.states w la n).step σ w la).plays r k = _
    unfold CodedState.step; rw [he]; dsimp only [CodedState.handle]
    rw [hsend_plays, ite_eq_left (⟨rfl, hk_blk⟩ : r = r ∧ k ∈ (w.speaker r).block b)]
    have hheld_eq : (σ.states w la n).held (w.host r)
        ∪ (Observation.asked (H := H) (R := R) (Msg := AlgMsg H R ℝ × CodedSend) r
            ((w.speaker r).block b) ((w.speaker r).reported b)).frames
        = (σ.states w la n).held h := by
      change (σ.states w la n).held h ∪ ∅ = _; exact Finset.union_empty _
    rw [hheld_eq]
    have hact_plays : (σ (w.host r) ((σ.states w la n).views (w.host r)
        ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k
        = playAt (stepAsked cfg tp h stH ((w.clock h).read ((w.speaker r).asked b)) r
            ((w.speaker r).block b) ((w.speaker r).reported b)).plays k := by
      change playAt ((runHostStep cfg tp h (((σ.states w la n).views h
          ++ [(⟨(w.clock h).read ((w.speaker r).asked b),
            .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩ :
              Event H R (AlgMsg H R ℝ × CodedSend))]).map toAlgEvent)).2.plays) k = _
      unfold runHostStep
      rw [List.map_append, List.foldl_append]
      rfl
    rw [hact_plays]

/-- Telescoping bound on cumulative upward level jumps:
`∑_{m < K} (L(m+1) - L m)⁺ ≤ M + ∑_{m < K} (L m - L(m+1))⁺` whenever `0 ≤ L m ≤ M`. -/
theorem telescoping_upward_jumps_le {L : ℕ → ℝ} {M : ℝ} (hL : ∀ m, 0 ≤ L m ∧ L m ≤ M) (K : ℕ) :
    ∑ m ∈ Finset.range K, max 0 (L (m + 1) - L m)
      ≤ M + ∑ m ∈ Finset.range K, max 0 (L m - L (m + 1)) := by
  have hdiff : ∀ m, max 0 (L (m + 1) - L m) - max 0 (L m - L (m + 1)) = L (m + 1) - L m := by
    intro m
    rcases le_total (L m) (L (m + 1)) with hle | hle
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hsum : ∑ m ∈ Finset.range K, (max 0 (L (m + 1) - L m) - max 0 (L m - L (m + 1)))
      = L K - L 0 := by
    simp only [hdiff]
    exact Finset.sum_range_sub L K
  rw [Finset.sum_sub_distrib] at hsum
  have h0 := (hL 0).1
  have hK := (hL K).2
  linarith

/-- Helper: `gridPoint gN maxLat j` is monotone in `j` when `0 < maxLat`. -/
private theorem gridPoint_mono_real {gN j₁ j₂ : ℕ} {maxLat : ℝ} (hmax : 0 < maxLat) (h12 : j₁ ≤ j₂) :
    gridPoint gN maxLat j₁ ≤ gridPoint gN maxLat j₂ := by
  unfold gridPoint
  change maxLat * (((j₁ : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((j₁ : ℝ) / ((max 1 gN : ℕ) : ℝ)))
    ≤ maxLat * (((j₂ : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((j₂ : ℝ) / ((max 1 gN : ℕ) : ℝ)))
  have hpos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
  have h1 : (j₁ : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ (j₂ : ℝ) / ((max 1 gN : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h12) hpos.le
  have h0 : 0 ≤ (j₁ : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hsq : ((j₁ : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((j₁ : ℝ) / ((max 1 gN : ℕ) : ℝ))
      ≤ ((j₂ : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((j₂ : ℝ) / ((max 1 gN : ℕ) : ℝ)) := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq hmax.le

/-- Helper: `gridPoint gN maxLat (min gN (gridBucket gN maxLat d))` lies in `[d, maxLat]`
whenever `d ≤ maxLat` and `0 < maxLat` (with `gN = max 1 latGrid`). -/
private theorem gridPoint_min_gridBucket_ge {latGrid : ℕ} {maxLat d : ℝ} (hmax : 0 < maxLat)
    (hd : d ≤ maxLat) :
    d ≤ gridPoint (max 1 latGrid) maxLat (min (max 1 latGrid) (gridBucket (max 1 latGrid) maxLat d)) := by
  set gN := max 1 latGrid
  have hgN_eq : max 1 gN = gN := max_eq_right (le_max_left 1 latGrid)
  have hgN_pos : (0 : ℝ) < (gN : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 latGrid))
  have hgp_top : gridPoint gN maxLat gN = maxLat := by
    unfold gridPoint; rw [hgN_eq]
    change maxLat * (((gN : ℝ) / (gN : ℝ)) * ((gN : ℝ) / (gN : ℝ))) = maxLat
    rw [div_self hgN_pos.ne']; ring
  unfold gridBucket
  rw [hgN_eq]
  by_cases h0 : d ≤ 0
  · have hd0 : AlgScalar.le d (s0 : ℝ) = true := decide_eq_true h0
    rw [ite_eq_left hd0, Nat.min_zero]
    unfold gridPoint; rw [hgN_eq]
    change d ≤ maxLat * ((((0 : ℕ) : ℝ) / (gN : ℝ)) * (((0 : ℕ) : ℝ) / (gN : ℝ)))
    simp [h0]
  · push Not at h0
    have hd0 : AlgScalar.le d (s0 : ℝ) = false := decide_eq_false (not_le.mpr h0)
    have hdm : AlgScalar.lt maxLat d = false := decide_eq_false (not_lt.mpr hd)
    rw [ite_eq_right (by simp [hd0]), ite_eq_right (by simp [hdm])]
    set frac : ℝ := Real.sqrt (d / maxLat)
    set raw : ℕ := AlgScalar.floorNat (frac * (gN : ℝ))
    have hfg_nn : 0 ≤ frac * (gN : ℝ) := mul_nonneg (Real.sqrt_nonneg _) hgN_pos.le
    have hraw_eq : raw = ⌊frac * (gN : ℝ)⌋₊ := by
      change (Int.floor (frac * (gN : ℝ))).toNat = _
      have hi0 : 0 ≤ Int.floor (frac * (gN : ℝ)) := Int.floor_nonneg.mpr hfg_nn
      have hcast : ((Int.floor (frac * (gN : ℝ))).toNat : ℝ) = (Int.floor (frac * (gN : ℝ)) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hi0
      exact ((Nat.floor_eq_iff hfg_nn).mpr ⟨by rw [hcast]; exact Int.floor_le _,
        by rw [hcast]; exact Int.lt_floor_add_one _⟩).symm
    by_cases hle : d ≤ gridPoint gN maxLat raw
    · have hdec : AlgScalar.le d (gridPoint gN maxLat raw) = true := decide_eq_true hle
      change d ≤ gridPoint gN maxLat (min gN (min gN (if AlgScalar.le d (gridPoint gN maxLat raw) = true then raw else raw + 1)))
      rw [ite_eq_left hdec]
      rcases le_total raw gN with hrg | hgr
      · rw [Nat.min_eq_right hrg, Nat.min_eq_right hrg]; exact hle
      · rw [Nat.min_eq_left hgr, Nat.min_self, hgp_top]; exact hd
    · push Not at hle
      have hdec : AlgScalar.le d (gridPoint gN maxLat raw) = false := decide_eq_false (not_le.mpr hle)
      change d ≤ gridPoint gN maxLat (min gN (min gN (if AlgScalar.le d (gridPoint gN maxLat raw) = true then raw else raw + 1)))
      rw [ite_eq_right (by rw [hdec]; exact Bool.false_ne_true)]
      rcases le_total (raw + 1) gN with hrg | hgr
      · rw [Nat.min_eq_right hrg, Nat.min_eq_right hrg]
        have hlt_raw : frac * (gN : ℝ) < ((raw + 1 : ℕ) : ℝ) := by
          rw [hraw_eq]; push_cast; exact Nat.lt_floor_add_one _
        have hfrac_lt : frac < ((raw + 1 : ℕ) : ℝ) / (gN : ℝ) := (lt_div_iff₀ hgN_pos).mpr hlt_raw
        have hsq : frac * frac ≤ (((raw + 1 : ℕ) : ℝ) / (gN : ℝ)) * (((raw + 1 : ℕ) : ℝ) / (gN : ℝ)) := by
          nlinarith [Real.sqrt_nonneg (d / maxLat)]
        have hsq_eq : frac * frac = d / maxLat := Real.mul_self_sqrt (div_nonneg h0.le hmax.le)
        rw [hsq_eq] at hsq
        unfold gridPoint; rw [hgN_eq]
        change d ≤ maxLat * ((((raw + 1 : ℕ) : ℝ) / (gN : ℝ)) * (((raw + 1 : ℕ) : ℝ) / (gN : ℝ)))
        have := mul_le_mul_of_nonneg_left hsq hmax.le
        rwa [mul_div_cancel₀ d hmax.ne'] at this
      · rw [Nat.min_eq_left hgr, Nat.min_self, hgp_top]; exact hd

/-- **Hysteresis dichotomy (`chooseLevelsHystRaw_smooth_or_jump`):** whenever `prevLevels ≠ []` and
`0 < maxLat`, `chooseLevelsHystRaw` EITHER moves every speaker by at most `smoothGate = (1/2) * lqrGateFrac * syncErrGate`
(zero LQR guard trips!), OR triggers a genuine large-jump round where
`jumpThresh < evalBayesErmScore Lold - evalBayesErmScore Lnew`. -/
theorem chooseLevelsHystRaw_smooth_or_jump (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hprev : prevLevels ≠ [])
    (hmax : 0 < p.knobs.maxLat) (hsg : 0 ≤ (1 / 2 : ℝ) * (p.knobs.lqrGateFrac * p.syncErrGate))
    (hu_nn : 0 ≤ p.knobs.speedBound) (hdur_nn : 0 ≤ p.knobs.ermRoundDur) :
    let kn := p.knobs
    let gN := max 1 kn.latGrid
    let Lnew := chooseBayesErm cfg p edges tgtLat winStats
    let Lold : Fin R → ℝ := fun r =>
      gridPoint gN kn.maxLat
        (gridFloorIdx gN kn.maxLat (sMax s0 (sMin (assocGet prevLevels r s0) kn.maxLat)))
    let Lch := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
    let probTab : Fin R → List ℝ := fun r =>
      speakerCombMissProb cfg p edges tgtLat r (winStats r)
    let smoothGate := sMul (sQ 1 2) (sMul kn.lqrGateFrac p.syncErrGate)
    let jumpThresh := sMul (AlgScalar.ofNat (max 1 R))
      (sMul p.weights.missed (sMul cfg.rate kn.speedBound))
    (∀ r : Fin R, |Lch r - Lold r| ≤ smoothGate)
      ∨ jumpThresh < evalBayesErmScore cfg p probTab tgtLat Lold
          - evalBayesErmScore cfg p probTab tgtLat Lnew := by
  intro kn gN Lnew Lold Lch probTab smoothGate jumpThresh
  have hne_emp : prevLevels.isEmpty = false := by cases prevLevels with | nil => exact absurd rfl hprev | cons _ _ => rfl
  have hLch_eq : Lch =
      let maxDelta := (List.finRange R).foldl (fun acc r =>
        sMax acc (AlgScalar.abs (sSub (Lnew r) (Lold r)))) s0
      if AlgScalar.le maxDelta smoothGate then Lnew
      else
        let scoreOld := evalBayesErmScore cfg p probTab tgtLat Lold
        let scoreNew := evalBayesErmScore cfg p probTab tgtLat Lnew
        if AlgScalar.lt jumpThresh (sSub scoreOld scoreNew) then Lnew
        else
          let maxStep := sMin smoothGate (sMul (sMul (sQ 1 2) kn.speedBound) kn.ermRoundDur)
          let Lstep : Fin R → ℝ := fun r =>
            let d := sSub (Lnew r) (Lold r)
            if AlgScalar.lt maxStep (AlgScalar.abs d) then
              if AlgScalar.le s0 d then
                gridPoint gN kn.maxLat (gridFloorIdx gN kn.maxLat (sAdd (Lold r) maxStep))
              else
                gridPoint gN kn.maxLat (min gN (gridBucket gN kn.maxLat (sSub (Lold r) maxStep)))
            else Lnew r
          if AlgScalar.le (evalBayesErmScore cfg p probTab tgtLat Lstep) scoreOld then Lstep else Lold := by
    dsimp only [Lch]; unfold chooseLevelsHystRaw; rw [hne_emp]; rfl
  set maxDelta := (List.finRange R).foldl (fun acc r =>
    sMax acc (AlgScalar.abs (sSub (Lnew r) (Lold r)))) s0
  by_cases hsm : AlgScalar.le maxDelta smoothGate = true
  · left
    rw [hLch_eq]; dsimp only; rw [ite_eq_left hsm]
    have hmd_le : maxDelta ≤ smoothGate := of_decide_eq_true hsm
    have hfold_ge : ∀ (ls : List (Fin R)) (init : ℝ) (r : Fin R),
        r ∈ ls → |Lnew r - Lold r| ≤ ls.foldl (fun acc q => max acc |Lnew q - Lold q|) init := by
      intro ls
      induction ls with
      | nil => intro _ _ hr; cases hr
      | cons a tl ih =>
          intro init r hr
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hr with rfl | htl
          · have hmono : ∀ (ms : List (Fin R)) (x : ℝ),
                x ≤ ms.foldl (fun acc q => max acc |Lnew q - Lold q|) x := by
              intro ms
              induction ms with
              | nil => intro x; exact le_rfl
              | cons b rest ihm => intro x; exact (le_max_left x _).trans (ihm _)
            exact (le_max_right init _).trans (hmono tl _)
          · exact ih _ r htl
    intro r
    exact (hfold_ge (List.finRange R) 0 r (List.mem_finRange r)).trans hmd_le
  · have hsmf : AlgScalar.le maxDelta smoothGate = false := Bool.eq_false_iff.mpr hsm
    set scoreOld := evalBayesErmScore cfg p probTab tgtLat Lold
    set scoreNew := evalBayesErmScore cfg p probTab tgtLat Lnew
    by_cases hjmp : AlgScalar.lt jumpThresh (sSub scoreOld scoreNew) = true
    · right; exact of_decide_eq_true hjmp
    · left
      have hjmpf : AlgScalar.lt jumpThresh (sSub scoreOld scoreNew) = false := Bool.eq_false_iff.mpr hjmp
      rw [hLch_eq]; dsimp only
      rw [ite_eq_right (by simp [hsmf]), ite_eq_right (by simp [hjmpf])]
      have hsg' : 0 ≤ smoothGate := by
        change 0 ≤ (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * (kn.lqrGateFrac * p.syncErrGate)
        norm_num; linarith
      set maxStep := sMin smoothGate (sMul (sMul (sQ 1 2) kn.speedBound) kn.ermRoundDur)
      have hms_le : maxStep ≤ smoothGate := min_le_left _ _
      have hms_nn : 0 ≤ maxStep := le_min hsg' (by
        change 0 ≤ ((((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * kn.speedBound) * kn.ermRoundDur
        norm_num; nlinarith)
      split_ifs with hst
      · intro r
        dsimp only
        set d := sSub (Lnew r) (Lold r)
        by_cases hgt : AlgScalar.lt maxStep (AlgScalar.abs d) = true
        · rw [ite_eq_left hgt]
          set jOld := gridFloorIdx gN kn.maxLat (sMax s0 (sMin (assocGet prevLevels r s0) kn.maxLat))
          have hgN_eq : max 1 gN = gN := max_eq_right (le_max_left 1 kn.latGrid)
          have hjOld_le : jOld ≤ gN := by
            unfold jOld gridFloorIdx; rw [hgN_eq]; dsimp only
            split_ifs
            · exact Nat.min_le_left _ _
            · exact (Nat.sub_le _ 1).trans (Nat.min_le_left _ _)
          have hLold_le : Lold r ≤ kn.maxLat := by
            have hgN_pos : (0 : ℝ) < (gN : ℝ) :=
              Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kn.latGrid))
            have htop : gridPoint gN kn.maxLat gN = kn.maxLat := by
              unfold gridPoint; rw [hgN_eq]
              change kn.maxLat * (((gN : ℝ) / (gN : ℝ)) * ((gN : ℝ) / (gN : ℝ))) = kn.maxLat
              rw [div_self hgN_pos.ne']; ring
            exact (gridPoint_mono_real hmax hjOld_le).trans htop.le
          have hLold_nn : 0 ≤ Lold r := by
            unfold Lold gridPoint
            have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
            have hf0 : 0 ≤ (jOld : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
            exact mul_nonneg hmax.le (mul_nonneg hf0 hf0)
          by_cases hd0 : AlgScalar.le s0 d = true
          · rw [ite_eq_left hd0]
            set jUp := gridFloorIdx gN kn.maxLat (sAdd (Lold r) maxStep)
            have hup_le : gridPoint gN kn.maxLat jUp ≤ Lold r + maxStep := by
              unfold jUp gridFloorIdx; rw [hgN_eq]; dsimp only
              split_ifs with h1
              · exact of_decide_eq_true h1
              · set jj := min gN (gridBucket gN kn.maxLat (sAdd (Lold r) maxStep))
                cases hjj : jj with
                | zero =>
                    unfold gridPoint; rw [hgN_eq]
                    change kn.maxLat * ((((0 : ℕ) : ℝ) / (gN : ℝ)) * (((0 : ℕ) : ℝ) / (gN : ℝ))) ≤ _
                    simp; linarith
                | succ m =>
                    have hm_le : m ≤ gN := by
                      have : jj ≤ gN := Nat.min_le_left _ _; omega
                    rcases le_or_gt (Lold r + maxStep) kn.maxLat with hlt_max | hgt_m
                    · have hgb_le_gN : gridBucket gN kn.maxLat (Lold r + maxStep) ≤ gN := by
                        unfold gridBucket; rw [hgN_eq]; dsimp only
                        by_cases h0' : Lold r + maxStep ≤ 0
                        · have h0t : AlgScalar.le (Lold r + maxStep) (s0 : ℝ) = true := decide_eq_true h0'
                          rw [ite_eq_left h0t]; exact Nat.zero_le _
                        · push Not at h0'
                          have hn0 : AlgScalar.le (Lold r + maxStep) (s0 : ℝ) = false :=
                            decide_eq_false (not_le.mpr h0')
                          have htm : AlgScalar.lt kn.maxLat (Lold r + maxStep) = false :=
                            decide_eq_false (not_lt.mpr hlt_max)
                          rw [ite_eq_right (by rw [hn0]; exact Bool.false_ne_true),
                            ite_eq_right (by rw [htm]; exact Bool.false_ne_true)]
                          exact Nat.min_le_left _ _
                      have hgb_eq : gridBucket gN kn.maxLat (Lold r + maxStep) = m + 1 := by
                        have h1' : min gN (gridBucket gN kn.maxLat (Lold r + maxStep)) = m + 1 := hjj
                        rwa [Nat.min_eq_right hgb_le_gN] at h1'
                      have hx_pos : 0 < Lold r + maxStep := by
                        by_contra hnp; push Not at hnp
                        have hgb0 : gridBucket gN kn.maxLat (Lold r + maxStep) = 0 := by
                          unfold gridBucket; rw [hgN_eq]
                          have hnt : AlgScalar.le (Lold r + maxStep) (s0 : ℝ) = true := decide_eq_true hnp
                          rw [ite_eq_left hnt]
                        omega
                      unfold gridBucket at hgb_eq; rw [hgN_eq] at hgb_eq
                      have hn0 : AlgScalar.le (Lold r + maxStep) (s0 : ℝ) = false :=
                        decide_eq_false (not_le.mpr hx_pos)
                      have htm : AlgScalar.lt kn.maxLat (Lold r + maxStep) = false :=
                        decide_eq_false (not_lt.mpr hlt_max)
                      rw [ite_eq_right (by rw [hn0]; exact Bool.false_ne_true),
                        ite_eq_right (by rw [htm]; exact Bool.false_ne_true)] at hgb_eq
                      set raw := AlgScalar.floorNat (Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ))
                      have hfg_nn : 0 ≤ Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ) :=
                        mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
                      have hraw_eq : raw = ⌊Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ)⌋₊ := by
                        change (Int.floor _).toNat = _
                        have hi0 : 0 ≤ Int.floor (Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ)) :=
                          Int.floor_nonneg.mpr hfg_nn
                        have hcast : ((Int.floor (Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ))).toNat : ℝ)
                            = (Int.floor (Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ)) : ℝ) := by
                          exact_mod_cast Int.toNat_of_nonneg hi0
                        exact ((Nat.floor_eq_iff hfg_nn).mpr ⟨by rw [hcast]; exact Int.floor_le _,
                          by rw [hcast]; exact Int.lt_floor_add_one _⟩).symm
                      have hgN_pos : (0 : ℝ) < (gN : ℝ) :=
                        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kn.latGrid))
                      have hraw_le : gridPoint gN kn.maxLat raw ≤ Lold r + maxStep := by
                        have hfl : (raw : ℝ) ≤ Real.sqrt ((Lold r + maxStep) / kn.maxLat) * (gN : ℝ) := by
                          rw [hraw_eq]; exact Nat.floor_le hfg_nn
                        have hdiv : (raw : ℝ) / (gN : ℝ) ≤ Real.sqrt ((Lold r + maxStep) / kn.maxLat) :=
                          (div_le_iff₀ hgN_pos).mpr hfl
                        have hsq : ((raw : ℝ) / (gN : ℝ)) * ((raw : ℝ) / (gN : ℝ))
                            ≤ (Lold r + maxStep) / kn.maxLat := by
                          have hsq1 : ((raw : ℝ) / (gN : ℝ)) * ((raw : ℝ) / (gN : ℝ))
                              ≤ Real.sqrt ((Lold r + maxStep) / kn.maxLat)
                                * Real.sqrt ((Lold r + maxStep) / kn.maxLat) := by
                            nlinarith [div_nonneg (Nat.cast_nonneg raw) hgN_pos.le]
                          rwa [Real.mul_self_sqrt (div_nonneg hx_pos.le hmax.le)] at hsq1
                        unfold gridPoint; rw [hgN_eq]
                        have := mul_le_mul_of_nonneg_left hsq hmax.le
                        rwa [mul_div_cancel₀ (Lold r + maxStep) hmax.ne'] at this
                      change min gN (if AlgScalar.le (Lold r + maxStep) (gridPoint gN kn.maxLat raw) = true
                        then raw else raw + 1) = m + 1 at hgb_eq
                      by_cases hrl : AlgScalar.le (Lold r + maxStep) (gridPoint gN kn.maxLat raw) = true
                      · rw [ite_eq_left hrl] at hgb_eq
                        have : m ≤ raw := by omega
                        exact (gridPoint_mono_real hmax this).trans hraw_le
                      · rw [ite_eq_right hrl] at hgb_eq
                        have : m ≤ raw := by omega
                        exact (gridPoint_mono_real hmax this).trans hraw_le
                    · have hgN_pos : (0 : ℝ) < (gN : ℝ) :=
                        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kn.latGrid))
                      have htop : gridPoint gN kn.maxLat gN = kn.maxLat := by
                        unfold gridPoint; rw [hgN_eq]
                        change kn.maxLat * (((gN : ℝ) / (gN : ℝ)) * ((gN : ℝ) / (gN : ℝ))) = kn.maxLat
                        rw [div_self hgN_pos.ne']; ring
                      exact ((gridPoint_mono_real hmax hm_le).trans htop.le).trans hgt_m.le
            have hup_ge : Lold r ≤ gridPoint gN kn.maxLat jUp := by
              have hjOld_le_up : jOld ≤ jUp := by
                have hbuck : jOld ≤ min gN (gridBucket gN kn.maxLat (sAdd (Lold r) maxStep)) := by
                  have hge : Lold r + maxStep ≤ gridPoint gN kn.maxLat
                      (min gN (gridBucket gN kn.maxLat (Lold r + maxStep))) ∨ kn.maxLat < Lold r + maxStep := by
                    rcases le_or_gt (Lold r + maxStep) kn.maxLat with hle | hgt
                    · exact Or.inl (gridPoint_min_gridBucket_ge hmax hle)
                    · exact Or.inr hgt
                  rcases hge with hge | hgt
                  · by_contra hlt; push Not at hlt
                    have hstrict : gridPoint gN kn.maxLat
                        (min gN (gridBucket gN kn.maxLat (Lold r + maxStep))) < gridPoint gN kn.maxLat jOld := by
                      unfold gridPoint; rw [hgN_eq]
                      have hgN_pos : (0 : ℝ) < (gN : ℝ) :=
                        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kn.latGrid))
                      have h1 : ((min gN (gridBucket gN kn.maxLat (Lold r + maxStep)) : ℕ) : ℝ) / (gN : ℝ)
                          < (jOld : ℝ) / (gN : ℝ) := div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hgN_pos
                      have h0 : 0 ≤ ((min gN (gridBucket gN kn.maxLat (Lold r + maxStep)) : ℕ) : ℝ) / (gN : ℝ) :=
                        div_nonneg (Nat.cast_nonneg _) hgN_pos.le
                      change kn.maxLat * (_ * _) < kn.maxLat * (_ * _)
                      have hsq : (((min gN (gridBucket gN kn.maxLat (Lold r + maxStep)) : ℕ) : ℝ) / (gN : ℝ))
                          * (((min gN (gridBucket gN kn.maxLat (Lold r + maxStep)) : ℕ) : ℝ) / (gN : ℝ))
                          < ((jOld : ℝ) / (gN : ℝ)) * ((jOld : ℝ) / (gN : ℝ)) := by nlinarith
                      exact mul_lt_mul_of_pos_left hsq hmax
                    have : Lold r = gridPoint gN kn.maxLat jOld := rfl
                    linarith
                  · have hgb_top : gridBucket gN kn.maxLat (Lold r + maxStep) = gN + 1 := by
                      unfold gridBucket; rw [hgN_eq]
                      have hpos_sum : 0 < Lold r + maxStep := lt_trans hmax hgt
                      have hn0 : AlgScalar.le (Lold r + maxStep) (s0 : ℝ) = false :=
                        decide_eq_false (not_le.mpr hpos_sum)
                      have htm : AlgScalar.lt kn.maxLat (Lold r + maxStep) = true := decide_eq_true hgt
                      rw [ite_eq_right (by rw [hn0]; exact Bool.false_ne_true), ite_eq_left htm]
                    change jOld ≤ min gN (gridBucket gN kn.maxLat (Lold r + maxStep))
                    rw [hgb_top, Nat.min_eq_left (Nat.le_succ gN)]; exact hjOld_le
                unfold jUp gridFloorIdx; rw [hgN_eq]; dsimp only
                split_ifs with h1
                · exact hbuck
                · by_cases heq : jOld = min gN (gridBucket gN kn.maxLat (sAdd (Lold r) maxStep))
                  · exfalso; apply h1; rw [← heq]
                    exact decide_eq_true (by change Lold r ≤ Lold r + maxStep; linarith)
                  · omega
              exact gridPoint_mono_real hmax hjOld_le_up
            change |gridPoint gN kn.maxLat jUp - Lold r| ≤ smoothGate
            rw [abs_le]; constructor <;> linarith
          · rw [ite_eq_right hd0]
            set jDn := min gN (gridBucket gN kn.maxLat (sSub (Lold r) maxStep))
            have hdn_ge : Lold r - maxStep ≤ gridPoint gN kn.maxLat jDn :=
              gridPoint_min_gridBucket_ge hmax (by linarith)
            have hdn_le : gridPoint gN kn.maxLat jDn ≤ Lold r := by
              have hjDn_le : jDn ≤ jOld := by
                have hgb_le : gridBucket gN kn.maxLat (sSub (Lold r) maxStep) ≤ jOld := by
                  unfold gridBucket; rw [hgN_eq]; dsimp only
                  by_cases hneg : Lold r - maxStep ≤ 0
                  · have hnt : AlgScalar.le (sSub (Lold r) maxStep) (s0 : ℝ) = true := decide_eq_true hneg
                    rw [ite_eq_left hnt]; exact Nat.zero_le _
                  · push Not at hneg
                    have hnf : AlgScalar.le (sSub (Lold r) maxStep) (s0 : ℝ) = false :=
                      decide_eq_false (not_le.mpr hneg)
                    have hmf : AlgScalar.lt kn.maxLat (sSub (Lold r) maxStep) = false :=
                      decide_eq_false (not_lt.mpr (by change Lold r - maxStep ≤ kn.maxLat; linarith))
                    rw [ite_eq_right (by rw [hnf]; exact Bool.false_ne_true),
                      ite_eq_right (by rw [hmf]; exact Bool.false_ne_true)]
                    have hraw_le_old : AlgScalar.floorNat
                        (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)) ≤ jOld := by
                      have hgN_pos : (0 : ℝ) < (gN : ℝ) :=
                        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kn.latGrid))
                      have hfg_nn : 0 ≤ Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ) :=
                        mul_nonneg (Real.sqrt_nonneg _) hgN_pos.le
                      have hfl_eq : AlgScalar.floorNat (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ))
                          = ⌊Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)⌋₊ := by
                        change (Int.floor _).toNat = _
                        have hi0 : 0 ≤ Int.floor (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)) :=
                          Int.floor_nonneg.mpr hfg_nn
                        have hcast : ((Int.floor (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ))).toNat : ℝ)
                            = (Int.floor (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)) : ℝ) := by
                          exact_mod_cast Int.toNat_of_nonneg hi0
                        exact ((Nat.floor_eq_iff hfg_nn).mpr ⟨by rw [hcast]; exact Int.floor_le _,
                          by rw [hcast]; exact Int.lt_floor_add_one _⟩).symm
                      rw [hfl_eq]
                      have hsub_le : (Lold r - maxStep) / kn.maxLat ≤ ((jOld : ℝ) / (gN : ℝ)) ^ 2 := by
                        have h1 : Lold r - maxStep ≤ Lold r := by linarith
                        have h2 : Lold r = kn.maxLat * (((jOld : ℝ) / (gN : ℝ)) * ((jOld : ℝ) / (gN : ℝ))) := by
                          unfold Lold gridPoint; rw [hgN_eq]; rfl
                        rw [div_le_iff₀ hmax]; nlinarith
                      have hsqrt_le : Real.sqrt ((Lold r - maxStep) / kn.maxLat) ≤ (jOld : ℝ) / (gN : ℝ) := by
                        rw [Real.sqrt_le_left (div_nonneg (Nat.cast_nonneg _) hgN_pos.le)]; exact hsub_le
                      have hmul : Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ) ≤ (jOld : ℝ) :=
                        (le_div_iff₀ hgN_pos).mp hsqrt_le
                      exact Nat.le_of_lt_succ ((Nat.floor_lt hfg_nn).mpr (by push_cast; linarith))
                    split_ifs with hchk
                    · exact (Nat.min_le_right _ _).trans hraw_le_old
                    · by_cases hlt : AlgScalar.floorNat
                          (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)) < jOld
                      · exact (Nat.min_le_right _ _).trans (Nat.succ_le_of_lt hlt)
                      · have heq : AlgScalar.floorNat
                            (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)) = jOld := by omega
                        exfalso; apply hchk
                        change AlgScalar.le (Lold r - maxStep)
                          (gridPoint gN kn.maxLat
                            (AlgScalar.floorNat (Real.sqrt ((Lold r - maxStep) / kn.maxLat) * (gN : ℝ)))) = true
                        rw [heq]
                        exact decide_eq_true (by change Lold r - maxStep ≤ Lold r; linarith)
                exact (Nat.min_le_right _ _).trans hgb_le
              exact gridPoint_mono_real hmax hjDn_le
            change |gridPoint gN kn.maxLat jDn - Lold r| ≤ smoothGate
            rw [abs_le]; constructor <;> linarith
        · rw [ite_eq_right hgt]
          have hle : |d| ≤ maxStep := not_lt.mp fun h => hgt (decide_eq_true h)
          exact hle.trans hms_le
      · intro r; simp only [sub_self, abs_zero]; exact hsg'

/-- **Smooth downward-drain step bound (`chooseLevelsHyst_down_step_le`):**
whenever `prevLevels ≠ []`, `allowDownwardJump cfg p = false`, and `0 < maxLat`, every speaker's
level drops by at most `maxStep ≤ (1/2) * u * ermRoundDur` relative to its previous level `Lold r`! -/
theorem chooseLevelsHyst_down_step_le (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) {prevLevels : List (Fin R × ℝ)}
    (hne : prevLevels ≠ []) (hnot_adj : allowDownwardJump cfg p = false)
    (hmax : 0 < p.knobs.maxLat)
    (hstep_nn : 0 ≤ sMin (sMul (sQ 1 2) (sMul p.knobs.lqrGateFrac p.syncErrGate))
      (sMul (sMul (sQ 1 2) p.knobs.speedBound) p.knobs.ermRoundDur)) :
    let kn := p.knobs
    let gN := max 1 kn.latGrid
    let Lold : Fin R → ℝ := fun r =>
      gridPoint gN kn.maxLat
        (gridFloorIdx gN kn.maxLat (sMax s0 (sMin (assocGet prevLevels r s0) kn.maxLat)))
    let maxStep : ℝ := sMin (sMul (sQ 1 2) (sMul kn.lqrGateFrac p.syncErrGate))
      (sMul (sMul (sQ 1 2) kn.speedBound) kn.ermRoundDur)
    ∀ r : Fin R, Lold r - chooseLevelsHyst cfg p edges tgtLat winStats prevLevels r ≤ maxStep := by
  intro kn gN Lold maxStep r
  have hne_emp : prevLevels.isEmpty = false := by
    cases prevLevels with | nil => exact absurd rfl hne | cons _ _ => rfl
  unfold chooseLevelsHyst
  simp only [hne_emp, hnot_adj, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  set oldMax : ℝ := (List.finRange R).foldl (fun acc r' => sMax acc (Lold r')) s0
  set jFloor : ℕ := min gN (gridBucket gN kn.maxLat (sSub oldMax maxStep))
  set downFloor : ℝ := gridPoint gN kn.maxLat jFloor
  have hfold_ge : Lold r ≤ oldMax := by
    have haux : ∀ (l : List (Fin R)) (init : ℝ), r ∈ l →
        Lold r ≤ l.foldl (fun acc r' => sMax acc (Lold r')) init := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
          intro init h
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp h with rfl | htl
          · have hmono : ∀ (xs : List (Fin R)) (acc : ℝ),
                acc ≤ xs.foldl (fun b r' => sMax b (Lold r')) acc := by
              intro xs; induction xs with
              | nil => intro acc; exact le_rfl
              | cons y ys ihy =>
                  intro acc; simp only [List.foldl_cons]
                  exact (le_max_left acc (Lold y)).trans (ihy _)
            exact (le_max_right init (Lold r)).trans (hmono tl _)
          · exact ih _ htl
    exact haux (List.finRange R) s0 (List.mem_finRange r)
  have holdMax_le : oldMax ≤ kn.maxLat := by
    have hgN_eq : max 1 gN = gN := max_eq_right (le_max_left 1 kn.latGrid)
    have hgN_pos : (0 : ℝ) < (gN : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kn.latGrid))
    have htop : gridPoint gN kn.maxLat gN = kn.maxLat := by
      unfold gridPoint; rw [hgN_eq]
      change kn.maxLat * (((gN : ℝ) / (gN : ℝ)) * ((gN : ℝ) / (gN : ℝ))) = kn.maxLat
      rw [div_self hgN_pos.ne']; ring
    have hLold_le : ∀ r' : Fin R, Lold r' ≤ kn.maxLat := fun r' => by
      have hj_le : gridFloorIdx gN kn.maxLat (sMax s0 (sMin (assocGet prevLevels r' s0) kn.maxLat)) ≤ gN := by
        unfold gridFloorIdx; rw [hgN_eq]; dsimp only
        split_ifs
        · exact Nat.min_le_left _ _
        · exact (Nat.sub_le _ 1).trans (Nat.min_le_left _ _)
      exact (gridPoint_mono_real hmax hj_le).trans htop.le
    have haux : ∀ (l : List (Fin R)) (init : ℝ), init ≤ kn.maxLat →
        l.foldl (fun acc r' => sMax acc (Lold r')) init ≤ kn.maxLat := by
      intro l; induction l with
      | nil => intro init hi; exact hi
      | cons hd tl ih =>
          intro init hi; simp only [List.foldl_cons]
          exact ih _ (max_le hi (hLold_le hd))
    exact haux (List.finRange R) s0 hmax.le
  have hsub_le : oldMax - maxStep ≤ downFloor :=
    gridPoint_min_gridBucket_ge hmax (by linarith)
  have hch_ge_fl : downFloor
      ≤ sMax (chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels r) downFloor :=
    le_max_right _ _
  linarith

end AlgPlayedAndMutePathwise

end Unisono.Solutions.Tight
