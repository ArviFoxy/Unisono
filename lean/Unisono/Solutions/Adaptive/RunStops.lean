/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunCounts

/-!
# The playback stops once for a late block

A capture block that is late mutes about as many output samples as it has frames, but the playback
of the algorithm stops for it only once. A stop is a played sample followed by a muted one. The
sample after a stop needs a frame that the host does not hold, the first one past the lookahead of
the played position. The host holds the frames of a capture block all at once, and after a muted
sample the playback resumes at least a full step past the position played last. So a second stop
for the same block would need the block to lie both ahead of and behind the lookahead of the
position played before it.

* `held_of_plays`: the host holds every frame within the lookahead of a played position.
* `StopsAt`, `stop_charged`: what a stop is charged to.
* `run_card_stops_le`: the stops number at most the samples muted for another cause, plus one for
  each record that is late at its own level.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-- A position that is playable has every frame within the lookahead held. -/
theorem mem_of_playable_eq_some {la : ℕ+} {S : Finset ℕ} {o : Option ℝ} {x : ℝ}
    (h : playable la S o = some x) {j : ℕ} (hj : |(j : ℝ) - x| < (la : ℕ)) : j ∈ S := by
  cases o with
  | none => simp [playable] at h
  | some y =>
    unfold playable at h
    dsimp only at h
    split_ifs at h with hc
    obtain rfl : y = x := Option.some.inj h
    exact hc.2 j hj

/-! ## The stops of a run -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-- **The host holds every frame within the lookahead of a played position** (`held_of_plays`),
at the step that handles the request of the block of the sample. -/
theorem held_of_plays (hreq : RunRequests m w la c u adaptTime r B n) {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) {j : ℕ}
    (hj : |(j : ℝ) - x| < (la : ℕ)) :
    j ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).held (w.host r) := by
  rw [plays_eq_at_asked_step _ w la (hreq k).1 (hreq k).2.1 (hreq k).2.2] at hx
  split_ifs at hx with ht
  exact mem_of_playable_eq_some hx hj

/-- **What a stop of the playback is charged to** (`StopsAt`): speaker `r` plays sample `k` at a
position `x`; a frame `j` of capture block `s`, at least the lookahead past `x` and less than a
full step `1 + u` more, is not held when the request of sample `k + 1` is handled; and the host
computes no position for sample `k + 1`. -/
def StopsAt (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (k s : ℕ) : Prop :=
  ∃ (x : ℝ) (j : ℕ), (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x
    ∧ j / (ToldConfig.ofTold m).capBlock = s
    ∧ x + ((la : ℕ) : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) < x + 1 + u + ((la : ℕ) : ℝ)
    ∧ j ∉ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n (k + 1))).held
      (w.host r)
    ∧ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n (k + 1))
      (B (k + 1)) (k + 1)).1 = some (k, x)

/-- **A stop without another cause is charged to a record that is late at its own level**
(`stop_charged`): to the block of the first frame past the lookahead of the played position. -/
theorem stop_charged (hw : Devices m f d w) (hreq : RunRequests m w la c u adaptTime r B n)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {k M : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hmute : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = none)
    (hno : ¬ MutedOther m w la c u adaptTime r (B (k + 1)) (n (k + 1)) (k + 1) M)
    (hM : n (k + 1) + 1 ≤ M) :
    ∃ y ∈ netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la M r,
      blockLateAt y.level
          (y.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r) = true
        ∧ StopsAt m w la c u adaptTime r B n k y.block := by
  obtain ⟨hkb, hbk, hek⟩ := hreq (k + 1)
  rcases muted_other_or_late hw la c u adaptTime hkb hbk hek hmute hM with
    hoth | ⟨y, hy, hl, j, hjb, hjc, hjh⟩
  · exact absurd hoth hno
  have hrun := algorithm_gapRun m w la c u adaptTime r hreq
  have hpost := run_post_of_plays m w la c adaptTime hreq hu0 hx
  obtain ⟨hg1, hg2, hg3⟩ := paramsOfTold_gains m la c u adaptTime
  have hc := stepAskedCand_eq_gapCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
    w la r (n (k + 1)) (B (k + 1)) (k + 1)
  rw [stepAskedPre_succ _ _ w la (hreq k).1 (hreq k).2.1 (hreq k).2.2 hkb hbk hek, hg1, hg2,
    hg3] at hc
  rw [hc] at hjc
  have habs := abs_le.1 (abs_gapCand_succ_sub_le (h := optGainE c m.rate)
    (g := optGain c m.rate) hu0 (stepAskedTargetAt (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime) w la r (n (k + 1)) (B (k + 1)) (k + 1)) hpost)
  have hjc' := abs_lt.1 hjc
  have hsub := codedSolution_held_mono (adaptiveCodedSolutionOfTold m la c u adaptTime) w la
    (w.host r) (hreq.step_mono (Nat.le_succ k))
  refine ⟨y, hy, hl, x, j, hx, hjb, ?_, by linarith [hjc'.2, habs.2], hjh, ?_⟩
  · -- the frame is past the lookahead of the played position
    by_contra hlt
    push Not at hlt
    exact hjh (hsub (held_of_plays hreq hx
      (abs_lt.2 ⟨by linarith [hjc'.1, habs.1], by linarith⟩)))
  · -- the host computes no position for the next sample
    have hs := hrun.succ k
    rw [hs, gapStep_of_not]
    · exact hpost
    · intro hgd
      unfold askedGuard at hgd
      simp only [Bool.and_eq_true] at hgd
      have hpl := ((candPlayable_eq_true_iff _ _ _).1 hgd.1.2).2 j hjc
      exact hjh ((hostStateAt_held_subset (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la (n (k + 1)) (w.host r)).2 j hpl)

open Classical in
/-- **The stops of a run, counted** (`run_card_stops_le`). Among the first `N` samples of speaker
`r`, with the requests of the samples after them handled before step `M`, those that are played
while the next sample is not number at most those whose next sample is muted for another cause
(`MutedOther`), plus one for each record made before step `M` that is late at its own level. -/
theorem run_card_stops_le (hw : Devices m f d w) (hreq : RunRequests m w la c u adaptTime r B n)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {N M : ℕ} (hM : ∀ k < N, n (k + 1) + 1 ≤ M) :
    ((Finset.range N).filter fun k =>
        ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome = true
          ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = none).card
      ≤ ((Finset.range N).filter fun k =>
          MutedOther m w la c u adaptTime r (B (k + 1)) (n (k + 1)) (k + 1) M).card
        + lateOwnCount m w la c u adaptTime M r := by
  classical
  set lateList := (netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la M r).filter
    fun x => blockLateAt x.level
      (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r) with hlateList
  set C : Finset ℕ := (lateList.map BlockRec.block).toFinset with hC
  have hCcard : C.card ≤ lateList.length :=
    (List.toFinset_card_le _).trans_eq (List.length_map _)
  refine (card_filter_le_of_fibers (Finset.range N) _ _ C 1
    (StopsAt m w la c u adaptTime r B n) ?_ ?_).trans
    (Nat.add_le_add_left ((Nat.one_mul _).le.trans hCcard) _)
  · intro k hk hstop hno
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hstop.1
    obtain ⟨y, hy, hl, hrel⟩ := stop_charged hw hreq hu0 hu1 hx hstop.2 hno
      (hM k (Finset.mem_range.1 hk))
    refine ⟨y.block, ?_, hrel⟩
    rw [hC, List.mem_toFinset]
    exact List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, hl⟩, rfl⟩
  · rintro s - k₁ - k₂ - h12 hstop₁ - ⟨x₁, j₁, hx₁, hs₁, hlo₁, hhi₁, -, hp₁⟩ -
      - ⟨x₂, j₂, hx₂, hs₂, hlo₂, -, hnh₂, -⟩
    by_contra hcon
    have hk : k₁ + 2 ≤ k₂ := by
      by_contra h'
      obtain rfl : k₂ = k₁ + 1 := by omega
      rw [hstop₁.2] at hx₂
      cases hx₂
    have hrun := algorithm_gapRun m w la c u adaptTime r hreq
    have hpost₂ := run_post_of_plays m w la c adaptTime hreq hu0 hx₂
    have hge : x₁ + 1 + u ≤ x₂ := hrun.resume_ge hu0 hu1 hp₁ hk hpost₂
    have hx₂0 : 0 ≤ x₂ := (hrun.inv hu0 k₂ k₂ x₂ hpost₂).2.2.2
    have la1 : (1 : ℝ) ≤ ((la : ℕ) : ℝ) := by exact_mod_cast la.pos
    -- a frame of the block within the lookahead of the second position
    have hex : ∃ j' : ℕ, j' / (ToldConfig.ofTold m).capBlock = s
        ∧ |(j' : ℝ) - x₂| < ((la : ℕ) : ℝ) := by
      by_cases hc : x₂ - ((la : ℕ) : ℝ) < (j₁ : ℝ)
      · exact ⟨j₁, hs₁, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · push Not at hc
        have hfl := Nat.floor_le hx₂0
        have hfu := Nat.lt_floor_add_one x₂
        refine ⟨⌊x₂⌋₊, ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        have h1 : j₁ ≤ ⌊x₂⌋₊ := Nat.le_floor (by linarith)
        have h2 : ⌊x₂⌋₊ ≤ j₂ := by
          have : ((⌊x₂⌋₊ : ℕ) : ℝ) ≤ (j₂ : ℝ) := by linarith
          exact_mod_cast this
        have d1 := Nat.div_le_div_right (c := (ToldConfig.ofTold m).capBlock) h1
        have d2 := Nat.div_le_div_right (c := (ToldConfig.ofTold m).capBlock) h2
        omega
    obtain ⟨j', hj's, hj'w⟩ := hex
    have hsub := codedSolution_held_mono (adaptiveCodedSolutionOfTold m la c u adaptTime) w la
      (w.host r) (hreq.step_mono (Nat.le_succ k₂))
    exact hnh₂ ((coded_held_block_const hw (paramsOfTold m la c u adaptTime) la (n (k₂ + 1))
      (w.host r) (hj's.trans hs₂.symm)).1 (hsub (held_of_plays hreq hx₂ hj'w)))

end Run

end Unisono.Solutions.Adaptive
