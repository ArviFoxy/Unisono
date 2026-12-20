-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.CodedCausality
public import Unisono.Spec.PlaybackBlocks

/-!
# Charges determined by a finite playback history

These facts depend only on the event and scoring rules. The observation
cutoff is a true time used by the comparison, invisible to the hosts.
-/
@[expose] public noncomputable section
namespace Unisono.Spec

open Finset CodedTransport
open scoped ENNReal Classical

variable {H : Type} {R : ℕ}

/-- If no continuous step of `plays r` covers frame `n` (e.g., speaker `r` muted while frame `n`
was in its playout window), then `w.playTime plays r n = none`. -/
theorem playTime_eq_none_of_not_covers (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) (hnc : ∀ k, ¬ Covers (plays r) k n) :
    w.playTime plays r n = none := by
  unfold World.playTime Spec.playTime
  have : ¬ ∃ k, Covers (plays r) k n := fun ⟨k, hk⟩ => hnc k hk
  simp [this]

/-- A frame without a crossing pays no latency cost on this speaker. -/
theorem latencyAt_eq_zero_of_playTime_none (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) (hn : w.playTime plays r n = none) :
    w.latencyAt plays r n = 0 := by
  unfold World.latencyAt World.latency
  simp [hn]

theorem trackingAt_eq_zero_of_playTime_none (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (n : ℕ) (hn : w.playTime plays r n = none) :
    w.trackingAt plays r n = 0 := by
  unfold World.trackingAt World.latency
  simp [hn]

theorem pairCost_eq_zero_of_playTime_none_left (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r r' : Fin R) (n : ℕ) (hn : w.playTime plays r n = none) :
    w.pairCost plays r r' n = 0 := by
  unfold World.pairCost
  simp [hn]

theorem pairCost_eq_zero_of_playTime_none_right (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r r' : Fin R) (n : ℕ) (hn : w.playTime plays r' n = none) :
    w.pairCost plays r r' n = 0 := by
  unfold World.pairCost
  cases w.playTime plays r n <;> simp [hn]

section Observation
variable (w : World H R) (f : Fin R → ℕ → Option ℝ) (U : Time) (r : Fin R) (n : ℕ)

/-- Restrict observations after running the controller. This operation
does not alter any decision or resend. -/
def observedPlays (r : Fin R) (k : ℕ) : Option ℝ :=
  if (w.speaker r).out k < U then f r k else none

theorem observed_covers (k : ℕ) :
    Covers (observedPlays w f U r) k n ↔
      Covers (f r) k n ∧ (w.speaker r).out (k+1) < U := by
  by_cases h : (w.speaker r).out (k+1) < U
  · have h' := lt_trans ((w.speaker r).out_strictMono (Nat.lt_succ_self k)) h
    simp only [Covers, observedPlays, h, h', ite_true, and_true]
  · simp [Covers, observedPlays, h]

theorem observed_first (h : ∃ k, Covers (observedPlays w f U r) k n) :
    w.playTime (observedPlays w f U) r n = w.playTime f r n := by
  have a := (observed_covers w f U r n _).mp (Nat.find_spec h)
  have b : ∃ k, Covers (f r) k n := ⟨_, a.1⟩
  have le := Nat.find_min' b a.1
  have hu := lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone (Nat.succ_le_succ le)) a.2
  have eq : Nat.find h = Nat.find b :=
    le_antisymm (Nat.find_min' h ((observed_covers w f U r n _).mpr ⟨Nat.find_spec b,hu⟩)) le
  have hv := lt_trans ((w.speaker r).out_strictMono (Nat.lt_succ_self _)) hu
  unfold World.playTime Spec.playTime
  rw [dite_eq_left h, dite_eq_left b, eq]
  simp only [observedPlays, ite_eq_left hu, ite_eq_left hv]

theorem observed_partial :
    w.playTime (observedPlays w f U) r n = none ∨
      w.playTime (observedPlays w f U) r n = w.playTime f r n := by
  by_cases h : ∃ k, Covers (observedPlays w f U r) k n
  · exact Or.inr (observed_first w f U r n h)
  exact Or.inl (playTime_eq_none_of_not_covers w _ r n fun k hk => h ⟨k,hk⟩)

theorem observed_or_absent (h : ¬ ∃ k, Covers (f r) k n) :
    w.playTime (observedPlays w f U) r n = w.playTime f r n := by
  rcases observed_partial w f U r n with h' | h'
  · exact h'.trans (playTime_eq_none_of_not_covers w _ r n fun k hk => h ⟨k,hk⟩).symm
  exact h'

theorem frameCosts_le_of_partial (g : Fin R → ℕ → Option ℝ)
    (h : ∀ i, w.playTime g i n = none ∨ w.playTime g i n = w.playTime f i n) :
    w.syncCost g n ≤ w.syncCost f n ∧ w.latencyCost g n ≤ w.latencyCost f n ∧
      w.trackingCost g n ≤ w.trackingCost f n := by
  refine ⟨mul_le_mul_right (sum_le_sum fun ij _ => ?_) _,
    mul_le_mul_right (sum_le_sum fun i _ => ?_) _, mul_le_mul_right (sum_le_sum fun i _ => ?_) _⟩
  · rcases h ij.1 with ha | ha
    · rw [pairCost_eq_zero_of_playTime_none_left w g _ _ _ ha]
      exact zero_le
    rcases h ij.2 with hb | hb
    · rw [pairCost_eq_zero_of_playTime_none_right w g _ _ _ hb]
      exact zero_le
    exact le_of_eq (by rw [World.pairCost, ha, hb, World.pairCost])
  · rcases h i with hi | hi
    · rw [latencyAt_eq_zero_of_playTime_none w g _ _ hi]
      exact zero_le
    exact le_of_eq (by simp only [World.latencyAt, World.latency, hi])
  · rcases h i with hi | hi
    · rw [trackingAt_eq_zero_of_playTime_none w g _ _ hi]
      exact zero_le
    exact le_of_eq (by simp only [World.trackingAt, World.latency, hi])

end Observation

theorem frame_sum_le (w : World H R) {S T : Time} (h : S ≤ T) {a b : ℕ → ℝ≥0∞}
    (hab : ∀ n, w.source.capture n < S → a n ≤ b n) :
    w.accruedFrames a S ≤ w.accruedFrames b T := by
  refine tsum_le_tsum fun n => ?_
  by_cases hv : w.source.capture n < S
  · rw [ite_eq_left hv,ite_eq_left (hv.trans_le h)]
    exact mul_le_mul_left (hab n hv) _
  rw [ite_eq_right hv]
  exact zero_le

private theorem first_eq {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∃ k, P k) (he : ∀ i ≤ Nat.find h, Q i ↔ P i) :
    ∃ h' : ∃ k, Q k, Nat.find h' = Nat.find h := by
  have hq := (he _ le_rfl).mpr (Nat.find_spec h)
  exact ⟨⟨_,hq⟩,(Nat.find_eq_iff _).mpr
    ⟨hq,fun i hi e => Nat.find_min h hi ((he i hi.le).mp e)⟩⟩

private theorem last_eq {x y : ℕ → Option ℝ} (N : ℕ) (h : ∀ k ≤ N, y k = x k) :
    Nat.findGreatest (fun j => (y j).isSome) N = Nat.findGreatest (fun j => (x j).isSome) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Nat.findGreatest_succ,Nat.findGreatest_succ,h _ le_rfl,ih fun k hk => h k (by omega)]

theorem missedAt_congr {x y : ℕ → Option ℝ} (k : ℕ) (h : ∀ j ≤ k, y j = x j) :
    missedAt y k = missedAt x k := by
  have e : (∃ j < k, (y j).isSome) ↔ ∃ j < k, (x j).isSome := by
    exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj.le]
  have last := last_eq (x := x) (y := y) (k-1) fun j hj => h j (by omega)
  unfold missedAt
  rw [h k le_rfl]
  simp only [e,last,h _ ((Nat.findGreatest_le (k-1)).trans (Nat.sub_le k 1))]

/-- Outputs through the current event time agree when the state histories
agree up to the event. A request handled at the output deadline is late,
so the boundary is included even when the two next actions differ. -/
theorem CodedTransport.CodedSolution.plays_eq_of_states {M : Type} [DecidableEq H]
    {σ τ : CodedSolution H R M} {w : World H R} {la : ℕ+} {N : ℕ}
    (h : ∀ j ≤ N, τ.states w la j = σ.states w la j)
    (r : Fin R) (k : ℕ) (ht : (w.speaker r).out k ≤ σ.eventTime w la N) :
    τ.plays w la r k = σ.plays w la r k := by
  let d := w.speaker r
  let req (π : CodedSolution H R M) (j : ℕ) := k < d.first ((π.states w la j).askedNext r)
  by_cases hk : req σ N
  · have hex : ∃ j, req σ j := ⟨N,hk⟩
    have hn := Nat.find_min' hex hk
    have he (j) (hj : j ≤ Nat.find hex) : req τ j ↔ req σ j := by
      unfold req
      rw [h j (hj.trans hn)]
    obtain ⟨h',eq⟩ := first_eq hex he
    unfold CodedSolution.plays
    rw [dite_eq_left h',dite_eq_left hex,eq,h _ hn]
  · obtain ⟨b,hb⟩ := d.exists_block k
    have hle : (σ.states w la N).askedNext r ≤ b := by
      have hm := hb
      rw [PlaybackDevice.block,List.mem_range'_1] at hm
      have hinc := d.first_strictMono (Nat.lt_succ_self b)
      exact Nat.le_of_lt_succ (d.first_strictMono.lt_iff_lt.mp
        (lt_of_le_of_lt (not_lt.mp hk) (by omega : k < d.first (b+1))))
    have hlate : d.out k ≤ d.asked b :=
      ht.trans (((σ.eventTime_dueFrom w la N).2.1 r).trans (d.asked_mono hle))
    exact (τ.plays_eq_none_of_out_le w la hb hlate).trans
      (σ.plays_eq_none_of_out_le w la hb hlate).symm

/-- The first later continuous step is common as soon as both of its
endpoints are known. Gaps of arbitrary length between the steps are allowed. -/
theorem World.roughnessCost_eq_of_prefix (w : World H R)
    {x y : Fin R → ℕ → Option ℝ} {r : Fin R} {k j : ℕ}
    (h : ∀ i ≤ j+1, y r i = x r i) (hkj : k < j) (hj : PlaysContinuously (x r) j) :
    w.roughnessCost y r k = w.roughnessCost x r k := by
  have hx : ∃ i, k < i ∧ PlaysContinuously (x r) i := ⟨j,hkj,hj⟩
  have hn := Nat.find_min' hx ⟨hkj,hj⟩
  have he (i) (hi : i ≤ Nat.find hx) :
      k < i ∧ PlaysContinuously (y r) i ↔ k < i ∧ PlaysContinuously (x r) i := by
    unfold PlaysContinuously
    rw [h i (by omega),h (i+1) (by omega)]
  obtain ⟨hy,eq⟩ := first_eq hx he
  have speed_eq (i) (hi : i ≤ j) : w.speed y r i = w.speed x r i := by
    unfold World.speed
    rw [h i (by omega),h (i+1) (by omega)]
  unfold World.roughnessCost nextContinuous
  rw [dite_eq_left hy,dite_eq_left hx,eq,speed_eq k hkj.le]
  cases w.speed x r k
  · rfl
  · simp only [speed_eq _ hn]

theorem World.roughnessCost_eq_zero_of_break (w : World H R) {x : Fin R → ℕ → Option ℝ}
    {r : Fin R} {k : ℕ} (h : ¬ PlaysContinuously (x r) k) :
    w.roughnessCost x r k = 0 := by
  have hn : w.speed x r k = none := by
    unfold World.speed
    cases ha : x r k with
    | none => rfl
    | some a =>
      cases hb : x r (k+1) with
      | none => rfl
      | some b => exact ite_eq_right fun hab => h ⟨a,b,ha,hb,hab⟩
  simp only [World.roughnessCost,hn]

end Unisono.Spec
