/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.MissingSamples

@[expose] public noncomputable section

namespace Unisono.Spec

variable {plays : ℕ → Option ℝ}

/-- The playback plays frame `n`: some step of continuous playback passes
it. -/
def PlaysFrame (plays : ℕ → Option ℝ) (n : ℕ) : Prop :=
  ∃ k, Covers plays k n

/-- The number of frames among the first `N` that the playback never
plays. -/
def neverPlayed (plays : ℕ → Option ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun n => ¬ PlaysFrame plays n).card

/-- The missed samples counted at the output samples before `K`. -/
def missedBefore (plays : ℕ → Option ℝ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, missedAt plays k

/-- The position played by the last output sample before `K` that plays the
source, if there is one. -/
def lastPlayed (plays : ℕ → Option ℝ) : ℕ → Option ℝ
  | 0 => none
  | K + 1 =>
      match plays K with
      | some x => some x
      | none => lastPlayed plays K

/-- The number of steps of continuous playback among the steps that start at
an output sample before `K`. -/
def continuousBefore (plays : ℕ → Option ℝ) (K : ℕ) : ℕ := by
  classical
  exact ((Finset.range K).filter fun k => PlaysContinuously plays k).card

/-- Some step of continuous playback between two output samples before `K`
passes frame `n`. -/
def PassedBefore (plays : ℕ → Option ℝ) (K n : ℕ) : Prop :=
  ∃ k, k + 1 < K ∧ Covers plays k n

/-- The frames at or below the position `x` that no step of continuous
playback between two output samples before `K` passes. -/
def unpassed (plays : ℕ → Option ℝ) (K : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter fun n => ¬ PassedBefore plays K n

/-- The number of frames up to the first position that the playback plays;
zero if it never plays the source. -/
def firstFrames (plays : ℕ → Option ℝ) : ℕ := by
  classical
  exact if h : ∃ k, (plays k).isSome then ⌊(plays (Nat.find h)).getD 0⌋₊ + 1 else 0

theorem lastPlayed_succ_some {K : ℕ} {x : ℝ} (h : plays K = some x) :
    lastPlayed plays (K + 1) = some x := by
  simp [lastPlayed, h]

theorem lastPlayed_succ_none {K : ℕ} (h : plays K = none) :
    lastPlayed plays (K + 1) = lastPlayed plays K := by
  simp [lastPlayed, h]

/-- If no output sample before `K` has a last played position, none of them
plays the source. -/
theorem eq_none_of_lastPlayed_none :
    ∀ {K : ℕ}, lastPlayed plays K = none → ∀ j < K, plays j = none
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | K + 1, h, j, hj => by
      cases hK : plays K with
      | none =>
        rw [lastPlayed_succ_none hK] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact eq_none_of_lastPlayed_none h j hlt
        · exact hK
      | some x =>
        rw [lastPlayed_succ_some hK] at h
        exact absurd h (by simp)

/-- The last played position before `K` is played by the output sample just
before the trailing ones that play nothing. -/
theorem lastPlayed_some :
    ∀ {K : ℕ} {x : ℝ}, lastPlayed plays K = some x →
      trailing plays K < K ∧ plays (K - 1 - trailing plays K) = some x
  | 0, x, h => by simp [lastPlayed] at h
  | K + 1, x, h => by
      cases hK : plays K with
      | none =>
        rw [lastPlayed_succ_none hK] at h
        obtain ⟨h1, h2⟩ := lastPlayed_some h
        rw [trailing_succ_none hK]
        refine ⟨by omega, ?_⟩
        have e : K + 1 - 1 - (trailing plays K + 1) = K - 1 - trailing plays K := by omega
        rw [e]
        exact h2
      | some y =>
        rw [lastPlayed_succ_some hK] at h
        rw [trailing_succ_some hK]
        refine ⟨Nat.succ_pos K, ?_⟩
        have e : K + 1 - 1 - 0 = K := by omega
        rw [e, hK]
        exact h

/-- The trailing output samples before `K` play nothing. -/
theorem eq_none_of_trailing :
    ∀ {K n : ℕ}, K - trailing plays K ≤ n → n < K → plays n = none
  | 0, n, _, hn => absurd hn (Nat.not_lt_zero n)
  | K + 1, n, h, hn => by
      cases hK : plays K with
      | none =>
        rw [trailing_succ_none hK] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact eq_none_of_trailing (by omega) hlt
        · exact hK
      | some y =>
        rw [trailing_succ_some hK] at h
        omega

/-- The last output sample before `K` that plays the source, by its
index. -/
theorem findGreatest_isSome {K : ℕ} (h : trailing plays K < K) :
    Nat.findGreatest (fun j => (plays j).isSome) (K - 1) = K - 1 - trailing plays K := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.sub_le _ _, fun _ => isSome_before_trailing plays K h, fun n hn hnK hsome => ?_⟩
  have hnone := eq_none_of_trailing (plays := plays) (K := K) (n := n) (by omega) (by omega)
  rw [hnone] at hsome
  exact absurd hsome (by simp)

theorem missedAt_of_none {K : ℕ} (h : plays K = none) : missedAt plays K = 1 := by
  simp [missedAt, h]

/-- The missed samples counted at an output sample that plays the source
after an earlier one did: the frames that its position skips, beyond the
trailing output samples that played nothing, and the frames that it plays
again. -/
theorem missedAt_of_lastPlayed {K : ℕ} {x y : ℝ} (hy : plays K = some y)
    (hx : lastPlayed plays K = some x) :
    missedAt plays K
      = (⌊y - x - 1⌋ - (trailing plays K : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
  classical
  obtain ⟨ht, hlast⟩ := lastPlayed_some hx
  have hfind := findGreatest_isSome ht
  have hex : ∃ j < K, (plays j).isSome :=
    ⟨K - 1 - trailing plays K, by omega, by rw [hlast]; rfl⟩
  simp only [missedAt, hy]
  rw [ite_eq_left hex, hfind]
  simp only [hlast]
  have e : K - 1 - (K - 1 - trailing plays K) = trailing plays K := by omega
  rw [e]

/-- **A step that is not continuous counts a missed sample**, at its own
output sample or at the next one. -/
theorem one_le_missedAt_add {k : ℕ} (h : ¬ PlaysContinuously plays k) :
    1 ≤ missedAt plays k + missedAt plays (k + 1) := by
  cases hk : plays k with
  | none =>
    rw [missedAt_of_none hk]
    exact Nat.le_add_right 1 _
  | some x =>
    cases hk1 : plays (k + 1) with
    | none =>
      rw [missedAt_of_none hk1]
      exact Nat.le_add_left 1 _
    | some y =>
      rw [missedAt_of_lastPlayed hk1 (lastPlayed_succ_some hk), trailing_succ_some hk]
      have hnot : ¬ (x < y ∧ y < x + 2) := fun hc => h ⟨x, y, hk, hk1, hc.1, hc.2⟩
      rcases le_or_gt y x with hle | hlt
      · have h1 : (1 : ℤ) ≤ ⌊1 - (y - x)⌋ := Int.le_floor.mpr (by push_cast; linarith)
        omega
      · have hge : x + 2 ≤ y := not_lt.mp fun h2 => hnot ⟨hlt, h2⟩
        have h1 : (1 : ℤ) ≤ ⌊y - x - 1⌋ := Int.le_floor.mpr (by push_cast; linarith)
        omega

theorem missedBefore_succ (plays : ℕ → Option ℝ) (K : ℕ) :
    missedBefore plays (K + 1) = missedBefore plays K + missedAt plays K := by
  unfold missedBefore
  rw [Finset.sum_range_succ]

theorem missedBefore_mono (plays : ℕ → Option ℝ) {K K' : ℕ} (h : K ≤ K') :
    missedBefore plays K ≤ missedBefore plays K' := by
  unfold missedBefore
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- When no output sample before `K` plays the source, each of them counts
one missed sample. -/
theorem missedBefore_of_none :
    ∀ {K : ℕ}, (∀ j < K, plays j = none) → missedBefore plays K = K
  | 0, _ => by simp [missedBefore]
  | K + 1, h => by
      rw [missedBefore_succ, missedBefore_of_none fun j hj => h j (Nat.lt_succ_of_lt hj),
        missedAt_of_none (h K (Nat.lt_succ_self K))]

theorem continuousBefore_succ_of {K : ℕ} (h : PlaysContinuously plays K) :
    continuousBefore plays (K + 1) = continuousBefore plays K + 1 := by
  classical
  unfold continuousBefore
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h,
    Finset.card_insert_of_notMem (by simp)]

theorem continuousBefore_succ_of_not {K : ℕ} (h : ¬ PlaysContinuously plays K) :
    continuousBefore plays (K + 1) = continuousBefore plays K := by
  classical
  unfold continuousBefore
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right h]

theorem continuousBefore_le (plays : ℕ → Option ℝ) (K : ℕ) : continuousBefore plays K ≤ K := by
  classical
  unfold continuousBefore
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)

/-- **The steps that are not continuous number at most twice the missed
samples.** -/
theorem le_continuousBefore_add (plays : ℕ → Option ℝ) :
    ∀ K, K ≤ continuousBefore plays K + missedBefore plays K + missedBefore plays (K + 1)
  | 0 => Nat.zero_le _
  | K + 1 => by
      have ih := le_continuousBefore_add plays K
      have e1 := missedBefore_succ plays K
      have e2 := missedBefore_succ plays (K + 1)
      by_cases hc : PlaysContinuously plays K
      · rw [continuousBefore_succ_of hc]
        omega
      · rw [continuousBefore_succ_of_not hc]
        have h1 := one_le_missedAt_add hc
        omega

/-- **The last played position is at least the advance of the continuous
steps, minus the missed samples.** Let every position be at least zero, and
let the position advance by at least `s` in every step of continuous
playback. -/
theorem le_lastPlayed {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + s ≤ y) :
    ∀ K x, lastPlayed plays (K + 1) = some x →
      s * continuousBefore plays K - missedBefore plays (K + 1) ≤ x
  | 0, x, h => by
      cases h0 : plays 0 with
      | none =>
        rw [lastPlayed_succ_none h0] at h
        simp [lastPlayed] at h
      | some y =>
        rw [lastPlayed_succ_some h0, Option.some.injEq] at h
        have hx : 0 ≤ x := h ▸ hpos 0 y h0
        have hc : continuousBefore plays 0 = 0 := by simp [continuousBefore]
        have hm : (0 : ℝ) ≤ missedBefore plays 1 := Nat.cast_nonneg _
        rw [hc]
        simp only [Nat.cast_zero, mul_zero]
        linarith
  | K + 1, y, h => by
      have e2 := missedBefore_succ plays (K + 1)
      have hcle : (continuousBefore plays K : ℝ) ≤ K := by
        exact_mod_cast continuousBefore_le plays K
      cases hK1 : plays (K + 1) with
      | none =>
        rw [lastPlayed_succ_none hK1] at h
        have ih := le_lastPlayed hs0 hs1 hpos hslow K y h
        have hc : ¬ PlaysContinuously plays K := by
          rintro ⟨_, y', _, hy', _, _⟩
          rw [hK1] at hy'
          exact absurd hy' (by simp)
        rw [continuousBefore_succ_of_not hc, e2]
        push_cast
        have hm : (0 : ℝ) ≤ missedAt plays (K + 1) := Nat.cast_nonneg _
        linarith
      | some y' =>
        rw [lastPlayed_succ_some hK1, Option.some.injEq] at h
        subst h
        cases hl : lastPlayed plays (K + 1) with
        | none =>
          have hnone := eq_none_of_lastPlayed_none hl
          have hc : ¬ PlaysContinuously plays K := by
            rintro ⟨x', _, hx', _, _, _⟩
            rw [hnone K (Nat.lt_succ_self K)] at hx'
            exact absurd hx' (by simp)
          have hM : missedBefore plays (K + 1) = K + 1 := missedBefore_of_none hnone
          have hy0 := hpos (K + 1) y' hK1
          rw [continuousBefore_succ_of_not hc, e2, hM]
          push_cast
          have hm : (0 : ℝ) ≤ missedAt plays (K + 1) := Nat.cast_nonneg _
          have hsK : s * continuousBefore plays K ≤ K := by
            calc s * continuousBefore plays K ≤ 1 * K :=
                  mul_le_mul hs1 hcle (Nat.cast_nonneg _) zero_le_one
              _ = K := one_mul _
          linarith
        | some x =>
          have ih := le_lastPlayed hs0 hs1 hpos hslow K x hl
          by_cases hc : PlaysContinuously plays K
          · obtain ⟨x', y'', hx', hy'', h1, h2⟩ := hc
            have hxx : x = x' := by
              have := lastPlayed_succ_some hx'
              rw [hl, Option.some.injEq] at this
              exact this
            have hyy : y'' = y' := by
              rw [hK1, Option.some.injEq] at hy''
              exact hy''.symm
            subst hxx hyy
            have hadv := hslow K x y'' hx' hK1 h1 h2
            rw [continuousBefore_succ_of ⟨x, y'', hx', hK1, h1, h2⟩, e2]
            push_cast
            have hm : (0 : ℝ) ≤ missedAt plays (K + 1) := Nat.cast_nonneg _
            linarith
          · rw [continuousBefore_succ_of_not hc, e2, missedAt_of_lastPlayed hK1 hl]
            push_cast
            have h1 : (0 : ℝ) ≤ ((⌊y' - x - 1⌋ - (trailing plays (K + 1) : ℤ)).toNat : ℝ) :=
              Nat.cast_nonneg _
            have h2 : ((⌊1 - (y' - x)⌋ : ℤ) : ℝ) ≤ ((⌊1 - (y' - x)⌋.toNat : ℕ) : ℝ) := by
              exact_mod_cast Int.self_le_toNat _
            have h3 := Int.lt_floor_add_one (1 - (y' - x))
            linarith

theorem mem_unpassed {K n : ℕ} {x : ℝ} :
    n ∈ unpassed plays K x ↔ n ≤ ⌊x⌋₊ ∧ ¬ PassedBefore plays K n := by
  classical
  unfold unpassed
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem PassedBefore.mono {K K' n : ℕ} (h : PassedBefore plays K n) (hK : K ≤ K') :
    PassedBefore plays K' n := by
  obtain ⟨k, hk, hc⟩ := h
  exact ⟨k, lt_of_lt_of_le hk hK, hc⟩

/-- The first position played, in terms of the first output sample that
plays the source. -/
theorem firstFrames_eq {K : ℕ} {y : ℝ} (hy : plays K = some y)
    (hl : lastPlayed plays K = none) : firstFrames plays = ⌊y⌋₊ + 1 := by
  classical
  have hex : ∃ k, (plays k).isSome := ⟨K, by rw [hy]; rfl⟩
  have hfind : Nat.find hex = K := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [hy]; rfl, fun j hj hsome => ?_⟩
    rw [eq_none_of_lastPlayed_none hl j hj] at hsome
    exact absurd hsome (by simp)
  unfold firstFrames
  rw [dite_eq_left hex, hfind, hy]
  rfl

/-- **The frames that no step has passed are paid for by missed samples.**
Let every position be at least zero. The frames at or below the last played
position that no step between output samples before `K` passes, plus three
for each trailing output sample that plays nothing, number at most
`firstFrames` plus three times the missed samples counted before `K`. -/
theorem card_unpassed_le (hpos : ∀ k x, plays k = some x → 0 ≤ x) :
    ∀ K x, lastPlayed plays K = some x →
      (unpassed plays K x).card + 3 * trailing plays K
        ≤ firstFrames plays + 3 * missedBefore plays K
  | 0, x, h => by simp [lastPlayed] at h
  | K + 1, y, h => by
      have eM := missedBefore_succ plays K
      cases hK : plays K with
      | none =>
        rw [lastPlayed_succ_none hK] at h
        have ih := card_unpassed_le hpos K y h
        have hsub : unpassed plays (K + 1) y ⊆ unpassed plays K y := by
          intro n hn
          rw [mem_unpassed] at hn ⊢
          exact ⟨hn.1, fun hp => hn.2 (hp.mono (Nat.le_succ K))⟩
        have hcard := Finset.card_le_card hsub
        rw [trailing_succ_none hK, eM, missedAt_of_none hK]
        omega
      | some y' =>
        rw [lastPlayed_succ_some hK, Option.some.injEq] at h
        subst h
        rw [trailing_succ_some hK]
        cases hl : lastPlayed plays K with
        | none =>
          have hfirst := firstFrames_eq hK hl
          have hcard : (unpassed plays (K + 1) y').card ≤ ⌊y'⌋₊ + 1 := by
            classical
            unfold unpassed
            exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          omega
        | some x =>
          have ih := card_unpassed_le hpos K x hl
          obtain ⟨ht, hlast⟩ := lastPlayed_some hl
          have hmiss := missedAt_of_lastPlayed hK hl
          have hx0 : 0 ≤ x := hpos _ x hlast
          have hy0 : 0 ≤ y' := hpos K y' hK
          by_cases hcont : trailing plays K = 0 ∧ x < y' ∧ y' < x + 2
          · -- A step of continuous playback passes the frames between the two
            -- positions.
            obtain ⟨hg, h1, h2⟩ := hcont
            have hK1 : K - 1 - trailing plays K = K - 1 := by omega
            rw [hK1] at hlast
            have hsub : unpassed plays (K + 1) y' ⊆ unpassed plays K x := by
              intro n hn
              rw [mem_unpassed] at hn ⊢
              refine ⟨?_, fun hp => hn.2 (hp.mono (Nat.le_succ K))⟩
              by_contra hgt
              have hxn : x ≤ n := by
                have h3 : ⌊x⌋₊ < n := not_le.mp hgt
                have h4 := Nat.lt_floor_add_one x
                have h5 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
                push_cast at h5
                linarith
              have hny : (n : ℝ) ≤ y' := (Nat.le_floor_iff hy0).mp hn.1
              refine hn.2 ⟨K - 1, by omega, x, y', hlast, ?_, h1, h2, hxn, hny⟩
              have e : K - 1 + 1 = K := by omega
              rw [e]
              exact hK
            have hcard := Finset.card_le_card hsub
            omega
          · -- A break leaves at most the frames between the two positions.
            have hsub : unpassed plays (K + 1) y'
                ⊆ unpassed plays K x ∪ Finset.Ioc ⌊x⌋₊ ⌊y'⌋₊ := by
              intro n hn
              rw [mem_unpassed] at hn
              rw [Finset.mem_union, mem_unpassed, Finset.mem_Ioc]
              by_cases hnx : n ≤ ⌊x⌋₊
              · exact Or.inl ⟨hnx, fun hp => hn.2 (hp.mono (Nat.le_succ K))⟩
              · exact Or.inr ⟨not_le.mp hnx, hn.1⟩
            have hcard : (unpassed plays (K + 1) y').card
                ≤ (unpassed plays K x).card + (⌊y'⌋₊ - ⌊x⌋₊) := by
              refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
              rw [Nat.card_Ioc]
            have hbreak : ⌊y'⌋₊ - ⌊x⌋₊ ≤ 3 * trailing plays K + 3 * missedAt plays K := by
              rcases Nat.le_total ⌊y'⌋₊ ⌊x⌋₊ with hle | hle
              · omega
              · -- The floors differ by less than the advance plus one.
                have h1 : ((⌊y'⌋₊ : ℕ) : ℝ) ≤ y' := Nat.floor_le hy0
                have h2 := Nat.lt_floor_add_one x
                have hfl : ((⌊y'⌋₊ : ℤ) - ⌊x⌋₊ - 2 : ℤ) ≤ ⌊y' - x - 1⌋ := by
                  rw [Int.le_floor]
                  push_cast
                  linarith
                rcases Nat.eq_zero_or_pos (trailing plays K) with hg | hg
                · rcases Nat.eq_or_lt_of_le hle with heq | hlt
                  · omega
                  · have hxy : x < y' := by
                      have h3 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ⌊y'⌋₊ := by exact_mod_cast hlt
                      push_cast at h3
                      linarith
                    have hge : x + 2 ≤ y' := not_lt.mp fun h2' => hcont ⟨hg, hxy, h2'⟩
                    have hone : (1 : ℤ) ≤ ⌊y' - x - 1⌋ := Int.le_floor.mpr (by push_cast; linarith)
                    rw [hmiss, hg]
                    omega
                · rw [hmiss]
                  omega
            omega

theorem neverPlayed_le (plays : ℕ → Option ℝ) (N : ℕ) : neverPlayed plays N ≤ N := by
  classical
  unfold neverPlayed
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

/-- **The frames that are never played are paid for by missed samples.** Let
every position be at least zero, and let the position advance by at least
`s`, with `0 < s ≤ 1`, in every step of continuous playback. Let `M` be the
missed samples counted at the first `K + 1` output samples. If
`N ≤ s * K - 3 * M`, then at most `firstFrames + 3 * M` of the first `N`
frames are never played. -/
theorem neverPlayed_le_of_missed {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + s ≤ y)
    {K N : ℕ} (hN : (N : ℝ) ≤ s * K - 3 * missedBefore plays (K + 1)) :
    neverPlayed plays N ≤ firstFrames plays + 3 * missedBefore plays (K + 1) := by
  classical
  have hKK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  cases hl : lastPlayed plays (K + 1) with
  | none =>
    have hM : missedBefore plays (K + 1) = K + 1 :=
      missedBefore_of_none (eq_none_of_lastPlayed_none hl)
    rw [hM] at hN
    push_cast at hN
    have : s * K ≤ 1 * K := mul_le_mul_of_nonneg_right hs1 hKK
    linarith
  | some L =>
    have hreach := le_lastPlayed hs0 hs1 hpos hslow K L hl
    have hcount := le_continuousBefore_add plays K
    have hmono := missedBefore_mono plays (Nat.le_succ K)
    have hM0 : (0 : ℝ) ≤ missedBefore plays (K + 1) := Nat.cast_nonneg _
    have hcc : (K : ℝ) - 2 * missedBefore plays (K + 1) ≤ continuousBefore plays K := by
      have h1 : (K : ℝ) ≤ continuousBefore plays K + missedBefore plays K
          + missedBefore plays (K + 1) := by exact_mod_cast hcount
      have h2 : (missedBefore plays K : ℝ) ≤ missedBefore plays (K + 1) := by exact_mod_cast hmono
      linarith
    have hNL : (N : ℝ) ≤ L := by
      have h1 := mul_le_mul_of_nonneg_left hcc hs0
      have h2 : s * (2 * (missedBefore plays (K + 1) : ℝ)) ≤ 1 * (2 * missedBefore plays (K + 1)) :=
        mul_le_mul_of_nonneg_right hs1 (by positivity)
      nlinarith
    have hsub : ((Finset.range N).filter fun n => ¬ PlaysFrame plays n)
        ⊆ unpassed plays (K + 1) L := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [mem_unpassed]
      refine ⟨Nat.le_floor ?_, fun ⟨k, _, hc⟩ => hn.2 ⟨k, hc⟩⟩
      have : (n : ℝ) < N := by exact_mod_cast hn.1
      linarith
    have hcard := Finset.card_le_card hsub
    have hinv := card_unpassed_le hpos (K + 1) L hl
    unfold neverPlayed
    omega

end Unisono.Spec
