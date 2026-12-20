/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Skips

@[expose] public noncomputable section

namespace Unisono.Spec

variable {plays : ℕ → Option ℝ}

/-- The largest position played before output sample `K`; zero if no output
sample before `K` plays the source. -/
def maxPlayed (plays : ℕ → Option ℝ) : ℕ → ℝ
  | 0 => 0
  | K + 1 =>
      match plays K with
      | some x => max x (maxPlayed plays K)
      | none => maxPlayed plays K

theorem maxPlayed_succ_some {K : ℕ} {x : ℝ} (h : plays K = some x) :
    maxPlayed plays (K + 1) = max x (maxPlayed plays K) := by
  simp [maxPlayed, h]

theorem maxPlayed_succ_none {K : ℕ} (h : plays K = none) :
    maxPlayed plays (K + 1) = maxPlayed plays K := by
  simp [maxPlayed, h]

/-- The largest position played never decreases. -/
theorem maxPlayed_mono (plays : ℕ → Option ℝ) : Monotone (maxPlayed plays) := by
  refine monotone_nat_of_le_succ fun K => ?_
  cases hK : plays K with
  | none => rw [maxPlayed_succ_none hK]
  | some x =>
    rw [maxPlayed_succ_some hK]
    exact le_max_right _ _

/-- Every position played before output sample `K` is at most the largest. -/
theorem le_maxPlayed {j K : ℕ} {x : ℝ} (h : plays j = some x) (hj : j < K) :
    x ≤ maxPlayed plays K := by
  have h1 : x ≤ maxPlayed plays (j + 1) := by
    rw [maxPlayed_succ_some h]
    exact le_max_left _ _
  exact h1.trans (maxPlayed_mono plays hj)

/-- The step from output sample `k` to the next breaks new ground: playback
is continuous over it, and the position that it reaches exceeds every
position played up to output sample `k`. -/
def NewGround (plays : ℕ → Option ℝ) (k : ℕ) : Prop :=
  ∃ x y, plays k = some x ∧ plays (k + 1) = some y ∧ x < y ∧ y < x + 2
    ∧ maxPlayed plays (k + 1) < y

/-- A step that breaks new ground is a step of continuous playback. -/
theorem NewGround.playsContinuously {k : ℕ} (h : NewGround plays k) :
    PlaysContinuously plays k := by
  obtain ⟨x, y, hx, hy, h1, h2, -⟩ := h
  exact ⟨x, y, hx, hy, h1, h2⟩

/-- A step that breaks new ground passes every frame above the largest
position played before and up to the position that it reaches. -/
theorem NewGround.covers {k n : ℕ} {y : ℝ} (h : NewGround plays k)
    (hy : plays (k + 1) = some y) (hlo : maxPlayed plays (k + 1) < n) (hhi : (n : ℝ) ≤ y) :
    Covers plays k n := by
  obtain ⟨x, y', hx, hy', h1, h2, -⟩ := h
  rw [hy, Option.some.injEq] at hy'
  subst hy'
  have hxm := le_maxPlayed hx (Nat.lt_succ_self k)
  exact ⟨x, y, hx, hy, h1, h2, by linarith, hhi⟩

/-- No earlier step passes a frame above the largest position played up to
output sample `k`. -/
theorem not_covers_of_maxPlayed_lt {j k n : ℕ} (hj : j < k)
    (hlo : maxPlayed plays (k + 1) < n) : ¬ Covers plays j n := by
  rintro ⟨x, y, -, hy, -, -, -, hny⟩
  have h1 := le_maxPlayed hy (Nat.succ_lt_succ hj)
  linarith

/-- **A frame above every earlier position is played within the step that
breaks new ground over it.** In a world, let the step of speaker `r` from
output sample `k` to the next break new ground, from the position `x` to the
position `y`, and let frame `n` lie above the largest position played up to
output sample `k` and at or below `y`. Then the step is the first that passes
the frame: the speaker plays the frame between the times at which the two
output samples leave, in proportion. -/
theorem World.latency_of_newGround {H : Type} {R : ℕ} (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) {r : Fin R} {k n : ℕ} {x y : ℝ}
    (h : NewGround (plays r) k) (hx : plays r k = some x) (hy : plays r (k + 1) = some y)
    (hlo : maxPlayed (plays r) (k + 1) < n) (hhi : (n : ℝ) ≤ y) :
    w.latency plays r n
      = some ((w.speaker r).out k
          + ((n : ℝ) - x) / (y - x) * ((w.speaker r).out (k + 1) - (w.speaker r).out k)
          - w.source.capture n) := by
  classical
  have hcov : Covers (plays r) k n := h.covers hy hlo hhi
  unfold World.latency World.playTime Spec.playTime
  split
  · rename_i hex
    have hfind : Nat.find hex = k :=
      (Nat.find_eq_iff hex).mpr ⟨hcov, fun j hj => not_covers_of_maxPlayed_lt hj hlo⟩
    simp only [hfind, hx, hy, Option.map_some]
  · rename_i hne
    exact absurd ⟨k, hcov⟩ hne

/-- A frame on new ground is played no earlier than the first output sample
of the step that breaks new ground over it leaves: its latency is at least
the time from its capture to that output sample. -/
theorem World.le_latency_of_newGround {H : Type} {R : ℕ} (w : World H R)
    (plays : Fin R → ℕ → Option ℝ) {r : Fin R} {k n : ℕ} {y : ℝ}
    (h : NewGround (plays r) k) (hy : plays r (k + 1) = some y)
    (hlo : maxPlayed (plays r) (k + 1) < n) (hhi : (n : ℝ) ≤ y) :
    ∃ l, w.latency plays r n = some l ∧ (w.speaker r).out k - w.source.capture n ≤ l := by
  obtain ⟨x, y', hx, hy', h1, h2, h3⟩ := h
  rw [hy, Option.some.injEq] at hy'
  subst hy'
  refine ⟨_, w.latency_of_newGround plays ⟨x, y, hx, hy, h1, h2, h3⟩ hx hy hlo hhi, ?_⟩
  have hxm := le_maxPlayed hx (Nat.lt_succ_self k)
  have hout := (w.speaker r).out_strictMono (Nat.lt_succ_self k)
  have hfrac : 0 ≤ ((n : ℝ) - x) / (y - x)
      * ((w.speaker r).out (k + 1) - (w.speaker r).out k) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- The largest position played is not negative. -/
theorem maxPlayed_nonneg (plays : ℕ → Option ℝ) (K : ℕ) : 0 ≤ maxPlayed plays K :=
  maxPlayed_mono plays (Nat.zero_le K)

/-- After a step that breaks new ground, the largest position played is the
position that the step reached. -/
theorem NewGround.maxPlayed_eq {k : ℕ} {y : ℝ} (h : NewGround plays k)
    (hy : plays (k + 1) = some y) : maxPlayed plays (k + 1 + 1) = y := by
  obtain ⟨x, y', hx, hy', -, -, h3⟩ := h
  rw [hy, Option.some.injEq] at hy'
  subst hy'
  rw [maxPlayed_succ_some hy]
  exact max_eq_left h3.le

/-- The number of steps that break new ground among the steps from output
sample `a` to output sample `b - 1`. -/
def newGroundCount (plays : ℕ → Option ℝ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => by
      classical
      exact if a ≤ j ∧ NewGround plays j then newGroundCount plays a j + 1
        else newGroundCount plays a j

/-- The frames that the steps from output sample `a` to output sample
`b - 1` that break new ground pass: for each such step, the frames above the
largest position played before it and up to the position that it reaches. -/
def newFrames (plays : ℕ → Option ℝ) (a : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => by
      classical
      exact if a ≤ j ∧ NewGround plays j then
        newFrames plays a j
          ∪ Finset.Ioc ⌊maxPlayed plays (j + 1)⌋₊ ⌊maxPlayed plays (j + 1 + 1)⌋₊
      else newFrames plays a j

theorem newGroundCount_succ_of {a j : ℕ} (h : a ≤ j ∧ NewGround plays j) :
    newGroundCount plays a (j + 1) = newGroundCount plays a j + 1 := by
  simp [newGroundCount, h]

theorem newGroundCount_succ_of_not {a j : ℕ} (h : ¬ (a ≤ j ∧ NewGround plays j)) :
    newGroundCount plays a (j + 1) = newGroundCount plays a j := by
  simp [newGroundCount, h]

theorem newFrames_succ_of {a j : ℕ} (h : a ≤ j ∧ NewGround plays j) :
    newFrames plays a (j + 1)
      = newFrames plays a j
        ∪ Finset.Ioc ⌊maxPlayed plays (j + 1)⌋₊ ⌊maxPlayed plays (j + 1 + 1)⌋₊ := by
  simp [newFrames, h]

theorem newFrames_succ_of_not {a j : ℕ} (h : ¬ (a ≤ j ∧ NewGround plays j)) :
    newFrames plays a (j + 1) = newFrames plays a j := by
  simp [newFrames, h]

/-- No step before output sample `a` is counted. -/
theorem newGroundCount_of_le (a : ℕ) :
    ∀ j, j ≤ a → newGroundCount plays a j = 0 ∧ newFrames plays a j = ∅
  | 0, _ => ⟨rfl, rfl⟩
  | j + 1, h => by
    have ih := newGroundCount_of_le a j (Nat.le_of_succ_le h)
    have hcond : ¬ (a ≤ j ∧ NewGround plays j) := fun hc => absurd hc.1 (by omega)
    rw [newGroundCount_succ_of_not hcond, newFrames_succ_of_not hcond]
    exact ih

/-- Every frame that the steps before `b` pass on new ground is at most the
largest position played up to output sample `b`. -/
theorem le_floor_of_mem_newFrames (a : ℕ) :
    ∀ b n, n ∈ newFrames plays a b → n ≤ ⌊maxPlayed plays (b + 1)⌋₊
  | 0, n, h => by simp [newFrames] at h
  | j + 1, n, h => by
    have hmono := Nat.floor_le_floor (maxPlayed_mono plays (Nat.le_succ (j + 1)))
    by_cases hc : a ≤ j ∧ NewGround plays j
    · rw [newFrames_succ_of hc, Finset.mem_union, Finset.mem_Ioc] at h
      rcases h with h | h
      · exact (le_floor_of_mem_newFrames a j n h).trans hmono
      · exact h.2
    · rw [newFrames_succ_of_not hc] at h
      exact (le_floor_of_mem_newFrames a j n h).trans hmono

/-- **Each counted frame is on new ground of one counted step.** A frame
that the steps from `a` to `b - 1` pass on new ground lies above the largest
position played before one of those steps, which breaks new ground, and at
or below the largest position played after it. -/
theorem exists_of_mem_newFrames (a : ℕ) :
    ∀ b n, n ∈ newFrames plays a b → ∃ k, a ≤ k ∧ k < b ∧ NewGround plays k
      ∧ maxPlayed plays (k + 1) < n ∧ (n : ℝ) ≤ maxPlayed plays (k + 1 + 1)
  | 0, n, h => by simp [newFrames] at h
  | j + 1, n, h => by
    by_cases hc : a ≤ j ∧ NewGround plays j
    · rw [newFrames_succ_of hc, Finset.mem_union, Finset.mem_Ioc] at h
      rcases h with h | h
      · obtain ⟨k, hak, hkj, hk⟩ := exists_of_mem_newFrames a j n h
        exact ⟨k, hak, Nat.lt_succ_of_lt hkj, hk⟩
      · exact ⟨j, hc.1, Nat.lt_succ_self j, hc.2,
          (Nat.floor_lt (maxPlayed_nonneg plays (j + 1))).mp h.1,
          (Nat.le_floor_iff (maxPlayed_nonneg plays (j + 1 + 1))).mp h.2⟩
    · rw [newFrames_succ_of_not hc] at h
      obtain ⟨k, hak, hkj, hk⟩ := exists_of_mem_newFrames a j n h
      exact ⟨k, hak, Nat.lt_succ_of_lt hkj, hk⟩

/-- A step that breaks new ground adds the frames between the largest
positions played before and after it. -/
theorem card_newFrames_succ_of {a j : ℕ} (h : a ≤ j ∧ NewGround plays j) :
    (newFrames plays a (j + 1)).card
      = (newFrames plays a j).card
        + (⌊maxPlayed plays (j + 1 + 1)⌋₊ - ⌊maxPlayed plays (j + 1)⌋₊) := by
  rw [newFrames_succ_of h]
  have hdisj : newFrames plays a j
      ∩ Finset.Ioc ⌊maxPlayed plays (j + 1)⌋₊ ⌊maxPlayed plays (j + 1 + 1)⌋₊ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
    rw [Finset.mem_inter, Finset.mem_Ioc] at hn
    have := le_floor_of_mem_newFrames a j n hn.1
    omega
  have hcard := Finset.card_union_add_card_inter (newFrames plays a j)
    (Finset.Ioc ⌊maxPlayed plays (j + 1)⌋₊ ⌊maxPlayed plays (j + 1 + 1)⌋₊)
  rw [hdisj, Finset.card_empty, add_zero, Nat.card_Ioc] at hcard
  exact hcard

/-- The number of steps of continuous playback, among the steps that start at
an output sample before `K`, that do not break new ground: they end at or
below a position that was played before. -/
def replayBefore (plays : ℕ → Option ℝ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => by
      classical
      exact if PlaysContinuously plays K ∧ ¬ NewGround plays K then replayBefore plays K + 1
        else replayBefore plays K

theorem replayBefore_succ_of {K : ℕ} (h : PlaysContinuously plays K ∧ ¬ NewGround plays K) :
    replayBefore plays (K + 1) = replayBefore plays K + 1 := by
  simp [replayBefore, h]

theorem replayBefore_succ_of_not {K : ℕ}
    (h : ¬ (PlaysContinuously plays K ∧ ¬ NewGround plays K)) :
    replayBefore plays (K + 1) = replayBefore plays K := by
  simp [replayBefore, h]

/-- If no output sample before `K` plays the source, the largest position
played is zero. -/
theorem maxPlayed_of_none : ∀ {K : ℕ}, (∀ k < K, plays k = none) → maxPlayed plays K = 0
  | 0, _ => rfl
  | K + 1, h => by
    rw [maxPlayed_succ_none (h K (Nat.lt_succ_self K))]
    exact maxPlayed_of_none fun k hk => h k (Nat.lt_succ_of_lt hk)

/-- **Steps over ground already played are paid for by missed samples.** Let
every position be at least zero, and let the position advance by at least
`s` in every step of continuous playback. Up to output sample `K`, the
distance from the position played last to the largest position played, plus
`s` for every step of continuous playback that did not break new ground, is
at most the missed samples counted so far: a step back counts the frames
that it plays again, and every step of continuous playback after it recovers
at least `s` of the distance. -/
theorem replay_le_missed {s : ℝ} (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + s ≤ y) :
    ∀ K, maxPlayed plays (K + 1) - (lastPlayed plays (K + 1)).getD 0
        + s * replayBefore plays K ≤ missedBefore plays (K + 1)
  | 0 => by
    have hr : replayBefore plays 0 = 0 := rfl
    have hM0 : maxPlayed plays 0 = 0 := rfl
    cases h0 : plays 0 with
    | none =>
      have hl : lastPlayed plays (0 + 1) = none := by
        rw [lastPlayed_succ_none h0]
        rfl
      rw [maxPlayed_succ_none h0, hl, hr, hM0]
      simp
    | some y =>
      have hy0 := hpos 0 y h0
      rw [maxPlayed_succ_some h0, lastPlayed_succ_some h0, hr, hM0, max_eq_left hy0]
      simp
  | K + 1 => by
    have ih := replay_le_missed hpos hslow K
    have e2 := missedBefore_succ plays (K + 1)
    have hm : (0 : ℝ) ≤ missedAt plays (K + 1) := Nat.cast_nonneg _
    cases hK1 : plays (K + 1) with
    | none =>
      have hc : ¬ (PlaysContinuously plays K ∧ ¬ NewGround plays K) := by
        rintro ⟨⟨_, y', _, hy', _, _⟩, -⟩
        rw [hK1] at hy'
        exact absurd hy' (by simp)
      rw [maxPlayed_succ_none hK1, lastPlayed_succ_none hK1, replayBefore_succ_of_not hc, e2]
      push_cast
      linarith
    | some y =>
      rw [maxPlayed_succ_some hK1, lastPlayed_succ_some hK1, e2]
      simp only [Option.getD_some]
      push_cast
      cases hl : lastPlayed plays (K + 1) with
      | none =>
        have hnone := eq_none_of_lastPlayed_none hl
        have hM : maxPlayed plays (K + 1) = 0 := maxPlayed_of_none hnone
        have hc : ¬ (PlaysContinuously plays K ∧ ¬ NewGround plays K) := by
          rintro ⟨⟨x', _, hx', _, _, _⟩, -⟩
          rw [hnone K (Nat.lt_succ_self K)] at hx'
          exact absurd hx' (by simp)
        rw [hl, hM] at ih
        simp only [Option.getD_none] at ih
        have hy0 := hpos (K + 1) y hK1
        rw [replayBefore_succ_of_not hc, hM, max_eq_left hy0]
        linarith
      | some x =>
        rw [hl] at ih
        simp only [Option.getD_some] at ih
        obtain ⟨-, hxplayed⟩ := lastPlayed_some hl
        have hxM : x ≤ maxPlayed plays (K + 1) := le_maxPlayed hxplayed (by omega)
        by_cases hcont : PlaysContinuously plays K
        · obtain ⟨x', y', hx', hy', h1, h2⟩ := hcont
          have hxx : x = x' := by
            have := lastPlayed_succ_some hx'
            rw [hl, Option.some.injEq] at this
            exact this
          have hyy : y' = y := by
            rw [hK1, Option.some.injEq] at hy'
            exact hy'.symm
          subst hxx hyy
          by_cases hng : NewGround plays K
          · have hc : ¬ (PlaysContinuously plays K ∧ ¬ NewGround plays K) := fun h => h.2 hng
            obtain ⟨_, y₂, _, hy₂, _, _, h3⟩ := hng
            rw [hK1, Option.some.injEq] at hy₂
            subst hy₂
            rw [replayBefore_succ_of_not hc, max_eq_left h3.le]
            linarith
          · have hle : y' ≤ maxPlayed plays (K + 1) := by
              by_contra hgt
              exact hng ⟨x, y', hx', hK1, h1, h2, not_le.mp hgt⟩
            have hadv := hslow K x y' hx' hK1 h1 h2
            rw [replayBefore_succ_of ⟨⟨x, y', hx', hK1, h1, h2⟩, hng⟩, max_eq_right hle]
            push_cast
            linarith
        · have hc : ¬ (PlaysContinuously plays K ∧ ¬ NewGround plays K) := fun h => hcont h.1
          have hmiss : x - y ≤ missedAt plays (K + 1) := by
            rw [missedAt_of_lastPlayed hK1 hl]
            push_cast
            have h1 : (0 : ℝ) ≤ ((⌊y - x - 1⌋ - (trailing plays (K + 1) : ℤ)).toNat : ℝ) :=
              Nat.cast_nonneg _
            have h2 : ((⌊1 - (y - x)⌋ : ℤ) : ℝ) ≤ ((⌊1 - (y - x)⌋.toNat : ℕ) : ℝ) := by
              exact_mod_cast Int.self_le_toNat _
            have h3 := Int.lt_floor_add_one (1 - (y - x))
            linarith
          rw [replayBefore_succ_of_not hc]
          rcases le_total y (maxPlayed plays (K + 1)) with hyM | hyM
          · rw [max_eq_right hyM]
            linarith
          · rw [max_eq_left hyM]
            linarith

/-- **Every step of continuous playback breaks new ground or goes over
ground already played.** Among the steps from output sample `a` to output
sample `b - 1`, those that break new ground and those of continuous playback
that do not are together the steps of continuous playback. -/
theorem newGroundCount_add_replay {a : ℕ} :
    ∀ b, a ≤ b →
      newGroundCount plays a b + replayBefore plays b + continuousBefore plays a
        = continuousBefore plays b + replayBefore plays a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base =>
    rw [(newGroundCount_of_le (plays := plays) a a le_rfl).1]
    omega
  | succ b hab ih =>
    by_cases hng : NewGround plays b
    · have hcont := hng.playsContinuously
      rw [newGroundCount_succ_of ⟨hab, hng⟩, continuousBefore_succ_of hcont,
        replayBefore_succ_of_not fun h => h.2 hng]
      omega
    · by_cases hcont : PlaysContinuously plays b
      · rw [newGroundCount_succ_of_not fun h => hng h.2, continuousBefore_succ_of hcont,
          replayBefore_succ_of ⟨hcont, hng⟩]
        omega
      · rw [newGroundCount_succ_of_not fun h => hng h.2, continuousBefore_succ_of_not hcont,
          replayBefore_succ_of_not fun h => hcont h.1]
        omega

/-- A frame on new ground of a step of a stretch is one of the frames of the
stretch. -/
theorem mem_newFrames_of {a k n : ℕ} (hak : a ≤ k) (hng : NewGround plays k)
    (hlo : maxPlayed plays (k + 1) < n) (hhi : (n : ℝ) ≤ maxPlayed plays (k + 1 + 1)) :
    ∀ c, k < c → n ∈ newFrames plays a c
  | 0, h => absurd h (Nat.not_lt_zero k)
  | j + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · have ih := mem_newFrames_of hak hng hlo hhi j hlt
      by_cases hc : a ≤ j ∧ NewGround plays j
      · rw [newFrames_succ_of hc]
        exact Finset.mem_union_left _ ih
      · rw [newFrames_succ_of_not hc]
        exact ih
    · rw [newFrames_succ_of ⟨hak, hng⟩]
      refine Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨?_, ?_⟩)
      · exact (Nat.floor_lt (maxPlayed_nonneg plays (k + 1))).mpr hlo
      · exact (Nat.le_floor_iff (maxPlayed_nonneg plays (k + 1 + 1))).mpr hhi

/-- The position played last is at most the largest position played. -/
theorem getD_lastPlayed_le_maxPlayed (plays : ℕ → Option ℝ) (K : ℕ) :
    (lastPlayed plays K).getD 0 ≤ maxPlayed plays K := by
  cases hl : lastPlayed plays K with
  | none => simpa using maxPlayed_nonneg plays K
  | some x =>
    obtain ⟨ht, hx⟩ := lastPlayed_some hl
    simp only [Option.getD_some]
    exact le_maxPlayed hx (by omega)

end Unisono.Spec
