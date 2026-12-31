-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Pace

/-!
# Missed samples at the receiver's current decision

Fix the actual command memory and the cache and timing guards of the
request. Allow any position within the speed, pace change, lag and jump
limits, or silence. The earliest feasible position minimizes the miss
count among plays for every possible last rendered sample. Only the
comparison with silence needs to know whether a command was erased.

This concerns the instantaneous miss cost. A different play can change
the buffer, timing costs, roughness and continuation value.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.SlotChoice
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

section Search

/-- An empty answer certifies that the predicate has no witness. -/
def Earliest (P : ℝ → Prop) (result : Option ℝ) : Prop :=
  (∀ x, result = some x → P x) ∧ (∀ y, P y → ∃ x, result = some x ∧ x ≤ y)

def inside (bounds : Option (ℝ × ℝ)) (x : ℝ) : Prop :=
  ∀ w, bounds = some w → x ∈ Set.Icc w.1 w.2

private theorem band (b : ServiceBand ℝ) (bounds : Option (ℝ × ℝ)) :
    Earliest (fun x => Position.contains b x ∧ inside bounds x) (b.firstIn bounds) := by
  let l := bounds.elim b.left (fun w => max b.left w.1)
  let r := bounds.elim b.right (fun w => min b.right w.2)
  let test := fun x => ∀ t, b.cut = some t → x < t
  have he (x : ℝ) : Position.contains b x ∧ inside bounds x ↔ l ≤ x ∧ x ≤ r ∧ test x := by
    cases bounds <;> simp [Position.contains,inside,l,r,test,max_le_iff,le_min_iff,
      and_assoc,and_left_comm,and_comm]
  have hf : b.firstIn bounds = if l ≤ r ∧ test l then some l else none := by
    have hc : (b.cut.elim true (AlgScalar.lt l) = true) ↔ test l := by
      cases ht : b.cut with
      | none => simp [test,ht]
      | some t =>
        change decide (l < t) = true ↔ _
        simp [test,ht]
    have h : b.firstIn bounds = if decide (l ≤ r) && b.cut.elim true (AlgScalar.lt l)
        then some l else none := by cases bounds <;> rfl
    simp only [h,Bool.and_eq_true,decide_eq_true_eq,hc]
  rw [hf]
  constructor
  · intro x hx
    split at hx
    next h => cases hx; exact (he l).mpr ⟨le_rfl,h⟩
    · contradiction
  · intro y hy
    obtain ⟨hl,hr,ht⟩ := (he y).mp hy
    exact ⟨l,ite_eq_left ⟨hl.trans hr,fun t h => hl.trans_lt (ht t h)⟩,hl⟩

private def combine (a b : Option ℝ) :=
  match b with
  | none => a
  | some x => some (a.elim x (sMin x))

private theorem merge {P Q : ℝ → Prop} {a b : Option ℝ}
    (ha : Earliest P a) (hb : Earliest Q b) :
    Earliest (fun x => P x ∨ Q x) (combine a b) := by
  constructor
  · intro z hz
    cases b with
    | none => exact Or.inl (ha.1 z hz)
    | some x =>
      cases a with
      | none => exact Or.inr (hb.1 z hz)
      | some y =>
        change some (min x y) = some z at hz
        cases hz
        rcases le_total x y with h | h
        · rw [min_eq_left h]; exact Or.inr (hb.1 _ rfl)
        · rw [min_eq_right h]; exact Or.inl (ha.1 _ rfl)
  · rintro z (h|h)
    · obtain ⟨x,rfl,hx⟩ := ha.2 z h
      cases b with
      | none => exact ⟨x,rfl,hx⟩
      | some y => exact ⟨min y x,rfl,(min_le_right ..).trans hx⟩
    · obtain ⟨x,rfl,hx⟩ := hb.2 z h
      cases a with
      | none => exact ⟨x,rfl,hx⟩
      | some y => exact ⟨min x y,rfl,(min_le_left ..).trans hx⟩

private theorem scan (bounds : Option (ℝ × ℝ)) (bs : List (ServiceBand ℝ))
    (P : ℝ → Prop) (best : Option ℝ) (hb : Earliest P best) :
    Earliest (fun x => P x ∨ ∃ b ∈ bs, Position.contains b x ∧ inside bounds x)
      (bs.foldl (fun a b => combine a (b.firstIn bounds)) best) := by
  induction bs generalizing best P with
  | nil => simpa using hb
  | cons b bs ih =>
    simpa [or_and_right,exists_or,or_assoc] using
      ih _ _ (merge hb (band b bounds))

/-- The controller can choose a position only inside a cache and timing
band and within its current motion limits. Silence is always available. -/
def feasible (o : ServiceOffer ℝ) (u : ℝ) (ctrl : Playout ℝ) (mem : Option (PlayMemory ℝ))
    (k : ℕ) (y : ℝ) : Prop :=
  Position.permits o y ∧ inside (mem.map (motionRange u ctrl o.target k)) y

theorem firstIn_correct (o : ServiceOffer ℝ) (u : ℝ) (ctrl : Playout ℝ)
    (mem : Option (PlayMemory ℝ)) (k : ℕ) :
    Earliest (feasible o u ctrl mem k) (o.firstIn u ctrl mem k) := by
  have h := scan (mem.map (motionRange u ctrl o.target k)) o.bands (fun _ => False) none
    ⟨fun _ h => by contradiction,fun _ h => h.elim⟩
  have he : feasible o u ctrl mem k =
      (fun x => False ∨ ∃ b ∈ o.bands, Position.contains b x ∧
        inside (mem.map (motionRange u ctrl o.target k)) x) := by
    funext x
    simp only [feasible,Position.permits_iff,false_or]
    exact propext ⟨fun ⟨⟨b,hb,hx⟩,h⟩ => ⟨b,hb,hx,h⟩,fun ⟨b,hb,hx,h⟩ => ⟨⟨b,hb,hx⟩,h⟩⟩
  rw [he,ServiceOffer.firstIn]
  dsimp only
  convert h using 2
  funext best b
  cases b.firstIn (mem.map (motionRange u ctrl o.target k)) <;> rfl

/-- The cheaper, wider position test safely rules out any constrained
play. The native evaluator uses this implication to avoid cache scans. -/
theorem positionAllowed_of_first {H : Type} {R : ℕ} [DecidableEq H]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) (st : AlgState H R ℝ)
    (now : ℝ) (r : Fin R) (orig : ℝ) (mem : Option (PlayMemory ℝ)) (k : ℕ)
    (hr : 0 < cfg.rate) (ha : 0 < p.lookahead) (hb : 0 < cfg.capBlock)
    (hs : AlignedSepHeld cfg.capBlock st.held) (hu : 0 ≤ p.knobs.speedBound)
    {y : ℝ} (hy : (serviceOffer cfg p h st now r orig k).firstIn p.knobs.speedBound
      p.playout mem k = some y) :
    positionAllowed cfg p h st now r orig mem k := by
  obtain ⟨hg,hm⟩ := (firstIn_correct ..).1 y hy
  have hmove : Position.motion p.knobs.speedBound k mem y := by
    cases hx : mem with
    | none => trivial
    | some a =>
      rcases a with ⟨i,x,v,b⟩
      have hl := hm _ (by rw [hx]; rfl)
      simp only [Position.motion]
      simp only [motionRange] at hl
      split at hl
      next hi =>
        rw [ite_eq_left hi]
        refine ⟨le_trans ?_ hl.1,hl.2.trans ?_⟩
        · rw [sub_eq_add_neg]
          exact add_le_add le_rfl (le_max_left ..)
        · exact add_le_add le_rfl (max_le (neg_le_self hu) (min_le_left ..))
      next hi =>
        rw [ite_eq_right hi]
        exact (le_max_left ..).trans hl.1
  by_cases hf : syncIsFresh cfg p.knobs h st now
  case neg => simp [Position.permits_iff,serviceOffer,hf] at hg
  by_cases he : stepAskedFenceOk cfg p h st now
  case neg => simp [Position.permits_iff,serviceOffer,he] at hg
  cases hc : st.capRef with
  | none => simp [Position.permits_iff,serviceOffer,hf,he,hc] at hg
  | some a =>
    rcases a with ⟨ref,read,target⟩
    rw [Position.service_guard cfg p h st r orig ref read k hr ha hb hs hf he hc] at hg
    simp only [positionAllowed,hf,he,hc,Bool.true_and]
    exact (Position.positionOpen_iff cfg p h st r orig ref read k mem hr ha hb hs).mpr
      ⟨y,hmove,hg⟩

/-- The evaluator's test with playback memory removed is exactly the
existence of a position in the request. It keeps the real cache,
timestamps, clock, schedule and timing guard. -/
theorem positionAllowed_none_iff {H : Type} {R : ℕ} [DecidableEq H]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H) (st : AlgState H R ℝ)
    (now : ℝ) (r : Fin R) (orig : ℝ) (k : ℕ)
    (hr : 0 < cfg.rate) (ha : 0 < p.lookahead) (hb : 0 < cfg.capBlock)
    (hs : AlignedSepHeld cfg.capBlock st.held) :
    positionAllowed cfg p h st now r orig none k ↔
      ∃ y, Position.permits (serviceOffer cfg p h st now r orig k) y := by
  by_cases hf : syncIsFresh cfg p.knobs h st now
  case neg => simp [positionAllowed,Position.permits_iff,serviceOffer,hf]
  by_cases he : stepAskedFenceOk cfg p h st now
  case neg => simp [positionAllowed,Position.permits_iff,serviceOffer,he]
  cases hc : st.capRef with
  | none => simp [positionAllowed,Position.permits_iff,serviceOffer,hf,he,hc]
  | some a =>
    rcases a with ⟨ref,read,target⟩
    rw [Position.service_guard cfg p h st r orig ref read k hr ha hb hs hf he hc]
    simp only [positionAllowed,hf,he,hc,Bool.true_and,
      Position.positionOpen_iff cfg p h st r orig ref read k none hr ha hb hs,
      Position.motion,true_and]

end Search

section Price

/-- Index and position of the last sample actually rendered before k. -/
def previous (f : ℕ → Option ℝ) (k : ℕ) : Option (ℕ × ℝ) :=
  (lastPlayed f k).map fun x => (k-1-trailing f k,x)

private theorem previous_succ (f : ℕ → Option ℝ) (k : ℕ) :
    previous f (k+1) = (f k).elim (previous f k) (fun y => some (k,y)) := by
  cases hy : f k with
  | none =>
    simp only [previous,lastPlayed_succ_none hy,trailing_succ_none hy,Option.elim_none,
      show k+1-1-(trailing f k+1) = k-1-trailing f k by omega]
  | some y => simp [previous,lastPlayed_succ_some hy,trailing_succ_some hy]

theorem score_eq (f : ℕ → Option ℝ) (k : ℕ) :
    slotMisses (previous f k) k (f k) = missedAt f k := by
  cases hy : f k with
  | none => exact (missedAt_of_none hy).symm
  | some y =>
    unfold previous
    cases hx : lastPlayed f k with
    | none =>
      have h : ¬ ∃ j < k, (f j).isSome := by
        rintro ⟨j,hj,hm⟩
        rw [eq_none_of_lastPlayed_none hx _ hj] at hm
        contradiction
      simp only [missedAt,hy,ite_eq_right h]
      rfl
    | some x =>
      have ht := (lastPlayed_some hx).1
      rw [missedAt_of_lastPlayed hy hx]
      change extraMissed x y (k-1-(k-1-trailing f k)) = _
      rw [show k-1-(k-1-trailing f k) = trailing f k by omega]
      rfl

private theorem extra_mono {x y z : ℝ} (hx : z < x) (hy : x ≤ y) (gap : ℕ) :
    extraMissed z x gap ≤ extraMissed z y gap := by
  have h : ⌊1-(x-z)⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith only [hx])
  change (⌊x-z-1⌋ - (gap : ℤ)).toNat + ⌊1-(x-z)⌋.toNat ≤
    (⌊y-z-1⌋ - (gap : ℤ)).toNat + ⌊1-(y-z)⌋.toNat
  exact Nat.add_le_add (Int.toNat_le_toNat (sub_le_sub
    (Int.floor_mono (sub_le_sub (sub_le_sub hy le_rfl) le_rfl)) le_rfl))
    (by omega)

theorem choice_cost (prev : Option (ℕ × ℝ)) (k : ℕ) (first : Option ℝ) :
    slotMisses prev k (serviceChoice prev k first) = min 1 (slotMisses prev k first) := by
  unfold serviceChoice
  split
  next h => exact (min_eq_right h).symm
  next h => exact (min_eq_left (le_of_not_ge h)).symm

end Price

section Motion

variable {u x y v t : ℝ} {q : Playout ℝ} {k : ℕ}

private theorem adjacent (hu : 0 ≤ u) (hg : 0 ≤ q.gain) (v e : ℝ) :
    let d := q.gain * (u+u)
    regulatedPace u q.gain v e ∈ Set.Icc (clampSymK u (v-d)) (clampSymK u (v+d)) := by
  intro d
  let a := (q.gain*q.gain / (sQ 2 1 - q.gain))*e - q.gain*v
  let z := max (-d) (min d a)
  have hd : 0 ≤ d := mul_nonneg hg (add_nonneg hu hu)
  have hz : z ∈ Set.Icc (-d) d := ⟨le_max_left ..,max_le (neg_le_self hd) (min_le_left ..)⟩
  have mono : Monotone (clampSymK u) :=
    fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  change clampSymK u (v+z) ∈ _
  rw [sub_eq_add_neg]
  exact ⟨mono (add_le_add le_rfl hz.1),mono (add_le_add le_rfl hz.2)⟩

private theorem restart (lo hi room t : ℝ) (lag : ℕ) (hl : 0 ≤ lo) (hr : 0 ≤ room) :
    let range := Set.Icc (max lo (min hi t - lag)) (max lo (hi+room))
    max lo (min hi t) ∈ range ∧ resumeFallback lag lo hi t room ∈ range := by
  intro range
  have hh := le_add_of_nonneg_right (a := hi) hr
  have hn : (0 : ℝ) ≤ lag := Nat.cast_nonneg _
  have h := (min_le_left hi t).trans hh
  refine ⟨⟨max_le_max le_rfl (sub_le_self _ hn),max_le_max le_rfl h⟩,?_⟩
  change max lo (max 0 (if AlgScalar.lt hi t then min t (hi+room) else t-lag)) ∈
    Set.Icc (max lo (min hi t - lag)) (max lo (hi+room))
  have hz : 0 ≤ max lo (hi+room) := hl.trans (le_max_left ..)
  split
  · exact ⟨max_le_max le_rfl ((sub_le_self _ hn).trans ((le_min (min_le_right ..) h).trans
      (le_max_right ..))), max_le (le_max_left ..) (max_le hz
        ((min_le_right ..).trans (le_max_right ..)))⟩
  next hlt =>
    have ht : t ≤ hi := le_of_not_gt (fun a => hlt (decide_eq_true a))
    rw [min_eq_right ht]
    exact ⟨max_le_max le_rfl (le_max_right ..), max_le (le_max_left ..)
      (max_le hz (((sub_le_self _ hn).trans (ht.trans hh)).trans (le_max_right ..)))⟩

private theorem step_range (hu : 0 ≤ u) (hg : 0 ≤ q.gain) (g : ℝ → Bool)
    (a : PlayMemory ℝ) (hx : 0 ≤ a.2.1)
    (hy : (playSampleStep u q g t (some a) k).2 = some y) :
    y ∈ Set.Icc (motionRange u q t k a).1 (motionRange u q t k a).2 := by
  rcases a with ⟨i,x,v,saved⟩
  have hx' : 0 ≤ x := hx
  let room := jumpRoom q saved (k-i)
  have hr : 0 ≤ room := add_nonneg (le_max_left ..)
    (mul_nonneg (le_max_left ..) (Nat.cast_nonneg _))
  have hb := restart (x+(1+u)) (x+((k-i : ℕ) : ℝ)*(1+u)) room t q.lagFrames
    (by positivity) hr
  simp only [playSampleStep] at hy
  simp only [motionRange]
  split_ifs at hy with ha <;> cases hy
  · rw [ite_eq_left ha]
    have h := adjacent hu hg v (t-(x+1))
    exact ⟨add_le_add le_rfl h.1,add_le_add le_rfl h.2⟩
  · rw [ite_eq_right ha]; exact hb.1
  · rw [ite_eq_right ha]; exact hb.2

private theorem forward (hu : 0 ≤ u) (hu' : u < 1) (a : PlayMemory ℝ)
    (hy : y ∈ Set.Icc (motionRange u q t k a).1 (motionRange u q t k a).2) :
    a.2.1 < y := by
  refine lt_of_lt_of_le ?_ hy.1
  rcases a with ⟨i,z,w,b⟩
  simp only [motionRange]
  split
  · exact lt_of_lt_of_le (show z < z+1 + -u by linarith only [hu'])
      (add_le_add le_rfl (le_max_left ..))
  · exact lt_of_lt_of_le (show z < z+(1+u) by linarith only [hu]) (le_max_left ..)

end Motion

section Comparison

/-- The last rendered sample can be older than the last issued one,
and its position can be smaller. -/
def compatible (mem : Option (PlayMemory ℝ)) (prev : Option (ℕ × ℝ)) : Prop :=
  ∀ d, prev = some d → ∃ a, mem = some a ∧ d.2 ≤ a.2.1

variable {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
  {o : ServiceOffer ℝ} {q : Playout ℝ} {m : Option (PlayMemory ℝ)}
  {k : ℕ} {prev : Option (ℕ × ℝ)}

include hu hu' in
/-- The same position minimizes misses among plays for every compatible
history. In particular the search needs no estimate of the last erasure. -/
theorem play_le (hc : compatible m prev) {y : ℝ} (hy : feasible o u q m k y) :
    slotMisses prev k (o.firstIn u q m k) ≤ slotMisses prev k (some y) := by
  have h := firstIn_correct o u q m k
  obtain ⟨x,hx,hxy⟩ := h.2 y hy
  rw [hx]
  cases hp : prev with
  | none => exact le_rfl
  | some d =>
    obtain ⟨a,ha,hda⟩ := hc d hp
    have hr := (h.1 x hx).2 (motionRange u q o.target k a) (by rw [ha]; rfl)
    exact extra_mono (hda.trans_lt (forward hu hu' a hr)) hxy _

/-- Legal actions include silence, whether or not playback has begun. -/
def legal (o : ServiceOffer ℝ) (u : ℝ) (q : Playout ℝ) (m : Option (PlayMemory ℝ))
    (k : ℕ) (a : Option ℝ) : Prop :=
  ∀ y, a = some y → feasible o u q m k y

theorem choice_legal (prev : Option (ℕ × ℝ)) :
    legal o u q m k (serviceChoice prev k (o.firstIn u q m k)) := by
  intro y hy
  unfold serviceChoice at hy
  split at hy
  · exact (firstIn_correct ..).1 y hy
  · contradiction

include hu hu' in
theorem choice_le (hc : compatible m prev) {a : Option ℝ} (ha : legal o u q m k a) :
    slotMisses prev k (serviceChoice prev k (o.firstIn u q m k)) ≤
      slotMisses prev k a := by
  rw [choice_cost]
  cases a with
  | none => exact min_le_left ..
  | some y => exact (min_le_right ..).trans (play_le hu hu' hc (ha y rfl))

end Comparison

section Trajectory

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (S) (W) la r
local notation "cmd" => commandPosition dep la c hk p r
local notation "closed" => callbackClosed (World.speaker (W) r)
local notation "ctrlPace" => DerivedParams.playout (tightParamsOfDeployment dep la c kn)
local notation "u" => TightKnobs.speedBound kn
local notation "offer" => Position.offerAt dep la c hk p r

/-- The witness reconstructs only the actual receiver's memory. -/
def memory : ℕ → Option (PlayMemory ℝ) := (Pace.offer_run dep la c hk p r).choose

local notation "mem" => memory dep la c hk p r

theorem step (k : ℕ) :
    playSampleStep u ctrlPace (Position.permits (offer k)) (offer k).target (mem k) k =
      (mem (k+1), cmd k) :=
  (Pace.offer_run dep la c hk p r).choose_spec.2 k

/-- If the last command met its deadline, the last physical output is
known. Otherwise it may be any earlier output dominated by that command. -/
theorem history (k : ℕ) :
    compatible (mem k) (previous F k) ∧
    ∀ a, mem k = some a → 0 ≤ a.2.1 ∧
      (¬closed a.1 → previous F k = some (a.1,a.2.1)) := by
  induction k with
  | zero =>
    have h : mem 0 = none := (Pace.offer_run dep la c hk p r).choose_spec.1
    simp [compatible,previous,lastPlayed,h]
  | succ k ih =>
    have hs := step dep la c hk p r k
    have hw := (playSampleStep_props (ctrl := ctrlPace) hk.speedBound_nonneg
      (Position.permits (offer k)) (offer k).target (mem k) k).1
    rw [hs] at hw
    rw [previous_succ,commandPosition_played dep la c hk]
    cases hy : cmd k with
    | none =>
      rw [hy] at hw
      change mem (k+1) = mem k at hw
      rw [hw,ite_self]
      exact ih
    | some y =>
      rw [hy] at hw
      obtain ⟨v,hv⟩ := hw
      change mem (k+1) = some (k,y,v) at hv
      have hm (a : PlayMemory ℝ) (ha : mem k = some a) : a.2.1 < y := by
        have hh := congrArg Prod.snd hs
        rw [ha,hy] at hh
        exact forward hk.speedBound_nonneg hk.speedBound_lt_one a
          (step_range hk.speedBound_nonneg (tightParams_lqrGain_nonneg dep la c kn)
            _ a (ih.2 a ha).1 hh)
      have hn : 0 ≤ y := by
        cases ha : mem k with
        | some a => exact (ih.2 a ha).1.trans (hm a ha).le
        | none =>
          rw [ha,hy] at hs
          simp only [playSampleStep] at hs
          split_ifs at hs with h <;> cases (Prod.mk.inj hs).2
          exact le_of_not_gt (fun hlt => h (decide_eq_true hlt))
      rw [hv]
      constructor
      · intro d hd
        refine ⟨_,rfl,?_⟩
        split at hd
        · obtain ⟨a,ha,hda⟩ := ih.1 d hd
          exact hda.trans (hm a ha).le
        · change some (k,y) = some d at hd
          cases hd
          exact le_rfl
      · rintro _ he
        cases he
        exact ⟨hn,fun h => by rw [ite_eq_right h]; rfl⟩

/-- Every issued position belongs to the set searched by firstIn. -/
theorem command_legal (k : ℕ) :
    legal (offer k) u ctrlPace (mem k) k (cmd k) := by
  intro y hy
  have hh := congrArg Prod.snd (step dep la c hk p r k)
  rw [hy] at hh
  refine ⟨playSampleStep_guard_true _ _ _ _ hh,?_⟩
  intro w hw
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [ha] at hh
  exact step_range hk.speedBound_nonneg (tightParams_lqrGain_nonneg dep la c kn) _
    a ((history dep la c hk p r k).2 a ha).1 hh

/-- Earliest position under the guard and motion constraints. -/
def first (k : ℕ) := (offer k).firstIn u ctrlPace (mem k) k

def issued (k : ℕ) := (mem k).map fun (i,x,_) => (i,x)

/-- The receiver can compute this action without learning about erasures. -/
def proposal (k : ℕ) := serviceChoice (issued dep la c hk p r k) k (first dep la c hk p r k)

local notation "localPlay" => proposal dep la c hk p r
local notation "bestPlay" => first dep la c hk p r
local notation "lastCmd" => issued dep la c hk p r

theorem proposal_le (k : ℕ) {a : Option ℝ} (ha : legal (offer k) u ctrlPace (mem k) k a) :
    slotMisses (lastCmd k) k (localPlay k) ≤ slotMisses (lastCmd k) k a := by
  refine choice_le hk.speedBound_nonneg hk.speedBound_lt_one ?_ ha
  intro d hd
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨b,hb,le_rfl⟩

/-- Actual miss cost of a candidate at this request, including a
device deadline that erases every candidate. -/
def cost (k : ℕ) (a : Option ℝ) : ℕ :=
  if closed k then 1 else slotMisses (previous F k) k a

/-- Minimum at this state, with exact information about earlier erasures. -/
def minimum (k : ℕ) : ℕ := min 1 (cost dep la c (kn := kn) p r k (bestPlay k))

local notation "score" => cost dep la c (kn := kn) p r
local notation "floorAt" => minimum dep la c hk p r

theorem cost_command (k : ℕ) : score k (cmd k) = missedAt F k := by
  rw [← score_eq,cost]
  conv_rhs => arg 3; rw [commandPosition_played dep la c hk]
  split <;> rfl

theorem best_le (k : ℕ) {y : ℝ} (hy : feasible (offer k) u ctrlPace (mem k) k y) :
    score k (bestPlay k) ≤ score k (some y) := by
  unfold cost
  split
  · exact le_rfl
  exact play_le hk.speedBound_nonneg hk.speedBound_lt_one (history dep la c hk p r k).1 hy

theorem minimum_le (k : ℕ) {a : Option ℝ} (ha : legal (offer k) u ctrlPace (mem k) k a) :
    floorAt k ≤ score k a := by
  cases a with
  | none =>
    have h : score k none = 1 := by unfold cost; split <;> rfl
    rw [h]
    exact min_le_left ..
  | some y => exact (min_le_right ..).trans (best_le dep la c hk p r k (ha y rfl))

theorem attained (k : ℕ) :
    let a := serviceChoice (previous F k) k (bestPlay k)
    legal (offer k) u ctrlPace (mem k) k a ∧ score k a = floorAt k := by
  dsimp only
  refine ⟨choice_legal _,?_⟩
  unfold minimum cost
  split
  · rfl
  exact choice_cost ..

theorem actual_ge (k : ℕ) : floorAt k ≤ missedAt F k :=
  (minimum_le dep la c hk p r k (command_legal dep la c hk p r k)).trans_eq
    (cost_command dep la c hk p r k)

theorem proposal_ge (k : ℕ) : floorAt k ≤ score k (localPlay k) :=
  minimum_le dep la c hk p r k (choice_legal _)

/-- Price of using the last issued command to evaluate the earliest
play. Only the comparison with one miss matters for this price. -/
def information (k : ℕ) := score k (localPlay k) - floorAt k

local notation "info" => information dep la c hk p r

theorem information_zero (k : ℕ) (h : previous F k = lastCmd k) : info k = 0 := by
  have he := (attained dep la c hk p r k).2
  rw [h] at he
  exact Nat.sub_eq_zero_of_le he.le

/-- Positive error requires an erased last command and a timely current
request. Other timing failures cannot contribute to this particular term. -/
theorem information_requires_erasure (k : ℕ) (h : 0 < info k) :
    ¬closed k ∧ ∃ a, mem k = some a ∧ closed a.1 := by
  have hh := history dep la c hk p r k
  constructor
  · intro hc
    simp only [information,minimum,cost,ite_eq_left hc,min_self,Nat.sub_self] at h
    exact lt_irrefl _ h
  · by_contra! hn
    refine (Nat.ne_of_gt h) (information_zero dep la c hk p r k ?_)
    unfold issued
    cases hm : mem k with
    | some a => exact (hh.2 a hm).2 (hn a hm)
    | none =>
      cases hx : previous F k with
      | none => rfl
      | some x =>
        obtain ⟨a,ha,_⟩ := hh.1 x hx
        rw [hm] at ha
        contradiction

/-- Regret of the plug-in decision is bounded by the absolute error
in its estimate of incremental skips. The deadline cancels on late slots. -/
theorem information_le (k : ℕ) :
    (info k : ℝ) ≤ if closed k then 0 else
      |(slotMisses (lastCmd k) k (bestPlay k) : ℝ) - slotMisses (previous F k) k (bestPlay k)| := by
  by_cases hc : closed k
  · simp [information,minimum,cost,hc]
  rw [ite_eq_right hc,information,proposal,serviceChoice,minimum,cost,cost,ite_eq_right hc,
    ite_eq_right hc]
  let a := slotMisses (lastCmd k) k (bestPlay k)
  let b := slotMisses (previous F k) k (bestPlay k)
  have h : ((a-b : ℕ) : ℝ) ≤ |(a:ℝ)-b| := by
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h]
      exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
      exact abs_nonneg _
  split
  next ha =>
    change ((b-min 1 b : ℕ) : ℝ) ≤ |(a:ℝ)-b|
    rw [abs_sub_comm]
    rcases le_total a b with hab|hab
    · refine le_trans (Nat.cast_le.mpr (show b-min 1 b ≤ b-a from by omega)) ?_
      rw [Nat.cast_sub hab]
      exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ min 1 b),Nat.cast_zero]
      exact abs_nonneg _
  next ha =>
    change ((1-min 1 b : ℕ) : ℝ) ≤ _
    exact (Nat.cast_le.mpr (show 1-min 1 b ≤ a-b from by omega)).trans h

/-- Minimum cost above the device floor at the actual incoming state.
Earlier actions can change this cost. -/
def restriction (k : ℕ) := if closed k then 0 else floorAt k

/-- Excess over the better of the issued decision and the local proxy. -/
def decision (k : ℕ) := missedAt F k - score k (localPlay k)

/-- Only charge the information loss that remains if the implemented
decision happened to do better than the local proxy. -/
def remainingInfo (k : ℕ) := min (missedAt F k) (score k (localPlay k)) - floorAt k

local notation "action" => decision dep la c hk p r
local notation "residual" => remainingInfo dep la c hk p r
local notation "forced" => restriction dep la c hk p r

/-- No position passes the actual cache and timing checks, even after
discarding all motion constraints and changing every earlier command.
A late callback already contributes to the common device floor. -/
def emptyOffer (k : ℕ) : ℕ :=
  if closed k ∨ ∃ y, Position.permits (offer k) y then 0 else 1

local notation "emptyAt" => emptyOffer dep la c hk p r

theorem emptyOffer_le (k : ℕ) : emptyAt k ≤ forced k := by
  unfold emptyOffer
  split
  · exact Nat.zero_le _
  next h =>
    have hn : bestPlay k = none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro x hx
      exact h (Or.inr ⟨x,((firstIn_correct ..).1 x hx).1⟩)
    rw [restriction,ite_eq_right (mt Or.inl h),minimum,hn,cost,ite_eq_right (mt Or.inl h)]
    exact le_rfl

/-- Part of the current-state minimum that another playback history
might avoid, with the same incoming offers. It includes source skips
at plays where even the best current action costs one miss. -/
def historyCost (k : ℕ) : ℕ := forced k - emptyAt k

local notation "pastCost" => historyCost dep la c hk p r

theorem restriction_eq (k : ℕ) : forced k = emptyAt k + pastCost k :=
  (Nat.add_sub_of_le (emptyOffer_le dep la c hk p r k)).symm

theorem remainingInfo_le (k : ℕ) : residual k ≤ info k :=
  Nat.sub_le_sub_right (min_le_right ..) _

theorem regret_eq (k : ℕ) : action k + residual k = missedAt F k - floorAt k := by
  have h := actual_ge dep la c hk p r k
  have h' := proposal_ge dep la c hk p r k
  unfold decision remainingInfo
  omega

theorem slot_eq (k : ℕ) :
    missedAt F k = (if closed k then 1 else 0) + (forced k + action k + residual k) := by
  have ha := actual_ge dep la c hk p r k
  rw [add_assoc (forced k),regret_eq,restriction]
  split
  next hc =>
    rw [missedAt_of_none (callbackClosed_none la (S) (W) r k hc)]
    simp [minimum,cost,hc]
  · omega

local notation "M" => (c.missed : ℝ)

/-- Price the receiver's freedom to change its entire playback history.
The mask marks slots where the comparison policy can also overcome
an empty offer. The true mask gives back the full receiver debit. -/
def comparisonBill (reopens : ℕ → Bool) (n : ℕ) : ℝ :=
  M * ∑ k ∈ range n, (((if reopens k then emptyAt k else 0) +
    pastCost k + action k + residual k : ℕ) : ℝ)

/-- Part of missed-sample cost above the common callback floor. -/
def bill (n : ℕ) : ℝ := comparisonBill dep la c hk p r (fun _ => true) n

/-- Even an arbitrarily different receiver history cannot avoid the
empty offers unless the comparator plays outside the original guard. -/
def playbackRoom (n : ℕ) : ℝ := comparisonBill dep la c hk p r (fun _ => false) n

theorem comparisonBill_le (reopens : ℕ → Bool) (n : ℕ) :
    comparisonBill dep la c hk p r reopens n ≤ bill dep la c hk p r n := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => Nat.cast_le.mpr ?_) c.missed.coe_nonneg
  simp only [↓reduceIte]
  split <;> omega

theorem receiver_eq (n : ℕ) :
    receiverLossAt dep la c hk p r n = bill dep la c hk p r n := by
  have he := receiver_service_eq dep la c hk p r n
  dsimp only at he
  rw [add_assoc] at he
  change _ = _ + receiverLossAt dep la c hk p r n at he
  refine add_left_cancel (he.symm.trans ?_)
  rw [Gap.bill,bill,comparisonBill,Gap.optimum,Gap.occurrences,← mul_add,← sum_add_distrib]
  refine congrArg (M * ·) (sum_congr rfl fun k _ => ?_)
  rw [slot_eq dep la c hk p r k,restriction_eq dep la c hk p r k,Nat.cast_add]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,↓reduceIte]

/-- A timely silent slot with a position available at the recorded
request, if all constraints from earlier commands are removed. -/
def openMute (k : ℕ) : Bool :=
  decide (F k = none ∧ ¬closed k ∧ ∃ y, Position.permits (offer k) y)

def openPrice (n : ℕ) : ℝ := M * Gap.occurrences n (openMute dep la c hk p r)

/-- The only possible improvements with the same offers are the
open muted slots and the extra misses on slots that actually play.
Their sum is a ceiling. It need not be jointly attainable. -/
theorem playbackRoom_eq (n : ℕ) :
    playbackRoom dep la c hk p r n = openPrice dep la c hk p r n + M * Gap.skips n F := by
  rw [playbackRoom,comparisonBill,openPrice,Gap.occurrences,Gap.skips,← mul_add,← sum_add_distrib]
  apply congrArg (M * ·)
  refine sum_congr rfl fun k _ => ?_
  have hs := slot_eq dep la c hk p r k
  rw [restriction_eq dep la c hk p r k] at hs
  simp only [openMute,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte,zero_add]
  cases hy : F k with
  | none =>
    rw [missedAt_of_none hy] at hs
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,add_zero,true_and]
    unfold emptyOffer at hs
    by_cases hd : closed k
    · simp only [hd,↓reduceIte,true_or,not_true_eq_false,false_and] at hs ⊢
      exact_mod_cast (show pastCost k + action k + residual k = 0 by omega)
    · rw [ite_eq_right hd] at hs
      by_cases hp : ∃ y, Position.permits (offer k) y
      · rw [ite_eq_left (Or.inr hp)] at hs
        rw [ite_eq_left ⟨hd,hp⟩]
        exact_mod_cast (show pastCost k + action k + residual k = 1 by omega)
      · rw [ite_eq_right (not_or.mpr ⟨hd,hp⟩)] at hs
        rw [ite_eq_right (fun h => hp h.2)]
        exact_mod_cast (show pastCost k + action k + residual k = 0 by omega)
  | some y =>
    have hd : ¬closed k := fun h => by
      rw [callbackClosed_none la (S) (W) r k h] at hy
      contradiction
    have hc := hy
    rw [commandPosition_played dep la c hk,ite_eq_right hd] at hc
    have he : emptyAt k = 0 :=
      ite_eq_left (Or.inr ⟨y,(command_legal dep la c hk p r k y hc).1⟩)
    rw [ite_eq_right hd,he,zero_add,zero_add] at hs
    simp only [Option.isSome_some,reduceCtorEq,false_and,↓reduceIte,zero_add,hs]

section ComparisonPolicy

variable {Msg : Type} (τ : CodedSolution H R Msg)
local notation "alt" => CodedSolution.plays τ (W) la r

/-- Count favorable differences at each slot without using losses
elsewhere to cancel them. Both histories score their own skips. -/
def savedMisses (n : ℕ) : ℝ :=
  M * ∑ k ∈ range n, ((missedAt F k - missedAt alt k : ℕ) : ℝ)

/-- An alternative with no miss must play, including when the current
offer was empty. No agreement of the two histories is assumed. -/
theorem savedMisses_le (n : ℕ) :
    savedMisses dep la c (kn := kn) p r τ n ≤
      comparisonBill dep la c hk p r (fun k => missedAt alt k == 0) n := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => Nat.cast_le.mpr ?_) c.missed.coe_nonneg
  rw [slot_eq dep la c hk p r k,restriction_eq dep la c hk p r k]
  by_cases hd : closed k
  · rw [missedAt_of_none (callbackClosed_none la τ (W) r k hd),ite_eq_left hd,
      emptyOffer,ite_eq_left (Or.inl hd)]
    omega
  · rw [ite_eq_right hd]
    have hu : emptyAt k ≤ 1 := by unfold emptyOffer; split <;> omega
    simp only [beq_iff_eq]
    split <;> omega

/-- Same offers means only that each position actually played by the
competitor passes the recorded request's cache and timing guard.
Its previous plays, speed choices, and information can all differ. -/
def usesOffers (n : ℕ) : Prop :=
  ∀ k < n, ∀ y, alt k = some y → Position.permits (offer k) y

theorem savedMisses_le_playbackRoom (n : ℕ) (h : usesOffers dep la c hk p r τ n) :
    savedMisses dep la c (kn := kn) p r τ n ≤ playbackRoom dep la c hk p r n := by
  refine (savedMisses_le dep la c hk p r τ n).trans_eq ?_
  apply congrArg (M * ·)
  refine sum_congr rfl fun k hk' => ?_
  by_cases hz : missedAt alt k = 0
  · have he : emptyAt k = 0 := by
      cases hy : alt k with
      | none => exact absurd ((missedAt_of_none hy).symm.trans hz) one_ne_zero
      | some y => exact ite_eq_left (Or.inr ⟨y,h k (mem_range.mp hk') y hy⟩)
    simp only [he,ite_self]
  · simp only [beq_iff_eq,hz,Bool.false_eq_true,↓reduceIte]

end ComparisonPolicy

/-- Possible immediate improvement over the implemented action. -/
def regret (n : ℕ) : ℝ :=
  M * ∑ k ∈ range n, ((action k + residual k : ℕ) : ℝ)

/-- Only muted slots with a feasible zero-miss play. No skip on a
played slot and no compulsory device failure enters this count. -/
def saveMute (n : ℕ) : ℝ :=
  M * ∑ k ∈ range n, if (F k).isSome then 0 else ((1 - floorAt k : ℕ) : ℝ)

/-- Reduction in extra skips if the miss component alone determined
the decision at played slots. -/
def saveSkip (n : ℕ) : ℝ :=
  M * ∑ k ∈ range n, if (F k).isSome then ((missedAt F k - floorAt k : ℕ) : ℝ) else 0

theorem split_regret (n : ℕ) :
    regret dep la c hk p r n = saveMute dep la c hk p r n + saveSkip dep la c hk p r n := by
  rw [regret,saveMute,saveSkip,← mul_add,← sum_add_distrib]
  refine congrArg (M * ·) (sum_congr rfl fun k _ => ?_)
  rw [regret_eq]
  cases h : F k with
  | none => rw [missedAt_of_none h]; simp
  | some y => simp

theorem regret_le (n : ℕ) : regret dep la c hk p r n ≤ receiverLossAt dep la c hk p r n := by
  rw [receiver_eq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => Nat.cast_le.mpr ?_) c.missed.coe_nonneg
  exact Nat.add_le_add_right (Nat.le_add_left ..) _

theorem saveSkip_le (n : ℕ) :
    saveSkip dep la c hk p r n ≤ M * Gap.skips n F := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) c.missed.coe_nonneg
  split
  · exact Nat.cast_le.mpr (Nat.sub_le ..)
  · exact le_rfl

/-- One initial jump balance for the whole prefix, even through
arbitrarily many erased commands or changes of schedule. -/
theorem regret_bound (n : ℕ) :
    regret dep la c hk p r n ≤ saveMute dep la c hk p r n +
      M * (max 0 (ctrlPace).jumpCap + (u + max 0 (ctrlPace).jumpRefill) * n) := by
  rw [split_regret]
  exact add_le_add le_rfl ((saveSkip_le dep la c hk p r n).trans
    (mul_le_mul_of_nonneg_left (Pace.skips_le dep la c hk p r n) c.missed.coe_nonneg))

/-- Full-prior substitution for the service part of the receiver debit. -/
theorem serviceExcessRate_eq_bill :
    serviceExcessRate dep la c (kn := kn) = servicePriceRate dep (bill dep la c hk) := by
  rw [serviceExcessRate_eq dep la c hk]
  simp_rw [receiverLossPrefix,receiver_eq dep la c hk]
  rfl

end Trajectory

section Rates
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "W" p:max => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" p:max => CodedSolution.plays (S) (W p) la

theorem measurable_skips (t : Time) :
    Measurable (skipPrefix dep la c (kn := kn) t) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable fun p => serviceCost c (W p) (F p) t := by
    have hh := measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la
      { c with sync := 0, latency := 0, tracking := 0, roughness := 0 } t
    simpa only [World.accruedCost,serviceCost,ENNReal.coe_zero,zero_mul,zero_add] using hh
  have he (p : UnifiedSpace H R) :
      serviceCost c (W p) (F p) t - c.missed * Restart.mutes dep la c kn t p =
        skipPrefix dep la c (kn := kn) t p := by
    have hf : serviceCost c (W p) (F p) t ≠ ⊤ := by
      rw [serviceCost_eq]
      by_cases hr : R = 0
      · subst R
        simp
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hr))
        (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
    rw [Restart.serviceCost_eq_mutes_add_skips] at hf ⊢
    exact ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top hf le_self_add)
  rw [show skipPrefix dep la c (kn := kn) t = _ from (funext he).symm]
  exact hm.sub (measurable_const.mul (Restart.measurable_mutes dep la c (kn := kn) t))

local notation "PrefixPrice" => UnifiedSpace H R → Fin R → ℕ → ℝ

/-- The comparator can avoid the charge for an empty offer only by
delivering a zero-miss play there. Count this on the same prefix as
the opportunities from changing earlier decisions. -/
def comparisonPrice {Msg : Type} (τ : CodedSolution H R Msg) : PrefixPrice :=
  fun p r => comparisonBill dep la c hk p r (fun k => missedAt (τ.plays (W p) la r) k == 0)

theorem savedMissesRate_le {Msg : Type} (τ : CodedSolution H R Msg) :
    servicePriceRate dep (fun p r => savedMisses dep la c (kn := kn) p r τ) ≤
      servicePriceRate dep (comparisonPrice dep la c hk τ) ∧
    servicePriceRate dep (comparisonPrice dep la c hk τ) ≤
      serviceExcessRate dep la c (kn := kn) := by
  rw [serviceExcessRate_eq_bill dep la c hk]
  exact ⟨servicePriceRate_mono dep fun p r => savedMisses_le dep la c hk p r τ,
    servicePriceRate_mono dep fun p r => comparisonBill_le dep la c hk p r _⟩

/-- With the recorded offers, the alternative can change its entire
history. This restriction on the comparator is unnecessary above. -/
theorem savedMissesRate_le_playbackRoom {Msg : Type} (τ : CodedSolution H R Msg)
    (h : ∀ p r n, usesOffers dep la c hk p r τ n) :
    servicePriceRate dep (fun p r => savedMisses dep la c (kn := kn) p r τ) ≤
      servicePriceRate dep (playbackRoom dep la c hk) :=
  servicePriceRate_mono dep fun p r n => savedMisses_le_playbackRoom dep la c hk p r τ n (h p r n)

include hk in
private theorem rate_with_skips (f g : PrefixPrice)
    (h : ∀ p r n, f p r n ≤ g p r n + c.missed * Gap.skips n ((F p) r)) :
    servicePriceRate dep f ≤ servicePriceRate dep g + Pace.jumpRate dep la c kn := by
  unfold servicePriceRate
  refine le_trans ?_ ((longRun_add_le _ _).trans
    (add_le_add le_rfl (Pace.skipRate_le dep la c hk)))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_right _ (measurable_skips dep la c (kn := kn) t)]
  refine lintegral_mono fun p => ?_
  rw [skipPrefix,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  exact (ENNReal.ofReal_le_ofReal (h p r _)).trans (ENNReal.ofReal_add_le ..)

/-- Price only the timely muted slots with a nonempty guard, plus the
long-run speed and refill allowance for extra skipped source frames. -/
theorem playbackRoomRate_le :
    servicePriceRate dep (playbackRoom dep la c hk) ≤
      servicePriceRate dep (openPrice dep la c hk) + Pace.jumpRate dep la c kn :=
  rate_with_skips dep la c hk _ _ fun p r n => (playbackRoom_eq dep la c hk p r n).le

/-- On the actual incoming state the smaller immediate comparison
needs only zero-miss alternatives to muted outputs and extra skips. -/
theorem regretRate_le :
    servicePriceRate dep (regret dep la c hk) ≤ servicePriceRate dep (saveMute dep la c hk) +
      Pace.jumpRate dep la c kn := by
  apply rate_with_skips dep la c hk
  intro p r n
  rw [split_regret]
  exact add_le_add le_rfl (saveSkip_le dep la c hk p r n)

include hk in
theorem serviceExcessRate_finite :
    serviceExcessRate dep la c (kn := kn) < ⊤ := by
  rw [serviceExcessRate_eq_bill dep la c hk]
  have h : servicePriceRate dep (bill dep la c hk) ≤ Pace.missedRate dep la c kn := by
    refine limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
    rw [serviceCost_eq]
    refine mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal ?_) _
    rw [receiver_service_eq dep la c hk,add_assoc,← receiver_eq dep la c hk]
    exact le_add_of_nonneg_left (Gap.optimum_nonneg _ _ c.missed.coe_nonneg)
  refine lt_of_le_of_lt (h.trans (Pace.missedRate_le dep la c hk)) ?_
  unfold Pace.jumpRate
  finiteness

theorem playbackRoomRate_finite :
    servicePriceRate dep (playbackRoom dep la c hk) < ⊤ := by
  refine lt_of_le_of_lt ?_ (serviceExcessRate_finite dep la c hk)
  rw [serviceExcessRate_eq_bill dep la c hk]
  exact servicePriceRate_mono dep fun p r => comparisonBill_le dep la c hk p r _

theorem regretRate_finite :
    servicePriceRate dep (regret dep la c hk) < ⊤ := by
  refine lt_of_le_of_lt ?_ (serviceExcessRate_finite dep la c hk)
  rw [serviceExcessRate_eq_bill dep la c hk]
  exact servicePriceRate_mono dep fun p r n =>
    (regret_le dep la c hk p r n).trans_eq (receiver_eq dep la c hk p r n)

end Rates
end Unisono.Solutions.Tight.Bellman.SlotChoice
