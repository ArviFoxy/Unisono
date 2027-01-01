-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Service

/-!
# Recovery of playback after a withheld command

A silent request leaves the receiver memory unchanged. In the proof we
can erase its guard and still replay exactly the same commands. This
reduces the forward displacement needed before the next restart. Price
excess lead using that reduction, while retaining the ordinary speed
limit for a receiver that is behind. Only offers enter the resulting
lower count, before device deadlines.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Service
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open CleanWindows OfferCone

set_option linter.concreteInstances false

namespace Recovery

private def blank : ServiceOffer ℝ := ⟨0,[]⟩

private theorem blank_step (u : ℝ) (ctrl : Playout ℝ) (m : Option (PlayMemory ℝ)) (k : ℕ) :
    playSampleStep u ctrl (Position.permits blank) blank.target m k = (m,none) := by
  have h (x : ℝ) : Position.permits blank x = false := by
    simp [Position.permits,blank]
  rcases m with _ | ⟨i,x,v,w⟩ <;> simp only [playSampleStep,h,Bool.false_eq_true,ite_false] <;>
    split <;> rfl

private def replay (offers : ℕ → ServiceOffer ℝ) (pos : ℕ → Option ℝ) (a k : ℕ) :=
  if a ≤ k ∧ pos k = none then blank else offers k

private theorem history_eq (u g : ℝ) (f h : ℕ → ServiceOffer ℝ) (k : ℕ)
    (he : ∀ i < k, f i = h i) : Cone.history u g f k = Cone.history u g h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Cone.history,Cone.history,he k (Nat.lt_succ_self _),
      ih (fun i hi => he i (Nat.lt_succ_of_lt hi))]

/-- Erase silent requests strictly before the tested slot. Its own
offer must remain in place even when the command was withheld. -/
private theorem replay_forces {u : ℝ} {ctrl : Playout ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (offers : ℕ → ServiceOffer ℝ) (pos : ℕ → Option ℝ) (mem : ℕ → Option (PlayMemory ℝ))
    (hz : mem 0 = none)
    (run : ∀ i, playSampleStep u ctrl (Position.permits (offers i)) (offers i).target (mem i) i =
      (mem (i+1),pos i)) (a k : ℕ)
    (ht : forces (Cone.history u ctrl.gain (replay offers pos a) k) u ctrl.gain (offers k)) :
    (pos k).isSome := by
  let edited i := if i < k then replay offers pos a i else offers i
  have hr (i : ℕ) : playSampleStep u ctrl (Position.permits (edited i)) (edited i).target
      (mem i) i = (mem (i+1),pos i) := by
    by_cases hi : i < k
    · rw [show edited i = replay offers pos a i from ite_eq_left hi,replay]
      split
      next h =>
        have hm := (playSampleStep_props (ctrl := ctrl) hu (Position.permits (offers i))
          (offers i).target (mem i) i).1
        rw [run i,h.2] at hm
        have same : mem (i+1) = mem i := hm
        rw [blank_step,same,h.2]
      exact run i
    rw [show edited i = offers i from ite_eq_right hi]
    exact run i
  refine Feedback.forced hu hu' edited pos mem hz hr k (Bool.or_eq_true_iff.mpr (.inl
    (Cone.clear_forces u edited ctrl hu ((Cone.forces_iff ..).mp ?_))))
  rw [history_eq u ctrl.gain edited (replay offers pos a) k (fun i hi => ite_eq_left hi),
    show edited k = offers k from ite_eq_right (lt_irrefl k)]
  exact ht

section Budget
variable (u g step : ℝ)
local notation "lead" => leadStep u step
local notation "d" => PaceEnvelope.radius u g
local notation "fast" => (1+u)

/-- One remaining slot covers `step` frames of lag or `lead` frames
of lead. The two endpoint constraints are allowed to cross. -/
private def Covers (v : ℝ) (past ref : Option (ℝ × ℝ)) : Prop :=
  ∀ x, past = some x → ∃ y, ref = some y ∧ y.1 ≤ x.1 + step*v ∧ x.2 ≤ y.2 + lead*v

private theorem lead_pos (hs : 0 < step) : 0 < lead := by
  change 0 < step + (slow u + slow u - fast)
  exact add_pos_of_pos_of_nonneg hs (sub_nonneg.mpr (Cone.slow_step u).2)

private theorem cost_nonneg (outer inner : Option (ℝ × ℝ)) :
    0 ≤ recoveryCost u step outer inner := by
  cases outer <;> cases inner <;> first | exact le_rfl | exact le_max_left ..

private theorem opening_covers (hs : 0 < step) {past ref : Option (ℝ × ℝ)}
    (he : ref = none → past = none) :
    Covers u step (recoveryCost u step ref past) past ref := by
  rintro x hx
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (show ref ≠ none from
    fun h => by rw [he h] at hx; contradiction)
  refine ⟨y,hy,?_⟩
  rw [hx,hy]
  let fee := recoveryCost u step (some y) (some x)
  have hl : (y.1-x.1)/step ≤ fee := le_max_of_le_right (le_max_left ..)
  have hh : (x.2-y.2)/lead ≤ fee := le_max_of_le_right (le_max_right ..)
  exact ⟨by change y.1 ≤ x.1 + step*fee
            linarith only [(div_le_iff₀ hs).mp hl],
    by change x.2 ≤ y.2 + lead*fee
       linarith only [(div_le_iff₀ (lead_pos u step hs)).mp hh]⟩

private theorem merge_covers {v : ℝ} {x y a b : Option (ℝ × ℝ)}
    (hx : Covers u step v x a) (hy : Covers u step v y b) :
    Covers u step v (PaceEnvelope.merge x y) (PaceEnvelope.merge a b) := by
  rcases x with _ | ⟨l,h⟩
  · intro z hz
    obtain ⟨⟨p,q⟩,he,hp,hq⟩ := hy z hz
    rw [he]
    rcases a with _ | ⟨r,s⟩
    · exact ⟨_,rfl,hp,hq⟩
    exact ⟨(min r p,max s q),rfl,(min_le_right ..).trans hp,
      hq.trans (add_le_add (le_max_right ..) le_rfl)⟩
  obtain ⟨⟨p,q⟩,he,hp,hq⟩ := hx _ rfl
  rw [he]
  rcases y with _ | ⟨m,n⟩
  · rintro z hz
    change some (l,h) = some z at hz
    cases hz
    rcases b with _ | ⟨r,s⟩
    · exact ⟨_,rfl,hp,hq⟩
    exact ⟨(min p r,max q s),rfl,(min_le_left ..).trans hp,
      hq.trans (add_le_add (le_max_left ..) le_rfl)⟩
  obtain ⟨⟨r,s⟩,ht,hr,hs⟩ := hy _ rfl
  rw [ht]
  rintro z hz
  change some (min l m,max h n) = some z at hz
  cases hz
  refine ⟨(min p r,max q s),rfl,?_,?_⟩
  · change min p r ≤ min l m + step*v
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_iff_le_add.mpr ((min_le_left ..).trans hp))
      (sub_le_iff_le_add.mpr ((min_le_right ..).trans hr))
  exact max_le (hq.trans (add_le_add (le_max_left ..) le_rfl))
    (hs.trans (add_le_add (le_max_right ..) le_rfl))

private theorem source_covers (hd : 0 ≤ d) (hs : 0 < step) {v : ℝ} (hv : 0 ≤ v)
    (o : ServiceOffer ℝ) (b : Bool) :
    Covers u step v (entry b d o) (source d o) := by
  have hl := mul_nonneg hs.le hv
  have hh := mul_nonneg (lead_pos u step hs).le hv
  cases b with
  | true => exact fun x hx => ⟨x,hx,le_add_of_nonneg_right hl,le_add_of_nonneg_right hh⟩
  | false =>
    simp only [entry,Bool.false_eq_true,ite_false]
    split
    next ht =>
      rw [source,ite_eq_left ht]
      rintro x hx
      cases hx
      refine ⟨(o.target - (d+(d+d)),o.target + (d+(d+d))),rfl,?_,?_⟩
      · dsimp only
        linarith only [hl,hd]
      dsimp only
      linarith only [hh,hd]
    exact fun _ h => by contradiction

private theorem test_of_small {v : ℝ} {past ref : Option (ℝ × ℝ)} {o : ServiceOffer ℝ}
    (hs : 0 < step) (hv : v < 1) (hc : Covers u step v past ref)
    (ht : recoveryTest u g step o ref) : forces past u g o := by
  refine Cone.test_inside u g ?_ ht
  intro x hx
  obtain ⟨y,hy,hl,hh⟩ := hc x hx
  rw [hy]
  refine ⟨(y.1-step,y.2+lead),rfl,?_,?_⟩
  · dsimp only
    linarith only [hl,mul_le_mul_of_nonneg_left hv.le hs.le]
  dsimp only
  linarith only [hh,mul_le_mul_of_nonneg_left hv.le (lead_pos u step hs).le]

private theorem blank_entry (b : Bool) : entry b d blank = none := by
  cases b <;> simp [entry,source,ServiceOffer.containsRange,blank]

private theorem blank_rise : rise u blank = fast - slow u := by
  simp only [rise,ServiceOffer.containsRange,blank,List.any_nil,Bool.and_false,
    Bool.false_eq_true,ite_false]
  rfl

private def lost (ht : Bool) (p : Option ℝ) : ℕ := (ht && !p.isSome).toNat

/-- When a claim fails, the target passed its guard but the command
did not move. The history may then use the smaller restart allowance. -/
private theorem payment (hu : 0 ≤ u) (hd : 0 ≤ d) (hs : 0 < step)
    {v : ℝ} {past ref : Option (ℝ × ℝ)} {o : ServiceOffer ℝ} {p : Option ℝ}
    (hv : 0 ≤ v) (hc : Covers u step v past ref)
    (hf : forces past u g o → p.isSome) :
    let b := (lost (recoveryTest u g step o ref) p : ℝ)
    b ≤ v ∧ b ≤ 1 ∧
      rise u (if p = none then blank else o) + lead*b ≤ rise u o + step := by
  have h0 : rise u blank ≤ rise u o := by
    rw [blank_rise]
    exact sub_le_iff_le_add.mpr (Cone.rise_bounds u hu o).2.1
  cases p with
  | some y =>
    simp only [lost,Option.isSome_some,Bool.not_true,Bool.and_false,Bool.toNat_false,
      Nat.cast_zero,reduceCtorEq,ite_false,mul_zero,add_zero]
    exact ⟨hv,zero_le_one,le_add_of_nonneg_right hs.le⟩
  | none =>
    cases ht : recoveryTest u g step o ref with
    | false =>
      simp only [lost,Bool.false_and,Bool.toNat_false,Nat.cast_zero,ite_true,mul_zero,add_zero]
      exact ⟨hv,zero_le_one,h0.trans (le_add_of_nonneg_right hs.le)⟩
    | true =>
      have h1 : 1 ≤ v := le_of_not_gt fun h =>
        Bool.false_ne_true (hf (test_of_small u g step hs h hc ht))
      have h2 : rise u o = slow u := ite_eq_left (Cone.target_of_test u g hd ht)
      simp only [lost,Option.isSome_none,Bool.not_false,Bool.and_true,Bool.toNat_true,
        Nat.cast_one,ite_true,mul_one,blank_rise,h2]
      refine ⟨h1,le_rfl,?_⟩
      change fast - slow u + (step + (slow u + slow u - fast)) ≤ slow u + step
      linarith only

private theorem advance (hu : 0 ≤ u) (hd : 0 ≤ d) (hs : 0 < step)
    {v : ℝ} {past ref : Option (ℝ × ℝ)} {o : ServiceOffer ℝ} {p : Option ℝ}
    (hv : 0 ≤ v) (hc : Covers u step v past ref)
    (hf : forces past u g o → p.isSome) (outer : Option (ℝ × ℝ)) :
    let next := recover u step d o ref outer
    let w := v - (lost (recoveryTest u g step o ref) p : ℝ) + next.2
    0 ≤ w ∧ Covers u step w (OfferCone.add past u g (if p = none then blank else o)) next.1 := by
  let b := (lost (recoveryTest u g step o ref) p : ℝ)
  let fee := (recover u step d o ref outer).2
  let m := if p = none then blank else o
  obtain ⟨hb,ht,hr⟩ := payment u g step hu hd hs hv hc hf
  have hf' : 0 ≤ fee := cost_nonneg u step ..
  have hw : 0 ≤ v-b+fee := add_nonneg (sub_nonneg.mpr hb) hf'
  refine ⟨hw,merge_covers u step ?_ ?_⟩
  · rintro z hz
    obtain ⟨⟨l,h⟩,he,hz'⟩ := Option.map_eq_some_iff.mp hz
    subst z
    obtain ⟨⟨a,t⟩,ha,hl,hh⟩ := hc _ he
    refine ⟨(a+(fast-step)+step*fee,t+(rise u o+step)-lead*fee),?_,?_,?_⟩
    · exact Option.map_eq_some_iff.mpr ⟨(a+(fast-step),t+(rise u o+step)),
        Option.map_eq_some_iff.mpr ⟨(a,t),ha,rfl⟩,rfl⟩
    · change a ≤ l + step*v at hl
      change a+(fast-step)+step*fee ≤ l+fast + step*(v-b+fee)
      have hs' : 0 ≤ step*(1-b) := mul_nonneg hs.le (sub_nonneg.mpr ht)
      linarith only [hl,hs']
    change h ≤ t + lead*v at hh
    change rise u m + lead*b ≤ rise u o + step at hr
    change h + rise u m ≤ t+(rise u o+step)-lead*fee + lead*(v-b+fee)
    linarith only [hh,hr]
  · change Covers u step (v-b+fee) (entry past.isSome d m) (source d o)
    dsimp only [m]
    split
    · rw [blank_entry]
      exact fun _ h => by contradiction
    exact source_covers u g step hd hs hw o _

end Budget

section Prefix
variable (u g : ℝ) (offers : ℕ → ServiceOffer ℝ) (step : ℝ)
  (proposal : ℕ → Option (ℝ × ℝ))
local notation "d" => PaceEnvelope.radius u g
local notation "outer" => Cone.reference u g offers proposal

/-- The reference through the start of the window, then the two
constraints updated from offers alone. -/
def schedule (start : ℕ) : ℕ → Option (ℝ × ℝ)
  | 0 => none
  | k+1 => if k < start then outer (k+1)
      else (recover u step d (offers k) (schedule start k) (outer (k+1))).1

variable (a : ℕ)
local notation "ref" => schedule u g offers step proposal a

def claim (k : ℕ) := recoveryTest u g step (offers k) (ref k)

def fee (k : ℕ) := (recover u step d (offers k) (ref k) (outer (k+1))).2

/-- A window pays once for the history preceding its first request. -/
def allowance (n : ℕ) : ℝ :=
  recoveryCost u step (outer a) (Cone.history u g offers a) +
    ∑ i ∈ range n, fee u g offers step proposal a (a+i)

local notation "test" => claim u g offers step proposal a
local notation "paid" => allowance u g offers step proposal a

private theorem start_eq : ref a = outer a := by
  cases a with
  | zero => rfl
  | succ k => rw [schedule,ite_eq_left (Nat.lt_succ_self _)]

private theorem balance (hu : 0 ≤ u) (hd : 0 ≤ d) (hs : 0 < step)
    (pos : ℕ → Option ℝ)
    (hf : ∀ k, forces (Cone.history u g (replay offers pos a) k) u g (offers k) → (pos k).isSome)
    (n : ℕ) :
    let w := paid n - ((∑ i ∈ range n, lost (test (a+i)) (pos (a+i)) : ℕ) : ℝ)
    0 ≤ w ∧ Covers u step w (Cone.history u g (replay offers pos a) (a+n)) (ref (a+n)) := by
  induction n with
  | zero =>
    have he : Cone.history u g (replay offers pos a) a = Cone.history u g offers a := by
      exact history_eq u g _ _ a (fun i hi => ite_eq_right fun h => (Nat.not_le_of_lt hi) h.1)
    simp only [allowance,range_zero,sum_empty,add_zero,Nat.cast_zero,sub_zero,he,start_eq]
    exact ⟨cost_nonneg .., opening_covers u step hs (Cone.no_history u g offers proposal a)⟩
  | succ n ih =>
    let v := paid n - ((∑ i ∈ range n, lost (test (a+i)) (pos (a+i)) : ℕ) : ℝ)
    let b := lost (test (a+n)) (pos (a+n))
    let next := recover u step d (offers (a+n)) (ref (a+n)) (outer (a+n+1))
    have he : paid (n+1) - ((∑ i ∈ range (n+1), lost (test (a+i)) (pos (a+i)) : ℕ) : ℝ) =
        v - b + next.2 := by
      dsimp only [v,b,next,allowance,fee]
      rw [sum_range_succ,sum_range_succ,Nat.cast_add]
      ring
    have hm : replay offers pos a (a+n) = if pos (a+n) = none then blank else offers (a+n) := by
      simp only [replay,Nat.le_add_right,true_and]
    dsimp only
    rw [he,Nat.add_succ,Cone.history,schedule,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right a n)),hm]
    exact advance u g step hu hd hs ih.1 ih.2 (hf (a+n)) _

/-- Every silent claim in any window is covered by one opening
payment and the sum of the per-offer charges. There is no assumption
on gaps between commands or on the amount of audio available. -/
theorem losses {ctrl : Playout ℝ} (hg : ctrl.gain = g)
    (hu : 0 ≤ u) (hu' : u < 1) (hs : 0 < step)
    (pos : ℕ → Option ℝ) (mem : ℕ → Option (PlayMemory ℝ)) (hz : mem 0 = none)
    (run : ∀ i, playSampleStep u ctrl (Position.permits (offers i)) (offers i).target (mem i) i =
      (mem (i+1),pos i)) (n : ℕ) :
    ((∑ i ∈ range n, (test (a+i) && !(pos (a+i)).isSome).toNat : ℕ) : ℝ) ≤ paid n := by
  subst g
  by_cases hv : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1
  · exact sub_nonneg.mp (balance u ctrl.gain offers step proposal a hu
      (Cone.radius_nonneg u ctrl.gain hu hv) hs pos
      (replay_forces hu hu' offers pos mem hz run a) n).1
  have hn (k : ℕ) : ¬ claim u ctrl.gain offers step proposal a k := fun h =>
    hv (Cone.test_gain u ctrl.gain h)
  simp only [hn,Bool.false_and,Bool.toNat_false,sum_const_zero,Nat.cast_zero]
  exact add_nonneg (cost_nonneg ..) (sum_nonneg fun _ _ => cost_nonneg ..)

end Prefix
end Recovery

private theorem credited_le {a b total lost : ℕ} {debt : ℝ} (ha : a ≤ total)
    (hab : a + b ≤ total + lost) (hc : (lost : ℝ) ≤ debt) :
    credited a b debt ≤ (total : ℝ) := by
  change (a : ℝ) + max 0 ((b : ℝ) - debt) ≤ _
  rw [← le_sub_iff_add_le']
  have h := Nat.cast_le (α := ℝ) |>.mpr hab
  rw [Nat.cast_add,Nat.cast_add] at h
  exact max_le (sub_nonneg.mpr (Nat.cast_le.mpr ha)) (by linarith only [h,hc])

section Prior
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (step : ℝ) (guide : UnifiedSpace H R → Fin R → ℕ → Option (ℝ × ℝ))

local notation "M" => (c.missed : ℝ)
local notation "U" => UnifiedSpace H R
local notation "u" => kn.speedBound
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "input" => Position.offerAt dep la c hk
local notation "issued" => commandPosition dep la c hk

def recoveryAt (p : U) (r : Fin R) :=
  Recovery.claim u (tp).playout.gain (input p r) step (guide p r) 0

local notation "claim" => recoveryAt dep la c hk step guide

def recoveryDebit (p : U) (r : Fin R) (n : ℕ) :=
  min ((∑ k ∈ range n, (claim p r k).toNat : ℕ) : ℝ)
    (Recovery.allowance u (tp).playout.gain (input p r) step (guide p r) 0 n)

theorem withheld_claims_le (hs : 0 < step) (p : U) (r : Fin R) (n : ℕ) :
    ((∑ k ∈ range n, (claim p r k && !(issued p r k).isSome).toNat : ℕ) : ℝ) ≤
      recoveryDebit dep la c hk step guide p r n := by
  refine le_min (Nat.cast_le.mpr (sum_le_sum fun k _ => ?_)) ?_
  · cases claim p r k <;> cases (issued p r k).isSome <;> decide
  obtain ⟨mem,hz,hr⟩ := Pace.offer_run dep la c hk p r
  simpa only [zero_add,recoveryAt] using Recovery.losses u (tp).playout.gain (input p r)
    step (guide p r) 0 (ctrl := (tp).playout) rfl hk.speedBound_nonneg hk.speedBound_lt_one
    hs (issued p r) mem hz hr n

local notation "certain" => forcedAt dep la c hk

/-- Count the recovery test only where the direct feedback test has
not already certified the command. -/
def extraAt (p : U) (r : Fin R) (k : ℕ) : Bool :=
  claim p r k && !certain p r k

local notation "extra" => extraAt dep la c hk step guide

/-- The interval scan can overlap both sets of slots, so take the
larger of its result and their joint credit at the speaker cutoff. -/
def combinedCount (p : U) (r : Fin R) (n : ℕ) : ℝ :=
  max (intervals dep la c hk p r n : ℝ)
    (credited (∑ k ∈ range n, (certain p r k).toNat)
      (∑ k ∈ range n, (extra p r k).toNat) (recoveryDebit dep la c hk step guide p r n))

theorem combinedCount_le (hs : 0 < step) (p : U) (r : Fin R) (n : ℕ) :
    combinedCount dep la c hk step guide p r n ≤
      ((∑ k ∈ range n, (commandState dep la c hk p r (k+1)).toNat : ℕ) : ℝ) := by
  have hi := intervals_le dep la c hk p r n
  have hf := (forced_le_intervals dep la c hk p r n).trans hi
  refine max_le (Nat.cast_le.mpr hi) (credited_le hf ?_
    (withheld_claims_le dep la c hk step guide hs p r n))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  change (certain p r k).toNat + (claim p r k && !certain p r k).toNat ≤
    (issued p r k).isSome.toNat + (claim p r k && !(issued p r k).isSome).toNat
  cases hf : certain p r k with
  | true => rw [forcedAt_command dep la c hk p r k hf]
  | false => cases claim p r k <;> cases (issued p r k).isSome <;> decide

local notation "count" => combinedCount dep la c hk step guide

def combinedRate : ℝ≥0∞ :=
  liminf (fun t => (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (M * count p r (speakerSampleCount dep p r t)) ∂unifiedMeasure) / ENNReal.ofReal t) atTop

theorem motionCount_le_combined (hs : 0 < step) (p : U) (r : Fin R) (n : ℕ) :
    motionCount dep la c hk step guide p r n ≤ count p r n :=
  (motionCount_le dep la c hk step guide hs p r n).trans
    ((Nat.cast_le.mpr (coneCount_le dep la c hk p r n)).trans (le_max_left ..))

theorem motionRate_le_combined (hs : 0 < step) :
    motionRate dep la c hk step guide ≤ combinedRate dep la c hk step guide := by
  refine liminf_le_liminf (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  exact mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (motionCount_le_combined dep la c hk step guide hs p r _)
      c.missed.coe_nonneg)) _

theorem combinedRate_le (hs : 0 < step) :
    combinedRate dep la c hk step guide ≤ issuedCreditRate dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right ?_ _)
  rw [expected_eq]
  refine lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg)) _
  have h := combinedCount_le dep la c hk step guide hs p r (speakerSampleCount dep p r t)
  rw [Nat.cast_sum] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  simp only [mask,↓reduceIte,Bool.not_not]
  cases commandState dep la c hk p r (i+1) <;> simp

def combinedMutes (p : U) (r : Fin R) (n : ℕ) := (n : ℝ) - count p r n

theorem combinedMutes_le (hs : 0 < step) :
    servicePriceRate dep (combinedMutes dep la c hk step guide) ≤
      servicePriceRate dep (motionMutes dep la c hk step guide) :=
  servicePriceRate_mono dep fun p r n =>
    sub_le_sub_left (motionCount_le_combined dep la c hk step guide hs p r n) _

theorem withheld_le_combined (hs : 0 < step) (p : U) (r : Fin R) (n : ℕ) :
    Gap.paid 1 n (commandState dep la c hk p r) ≤ combinedMutes dep la c hk step guide p r n :=
  withheld_of_count (combinedCount_le dep la c hk step guide hs p r n)

/-- The price of withholding uses offers only. Playback jumps and
callback erasures keep their separate existing accounting. -/
theorem serviceExcessRate_le_combined (hs : 0 < step) :
    serviceExcessRate dep la c (kn := kn) ≤
      c.missed * servicePriceRate dep (combinedMutes dep la c hk step guide) +
        Pace.jumpRate dep la c kn :=
  serviceExcessRate_of_withheld dep la c hk (withheld_le_combined dep la c hk step guide hs)

end Prior
end Unisono.Solutions.Tight.Bellman.Service
