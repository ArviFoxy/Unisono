-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Coverage
import Unisono.Solutions.Adaptive.UnifiedTightInputLoss

/-!
# Service guaranteed by receiver inputs

Enclose the positions reachable through the previous guards. When the
next guard admits every candidate for the first attempt, the receiver
must play now. Otherwise, if an interval has been completely silent,
its incoming last position is unchanged. A request that can restart
from that enclosure certifies one play somewhere in the interval.
Count disjoint intervals before checking the physical deadlines.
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
open CleanWindows

set_option linter.concreteInstances false

section Scan
variable {u v : ℝ} {ctrl : Playout ℝ} {k : ℕ} {o : ServiceOffer ℝ}

private def encloses (v : ℝ) (past : Option (ℝ × ℝ)) (i : ℕ) (x : ℝ) : Prop :=
  ∃ l h, past = some (l,h) ∧ l ≤ x-v*i ∧ x ≤ h

private theorem preserve {a : Option (ℝ × ℝ)} {i : ℕ} {x : ℝ}
    (h : encloses v a i x) (bs : List (ServiceBand ℝ)) :
    encloses v (bs.foldl (ServiceBand.includePast v k) a) i x := by
  induction bs generalizing a with
  | nil => exact h
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold ServiceBand.includePast
    split
    · obtain ⟨l,z,rfl,hl,hh⟩ := h
      exact ⟨_,_,rfl,(min_le_left ..).trans hl,hh.trans (le_max_left ..)⟩
    · exact h

private theorem remember {b : ServiceBand ℝ} {x : ℝ} {bs : List (ServiceBand ℝ)}
    (hb : b ∈ bs) (hx : Position.contains b x) (a : Option (ℝ × ℝ)) :
    encloses v (bs.foldl (ServiceBand.includePast v k) a) k x := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem hb
  rw [List.foldl_append,List.foldl_cons]
  refine preserve ?_ right
  generalize left.foldl (ServiceBand.includePast v k) a = init
  have hle : AlgScalar.le b.left b.right = true := decide_eq_true (hx.1.trans hx.2.1)
  unfold ServiceBand.includePast
  rw [ite_eq_left hle]
  have hd := sub_le_sub_right hx.1 (v * (k : ℝ))
  cases init with
  | none => exact ⟨_,_,rfl,hd,hx.2.1⟩
  | some a =>
    rcases a with ⟨l,h⟩
    exact ⟨_,_,rfl,(min_le_right ..).trans hd,hx.2.1.trans (le_max_right ..)⟩

private def fits (v : ℝ) (n : ℕ) (past : Option (ℝ × ℝ))
    (mem : Option (PlayMemory ℝ)) : Prop :=
  ∀ i x w, mem = some (i,x,w) → i < n ∧ encloses v past i x

private theorem guarded {lo hi : ℝ}
    (h : o.containsRange (lo,hi)) :
    0 ≤ lo ∧ ∀ y, lo ≤ y → y ≤ hi → Position.permits o y := by
  unfold ServiceOffer.containsRange at h
  obtain ⟨hn,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨b,hb,ht⟩ := List.any_eq_true.mp hb
  obtain ⟨hlr,hc⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hlr
  refine ⟨of_decide_eq_true hn, fun y h₁ h₂ => (Position.permits_iff ..).mpr
    ⟨b,hb,(of_decide_eq_true hl).trans h₁,h₂.trans (of_decide_eq_true hr),?_⟩⟩
  intro z hz
  rw [hz] at hc
  exact lt_of_le_of_lt h₂ (of_decide_eq_true hc)

/-- When the ordinary ceiling is too low, the second candidate can
advance by the refill earned since the last play. This also covers a
zero starting balance and a clipped or negative refill parameter. -/
private theorem restart {i : ℕ} {x l h : ℝ} (w : ℝ × ℝ)
    (hi : i+1 < k) (hl : l ≤ x-v*i) (hh : x ≤ h)
    (hv : v = 1+u + max 0 ctrl.jumpRefill)
    (hc : o.covers (1+u) v k (some (l,h))) :
    (playSampleStep u ctrl (Position.permits o) o.target (some (i,x,w)) k).2.isSome := by
  let lower := min o.target (l+v*k)
  let upper := max o.target (h+(1+u))
  let fast := x+((k-i : ℕ) : ℝ)*(1+u)
  let low := x+(1+u)
  have hl₁ : lower ≤ o.target := min_le_left ..
  have ht : o.target ≤ upper := le_max_left ..
  have hm : low ≤ upper := (add_le_add hh le_rfl).trans (le_max_right ..)
  obtain ⟨hz,hg⟩ := guarded (o := o) (lo := lower) (hi := upper) hc
  apply (playSampleStep_resume_iff _ _ _ _ _ _ _ _ hi.ne').mpr
  rcases le_or_gt lower fast with h₁|h₁
  · exact Or.inl (hg _ ((le_min h₁ hl₁).trans (le_max_right ..))
      (max_le hm ((min_le_right ..).trans ht)))
  · right
    have hs : AlgScalar.lt fast o.target = true := decide_eq_true (h₁.trans_le hl₁)
    have hj : lower ≤ fast + jumpRoom ctrl w.2 (k-i) := by
      change lower ≤ x+((k-i : ℕ) : ℝ)*(1+u) +
        (max 0 w.2 + max 0 ctrl.jumpRefill * ((k-i : ℕ) : ℝ))
      rw [Nat.cast_sub (by omega : i ≤ k)]
      refine le_trans (min_le_right ..) ?_
      rw [hv] at hl ⊢
      linarith only [hl,le_max_left (0 : ℝ) w.2]
    change Position.permits o (max low (max 0 (if AlgScalar.lt fast o.target then
      min o.target (fast+jumpRoom ctrl w.2 (k-i)) else o.target - ctrl.lagFrames))) = true
    rw [ite_eq_left hs]
    exact hg _ ((le_min hl₁ hj).trans ((le_max_right ..).trans (le_max_right ..)))
      (max_le hm (max_le (hz.trans (hl₁.trans ht)) ((min_le_left ..).trans ht)))

private theorem forced {n : ℕ} {a : Option (ℝ × ℝ)} {mem : Option (PlayMemory ℝ)}
    (h : fits v n a mem) (hn : n < k) (hv : v = 1+u + max 0 ctrl.jumpRefill)
    (hc : o.covers (1+u) v k a) :
    (playSampleStep u ctrl (Position.permits o) o.target mem k).2.isSome := by
  cases mem with
  | none =>
    have hg : 0 ≤ o.target ∧ Position.permits o o.target := by
      cases a with
      | none =>
        obtain ⟨hz,hp⟩ := guarded (o := o) (lo := o.target) (hi := o.target) hc
        exact ⟨hz,hp _ le_rfl le_rfl⟩
      | some z =>
        rcases z with ⟨l,r⟩
        obtain ⟨hz,hp⟩ := guarded (o := o) (lo := min o.target (l+v*k))
          (hi := max o.target (r+(1+u))) hc
        exact ⟨hz.trans (min_le_left ..),hp _ (min_le_left ..) (le_max_left ..)⟩
    have ht : AlgScalar.lt o.target s0 ≠ true := fun he => hg.1.not_gt (of_decide_eq_true he)
    simp only [playSampleStep,ite_eq_right ht,hg.2,↓reduceIte,Option.isSome_some]
  | some m =>
    obtain ⟨i,x,w⟩ := m
    obtain ⟨hi,l,r,rfl,hl,hr⟩ := h i x w rfl
    exact restart w (by omega) hl hr hv hc

/-- Certify an issue if the entire candidate interval is accepted.
Only clip the saved guards when the target itself is accepted. -/
private def rangeSpec (o : ServiceOffer ℝ) (b : ℝ × ℝ) (p : Option ℝ) : Prop :=
  (o.containsRange b → p.isSome) ∧
    ∀ y, p = some y → o.containsRange (o.target,o.target) → y ∈ Set.Icc b.1 b.2

private theorem initial (past : Option (ℝ × ℝ)) :
    rangeSpec o (o.rangeAt u k past)
      (playSampleStep u ctrl (Position.permits o) o.target none k).2 := by
  let b := o.rangeAt u k past
  have ht : o.target ∈ Set.Icc b.1 b.2 := by
    rcases past with _|⟨l,h⟩
    · exact ⟨le_rfl,le_rfl⟩
    · exact ⟨min_le_left ..,le_max_left ..⟩
  constructor
  · intro hc
    obtain ⟨hz,hg⟩ := guarded (o := o) (lo := b.1) (hi := b.2) hc
    have hn : AlgScalar.lt o.target s0 ≠ true := fun he =>
      (hz.trans ht.1).not_gt (of_decide_eq_true he)
    simp only [playSampleStep,ite_eq_right hn,hg _ ht.1 ht.2,↓reduceIte,Option.isSome_some]
  · intro y he _
    simp only [playSampleStep] at he
    split_ifs at he
    exact Option.some.inj he ▸ ht

private theorem adjacent {l h x : ℝ} {i : ℕ} (v saved : ℝ)
    (hu : 0 ≤ u) (hl : l ≤ x-(1+u)*i) (hh : x ≤ h) :
    rangeSpec o (o.rangeAt u (i+1) (some (l,h)))
      (playSampleStep u ctrl (Position.permits o) o.target (some (i,x,v,saved)) (i+1)).2 := by
  let b := o.rangeAt u (i+1) (some (l,h))
  let pace := regulatedPace u ctrl.gain v (o.target-(x+1))
  let y := x+1+pace
  have hv : pace ∈ Set.Icc (-u) u :=
    ⟨le_max_left ..,max_le (neg_le_self hu) (min_le_left ..)⟩
  have hy : y ∈ Set.Icc b.1 b.2 := by
    constructor
    · refine le_trans (min_le_right ..) ?_
      change l+(1+u)*((i+1 : ℕ) : ℝ)-(u+u) ≤ x+1+pace
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hl,hv.1]
    · exact le_trans (show x+1+pace ≤ h+(1+u) by linarith only [hh,hv.2]) (le_max_right ..)
  have he : (playSampleStep u ctrl (Position.permits o) o.target
      (some (i,x,v,saved)) (i+1)).2 = if Position.permits o y then some y else none := by
    simp only [playSampleStep,beq_self_eq_true,↓reduceIte]
    split
    next ht =>
      rw [ite_eq_left (show Position.permits o y = true from ht)]
      rfl
    next ht => rw [ite_eq_right (show Position.permits o y ≠ true from ht)]
  rw [he]
  constructor
  · intro hc
    rw [ite_eq_left ((guarded (o := o) (lo := b.1) (hi := b.2) hc).2 y hy.1 hy.2)]
    rfl
  · intro z hz _
    split at hz
    · exact Option.some.inj hz ▸ hy
    · contradiction

/-- A failed first attempt when the target passes cannot move the
retry below the lower limit. Either the ceiling was short of the
target, or the minimum restart position was already above it. -/
private theorem retry_range {a b lo hi room : ℝ} (lag : ℕ)
    (ht : o.containsRange (o.target,o.target)) (ha : a ≤ o.target) (hf : a ≤ hi)
    (hb : o.target ≤ b) (hm : lo ≤ b) (hr : 0 ≤ room)
    (hfail : Position.permits o (max lo (min hi o.target)) ≠ true) :
    resumeFallback lag lo hi o.target room ∈ Set.Icc a b := by
  obtain ⟨hz,hg⟩ := guarded (o := o) (lo := o.target) (hi := o.target) ht
  change max lo (max 0 (if AlgScalar.lt hi o.target then min o.target (hi + room)
    else o.target - (lag : ℝ))) ∈ Set.Icc a b
  split
  · exact ⟨(le_min ha (hf.trans (le_add_of_nonneg_right hr))).trans
      ((le_max_right ..).trans (le_max_right ..)),
      max_le hm (max_le (hz.trans hb) ((min_le_left ..).trans hb))⟩
  next hn =>
    have hhi : o.target ≤ hi := le_of_not_gt fun h => hn (decide_eq_true h)
    have hlo : o.target ≤ lo := by
      by_contra! h
      rw [min_eq_right hhi,max_eq_right h.le] at hfail
      exact hfail (hg _ le_rfl le_rfl)
    exact ⟨(ha.trans hlo).trans (le_max_left ..),max_le hm
      (max_le (hz.trans hb) ((sub_le_self _ (Nat.cast_nonneg lag)).trans hb))⟩

private theorem after_gap {l h x : ℝ} {i : ℕ} (w : ℝ × ℝ)
    (hu : 0 ≤ u) (hi : i < k) (hne : k ≠ i + 1) (hl : l ≤ x-(1+u)*i) (hh : x ≤ h) :
    rangeSpec o (o.rangeAt u k (some (l,h)))
      (playSampleStep u ctrl (Position.permits o) o.target (some (i,x,w)) k).2 := by
  let a := min o.target (l+(1+u)*k-(u+u))
  let b := max o.target (h+(1+u))
  let lo := x+(1+u)
  let fast := x+((k-i : ℕ) : ℝ)*(1+u)
  have ha : a ≤ o.target := min_le_left ..
  have hb : o.target ≤ b := le_max_left ..
  have hm : lo ≤ b := (add_le_add hh le_rfl).trans (le_max_right ..)
  have hf : a ≤ fast := by
    refine le_trans (min_le_right ..) ?_
    unfold fast
    rw [Nat.cast_sub hi.le]
    linarith only [hl,hu]
  have hy : max lo (min fast o.target) ∈ Set.Icc a b :=
    ⟨(le_min hf ha).trans (le_max_right ..),max_le hm ((min_le_right ..).trans hb)⟩
  constructor
  · intro hc
    exact (playSampleStep_resume_iff _ _ _ _ _ _ _ _ hne).mpr
      (Or.inl ((guarded (o := o) (lo := a) (hi := b) hc).2 _ hy.1 hy.2))
  · intro z hz ht
    have hr : 0 ≤ jumpRoom ctrl w.2 (k-i) :=
      add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (Nat.cast_nonneg _))
    simp only [playSampleStep,beq_false_of_ne hne,Bool.false_eq_true,↓reduceIte] at hz
    split at hz
    · exact Option.some.inj hz ▸ hy
    next hfail =>
      split at hz
      · exact Option.some.inj hz ▸ retry_range ctrl.lagFrames ht ha hf hb hm hr hfail
      · contradiction

private theorem range_correct {past : Option (ℝ × ℝ)} {mem : Option (PlayMemory ℝ)}
    (hu : 0 ≤ u) (h : fits (1+u) k past mem) :
    rangeSpec o (o.rangeAt u k past)
      (playSampleStep u ctrl (Position.permits o) o.target mem k).2 := by
  rcases mem with _|⟨i,x,w⟩
  · exact initial past
  obtain ⟨hi,l,r,rfl,hl,hr⟩ := h i x w rfl
  by_cases he : k = i+1
  · subst k
    exact adjacent w.1 w.2 hu hl hr
  exact after_gap w hu hi he hl hr

private theorem reachable_guard {b : ℝ × ℝ} {x : ℝ} (hg : Position.permits o x)
    (hx : o.containsRange (o.target,o.target) → x ∈ Set.Icc b.1 b.2) :
    ∃ z ∈ o.reachable b, Position.contains z x := by
  obtain ⟨z,hz,hl,hr,hc⟩ := (Position.permits_iff ..).mp hg
  unfold ServiceOffer.reachable
  split
  next ht =>
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,max_le hl (hx ht).1, le_min hr (hx ht).2,hc⟩
  · exact ⟨z,hz,hl,hr,hc⟩

private structure Valid (u v : ℝ) (k paid : ℕ) (a : ServiceScan ℝ)
    (mem : Option (PlayMemory ℝ)) : Prop where
  seen : fits v k a.seen mem
  reach : fits (1+u) k a.reach mem
  count : a.count ≤ paid
  exactCount : a.count = paid → fits v a.start a.past mem

private theorem advance {a : ServiceScan ℝ} {mem next : Option (PlayMemory ℝ)}
    {paid : ℕ} {pos : Option ℝ} (h : Valid u v k paid a mem) (hu : 0 ≤ u)
    (hv : v = 1+u + max 0 ctrl.jumpRefill)
    (he : playSampleStep u ctrl (Position.permits o) o.target mem k = (next,pos)) :
    Valid u v (k+1) (paid + pos.isSome.toNat) (a.step u ctrl.jumpRefill k o) next := by
  have hm := (playSampleStep_props (ctrl := ctrl) hu (Position.permits o) o.target mem k).1
  rw [he] at hm
  have hr := range_correct (ctrl := ctrl) (o := o) hu h.reach
  rw [he] at hr
  have hs {w : ℝ} {past : Option (ℝ × ℝ)} (hp : fits w k past mem) :
      fits w (k+1) ((o.reachable (o.rangeAt u k a.reach)).foldl
        (ServiceBand.includePast w k) past) next := by
    intro i x w hi
    cases pos with
    | none =>
      have hh : next = mem := hm
      obtain ⟨h₁,h₂⟩ := hp i x w (hh.symm.trans hi)
      exact ⟨h₁.trans (Nat.lt_succ_self _),preserve h₂ _⟩
    | some y =>
      obtain ⟨z,hz⟩ := hm
      have hg := playSampleStep_guard_true (u := u) (ctrl := ctrl) (Position.permits o)
        o.target mem k (x := y) (congrArg Prod.snd he)
      obtain ⟨b,hb,hx⟩ := reachable_guard hg (hr.2 y rfl)
      rw [hi] at hz
      obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj (Option.some.inj hz)
      exact ⟨Nat.lt_succ_self _,remember hb hx _⟩
  have hs₁ := hs h.seen
  have hs₂ := hs h.reach
  subst v
  simp only [ServiceScan.step]
  split
  next hc =>
    refine ⟨hs₁,hs₂,?_,fun _ => hs₁⟩
    change a.count+1 ≤ paid + pos.isSome.toNat
    rcases h.count.lt_or_eq with ht|ht
    · exact (Nat.succ_le_of_lt ht).trans (Nat.le_add_right ..)
    have hy : pos.isSome := by
      rcases Bool.or_eq_true_iff.mp hc with hit | retry
      · exact hr.1 hit
      obtain ⟨hn,hc⟩ := Bool.and_eq_true_iff.mp retry
      have hf := forced (h.exactCount ht) (of_decide_eq_true hn) (ctrl := ctrl) (u := u) rfl hc
      rw [he] at hf
      exact hf
    simp only [ht,hy,Bool.toNat_true,le_refl]
  · refine ⟨hs₁,hs₂,h.count.trans (Nat.le_add_right ..),?_⟩
    intro heq
    change a.count = paid + pos.isSome.toNat at heq
    have hc := h.count
    cases pos with
    | none =>
      have hh : next = mem := hm
      rw [hh]
      exact h.exactCount heq
    | some x =>
      change a.count = paid + 1 at heq
      omega

/-- Apply one scan to the prefix. A callback boundary never resets the
interval or its two position limits. -/
def scan (u refill : ℝ) (o : ℕ → ServiceOffer ℝ) : ℕ → ServiceScan ℝ
  | 0 => {}
  | k+1 => (scan u refill o k).step u refill k (o k)

private theorem scan_le (hu : 0 ≤ u) (o : ℕ → ServiceOffer ℝ) (pos : ℕ → Option ℝ)
    (mem : ℕ → Option (PlayMemory ℝ)) (hz : mem 0 = none)
    (run : ∀ i, playSampleStep u ctrl (Position.permits (o i)) (o i).target (mem i) i =
      (mem (i+1),pos i)) (n : ℕ) :
    (scan u ctrl.jumpRefill o n).count ≤ ∑ i ∈ range n, (pos i).isSome.toNat := by
  suffices Valid u (1+u + max 0 ctrl.jumpRefill) n (∑ i ∈ range n, (pos i).isSome.toNat)
      (scan u ctrl.jumpRefill o n) (mem n) from this.count
  induction n with
  | zero =>
    rw [hz,sum_range_zero]
    exact ⟨fun _ _ _ h => by contradiction,fun _ _ _ h => by contradiction,
      le_rfl,fun _ _ _ _ h => by contradiction⟩
  | succ n ih =>
    rw [sum_range_succ,scan]
    exact advance ih hu rfl (run n)

end Scan
section Prior

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "M" => (c.missed : ℝ)
local notation "U" => UnifiedSpace H R
local notation "u" => kn.speedBound
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)

/-- Count completed disjoint intervals. The count uses only positions
allowed by request inputs, independently of the receiver's past choices
among those positions. -/
def intervals (p : U) (r : Fin R) (n : ℕ) : ℕ :=
  (scan u (tp).playout.jumpRefill (Position.offerAt dep la c hk p r) n).count

/-- Each interval earns one issued play. The time cutoff can fall
inside a block. The device might still erase the selected command. -/
theorem intervals_le (p : U) (r : Fin R) (n : ℕ) :
    intervals dep la c hk p r n ≤
      ∑ i ∈ range n, (commandState dep la c hk p r (i+1)).toNat := by
  obtain ⟨mem,hz,hr⟩ := Pace.offer_run dep la c hk p r
  exact scan_le hk.speedBound_nonneg (Position.offerAt dep la c hk p r)
    (commandPosition dep la c hk p r) mem hz hr n

def credit (t : Time) (p : U) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (M * intervals dep la c hk p r (speakerSampleCount dep p r t))

theorem credit_le (t : Time) (p : U) :
    credit dep la c hk t p ≤ revenue dep la c hk true t p := by
  refine mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg)) _
  let n := speakerSampleCount dep p r t
  have h := Nat.cast_le (α := ℝ) |>.mpr (intervals_le dep la c hk p r n)
  rw [Nat.cast_sum] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  simp only [mask,↓reduceIte,Bool.not_not]
  cases commandState dep la c hk p r (i+1) <;> simp

/-- Lower integral over the joint law. This keeps the complete random
cutoff and the history at the request inside the same integral. -/
def mean (t : Time) : ℝ≥0∞ := ∫⁻ p, credit dep la c hk t p ∂unifiedMeasure

theorem mean_le (t : Time) :
    mean dep la c hk t ≤ expected dep la c hk true t := by
  rw [expected_eq]
  exact lintegral_mono (credit_le dep la c hk t)

def rate : ℝ≥0∞ :=
  liminf (fun t => mean dep la c hk t / ENNReal.ofReal t) atTop

theorem rate_le : rate dep la c hk ≤ issuedCreditRate dep la c hk :=
  liminf_le_liminf (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (mean_le dep la c hk t) _)

variable {x : ℝ × ℝ} {pause : Fin R → ℝ}
  (hp : ∀ i, pause i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
local notation "room" => unplayedRoom (AlgConfig.ofDeployment dep) tp (EvalWeights.ofWeights c)
local notation "ret" => ENNReal.ofReal (Coverage.retained u x)
local notation "refund" => ENNReal.ofReal (Prod.fst x * M * (dep.rate / Real.exp maxClockLogRate))
local notation "late" => ENNReal.ofReal (Callback.creditLimit dep c pause)
local notation "fixed" => Coverage.net dep la c kn x

include hp in
/-- Guaranteed savings in the positive-part convention, as a function
of the interval rate. A positive lower bound on that rate is still open. -/
theorem margin_le (pairs : ℕ) (hR : 0 < R) (hx : Coverage.Feasible u room x) :
    refund + ret * rate dep la c hk - (fixed pairs + ret * late) ≤ margin dep la c hk :=
  (tsub_le_tsub_right (add_le_add le_rfl (mul_le_mul_right (rate_le dep la c hk) _)) _).trans
    (Coverage.margin_of_issued_credit dep la c hk hp pairs hR hx)

omit pop in
/-- A sustained credit can be subtracted even along the subsequence
on which the expected cost rate is largest. -/
private theorem sustain {f g h : Time → ℝ≥0∞} {q a : ℝ≥0∞}
    (hpref : ∀ t, f t + (q * ENNReal.ofReal t + a * g t) ≤ h t) :
    longRun f + (q + a * liminf (fun t => g t / ENNReal.ofReal t) atTop) ≤ longRun h := by
  have hl : liminf (fun t => g t / ENNReal.ofReal t) atTop =
      ⨆ s : Time, ⨅ t ≥ s, g t / ENNReal.ofReal t := by
    rw [atTop_basis.liminf_eq_iSup_iInf]
    simp only [Set.mem_Ici,iSup_true]
  rw [hl,ENNReal.mul_iSup,ENNReal.add_iSup,ENNReal.add_iSup]
  refine iSup_le fun s => ?_
  unfold longRun
  rw [← limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop s, eventually_gt_atTop (0 : ℝ)] with t hst ht
  have hi : (⨅ z ≥ s, g z / ENNReal.ofReal z) ≤ g t / ENNReal.ofReal t := iInf₂_le t hst
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hi a))) ?_
  have hs := ENNReal.div_le_div_right (hpref t) (ENNReal.ofReal t)
  rw [ENNReal.add_div,ENNReal.add_div,ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top] at hs
  rw [show a * g t / ENNReal.ofReal t = a * (g t / ENNReal.ofReal t) from
    mul_assoc a (g t) (ENNReal.ofReal t)⁻¹] at hs
  exact hs

include hp in
/-- Absolute cost comparison, keeping a potentially nonzero credit on
both sides of the silence threshold. Neither the rate nor a statistical
relationship between erasures and service is assumed. -/
theorem controller_add_issued_share_le (pairs : ℕ) (hR : 0 < R) (hx : Coverage.Feasible u room x) :
    (S).avgExpectedCost unifiedMeasure (W) la c + (refund + ret * issuedCreditRate dep la c hk) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + (fixed pairs + ret * late) := by
  obtain ⟨e,he,h⟩ := Coverage.prefix_bound dep la c hk pairs hR hx
  let err := fun t => e t + ret * callbackMean dep c t
  have herr : longRun err ≤ fixed pairs + ret * late :=
    (longRun_add_le e _).trans (add_le_add he
      ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
        (mul_le_mul_right (Callback.callbackValue_rate dep c hR hp) _)))
  refine le_trans ?_ ((longRun_add_le (silencePrefix dep la c) err).trans (add_le_add le_rfl herr))
  apply sustain (f := spent dep la c (kn := kn)) (g := expected dep la c hk true)
  intro t
  have hi := (expected_bounds dep la c hk t).2
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right hi ret))) ?_
  unfold err
  rw [mul_add,← add_assoc (refund * ENNReal.ofReal t),← add_assoc,← add_assoc (silencePrefix dep la c t)]
  exact add_le_add (h t) le_rfl

include hp in
/-- Disjoint service intervals give one lower bound on issued credit. -/
theorem controller_add_credit_le (pairs : ℕ) (hR : 0 < R) (hx : Coverage.Feasible u room x) :
    (S).avgExpectedCost unifiedMeasure (W) la c + (refund + ret * rate dep la c hk) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + (fixed pairs + ret * late) :=
  (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right (rate_le dep la c hk) _))).trans
    (controller_add_issued_share_le dep la c hk hp pairs hR hx)

include hp in
/-- The same deduction bounds accumulated Bellman losses, including
the decisions between sender updates. This is an inequality in the
prior interval rate. A finite replay cannot substitute for that rate. -/
theorem allLosses_add_credit_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R)
    (hx : Coverage.Feasible u room x) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u (EvalWeights.ofWeights c))) :
    deviceFloor dep la c u z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        (refund + ret * rate dep la c hk) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + (fixed pairs + ret * late) :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs) le_rfl).trans
    (controller_add_credit_le dep la c hk hp pairs hR hx)

local notation "motion" => c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn)
local notation "jump" => Pace.jumpRate dep la c kn

include hp in
/-- Keep the timing errors of the first crossings and the actual
command credit until after integrating each prefix. An issued command
erased at the device is charged back at most once. -/
theorem controller_add_issued_with (hR : 0 < R) {budget : ℝ≥0∞}
    (ht : TimingBound dep la c kn budget) :
    (S).avgExpectedCost unifiedMeasure (W) la c + issuedCreditRate dep la c hk ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        (budget + (motion + jump) + late) := by
  have hd : longRun (debitMean dep la c (kn := kn)) ≤
      budget + (motion + jump) :=
    (Pace.physical_add_le dep la c hk ht
      (skipPrefix dep la c (kn := kn))).trans
        (add_le_add le_rfl (add_le_add le_rfl (Pace.skipRate_le dep la c hk)))
  let err := fun t => debitMean dep la c (kn := kn) t + callbackMean dep c t
  have he : longRun err ≤ budget + (motion + jump) + late :=
    (longRun_add_le _ _).trans (add_le_add hd (Callback.callbackValue_rate dep c hR hp))
  refine le_trans ?_ ((longRun_add_le (silencePrefix dep la c) err).trans (add_le_add le_rfl he))
  have h (t : Time) : spent dep la c (kn := kn) t +
      (0 * ENNReal.ofReal t + 1 * expected dep la c hk true t) ≤
      silencePrefix dep la c t + err t := by
    rw [zero_mul,zero_add,one_mul]
    refine le_trans (add_le_add le_rfl (expected_bounds dep la c hk t).2) ?_
    unfold err
    rw [← add_assoc,spent_add dep la c hk,add_assoc]
  have hb := sustain h
  rw [one_mul,zero_add] at hb
  exact hb

include hp in
theorem controller_add_issued_le (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c + issuedCreditRate dep la c hk ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        (Readout.timingRate dep la c hk + (motion + jump) + late) :=
  controller_add_issued_with dep la c hk hp hR (Readout.timing_bounds dep la c hk hR)

/-- The receiver's estimated spread, delay and target error, including
probe and device uncertainty, plus the price of motion, extra source
skips and late callbacks. The three timing moments remain open. -/
def readoutAllowance (a : Fin R → ℝ) : ℝ≥0∞ :=
  Readout.probeRate dep la c hk + (motion + jump) + ENNReal.ofReal (Callback.creditLimit dep c a)

include hp in
/-- Full-prior comparison using only the interval credit on the left
and the receiver estimates for the timing charge on the right. -/
theorem controller_add_intervals_le (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c + rate dep la c hk ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + readoutAllowance dep la c hk pause :=
  (add_le_add le_rfl (rate_le dep la c hk)).trans
    ((controller_add_issued_le dep la c hk hp hR).trans
      (add_le_add le_rfl (add_le_add
        (add_le_add (Readout.timingRate_le_probe dep la c hk hR) le_rfl) le_rfl)))

include hp in
/-- A strict test for the full-prior rates. No finite-window measurement
discharges its premise. -/
theorem below_silence_of_intervals (hR : 0 < R)
    (h : readoutAllowance dep la c hk pause < rate dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt
    (unified_silence_avgExpectedCost_lt_top dep la c).ne hle h).not_ge
      (controller_add_intervals_le dep la c hk hp hR)

include hp in
/-- Use the same issued plays to bound the total across sender and
receiver decisions, at any clipping level and device floor witness. -/
theorem allLosses_add_intervals_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u (EvalWeights.ofWeights c))) :
    deviceFloor dep la c u z pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        rate dep la c hk ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + readoutAllowance dep la c hk pause :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs) le_rfl).trans
    (controller_add_intervals_le dep la c hk hp hR)

/-- Service above the compulsory callback loss is charged inside
`betweenLoss`. An erased command cannot cost a second late fee here. -/
theorem service_add_credit_le :
    serviceExcessRate dep la c (kn := kn) + issuedCreditRate dep la c hk ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + Pace.jumpRate dep la c kn := by
  refine (add_le_add (serviceExcessRate_le_issued dep la c hk) le_rfl).trans ?_
  suffices issuedRate dep la c hk + (0 + 1 * issuedCreditRate dep la c hk) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + Pace.jumpRate dep la c kn by
    simpa only [one_mul,zero_add] using this
  refine le_trans ?_ ((longRun_add_le (silencePrefix dep la c) _).trans
    (add_le_add le_rfl (Pace.skipRate_le dep la c hk)))
  unfold issuedRate servicePriceRate
  apply sustain (g := expected dep la c hk true)
  intro t
  simp only [zero_mul,one_mul,zero_add]
  rw [expected_eq,silencePrefix,← lintegral_add_left
    ((unified_silence_unifiedCompared dep la c kn.speedBound).measurableAccrued t)]
  refine (le_lintegral_add ..).trans (lintegral_mono fun p => ?_)
  rw [silence_by_speaker,revenue,skipPrefix,← mul_add,← sum_add_distrib,← mul_add,
    ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  let n := speakerSampleCount dep p r t
  let z := mask dep la c hk true p r
  let f := (S).plays (W p) la r
  have hm : 0 ≤ M := c.missed.coe_nonneg
  have hn : 0 ≤ Gap.optimum M z n + M * Gap.skips n f :=
    add_nonneg (Gap.optimum_nonneg z n hm)
      (mul_nonneg hm (sum_nonneg fun _ _ => by split <;> positivity))
  have hc : 0 ≤ M * covered z n := Gap.optimum_nonneg (fun i => !(z i)) n hm
  rw [issuedService,issuedBill_eq,earnedAt,← ENNReal.ofReal_add hn hc,
    add_right_comm,optimum_eq,sub_add_cancel]
  exact ENNReal.ofReal_add_le

/-- Bound the part of the cost between sender decisions that is already
settled. The credit pays for issued samples. The cost of future decisions
remains in the continuation comparison. -/
theorem settledBetween_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) (B : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (B j)) atTop + issuedCreditRate dep la c hk ≤
      min (probeTimingRate dep la c kn pairs) (Readout.timingRate dep la c hk) +
        (motion + ((Z).avgExpectedCost unifiedMeasure (W) la c + jump)) := by
  refine (add_le_add (settledBetween_rate dep la c clip hk B hR pairs) le_rfl).trans ?_
  rw [settledRate,add_assoc]
  refine add_le_add le_rfl ((add_le_add (min_le_right ..) le_rfl).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (service_add_credit_le dep la c hk)

end Prior

end Unisono.Solutions.Tight.Bellman.Service
