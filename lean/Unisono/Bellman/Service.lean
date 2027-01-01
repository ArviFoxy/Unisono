-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Coverage
public import Unisono.Bellman.Reference
import Unisono.Solutions.Adaptive.UnifiedTightInputLoss

/-!
# Service guaranteed by receiver inputs

Enclose the positions reachable through previous guards. A slot earns
credit if the guard admits every first attempt or if each possible
receiver state can issue a command on one of the two attempts. Track
the remaining jump allowance to check the second attempt.

A separate scan counts disjoint intervals. If all earlier requests
in an interval were silent, the incoming position is unchanged.
A request that can restart from that enclosure certifies one play
somewhere in the interval. Use the larger count before deadlines.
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

/-- Either the first position or the retry fits if the guard includes
the region reachable with the remaining jump allowance. -/
private theorem retry_ok {l r a z room : ℝ}
    (h : o.containsRange (a,z)) (ht : a ≤ o.target) (hr : a ≤ r + room)
    (ht' : o.target ≤ z) (hl : l ≤ z) (lag : ℕ) :
    Position.permits o (max l (min r o.target)) ∨
      Position.permits o (resumeFallback lag l r o.target room) := by
  obtain ⟨ha,hg⟩ := guarded h
  rcases le_or_gt a r with hm|hm
  · exact .inl (hg _ ((le_min hm ht).trans (le_max_right ..))
      (max_le hl ((min_le_right ..).trans ht')))
  have hs : AlgScalar.lt r o.target = true := decide_eq_true (hm.trans_le ht)
  right
  simp only [resumeFallback, hs, ↓reduceIte]
  exact hg _ ((le_min ht hr).trans ((le_max_right ..).trans (le_max_right ..)))
    (max_le hl (max_le (ha.trans (ht.trans ht')) ((min_le_left ..).trans ht')))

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
  let low := x+(1+u)
  have hl₁ : lower ≤ o.target := min_le_left ..
  have ht : o.target ≤ upper := le_max_left ..
  have hm : low ≤ upper := (add_le_add hh le_rfl).trans (le_max_right ..)
  apply (playSampleStep_resume_iff _ _ _ _ _ _ _ _ hi.ne').mpr
  refine retry_ok (o := o) (a := lower) (z := upper) hc hl₁ ?_ ht hm ctrl.lagFrames
  change lower ≤ x+((k-i : ℕ) : ℝ)*(1+u) +
    (max 0 w.2 + max 0 ctrl.jumpRefill * ((k-i : ℕ) : ℝ))
  rw [Nat.cast_sub (by omega : i ≤ k)]
  refine le_trans (min_le_right ..) ?_
  rw [hv] at hl ⊢
  linarith only [hl,le_max_left (0 : ℝ) w.2]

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

/-! The pace feedback rules out long excursions that a speed bound alone
would permit. Enclose the actual regulator coordinate using just the
sequence of offers, without looking at issued or rendered positions. -/
namespace Feedback
variable {g u v : ℝ}

private def q (g : ℝ) := (1-g)/g

private theorem q_nonneg (hg : g ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ q g :=
  div_nonneg (sub_nonneg.mpr hg.2) hg.1.le

private theorem radius_eq (hg : g ∈ Set.Ioc (0 : ℝ) 1) :
    PaceEnvelope.radius u g = q g * u := by
  exact ite_eq_left (show AlgScalar.lt (0 : ℝ) g = true from decide_eq_true hg.1)


/-- With z = x + q v, the unrestricted update is a convex combination
of z + 1 and the target shifted by q v. Allowing for one step at
either speed extreme costs two more radii. -/
private theorem free (x t : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Icc (-u) u) :
    let z := x + q g * v
    let d := q g * u
    let change := g*g/(2-g) * (t-(x+1)) - g*v
    x+1 + (1+q g)*(v+change) ∈
      Set.Icc (min (t-3*d) (z+(1+u))) (max (t+3*d) (z+(1-u))) := by
  intro z d change
  let w := g / (2-g)
  have h₂ : 0 < 2-g := by linarith only [hg.2]
  have hw : 0 ≤ w := div_nonneg hg.1.le h₂.le
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr ((div_le_one h₂).mpr (by linarith only [hg.2]))
  have hq := q_nonneg hg
  have he : (1+q g)*g = 1 := by
    rw [add_mul,one_mul,q,div_mul_cancel₀ _ hg.1.ne']
    ring
  have he' : (1+q g)*(g*g/(2-g)) = w := by
    rw [← mul_div_assoc,← mul_assoc,he,one_mul]
  have hfit : (1-w)*u = 2*w*d := by
    unfold d w q
    have h₁ := hg.1
    field_simp
    ring
  have hz : x+1+(1+q g)*(v+change) = (1-w)*(z+1) + w*(t+q g*v) := by
    unfold z change
    rw [mul_add,mul_sub,← mul_assoc,he',← mul_assoc (1+q g) g,he]
    ring
  rw [hz]
  constructor
  · let l := min (t-3*d) (z+(1+u))
    have hl : l ≤ z+(1+u) := min_le_right ..
    have ht : l ≤ t-3*d := min_le_left ..
    have hp : -d ≤ q g*v := by simpa only [mul_neg] using mul_le_mul_of_nonneg_left hv.1 hq
    linarith only [hfit,mul_le_mul_of_nonneg_left hl hw',mul_le_mul_of_nonneg_left ht hw,
      mul_le_mul_of_nonneg_left hp hw]
  · let h := max (t+3*d) (z+(1-u))
    have hl : z+(1-u) ≤ h := le_max_right ..
    have ht : t+3*d ≤ h := le_max_left ..
    have hp : q g*v ≤ d := mul_le_mul_of_nonneg_left hv.2 hq
    linarith only [hfit,mul_le_mul_of_nonneg_left hl hw',mul_le_mul_of_nonneg_left ht hw,
      mul_le_mul_of_nonneg_left hp hw]

/-- Both saturations preserve the enclosure. At either acceleration
limit the projected coordinate moves by at least the corresponding
speed extreme in the direction of the correction. -/
private theorem regulated (x t : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Icc (-u) u) :
    let z := x + q g * v
    let d := q g * u
    let p := regulatedPace u g v (t-(x+1))
    x+1+p + q g*p ∈ Set.Icc (min (t-3*d) (z+(1+u))) (max (t+3*d) (z+(1-u))) := by
  intro z d p
  let f (a : ℝ) := x+1 + (1+q g)*a
  let r := g*(u+u)
  let c := g*g/(2-g) * (t-(x+1)) - g*v
  have eq : x+1+p+q g*p = f (max (-u) (min u (v+max (-r) (min r c)))) := by
    rw [show max (-u) (min u (v+max (-r) (min r c))) = p by
      unfold p regulatedPace
      rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / (1 : ℕ) = 2; norm_num]
      rfl]
    unfold f
    ring
  have hf : Monotone f := fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (add_nonneg zero_le_one (q_nonneg hg)))
  have he : (1+q g)*r = u+u := by
    rw [show r = g*(u+u) from rfl,← mul_assoc,add_mul,one_mul,q,div_mul_cancel₀ _ hg.1.ne']
    ring
  have pos : z+(1+u) ≤ f (v+r) := by
    unfold f z
    rw [mul_add,he]
    linarith only [hv.1]
  have neg : f (v + -r) ≤ z+(1-u) := by
    unfold f z
    rw [mul_add,mul_neg,he]
    linarith only [hv.2]
  have hi : z+(1+u) ≤ f u := by
    unfold f z
    linarith only [mul_le_mul_of_nonneg_left hv.2 (q_nonneg hg)]
  have lo : f (-u) ≤ z+(1-u) := by
    unfold f z
    linarith only [mul_le_mul_of_nonneg_left hv.1 (q_nonneg hg)]
  rw [eq,hf.map_max,hf.map_min,← max_add_add_left,← min_add_add_left,
    hf.map_max,hf.map_min]
  exact ⟨le_max_of_le_right (le_min ((min_le_right ..).trans hi)
      (le_max_of_le_right (le_min ((min_le_right ..).trans pos) (free x t hg hv).1))),
    max_le (lo.trans (le_max_right ..)) (min_le_of_right_le
      (max_le (neg.trans (le_max_right ..)) (min_le_of_right_le (free x t hg hv).2)))⟩


variable {a : PaceEnvelope ℝ} {o : ServiceOffer ℝ} {i k : ℕ} {x : ℝ}
  {ctrl : Playout ℝ}

private def contains (past : Option (ℝ × ℝ)) (below above : ℝ) : Prop :=
  ∃ l h, past = some (l,h) ∧ l ≤ below ∧ above ≤ h

private def located (u g : ℝ) (a : PaceEnvelope ℝ) (k i : ℕ) (x v : ℝ) : Prop :=
  let z := x + q g*v
  i < k ∧ v ∈ Set.Icc (-u) u ∧
    contains a.past (z + ((k : ℝ)-i-1)*(1+u)) z ∧
    (i+1 < k → ∃ h, a.older = some h ∧ z ≤ h)

private def fits (u g : ℝ) (a : PaceEnvelope ℝ) (k : ℕ)
    (mem : Option (PlayMemory ℝ)) : Prop :=
  ∀ i x v s, mem = some (i,x,v,s) → located u g a k i x v

private theorem merge_left {b c : Option (ℝ × ℝ)} {l h : ℝ} (hb : contains b l h) :
    contains (PaceEnvelope.merge b c) l h := by
  obtain ⟨m,n,rfl,hm,hn⟩ := hb
  rcases c with _ | ⟨i,j⟩
  · exact ⟨m,n,rfl,hm,hn⟩
  · exact ⟨_,_,rfl,(min_le_left ..).trans hm,hn.trans (le_max_left ..)⟩

private theorem merge_right {b c : Option (ℝ × ℝ)} {l h : ℝ} (hc : contains c l h) :
    contains (PaceEnvelope.merge b c) l h := by
  obtain ⟨m,n,rfl,hm,hn⟩ := hc
  rcases b with _ | ⟨i,j⟩
  · exact ⟨m,n,rfl,hm,hn⟩
  · exact ⟨_,_,rfl,(min_le_right ..).trans hm,hn.trans (le_max_right ..)⟩

private theorem mute (h : located u g a k i x v) :
    located u g (a.advance u g o) (k+1) i x v := by
  obtain ⟨hi,hv,⟨l,r,he,hl,hr⟩,_⟩ := h
  refine ⟨hi.trans (Nat.lt_succ_self _),hv,?_,fun _ => ⟨r,?_,hr⟩⟩
  · unfold PaceEnvelope.advance
    apply merge_left
    rw [he]
    refine ⟨l+(1+u),r,rfl,?_,hr⟩
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hl]
  · change a.past.map Prod.snd = _
    rw [he]
    rfl

local notation "good" => o.containsRange (o.target,o.target)
local notation "boxAt" u:max g:max => a.predict u (PaceEnvelope.radius u g) o.target
private def inBox (u g : ℝ) (a : PaceEnvelope ℝ) (o : ServiceOffer ℝ) (y w : ℝ) : Prop :=
  let b := a.predict u (PaceEnvelope.radius u g) o.target
  y + q g*w ∈ Set.Icc b.1 b.2

private theorem target_ok {y : ℝ} (hy : 0 ≤ y) (hm : Position.permits o y) :
    o.containsRange (y,y) := by
  obtain ⟨b,hb,hl,hr,hc⟩ := (Position.permits_iff ..).mp hm
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hy,List.any_eq_true.mpr
    ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hl,decide_eq_true hr⟩,?_⟩⟩⟩
  cases he : b.cut with
  | none => rfl
  | some t => exact decide_eq_true (hc t he)

private theorem paceBounds (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (-u) u) :
    q g*v ∈ Set.Icc (-(PaceEnvelope.radius u g)) (PaceEnvelope.radius u g) := by
  rw [radius_eq hg,← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left hv.1 (q_nonneg hg),
    mul_le_mul_of_nonneg_left hv.2 (q_nonneg hg)⟩

private theorem within {w y : ℝ} (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (-u) u) (hy : inBox u g a o y w) (hf : a.forces u g o) :
    0 ≤ y ∧ Position.permits o y := by
  obtain ⟨_,hb⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨hn,hp⟩ := guarded hb
  obtain ⟨hl,hh⟩ := paceBounds hg hw
  have l : (boxAt u g).1 - PaceEnvelope.radius u g ≤ y := by linarith only [hy.1,hh]
  exact ⟨hn.trans l,hp y l (by change y ≤ (boxAt u g).2 + PaceEnvelope.radius u g
                               linarith only [hy.2,hl])⟩

private theorem play {y w : ℝ} (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (-u) u) (hp : Position.permits o y)
    (ht : a.past = none → good) (hy : good → inBox u g a o y w)
    (high : y + q g*w ≤ max (PaceEnvelope.radius u g) (boxAt u g).2) :
    located u g (a.advance u g o) (k+1) k y w := by
  refine ⟨Nat.lt_succ_self _,hw,?_,fun h => (lt_irrefl _ h).elim⟩
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sub_self,zero_mul,add_zero]
  unfold PaceEnvelope.advance
  apply merge_right
  split
  next h => exact ⟨_,_,rfl,(hy h).1,(hy h).2⟩
  next bad =>
    have hn : a.past.isNone ≠ true := fun e => bad (ht (Option.isNone_iff_eq_none.mp e))
    rw [ite_eq_right hn]
    obtain ⟨b,hb,hx⟩ := (Position.permits_iff ..).mp hp
    obtain ⟨l,r,he,hl,hr⟩ := remember (v := 0) (k := 0) hb hx none
    rw [show (s0 : ℝ) = 0 from rfl,he,radius_eq hg]
    simp only [zero_mul,sub_zero] at hl
    rw [radius_eq hg] at high
    refine ⟨l - q g*u,_,rfl,?_,le_min (add_le_add hr (mul_le_mul_of_nonneg_left hw.2 (q_nonneg hg))) high⟩
    rw [sub_eq_add_neg, ← mul_neg]
    exact add_le_add hl (mul_le_mul_of_nonneg_left hw.1 (q_nonneg hg))


private theorem start_box (hg : g ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 ≤ u) :
    inBox u g a o o.target 0 := by
  unfold inBox PaceEnvelope.predict
  rw [radius_eq hg,mul_zero,add_zero]
  have hd := mul_nonneg (q_nonneg hg) hu
  rcases a.past with _ | ⟨l,h⟩
  · exact ⟨le_rfl,le_rfl⟩
  refine ⟨(min_le_left ..).trans ?_, le_trans ?_ (le_max_left ..)⟩
  · exact sub_le_self _ (add_nonneg hd (add_nonneg hd hd))
  · exact le_add_of_nonneg_right (add_nonneg hd (add_nonneg hd hd))

private theorem adjacent_box (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hp : located u g a (i+1) i x v) :
    let p := regulatedPace u g v (o.target-(x+1))
    inBox u g a o (x+1+p) p := by
  intro p
  obtain ⟨_,hv,⟨l,h,ha,hl,hh⟩,_⟩ := hp
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sub_self,zero_mul,add_zero] at hl
  have hupper : x+q g*v+(1-u) ≤ a.older.elim (sAdd h (sSub s1 u)) (fun y =>
      sMax (sAdd h (sSub s1 u)) (sAdd y (sAdd s1 u))) := by
    cases a.older
    · exact add_le_add hh le_rfl
    · exact (add_le_add hh le_rfl).trans (le_max_left ..)
  unfold inBox PaceEnvelope.predict
  rw [ha,radius_eq hg]
  have he : sAdd (q g*u) (sAdd (q g*u) (q g*u)) = 3*(q g*u) := by
    change q g*u+(q g*u+q g*u) = _
    ring
  rw [he]
  have hy := regulated x o.target hg hv
  exact ⟨(min_le_min le_rfl (add_le_add hl le_rfl)).trans hy.1,
    hy.2.trans (max_le_max le_rfl hupper)⟩

/-- Across a gap the incoming pace is preserved. The lower position
limit uses elapsed slots and the high position limit uses one monotone
step from the old command, irrespective of the length of the gap. -/
private theorem gap_edges (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hp : located u g a k i x v) (hi : i+1 < k) :
    let b := boxAt u g
    (b.1-q g*v ≤ o.target ∧ o.target ≤ b.2-q g*v) ∧
    b.1-q g*v ≤ x+((k-i : ℕ) : ℝ)*(1+u) ∧ x+(1+u) ≤ b.2-q g*v := by
  obtain ⟨_,hv,⟨l,h,ha,hl,_⟩,hold⟩ := hp
  obtain ⟨r,hr,hr'⟩ := hold hi
  unfold PaceEnvelope.predict
  rw [ha,radius_eq hg]
  let d := q g*u
  have hq := q_nonneg hg
  have hu : 0 ≤ u := by linarith only [hv.1,hv.2]
  have hd : 0 ≤ d := mul_nonneg hq hu
  have h₁ : -d ≤ q g*v := by
    rw [show -d = q g*(-u) from (mul_neg ..).symm]
    exact mul_le_mul_of_nonneg_left hv.1 hq
  have h₂ : q g*v ≤ d := mul_le_mul_of_nonneg_left hv.2 hq
  rw [hr]
  change (min (o.target-(d+(d+d))) (l+(1+u)) - q g*v ≤ o.target ∧
      o.target ≤ max (o.target+(d+(d+d))) (max (h+(1-u)) (r+(1+u))) - q g*v) ∧
    min (o.target-(d+(d+d))) (l+(1+u)) - q g*v ≤ _ ∧
    _ ≤ max (o.target+(d+(d+d))) (max (h+(1-u)) (r+(1+u))) - q g*v
  refine ⟨⟨sub_le_iff_le_add.mpr ((min_le_left ..).trans ?_),
    le_sub_iff_add_le.mpr (le_trans ?_ (le_max_left ..))⟩,
    sub_le_iff_le_add.mpr ((min_le_right ..).trans ?_),
    le_sub_iff_add_le.mpr (le_trans ?_ ((le_max_right ..).trans (le_max_right ..)))⟩
  · linarith only [hd,h₁]
  · linarith only [hd,h₂]
  · rw [Nat.cast_sub (by omega : i ≤ k)]
    linarith only [hl]
  · linarith only [hr']

/-- Without a valid target, retry may subtract its lag even when
the first attempt reached the target. It can never jump past the
larger of the target, the minimum restart and zero. -/
private theorem fallback_box {a b lo hi room t w d : ℝ} (lag : ℕ)
    (ht : a-w ≤ t) (hf : a-w ≤ hi) (hb : t ≤ b-w) (hm : lo ≤ b-w)
    (hv : w ∈ Set.Icc (-d) d) (hr : 0 ≤ room) :
    resumeFallback lag lo hi t room + w ∈ Set.Icc (min a (t-lag-d)) (max d b) := by
  let retry := if AlgScalar.lt hi t then min t (hi+room) else t-(lag : ℝ)
  change max lo (max 0 retry) + w ∈ Set.Icc _ _
  constructor
  · refine le_trans ?_ (add_le_add ((le_max_right ..).trans (le_max_right ..)) le_rfl)
    unfold retry
    split
    · exact (min_le_left ..).trans (sub_le_iff_le_add.mp
        (le_min ht (hf.trans (le_add_of_nonneg_right hr))))
    exact (min_le_right ..).trans (by rw [sub_eq_add_neg (t-_)]; exact add_le_add le_rfl hv.1)
  have hx : retry ≤ t := by
    unfold retry
    split
    · exact min_le_left ..
    exact sub_le_self _ (Nat.cast_nonneg _)
  have H : b-w ≤ max d b-w := sub_le_sub (le_max_right ..) le_rfl
  exact le_sub_iff_add_le.mp (max_le (hm.trans H) (max_le
    (sub_nonneg.mpr (hv.2.trans (le_max_left ..))) (hx.trans (hb.trans H))))

private theorem gap_box (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hp : located u g a k i x v) (hi : i+1 < k) :
    inBox u g a o (max (x+(1+u)) (min (x+((k-i : ℕ) : ℝ)*(1+u)) o.target)) v := by
  obtain ⟨⟨hl,hr⟩,hf,hm⟩ := gap_edges (o := o) hg hp hi
  exact ⟨sub_le_iff_le_add.mp ((le_min hf hl).trans (le_max_right ..)),
    le_sub_iff_add_le.mp (max_le hm ((min_le_right ..).trans hr))⟩


private def stepOK (u g : ℝ) (a : PaceEnvelope ℝ) (o : ServiceOffer ℝ) (k : ℕ)
    (result : Option (PlayMemory ℝ) × Option ℝ) : Prop :=
  fits u g (a.advance u g o) (k+1) result.1 ∧ (a.forces u g o → result.2.isSome)

private theorem issued {y w : ℝ} (s : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (-u) u) (hp : Position.permits o y)
    (ht : a.past = none → good) (hy : good → inBox u g a o y w)
    (high : y + q g*w ≤ max (PaceEnvelope.radius u g) (boxAt u g).2) :
    stepOK u g a o k (some (k,y,w,s),some y) := by
  refine ⟨?_,fun _ => rfl⟩
  rintro i x v b h
  change some (k,y,w,s) = some (i,x,v,b) at h
  cases h
  exact play hg hw hp ht hy high

private theorem retained {mem : Option (PlayMemory ℝ)} (h : fits u g a k mem)
    (hn : a.forces u g o ≠ true) : stepOK u g a o k (mem,none) :=
  ⟨fun _ _ _ _ he => mute (h _ _ _ _ he),fun hf => (hn hf).elim⟩

private theorem has_past (h : located u g a k i x v) : a.past ≠ none := by
  obtain ⟨l,r,he,_⟩ := h.2.2.1
  rw [he]
  exact Option.some_ne_none _

private theorem consecutive (s : ℝ) (hu : 0 ≤ u) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (h : fits u ctrl.gain a (i+1) (some (i,x,v,s))) :
    stepOK u ctrl.gain a o (i+1) (playSampleStep u ctrl (Position.permits o)
      o.target (some (i,x,v,s)) (i+1)) := by
  have hp := h i x v s rfl
  let p := regulatedPace u ctrl.gain v (sSub o.target (sAdd x s1))
  have hw : p ∈ Set.Icc (-u) u :=
    ⟨le_max_left ..,max_le (neg_le_self hu) (min_le_left ..)⟩
  have hy := adjacent_box (o := o) hg hp
  simp only [playSampleStep,beq_self_eq_true,↓reduceIte]
  split
  next hx =>
    have he : sSub (sAdd (sAdd x s1) p) (sAdd x s1) = p := add_sub_cancel_left ..
    rw [he]
    exact issued _ hg hw hx (fun he => (has_past hp he).elim) (fun _ => hy) (hy.2.trans (le_max_right ..))
  next hn => exact retained h (fun he => hn (within hg hw hy he).2)

private theorem resume (s : ℝ) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (hi : i+1 < k) (h : fits u ctrl.gain a k (some (i,x,v,s))) :
    stepOK u ctrl.gain a o k (playSampleStep u ctrl (Position.permits o)
      o.target (some (i,x,v,s)) k) := by
  have hp := h i x v s rfl
  have ht : a.past = none → good := fun he => (has_past hp he).elim
  have hy := gap_box (o := o) hg hp hi
  simp only [playSampleStep,beq_false_of_ne hi.ne',Bool.false_eq_true,↓reduceIte]
  split
  next hx => exact issued _ hg hp.2.1 hx ht (fun _ => hy) (hy.2.trans (le_max_right ..))
  next hf =>
    split
    next hx =>
      obtain ⟨⟨hl,hr⟩,hfast,hm⟩ := gap_edges (o := o) hg hp hi
      have hroom : 0 ≤ jumpRoom ctrl s (k-i) :=
        add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (Nat.cast_nonneg _))
      refine issued _ hg hp.2.1 hx ht ?_
        (fallback_box ctrl.lagFrames hl hfast hr hm (paceBounds hg hp.2.1) hroom).2
      intro hok
      have hw := retry_range ctrl.lagFrames hok hl hfast hr hm hroom hf
      exact ⟨sub_le_iff_le_add.mp hw.1,le_sub_iff_add_le.mp hw.2⟩
    · exact retained h fun he => hf (within hg hp.2.1 hy he).2

private theorem next {mem : Option (PlayMemory ℝ)} (hu : 0 ≤ u)
    (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1) (h : fits u ctrl.gain a k mem) :
    stepOK u ctrl.gain a o k (playSampleStep u ctrl (Position.permits o) o.target mem k) := by
  rcases mem with _ | ⟨i,x,v,s⟩
  · have hv : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨neg_nonpos.mpr hu,hu⟩
    have hy := start_box (a := a) (o := o) hg hu
    simp only [playSampleStep]
    split
    next hn =>
      have ht : o.target < 0 := of_decide_eq_true hn
      exact retained h fun hf => ht.not_ge (within hg hv hy hf).1
    next hn =>
      split
      next hp =>
        have ht : 0 ≤ o.target := le_of_not_gt fun he => hn (decide_eq_true he)
        exact issued _ hg hv hp (fun _ => target_ok ht hp) (fun _ => hy) (hy.2.trans (le_max_right ..))
      next hp => exact retained h fun hf => hp (within hg hv hy hf).2
  · rcases (Nat.succ_le_of_lt (h i x v s rfl).1).eq_or_lt with h' | h'
    · subst k
      exact consecutive s hu hg h
    · exact resume s hg h' h

namespace Retry

variable {b : RestartReach ℝ} {s : ℝ}
local notation "d" => PaceEnvelope.radius u ctrl.gain
local notation "cap" => max 0 ctrl.jumpCap
local notation "adj" => b.adjacentOK u d o
local notation "gap" => b.gapOK u d ctrl o
local notation "fast" => (1+u)
local notation "top" => b.high u d o.target
local notation "low" => b.priorLow u d o.target
local notation "bound" => b.nextFunded u d ctrl o (o.bands.foldl (ServiceBand.includePast s0 0) none)
local notation "box" => b.pace.predict u d o.target

private def above (lo : Option ℝ) (y : ℝ) : Prop :=
  ∃ l, lo = some l ∧ l ≤ y

private theorem lower_left {a b : Option ℝ} {t : ℝ} (ha : above a t) :
    above (RestartReach.lower a b) t := by
  obtain ⟨l,rfl,hl⟩ := ha
  cases b with
  | none => exact ⟨_,rfl,hl⟩
  | some z => exact ⟨_,rfl,(min_le_left ..).trans hl⟩

private theorem lower_right {a b : Option ℝ} {t : ℝ} (hb : above b t) :
    above (RestartReach.lower a b) t := by
  obtain ⟨l,rfl,hl⟩ := hb
  cases a with
  | none => exact ⟨_,rfl,hl⟩
  | some z => exact ⟨_,rfl,(min_le_right ..).trans hl⟩

/-- The split concerns the age of the *command*, including when a
late device erases it. Refill through k-1 is available on either branch. -/
private def valid (b : RestartReach ℝ) (u : ℝ) (ctrl : Playout ℝ) (k : ℕ)
    (mem : Option (PlayMemory ℝ)) : Prop :=
  ∀ i x v s, mem = some (i,x,v,s) →
    b.funded ≤ x + max 0 s + ((k : ℝ)-i-1)*max 0 ctrl.jumpRefill ∧
    if k = i+1 then above b.adjacent (x+q ctrl.gain*v)
    else above b.older (x+q ctrl.gain*v + ((k : ℝ)-i-1)*(1+u))

private theorem prior_le :
    (low) ≤ b.adjacentLow u d o.target := by
  unfold RestartReach.priorLow
  cases b.older with
  | none => exact le_rfl
  | some l => exact min_le_left ..

private theorem low_le :
    (low) ≤ o.target - 3*d := by
  refine prior_le.trans ?_
  have e : sSub o.target (sAdd d (sAdd d d)) = o.target - 3*d := by
    change o.target - (d + (d + d)) = _
    ring
  unfold RestartReach.adjacentLow
  rw [e]
  cases b.adjacent with
  | none => exact le_rfl
  | some l => exact min_le_left ..

private theorem available (h : valid b u ctrl k (some (i,x,v,s))) (hi : i < k) :
    b.funds ctrl ≤ x + jumpRoom ctrl s (k-i) := by
  change b.funded + max 0 ctrl.jumpRefill ≤
    x + (max 0 s + max 0 ctrl.jumpRefill*((k-i : ℕ) : ℝ))
  rw [Nat.cast_sub hi.le]
  linarith only [(h i x v s rfl).1]

private theorem possible (h : valid b u ctrl k (some (i,x,v,s))) :
    ¬ (b.adjacent.isNone && b.older.isNone) := by
  have h' := (h i x v s rfl).2
  split at h'
  · obtain ⟨l,he,_⟩ := h'
    rw [he]
    exact Bool.false_ne_true
  · obtain ⟨l,he,_⟩ := h'
    simp only [he,Option.isNone_some,Bool.and_false,Bool.false_eq_true,not_false_eq_true]

private theorem carried (h : valid b u ctrl k (some (i,x,v,s))) :
    (bound) ≤ b.funds ctrl + (if adj && gap then 1-u else 0) := by
  dsimp only [RestartReach.nextFunded]
  cases o.bands.foldl (ServiceBand.includePast s0 0) none with
  | none => exact le_rfl
  | some p =>
    rcases p with ⟨l,r⟩
    dsimp only
    rw [ite_eq_right (possible h)]
    exact min_le_right ..

/-- Moving past the ordinary ceiling spends at most the excess.
The sum of the position and the untruncated balance advances by at
least the smaller of the actual and ordinary steps. -/
private theorem paid {y : ℝ} (hu : u < 1) (h : valid b u ctrl k (some (i,x,v,s)))
    (hi : i < k) (hy : x+(1-u) ≤ y) (hc : x+(1-u) ≤ x+((k-i : ℕ) : ℝ)*fast)
    (hcap : (bound) ≤ y + cap) :
    (bound) ≤ y + jumpBalance ctrl u x s (k-i) y := by
  have hs : (if adj && gap then (1:ℝ)-u else 0) ≤ 1-u := by
    split
    · exact le_rfl
    · exact sub_nonneg.mpr hu.le
  have hr := (carried (o := o) h).trans (add_le_add (available h hi) hs)
  let spent := max 0 (y-(x+((k-i : ℕ) : ℝ)*fast))
  have he : spent ≤ y - (x+(1-u)) := max_le (sub_nonneg.mpr hy) (sub_le_sub_left hc _)
  let r := jumpRoom ctrl s (k-i)
  change bound ≤ y + min cap (max 0 (r-spent))
  rcases le_total cap (max 0 (r-spent)) with hc'|hc'
  · rw [min_eq_left hc']
    exact hcap
  rw [min_eq_right hc']
  refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
  unfold r
  linarith only [hr,he]

private def check (b : RestartReach ℝ) (u : ℝ) (ctrl : Playout ℝ) (o : ServiceOffer ℝ) (k : ℕ)
    (result : Option (PlayMemory ℝ) × Option ℝ) : Prop :=
  valid (b.advance u ctrl o) u ctrl (k+1) result.1 ∧ (b.forces u ctrl o → result.2.isSome)

local notation "floorAt" => b.issueLow u d ctrl o

private theorem issueLow_le : floorAt ≤ low := by
  unfold RestartReach.issueLow
  split
  · exact le_rfl
  exact min_le_left ..

private theorem issue {y w balance : ℝ} (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (-u) u) (hp : Position.permits o y)
    (hb : (bound) ≤ y + cap → (bound) ≤ y + balance)
    (hl : floorAt ≤ y + q ctrl.gain*w) :
    check b u ctrl o k (some (k,y,w,balance),some y) := by
  refine ⟨?_,fun _ => rfl⟩
  rintro j z v s he
  change some (k,y,w,balance) = some (j,z,v,s) at he
  cases he
  obtain ⟨band,hm,hx⟩ := (Position.permits_iff ..).mp hp
  obtain ⟨l,r,he,hle,_⟩ := remember (v := 0) (k := 0) hm hx none
  rw [zero_mul,sub_zero] at hle
  constructor
  · rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sub_self,zero_mul,add_zero]
    refine le_trans (hb ?_) (add_le_add le_rfl (le_max_right ..))
    dsimp only [RestartReach.nextFunded]
    rw [show (s0 : ℝ) = 0 from rfl,he]
    dsimp only
    have hh : l + cap ≤ y + cap := add_le_add hle le_rfl
    split
    · exact hh
    · exact (min_le_left ..).trans hh
  rw [ite_eq_left rfl]
  have hu : sSub l d ≤ y + q ctrl.gain*w := by
    change l-d ≤ _
    rw [sub_eq_add_neg]
    exact add_le_add hle (paceBounds hg hw).1
  unfold RestartReach.advance
  rw [show (s0 : ℝ) = 0 from rfl,he]
  exact ⟨_,rfl,max_le hu hl⟩

private theorem hold (h : valid b u ctrl k (some (i,x,v,s))) (hi : i < k)
    (hn : if k = i+1 then ¬ adj else ¬ gap) :
    check b u ctrl o k (some (i,x,v,s),none) := by
  constructor
  · rintro j y w a hq
    change some (i,x,v,s) = some (j,y,w,a) at hq
    cases hq
    obtain ⟨_,he⟩ := h i x v s rfl
    constructor
    · have hno : ¬ (adj && gap) := by
        intro ht
        obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp ht
        split at hn
        · exact hn ha
        · exact hn hg
      have hr := carried (o := o) h
      rw [ite_eq_right hno,add_zero] at hr
      change bound ≤ x + max 0 s + _ * max 0 ctrl.jumpRefill
      rw [Nat.cast_add,Nat.cast_one,add_sub_right_comm,add_sub_cancel_right,
        ← Nat.cast_sub hi.le,mul_comm,add_assoc]
      exact hr.trans (available h hi)
    rw [ite_eq_right (by omega : ¬ k+1 = i+1)]
    by_cases hki : k = i+1
    · rw [ite_eq_left hki] at he hn
      obtain ⟨l,hl,hle⟩ := he
      refine lower_left ?_
      change above (if adj then none else b.adjacent.map fun l => sAdd l (sAdd s1 u)) _
      rw [ite_eq_right hn,hl]
      refine ⟨_,rfl,?_⟩
      rw [hki,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      change l+fast ≤ _
      linarith only [hle]
    · rw [ite_eq_right hki] at he hn
      obtain ⟨l,hl,hle⟩ := he
      refine lower_right ?_
      change above (if gap then none else b.older.map fun l => sAdd l (sAdd s1 u)) _
      rw [ite_eq_right hn,hl]
      refine ⟨_,rfl,?_⟩
      rw [Nat.cast_add,Nat.cast_one]
      change l+fast ≤ _
      linarith only [hle]
  · intro hf
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hf
    have h₃ := (Bool.and_eq_true_iff.mp h₁).2
    split at hn
    · exact (hn h₃).elim
    · exact (hn h₂).elim

private theorem immediate (hu : 0 ≤ u) (hu' : u < 1) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (hp : located u ctrl.gain b.pace (i+1) i x v)
    (h : valid b u ctrl (i+1) (some (i,x,v,s))) :
    check b u ctrl o (i+1)
      (playSampleStep u ctrl (Position.permits o) o.target (some (i,x,v,s)) (i+1)) := by
  let w := regulatedPace u ctrl.gain v (sSub o.target (sAdd x s1))
  let y := x+1+w
  have hw : w ∈ Set.Icc (-u) u :=
    ⟨le_max_left ..,max_le (neg_le_self hu) (min_le_left ..)⟩
  obtain ⟨_,he⟩ := h i x v s rfl
  rw [ite_eq_left rfl] at he
  obtain ⟨l,hl,hle⟩ := he
  have ha : b.adjacentLow u d o.target ≤ y+q ctrl.gain*w := by
    unfold RestartReach.adjacentLow
    rw [hl]
    have heq : sSub o.target (sAdd d (sAdd d d)) = o.target - 3*(q ctrl.gain*u) := by
      rw [radius_eq hg]
      change o.target - (q ctrl.gain*u+(q ctrl.gain*u+q ctrl.gain*u)) = _
      ring
    rw [heq]
    exact (min_le_min le_rfl (add_le_add hle le_rfl)).trans
      (regulated x o.target hg hp.2.1).1
  simp only [playSampleStep,beq_self_eq_true,↓reduceIte]
  split
  next hh =>
    have heq : sSub (sAdd (sAdd x s1) w) (sAdd x s1) = w := add_sub_cancel_left ..
    rw [heq]
    refine issue hg hw hh (paid hu' h (Nat.lt_succ_self _) ?_ ?_) (issueLow_le.trans (prior_le.trans ha))
    · change x+(1-u) ≤ x+1+w
      linarith only [hw.1]
    · rw [Nat.add_sub_cancel_left,Nat.cast_one,one_mul]
      linarith only [hu]
  next hh =>
    refine hold h (Nat.lt_succ_self _) ?_
    rw [ite_eq_left rfl]
    intro hm
    unfold RestartReach.adjacentOK at hm
    rw [hl,Option.isNone_some,Bool.false_or] at hm
    have hc := paceBounds hg hw
    have hy : y+q ctrl.gain*w ≤ (box).2 := (adjacent_box (o := o) hg hp).2
    exact hh ((guarded hm).2 y
      (by change b.adjacentLow u d o.target - d ≤ y; linarith only [ha,hc.2])
      (by change y ≤ (box).2 + d; linarith only [hy,hc.1]))

private theorem after_gap (hu : 0 ≤ u) (hu' : u < 1) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (hi : i+1 < k) (hp : located u ctrl.gain b.pace k i x v)
    (h : valid b u ctrl k (some (i,x,v,s))) :
    check b u ctrl o k
      (playSampleStep u ctrl (Position.permits o) o.target (some (i,x,v,s)) k) := by
  let ceiling := x+((k-i : ℕ) : ℝ)*fast
  let lo := x+fast
  have hj := hp.1
  have hv := hp.2.1
  obtain ⟨_,he⟩ := h i x v s rfl
  rw [ite_eq_right hi.ne'] at he
  obtain ⟨l,hl,hle⟩ := he
  have hceil : l+fast ≤ ceiling+q ctrl.gain*v := by
    unfold ceiling
    rw [Nat.cast_sub hj.le]
    linarith only [hle]
  have hw := paceBounds hg hv
  have hb : l+fast-d ≤ ceiling := by linarith only [hw.2,hceil]
  have hleft : low-q ctrl.gain*v ≤ ceiling := by
    refine sub_le_iff_le_add.mpr (le_trans ?_ hceil)
    unfold RestartReach.priorLow
    rw [hl]
    exact min_le_right ..
  have ht : low-q ctrl.gain*v ≤ o.target := by
    have hh : low ≤ o.target - 3*d := low_le
    linarith only [hh,hw.1,hw.2]
  obtain ⟨⟨_,hr⟩,_,hm⟩ := gap_edges (o := o) hg hp hi
  have hfast : 0 ≤ fast := add_nonneg zero_le_one hu
  have hmin : lo ≤ ceiling := add_le_add le_rfl (le_mul_of_one_le_left hfast
    (by exact_mod_cast (show 1 ≤ k-i by omega)))
  have hslow : x+(1-u) ≤ lo := by unfold lo; linarith only [hu]
  have hroom : 0 ≤ jumpRoom ctrl s (k-i) :=
    add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (Nat.cast_nonneg _))
  simp only [playSampleStep,beq_false_of_ne hi.ne',Bool.false_eq_true,↓reduceIte]
  split
  next hh =>
    refine issue hg hv hh
      (paid hu' h hj (hslow.trans (le_max_left ..)) (hslow.trans hmin)) (issueLow_le.trans ?_)
    exact sub_le_iff_le_add.mp ((le_min hleft ht).trans (le_max_right ..))
  next hf =>
    split
    next hh =>
      refine issue hg hv hh
        (paid hu' h hj (hslow.trans (le_max_left ..)) (hslow.trans hmin)) ?_
      by_cases hok : good
      · exact issueLow_le.trans (sub_le_iff_le_add.mp
          (retry_range ctrl.lagFrames hok ht hleft hr hm hroom hf).1)
      unfold RestartReach.issueLow
      rw [hl,Option.isNone_some,Bool.or_false,ite_eq_right hok]
      exact (fallback_box ctrl.lagFrames ht hleft hr hm hw hroom).1
    next hh =>
      refine hold h hj ?_
      rw [ite_eq_right hi.ne']
      intro hok
      unfold RestartReach.gapOK at hok
      rw [hl] at hok
      have hge : (box).2 - q ctrl.gain*v ≤ top := by
        change _ ≤ (box).2 + d
        linarith only [hw.1]
      have ha : b.funds ctrl + (fast+fast) ≤ ceiling + jumpRoom ctrl s (k-i) := by
        have hn : (2:ℝ) ≤ ((k-i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k-i by omega)
        unfold ceiling
        linarith only [available h hj,mul_le_mul_of_nonneg_right hn hfast]
      have hrm := max_le (hb.trans (le_add_of_nonneg_right hroom)) ha
      have hcov := retry_ok (o := o)
        (a := min o.target (max (l+fast-d) (b.funds ctrl + (fast+fast))))
        (z := top) hok (min_le_left ..) ((min_le_right ..).trans hrm)
        (hr.trans hge) (hm.trans hge) ctrl.lagFrames
      exact hh (hcov.resolve_left hf)


private theorem first (hu : 0 ≤ u) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1) :
    check b u ctrl o k (playSampleStep u ctrl (Position.permits o) o.target none k) := by
  have noPlay (hn : ¬ good) : check b u ctrl o k (none,none) := by
    refine ⟨fun _ _ _ _ he => by contradiction,fun hf => ?_⟩
    obtain ⟨hf,_⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨hf,_⟩ := Bool.and_eq_true_iff.mp hf
    exact (hn (Bool.and_eq_true_iff.mp hf).2).elim
  simp only [playSampleStep]
  split
  next hn =>
    have ht : o.target < 0 := of_decide_eq_true hn
    exact noPlay fun he => ht.not_ge (guarded he).1
  · split
    next hp =>
      have hv : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨neg_nonpos.mpr hu,hu⟩
      refine issue hg hv hp id (issueLow_le.trans ?_)
      have hd : 0 ≤ d := by rw [radius_eq hg]; exact mul_nonneg (q_nonneg hg) hu
      rw [show (s0 : ℝ) = 0 from rfl,mul_zero,add_zero]
      exact low_le.trans (sub_le_self _ (by positivity))
    next hp => exact noPlay fun he => hp ((guarded he).2 _ le_rfl le_rfl)

private theorem nextStep {mem : Option (PlayMemory ℝ)} (hu : 0 ≤ u) (hu' : u < 1)
    (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (hp : fits u ctrl.gain b.pace k mem) (h : valid b u ctrl k mem) :
    check b u ctrl o k (playSampleStep u ctrl (Position.permits o) o.target mem k) := by
  rcases mem with _ | ⟨i,x,v,s⟩
  · exact first hu hg
  · have hl := hp i x v s rfl
    rcases (Nat.succ_le_of_lt hl.1).eq_or_lt with he | hi
    · subst k
      exact immediate hu hu' hg hl h
    · exact after_gap hu hu' hg hi hl h

end Retry

/-- Replay just the offers. The receiver's command positions and
its actual saved balance are not inputs to this computation. -/
def envelope (u : ℝ) (ctrl : Playout ℝ) (offers : ℕ → ServiceOffer ℝ) :
    ℕ → RestartReach ℝ
  | 0 => .empty
  | k+1 => (envelope u ctrl offers k).advance u ctrl (offers k)

/-- The two tests refer to the same receiver state. The pace enclosure
tracks position and velocity. The retry enclosure also tracks the funds
available to the first command after a gap. -/
@[no_expose] def Encloses (u : ℝ) (ctrl : Playout ℝ) (k : ℕ) (b : RestartReach ℝ)
    (mem : Option (PlayMemory ℝ)) : Prop :=
  fits u ctrl.gain b.pace k mem ∧ Retry.valid b u ctrl k mem

theorem Encloses.advance {mem mem' : Option (PlayMemory ℝ)} {pos : Option ℝ}
    {b : RestartReach ℝ} (h : Encloses u ctrl k b mem) (hu : 0 ≤ u) (hu' : u < 1)
    (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (hr : playSampleStep u ctrl (Position.permits o) o.target mem k = (mem',pos)) :
    Encloses u ctrl (k+1) (b.advance u ctrl o) mem' ∧
      ((b.pace.forces u ctrl.gain o || b.forces u ctrl o) → pos.isSome) := by
  have ha := next (o := o) hu hg h.1
  have hb := Retry.nextStep (o := o) hu hu' hg h.1 h.2
  rw [hr] at ha hb
  exact ⟨⟨ha.1,hb.1⟩,fun hf => (Bool.or_eq_true_iff.mp hf).elim ha.2 hb.2⟩

theorem encloses_run (hu : 0 ≤ u) (hu' : u < 1) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (offers : ℕ → ServiceOffer ℝ) (pos : ℕ → Option ℝ) (mem : ℕ → Option (PlayMemory ℝ))
    (hz : mem 0 = none)
    (run : ∀ i, playSampleStep u ctrl (Position.permits (offers i)) (offers i).target (mem i) i =
      (mem (i+1),pos i)) (n : ℕ) :
    Encloses u ctrl n (envelope u ctrl offers n) (mem n) := by
  induction n with
  | zero =>
    rw [hz]
    exact ⟨fun _ _ _ _ he => by contradiction,fun _ _ _ _ he => by contradiction⟩
  | succ n ih => exact (ih.advance hu hu' hg (run n)).1

theorem gain_of_forces {b : RestartReach ℝ}
    (hf : b.pace.forces u ctrl.gain o || b.forces u ctrl o) :
    ctrl.gain ∈ Set.Ioc (0 : ℝ) 1 := by
  have hh : (AlgScalar.lt (0 : ℝ) ctrl.gain && AlgScalar.le ctrl.gain 1) := by
    rcases Bool.or_eq_true_iff.mp hf with ha|ha
    · exact (Bool.and_eq_true_iff.mp ha).1
    · obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp ha
      obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp ha
      exact (Bool.and_eq_true_iff.mp ha).1
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hh
  exact ⟨of_decide_eq_true hl,of_decide_eq_true hr⟩

/-- Either test suffices. The first covers every primary candidate.
The second can also certify a retry using the available jump allowance.
Both concern commands, before checking the device deadline. -/
theorem forced (hu : 0 ≤ u) (hu' : u < 1) (offers : ℕ → ServiceOffer ℝ)
    (pos : ℕ → Option ℝ) (mem : ℕ → Option (PlayMemory ℝ)) (hz : mem 0 = none)
    (run : ∀ i, playSampleStep u ctrl (Position.permits (offers i)) (offers i).target (mem i) i =
      (mem (i+1),pos i)) (n : ℕ)
    (hf : (envelope u ctrl offers n).pace.forces u ctrl.gain (offers n) ||
      (envelope u ctrl offers n).forces u ctrl (offers n)) :
    (pos n).isSome := by
  have hg := gain_of_forces hf
  exact ((encloses_run hu hu' hg offers pos mem hz run n).advance hu hu' hg (run n)).2 hf

/-- The restart guard includes the target even when startup is still
possible. The saved balance may shorten the interval on the left. -/
private theorem includes_target (b : RestartReach ℝ) (t : ℝ) (n : ℕ) :
    let r := b.restartRange u ctrl t n
    r.1 ≤ t ∧ t ≤ r.2 := by
  unfold RestartReach.restartRange
  cases b.pace.past with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some v => exact ⟨min_le_left ..,le_max_left ..⟩

/-- After a silent prefix from m, any last play is at least k-m+1
steps old. Its unspent allowance can pay for the second attempt. -/
private theorem after_silence {m : ℕ} {s : ℝ} {b : RestartReach ℝ}
    (hu : 0 ≤ u) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1) (hm : m < k)
    (h : Encloses u ctrl m b (some (i,x,v,s)))
    (ht : o.containsRange (b.restartRange u ctrl o.target (k-m))) :
    (playSampleStep u ctrl (Position.permits o) o.target (some (i,x,v,s)) k).2.isSome := by
  obtain ⟨hi,hv,⟨l,r,hp,hl,hr⟩,_⟩ := h.1 i x v s rfl
  obtain ⟨hf,ha⟩ := h.2 i x v s rfl
  have hs : Retry.above (RestartReach.lower b.adjacent b.older)
      (x+q ctrl.gain*v + ((m : ℝ)-i-1)*(1+u)) := by
    split at ha
    next he =>
      rw [he,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sub_self,zero_mul,add_zero]
      exact Retry.lower_left ha
    exact Retry.lower_right ha
  obtain ⟨z,hz,hb⟩ := hs
  let d := PaceEnvelope.radius u ctrl.gain
  let span := ((k-m+1 : ℕ) : ℝ)
  let base := max l z
  let roof := base + span*(1+u) - d
  let funds := b.funded + span*((1+u)+max 0 ctrl.jumpRefill)
  have hv' := paceBounds hg hv
  have hlow : base ≤ x+q ctrl.gain*v + ((m : ℝ)-i-1)*(1+u) := max_le hl hb
  have hgap : i+1 < k := by omega
  have hfast : span*(1+u) ≤ ((k-i : ℕ) : ℝ)*(1+u) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (add_nonneg zero_le_one hu)
  unfold RestartReach.restartRange at ht
  rw [hp] at ht
  dsimp only at ht
  rw [hz] at ht
  apply (playSampleStep_resume_iff _ _ _ _ _ _ _ _ hgap.ne').mpr
  refine retry_ok (o := o) (a := min o.target (max roof funds))
    (z := max o.target (r+d+(1+u))) ht (min_le_left ..) ?_ (le_max_left ..) ?_ ctrl.lagFrames
  · refine (min_le_right ..).trans (max_le ?_ ?_)
    · refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤ jumpRoom ctrl s (k-i) from
        add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (Nat.cast_nonneg _))))
      unfold roof span d
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hm.le,Nat.cast_sub (hi.trans hm).le]
      linarith only [hlow,hv'.2]
    · change funds ≤ x+((k-i : ℕ) : ℝ)*(1+u) +
        (max 0 s + max 0 ctrl.jumpRefill * ((k-i : ℕ) : ℝ))
      unfold funds
      unfold span at hfast ⊢
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hm.le,Nat.cast_sub (hi.trans hm).le] at hfast ⊢
      linarith only [hf,hfast]
  · refine (add_le_add ?_ le_rfl).trans (le_max_right ..)
    unfold d
    linarith only [hr,hv'.1]

private theorem resolves {m : ℕ} {mem : Option (PlayMemory ℝ)} {b : RestartReach ℝ}
    (hu : 0 ≤ u) (h : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1 → Encloses u ctrl m b mem)
    (hf : b.resolves u ctrl o (k-m)) :
    (playSampleStep u ctrl (Position.permits o) o.target mem k).2.isSome := by
  simp only [RestartReach.resolves,Bool.and_eq_true_iff] at hf
  obtain ⟨⟨⟨hn,hg⟩,hg'⟩,ht⟩ := hf
  have hm := show m < k from by have : 0 < k-m := of_decide_eq_true hn; omega
  have hg₁ : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1 := ⟨of_decide_eq_true hg,of_decide_eq_true hg'⟩
  cases mem with
  | some p =>
    obtain ⟨i,x,v,s⟩ := p
    exact after_silence hu hg₁ hm (h hg₁) ht
  | none =>
    let r := b.restartRange u ctrl o.target (k-m)
    have hb := includes_target (u := u) (ctrl := ctrl) b o.target (k-m)
    obtain ⟨hn,ha⟩ := guarded (o := o) (lo := r.1) (hi := r.2) ht
    have hg := ha _ hb.1 hb.2
    have he : AlgScalar.lt o.target s0 ≠ true := fun he =>
      (hn.trans hb.1).not_gt (of_decide_eq_true he)
    simp only [playSampleStep,ite_eq_right he,hg,↓reduceIte,Option.isSome_some]

/-- Replay the feedback enclosure only once. This second counter saves
its value at interval boundaries and requires no issued positions. -/
def series (u : ℝ) (ctrl : Playout ℝ) (offers : ℕ → ServiceOffer ℝ) : ℕ → RestartSeries ℝ
  | 0 => .initial
  | k+1 =>
    let b := envelope u ctrl offers k
    let f := b.pace.forces u ctrl.gain (offers k) || b.forces u ctrl (offers k)
    (series u ctrl offers k).step u ctrl (offers k) k f (envelope u ctrl offers (k+1))

/-- Each forced slot closes an interval, even just after another close. -/
private theorem forced_le_series (u : ℝ) (ctrl : Playout ℝ) (offers : ℕ → ServiceOffer ℝ) (n : ℕ) :
    (∑ k ∈ range n, ((envelope u ctrl offers k).pace.forces u ctrl.gain (offers k) ||
      (envelope u ctrl offers k).forces u ctrl (offers k)).toNat) ≤ (series u ctrl offers n).count := by
  induction n with
  | zero => rw [sum_range_zero]; exact Nat.zero_le _
  | succ k ih =>
    rw [sum_range_succ,series]
    dsimp only [RestartSeries.step]
    split
    · exact Nat.add_le_add ih (Bool.toNat_le _)
    next h =>
      rw [Bool.or_eq_true_iff,not_or] at h
      rw [Bool.eq_false_iff.mpr h.1,Bool.toNat_false,add_zero]
      exact ih

/-- At equality all remaining memory is covered by the saved snapshot.
If there has been a play since the snapshot the count has slack, and
the next close can spend it without assuming a play in that slot. -/
private theorem series_le (hu : 0 ≤ u) (hu' : u < 1)
    (offers : ℕ → ServiceOffer ℝ) (pos : ℕ → Option ℝ) (mem : ℕ → Option (PlayMemory ℝ))
    (hz : mem 0 = none)
    (run : ∀ i, playSampleStep u ctrl (Position.permits (offers i)) (offers i).target (mem i) i =
      (mem (i+1),pos i)) (n : ℕ) :
    (series u ctrl offers n).count ≤ ∑ i ∈ range n, (pos i).isSome.toNat := by
  let paid (k : ℕ) := ∑ i ∈ range k, (pos i).isSome.toNat
  let valid (k : ℕ) (a : RestartSeries ℝ) :=
    a.count ≤ paid k ∧ (a.count = paid k → ctrl.gain ∈ Set.Ioc (0 : ℝ) 1 →
      Encloses u ctrl a.start a.saved (mem k))
  suffices valid n (series u ctrl offers n) from this.1
  induction n with
  | zero => exact ⟨Nat.zero_le _,fun _ hg => encloses_run hu hu' hg offers pos mem hz run 0⟩
  | succ k ih =>
    let a := series u ctrl offers k
    have ha : a.count ≤ paid k := ih.1
    have hp : paid (k+1) = paid k + (pos k).isSome.toNat := sum_range_succ ..
    rw [series]
    dsimp only [RestartSeries.step]
    split
    next hf =>
      refine ⟨?_,fun _ hg => encloses_run hu hu' hg offers pos mem hz run (k+1)⟩
      change a.count + 1 ≤ paid (k+1)
      rw [hp]
      rcases ha.eq_or_lt with he|he
      · have hs : (pos k).isSome := by
          rcases Bool.or_eq_true_iff.mp hf with h|h
          · exact forced hu hu' offers pos mem hz run k h
          have hb := resolves (o := offers k) (k := k) hu (ih.2 he) h
          rw [run k] at hb
          exact hb
        rw [hs,Bool.toNat_true,he]
      exact (Nat.succ_le_of_lt he).trans (Nat.le_add_right ..)
    refine ⟨by rw [hp]; exact ha.trans (Nat.le_add_right ..),?_⟩
    intro he hg
    rw [hp] at he
    cases hs : pos k with
    | some x =>
      rw [hs,Option.isSome_some,Bool.toNat_true] at he
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le ha)) he)
    | none =>
      have hm := (playSampleStep_props (ctrl := ctrl) hu (Position.permits (offers k))
        (offers k).target (mem k) k).1
      rw [run k,hs] at hm
      rw [show mem (k+1) = mem k from hm]
      rw [hs,Option.isSome_none,Bool.toNat_false,add_zero] at he
      exact ih.2 he hg

end Feedback

namespace Cone

variable (u g : ℝ) (offers : ℕ → ServiceOffer ℝ)
local notation "d" => PaceEnvelope.radius u g
local notation "lag" => (d + (d + d))
local notation "fast" => (1 + u)
local notation "slow" => OfferCone.slow u
/-- At least one earlier target passed its own guard. -/
def started (k : ℕ) : Bool := (List.range k).any fun i =>
  (offers i).containsRange ((offers i).target,(offers i).target)

local notation "origin" i:max => OfferCone.entry (started offers i) d (offers i)

/-- Total allowance from the offers strictly between slots i and k. -/
def travel (i k : ℕ) : ℝ :=
  ∑ j ∈ Ico (i+1) k, OfferCone.rise u (offers j)

/-- The two running extrema used by the native evaluator. -/
def history : ℕ → Option (ℝ × ℝ)
  | 0 => none
  | k+1 => OfferCone.add (history k) u g (offers k)

/-- A condition on the current offer and individual earlier offers.
Each comparison uses slot separation and the intervening target checks.
No previous command, speed or restart balance enters the test. -/
def clear (k : ℕ) : Prop :=
  g ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ l h,
    l ≤ (offers k).target - lag ∧ (offers k).target + lag ≤ h ∧
    (offers k).containsRange (l - d,h + d) ∧
    ∀ i < k, ∀ a b, origin i = some (a,b) →
      l ≤ a + fast * ((k : ℝ) - i) ∧ b + travel u offers i k + slow ≤ h

private def inside (l h : ℝ) (s : Option (ℝ × ℝ)) : Prop :=
  ∀ a b, s = some (a,b) → l ≤ a ∧ b ≤ h

private theorem merge (l h : ℝ) (s t : Option (ℝ × ℝ)) :
    inside l h (PaceEnvelope.merge s t) ↔ inside l h s ∧ inside l h t := by
  rcases s with _ | ⟨a,b⟩ <;> rcases t with _ | ⟨x,y⟩ <;>
    simp [inside,PaceEnvelope.merge]
  change l ≤ min a x ∧ max b y ≤ h ↔ _
  rw [le_min_iff,max_le_iff,and_and_and_comm]

private theorem start_step (k : ℕ) (s : Option (ℝ × ℝ)) :
    (OfferCone.add s u g (offers k)).isSome =
      (s.isSome || (offers k).containsRange ((offers k).target,(offers k).target)) := by
  rcases s with _ | ⟨l,h⟩
  · simp only [OfferCone.add,OfferCone.entry,Option.isSome_none,Bool.false_eq_true,ite_false]
    cases (offers k).containsRange ((offers k).target,(offers k).target) <;> rfl
  · have hs (z : Option (ℝ × ℝ)) :
        (PaceEnvelope.merge (some (l+fast,h+OfferCone.rise u (offers k))) z).isSome = true := by
      rcases z with _ | ⟨a,b⟩ <;> rfl
    exact hs _

theorem history_started (k : ℕ) : (history u g offers k).isSome = started offers k := by
  induction k with
  | zero => simp [history,started]
  | succ k ih =>
    rw [history,start_step,ih]
    simp [started,List.range_succ]

private theorem inside_some (l h x y : ℝ) :
    inside l h (some (x,y)) ↔ l ≤ x ∧ y ≤ h :=
  ⟨fun f => f x y rfl,fun he _ _ eq => by cases eq; exact he⟩

private theorem shifted (l h : ℝ) (o : ServiceOffer ℝ) (s : Option (ℝ × ℝ)) :
    inside l h (s.map fun (x,y) => (sAdd x (sAdd s1 u),sAdd y (OfferCone.rise u o))) ↔
    inside (l-fast) (h-OfferCone.rise u o) s := by
  rcases s with _ | ⟨x,y⟩
  · simp [inside]
  rw [Option.map_some,inside_some,inside_some]
  change l ≤ x+fast ∧ y + OfferCone.rise u o ≤ h ↔ _
  rw [sub_le_iff_le_add,le_sub_iff_add_le]

private theorem history_iff (k : ℕ) (l h : ℝ) :
    inside l h (history u g offers k) ↔ ∀ i < k, ∀ a b, origin i = some (a,b) →
      l ≤ a + fast * ((k : ℝ) - i - 1) ∧ b + travel u offers i k ≤ h := by
  induction k generalizing l h with
  | zero => simp [history,inside]
  | succ k ih =>
    rw [history,OfferCone.add,history_started,merge,shifted,ih,Nat.forall_lt_succ_right]
    refine and_congr ?_ ?_
    · refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun x =>
        forall_congr' fun y => forall_congr' fun _ => ?_
      rw [travel,travel,Finset.sum_Ico_succ_top (Nat.succ_le_of_lt hi),Nat.cast_succ,
        sub_le_iff_le_add,le_sub_iff_add_le,← add_assoc y]
      rw [show x + fast * ((k : ℝ) - i - 1) + fast =
        x + fast * ((k : ℝ) + 1 - i - 1) by ring]
    have he : travel u offers k (k+1) = 0 := by simp [travel]
    simp only [inside,he,add_zero,Nat.cast_succ,
      show (k : ℝ)+1-k-1=0 by ring,mul_zero]

private theorem contains_mono {o : ServiceOffer ℝ} {l h x y : ℝ}
    (ho : o.containsRange (l,h)) (hl : l ≤ x) (hh : y ≤ h) :
    o.containsRange (x,y) := by
  obtain ⟨hn,hb⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨b,hb,ht⟩ := List.any_eq_true.mp hb
  obtain ⟨hlr,hc⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hlr
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (le_trans (of_decide_eq_true hn) hl),
    List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (le_trans (of_decide_eq_true ha) hl),
        decide_eq_true (hh.trans (of_decide_eq_true he))⟩,?_⟩⟩⟩
  cases e : b.cut with
  | none => rfl
  | some z =>
    rw [e] at hc
    exact decide_eq_true (lt_of_le_of_lt hh (of_decide_eq_true hc))

private theorem translated (l h : ℝ) (k : ℕ) :
    inside (l-fast) (h-slow) (history u g offers k) ↔
    ∀ i < k, ∀ a b, origin i = some (a,b) →
      l ≤ a + fast * ((k : ℝ) - i) ∧ b + travel u offers i k + slow ≤ h := by
  rw [history_iff]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun a =>
    forall_congr' fun b => forall_congr' fun _ => ?_
  rw [sub_le_iff_le_add,le_sub_iff_add_le]
  rw [show a + fast * ((k : ℝ) - i - 1) + fast = a + fast * ((k : ℝ) - i) by ring]

private theorem test_iff (o : ServiceOffer ℝ) (s : Option (ℝ × ℝ)) :
    OfferCone.forces s u g o ↔
    g ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ l h,
      l ≤ o.target - lag ∧ o.target + lag ≤ h ∧ o.containsRange (l-d,h+d) ∧
      inside (l-fast) (h-slow) s := by
  unfold OfferCone.forces
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  have price : (AlgScalar.lt s0 g = true ∧ AlgScalar.le g s1 = true) ↔
      g ∈ Set.Ioc (0 : ℝ) 1 :=
    and_congr decide_eq_true_iff decide_eq_true_iff
  rw [price]
  refine and_congr_right fun _ => ?_
  rcases s with _ | ⟨a,b⟩
  · change o.containsRange (o.target-lag-d,o.target+lag+d) ↔ _
    refine ⟨fun ht => ⟨_,_,le_rfl,le_rfl,ht,by simp [inside]⟩,?_⟩
    rintro ⟨l,h,hl,hh,hb,_⟩
    exact contains_mono hb (sub_le_sub_right hl _) (add_le_add hh le_rfl)
  change o.containsRange (min (o.target-lag) (a+fast) - d,
    max (o.target+lag) (b+slow) + d) ↔ _
  constructor
  · intro ht
    refine ⟨_,_,min_le_left ..,le_max_left ..,ht,?_⟩
    rintro x y he
    cases he
    exact ⟨sub_le_iff_le_add.mpr (min_le_right ..),le_sub_iff_add_le.mpr (le_max_right ..)⟩
  rintro ⟨l,h,hl,hh,hb,hi⟩
  have he := hi a b rfl
  exact contains_mono hb (sub_le_sub_right (le_min hl (sub_le_iff_le_add.mp he.1)) _)
    (add_le_add (max_le hh (le_sub_iff_add_le.mp he.2)) le_rfl)

theorem test_gain {o : ServiceOffer ℝ} {s : Option (ℝ × ℝ)}
    (ht : OfferCone.forces s u g o) : g ∈ Set.Ioc (0 : ℝ) 1 :=
  ((test_iff u g ..).mp ht).1

theorem radius_nonneg (hu : 0 ≤ u) (hg : g ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ d := by
  rw [Feedback.radius_eq hg]
  exact mul_nonneg (Feedback.q_nonneg hg) hu

theorem target_of_test (hd : 0 ≤ d) {o : ServiceOffer ℝ} {s : Option (ℝ × ℝ)}
    (ht : OfferCone.forces s u g o) : o.containsRange (o.target,o.target) := by
  obtain ⟨_,l,h,hl,hh,hb,_⟩ := (test_iff u g ..).mp ht
  exact contains_mono hb (by linarith only [hl,hd]) (by linarith only [hh,hd])

theorem test_inside {o : ServiceOffer ℝ} {s t : Option (ℝ × ℝ)}
    (hi : Enclosed 0 s t) (ht : OfferCone.forces t u g o) : OfferCone.forces s u g o := by
  obtain ⟨hg,l,h,hl,hh,hb,hx⟩ := (test_iff u g ..).mp ht
  refine (test_iff u g ..).mpr ⟨hg,l,h,hl,hh,hb,fun x y he => ?_⟩
  obtain ⟨⟨a,b⟩,ha,hl',hh'⟩ := hi (x,y) he
  rw [add_zero] at hl' hh'
  exact ⟨(hx a b ha).1.trans hl',hh'.trans (hx a b ha).2⟩

/-- The streaming test implements the comparisons with individual
earlier offers exactly. No search over earlier commands is needed. -/
theorem forces_iff (k : ℕ) :
    OfferCone.forces (history u g offers k) u g (offers k) ↔ clear u g offers k := by
  simp_rw [test_iff,translated]
  rfl

/-- Besides covering the most recent position, keep enough range for
a restart from one position earlier. -/
private def bounds (l h : ℝ) (a : PaceEnvelope ℝ) : Prop :=
  inside l h a.past ∧ ∀ z, a.older = some z → z + fast ≤ h + slow

theorem slow_step : 1-u ≤ slow ∧ fast ≤ slow + slow := by
  change 1-u ≤ max (1-u) (fast/(1+1)) ∧ fast ≤ slow + slow
  have hs : fast/(1+1) ≤ slow := le_max_right ..
  exact ⟨le_max_left ..,by linarith only [hs]⟩

/-- Count failed target checks strictly between two requests. A failed
check may still produce a different playable position. -/
def rejected (i k : ℕ) :=
  ((Ico (i+1) k).filter fun j =>
    (offers j).containsRange ((offers j).target,(offers j).target) = false).card

/-- Exact improvement over allowing every intervening target to pass.
It depends on the separation and the count of rejected targets, without
any condition on whether the receiver actually played those slots. -/
theorem travel_eq (i k : ℕ) (hi : i < k) :
    travel u offers i k + slow =
      slow * ((k : ℝ) - i) - (slow + slow - fast) * rejected offers i k := by
  have step (j : ℕ) : OfferCone.rise u (offers j) = slow -
      if (offers j).containsRange ((offers j).target,(offers j).target) = false
        then slow + slow - fast else 0 := by
    unfold OfferCone.rise
    cases (offers j).containsRange ((offers j).target,(offers j).target) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      change fast - slow = _
      ring
  rw [travel,sum_congr rfl (fun j _ => step j),sum_sub_distrib,← sum_filter,sum_const,sum_const,
    Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (Nat.succ_le_of_lt hi),Nat.cast_succ]
  unfold rejected
  simp only [nsmul_eq_mul]
  ring

theorem travel_le (i k : ℕ) (hi : i < k) :
    travel u offers i k + slow ≤ slow * ((k : ℝ) - i) := by
  rw [travel_eq u offers i k hi]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (slow_step u).2) (Nat.cast_nonneg _))

/-- A rejected target reduces the upper advance. Together with the
advance at the next test it must still cover a full restart step. -/
theorem rise_bounds (hu : 0 ≤ u) (o : ServiceOffer ℝ) :
    0 ≤ OfferCone.rise u o ∧ fast ≤ OfferCone.rise u o + slow ∧ OfferCone.rise u o ≤ slow := by
  have hf : slow ≤ fast := by
    change max (1-u) (fast/(1+1)) ≤ fast
    exact max_le (by linarith only [hu]) (by linarith only [hu])
  have hs := (slow_step u).2
  unfold OfferCone.rise
  split
  · exact ⟨by linarith only [hs,hu],hs,le_rfl⟩
  change 0 ≤ fast-slow ∧ fast ≤ fast-slow+slow ∧ fast-slow ≤ slow
  exact ⟨sub_nonneg.mpr hf,(sub_add_cancel _ _).ge,sub_le_iff_le_add.mpr hs⟩

private theorem predict_bounds {l h y : ℝ} {a : PaceEnvelope ℝ}
    (hb : bounds u (l-fast) (h-slow) a) (hd : 0 ≤ d)
    (hl : l ≤ y-lag) (hh : y+lag ≤ h) :
    l ≤ (a.predict u d y).1 ∧ (a.predict u d y).2 ≤ h := by
  rcases e : a.past with _ | ⟨x,z⟩
  · simp only [PaceEnvelope.predict,e]
    constructor <;> linarith only [hl,hh,hd]
  obtain ⟨hx,hz⟩ := hb.1 x z e
  have hlow := le_min hl (sub_le_iff_le_add.mp hx)
  have hadj : z + (1-u) ≤ h := by linarith only [hz,(slow_step u).1]
  unfold PaceEnvelope.predict
  rw [e]
  cases ho : a.older with
  | none => exact ⟨hlow,max_le hh hadj⟩
  | some w =>
    have hgap := hb.2 w ho
    rw [sub_add_cancel] at hgap
    exact ⟨hlow,max_le hh (max_le hadj hgap)⟩

private theorem advance {l h : ℝ} {a : PaceEnvelope ℝ} {s : Bool} {o : ServiceOffer ℝ}
    (hu : 0 ≤ u) (hb : bounds u (l-fast) (h-OfferCone.rise u o) a) (hd : 0 ≤ d)
    (early : s = false → a.past = none)
    (he : inside l h (OfferCone.entry s d o)) :
    bounds u l h (a.advance u g o) := by
  obtain ⟨hn,hs,_⟩ := rise_bounds u hu o
  simp only [bounds,PaceEnvelope.advance,merge]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases e : a.past with _ | ⟨x,z⟩
    · exact fun _ _ he => by contradiction
    rintro _ _ eq
    cases eq
    obtain ⟨hx,hz⟩ := hb.1 x z e
    exact ⟨sub_le_iff_le_add.mp hx,hz.trans (sub_le_self _ hn)⟩
  · cases s with
    | false =>
      have ha := early rfl
      simp only [ha,Option.isNone_none,↓reduceIte,PaceEnvelope.predict]
      exact he
    | true =>
      cases good : o.containsRange (o.target,o.target) with
      | true =>
        simp only [↓reduceIte]
        rintro x z eq
        simp only [OfferCone.entry,OfferCone.source,good,↓reduceIte] at he
        simp only [OfferCone.rise,good,↓reduceIte] at hb
        have ho := he _ _ rfl
        have hp := predict_bounds u g hb hd ho.1 ho.2
        rw [Option.some.inj eq] at hp
        exact hp
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        split
        · exact fun _ _ eq => by contradiction
        simp only [OfferCone.entry,OfferCone.source,good,Bool.false_eq_true,↓reduceIte] at he
        cases hc : o.bands.foldl (ServiceBand.includePast s0 0) none with
        | none => exact fun _ _ eq => by contradiction
        | some v =>
          rw [hc] at he
          obtain ⟨hl,hh⟩ := he _ _ rfl
          rintro _ _ eq
          cases eq
          exact ⟨hl,(min_le_left ..).trans hh⟩
  · rcases e : a.past with _ | ⟨x,z⟩
    · exact fun _ he => by contradiction
    rintro _ eq
    cases eq
    change z + fast ≤ h + slow
    linarith only [(hb.1 x z e).2,hs]

private theorem invariant (ctrl : Playout ℝ) (hu : 0 ≤ u)
    (hd : 0 ≤ PaceEnvelope.radius u ctrl.gain) (k : ℕ) :
    (started offers k = false → (Feedback.envelope u ctrl offers k).pace.past = none) ∧
      ∀ l h, inside l h (history u ctrl.gain offers k) →
        bounds u l h (Feedback.envelope u ctrl offers k).pace := by
  induction k with
  | zero =>
    exact ⟨fun _ => rfl,fun _ _ _ => ⟨fun _ _ he => by contradiction,
      fun _ he => by contradiction⟩⟩
  | succ k ih =>
    refine ⟨?_,fun l h ht => ?_⟩
    · have hs : started offers (k+1) = (started offers k ||
          (offers k).containsRange ((offers k).target,(offers k).target)) := by
        simp [started,List.range_succ]
      rw [hs,Bool.or_eq_false_iff]
      rintro ⟨h₀,h₁⟩
      change ((Feedback.envelope u ctrl offers k).pace.advance u ctrl.gain (offers k)).past = none
      simp only [PaceEnvelope.advance,ih.1 h₀,h₁,Bool.false_eq_true,↓reduceIte,
        Option.isNone_none,Option.map_none]
      rfl
    rw [history,OfferCone.add,history_started,merge,shifted] at ht
    exact advance u ctrl.gain hu (ih.2 _ _ ht.1) hd ih.1 ht.2

/-- The comparison using only offer separations suffices for the primary
command test. In particular no accuracy of the clock estimate is assumed. -/
theorem clear_forces (ctrl : Playout ℝ) (hu : 0 ≤ u) {k : ℕ}
    (hc : clear u ctrl.gain offers k) :
    (Feedback.envelope u ctrl offers k).pace.forces u ctrl.gain (offers k) := by
  obtain ⟨hg,l,h,hl,hh,hb,ht⟩ := hc
  have hd : 0 ≤ PaceEnvelope.radius u ctrl.gain := by
    rw [Feedback.radius_eq hg]
    exact mul_nonneg (Feedback.q_nonneg hg) hu
  have hb' := (invariant u offers ctrl hu hd k).2 _ _ ((translated u ctrl.gain offers l h k).mpr ht)
  have hp := predict_bounds u ctrl.gain hb' hd hl hh
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true hg.1,decide_eq_true hg.2⟩,
    contains_mono hb (sub_le_sub_right hp.1 _) (add_le_add hp.2 le_rfl)⟩

/-! ### Charging a finite history

A trial interval can forget old constraints. If it fails to enclose
the full history, the larger endpoint error pays for one false claim
and shrinks by the recovery step, except for the explicit reset debit.
This potential argument needs no stationary initial state. -/

section Window
open OfferCone

private def deficit (b : ℝ × ℝ) (s : Option (ℝ × ℝ)) : ℝ :=
  s.elim 0 (OfferCone.excess b)

private theorem deficit_le {b : ℝ × ℝ} {s : Option (ℝ × ℝ)} {v : ℝ} :
    deficit b s ≤ v ↔ 0 ≤ v ∧ inside (b.1-v) (b.2+v) s := by
  rcases s with _ | ⟨l,h⟩
  · simp [deficit,inside]
  rw [inside_some]
  change max 0 (max (b.1-l) (h-b.2)) ≤ v ↔ _
  rw [max_le_iff,max_le_iff,sub_le_comm (a := b.1),sub_le_iff_le_add' (a := h)]

private theorem deficit_spec (b : ℝ × ℝ) (s : Option (ℝ × ℝ)) :
    0 ≤ deficit b s ∧ inside (b.1-deficit b s) (b.2+deficit b s) s :=
  deficit_le.mp le_rfl

private theorem includes (s z : Option (ℝ × ℝ)) (a : ℝ × ℝ) :
    let b := (PaceEnvelope.merge s z).getD a
    inside b.1 b.2 s ∧ inside b.1 b.2 z := by
  dsimp only
  rw [← merge]
  rcases PaceEnvelope.merge s z with _ | ⟨l,h⟩ <;> simp [inside]

private theorem window_step (w : Window ℝ) (o : ServiceOffer ℝ) (step : ℝ) (e : Option ℝ) :
    let (y,fee) := w.advance u g step o e
    0 ≤ fee ∧ y.bounds.1 ≤ w.bounds.1 + (fast-step) + fee ∧
      w.bounds.2 + (rise u o + step) ≤ y.bounds.2 + fee ∧
      inside y.bounds.1 y.bounds.2 (source d o) := by
  let old := (w.bounds.1+(fast-step),w.bounds.2+(rise u o+step))
  cases e with
  | none =>
    have h := includes (some old) (source d o) old
    have ht := h.1 _ _ rfl
    exact ⟨le_rfl,ht.1.trans (le_of_eq (add_zero _).symm),
      ht.2.trans (le_of_eq (add_zero _).symm),h.2⟩
  | some x =>
    let s := w.recent.map fun b => (b.1+(fast-step),b.2+(rise u o+step))
    let next := (PaceEnvelope.merge s (source d o)).getD (x,x)
    have hc := deficit_spec next (some old)
    have hh := hc.2 _ _ rfl
    exact ⟨hc.1,sub_le_iff_le_add.mp hh.1,hh.2,(includes s (source d o) (x,x)).2⟩

private theorem entry_inside {l h : ℝ} {o : ServiceOffer ℝ} (hd : 0 ≤ d)
    (hs : inside l h (source d o)) (b : Bool) : inside l h (entry b d o) := by
  cases b with
  | true => exact hs
  | false =>
    simp only [entry,Bool.false_eq_true,ite_false]
    split
    next ht =>
      rw [source,ite_eq_left ht] at hs
      have ha : l ≤ o.target - lag ∧ o.target + lag ≤ h := hs _ _ rfl
      exact (inside_some ..).mpr ⟨by linarith only [hd,ha],by linarith only [hd,ha]⟩
    simp [inside]

private theorem opening_eq (step : ℝ) (b : ℝ × ℝ) (s : Option (ℝ × ℝ)) :
    opening step b s = if 0 < deficit b s then step + deficit b s else 0 := by
  unfold opening
  simp only [show (AlgScalar.lt (s0 : ℝ) (s.elim s0 (OfferCone.excess b)) = true) ↔
    0 < deficit b s from decide_eq_true_iff]
  rfl

private theorem advance_opening (hd : 0 ≤ d) (w y : ℝ × ℝ) (o : ServiceOffer ℝ)
    (step fee : ℝ) (s : Option (ℝ × ℝ)) (hf : 0 ≤ fee)
    (hl : y.1 ≤ w.1 + (fast-step) + fee) (hh : w.2 + (rise u o + step) ≤ y.2 + fee)
    (hi : inside y.1 y.2 (source d o)) :
    opening step y (add s u g o) ≤ deficit w s + fee := by
  obtain ⟨hv,hs⟩ := deficit_spec w s
  let v := deficit w s
  let m := max 0 (v + fee - step)
  have hm : 0 ≤ m := le_max_left ..
  have hm' : v + fee - step ≤ m := le_max_right ..
  change inside (w.1 - v) (w.2 + v) s at hs
  have ha : deficit y (add s u g o) ≤ m := by
    rw [deficit_le,add,merge,shifted]
    refine ⟨hm,fun a b he => ?_,fun a b he => ?_⟩
    · obtain ⟨h₁,h₂⟩ := hs a b he
      exact ⟨by linarith only [hl,h₁,hm'],by linarith only [hh,h₂,hm']⟩
    obtain ⟨h₁,h₂⟩ := entry_inside u g hd hi s.isSome a b he
    exact ⟨(sub_le_self _ hm).trans h₁,h₂.trans (le_add_of_nonneg_right hm)⟩
  rw [opening_eq]
  split
  next hp =>
    have he := (le_max_iff.mp ha).resolve_left (not_le_of_gt hp)
    exact (add_comm ..).le.trans (le_sub_iff_add_le.mp he)
  exact add_nonneg hv hf

private theorem opening_step (hd : 0 ≤ d) (w : Window ℝ) (o : ServiceOffer ℝ) (step : ℝ)
    (e : Option ℝ) (s : Option (ℝ × ℝ)) :
    let (y,fee) := w.advance u g step o e
    opening step y.bounds (add s u g o) ≤ deficit w.bounds s + fee := by
  obtain ⟨hf,hl,hh,hi⟩ := window_step u g w o step e
  exact advance_opening u g hd w.bounds _ o step _ s hf hl hh hi

variable (step : ℝ) (cut : ℕ → Option ℝ)

/-- The boundary schedule and recovery margin are proof parameters.
The supplied frame anchor only matters after a window with no entries. -/
def trial : ℕ → Window ℝ
  | 0 => ⟨(0,0),none⟩
  | k+1 => ((trial k).advance u g step (offers k) (cut k)).1

local notation "trialAt" => trial u g offers step cut

def candidate (k : ℕ) := forces (some (trialAt k).bounds) u g (offers k)

/-- The candidate tests always exhibit a position in the current
guard, even if earlier requests preclude reaching it. -/
theorem permits_of_candidate {ctrl : Playout ℝ} {o : ServiceOffer ℝ} {a : RetryWindow ℝ}
    {b : ℝ × ℝ} (hu : 0 ≤ u) (hc : a.candidate u ctrl o b) :
    Position.permits o o.target := by
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · obtain ⟨hg,l,r,hl,hr,hb,_⟩ := (test_iff u ctrl.gain ..).mp h
    have hd : 0 ≤ PaceEnvelope.radius u ctrl.gain := by
      rw [Feedback.radius_eq hg]
      exact mul_nonneg (Feedback.q_nonneg hg) hu
    exact (guarded hb).2 _ (by linarith only [hl,hd]) (by linarith only [hr,hd])
  have hf := (Bool.and_eq_true_iff.mp h).2
  have hg := Feedback.gain_of_forces hf
  rcases Bool.or_eq_true_iff.mp hf with hp|hr
  · have hz : (0 : ℝ) ∈ Set.Icc (-u) u := ⟨neg_nonpos.mpr hu,hu⟩
    exact (Feedback.within hg hz (Feedback.start_box hg hu) hp).2
  have ht := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hr).1).1).2
  exact (guarded ht).2 _ le_rfl le_rfl

def debit (k : ℕ) : ℝ := ((trialAt k).advance u g step (offers k) (cut k)).2

/-- A candidate that cannot be counted using the full offer history. -/
def outside (k : ℕ) : ℕ :=
  (candidate u g offers step cut k && !forces (history u g offers k) u g (offers k)).toNat

private def outstanding (k : ℕ) :=
  opening step (trialAt k).bounds (history u g offers k)

local notation "due" => outstanding u g offers step cut
local notation "rejectedHere" => outside u g offers step cut
local notation "resetFee" => debit u g offers step cut

theorem debit_nonneg (k : ℕ) : 0 ≤ resetFee k :=
  (window_step u g (trialAt k) (offers k) step (cut k)).1

/-- Endpoint error relative to the full offer history, used only in
the proof. The finite test does not read this value. -/
@[no_expose] def displacement (k : ℕ) : ℝ :=
  deficit (trialAt k).bounds (history u g offers k)

theorem displacement_zero : displacement u g offers step cut 0 = 0 := by
  simp [displacement,deficit,history]

theorem displacement_step (hu : 0 ≤ u) (hg : g ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    displacement u g offers step cut (k+1) ≤
      RetryWindow.remaining step (displacement u g offers step cut k) (resetFee k) := by
  have hd : 0 ≤ d := by
    rw [Feedback.radius_eq hg]
    exact mul_nonneg (Feedback.q_nonneg hg) hu
  have hc : opening step (trialAt (k+1)).bounds (history u g offers (k+1)) ≤
      displacement u g offers step cut k + resetFee k :=
    opening_step u g hd (trialAt k) (offers k) step (cut k) (history u g offers k)
  rw [opening_eq] at hc
  split at hc
  · exact le_max_of_le_right (le_sub_iff_add_le'.mpr hc)
  next hn => exact (le_of_not_gt hn).trans (le_max_left ..)

private theorem forces_of_deficit {w : ℝ × ℝ} {s : Option (ℝ × ℝ)}
    {o : ServiceOffer ℝ} (he : deficit w s ≤ 0) (ha : forces (some w) u g o) :
    forces s u g o := by
  have hv := (deficit_le.mp he).2
  rw [sub_zero,add_zero] at hv
  obtain ⟨hg,l,h,hl,hr,hb,hh⟩ := (test_iff u g ..).mp ha
  have ht := hh _ _ rfl
  refine (test_iff u g ..).mpr ⟨hg,l,h,hl,hr,hb,fun a b hab => ?_⟩
  exact ⟨ht.1.trans (hv a b hab).1,(hv a b hab).2.trans ht.2⟩

theorem candidate_history (k : ℕ) (he : displacement u g offers step cut k ≤ 0)
    (ha : candidate u g offers step cut k) :
    forces (history u g offers k) u g (offers k) :=
  forces_of_deficit u g he ha

/-- At a reset the last command may have any age and any admissible
velocity. The zero funding bound discards all accumulated jump room.
The extra width covers the endpoint error at the reset itself. -/
theorem encloses_seed (ctrl : Playout ℝ) (hu : 0 ≤ u) (hg : ctrl.gain ∈ Set.Ioc (0 : ℝ) 1)
    (span k : ℕ) {mem : Option (PlayMemory ℝ)}
    (h : Feedback.Encloses u ctrl k (Feedback.envelope u ctrl offers k) mem)
    (hx : ∀ i x v s, mem = some (i,x,v,s) → 0 ≤ x)
    (he : displacement u ctrl.gain offers step cut k ≤ step * span) :
    Feedback.Encloses u ctrl k
      (RetryWindow.seed span step (trial u ctrl.gain offers step cut k).bounds).reach mem := by
  let w := (trial u ctrl.gain offers step cut k).bounds
  let l := w.1 - step * span
  let r := w.2 + step * span
  have hd : 0 ≤ PaceEnvelope.radius u ctrl.gain := by
    rw [Feedback.radius_eq hg]
    exact mul_nonneg (Feedback.q_nonneg hg) hu
  have hb : bounds u l r (Feedback.envelope u ctrl offers k).pace :=
    (invariant u offers ctrl hu hd k).2 _ _ (deficit_le.mp he).2
  constructor
  · intro i x v s hm
    obtain ⟨hi,hv,⟨a,b,hh,hl,hr⟩,_⟩ := h.1 i x v s hm
    obtain ⟨h₁,h₂⟩ := hb.1 a b hh
    exact ⟨hi,hv,⟨l,r,rfl,h₁.trans hl,hr.trans h₂⟩,fun _ => ⟨r,rfl,hr.trans h₂⟩⟩
  intro i x v s hm
  obtain ⟨hi,_,⟨a,b,hh,hl,_⟩,_⟩ := h.1 i x v s hm
  have hlo := (hb.1 a b hh).1.trans hl
  constructor
  · have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hi
    exact add_nonneg (add_nonneg (hx i x v s hm) (le_max_left ..))
      (mul_nonneg (by linarith only [hi']) (le_max_left ..))
  split
  next hk =>
    rw [hk,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sub_self,zero_mul,add_zero] at hlo
    exact ⟨l,rfl,hlo⟩
  exact ⟨l,rfl,hlo⟩

private theorem rejected_le (hp : 0 < step) (k : ℕ) :
    step * rejectedHere k + deficit (trialAt k).bounds (history u g offers k) ≤ due k := by
  rw [outstanding,opening_eq]
  split
  · exact add_le_add (mul_le_of_le_one_right hp.le (Nat.cast_le_one.mpr
      (Bool.toNat_le _))) le_rfl
  next h =>
    have he := le_of_not_gt h
    have hfalse : rejectedHere k = 0 := by
      unfold outside
      by_cases ha : candidate u g offers step cut k
      · simp [candidate_history u g offers step cut k he ha]
      simp [ha]
    rw [hfalse,Nat.cast_zero,mul_zero,zero_add]
    exact he

/-- Pay at most one missed-sample price per false candidate. Include the
opening potential only on a suffix, even with repeated history resets. -/
theorem window_losses (hu : 0 ≤ u) (hp : 0 < step) (a n : ℕ) :
    step * (∑ i ∈ range n, rejectedHere (a+i) : ℕ) ≤
      opening step (trialAt a).bounds (history u g offers a) +
        ∑ i ∈ range n, resetFee (a+i) := by
  have hdue (j : ℕ) : 0 ≤ due j := by
    rw [outstanding,opening_eq]
    split
    · exact add_nonneg hp.le (deficit_spec ..).1
    exact le_rfl
  by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
  · have hd : 0 ≤ d := by
      rw [Feedback.radius_eq hg]
      exact mul_nonneg (Feedback.q_nonneg hg) hu
    have main : step * (∑ i ∈ range n, rejectedHere (a+i) : ℕ) + due (a+n) ≤
        due a + ∑ i ∈ range n, resetFee (a+i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hs : due (a+n+1) ≤ deficit (trialAt (a+n)).bounds (history u g offers (a+n)) +
            resetFee (a+n) :=
          opening_step u g hd (trialAt (a+n)) (offers (a+n)) step (cut (a+n))
            (history u g offers (a+n))
        rw [sum_range_succ,sum_range_succ,Nat.cast_add,mul_add,← add_assoc a n 1]
        linarith only [hs,ih,rejected_le u g offers step cut hp (a+n)]
    exact (le_add_of_nonneg_right (hdue (a+n))).trans main
  have hz (k : ℕ) : rejectedHere k = 0 := by
    have hn : ¬forces (some (trialAt k).bounds) u g (offers k) := fun h =>
      hg ((test_iff u g ..).mp h).1
    simp [outside,candidate,hn]
  simp only [hz,sum_const_zero,Nat.cast_zero,mul_zero]
  exact add_nonneg (hdue a) (sum_nonneg fun _ _ => debit_nonneg ..)

/-- At startup there is no inherited error. No history correction can
cost more slots than the number of candidates in the first place. -/
theorem prefix_losses (hu : 0 ≤ u) (hp : 0 < step) (n : ℕ) :
    ((∑ k ∈ range n, rejectedHere k : ℕ) : ℝ) ≤
      min ((∑ k ∈ range n, (candidate u g offers step cut k).toNat : ℕ) : ℝ)
        ((∑ k ∈ range n, resetFee k) / step) := by
  refine le_min (Nat.cast_le.mpr (sum_le_sum fun k _ => ?_)) ?_
  · unfold outside
    cases candidate u g offers step cut k <;> simp [Bool.toNat_le]
  have h := window_losses u g offers step cut hu hp 0 n
  rw [le_div_iff₀ hp,mul_comm]
  have hz : opening step (trialAt 0).bounds (history u g offers 0) = 0 := by
    rw [opening_eq]
    simp [history,deficit]
  simpa only [hz,zero_add] using h

/-- After two boundaries the test uses only the intervening offers
and those since the last boundary. The two streams can even have
different schedules and fallback positions up to the first boundary. -/
theorem two_resets (other : ℕ → ServiceOffer ℝ) (alt : ℕ → Option ℝ)
    {i j k : ℕ} (hi : i < j) (hj : j < k) (ha : (cut i).isSome) (hb : (alt i).isSome)
    (hc : (cut j).isSome)
    (agree : ∀ m, i < m → m < k → offers m = other m ∧ cut m = alt m) :
    trialAt k = trial u g other step alt k := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hc
  have hr (m : ℕ) (hm : i+1 ≤ m) (hm' : m ≤ j) :
      (trialAt m).recent = (trial u g other step alt m).recent := by
    induction m, hm using Nat.le_induction with
    | base => rw [trial,trial,hx,hy]; rfl
    | succ m him ih =>
      obtain ⟨ho,he⟩ := agree m him (by omega)
      rw [trial,trial,ho,he]
      cases alt m <;> simp only [Window.advance,ih (by omega)]
  have same (m : ℕ) (hm : j+1 ≤ m) (hm' : m ≤ k) :
      trialAt m = trial u g other step alt m := by
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨ho,he⟩ := agree j hi hj
      rw [trial,trial,ho,← he,hz]
      simp only [Window.advance,hr j hi le_rfl]
    | succ m hjm ih =>
      obtain ⟨ho,he⟩ := agree m (by omega) (by omega)
      rw [trial,trial,ho,he,ih (by omega)]
  exact same k hj le_rfl

section Motion
variable (proposal : ℕ → Option (ℝ × ℝ))

local notation "refAt" => reference u g offers proposal
local notation "prior" => history u g offers

/-- A local guard test. Its count must be corrected for changes of
reference before it can be used to certify any playback. -/
def proposed (k : ℕ) := forces (refAt k) u g (offers k)

def unsupported (k : ℕ) : ℕ :=
  (proposed u g offers proposal k && !forces (prior k) u g (offers k)).toNat

def inherited (k : ℕ) : ℝ := (refAt k).elim 0 fun b => opening step b (prior k)

local notation "changeAt" => movement u g offers step proposal
local notation "rejectedAt" => unsupported u g offers proposal
local notation "owedAt" => inherited u g offers step proposal

private theorem empty_band (k : ℕ) (he : refAt (k+1) = none) :
    refAt k = none ∧ source d (offers k) = none := by
  rw [reference,guideBand] at he
  revert he
  cases proposal k <;> cases refAt k <;> cases source d (offers k) <;>
    simp [Option.or,PaceEnvelope.merge]

theorem no_history (k : ℕ) (he : refAt k = none) : prior k = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ha := empty_band u g offers proposal k he
    have hn : ¬ (offers k).containsRange ((offers k).target,(offers k).target) := by
      intro ht
      have hs := ha.2
      rw [source,ite_eq_left ht] at hs
      contradiction
    rw [history,ih ha.1]
    simp [add,entry,hn,PaceEnvelope.merge]

private theorem movement_nonneg (k : ℕ) : 0 ≤ changeAt k := by
  unfold movement motionFee
  split
  · exact le_max_left ..
  exact le_rfl

private theorem inherited_nonneg (hp : 0 < step) (k : ℕ) : 0 ≤ owedAt k := by
  unfold inherited
  cases refAt k with
  | none => exact le_rfl
  | some b =>
    rw [Option.elim_some,opening_eq]
    split
    · exact add_nonneg hp.le (deficit_spec ..).1
    exact le_rfl

private theorem movement_step (hd : 0 ≤ d) (hp : 0 < step) (k : ℕ) :
    step * rejectedAt k + owedAt (k+1) ≤ owedAt k + changeAt k := by
  have empty (h : refAt k = none) : rejectedAt k = 0 := by
    simp [unsupported,proposed,h,no_history u g offers proposal k h]
  by_cases hn : refAt (k+1) = none
  · have h := (empty_band u g offers proposal k hn).1
    rw [empty h,Nat.cast_zero,mul_zero,zero_add]
    exact (show owedAt (k+1) = 0 by simp [inherited,hn]).le.trans
      (add_nonneg (inherited_nonneg u g offers step proposal hp k) (movement_nonneg ..))
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hn
  have hs : inside y.1 y.2 (source d (offers k)) := by
    rw [reference,guideBand] at hy
    refine ((merge y.1 y.2 ((proposal k).or (refAt k)) (source d (offers k))).mp ?_).2
    rw [hy,inside_some]
    exact ⟨le_rfl,le_rfl⟩
  have nextDue : owedAt (k+1) = opening step y (add (prior k) u g (offers k)) := by
    rw [inherited,hy,Option.elim_some,history]
  rw [nextDue]
  cases hw : refAt k with
  | none =>
    have he : deficit y (add (prior k) u g (offers k)) ≤ 0 := by
      rw [deficit_le,sub_zero,add_zero,no_history u g offers proposal k hw,add,merge]
      exact ⟨le_rfl,by simp [inside],entry_inside u g hd hs _⟩
    rw [empty hw,Nat.cast_zero,mul_zero,zero_add,opening_eq,ite_eq_right (not_lt.mpr he)]
    exact add_nonneg (inherited_nonneg u g offers step proposal hp k) (movement_nonneg ..)
  | some w =>
    have hb := deficit_spec y (some (w.1 + (fast-step),w.2 + (rise u (offers k) + step)))
    have hm : changeAt k = motion u step (offers k) w y := by
      rw [movement,hw,hy]; rfl
    have hc := hb.2 _ _ rfl
    have hx := advance_opening u g hd w y (offers k) step (motion u step (offers k) w y)
      (prior k) hb.1 (sub_le_iff_le_add.mp hc.1) hc.2 hs
    apply (add_le_add le_rfl hx).trans
    rw [← add_assoc,hm,inherited,hw,Option.elim_some,opening_eq]
    refine add_le_add ?_ le_rfl
    split
    · exact add_le_add (mul_le_of_le_one_right hp.le (Nat.cast_le_one.mpr
        (Bool.toNat_le _))) le_rfl
    next h =>
      have he := le_of_not_gt h
      have hz : rejectedAt k = 0 := by
        unfold unsupported proposed
        rw [hw]
        by_cases ha : forces (some w) u g (offers k)
        · simp [forces_of_deficit u g he ha]
        simp [ha]
      rw [hz,Nat.cast_zero,mul_zero,zero_add]
      exact he

/-- Each claim unsupported by the full history consumes one step of
slack. Only a change of reference can replenish the deficit. On a
scored suffix, include the inherited displacement exactly once. -/
theorem motion_losses (hu : 0 ≤ u) (hp : 0 < step) (a n : ℕ) :
    step * (∑ i ∈ range n, rejectedAt (a+i) : ℕ) ≤
      owedAt a + ∑ i ∈ range n, changeAt (a+i) := by
  have nn := inherited_nonneg u g offers step proposal hp
  by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
  · have hd : 0 ≤ d := by
      rw [Feedback.radius_eq hg]
      exact mul_nonneg (Feedback.q_nonneg hg) hu
    refine (le_add_of_nonneg_right (nn (a+n))).trans ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,Nat.cast_add,mul_add,← add_assoc a n 1]
      linarith only [ih,movement_step u g offers step proposal hd hp (a+n)]
  have hz (k : ℕ) : rejectedAt k = 0 := by
    have hn : ¬forces (refAt k) u g (offers k) := fun h => hg ((test_iff u g ..).mp h).1
    simp [unsupported,proposed,hn]
  simp only [hz,sum_const_zero,Nat.cast_zero,mul_zero]
  exact add_nonneg (nn a) (sum_nonneg fun _ _ => movement_nonneg ..)

/-- An outer guard claim remains valid when the internal reference
is tightened. The full history used to identify unsupported claims
stays the same. -/
private theorem unsupported_fit (a k : ℕ) :
    rejectedAt k ≤ unsupported u g offers (fitProposal u g offers step proposal a) k := by
  by_cases h : proposed u g offers proposal k
  · have ht : proposed u g offers (fitProposal u g offers step proposal a) k := by
      rw [proposed,reference_fitProposal]
      exact test_inside u g (fitted_inside u g offers step proposal a k) h
    simp only [unsupported,h,ht,le_refl]
  simp [unsupported,h]

/-- Keep the original claims and opening charge. Only the displacement
needed to stay inside the reference is charged, including on a suffix
whose initial history is nonempty. -/
theorem fitted_losses (hu : 0 ≤ u) (hp : 0 < step) (a n : ℕ) :
    step * (∑ i ∈ range n, rejectedAt (a+i) : ℕ) ≤
      owedAt a + ∑ i ∈ range n, fitFee u g offers step proposal a (a+i) := by
  have he := motion_losses u g offers step (fitProposal u g offers step proposal a) hu hp a n
  rw [inherited,reference_fitProposal,fitted_start] at he
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_le_sum fun i _ =>
    unsupported_fit u g offers step proposal a (a+i))) hp.le).trans (he.trans_eq ?_)
  exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
    (fitFee_eq u g offers step proposal a (a+i) (Nat.le_add_right ..)).symm)

/-- A prefix needs no initial allowance. The cap retains a finite
bound even if the chosen reference has arbitrarily large jumps. -/
def motionSlots (n : ℕ) : ℝ :=
  min ((∑ k ∈ range n, (proposed u g offers proposal k).toNat : ℕ) : ℝ)
    ((∑ k ∈ range n, fitFee u g offers step proposal 0 k) / step)

/-- The original consecutive-reference estimate remains available as
a local upper bound on the correction at every speaker cutoff. -/
theorem motionSlots_le_direct (hp : 0 < step) (n : ℕ) :
    motionSlots u g offers step proposal n ≤
      min ((∑ k ∈ range n, (proposed u g offers proposal k).toNat : ℕ) : ℝ)
        ((∑ k ∈ range n, changeAt k) / step) :=
  min_le_min le_rfl (div_le_div_of_nonneg_right
    (sum_le_sum fun k _ => fitFee_le u g offers step proposal 0 k) hp.le)

theorem unsupported_le (hu : 0 ≤ u) (hp : 0 < step) (n : ℕ) :
    ((∑ k ∈ range n, rejectedAt k : ℕ) : ℝ) ≤ motionSlots u g offers step proposal n := by
  refine le_min (Nat.cast_le.mpr (sum_le_sum fun k _ => ?_)) ?_
  · unfold unsupported
    cases proposed u g offers proposal k <;> simp [Bool.toNat_le]
  rw [le_div_iff₀ hp,mul_comm]
  simpa only [show owedAt 0 = 0 from rfl,zero_add] using
    fitted_losses u g offers step proposal hu hp 0 n

end Motion

end Window

end Cone

theorem withheld_of_count {x : ℕ → Bool} {n : ℕ} {credit : ℝ}
    (h : credit ≤ ((∑ k ∈ range n, (x (k+1)).toNat : ℕ) : ℝ)) :
    Gap.paid 1 n x ≤ (n : ℝ) - credit := by
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl h).trans_eq ?_
  rw [Gap.paid,Nat.cast_sum,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g := fun _ => (1 : ℝ)) fun k _ => ?_) (by simp)
  cases x (k+1) <;> simp [Gap.charge]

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

/-- At this request, either the first candidate or a retry is
guaranteed to fit the guard using only the offer history. -/
def forcedAt (p : U) (r : Fin R) (k : ℕ) : Bool :=
  let o := Position.offerAt dep la c hk p r
  let ctrl := (tp).playout
  let b := Feedback.envelope u ctrl o k
  b.pace.forces u ctrl.gain (o k) || b.forces u ctrl (o k)

theorem forcedAt_command (p : U) (r : Fin R) (k : ℕ)
    (hf : forcedAt dep la c hk p r k) :
    (commandPosition dep la c hk p r k).isSome := by
  obtain ⟨mem,hz,hr⟩ := Pace.offer_run dep la c hk p r
  exact Feedback.forced hk.speedBound_nonneg hk.speedBound_lt_one (Position.offerAt dep la c hk p r)
    (commandPosition dep la c hk p r) mem hz hr k hf

/-- The feedback scan keeps all individually forced slots and can
also certify a play on a longer interval. The independent position scan
can use the same play, so keep the larger count for each speaker. -/
def intervals (p : U) (r : Fin R) (n : ℕ) : ℕ :=
  max (scan u (tp).playout.jumpRefill (Position.offerAt dep la c hk p r) n).count
    (Feedback.series u (tp).playout (Position.offerAt dep la c hk p r) n).count

theorem forced_le_intervals (p : U) (r : Fin R) (n : ℕ) :
    (∑ k ∈ range n, (forcedAt dep la c hk p r k).toNat) ≤ intervals dep la c hk p r n :=
  (Feedback.forced_le_series u (tp).playout (Position.offerAt dep la c hk p r) n).trans
    (le_max_right ..)

/-- Both tests certify issued plays before the device deadline check.
The time cutoff can fall inside a block. -/
theorem intervals_le (p : U) (r : Fin R) (n : ℕ) :
    intervals dep la c hk p r n ≤
      ∑ i ∈ range n, (commandState dep la c hk p r (i+1)).toNat := by
  obtain ⟨mem,hz,hr⟩ := Pace.offer_run dep la c hk p r
  exact max_le
    (scan_le hk.speedBound_nonneg (Position.offerAt dep la c hk p r)
      (commandPosition dep la c hk p r) mem hz hr n)
    (Feedback.series_le hk.speedBound_nonneg hk.speedBound_lt_one
      (Position.offerAt dep la c hk p r) (commandPosition dep la c hk p r) mem hz hr n)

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

/-- Only the receiver's inputs are needed. The two extrema in the
streaming implementation represent the comparisons in `Cone.clear`. -/
def coneAt (p : U) (r : Fin R) (k : ℕ) : Bool :=
  let o := Position.offerAt dep la c hk p r
  let g := (tp).playout.gain
  OfferCone.forces (Cone.history u g o k) u g (o k)

theorem coneAt_iff (p : U) (r : Fin R) (k : ℕ) :
    coneAt dep la c hk p r k ↔
      Cone.clear u (tp).playout.gain (Position.offerAt dep la c hk p r) k :=
  Cone.forces_iff ..

theorem coneAt_forced (p : U) (r : Fin R) (k : ℕ) (h : coneAt dep la c hk p r k) :
    forcedAt dep la c hk p r k :=
  Bool.or_eq_true_iff.mpr (.inl (Cone.clear_forces u (Position.offerAt dep la c hk p r)
    (tp).playout hk.speedBound_nonneg ((coneAt_iff dep la c hk p r k).mp h)))

def coneCount (p : U) (r : Fin R) (n : ℕ) :=
  ∑ k ∈ range n, (coneAt dep la c hk p r k).toNat

theorem coneCount_le (p : U) (r : Fin R) (n : ℕ) :
    coneCount dep la c hk p r n ≤ intervals dep la c hk p r n := by
  refine le_trans (sum_le_sum fun k _ => ?_) (forced_le_intervals dep la c hk p r n)
  cases h : coneAt dep la c hk p r k with
  | false => exact Nat.zero_le _
  | true => rw [coneAt_forced dep la c hk p r k h]

/-- Price of the certified requests per speaker per second, counted up
to each speaker's random cutoff under the full joint prior. -/
def coneRate : ℝ≥0∞ :=
  liminf (fun t => (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (M * coneCount dep la c hk p r (speakerSampleCount dep p r t)) ∂unifiedMeasure) /
      ENNReal.ofReal t) atTop

theorem coneRate_le : coneRate dep la c hk ≤ rate dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  exact mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (coneCount_le dep la c hk p r _))
      c.missed.coe_nonneg)) _

section Motion
variable (step : ℝ) (guide : UnifiedSpace H R → Fin R → ℕ → Option (ℝ × ℝ))
local notation "input" => Position.offerAt dep la c hk

def motionAt (p : U) (r : Fin R) :=
  Cone.proposed u (tp).playout.gain (input p r) (guide p r)

def motionDebit (p : U) (r : Fin R) (n : ℕ) :=
  Cone.motionSlots u (tp).playout.gain (input p r) step (guide p r) n

/-- Lower credit in samples for a given reference schedule. No issued
commands, played samples or estimates of their rates enter this expression. -/
def motionCount (p : U) (r : Fin R) (n : ℕ) : ℝ :=
  ((∑ k ∈ range n, (motionAt dep la c hk guide p r k).toNat : ℕ) : ℝ) -
    motionDebit dep la c hk step guide p r n

theorem motionCount_le (hs : 0 < step) (p : U) (r : Fin R) (n : ℕ) :
    motionCount dep la c hk step guide p r n ≤ coneCount dep la c hk p r n := by
  have h : (∑ k ∈ range n, (motionAt dep la c hk guide p r k).toNat) ≤
      coneCount dep la c hk p r n + ∑ k ∈ range n,
        Cone.unsupported u (tp).playout.gain (input p r) (guide p r) k := by
    rw [coneCount,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    change (motionAt dep la c hk guide p r k).toNat ≤ (coneAt dep la c hk p r k).toNat +
      (motionAt dep la c hk guide p r k && !coneAt dep la c hk p r k).toNat
    cases motionAt dep la c hk guide p r k <;> cases coneAt dep la c hk p r k <;> decide
  unfold motionCount
  rw [sub_le_iff_le_add]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add]
  exact add_le_add le_rfl (Cone.unsupported_le u (tp).playout.gain (input p r) step (guide p r)
    hk.speedBound_nonneg hs n)

/-- Average after correcting each speaker at its own random physical
cutoff. The reference can depend on the path, but is for analysis only. -/
def motionRate : ℝ≥0∞ :=
  liminf (fun t => (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (M * motionCount dep la c hk step guide p r (speakerSampleCount dep p r t)) ∂unifiedMeasure) /
      ENNReal.ofReal t) atTop

theorem motionRate_le (hs : 0 < step) :
    motionRate dep la c hk step guide ≤ coneRate dep la c hk := by
  refine liminf_le_liminf (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
  exact mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (motionCount_le dep la c hk step guide hs p r _)
      c.missed.coe_nonneg)) _

/-- Upper count of withheld commands. Subtracting the corrected
credit caps the result by the number of actual output slots. -/
def motionMutes (p : U) (r : Fin R) (n : ℕ) :=
  (n : ℝ) - motionCount dep la c hk step guide p r n

/-- Keep the claims from the original guard tests and pay the direct
movement of a possibly narrower schedule for the correction. -/
def referenceMutes (other : U → Fin R → ℕ → Option (ℝ × ℝ)) (p : U) (r : Fin R) (n : ℕ) :=
  let claims := ((∑ k ∈ range n, (motionAt dep la c hk guide p r k).toNat : ℕ) : ℝ)
  let fee := ∑ k ∈ range n, Cone.movement u (tp).playout.gain (input p r) step (other p r) k
  (n : ℝ) - (claims - min claims (fee / step))

/-- The missed-sample comparison uses the least long-run correction
obtainable by moving references inside the prescribed guard intervals.
The witness works at all physical cutoffs simultaneously. This compares
accounting schedules only, keeping the receiver and guard claims fixed. -/
theorem motionMutes_least (hs : 0 < step) :
    IsLeast ((fun other => servicePriceRate dep (referenceMutes dep la c hk step guide other)) ''
      {other | ∀ p r k, Cone.Enclosed 0
        (Cone.reference u (tp).playout.gain (input p r) (other p r) k)
        (Cone.reference u (tp).playout.gain (input p r) (guide p r) k)})
      (servicePriceRate dep (motionMutes dep la c hk step guide)) := by
  constructor
  · refine ⟨fun p r => Cone.fitProposal u (tp).playout.gain (input p r) step (guide p r) 0,?_,?_⟩
    · intro p r k
      rw [Cone.reference_fitProposal]
      exact Cone.fitted_inside u (tp).playout.gain (input p r) step (guide p r) 0 k
    apply congrArg (servicePriceRate dep)
    funext p r n
    simp only [referenceMutes,motionMutes,motionCount,motionDebit,Cone.motionSlots,motionAt,
      Cone.fitFee_eq _ _ _ _ _ 0 _ (Nat.zero_le _)]
  rintro _ ⟨other,h,rfl⟩
  apply servicePriceRate_mono
  intro p r n
  refine sub_le_sub_left (sub_le_sub_left (min_le_min le_rfl
    (div_le_div_of_nonneg_right ?_ hs.le)) _) _
  simpa only [zero_add] using Cone.fitFee_sum_le u (tp).playout.gain (input p r) step
    (guide p r) 0 (other p r) n rfl (fun k _ => h p r (k+1))

theorem serviceExcessRate_of_withheld {price : U → Fin R → ℕ → ℝ}
    (h : ∀ p r n, Gap.paid 1 n (commandState dep la c hk p r) ≤ price p r n) :
    serviceExcessRate dep la c (kn := kn) ≤
      c.missed * servicePriceRate dep price + Pace.jumpRate dep la c kn := by
  have hw : Restart.predictionRate dep la c hk ≤ servicePriceRate dep price := by
    rw [← Restart.withheld_rate]
    exact servicePriceRate_mono dep (f := fun p r n => Gap.paid 1 n (commandState dep la c hk p r)) h
  exact (serviceExcessRate_le_issued dep la c hk).trans ((issuedRate_split dep la c hk).trans
    (add_le_add (mul_le_mul_right hw _) (Pace.skipRate_le dep la c hk)))

/-- The same allowance bounds the actual silent commands. Device
erasures occur after this step and skipped frames are priced separately. -/
theorem withheld_le_motion (hs : 0 < step) (p : U) (r : Fin R) (n : ℕ) :
    Gap.paid 1 n (commandState dep la c hk p r) ≤ motionMutes dep la c hk step guide p r n :=
  withheld_of_count ((motionCount_le dep la c hk step guide hs p r n).trans (Nat.cast_le.mpr
    ((coneCount_le dep la c hk p r n).trans (intervals_le dep la c hk p r n))))

/-- Price missed samples above the compulsory device loss using only
the reference changes, rejected guards and the existing skip allowance.
No independence of consecutive requests is used. -/
theorem serviceExcessRate_le_motion (hs : 0 < step) :
    serviceExcessRate dep la c (kn := kn) ≤
      c.missed * servicePriceRate dep (motionMutes dep la c hk step guide) +
        Pace.jumpRate dep la c kn :=
  serviceExcessRate_of_withheld dep la c hk (withheld_le_motion dep la c hk step guide hs)

end Motion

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
theorem sustain {f g h : Time → ℝ≥0∞} {q a : ℝ≥0∞}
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

theorem rate_ne_top : rate dep la c hk ≠ ⊤ := by
  have h := (rate_le dep la c hk).trans (le_add_self.trans (service_add_credit_le dep la c hk))
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨(unified_silence_avgExpectedCost_lt_top dep la c).ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩) h

/-- Bound the part of the cost between sender decisions that is already
settled. The credit pays for issued samples. The cost of future decisions
remains in the continuation comparison. -/
theorem settledBetween_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) (B : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (B j)) atTop + issuedCreditRate dep la c hk ≤
      settledTiming dep la c hk pairs +
        (motion + ((Z).avgExpectedCost unifiedMeasure (W) la c + jump)) := by
  refine (add_le_add (settledBetween_rate dep la c clip hk B hR pairs) le_rfl).trans ?_
  rw [settledRate,add_assoc]
  refine add_le_add le_rfl ((add_le_add (min_le_right ..) le_rfl).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (service_add_credit_le dep la c hk)

end Prior

end Unisono.Solutions.Tight.Bellman.Service
