-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Supply
public import Unisono.Bellman.Switch
import Unisono.Solutions.Adaptive.UnifiedTightMutes
import Unisono.Solutions.Adaptive.UnifiedTightCausal

/-!
# Playback credit for a whole resampling window

Test the receiver's two attempts before charging a missing original.
All cached successes count, including across packet boundaries. Only
slots relying on late data share a cap. The count uses the actual
incoming memory, without changing what later requests observe.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Supply.Deadline.WindowService
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (blockRange)
open Unisono.Solutions.Adaptive.Unified
open CleanWindows

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}

section Candidate
variable (a : AlgConfig H R ℝ) (q : DerivedParams ℝ)
  [DecidableEq H] (h : H) (st : AlgState H R ℝ) (now : ℝ)
  (r : Fin R) (orig : ℝ) (k : ℕ)

private theorem band_span {la sw : ℕ} {old : Bool} {timing : ℝ × ℝ}
    {iv : ℕ × ℕ} {x : ℝ} (hx : Position.contains (serviceBand la sw old timing iv) x) :
    x ∈ Set.Icc (positionSpan (K := ℝ) la iv).1 (positionSpan (K := ℝ) la iv).2 := by
  refine ⟨(le_max_right ..).trans hx.1,hx.2.1.trans ?_⟩
  change (if old then min (min timing.2 _) _ else min timing.2 _) ≤ _
  split
  · exact (min_le_left ..).trans (min_le_right ..)
  exact min_le_right ..

private theorem in_cache {x : ℝ}
    (hp : Position.permits (serviceOffer a q h st now r orig k) x) :
    ∃ i ∈ st.held,
      x ∈ Set.Icc (positionSpan (K := ℝ) q.lookahead i).1 (positionSpan (K := ℝ) q.lookahead i).2 := by
  obtain ⟨b,hb,hx⟩ := (Position.permits_iff ..).mp hp
  unfold serviceOffer at hb
  split at hb
  · cases he : st.capRef with
    | none => simp only [he,List.not_mem_nil] at hb
    | some ref =>
      obtain ⟨v,w,t⟩ := ref
      simp only [he,List.mem_append,List.mem_map] at hb
      rcases hb with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> exact ⟨i,hi,band_span hx⟩
  · contradiction

private theorem owner_spec (handed : ℕ) (due : ℕ → Bool) {x : ℝ} {b : ℕ}
    (he : windowOwner a q h st now r orig k handed due x = some b) : due b := by
  unfold windowOwner at he
  obtain ⟨i,j,hij⟩ : ∃ i j, blockRange a.capBlock q.lookahead x = (i,j) := ⟨_,_,rfl⟩
  rw [hij] at he
  dsimp only at he
  split at he
  · exact List.find?_some he
  contradiction

private theorem pending_spec (handed : ℕ) (due : ℕ → Bool) {x : ℝ} {b : ℕ}
    (he : pendingOwner a q h st now r orig k handed due x = some b) :
    handed ≤ b ∧ due b := by
  unfold pendingOwner at he
  obtain ⟨i,j,hij⟩ : ∃ i j, blockRange a.capBlock q.lookahead x = (i,j) := ⟨_,_,rfl⟩
  rw [hij] at he
  dsimp only at he
  split at he
  · obtain ⟨m,_,hm⟩ := List.mem_range'.mp (List.mem_of_find?_eq_some he)
    exact ⟨by omega, List.find?_some he⟩
  contradiction

/-- If neither search found a witness, no overdue block can lie in
the checked part of the requested interval. For an incomplete handover
we need only the last block. -/
private theorem no_witness {handed i j : ℕ} {x : ℝ} {due : ℕ → Bool}
    (hr : blockRange a.capBlock q.lookahead x = (i,j))
    (he : handed ≤ i + 2*q.cacheCap)
    (hs : (serviceOffer a q h {st with held := [(i*a.capBlock,(j+1)*a.capBlock)]}
      now r orig k).containsRange (x,x))
    (hf : windowOwner a q h st now r orig k handed due x = none)
    (hg : pendingOwner a q h st now r orig k handed due x = none)
    (b : ℕ) (hl : i ≤ b) (hu : b ≤ j) (hp : j < handed ∨ handed ≤ b) : ¬due b := by
  rcases hp with hh | hh
  · simp only [windowOwner,hr,decide_eq_true hh,decide_eq_true he,hs,
      Bool.and_self,↓reduceIte] at hf
    exact List.find?_eq_none.mp hf b (List.mem_range'_1.mpr ⟨hl,by omega⟩)
  have hj : max i handed ≤ j := by omega
  simp only [pendingOwner,hr,decide_eq_true hj,decide_eq_true he,hs,
    Bool.and_self,↓reduceIte] at hg
  exact List.find?_eq_none.mp hg b (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

private theorem single_blocks {m la b : ℕ} {x : ℝ} (ha : 0 < la)
    (hs : x ∈ Set.Icc (positionSpan (K := ℝ) la (b*m,(b+1)*m)).1
      (positionSpan (K := ℝ) la (b*m,(b+1)*m)).2) :
    blockRange m la x = (b,b) := by
  obtain ⟨hl,hr⟩ := hs
  change ((if b*m == 0 then 0 else b*m + (la-1) : ℕ) : ℝ) ≤ x at hl
  change x ≤ (↑((b+1)*m : ℕ) : ℝ) - la at hr
  have hx := (Nat.cast_nonneg _).trans hl
  have hf := (Nat.le_floor_iff hx).mpr hl
  have hp : (la : ℝ) ≤ ↑((b+1)*m : ℕ) := by linarith only [hr,hx]
  have hw : la ≤ (b+1)*m := by exact_mod_cast hp
  have hc : ⌈x⌉₊ ≤ (b+1)*m - la := Nat.ceil_le.mpr (by rwa [Nat.cast_sub hw])
  have hfc : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.cast_le.mp ((Nat.floor_le hx).trans (Nat.le_ceil x))
  have hright : ⌊x⌋₊ + (if AlgScalar.lt (AlgScalar.ofNat ⌊x⌋₊) x then la else la-1) =
      ⌈x⌉₊ + la - 1 := by
    rw [← ceilSlots_eq,ceilSlots,show AlgScalar.floorNat x = ⌊x⌋₊ from rfl]
    dsimp only
    split <;> omega
  rw [blockRange,show AlgScalar.floorNat x = ⌊x⌋₊ from rfl]
  dsimp only
  rw [hright]
  simp only [beq_iff_eq] at hf
  congr 1 <;> apply Nat.div_eq_of_lt_le <;> split at hf <;> omega

private theorem owner_single {handed b : ℕ} {x : ℝ} (ha : 0 < q.lookahead)
    (hs : serviceFromBlock a q h st now r orig k handed b x) {due : ℕ → Bool} (hd : due b) :
    windowOwner a q h st now r orig k handed due x = some b := by
  let span := (b*a.capBlock,(b+1)*a.capBlock)
  have hx := permits_point (Bool.and_eq_true_iff.mp hs).2
  obtain ⟨i,hi,hx⟩ := in_cache a q h {st with held := [span]} now r orig k hx
  have hi' : i = span := List.mem_singleton.mp hi
  subst i
  rw [windowOwner,single_blocks ha hx]
  change (if serviceFromBlock a q h st now r orig k handed b x
    then (List.range' b (b+1-b)).find? due else none) = _
  rw [ite_eq_left hs,show b+1-b = 1 by omega]
  simp [List.range',hd]

end Candidate
section Slot
variable {q : DerivedParams ℝ} {target : ℝ} {k : ℕ} {guard : ℝ → Bool}
  {m : Option (PlayMemory ℝ)} {f : ℝ → Option ℕ}

private theorem ready_iff :
    windowClaim q target k m guard f = .ready ↔
      (availablePosition q.knobs.speedBound q.playout target m k guard).isSome := by
  unfold windowClaim
  dsimp only
  split
  · exact iff_of_true rfl ‹_›
  split <;> simp_all only [reduceCtorEq]

private theorem missing_owner {b : ℕ} (h : windowClaim q target k m guard f = .missing b) :
    ∃ x, f x = some b := by
  unfold windowClaim at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · next a he =>
    obtain rfl := WindowClaim.missing.inj h
    obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp he
    exact ⟨x,hx⟩
  contradiction

private theorem pending_ready (c : WindowClaim) :
    pendingClaim q target k m c f = .ready ↔ c = .ready := by
  cases c with
  | outside =>
    unfold pendingClaim
    dsimp only
    split <;> simp only [reduceCtorEq]
  | _ => rfl

private theorem pending_missing {c : WindowClaim} {b : ℕ}
    (he : pendingClaim q target k m c f = .missing b) :
    c = .missing b ∨ (c = .outside ∧ ∃ x, f x = some b) := by
  cases c with
  | outside =>
    unfold pendingClaim at he
    dsimp only at he
    split at he
    · next a ha =>
      obtain rfl := WindowClaim.missing.inj he
      obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp ha
      exact Or.inr ⟨rfl,x,hx⟩
    contradiction
  | _ => exact Or.inl he

private theorem first_covered {x : ℝ} {b : ℕ}
    (ha : availablePosition q.knobs.speedBound q.playout target m k (fun _ => true) = some x)
    (hx : f x = some b) :
    windowClaim q target k m guard f = .ready ∨ windowClaim q target k m guard f = .missing b := by
  have h := first_accepted _ _ (fun y => (f y).isSome) _ _ _ ha (by rw [hx]; rfl)
  unfold windowClaim
  dsimp only
  split
  · exact Or.inl rfl
  exact Or.inr (by rw [availablePosition,h,Option.bind_some,hx])

private theorem outside_first {x : ℝ} {g : ℝ → Option ℕ}
    (ha : availablePosition q.knobs.speedBound q.playout target m k (fun _ => true) = some x)
    (ho : pendingClaim q target k m (windowClaim q target k m guard f) g = .outside) :
    ¬guard x ∧ f x = none ∧ g x = none := by
  have hw : windowClaim q target k m guard f = .outside := by
    cases hw : windowClaim q target k m guard f with
    | outside => rfl
    | _ => rw [hw] at ho; contradiction
  rw [hw] at ho
  refine ⟨fun hx => ?_,?_,?_⟩
  · have hr := first_accepted _ _ guard _ _ _ ha hx
    have hy : windowClaim q target k m guard f = .ready := ready_iff.mpr (by
      rw [availablePosition,hr]; rfl)
    exact absurd hy (by rw [hw]; nofun)
  · cases hf : f x with
    | none => rfl
    | some b =>
      have h := first_covered (guard := guard) ha hf
      rw [hw] at h
      simp only [reduceCtorEq,or_self] at h
  cases hg : g x with
  | none => rfl
  | some b =>
    have hr := first_accepted _ _ (fun y => (g y).isSome) _ _ _ ha (by rw [hg]; rfl)
    simp only [pendingClaim,availablePosition,hr,Option.bind_some,hg,reduceCtorEq] at ho

end Slot

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (τs : Fin R → ℝ)
local notation "B" => dep.devBlockSize none
local notation "U" => UnifiedSpace H R
local notation "W" => unifiedWorld dep
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "req" => request dep la c hk
local notation "mem" => memory dep la c hk
local notation "offer" => Position.offerAt dep la c hk

/-- The transport has still not authorized this block strictly after
its deadline. A tie can never be used as evidence of failure. -/
def overdue (t : Time) (r : Fin R) (p : U) (k b : ℕ) : Bool :=
  decide (b < blocks dep t ∧ ¬visible dep la c hk p r b k ∧
    cutoff dep (τs r) p b < ((W p).speaker r).asked (((W p).speaker r).blockOf k))

def owner (t : Time) (r : Fin R) (p : U) (k : ℕ) (pending : Bool) : ℝ → Option ℕ :=
  let w := W p
  let d := w.speaker r
  let q := d.blockOf k
  let n := req p r k
  let h := dep.host r
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked q)
  let orig := stepAskedOrig1 cfg tp st now r (d.block q) (d.reported q)
  let witness := if pending then pendingOwner else windowOwner
  witness cfg tp h st now r orig k ((S).states w la n).handedNext (overdue dep la c hk τs t r p k)

def handedClaim (t : Time) (r : Fin R) (p : U) (k : ℕ) : WindowClaim :=
  windowClaim tp (offer p r k).target k (mem p r k) (Position.permits (offer p r k))
    (owner dep la c hk τs t r p k false)

local notation "priorClaim" => handedClaim dep la c hk τs

def classify (t : Time) (r : Fin R) (p : U) (k : ℕ) : WindowClaim :=
  pendingClaim tp (offer p r k).target k (mem p r k) (priorClaim t r p k)
    (owner dep la c hk τs t r p k true)

local notation "claim" => classify dep la c hk τs

/-- The cached branch covers both initial and fallback candidates and
corresponds exactly to commands before callback erasures. -/
theorem ready (t : Time) (r : Fin R) (p : U) (k : ℕ) :
    claim t r p k = .ready ↔ commandState dep la c hk p r (k+1) := by
  have hr := (Classical.choose_spec (Pace.offer_run dep la c hk p r)).2 k
  rw [classify,pending_ready,handedClaim,ready_iff,commandState,← show (playSampleStep kn.speedBound (tp).playout
      (Position.permits (offer p r k)) (offer p r k).target (mem p r k) k).2 =
        commandPosition dep la c hk p r k from congrArg Prod.snd hr]
  rfl

/-- Any new assignment has missed its actual deadline even though
capture has yet to hand over the original. -/
theorem pending_deadline (t : Time) (r : Fin R) (p : U) {k b : ℕ}
    (hc : claim t r p k = .missing b) (ho : priorClaim t r p k = .outside) :
    ((S).states (W p) la (req p r k)).handedNext ≤ b ∧ overdue dep la c hk τs t r p k b := by
  obtain ⟨_,x,hx⟩ := (pending_missing hc).resolve_left (by rw [ho]; nofun)
  exact pending_spec _ _ _ _ _ _ _ _ _ _ hx

theorem missed_deadline (t : Time) (r : Fin R) (p : U) {k b : ℕ}
    (hc : claim t r p k = .missing b) :
    b < blocks dep t ∧ ¬timely dep la c r (τs r) kn p b := by
  have h : overdue dep la c hk τs t r p k b := by
    rcases pending_missing hc with hb | ⟨ho,_⟩
    · obtain ⟨x,hx⟩ := missing_owner hb
      exact owner_spec _ _ _ _ _ _ _ _ _ _ hx
    exact (pending_deadline dep la c hk τs t r p hc ho).2
  obtain ⟨hb,hv,hd⟩ := of_decide_eq_true h
  exact ⟨hb,fun ht => hv (visible_of_timely dep la c hk r (τs r) p b k ht hd)⟩

section Complete
variable (t : Time) (r : Fin R) (p : UnifiedSpace H R) (k : ℕ)
/-- The first proposal would pass the controller's timing checks with
all required blocks. Each of those blocks is old enough to have a
deadline, yet recent enough to fit the retention guarantee. There is
no premise about what the network delivered or the device played. -/
def prepared : Prop :=
  let w := W p
  let d := w.speaker r
  let q := d.blockOf k
  let h := dep.host r
  let st := tightHostStateAt dep la c kn w la h (req p r k)
  let now := (w.clock h).read (d.asked q)
  let orig := stepAskedOrig1 cfg tp st now r (d.block q) (d.reported q)
  ∃ x i j, availablePosition (tp).knobs.speedBound (tp).playout
      (offer p r k).target (mem p r k) k (fun _ => true) = some x ∧
    blockRange (cfg).capBlock (tp).lookahead x = (i,j) ∧
    ((S).states w la (req p r k)).handedNext ≤ i + 2*(tp).cacheCap ∧
    (serviceOffer cfg tp h {st with held := [(i*(cfg).capBlock,(j+1)*(cfg).capBlock)]}
      now r orig k).containsRange (x,x) ∧
    j < blocks dep t ∧ ∀ b, i ≤ b → b ≤ j → cutoff dep (τs r) p b < d.asked q

/-- The receiver either issues a command or can charge a genuine late
original. This includes a held retry, a window spanning any number of
blocks, and a last block that capture has not handed over yet. -/
theorem prepared_covered (hp : prepared dep la c hk τs t r p k) :
    claim t r p k ≠ .outside := by
  intro ho
  let handed := ((S).states (W p) la (req p r k)).handedNext
  obtain ⟨x,i,j,ha,hr,he,hs,hj,hd⟩ := hp
  obtain ⟨hn,hf,hg⟩ := outside_first ha ho
  have hij : i ≤ j := by
    unfold blockRange at hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
    exact Nat.div_le_div_right ((Nat.sub_le ..).trans (Nat.le_add_right ..))
  have no := no_witness _ _ _ _ _ _ _ _ hr he hs hf hg
  have inv := tightHeldInv_run dep la c hk p la (Nat.zero_lt_of_lt r.isLt) (req p r k)
  have hb : 0 < (cfg).capBlock := by rw [capBlock_eq]; exact dep.devBlockSize_pos _
  have held (b : ℕ) (hl : i ≤ b) (hu : b ≤ j) (hh : j < handed ∨ handed ≤ b) :
      frameHeld (tightHostStateAt dep la c kn (W p) la (dep.host r) (req p r k)).held
        (b*(cfg).capBlock) := by
    have hv : visible dep la c hk p r b k := by
      by_contra hv
      exact no b hl hu hh (decide_eq_true ⟨lt_of_le_of_lt hu hj,hv,hd b hl hu⟩)
    exact inv.held_nonEvict (dep.host r) (b*(cfg).capBlock) hv (by
      rw [Nat.mul_div_cancel _ hb]; exact he.trans (Nat.add_le_add_right hl _))
  have hhand : j < handed := by
    obtain ⟨iv,hiv,hmem⟩ := List.any_eq_true.mp (held j hij le_rfl (lt_or_ge j handed))
    exact Nat.lt_of_mul_lt_mul_right
      ((of_decide_eq_true hmem).2.trans_le (inv.held_ub _ _ hiv))
  have hspan := full_window hb (inv.held_aligned (dep.host r)) hij
    (fun b hl hu => held b hl hu (.inl hhand))
  exact hn (permits_point (widen_cache _ _ _ _ _ _ _ _ hspan hs))

end Complete

private theorem single_slot (t : Time) (r : Fin R) (p : U) {b k : ℕ}
    (hb : b < blocks dep t) (ha : proposal dep la c hk p r b k)
    (hs : visible dep la c hk p r b k ∨
      cutoff dep (τs r) p b < ((W p).speaker r).asked (((W p).speaker r).blockOf k)) :
    claim t r p k = .ready ∨ claim t r p k = .missing b := by
  obtain ⟨x,hx,ho⟩ := ha
  by_cases hv : visible dep la c hk p r b k
  · left
    rw [ready,commandState,visible_forces dep la c hk p r b k hx ho hv]
    rfl
  have ht : overdue dep la c hk τs t r p k b :=
    decide_eq_true ⟨hb,hv,hs.resolve_left hv⟩
  have hm : owner dep la c hk τs t r p k false x = some b :=
    owner_single _ _ _ _ _ _ _ _ (show 0 < (tp).lookahead from lt_of_lt_of_le
      Nat.zero_lt_one (le_max_left 1 (la : ℕ))) ho ht
  obtain ⟨y,hy,heq⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,rfl⟩ := Prod.mk.inj heq
  have hor : priorClaim t r p k = .ready ∨ priorClaim t r p k = .missing b := first_covered hy hm
  rcases hor with hr | hr <;> rw [classify,hr]
  · exact Or.inl rfl
  exact Or.inr rfl

section Prefix
variable (t : Time) (r : Fin R) (p : UnifiedSpace H R)

local notation "N" => speakerSampleCount dep p r t
local notation "J" => blocks dep t

/-- Slots in this output prefix attributed to each late source block,
before applying the per-original cap. -/
def demand (b : ℕ) :=
  ((range N).filter fun k => claim t r p k = .missing b).card

def buffered :=
  ((range N).filter fun k => claim t r p k = .ready).card

def outside :=
  ((range N).filter fun k => claim t r p k = .outside).card

local notation "hits" => demand dep la c hk τs t r p

def excess :=
  ∑ b ∈ range J, (hits b - B)

/-- Give full credit to the cached branch at any source index. Limit
only the additional credit that could be lost on a failed deadline. -/
def offers :=
  buffered dep la c hk τs t r p + ∑ b ∈ range J, min B (hits b)

theorem buffered_eq :
    buffered dep la c hk τs t r p = commands dep la c hk t r p := by
  rw [buffered,← Nat.cast_id (Finset.card _),← sum_boole,commands]
  refine sum_congr rfl fun k _ => ?_
  simp only [ready]
  cases commandState dep la c hk p r (k+1) <;> rfl

private theorem count_owner (k : ℕ) :
    (∑ b ∈ range J, if claim t r p k = .missing b then 1 else 0 : ℕ) =
      if ∃ b, claim t r p k = .missing b then 1 else 0 := by
  cases h : claim t r p k with
  | ready | outside => simp
  | missing b =>
    have hb := (missed_deadline dep la c hk τs t r p h).1
    simp [hb]

/-- Assign the deadline allowance only to the supplied output slots.
A removed demand cannot consume a unit needed by a remaining slot. -/
def chargedIn (I : Finset ℕ) :=
  ∑ b ∈ range J, min B ((I.filter fun k => claim t r p k = .missing b).card)

def residualIn (I : Finset ℕ) :=
  (∑ b ∈ range J, ((I.filter fun k => claim t r p k = .missing b).card - B)) +
    (I.filter fun k => claim t r p k = .outside).card

private theorem partition_on (I : Finset ℕ) :
    (I.filter fun k => claim t r p k = .ready).card +
      (chargedIn dep la c hk τs t r p I + residualIn dep la c hk τs t r p I) = I.card := by
  rw [chargedIn,residualIn,← add_assoc (∑ _ ∈ _, _),← sum_add_distrib]
  have hs (n : ℕ) : min B n + (n - B) = n := by omega
  simp_rw [hs]
  simp only [card_filter]
  rw [sum_comm (s := range J),← sum_add_distrib,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g := fun _ => 1) fun k _ => ?_) (by simp)
  rw [count_owner]
  cases claim t r p k <;> simp

/-- Requests already assigned to block b after its capture handover. -/
def handedDemand (I : Finset ℕ) (b : ℕ) :=
  (I.filter fun k => priorClaim t r p k = .missing b).card

/-- Additional demands for b before handover. Every such assignment is
justified by the same strict deadline, by `pending_deadline`. -/
def pendingDemand (I : Finset ℕ) (b : ℕ) :=
  (I.filter fun k => priorClaim t r p k = .outside ∧ claim t r p k = .missing b).card

local notation "post" => handedDemand dep la c hk τs t r p
local notation "pre" => pendingDemand dep la c hk τs t r p

private theorem split_demand (I : Finset ℕ) (b : ℕ) :
    (I.filter fun k => claim t r p k = .missing b).card = post I b + pre I b := by
  rw [handedDemand,pendingDemand,card_filter,card_filter,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  cases he : priorClaim t r p k with
  | ready | missing => simp only [classify,he,pendingClaim,reduceCtorEq,false_and,ite_false,add_zero]
  | outside => simp only [reduceCtorEq,ite_false,true_and,zero_add]

/-- A pre-handover claim can use only the unused part of this block's
allowance. Recompute both counts on the same set of retained slots. -/
def pendingCredit (I : Finset ℕ) :=
  ∑ b ∈ range J, min (B - post I b) (pre I b)

def handedResidual (I : Finset ℕ) :=
  I.card - ((I.filter fun k => priorClaim t r p k = .ready).card +
    ∑ b ∈ range J, min B (post I b))

theorem pending_credit_eq (I : Finset ℕ) :
    residualIn dep la c hk τs t r p I + pendingCredit dep la c hk τs t r p I =
      handedResidual dep la c hk τs t r p I := by
  have hs : chargedIn dep la c hk τs t r p I =
      (∑ b ∈ range J, min B (post I b)) + pendingCredit dep la c hk τs t r p I := by
    rw [chargedIn,pendingCredit,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [split_demand dep la c hk τs t r p]
    omega
  have he := partition_on dep la c hk τs t r p I
  have hr : (I.filter fun k => claim t r p k = .ready) =
      (I.filter fun k => priorClaim t r p k = .ready) :=
    filter_congr fun _ _ => pending_ready _
  rw [hr,hs] at he
  unfold handedResidual
  omega

/-- Exact error decomposition for every horizon and speaker. Outside
slots lack a cached success and a usable overdue witness. Excess slots
rely on blocks already charged at their full size. -/
theorem partition :
    offers dep la c hk τs t r p + excess dep la c hk τs t r p +
      outside dep la c hk τs t r p = N := by
  rw [offers,add_assoc,add_assoc]
  exact (partition_on dep la c hk τs t r p (range N)).trans (card_range _)

private theorem one_block (b : ℕ) (hb : b < J) (s : ℕ → Prop) [DecidablePred s]
    (hs : ∀ k, s k → proposal dep la c hk p r b k ∧
      (visible dep la c hk p r b k ∨
        cutoff dep (τs r) p b < ((W p).speaker r).asked (((W p).speaker r).blockOf k))) :
    min B ((range N).filter s).card ≤ assigned dep la c hk p r N b + min B (hits b) := by
  have h : ((range N).filter s).card ≤ assigned dep la c hk p r N b + hits b := by
    simp only [assigned,demand,card_filter,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases hy : s k
    · obtain ⟨ha,hv⟩ := hs k hy
      rw [ite_eq_left hy]
      rcases single_slot dep la c hk τs t r p hb ha hv with h|h
      · obtain ⟨x,hx,_⟩ := ha
        rw [hx,(ready dep la c hk τs t r p k).mp h]
        simp
      rw [ite_eq_left h]
      exact Nat.le_add_left _ _
    rw [ite_eq_right hy]
    exact Nat.zero_le _
  omega

/-- The full-window estimate always includes the earlier capped
single-block estimate, even for traces with repairs or retries. -/
theorem deadlineOffers_le :
    deadlineOffers dep la c hk τs t r p ≤ offers dep la c hk τs t r p := by
  rw [offers,buffered_eq]
  refine le_trans ?_ (add_le_add (assigned_le dep la c hk t p r J) le_rfl)
  rw [deadlineOffers,← sum_add_distrib]
  refine sum_le_sum fun b hb => max_le ?_ ?_
  · exact one_block dep la c hk τs t r p b (mem_range.mp hb) _ fun _ h => ⟨h.1,Or.inr h.2⟩
  exact one_block dep la c hk τs t r p b (mem_range.mp hb) _ fun _ h => ⟨h.1,Or.inl h.2⟩

end Prefix

theorem rate_mono :
    frameRate (deadlineOffers dep la c hk τs) ≤ frameRate (offers dep la c hk τs) := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact Erasure.count_mono (deadlineOffers_le dep la c hk τs t)

def residual (t : Time) (r : Fin R) (p : U) :=
  excess dep la c hk τs t r p + outside dep la c hk τs t r p

/-- Slots not financed by the delivery bound, per speaker-second.
Keep both causes together before taking any limit or expectation. -/
def residualRate :=
  longRun fun t => Erasure.expectedCount (residual dep la c hk τs t)

section Rises
variable (h t : Time) (p : UnifiedSpace H R) (n : ℕ) (r : Fin R)
local notation "K" => speakerSampleCount dep p r t
local notation "F" => ⌊Real.exp maxClockLogRate * t * dep.rate⌋₊
local notation "opened" => Switch.opened dep la c hk p r h F n

/-- Keep all requests except those covered by the first n sender events'
physical rise intervals. The device must still have been on time. -/
def remaining : Finset ℕ := (range K).filter fun k => ¬opened k

private theorem kept_ready :
    ((remaining dep la c hk h t p n r).filter fun k => claim t r p k = .ready) =
      (range K).filter fun k => claim t r p k = .ready := by
  rw [remaining,filter_filter]
  refine filter_congr fun k _ => and_iff_right_of_imp fun hr ho => ?_
  obtain ⟨hc,hl⟩ := Switch.opened_closed dep la c hk p r h F n k ho
  change mask dep la c hk false p r k = true at hc
  rw [mask_eq] at hc
  have hn := (Bool.or_eq_true_iff.mp hc).resolve_right hl
  change (!commandState dep la c hk p r (k+1)) = true at hn
  rw [(ready dep la c hk τs t r p k).mp hr] at hn
  contradiction

local notation "paid" => chargedIn dep la c hk τs t r p
local notation "owed" => residualIn dep la c hk τs t r p
local notation "kept" => remaining dep la c hk h t p n r

/-- Price each withheld slot once. Removing a rise can reduce both the
deadline bill and the residual. Their reductions sum to the exact number
of opened slots, with each original capped again on the remaining set. -/
theorem rise_partition :
    paid (range K) + residual dep la c hk τs t r p =
      paid kept + owed kept + ((range K).filter fun k => opened k).card := by
  have ha := partition_on dep la c hk τs t r p kept
  rw [kept_ready] at ha
  have hb := partition_on dep la c hk τs t r p (range K)
  apply add_left_cancel (a := ((range K).filter fun k => claim t r p k = .ready).card)
  change _ + (paid (range K) + owed (range K)) = _
  rw [hb,← add_assoc,ha,add_comm]
  exact (card_filter_add_card_filter_not (fun k => opened k)).symm

theorem residual_mem :
    residual dep la c hk τs t r p ∈
      Set.Icc (owed kept) (owed kept + ((range K).filter fun k => opened k).card) := by
  have hs : kept ⊆ range K := filter_subset _ _
  have hsub (q : ℕ → Prop) [DecidablePred q] :
      ((kept).filter q).card ≤ ((range K).filter q).card :=
    card_le_card (filter_subset_filter q hs)
  constructor
  · change owed kept ≤ owed (range K)
    exact add_le_add (sum_le_sum fun _ _ => Nat.sub_le_sub_right (hsub _) _) (hsub _)
  have hc : paid kept ≤ paid (range K) :=
    sum_le_sum fun _ _ => min_le_min le_rfl (hsub _)
  have ha := rise_partition dep la c hk τs h t p n r
  omega

end Rises

section Prices
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (switchRate)

def originalBill (t : Time) (p : U) :=
  (c.missed : ℝ≥0∞) * roomMean (fun r p => (residual dep la c hk τs t r p : ℝ≥0∞)) p

/-- Apply a count to exactly the slots left after the same finite
sender prefix. Each result is a weighted speaker average. -/
def countedBill (h t : Time) (p : U) (n : ℕ) (count : Fin R → U → Finset ℕ → ℕ) :=
  (c.missed : ℝ≥0∞) * roomMean (fun r p =>
    (count r p (remaining dep la c hk h t p n r) : ℝ≥0∞)) p

def remainingBill (h t : Time) (p : U) (n : ℕ) :=
  countedBill dep la c hk h t p n (residualIn dep la c hk τs t)

/-- Remove any number of sender events before averaging over the prior.
The number may depend on the trajectory. It is only a proof index. -/
def afterRises (h t : Time) (p : U) :=
  ⨅ n, remainingBill dep la c hk τs h t p n

local notation "X" => originalBill dep la c hk τs
local notation "Y" => afterRises dep la c hk τs

theorem afterRises_mem (h t : Time) (p : U) :
    X t p ∈ Set.Icc (Y h t p) (Y h t p + Switch.credit dep la c hk h t p) := by
  constructor
  · refine iInf_le_of_le 0 (mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ => ?_) _) _)
    exact Nat.cast_le.mpr (residual_mem dep la c hk τs h t p 0 r).1
  rw [← tsub_le_iff_right]
  refine le_iInf fun n => tsub_le_iff_right.mpr ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup _ n))
  rw [originalBill,remainingBill,countedBill,roomMean,roomMean,
    mul_left_comm (c.missed : ℝ≥0∞) (R : ℝ≥0∞)⁻¹,
    mul_left_comm (c.missed : ℝ≥0∞) (R : ℝ≥0∞)⁻¹,← mul_add]
  simp only [mul_sum (a := (c.missed : ℝ≥0∞)),← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  rw [Switch.released_eq,ENNReal.ofReal_mul c.missed.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast,← mul_add,← Nat.cast_add]
  exact mul_le_mul_right (Nat.cast_le.mpr (residual_mem dep la c hk τs h t p n r).2) _

/-- The only requests left to explain after deadline failures and delay
increases. Keep the intersection at the same slot, before any limit. -/
def afterRate (h : ℝ) :=
  longRun fun t => ∫⁻ p, Y h t p ∂unifiedMeasure

/-- Residual when only requests made after handover can spend a
deadline allowance. Keep the identical buffer increase intervals. -/
def handedOnly (h t : Time) (p : U) :=
  ⨅ n, countedBill dep la c hk h t p n (handedResidual dep la c hk τs t)

/-- Improvement guaranteed for every choice of sender prefix. -/
def pendingSaving (h t : Time) (p : U) :=
  ⨅ n, countedBill dep la c hk h t p n (pendingCredit dep la c hk τs t)

theorem afterRises_add_pending (h t : Time) (p : U) :
    Y h t p + pendingSaving dep la c hk τs h t p ≤ handedOnly dep la c hk τs h t p := by
  refine le_iInf fun n => (add_le_add (iInf_le _ n) (iInf_le _ n)).trans ?_
  rw [remainingBill,countedBill,countedBill,countedBill,← mul_add,roomMean,roomMean,roomMean,
    ← mul_add,← sum_add_distrib]
  apply le_of_eq
  refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun r _ => ?_))
  rw [← Nat.cast_add,pending_credit_eq dep la c hk τs t r p]

def handedRate (h : ℝ) :=
  longRun fun t => ∫⁻ p, handedOnly dep la c hk τs h t p ∂unifiedMeasure

def pendingRate (h : ℝ) :=
  liminf (fun t => (∫⁻ p, pendingSaving dep la c hk τs h t p ∂unifiedMeasure) /
    ENNReal.ofReal t) atTop

/-- Only a sustained saving can be deducted from the old upper rate.
No independence between deadline failures and buffer increases is used. -/
theorem afterRate_add_pending (h : ℝ) :
    afterRate dep la c hk τs h + pendingRate dep la c hk τs h ≤ handedRate dep la c hk τs h := by
  unfold afterRate pendingRate handedRate
  have hs (t : Time) : (∫⁻ p, Y h t p ∂unifiedMeasure) +
      (∫⁻ p, pendingSaving dep la c hk τs h t p ∂unifiedMeasure) ≤
      ∫⁻ p, handedOnly dep la c hk τs h t p ∂unifiedMeasure :=
    (le_lintegral_add ..).trans (lintegral_mono fun p => afterRises_add_pending dep la c hk τs h t p)
  simpa only [zero_add,one_mul] using Service.sustain (q := 0) (a := 1)
    (f := fun t => ∫⁻ p, Y h t p ∂unifiedMeasure)
    (g := fun t => ∫⁻ p, pendingSaving dep la c hk τs h t p ∂unifiedMeasure)
    (h := fun t => ∫⁻ p, handedOnly dep la c hk τs h t p ∂unifiedMeasure)
    (fun t => by rw [zero_mul,zero_add,one_mul]; exact hs t)

/-- A horizon-independent price for removing delay increases from the
unexplained rate. The signed buffer balance telescopes, leaving only
the revision fee in the infinite-horizon inequality. -/
theorem residualRate_mem (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    (c.missed : ℝ≥0∞) * residualRate dep la c hk τs ∈
      Set.Icc (afterRate dep la c hk τs h)
        (afterRate dep la c hk τs h + ENNReal.ofReal (switchRate cfg tp h)) := by
  have he : (longRun fun t => ∫⁻ p, X t p ∂unifiedMeasure) =
      (c.missed : ℝ≥0∞) * residualRate dep la c hk τs := by
    simp only [originalBill,lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact limsup_weighted c.missed (fun t => Erasure.expectedCount (residual dep la c hk τs t))
  rw [← he]
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (lintegral_mono fun p => (afterRises_mem dep la c hk τs h t p).1) _)
  refine (Switch.rate_le dep la c hk hR hh X).trans (add_le_add ?_ le_rfl)
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => tsub_le_iff_right.mpr (afterRises_mem dep la c hk τs h t p).2) _)

end Prices

private theorem withheld_eq (t : Time) (p : U) :
    Restart.withheld dep la c hk t p =
      roomMean (fun r p => ((∑ b ∈ range (blocks dep t),
          min B (demand dep la c hk τs t r p b) : ℕ) : ℝ≥0∞) +
        (residual dep la c hk τs t r p : ℝ≥0∞)) p := by
  rw [Restart.withheld,roomMean]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  let n := speakerSampleCount dep p r t
  have h : Gap.paid 1 n (commandState dep la c hk p r) + (commands dep la c hk t r p : ℝ) = n := by
    unfold Gap.paid commands
    rw [Nat.cast_sum,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl (g := fun _ => 1) fun k _ => ?_) (by simp)
    cases commandState dep la c hk p r (k+1) <;> norm_num [Gap.charge]
  have he := partition dep la c hk τs t r p
  rw [offers,buffered_eq,add_assoc,add_assoc,← residual] at he
  rw [← Nat.cast_add]
  have hc : Gap.paid 1 n (commandState dep la c hk p r) =
      ((∑ b ∈ range (blocks dep t), min B (demand dep la c hk τs t r p b)) +
        residual dep la c hk τs t r p : ℕ) := by
    apply add_left_cancel (a := (commands dep la c hk t r p : ℝ))
    rw [← Nat.cast_add,he,add_comm,h]
  rw [hc,ENNReal.ofReal_natCast]

local notation "Price" => Time → Fin R → ℕ → U → ℝ≥0∞

private theorem debit_bound (pay : Price)
    (hgood : ∀ t j p b, b < blocks dep t → pay t j b p < 1 → timely dep la c j (τs j) kn p b)
    (t : Time) (j : Fin R) (p : U) :
    ((∑ b ∈ range (blocks dep t), min B (demand dep la c hk τs t j p b) : ℕ) : ℝ≥0∞) ≤
      blockPrice dep (pay t) t j p := by
  rw [blockPrice,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  by_cases h : pay t j b p < 1
  · have ht := hgood t j p b (mem_range.mp hb) h
    have hz : demand dep la c hk τs t j p b = 0 := by
      apply card_eq_zero.mpr
      exact filter_eq_empty_iff.mpr fun k _ hc =>
        (missed_deadline dep la c hk τs t j p hc).2 ht
    rw [hz,Nat.min_zero,Nat.cast_zero]
    exact zero_le
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans
    (le_mul_of_one_le_right zero_le (not_lt.mp h))

/-- The new count uses the same deadline charge as the single-block
comparison. A block already available at the request costs nothing,
regardless of how often a window touches that block. -/
theorem service (hR : 0 < R) (pay : Price) (upper : ℝ≥0∞)
    (hm : ∀ t j b, Measurable (pay t j b))
    (hr : longRun (fun t => price dep (pay t) t) ≤ upper)
    (hgood : ∀ t j p b, b < blocks dep t → pay t j b p < 1 → timely dep la c j (τs j) kn p b) :
    ENNReal.ofReal (dep.rate / Real.exp maxClockLogRate) - upper ≤
        frameRate (authorized dep la c τs kn) ∧
    frameRate (offers dep la c hk τs) ≤ frameRate (commands dep la c hk) + upper := by
  refine ⟨(service_of_deadlines dep la c hk τs hR pay upper hm hr hgood).1,?_⟩
  refine transfer_charged dep pay upper hm hr fun t j p => ?_
  rw [offers,buffered_eq,Nat.cast_add,add_comm]
  exact add_le_add (debit_bound dep la c hk τs pay hgood t j p) le_rfl

/-- On the entire prior the commanded mute rate lies between the
unfinanced rate and that rate plus a single deadline allowance. The
predictor and the actual commands have the same asymptotic rate. -/
theorem prediction (pay : Price) (upper : ℝ≥0∞)
    (hm : ∀ t j b, Measurable (pay t j b))
    (hr : longRun (fun t => price dep (pay t) t) ≤ upper)
    (hgood : ∀ t j p b, b < blocks dep t → pay t j b p < 1 → timely dep la c j (τs j) kn p b) :
    Restart.predictionRate dep la c hk ∈
      Set.Icc (residualRate dep la c hk τs) (upper + residualRate dep la c hk τs) := by
  rw [← Restart.withheld_rate dep la c hk]
  constructor
  · refine limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
    rw [withheld_eq dep la c hk τs t p]
    exact mul_le_mul_right (sum_le_sum fun _ _ => le_add_left le_rfl) _
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hr (le_refl (residualRate dep la c hk τs))))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  have hme : Measurable (roomMean (blockPrice dep (pay t) t)) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_prefix dep (hm t) t j)
  dsimp only
  rw [price,Erasure.expectedCount,← lintegral_add_left hme]
  refine lintegral_mono fun p => ?_
  rw [withheld_eq dep la c hk τs t p]
  simp only [roomMean,← mul_add,← sum_add_distrib]
  exact mul_le_mul_right (sum_le_sum fun j _ =>
    add_le_add (debit_bound dep la c hk τs pay hgood t j p) le_rfl) _

end Unisono.Solutions.Tight.Bellman.Supply.Deadline.WindowService
