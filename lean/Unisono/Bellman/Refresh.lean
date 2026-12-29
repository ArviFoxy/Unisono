-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss
import Unisono.Solutions.Adaptive.UnifiedTightCausal
import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Breaks between receiver cache refreshes

After each recovery the receiver records the first play of the new run.
The price of a break determines which suffix of the callback is closed
to repeated starts. Count issued starts before a late request can erase
an initial segment of the commands.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open Finset Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (playAt playAt_mem mem_block_iff)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open scoped Classical

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H]

/-- For a fresh attempt after a failed start in the same callback,
the signed saving of one run of n slots is n*m minus the price of
a possible break. Compare a single run with waiting until refresh.
The two extreme savings are one play followed by a break and an
unbroken suffix. The test minimizes worst regret over this interval.

This local comparison freezes the other costs. The actual play and
mute trace, including any change of continuation, is charged by
entryService_bounds. -/
theorem repeat_entry_regret {m d u x v y : ℝ} {block k i first la : ℕ}
    {held : List (ℕ × ℕ)} {raw : ℝ → Bool}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hb : 0 < block)
    (hi : i + 1 < k) (hf : k - k % block ≤ first)
    (hraw : raw y) (hs : shortEntry u m d la block k held y = false) :
    let accept := entryGuard u m d la block held raw k (some (i,x,v,first)) y
    let full := ((block - k % block : ℕ) : ℝ) * m
    let err := fun (a : Bool) (z : ℝ) => max 0 (if a then -z else z)
    let price := min full (max 0 (d-m))
    (∀ z ∈ Set.Icc (m-d) full, err accept z ≤ price) ∧
      ∀ a : Bool, ∃ z ∈ Set.Icc (m-d) full, price ≤ err a z := by
  intro accept full err price
  have hn : (1 : ℝ) ≤ ((block - k % block : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ block - k % block by have := Nat.mod_lt k hb; omega)
  have hfull : m ≤ full := le_mul_of_one_le_left hm hn
  have hle : m-d ≤ full := (sub_le_self _ hd).trans hfull
  have hgate : accept = true ↔ ¬(m < d ∧ full + m ≤ d) := by
    have hne : k ≠ i + 1 := by omega
    have he : AlgScalar.le (sMul (AlgScalar.ofNat (block - k % block + 1)) m) d =
        decide (full + m ≤ d) := by
      change decide (((block - k % block + 1 : ℕ) : ℝ)*m ≤ d) = _
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have he' : AlgScalar.lt m d = decide (m < d) := rfl
    simp [accept,entryGuard,hraw,hs,waitForRefresh,hne,he,he']
    have : ¬first + k % block < k := by omega
    grind
  constructor
  · intro z hz
    have h0 := hm.trans hfull
    unfold price err
    split
    · rename_i h
      have ht := hgate.mp h
      have h : d-m ≤ full := by
        by_contra! h
        exact ht ⟨by linarith only [h,h0],by linarith only [h]⟩
      exact le_min (max_le h0 (by linarith only [hz.1,h]))
        (max_le_max le_rfl (by linarith only [hz.1]))
    · rename_i h
      have ht := (not_not.mp (mt hgate.mpr h)).2
      exact (max_le h0 hz.2).trans (le_min le_rfl
        (le_max_of_le_right (by linarith only [ht])))
  · intro a
    cases a with
    | false => exact ⟨full,⟨hle,le_rfl⟩,(min_le_left ..).trans (le_max_right ..)⟩
    | true =>
      refine ⟨m-d,⟨le_rfl,hle⟩,?_⟩
      change price ≤ max 0 (-(m-d))
      rw [neg_sub]
      exact min_le_right ..

/-- At the first possible restart the suffix has at most B-2 slots. -/
private theorem wait_after_break {m d : ℝ} {i j b B : ℕ} {x : ℝ} {v : ℝ × ℕ} (hs : b*B ≤ v.2)
    (hm : 0 ≤ m) (hp : ((B-1 : ℕ) : ℝ)*m ≤ d)
    (hi : i+1 < j) (hj : j < B) :
    waitForRefresh m d B (b*B+j) (some (b*B+i,x,v)) = true := by
  change (decide (b*B+j - (b*B+j) % B ≤ v.2) && decide (((B - (b*B+j) % B + 1 : ℕ) : ℝ) * m ≤ d)) = true
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨by omega, (mul_le_mul_of_nonneg_right ?_ hm).trans hp⟩
  exact_mod_cast (show B-j+1 ≤ B-1 by omega)

private theorem block_guard {m d : ℝ} {i b B : ℕ} {x : ℝ} {v : ℝ × ℕ} (hs : b*B ≤ v.2)
    (hm : 0 ≤ m) (hd : m < d) (hp : ((B-1 : ℕ) : ℝ)*m ≤ d)
    (u : ℝ) (hu : 0 ≤ u) (ctrl : Playout ℝ) (la : ℕ) (held : List (ℕ × ℕ))
    (raw : ℕ → ℝ → Bool) (t : ℕ → ℝ) (init : Option (PlayMemory ℝ))
    (plays : ℕ → Option ℝ) :
    let g := fun k last => entryGuard u m d la B held (raw k) k last
    let last := runPlayStep u ctrl g t (b*B) init
    (∀ j, i < j → j < B → plays j =
      (playSampleStep u ctrl (g (b*B+j) (last j)) (t (b*B+j)) (last j) (b*B+j)).2) →
    last (i+1) = some (b*B+i,x,v) → plays (i+1) = none →
    ∀ j, i < j → j < B → plays j = none := by
  intro g last hstep hinit hnone j hi hj
  have inv : ∀ l, i < l → l < B → last l = some (b*B+i,x,v) ∧ plays l = none := by
    intro l hl
    change i+1 ≤ l at hl
    induction l, hl using Nat.le_induction with
    | base => exact fun _ => ⟨hinit,hnone⟩
    | succ l hl ih =>
      intro hlt
      have ⟨hmem,hplay⟩ := ih (by omega)
      have hnext : last (l+1) = some (b*B+i,x,v) := by
        rw [hstep l hl (by omega)] at hplay
        change (playSampleStep u ctrl (g (b*B+l) (last l)) (t (b*B+l)) (last l) (b*B+l)).1 = _
        apply Eq.trans _ hmem
        have hw := (playSampleStep_props (ctrl := ctrl) hu (g (b*B+l) (last l))
          (t (b*B+l)) (last l) (b*B+l)).1
        rw [hplay] at hw
        exact hw
      refine ⟨hnext,?_⟩
      rw [hstep (l+1) (by omega) hlt]
      by_contra h
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)
      have hg := playSampleStep_guard_true _ _ _ _ hy
      have hw := wait_after_break (b := b) (x := x) (v := v) hs hm hp
        (show i+1 < l+1 by omega) hlt
      have hne : b*B+(l+1) ≠ b*B+i+1 := by omega
      have hd' : AlgScalar.lt m d = true := decide_eq_true hd
      simp only [g,entryGuard,hnext,hw,hd',Option.any_some,beq_eq_false_iff_ne.mpr hne,
        Bool.not_true,Bool.false_and,Bool.false_or,Bool.and_false] at hg
      contradiction
  exact (inv j hi hj).2

/-- After an emitted play followed by a mute, the memory either still
points at that play or records a run that started within this block. -/
private theorem after_mute (u : ℝ) (hu : 0 ≤ u) (ctrl : Playout ℝ)
    (g : ℕ → Option (PlayMemory ℝ) → ℝ → Bool) (t : ℕ → ℝ)
    (s : ℕ) (init : Option (PlayMemory ℝ)) {i j : ℕ} (hij : i < j) {y : ℝ} :
    let last := runPlayStep u ctrl g t s init
    let step := fun l => playSampleStep u ctrl (g (s+l) (last l)) (t (s+l)) (last l) (s+l)
    (step i).2 = some y → (step (i+1)).2 = none →
    ∀ a, last (j+1) = some a → a.1 = s+i ∨ s ≤ a.2.2.2 := by
  intro last step hplay hm
  have mem (k : ℕ) : last (k+1) = (step k).1 := rfl
  have props (l : ℕ) := (playSampleStep_props (ctrl := ctrl) hu (g (s+l) (last l))
    (t (s+l)) (last l) (s+l)).1
  change i+1 ≤ j at hij
  induction j, hij using Nat.le_induction with
  | base =>
    have h₁ := props i
    have h₂ := props (i+1)
    unfold step at hplay hm
    rw [hplay] at h₁
    rw [hm] at h₂
    obtain ⟨v,hv⟩ := h₁
    have he : last (i+1+1) = some (s+i,y,v) := Eq.trans h₂ hv
    intro a ha
    rw [he] at ha
    cases ha
    exact Or.inl rfl
  | succ j hj ih =>
    intro a ha
    rw [mem] at ha
    unfold step at ha
    cases h : last (j+1) with
    | none =>
      rw [h] at ha
      simp only [playSampleStep] at ha
      split_ifs at ha; cases ha
      exact Or.inr (Nat.le_add_right _ _)
    | some q =>
      obtain ⟨k,x,v,first⟩ := q
      have hq : k = s+i ∨ s ≤ first := ih _ h
      rw [h] at ha
      simp only [playSampleStep] at ha
      split_ifs at ha <;> cases ha <;> simp only [beq_iff_eq] at * <;> omega

private theorem fold_stop {m d : ℝ} {i b B : ℕ} {x : ℝ}
    (hm : 0 ≤ m) (hd : m < d) (hp : ((B-1 : ℕ) : ℝ)*m ≤ d)
    (u : ℝ) (hu : 0 ≤ u) (ctrl : Playout ℝ) (la : ℕ) (held : List (ℕ × ℕ))
    (raw : ℕ → ℝ → Bool) (t : ℕ → ℝ) (init : Option (PlayMemory ℝ)) (h : i+1 < B)
    {l : ℕ} {y : ℝ} (hli : l < i) :
    let g := fun k last => entryGuard u m d la B held (raw k) k last
    let ls := (foldPlayStep u ctrl g t (init,[]) (List.range' (b*B) B)).2.reverse
    playAt ls (b*B+l) = some y → playAt ls (b*B+(l+1)) = none →
    playAt ls (b*B+i) = some x → playAt ls (b*B+(i+1)) = none →
    ∀ j, i < j → j < B → playAt ls (b*B+j) = none := by
  intro g ls hl hnl hi hnone
  obtain ⟨_,emitted,he,_,hstep⟩ := foldPlayStep_range' u ctrl g t (b*B) B init []
  change ls = _ at he
  rw [List.reverse_nil, List.nil_append] at he
  rw [he, hstep i (by omega)] at hi
  let last := runPlayStep u ctrl g t (b*B) init
  have hmem := (playSampleStep_props (ctrl := ctrl) hu (g (b*B+i) (last i))
    (t (b*B+i)) (last i) (b*B+i)).1
  change (playSampleStep u ctrl (g (b*B+i) (last i)) (t (b*B+i)) (last i) (b*B+i)).2 = _ at hi
  rw [hi] at hmem
  obtain ⟨v,hv⟩ := hmem
  rw [he,hstep l (by omega)] at hl
  rw [he,hstep (l+1) (by omega)] at hnl
  have hs : b*B+i = b*B+l ∨ b*B ≤ v.2 := after_mute u hu ctrl g t (b*B) init hli
    hl hnl (b*B+i,x,v) hv
  exact block_guard (i := i) (b := b) (B := B) (x := x) (v := v) (by omega) hm hd hp u hu ctrl la held
    raw t init (fun j => playAt ls (b*B+j)) (fun j _ hj => he ▸ hstep j hj) hv hnone

/-- A command starts a run exactly when the preceding slot had no
command. The state at index zero is false. -/
def commandStart (x : ℕ → Bool) (k : ℕ) : ℕ :=
  if x k = false ∧ x (k+1) = true then 1 else 0

/-- Did the preceding request or step issue a play for slot k−1? -/
def carrying (k : ℕ) (last : Option (PlayMemory ℝ)) : Bool :=
  last.any fun q => k == q.1 + 1

private def localRun (s : ℕ) : Option (PlayMemory ℝ) → Prop
  | none => False
  | some q => s ≤ q.1 ∧ s ≤ q.2.2.2

/-- The receiver records the first sample on every successful restart.
Mutes retain that record, even if the whole run was late at the device. -/
private theorem memory_step {s k : ℕ} (hk : s ≤ k)
    (u : ℝ) (ctrl : Playout ℝ) (g : ℝ → Bool) (t : ℝ) (a : Option (PlayMemory ℝ))
    (ha : ∀ q, a = some q → q.1 < k) :
    let step := playSampleStep u ctrl g t a k
    (∀ q, step.1 = some q → q.1 < k+1) ∧
    carrying (k+1) step.1 = step.2.isSome ∧
    (localRun s a ∨ (carrying k a = false ∧ step.2.isSome = true) → localRun s step.1) := by
  cases a with
  | none =>
    simp only [playSampleStep]
    split_ifs <;> simp [carrying, localRun, hk]
  | some q =>
    obtain ⟨i,x,v,f⟩ := q
    have hi : i < k := ha _ rfl
    simp only [playSampleStep]
    split_ifs <;> simp_all [carrying, localRun]
    omega

private theorem repeatPrefix_eq {m d : ℝ} (hm : 0 < m) (hd : m < d) (B : ℕ) :
    repeatPrefix m d B = min B (B+1-⌊d/m⌋₊) := by
  let n := min (B+1) ⌊d/m⌋₊
  have hn : (n : ℝ)*m ≤ d := (le_div_iff₀ hm).mp
    ((Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (div_nonneg
      (hm.trans hd).le hm.le)))
  rw [repeatPrefix,ite_eq_left (show AlgScalar.lt m d = true from decide_eq_true hd),
    ite_eq_left (show AlgScalar.lt s0 m = true from decide_eq_true hm)]
  change min B (B+1 - (if decide ((n : ℝ)*m ≤ d) then n else n-1)) = _
  rw [ite_eq_left (decide_eq_true hn)]
  unfold n
  omega

/-- Past this prefix, even a restart with the entire suffix available
would fail the receiver's price test. The zero miss price needs no division. -/
theorem repeatPrefix_wait {m d : ℝ} {B i : ℕ} (hm : 0 ≤ m) (hi : i < B)
    (hp : repeatPrefix m d B ≤ i) : m < d ∧ ((B-i+1 : ℕ) : ℝ)*m ≤ d := by
  have hd : m < d := by
    by_contra h
    rw [repeatPrefix,ite_eq_right (show ¬AlgScalar.lt m d = true from mt of_decide_eq_true h)] at hp
    exact hi.not_ge hp
  refine ⟨hd,?_⟩
  rcases hm.eq_or_lt with rfl | hm
  · rw [mul_zero]
    exact hd.le
  rw [repeatPrefix_eq hm hd] at hp
  exact (le_div_iff₀ hm).mp ((Nat.cast_le.mpr (show B-i+1 ≤ ⌊d/m⌋₊ by omega)).trans
    (Nat.floor_le (div_nonneg (hm.trans hd).le hm.le)))

/-- The start allowance is at most a exactly on this homogeneous
weight region. A given receiver may issue fewer starts because the
remaining timing and cache tests can reject a candidate. -/
theorem commandStartCapacity_le_iff {m d : ℝ} {B a : ℕ} (hm : 0 < m) (ha : 0 < a) :
    commandStartCapacity m d B ≤ a ↔
      B ≤ 2*a ∨ ((B+1-2*a : ℕ) : ℝ)*m ≤ d := by
  rw [commandStartCapacity]
  by_cases h : B ≤ 2*a
  · have hl : repeatPrefix m d B ≤ B := by
      unfold repeatPrefix
      split
      · exact min_le_left ..
      · exact le_rfl
    omega
  rw [or_iff_right h]
  constructor
  · intro hc
    rw [show B+1-2*a = B-2*a+1 by omega]
    exact (repeatPrefix_wait hm.le (lt_of_not_ge h) (by omega)).2
  intro hd
  have hn : (1 : ℝ) < ((B+1-2*a : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < B+1-2*a by omega)
  have hmd := (lt_mul_of_one_lt_left hm hn).trans_le hd
  have hlo : B+1-2*a ≤ ⌊d/m⌋₊ := Nat.le_floor ((le_div_iff₀ hm).mpr hd)
  rw [repeatPrefix_eq hm hmd]
  omega

/-- A local run has stopped. The remaining suffix is too short to
justify starting again before a cache refresh. -/
private theorem local_wait {m d : ℝ} {b B i : ℕ} (hi : i < B)
    (hm : 0 ≤ m) (hp : repeatPrefix m d B ≤ i)
    (u : ℝ) (ctrl : Playout ℝ) (la : ℕ) (held : List (ℕ × ℕ))
    (raw : ℝ → Bool) (t : ℝ) (a : Option (PlayMemory ℝ))
    (h : localRun (b*B) a) (he : carrying (b*B+i) a = false) :
    let g := entryGuard u m d la B held raw (b*B+i) a
    (playSampleStep u ctrl g t a (b*B+i)).2 = none := by
  obtain _ | ⟨k,x,v⟩ := a
  · exact False.elim h
  obtain ⟨hd,hprice⟩ := repeatPrefix_wait hm hi hp
  have hne : (b*B+i == k+1) = false := he
  have hw : waitForRefresh m d B (b*B+i) (some (k,x,v)) = true := by
    change (decide (b*B+i - (b*B+i)%B ≤ v.2) &&
      decide (((B - (b*B+i)%B + 1 : ℕ) : ℝ)*m ≤ d)) = true
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.add_sub_cancel,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨h.2,hprice⟩
  intro g
  have hn (z : ℝ) : g z = false := by
    simp only [g,entryGuard,hw,show AlgScalar.lt m d = true from decide_eq_true hd,
      Option.any_some,hne,Bool.not_true,Bool.false_and,Bool.or_false,Bool.and_false]
  simp only [playSampleStep,hne,hn,Bool.false_eq_true,ite_false]

/-- A start needs a play and the intervening mute before the next
start. Only a play at the right boundary can lack its mute. -/
private theorem spaced_starts (x : ℕ → Bool) (s n : ℕ) :
    2 * (∑ i ∈ range n, commandStart x (s+i)) ≤ n + (x (s+n)).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc s n 1, commandStart]
    cases h : x (s+n) <;> cases x (s+n+1) <;> simp [h] at ih ⊢ <;> omega

private theorem fold_starts {m d : ℝ} {b B : ℕ} (hm : 0 ≤ m)
    (u : ℝ) (ctrl : Playout ℝ) (la : ℕ) (held : List (ℕ × ℕ))
    (raw : ℕ → ℝ → Bool) (t : ℕ → ℝ) (init : Option (PlayMemory ℝ))
    (hinit : ∀ q, init = some q → q.1 < b*B) (x : ℕ → Bool)
    (hprev : x (b*B) = carrying (b*B) init) :
    let g := fun k last => entryGuard u m d la B held (raw k) k last
    let last := runPlayStep u ctrl g t (b*B) init
    let bit := fun i => (playSampleStep u ctrl (g (b*B+i) (last i)) (t (b*B+i))
      (last i) (b*B+i)).2.isSome
    (∀ i < B, x (b*B+i+1) = bit i) →
      x (b*B+B) = carrying (b*B+B) (last B) ∧
      ∑ i ∈ range B, commandStart x (b*B+i) ≤ commandStartCapacity m d B := by
  intro g last bit hx
  let total (n : ℕ) := ∑ i ∈ range n, commandStart x (b*B+i)
  have inv (n : ℕ) (hn : n ≤ B) :
      (∀ q, last n = some q → q.1 < b*B+n) ∧
      x (b*B+n) = carrying (b*B+n) (last n) ∧
      total n ≤ commandStartCapacity m d B ∧
      (0 < total n → localRun (b*B) (last n)) := by
    induction n with
    | zero => exact ⟨hinit,hprev,by simp [total]⟩
    | succ n ih =>
      obtain ⟨hidx, hc, hle, hloc⟩ := ih (by omega)
      have hs := memory_step (Nat.le_add_right (b*B) n) u ctrl (g (b*B+n) (last n))
        (t (b*B+n)) (last n) hidx
      refine ⟨hs.1,(hx n hn).trans hs.2.1.symm,?_⟩
      have he : total (n+1) = total n + commandStart x (b*B+n) := sum_range_succ _ n
      rw [he,commandStart,hc,hx n hn]
      split
      next h =>
        refine ⟨?_,fun _ => hs.2.2 (Or.inr h)⟩
        have hspace : 2 * total n ≤ n := by
          simpa only [hc,h.1,Bool.toNat_false,Nat.add_zero] using spaced_starts x (b*B) n
        rw [commandStartCapacity]
        by_cases hz : total n = 0
        · omega
        have hallowed : n < repeatPrefix m d B := by
          by_contra! hdeny
          have hw := local_wait (b := b) hn hm hdeny u ctrl la held (raw (b*B+n))
            (t (b*B+n)) (last n) (hloc (by omega)) h.1
          exact Bool.false_ne_true ((congrArg Option.isSome hw.symm).trans h.2)
        omega
      next => exact ⟨hle,fun h => hs.2.2 (Or.inl (hloc h))⟩
  obtain ⟨_,hb,hcount,_⟩ := inv B le_rfl
  exact ⟨hb,hcount⟩

variable [pop : WorldPrior ℝ] [TimingSupport pop]

omit [TimingSupport pop] in
/-- Propagate the carry bit and count starts through one real receiver
request. A rejected request issues nothing, even if it retains memory. -/
theorem asked_starts (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (now report : ℝ)
    {b B : ℕ} (hb : cfg.outBlock r = B) (hB : 0 < B) (hm : 0 ≤ p.weights.missed)
    (x : ℕ → Bool) (hinit : ∀ q, assocGet st.lastPlayed r none = some q → q.1 < b*B)
    (hprev : x (b*B) = carrying (b*B) (assocGet st.lastPlayed r none)) :
    let out := stepAsked cfg p h st now r (List.range' (b*B) B) report
    (∀ i < B, x (b*B+i+1) = (playAt out.plays (b*B+i)).isSome) →
      x (b*B+B) = carrying (b*B+B) (assocGet out.state.lastPlayed r none) ∧
      ∑ i ∈ range B, commandStart x (b*B+i) ≤
        commandStartCapacity p.weights.missed p.weights.discontinuities B := by
  subst B
  let B := cfg.outBlock r
  let ls := List.range' (b*B) B
  intro out he
  have ha := stepAsked_eq_foldPlayStep cfg p h st now r ls report
  dsimp only at ha
  split at ha
  · rename_i ref read target _ _ _
    let orig := stepAskedOrig1 cfg p st now r ls report
    let g := guardedAt cfg p h st r orig ref read
    let t := stepAskedTarget cfg p h st r orig ref read
    let init := assocGet st.lastPlayed r none
    obtain ⟨hmem,emitted,hls,_,hx⟩ :=
      foldPlayStep_range' p.knobs.speedBound p.playout g t (b*B) B init []
    rw [List.reverse_nil,List.nil_append] at hls
    have ho : assocGet out.state.lastPlayed r none = runPlayStep p.knobs.speedBound
        p.playout g t (b*B) init B := ha.1.trans hmem
    have hp : out.plays = emitted := ha.2.trans hls
    rw [ho]
    apply fold_starts hm p.knobs.speedBound p.playout p.lookahead st.held
      (stepAskedGuard cfg p h st r orig ref read) t init hinit x hprev
    intro i hi
    rw [he i hi,hp,hx i hi]
    rfl
  · have hz (i) (hi : i < B) : x (b*B+i+1) = false := by
      rw [he i hi,show out.plays = [] from ha.2]
      rfl
    constructor
    · have hp : x (b*B+B) = false := by
        have := hz (B-1) (by unfold B; omega)
        rwa [show b*B+(B-1)+1 = b*B+B by unfold B; omega] at this
      rw [hp,show assocGet out.state.lastPlayed r none = assocGet st.lastPlayed r none from ha.1]
      cases hq : assocGet st.lastPlayed r none with
      | none => rfl
      | some q =>
        have hh : q.1 < b*B := hinit q hq
        simp only [carrying,Option.any_some,eq_comm (a := false),beq_eq_false_iff_ne]
        unfold B at *
        omega
    · exact le_trans (le_of_eq (sum_eq_zero fun i hi => by
        have h := hz i (mem_range.mp hi)
        unfold B at h
        simp [commandStart,h])) (Nat.zero_le _)

omit [TimingSupport pop] in
theorem asked_second_break_stops (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (now report : ℝ)
    {i b B : ℕ} {x : ℝ} (hb : cfg.outBlock r = B)
    (hu : 0 ≤ p.knobs.speedBound) (hm : 0 ≤ p.weights.missed)
    (hd : p.weights.missed < p.weights.discontinuities)
    (hp : ((B-1 : ℕ) : ℝ)*p.weights.missed ≤ p.weights.discontinuities) (hi : i+1 < B)
    {l : ℕ} {y : ℝ} (hli : l < i) :
    let ls := (stepAsked cfg p h st now r (List.range' (b*B) B) report).plays
    playAt ls (b*B+l) = some y → playAt ls (b*B+(l+1)) = none →
    playAt ls (b*B+i) = some x → playAt ls (b*B+(i+1)) = none →
    ∀ j, i < j → j < B → playAt ls (b*B+j) = none := by
  subst B
  intro ls hl hnl hplay
  have he := stepAsked_eq_foldPlayStep cfg p h st now r
    (List.range' (b*cfg.outBlock r) (cfg.outBlock r)) report
  dsimp only at he
  unfold ls at *
  split at he
  · rename_i ref read target _ _ _
    rw [he.2] at hl hnl hplay ⊢
    let orig := stepAskedOrig1 cfg p st now r (List.range' (b*cfg.outBlock r) (cfg.outBlock r)) report
    exact fold_stop hm hd hp _ hu p.playout p.lookahead st.held
      (stepAskedGuard cfg p h st r orig ref read) (stepAskedTarget cfg p h st r orig ref read)
      (assocGet st.lastPlayed r none) hi hli hl hnl hplay
  · rw [he.2] at hplay
    cases hplay

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (p : UnifiedSpace H R) (r : Fin R)

local notation "B" => AlgConfig.outBlock (AlgConfig.ofDeployment dep) r
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (S) (W) la r

include hk in
private theorem current_block (b : ℕ) :
    let d := (W).speaker r
    let cfg := AlgConfig.ofDeployment dep
    let params := tightParamsOfDeployment dep la c kn
    ∃ (st : AlgState H R ℝ) (now : ℝ), ∀ j < B,
      F (b*B+j) = if d.asked b < d.out (b*B+j) then
        playAt (stepAsked cfg params (dep.host r) st now r
          (List.range' (b*B) B) (d.reported b)).plays (b*B+j)
        else none := by
  intro d cfg params
  obtain ⟨n,hbn,he⟩ := unifiedTightSolution_exists_asked_step dep la c hk p la r b
  let h := dep.host r
  let st := tightHostStateAt dep la c kn (W) la h n
  let now := ((W).clock h).read (d.asked b)
  refine ⟨st,now,fun j hj => ?_⟩
  have hblk : d.block b = List.range' (b*B) B := by
    rw [outBlock_eq]
    change List.range' (b*_) ((b+1)*dep.devBlockSize (some (dep.device r)) - b*_) = _
    rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
  have hmem : b*B+j ∈ d.block b := by
    rw [hblk,List.mem_range'_1]
    omega
  let ls := (stepAsked cfg params h st now r (d.block b) (d.reported b)).plays
  let held := ((S).states (W) la n).held h
  have ha : playable la held (playAt ls (b*B+j)) = playAt ls (b*B+j) := by
    cases hy : playAt ls (b*B+j) with
    | none => rfl
    | some x =>
      exact stepAsked_proposed_playable dep la c hk p r n now (d.block b) (d.reported b)
        (playAt_mem hy)
  have hp := unifiedTightSolution_plays_at_asked_step dep la c kn p la r hmem hbn he
  change F (b*B+j) = if d.asked b < d.out (b*B+j) then
    playable la held (playAt ls (b*B+j)) else none at hp
  rw [hp, ha, ← hblk]

include hk in
/-- No third break can follow two breaks in a funded callback.
The request can initially be late. After the first play, the remaining
output times are all strictly later than that request. -/
theorem second_break_stops_block (b : ℕ) {i j : ℕ} (hij : i < j) (hj : j < B)
    (hd : (c.missed : ℝ) < c.discontinuities)
    (hp : ((B - 1 : ℕ) : ℝ) * c.missed ≤ c.discontinuities)
    (hi' : discontinuityAt (F) (b*B+i) = 1) (hj' : discontinuityAt (F) (b*B+j) = 1) :
    ∀ l, j < l → l < B → F (b*B+l) = none := by
  intro l hjl hl
  rw [unifiedTightSolution_discontinuityAt_eq_some_none dep la c hk] at hi' hj'
  obtain ⟨hi,hi1⟩ := of_not_not (fun h => Nat.zero_ne_one ((ite_eq_right h).symm.trans hi'))
  obtain ⟨hj0,hj1⟩ := of_not_not (fun h => Nat.zero_ne_one ((ite_eq_right h).symm.trans hj'))
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hj0
  obtain ⟨st,now,h⟩ := current_block dep la c hk p r b
  have ht : ((W).speaker r).asked b < ((W).speaker r).out (b*B+i) := by
    by_contra hn
    rw [h _ (by omega),ite_eq_right hn] at hx
    cases hx
  have eq (q : ℕ) (hq : i ≤ q) (hq' : q < B) :=
    (h q hq').trans (ite_eq_left (ht.trans_le (((W).speaker r).out_strictMono.monotone
      (Nat.add_le_add_left hq (b*B)))))
  rw [eq i le_rfl (by omega)] at hx
  rw [eq j hij.le hj] at hy
  rw [add_assoc,eq (i+1) (by omega) (by omega)] at hi1
  rw [add_assoc,eq (j+1) (by omega) (by omega)] at hj1
  rw [eq l (by omega) hl]
  exact asked_second_break_stops _ (tightParamsOfDeployment dep la c kn) _ st _ now _ rfl
    hk.speedBound_nonneg c.missed.coe_nonneg hd hp (by omega) hij hx hi1 hy hj1 l hjl hl

omit pop in
private theorem card_pair (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → False) : s.card ≤ 2 := by
  by_contra! ht
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp ht
  rcases lt_or_gt_of_ne hij with h₁|h₁
  · rcases lt_or_gt_of_ne hjk with h₂|h₂
    · exact h _ hi _ hj _ hk h₁ h₂
    rcases lt_or_gt_of_ne hik with h₃|h₃
    · exact h _ hi _ hk _ hj h₃ h₂
    · exact h _ hk _ hi _ hj h₃ h₁
  · rcases lt_or_gt_of_ne hik with h₂|h₂
    · exact h _ hj _ hi _ hk h₁ h₂
    rcases lt_or_gt_of_ne hjk with h₃|h₃
    · exact h _ hj _ hk _ hi h₃ h₂
    · exact h _ hk _ hj _ hi h₃ h₁

omit pop in
/-- Count either issued stops or audible interruptions. The second
stop need only rule out another play within the same callback. -/
theorem callback_count_le {m d : ℝ} {block : ℕ} (f : ℕ → ℕ)
    (hf : ∀ k, f k ≤ 1)
    (stop : m < d → ((block-1 : ℕ) : ℝ)*m ≤ d →
      ∀ i j k, i < j → j < k → k < block → f i = 1 → f j = 1 → f k = 0) :
    ∑ k ∈ range block, f k ≤ refreshCapacity m d block := by
  let s := (range block).filter fun k => f k = 1
  have eq : ∑ k ∈ range block, f k = s.card := by
    have : s.card = ∑ _k ∈ s, (1 : ℕ) := by simp
    rw [this]
    unfold s
    rw [sum_filter]
    exact sum_congr rfl fun k _ => by have := hf k; split <;> omega
  have hs := card_le_card (filter_subset (fun k => f k = 1) (range block))
  rw [card_range] at hs
  rw [eq,refreshCapacity]
  split
  · rename_i h
    have hd : m < d := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hp : ((block-1 : ℕ) : ℝ)*m ≤ d := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    refine le_min (card_pair s ?_) hs
    intro i hi j hj k hk' hij hjk
    have he := stop hd hp i j k hij hjk (mem_range.mp (mem_filter.mp hk').1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact Nat.zero_ne_one (he.symm.trans (mem_filter.mp hk').2)
  exact hs

omit pop in
theorem callback_prefix {block count : ℕ} (hb : 0 < block) (f : ℕ → ℕ)
    (h : ∀ b, ∑ k ∈ range block, f (b*block+k) ≤ count) (K : ℕ) :
    ∑ k ∈ range K, f k ≤ (K / block + 1) * count := by
  have h' : ∀ n, ∑ k ∈ range (n*block), f k ≤ n * count := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.succ_mul]
      exact Nat.add_le_add ih (h n)
  apply le_trans _ (h' (K/block+1))
  apply sum_le_sum_of_subset (range_mono _)
  rw [Nat.add_mul,one_mul,Nat.mul_comm (K/block)]
  have := Nat.mod_add_div K block
  have := Nat.mod_lt K hb
  omega

omit pop in
theorem callback_count_rate {bound block slack : ℕ} (hcap : bound = block ∨ bound ≤ slack) (hb : 0 < block) (f : ℕ → ℕ)
    (hf : ∀ k, f k ≤ 1) (h : ∀ b, ∑ k ∈ range block, f (b*block+k) ≤ bound)
    (K : ℕ) : (∑ k ∈ range K, (f k : ℝ)) ≤
      (bound : ℝ) / block * K + slack := by
  have hbp : 0 < (block : ℝ) := Nat.cast_pos.mpr hb
  by_cases he : bound = block
  · rw [he, div_self hbp.ne', one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg slack))
    calc
      _ ≤ ∑ _k ∈ range K, (1 : ℝ) := sum_le_sum fun k _ => by exact_mod_cast hf k
      _ = _ := by simp
  have hc : bound ≤ slack := hcap.resolve_left he
  have hd : ((K / block : ℕ) : ℝ) ≤ (K : ℝ) / block := by
    rw [le_div_iff₀ hbp]
    exact_mod_cast Nat.div_mul_le_self K block
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr (callback_prefix hb f h K)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have hc' : (bound : ℝ) ≤ slack := by exact_mod_cast hc
  refine add_le_add ((mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans_eq ?_) hc'
  ring

local notation "cap" => refreshCapacity (c.missed : ℝ) c.discontinuities B

include hk in
/-- Breaks are charged to the callback containing the final played
sample, including a break on its last slot. -/
theorem breaks_per_callback (b : ℕ) :
    ∑ k ∈ range B, discontinuityAt (F) (b*B+k) ≤ cap := by
  refine callback_count_le _ (fun k => by unfold discontinuityAt; split <;> simp) ?_
  intro hd hp i j k hij hjk hkb hi hj
  have hnone := second_break_stops_block dep la c hk p r b hij (hjk.trans hkb)
    hd hp hi hj k hjk hkb
  simp [discontinuityAt,hnone]

include hk in
theorem breaks_prefix (K : ℕ) :
    ∑ k ∈ range K, discontinuityAt (F) k ≤ (K / B + 1) * cap :=
  callback_prefix (by rw [outBlock_eq]; exact dep.devBlockSize_pos _)
    _ (breaks_per_callback dep la c hk p r) K

include hk in
/-- The prefix pays at most two additional breaks at the horizon.
There is no additive term per decision window. -/
theorem breaks_prefix_rate (K : ℕ) :
    (∑ k ∈ range K, (discontinuityAt (F) k : ℝ)) ≤
      (cap : ℝ) / B * K + 2 := by
  simpa only [Nat.cast_ofNat] using callback_count_rate (bound := cap) (slack := 2) (by
    rw [refreshCapacity]
    split
    · exact Or.inr (min_le_left ..)
    · exact Or.inl rfl) (by rw [outBlock_eq]; exact dep.devBlockSize_pos _)
    (fun k => discontinuityAt (F) k) (fun k => by unfold discontinuityAt; split <;> simp)
    (breaks_per_callback dep la c hk p r) K

end Unisono.Solutions.Tight.Bellman
