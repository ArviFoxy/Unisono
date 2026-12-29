-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Callback
import Unisono.Solutions.Adaptive.UnifiedTightStartup
import Unisono.Solutions.Adaptive.UnifiedTightMutes
import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Feasible source positions on the actual receiver trajectory

The comparison uses the buffer and the previous proposal at the time of
each command. A changed action could change later states. Those changes
belong to the continuation comparison. The device deadline is separate
from the information available to a receiver.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Position
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

section Cache
variable {cb la : ℕ} {held : List (ℕ × ℕ)}

private theorem separated (hb : 0 < cb) (hs : AlignedSepHeld cb held)
    {i j : ℕ × ℕ} (hi : i ∈ held) (hj : j ∈ held) :
    i = j ∨ i.2 < j.1 ∨ j.2 < i.1 := by
  induction held with
  | nil => contradiction
  | cons p rest ih =>
    obtain ⟨_,_,_,h,hr⟩ := hs
    rcases List.mem_cons.mp hi with rfl | hi1 <;> rcases List.mem_cons.mp hj with rfl | hj1
    · exact .inl rfl
    · exact .inr (.inl (lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) (h j hj1)))
    · exact .inr (.inr (lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) (h i hi1)))
    · exact ih hr hi1 hj1

private theorem edges (hb : 0 < cb) (hs : AlignedSepHeld cb held)
    {i : ℕ × ℕ} (hi : i ∈ held) {q : ℕ} (hq : q = i.2 ∨ q+1 = i.1) :
    ¬frameHeld held q := by
  intro hf
  obtain ⟨j,hj,h⟩ := List.any_eq_true.mp hf
  have hjq : j.1 ≤ q ∧ q < j.2 := of_decide_eq_true h
  have hlen := (hs.mem_props i hi).2.2
  rcases separated hb hs hi hj with rfl | hl | hr <;> omega

/-- With separated intervals, touching the nearest missing frame on
either side is allowed. At frame zero there is no left constraint. -/
theorem span_iff (hb : 0 < cb) (hs : AlignedSepHeld cb held) (ha : 0 < la) (x : ℝ) :
    candPlayableK la held x ↔ ∃ i ∈ held,
      x ∈ Set.Icc (positionSpan (K := ℝ) la i).1 (positionSpan (K := ℝ) la i).2 := by
  have h1 : (1 : ℝ) ≤ la := by exact_mod_cast (show 1 ≤ la from ha)
  constructor
  · intro h
    obtain ⟨hx,win⟩ := candPlayableK_window ha h
    have hf := Nat.floor_le hx
    have ht := Nat.lt_floor_add_one x
    have hit := win ⌊x⌋₊ (abs_lt.mpr ⟨by linarith only [ht,h1],by linarith only [hf,h1]⟩)
    obtain ⟨i,hi,hq⟩ := List.any_eq_true.mp hit
    have hiq : i.1 ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < i.2 := of_decide_eq_true hq
    refine ⟨i,hi,?_,?_⟩
    · change ((if i.1 == 0 then 0 else i.1 + (la-1) : ℕ) : ℝ) ≤ x
      by_cases hz : i.1 = 0
      · simpa only [hz,beq_self_eq_true,↓reduceIte,Nat.cast_zero] using hx
      rw [ite_eq_right (fun h => hz (eq_of_beq h))]
      have hl : ((i.1-1 : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (le_trans (Nat.sub_le ..) hiq.1)).trans hf
      have hn := mt (win (i.1-1)) (edges hb hs hi (.inr (by omega)))
      rw [abs_of_nonpos (sub_nonpos.mpr hl),Nat.cast_sub (by omega : 1 ≤ i.1),Nat.cast_one] at hn
      rw [Nat.cast_add,Nat.cast_sub ha,Nat.cast_one]
      linarith only [hn]
    · change x ≤ (i.2 : ℝ) - la
      have he : x < (i.2 : ℝ) := ht.trans_le (by exact_mod_cast (Nat.succ_le_of_lt hiq.2))
      have hn := mt (win i.2) (edges hb hs hi (.inl rfl))
      rw [abs_of_nonneg (sub_nonneg.mpr he.le)] at hn
      linarith only [hn]
  · rintro ⟨i,hi,lo,up⟩
    change ((if i.1 == 0 then 0 else i.1+(la-1) : ℕ) : ℝ) ≤ x at lo
    change x ≤ (i.2 : ℝ) - la at up
    have hx := (Nat.cast_nonneg _).trans lo
    refine Callback.cache ha hx le_rfl le_rfl (List.any_eq_true.mpr ⟨i,hi,decide_eq_true ?_⟩)
    change i.1 ≤ ⌊x⌋₊ - (la-1) ∧ ceilSlots x + la ≤ i.2
    have hl := (Nat.le_floor_iff hx).mpr lo
    rw [ceilSlots_eq]
    have hp : (la : ℝ) ≤ i.2 := by linarith only [hx,up]
    have hn : la ≤ i.2 := by exact_mod_cast hp
    have hu : ⌈x⌉₊ ≤ i.2 - la := Nat.ceil_le.mpr (by rwa [Nat.cast_sub hn])
    split at hl <;> simp only [beq_iff_eq] at * <;> omega

private theorem intersect (sw : ℕ) (old : Bool) (band : ℝ × ℝ) (i : ℕ × ℕ) :
    (positionIn la sw old band i).isSome ↔
    ∃ x ∈ Set.Icc band.1 band.2, x ∈ Set.Icc (positionSpan (K := ℝ) la i).1 (positionSpan (K := ℝ) la i).2 ∧
      (old → x < sw) := by
  let a := positionSpan (K := ℝ) la i
  let z := max band.1 a.1
  have he : (positionIn la sw old band i).isSome ↔
      z ≤ min band.2 a.2 ∧ (old → z < sw) := by
    change (if decide (z ≤ min band.2 a.2) && (!old || decide (z < sw))
      then some z else none).isSome ↔ _
    cases old <;> simp
  rw [he,le_min_iff]
  constructor
  · rintro ⟨⟨h,h'⟩,hs⟩
    exact ⟨z,⟨le_max_left ..,h⟩,⟨le_max_right ..,h'⟩,hs⟩
  · rintro ⟨x,⟨l,h⟩,⟨l',h'⟩,hs⟩
    have hz : z ≤ x := max_le l l'
    exact ⟨⟨hz.trans h,hz.trans h'⟩,fun b => hz.trans_lt (hs b)⟩

private theorem search (hb : 0 < cb) (hs : AlignedSepHeld cb held) (ha : 0 < la)
    (sw : ℕ) (old : Bool) (band : ℝ × ℝ) :
    (held.any fun i => (positionIn la sw old band i).isSome) ↔
      ∃ x, candPlayableK la held x ∧ x ∈ Set.Icc band.1 band.2 ∧ (old → x < sw) := by
  simp only [List.any_eq_true,intersect,span_iff hb hs ha]
  constructor
  · rintro ⟨i,hi,x,hx,h,h'⟩
    exact ⟨x,⟨i,hi,h⟩,hx,h'⟩
  · rintro ⟨x,⟨i,hi,h⟩,hx,h'⟩
    exact ⟨i,hi,x,hx,h,h'⟩

end Cache

/-- Motion allowed before choosing a pace or a priced restart. The
restart bound is the lower limit shared by both restart candidates. -/
def motion (u : ℝ) (k : ℕ) (last : Option (PlayMemory ℝ)) (x : ℝ) : Prop :=
  match last with
  | none => True
  | some (i,y,_,_) =>
    if k == i+1 then x ∈ Set.Icc (y+1-u) (y+1+u) else y+(1+u) ≤ x

private def clip (u : ℝ) (k : ℕ) (last : Option (PlayMemory ℝ)) (lo hi : ℝ) :=
  match last with
  | none => (lo,hi)
  | some (i,y,_,_) =>
    if k == i+1 then (max lo (y+1-u),min hi (y+1+u)) else (max lo (y+(1+u)),hi)

private theorem clip_iff (u : ℝ) (k : ℕ) (last : Option (PlayMemory ℝ)) (lo hi x : ℝ) :
    x ∈ Set.Icc (clip u k last lo hi).1 (clip u k last lo hi).2 ↔
    motion u k last x ∧ lo ≤ x ∧ x ≤ hi := by
  cases last with
  | none => simp [motion,clip]
  | some a =>
    rcases a with ⟨i,y,v,f⟩
    simp only [clip,motion]
    split <;> simp only [Set.mem_Icc,max_le_iff,le_min_iff] <;> tauto

private theorem invert {rate : ℝ} (hr : 0 < rate)
    (out read ref lo hi width x : ℝ) :
    (max (ref-width) (ref+(out-read-hi)*rate) ≤ x ∧
      x ≤ min (ref+width) (ref+(out-read-lo)*rate)) ↔
    out - (read+(x-ref)*(1/rate)) ∈ Set.Icc lo hi ∧ |ref-x| ≤ width := by
  rw [max_le_iff,le_min_iff,Set.mem_Icc,abs_le,mul_one_div]
  have h₁ : ref+(out-read-hi)*rate ≤ x ↔ out-read-hi ≤ (x-ref)/rate := by
    rw [le_div_iff₀ hr]
    constructor <;> intro h <;> linarith only [h]
  have h₂ : x ≤ ref+(out-read-lo)*rate ↔ (x-ref)/rate ≤ out-read-lo := by
    rw [div_le_iff₀ hr]
    constructor <;> intro h <;> linarith only [h]
  rw [h₁,h₂]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> constructor <;> constructor <;>
    linarith only [a,b,c,d]

variable {H : Type} {R : ℕ} [DecidableEq H]
section Timing
variable (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
  (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (ref : ℕ) (read : ℝ)
  (k : ℕ) (last : Option (PlayMemory ℝ))

local notation "sp" => stepAskedSyncPair cfg h st orig
local notation "raw" => stepAskedGuard cfg p h st r orig ref read k
local notation "band" => positionBand cfg p h st r orig ref read k last
local notation "sw" => (st.switchFrame : ℝ)
local notation "cool" => (levelSwitchCooldown cfg p.knobs : ℝ)

omit [DecidableEq H] in
private theorem anchor_iff (old : Bool) (x : ℝ) :
    ((if old then sw - cool else sw) ≤ x ∧ (old → x < sw)) ↔
      sw ≤ x + cool ∧ (old ↔ x < sw) := by
  cases old
  · simp only [Bool.false_eq_true,false_implies,and_true,false_iff,not_lt]
    exact ⟨fun h => ⟨h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),h⟩,And.right⟩
  · simp only [↓reduceIte,true_implies,true_iff,sub_le_iff_le_add]

private theorem side_iff (hr : 0 < cfg.rate) (old : Bool) (x : ℝ) :
    (candPlayableK p.lookahead st.held x ∧ x ∈ Set.Icc (band old).1 (band old).2 ∧
        (old → x < sw)) ↔
      motion p.knobs.speedBound k last x ∧ raw x ∧ (old ↔ x < sw) := by
  let out := (sp).1 + (sp).2 * (k * (1 / cfg.rate))
  let levels := if old then st.prevLevels else st.levels
  let level := max 0 (min (assocGet levels r 0) p.knobs.maxLat)
  let gate := p.knobs.lqrGateFrac * p.syncErrGate
  let limit := p.knobs.maxLat + p.knobs.lqrClampDur
  let width := (limit + cfg.capBufDur) * cfg.rate
  let lo := max 0 (level-gate)
  let hi := min limit (level+gate)
  let lower := max (if old then sw - cool else sw)
    (max (ref-width) (ref+(out-read-hi)*cfg.rate))
  let upper := min (ref+width) (ref+(out-read-lo)*cfg.rate)
  have he : band old = clip p.knobs.speedBound k last lower upper := by
    cases last with
    | none => rfl
    | some a => rcases a with ⟨i,y,v,f⟩; rfl
  have sel (hside : old ↔ x < sw) : Callback.selected p st r x = level := by
    unfold Callback.selected
    cases old with
    | true => exact ite_eq_left (decide_eq_true (hside.mp rfl))
    | false =>
      exact ite_eq_right (fun hlt => Bool.false_ne_true (hside.mpr (of_decide_eq_true hlt)))
  rw [he,clip_iff,Callback.guard_iff]
  unfold lower upper
  rw [max_le_iff, @and_assoc (_ ≤ x) (_ ≤ x) (x ≤ _), invert hr]
  constructor
  · rintro ⟨hc,⟨hm,ha,hw⟩,hs⟩
    obtain ⟨ht,hx⟩ := (anchor_iff cfg p st old x).mp ⟨ha,hs⟩
    rw [sel hx]
    exact ⟨hm,⟨hc,hw.1,hw.2,ht⟩,hx⟩
  · rintro ⟨hm,⟨hc,hd,hw,ht⟩,hx⟩
    obtain ⟨ha,hs⟩ := (anchor_iff cfg p st old x).mpr ⟨ht,hx⟩
    rw [sel hx] at hd
    exact ⟨hc,⟨hm,ha,hd,hw⟩,hs⟩

/-- The executable test decides existence over real source positions.
The interval endpoint at the schedule change belongs to the new level. -/
theorem positionOpen_iff (hr : 0 < cfg.rate) (ha : 0 < p.lookahead)
    (hb : 0 < cfg.capBlock) (hs : AlignedSepHeld cfg.capBlock st.held) :
    positionOpen cfg p h st r orig ref read k last ↔
      ∃ x, motion p.knobs.speedBound k last x ∧ raw x := by
  unfold positionOpen
  dsimp only
  rw [Bool.or_eq_true,search hb hs ha,search hb hs ha]
  have hside := side_iff cfg p h st r orig ref read k last hr
  constructor
  · rintro (⟨x,hx⟩|⟨x,hx⟩)
    · have a := (hside true x).mp hx
      exact ⟨x,a.1,a.2.1⟩
    · have a := (hside false x).mp hx
      exact ⟨x,a.1,a.2.1⟩
  · rintro ⟨x,hm,hg⟩
    by_cases hx : x < sw
    · exact Or.inl ⟨x,(hside true x).mpr ⟨hm,hg,iff_of_true rfl hx⟩⟩
    · exact Or.inr ⟨x,(hside false x).mpr ⟨hm,hg,iff_of_false Bool.false_ne_true hx⟩⟩

end Timing

private theorem candidate_motion {u target x : ℝ} {ctrl : Playout ℝ}
    {last : Option (PlayMemory ℝ)} {k : ℕ} {g : ℝ → Bool} (hu : 0 ≤ u)
    (ha : availablePosition u ctrl target last k g = some x) : motion u k last x := by
  cases last with
  | none => trivial
  | some a =>
    rcases a with ⟨i,y,v⟩
    have hp := (playSampleStep_props (ctrl := ctrl) hu g target
      (some (i,y,v)) k).2 i y v x rfl ha
    simp only [motion,beq_iff_eq]
    split
    next h =>
      obtain ⟨hl,hr⟩ := abs_le.mp (hp.1 h)
      constructor <;> linarith only [hl,hr]
    next h => simpa only [add_assoc] using hp.2 h

private theorem slope_le (cfg : AlgConfig H R ℝ) (h : H) (st : AlgState H R ℝ) (orig : ℝ) :
    (stepAskedSyncPair cfg h st orig).2 ≤
      1 + (maxRelSkewK : ℝ) / (1 - maxRelSkewK) := by
  rw [maxRelSkewK_real]
  unfold stepAskedSyncPair
  split
  · change (1 : ℝ) ≤ _
    norm_num
  cases st.sync with
  | none =>
    change (1 : ℝ) ≤ _
    norm_num
  | some info =>
    change 1 / (1 + clampSkewK info.slope) ≤ _
    refine (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 999 / 1000)
      (one_add_clampSkewK_ge info.slope)).trans ?_
    norm_num

/-- The implemented position search cannot bridge a larger rise between
adjacent plays inside one callback. The two previous velocities, targets
and remaining cache may be arbitrary. Across callbacks the affine clock
estimate can change, so the same test need not force a break. -/
theorem adjacent_play_le_bridgeLimit (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (ref : ℕ) (read : ℝ) (k : ℕ)
    (hr : 0 < cfg.rate) (hu : 0 ≤ p.knobs.speedBound) (ctrl : Playout ℝ)
    (last : Option (PlayMemory ℝ)) (a b x y v : ℝ) (i : ℕ)
    (hx : availablePosition p.knobs.speedBound ctrl a last k
      (guardedAt cfg p h st r orig ref read k last) = some x)
    (hy : availablePosition p.knobs.speedBound ctrl b (some (k,x,v,i)) (k+1)
      (guardedAt cfg p h st r orig ref read (k+1) (some (k,x,v,i))) = some y) :
    Callback.selected p st r y - Callback.selected p st r x ≤ bridgeLimit cfg p := by
  have gx : stepAskedGuard cfg p h st r orig ref read k x :=
    (Bool.and_eq_true_iff.mp (playSampleStep_guard_true (u := p.knobs.speedBound)
      (ctrl := ctrl) _ a last k hx)).1
  have gy : stepAskedGuard cfg p h st r orig ref read (k+1) y :=
    (Bool.and_eq_true_iff.mp (playSampleStep_guard_true (u := p.knobs.speedBound)
      (ctrl := ctrl) _ b (some (k,x,v,i)) (k+1) hy)).1
  have gl := ((Callback.guard_iff _ _ _ _ _ _ _ _ _ _).mp gx).2.1.2.trans (min_le_right ..)
  have gr := (le_max_right ..).trans ((Callback.guard_iff _ _ _ _ _ _ _ _ _ _).mp gy).2.1.1
  have hm := candidate_motion hu hy
  simp only [motion,beq_self_eq_true,↓reduceIte] at hm
  let sp := stepAskedSyncPair cfg h st orig
  let age := Callback.age sp.1 sp.2 (1 / cfg.rate) ref read
  have dh : age (k+1) y - age k x ≤
      ((maxRelSkewK : ℝ) / (1 - maxRelSkewK) + p.knobs.speedBound) / cfg.rate := by
    have he : age (k+1) y - age k x = (sp.2 - (y-x)) / cfg.rate := by
      unfold age Callback.age
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [he]
    refine div_le_div_of_nonneg_right ?_ hr.le
    have hs : sp.2 ≤ 1 + (maxRelSkewK : ℝ) / (1 - maxRelSkewK) := slope_le cfg h st orig
    linarith only [hs,hm.1]
  let gate := p.knobs.lqrGateFrac * p.syncErrGate
  change age k x ≤ Callback.selected p st r x + gate at gl
  change Callback.selected p st r y - gate ≤ age (k+1) y at gr
  change _ ≤ gate + gate + ((maxRelSkewK : ℝ) / (1 - maxRelSkewK) + p.knobs.speedBound) / cfg.rate
  linarith only [gl,gr,dh]

/-- Both an accepted candidate and an explicit deferral witness a
feasible position. They need not use the same restart candidate. -/
private theorem candidate {u target : ℝ} {ctrl : Playout ℝ}
    {last : Option (PlayMemory ℝ)} {k : ℕ} {cache delivered g raw : ℝ → Bool}
    (hu : 0 ≤ u) (hsub : ∀ x, g x → raw x)
    (ok : let why := candidateFailure u ctrl target last k cache delivered g raw
          why = none ∨ why = some .deferred) :
    ∃ x, motion u k last x ∧ raw x := by
  dsimp only [candidateFailure] at ok
  split at ok
  next x hx =>
    split at ok
    next hp =>
      rcases Bool.or_eq_true_iff.mp hp with hg|hg
      · exact ⟨x,candidate_motion hu hx,hsub x hg⟩
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hg
      exact ⟨z,candidate_motion hu hz,hsub z
        (playSampleStep_guard_true (u := u) (ctrl := ctrl) g target last k hz)⟩
    · split at ok
      next hp =>
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hp
        exact ⟨z,candidate_motion hu hz,
          playSampleStep_guard_true (u := u) (ctrl := ctrl) raw target last k hz⟩
      · split at ok <;> simp at ok
  · split_ifs at ok <;> simp at ok

private theorem block (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (delivered : ℝ → Bool) (k : ℕ) (hr : 0 < cfg.rate) (ha : 0 < p.lookahead)
    (hb : 0 < cfg.capBlock) (hs : AlignedSepHeld cfg.capBlock st.held)
    (hu : 0 ≤ p.knobs.speedBound)
    (ok : let q := checkBlock cfg p h st now r start len report delivered k
          q = .fresh none ∨ q = .fresh (some .deferred)) :
    let orig := stepAskedOrig1 cfg p st now r (List.range' start len) report
    positionAllowed cfg p h st now r orig (previousProposal cfg p h st r orig start k) k := by
  intro orig
  simp only [checkBlock] at ok
  split at ok
  next fresh =>
    simp only [InputCheck.fresh.injEq,freshMuteAt] at ok
    split at ok
    next fence =>
      split at ok
      · simp at ok
      next ref read t he =>
        simp only [positionAllowed,fresh,fence,he,Bool.true_and]
        rw [positionOpen_iff _ _ _ _ _ _ _ _ _ _ hr ha hb hs]
        exact candidate hu (fun _ hx => (Bool.and_eq_true_iff.mp hx).1) ok
    · simp at ok
  · simp at ok

/-- Each known open position pays one miss price toward the possible
next interruption. The end of the scored prefix is not a forced stop. -/
theorem premium_le_of_open {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (a : ℕ → Bool) (K k n : ℕ) (h : ∀ i < n, a (k+i) = false) :
    Gap.premium m d a K k ≤ max 0 (d - n*m) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,max_eq_right hd]
    exact (Gap.premium_mem a K hm hd k).2
  | succ n ih =>
    by_cases hk : K ≤ k
    · rw [Gap.premium,Nat.sub_eq_zero_of_le hk,Gap.scan]
      exact le_max_left ..
    have h₀ := h 0 (Nat.succ_pos _)
    rw [Nat.add_zero] at h₀
    have ht := ih (k+1) fun i hi => by
      rw [show k+1+i = k+(i+1) by omega]
      exact h _ (by omega)
    rw [Gap.premium,show K-k = K-(k+1)+1 by omega,Gap.scan,h₀]
    change max 0 (Gap.premium m d a K (k+1)-m) ≤ _
    rw [Nat.cast_succ,add_mul,one_mul]
    refine max_le (le_max_left ..) ?_
    rcases le_total 0 (d-n*m) with h₁|h₁
    · rw [max_eq_right h₁] at ht
      exact le_trans (by linarith only [ht]) (le_max_right ..)
    · rw [max_eq_left h₁] at ht
      exact le_trans (by linarith only [hm,ht]) (le_max_left ..)

/-- Either the first n slots already determine the continuation
price, or they are all open and any further premium must pay for
these n opportunities. No assumption about the next closure. -/
theorem premium_cut {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (a : ℕ → Bool) (K k n : ℕ) :
    let whole := Gap.premium m d a K k
    let part := Gap.premium m d a (min K (k+n)) k
    part = whole ∨ (part = 0 ∧ whole ≤ d - n*m) := by
  induction n generalizing k with
  | zero =>
    have he : min K (k+0) - k = 0 := by omega
    exact Or.inr ⟨by simp only [Gap.premium,he,Gap.scan],by
      simpa only [Nat.cast_zero,zero_mul,sub_zero] using (Gap.premium_mem a K hm hd k).2⟩
  | succ n ih =>
    by_cases h : K ≤ k
    · exact Or.inl (by rw [min_eq_left (by omega : K ≤ k+n.succ)])
    have step (L : ℕ) (hL : k < L) :
        Gap.premium m d a L k =
          if a k then d else max 0 (Gap.premium m d a L (k+1) - m) := by
      unfold Gap.premium
      rw [show L-k = (L-(k+1))+1 by omega,Gap.scan]
      cases a k <;> rfl
    dsimp only
    rw [step K (by omega),step (min K (k+n.succ)) (by omega),
      show k+n.succ = k+1+n by omega]
    split
    · exact Or.inl rfl
    rcases ih (k+1) with he | ⟨hz,hb⟩
    · rw [he]
      exact Or.inl rfl
    rw [hz,zero_sub,max_eq_left (neg_nonpos.mpr hm)]
    rcases le_total (Gap.premium m d a K (k+1) - m) 0 with h0 | h0
    · exact Or.inl (max_eq_left h0).symm
    · refine Or.inr ⟨rfl,?_⟩
      rw [max_eq_right h0,Nat.cast_succ,add_mul,one_mul]
      linarith only [hb]

/-- Absolute error in the continuation price from dropping all
closures beyond n steps. Zero at n*M ≥ D, including exact ties. -/
theorem premium_error {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (a : ℕ → Bool) (K k n : ℕ) :
    |Gap.premium m d a K k - Gap.premium m d a (min K (k+n)) k| ≤ max 0 (d - n*m) := by
  rcases premium_cut hm hd a K k n with he | ⟨hz,hb⟩
  · rw [he,sub_self,abs_zero]
    exact le_max_left ..
  · rw [hz,sub_zero,abs_of_nonneg (Gap.premium_mem a K hm hd k).1]
    exact hb.trans (le_max_right ..)

private theorem regret_lipschitz (m d : ℝ) (x y : Bool) (a b : ℝ) :
    |Gap.regret m d false x y a - Gap.regret m d false x y b| ≤ |a-b| := by
  rw [Gap.regret_open,Gap.regret_open]
  cases x <;> cases y <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact (abs_max_sub_max_le_max ..).trans (max_le
      (by rw [sub_self,abs_zero]; exact abs_nonneg _) (by rw [sub_sub_sub_cancel_left,abs_sub_comm]))
  · exact (abs_max_sub_max_le_max ..).trans (max_le
      (by rw [sub_self,abs_zero]; exact abs_nonneg _) (by rw [sub_sub_sub_cancel_right]))
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
  · rw [sub_self,abs_zero]
    exact abs_nonneg _

variable [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- Reconstruct the local test at the actual request. The last
proposal may differ from physical playback after a late callback. -/
def allowed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  let w := W p
  let d := w.speaker r
  let b := d.blockOf k
  let n := Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let h := dep.host r
  let st := tightHostStateAt dep la c kn w la h n
  let now := (w.clock h).read (d.asked b)
  let orig := stepAskedOrig1 cfg tp st now r (d.block b) (d.reported b)
  let last := previousProposal cfg tp h st r orig (d.first b) k
  positionAllowed cfg tp h st now r orig last k

/-- In the binary comparison a device failure or an empty position
set forces a mute. Neither depends on which proposals were tried. -/
def closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  callbackClosed ((W p).speaker r) k || !allowed dep la c hk p r k

theorem open_of_check (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (ok : outputCheck dep la c hk p r k = .fresh none ∨ deferred dep la c hk p r k) :
    closed dep la c hk p r k = false := by
  have ok : outputCheck dep la c hk p r k = .fresh none ∨
      outputCheck dep la c hk p r k = .fresh (some .deferred) :=
    ok.imp_right (fun h => of_decide_eq_true h)
  simp only [outputCheck,checkRequested] at ok
  split at ok
  next ht =>
    have hb : 0 < (AlgConfig.ofDeployment dep).capBlock := by
      rw [capBlock_eq dep]
      exact dep.devBlockSize_pos none
    have hs := tightHeldInv_run dep la c hk p la (Nat.zero_lt_of_lt r.isLt)
    have h : allowed dep la c hk p r k :=
      block (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
        _ _ _ _ _ _ _ _ _ dep.rate_pos (la.pos.trans_le (le_max_right ..))
        hb ((hs _).held_aligned _) hk.speedBound_nonneg ok
    simp only [closed,callbackClosed,h,decide_eq_false (not_le.mpr ht),Bool.not_true,Bool.or_self]
  · simp at ok

local notation "M" => (c.missed : ℝ)
local notation "D" => (c.discontinuities : ℝ)

theorem masks (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    let f := (S).plays (W p) la r
    (callbackClosed ((W p).speaker r) k → closed dep la c hk p r k) ∧
    (closed dep la c hk p r k → Gap.reopen (Gap.state f) (deferred dep la c hk p r) k) ∧
    (closed dep la c hk p r k → f k = none) := by
  intro f
  have h (hc : closed dep la c hk p r k) : f k = none ∧ deferred dep la c hk p r k = false := by
    have hn : ¬(outputCheck dep la c hk p r k = .fresh none ∨ deferred dep la c hk p r k) :=
      fun ho => Bool.false_ne_true ((open_of_check dep la c hk p r k ho).symm.trans hc)
    rw [not_or] at hn
    have he := outputCheck_agrees dep la c hk p r k
    exact ⟨Option.not_isSome_iff_eq_none.mp (mt he.mpr hn.1),Bool.eq_false_iff.mpr hn.2⟩
  refine ⟨fun a => Bool.or_eq_true_iff.mpr (Or.inl a),?_,fun hc => (h hc).1⟩
  intro hc
  simp only [Gap.reopen,Gap.state,(h hc).1,(h hc).2,Option.isSome_none,Bool.and_false,
    Bool.or_self,Bool.not_false]

/-- These are differences of optimal service prices on the same
history. Opening the entire admissible set improves on reopening
only price deferrals, which already improves on the mute mask. -/
theorem optimum_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let f := (S).plays (W p) la r
    Gap.optimum M D (closed dep la c hk p r) K ∈ Set.Icc
      (Gap.optimum M D (callbackClosed ((W p).speaker r)) K)
      (Gap.optimum M D (Gap.reopen (Gap.state f) (deferred dep la c hk p r)) K) :=
  ⟨Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (fun k => (masks dep la c hk p r k).1),
    Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg
      (fun k => (masks dep la c hk p r k).2.1)⟩

/-- Price above the best binary schedule for the positions on this
history. Open slots use the three cases in Gap.regret_open. -/
def errorAt (p : UnifiedSpace H R) (r : Fin R) (K k : ℕ) : ℝ :=
  let x := Gap.state ((S).plays (W p) la r)
  let a := closed dep la c hk p r
  Gap.regret M D (a k) (x k) (x (k+1)) (Gap.premium M D a K (k+1))

theorem errorAt_mem (p : UnifiedSpace H R) (r : Fin R) (K k : ℕ) :
    errorAt dep la c hk p r K k ∈ Set.Icc 0 (M+D) := by
  let f := (S).plays (W p) la r
  let x := Gap.state f
  let a := closed dep la c hk p r
  let v := Gap.premium M D a K (k+1)
  have hv : v ∈ Set.Icc 0 D := Gap.premium_mem a K c.missed.coe_nonneg c.discontinuities.coe_nonneg _
  have he (h : a k) : x (k+1) = false := by
    change (f k).isSome = false
    rw [show f k = none from (masks dep la c hk p r k).2.2 h]
    rfl
  refine ⟨Gap.regret_nonneg c.missed.coe_nonneg hv.2 he,?_⟩
  change Gap.regret M D (a k) (x k) (x (k+1)) v ≤ _
  cases h : a k
  · rw [Gap.regret_open]
    split_ifs <;> first
      | exact sub_le_self _ hv.1
      | exact add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg
      | exact max_le (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg)
          (by linarith only [hv.1,hv.2,c.missed.coe_nonneg,c.discontinuities.coe_nonneg])
  · rw [he h,Gap.regret_closed]
    exact add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg

/-- Unlike the controller itself, the audit can settle the price
after observing n more slots. This bounds the resulting error for
the actual play, defer, or stop decision, including physical mutes. -/
theorem errorAt_window (p : UnifiedSpace H R) (r : Fin R) (K k n : ℕ) :
    |errorAt dep la c hk p r K k - errorAt dep la c hk p r (min K (k+1+n)) k| ≤
      max 0 (D - n*M) := by
  unfold errorAt
  dsimp only
  cases h : closed dep la c hk p r k
  · exact (regret_lipschitz ..).trans
      (premium_error c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _ _ _)
  · have he : Gap.state ((S).plays (W p) la r) (k+1) = false := by
      rw [Gap.state,(masks dep la c hk p r k).2.2 h]
      rfl
    rw [he,Gap.regret_closed,Gap.regret_closed,sub_self,abs_zero]
    exact le_max_left ..

/-- The mandatory part of the receiver loss on the realized states.
Do not use this term as a floor for other histories. -/
def restriction (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.optimum M D (closed dep la c hk p r) K -
    Gap.optimum M D (callbackClosed ((W p).speaker r)) K

/-- Service loss on any finite prefix. The terminal break is handled
outside this expression by serviceExcess_bounds. -/
theorem receiver_eq (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K =
      restriction dep la c hk p r K + (∑ k ∈ range K, errorAt dep la c hk p r K k) +
      M * Gap.skips K ((S).plays (W p) la r) := by
  let f := (S).plays (W p) la r
  let x := Gap.state f
  let a := receiverClosed dep la c hk p r
  have he (k : ℕ) : x (k+1) = !a k := by
    have h := receiverClosed_iff dep la c hk p r k
    change a k ↔ f k = none at h
    change (f k).isSome = !a k
    cases hy : f k <;> simp_all
  have hp := Gap.balance (closed dep la c hk p r) K M D x rfl
  rw [Gap.paid_eq a K M D rfl he] at hp
  change _ - _ = ∑ k ∈ range K, errorAt dep la c hk p r K k at hp
  rw [← hp]
  dsimp only [receiverLossAt,opportunityLoss,restriction,a,x,f]
  ring

/-- Charge only a real transition from muted to playing. The reach
calculation sees the cache at the request. Its application to a physical
start (possibly following an erased command) is for analysis only. -/
def startPrice (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ :=
  let x := Gap.state ((S).plays (W p) la r)
  commandStart x k * runShortfall M D (Callback.reach dep la c hk p r k)

/-- In the comparison at the reached states the exact play branch is
the premium at the start, including that first sample. It vanishes for
a continuation. No future play mask enters the upper endpoint. -/
theorem play_error (p : UnifiedSpace H R) (r : Fin R) {K k : ℕ} (hk' : k < K)
    (hy : ((S).plays (W p) la r k).isSome) :
    let x := Gap.state ((S).plays (W p) la r)
    let a := closed dep la c hk p r
    errorAt dep la c hk p r K k = commandStart x k * Gap.premium M D a K k ∧
    errorAt dep la c hk p r K k ≤ startPrice dep la c hk p r k := by
  intro x a
  let n := Callback.reach dep la c hk p r k
  have ho (i : ℕ) (hi : i < n) : a (k+i) = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have h := (Callback.reach_played dep la c hk p r k hy).2 i hi
    rw [(masks dep la c hk p r (k+i)).2.2 hc] at h
    contradiction
  have ha : a k = false := ho 0 (Callback.reach_played dep la c hk p r k hy).1
  have hp : Gap.premium M D a K k = max 0 (Gap.premium M D a K (k+1) - M) := by
    unfold Gap.premium
    rw [show K-k = K-(k+1)+1 by omega,Gap.scan,ha]
    rfl
  have he : errorAt dep la c hk p r K k = commandStart x k * Gap.premium M D a K k := by
    change Gap.regret M D (a k) (x k) (x (k+1)) (Gap.premium M D a K (k+1)) = _
    rw [ha,Gap.regret_open,hp,commandStart,show x (k+1) = true from hy]
    cases x k <;> simp
  refine ⟨he,he.le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  exact premium_le_of_open c.missed.coe_nonneg c.discontinuities.coe_nonneg a K k n ho

/-- Sufficient local condition for zero play regret, including equality.
Changing the future states remains a separate Bellman term. -/
theorem paid_run (p : UnifiedSpace H R) (r : Fin R) {K k : ℕ} (hk' : k < K)
    (hy : ((S).plays (W p) la r k).isSome)
    (h : D ≤ Callback.reach dep la c hk p r k * M) :
    errorAt dep la c hk p r K k = 0 := by
  refine le_antisymm ((play_error dep la c hk p r hk' hy).2.trans ?_)
    (errorAt_mem dep la c hk p r K k).1
  unfold startPrice
  dsimp only
  change _ * max (0 : ℝ) (D - Callback.reach dep la c hk p r k * M) ≤ 0
  rw [max_eq_left (sub_nonpos.mpr h),mul_zero]

/-- Total uncertainty due to pricing starts before future availability
is known. It is zero on all carried runs and fully covered starts. -/
def startWidth (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, startPrice dep la c hk p r k

/-- Keep actual restrictions, stop and defer costs, and source skips.
Only the issued-play branch of the local decision changes. -/
def runService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  restriction dep la c hk p r K + (∑ k ∈ range K,
    if ((S).plays (W p) la r k).isSome then startPrice dep la c hk p r k
    else errorAt dep la c hk p r K k) + M * Gap.skips K ((S).plays (W p) la r)

theorem runService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    runService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc 0 (startWidth dep la c hk p r K) := by
  rw [runService,receiver_eq,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← sum_sub_distrib]
  have hn (k : ℕ) : 0 ≤ startPrice dep la c hk p r k :=
    mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  constructor
  · refine sum_nonneg fun k h => ?_
    split
    next hy => exact sub_nonneg.mpr (play_error dep la c hk p r (mem_range.mp h) hy).2
    · exact sub_nonneg.mpr le_rfl
  · refine sum_le_sum fun k _ => ?_
    split
    · exact sub_le_self _ (errorAt_mem dep la c hk p r K k).1
    · rw [sub_self]; exact hn k

omit pop in
private theorem starts_le (f : ℕ → Option ℝ) (K : ℕ) :
    ∑ k ∈ range K, commandStart (Gap.state f) k ≤ (∑ k ∈ range K, discontinuityAt f k) + 1 := by
  let x := Gap.state f
  have h (n : ℕ) : ∑ k ∈ range n, commandStart x k ≤
      (∑ k ∈ range n, discontinuityAt f k) + (x n && x (n+1)).toNat := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      have hc : (x n && x (n+1)).toNat + commandStart x n = (x (n+1)).toNat := by
        cases h₀ : x n <;> cases h₁ : x (n+1) <;> simp [commandStart,h₀,h₁]
      have hb : (x (n+1)).toNat ≤ discontinuityAt f n + (x (n+1) && x (n+1+1)).toNat := by
        by_cases hp : (f n).isSome
        · cases hy : f (n+1) with
          | none =>
            have hs : ¬PlaysContinuously f n := by simp [PlaysContinuously,hy]
            simp [x,Gap.state,discontinuityAt,hp,hs]
          | some y => simp [x,Gap.state,hy,hp]
        · simp [x,Gap.state,hp]
      omega
  exact (h K).trans (Nat.add_le_add_left (by cases x K && x (K+1) <;> decide) _)

omit pop in
private theorem start_sum_le (f : ℕ → Option ℝ) (K : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {z : ℕ → ℝ} (h : ∀ k < K, z k ≤ (commandStart (Gap.state f) k : ℝ) * d) :
    ∑ k ∈ range K, z k ≤ d * ((∑ k ∈ range K, (discontinuityAt f k : ℝ)) + 1) := by
  have hc : (∑ k ∈ range K, (commandStart (Gap.state f) k : ℝ)) ≤
      (∑ k ∈ range K, (discontinuityAt f k : ℝ)) + 1 := by exact_mod_cast starts_le f K
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hd)
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun k hk => h k (mem_range.mp hk)

/-- Each start beyond the first needs a charged interruption. At least
one play is guaranteed at every physical start, even at the last slot
of a late callback. -/
theorem startWidth_le (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let f := (S).plays (W p) la r
    startWidth dep la c hk p r K ≤ runShortfall M D 1 *
      ((∑ k ∈ range K, (discontinuityAt f k : ℝ)) + 1) := by
  intro f
  refine start_sum_le f K (le_max_left ..) fun k _ => ?_
  change (commandStart (Gap.state f) k : ℝ) *
    runShortfall M D (Callback.reach dep la c hk p r k) ≤ _
  rw [commandStart]
  split
  next h =>
    have hn := (Callback.reach_played dep la c hk p r k h.2).1
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) c.missed.coe_nonneg) _)
  · simp only [Nat.cast_zero,zero_mul,le_refl]

/-- Omit only the local error of a muted startup slot. Its influence
on subsequent state and opportunity prices stays in the comparison. -/
def recurring (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  restriction dep la c hk p r K + (∑ k ∈ range K,
    if startupAt dep la c hk p r k = 1 then 0 else errorAt dep la c hk p r K k) +
    M * Gap.skips K ((S).plays (W p) la r)

/-- The binary optimum in restriction admits a forward scan. Only the
decision term needs later observations, here limited to n more slots. -/
def window (n : ℕ) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  restriction dep la c hk p r K + (∑ k ∈ range K,
    if startupAt dep la c hk p r k = 1 then 0 else
      errorAt dep la c hk p r (min K (k+1+n)) k) +
    M * Gap.skips K ((S).plays (W p) la r)

/-- A shorter horizon can overcharge a mute. It can undercharge a play
only at a start, where the current slot also earns the missed price. -/
private theorem errorAt_under (n : ℕ) (p : UnifiedSpace H R) (r : Fin R) {K k : ℕ}
    (h : k < K) :
    let f := (S).plays (W p) la r
    errorAt dep la c hk p r K k - errorAt dep la c hk p r (min K (k+1+n)) k ≤
      (commandStart (Gap.state f) k : ℝ) * runShortfall M D (n+1) := by
  intro f
  let a := closed dep la c hk p r
  by_cases hy : (f k).isSome
  · have h' : k < min K (k+1+n) := by omega
    rw [(play_error dep la c hk p r h hy).1, (play_error dep la c hk p r h' hy).1,
      ← mul_sub, show k+1+n = k+(n+1) by omega]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (premium_error
      c.missed.coe_nonneg c.discontinuities.coe_nonneg a K k (n+1))) (Nat.cast_nonneg _)
  have hv : Gap.premium M D a (min K (k+1+n)) (k+1) ≤ Gap.premium M D a K (k+1) := by
    rcases premium_cut c.missed.coe_nonneg c.discontinuities.coe_nonneg a K (k+1) n with
      he | ⟨hz,_⟩
    · exact he.le
    rw [hz]
    exact (Gap.premium_mem a K c.missed.coe_nonneg c.discontinuities.coe_nonneg _).1
  refine le_trans (sub_nonpos.mpr ?_) (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..))
  unfold errorAt
  dsimp only
  rw [show Gap.state ((S).plays (W p) la r) (k+1) = false from Bool.eq_false_iff.mpr hy]
  cases closed dep la c hk p r k
  · simp only [Gap.regret_open,Bool.false_eq_true,↓reduceIte]
    split
    · exact sub_le_sub_left hv _
    · exact max_le_max le_rfl (sub_le_sub_left hv _)
  · rw [Gap.regret_closed,Gap.regret_closed]

/-- A one-sided correction for delayed service feedback. The initial
start costs at most one extra fee over the whole speaker history. -/
theorem window_under (n : ℕ) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let f := (S).plays (W p) la r
    recurring dep la c hk p r K - window dep la c hk n p r K ≤
      runShortfall M D (n+1) * ((∑ k ∈ range K, (discontinuityAt f k : ℝ)) + 1) := by
  intro f
  rw [recurring,window,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine start_sum_le f K (le_max_left ..) fun k h => ?_
  split
  · rw [sub_self]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  · exact errorAt_under dep la c hk n p r h

theorem window_error (n : ℕ) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    |recurring dep la c hk p r K - window dep la c hk n p r K| ≤ max 0 (D - n*M) * K := by
  rw [recurring,window,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s := range K) (g := fun _ => max 0 (D - n*M))
    (f := fun k => |(if startupAt dep la c hk p r k = 1 then 0 else errorAt dep la c hk p r K k)
      - (if startupAt dep la c hk p r k = 1 then 0 else
        errorAt dep la c hk p r (min K (k+1+n)) k)|) (fun k _ => by
      split
      · rw [sub_self,abs_zero]; exact le_max_left ..
      · exact errorAt_window dep la c hk p r K k n)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm] using h

/-- With positive miss price this is a finite amount of delayed
feedback, even when the mean service is defined on an infinite run. -/
theorem window_exact {n : ℕ} (h : D ≤ n*M) :
    window dep la c hk n = recurring dep la c hk := by
  funext p r K
  have he := window_error dep la c hk n p r K
  rw [max_eq_left (sub_nonpos.mpr h),zero_mul] at he
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp he)).symm

theorem recurring_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K - recurring dep la c hk p r K ∈
      Set.Icc 0 ((M+D) * ∑ k ∈ range K, (startupAt dep la c hk p r k : ℝ)) := by
  rw [receiver_eq,recurring,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,mul_sum]
  have bound (k : ℕ) :
      errorAt dep la c hk p r K k -
        (if startupAt dep la c hk p r k = 1 then 0 else errorAt dep la c hk p r K k) ∈
      Set.Icc 0 ((M+D) * (startupAt dep la c hk p r k : ℝ)) := by
    split
    next h => rw [h,Nat.cast_one,mul_one,sub_zero]; exact errorAt_mem dep la c hk p r K k
    · rw [sub_self]
      exact ⟨le_rfl,by positivity⟩
  exact ⟨sum_nonneg fun k _ => (bound k).1,sum_le_sum fun k _ => (bound k).2⟩

end Unisono.Solutions.Tight.Bellman.Position
