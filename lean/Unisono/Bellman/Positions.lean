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
  | some (i,y,_) =>
    if k == i+1 then x ∈ Set.Icc (y+1-u) (y+1+u) else y+(1+u) ≤ x

private def clip (u : ℝ) (k : ℕ) (last : Option (PlayMemory ℝ)) (lo hi : ℝ) :=
  match last with
  | none => (lo,hi)
  | some (i,y,_) =>
    if k == i+1 then (max lo (y+1-u),min hi (y+1+u)) else (max lo (y+(1+u)),hi)

private theorem clip_iff (u : ℝ) (k : ℕ) (last : Option (PlayMemory ℝ)) (lo hi x : ℝ) :
    x ∈ Set.Icc (clip u k last lo hi).1 (clip u k last lo hi).2 ↔
    motion u k last x ∧ lo ≤ x ∧ x ≤ hi := by
  cases last with
  | none => simp [motion,clip]
  | some a =>
    rcases a with ⟨i,y,v⟩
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
    | some a => rcases a with ⟨i,y,v⟩; rfl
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

/-- The right edge of an old-schedule interval can be open. The
resampler edges and the other timing checks are inclusive. -/
def contains (b : ServiceBand ℝ) (x : ℝ) : Prop :=
  b.left ≤ x ∧ x ≤ b.right ∧ ∀ y, b.cut = some y → x < y

def permits (o : ServiceOffer ℝ) (x : ℝ) : Bool :=
  decide (∃ b ∈ o.bands, contains b x)

theorem permits_iff (o : ServiceOffer ℝ) (x : ℝ) :
    permits o x ↔ ∃ b ∈ o.bands, contains b x := decide_eq_true_iff

omit [DecidableEq H] in
private theorem band_iff (la boundary : ℕ) (old : Bool) (bounds : ℝ × ℝ)
    (iv : ℕ × ℕ) (x : ℝ) :
    contains (serviceBand la boundary old bounds iv) x ↔
      x ∈ Set.Icc (positionSpan (K := ℝ) la iv).1 (positionSpan (K := ℝ) la iv).2 ∧
        x ∈ Set.Icc bounds.1 bounds.2 ∧ (old → x < boundary) := by
  cases old
  · change (max _ _ ≤ x ∧ x ≤ min _ _ ∧ ∀ y : ℝ, none = some y → x < y) ↔ _
    simp only [max_le_iff,le_min_iff,Set.mem_Icc,Bool.false_eq_true]
    tauto
  · change (max _ _ ≤ x ∧ x ≤ min (min _ _) (boundary : ℝ) ∧ ∀ y : ℝ, some (boundary : ℝ) = some y → x < y) ↔ _
    simp only [max_le_iff,le_min_iff,Set.mem_Icc,Option.some.injEq,forall_eq',true_implies]
    exact ⟨fun ⟨⟨a,b⟩,⟨⟨c,d⟩,_⟩,e⟩ => ⟨⟨b,d⟩,⟨a,c⟩,e⟩,
      fun ⟨⟨b,d⟩,⟨a,c⟩,e⟩ => ⟨⟨a,b⟩,⟨⟨c,d⟩,e.le⟩,e⟩⟩

private theorem service_side (hr : 0 < cfg.rate) (ha : 0 < p.lookahead)
    (hb : 0 < cfg.capBlock) (hs : AlignedSepHeld cfg.capBlock st.held)
    (old : Bool) (x : ℝ) :
    (∃ b ∈ st.held.map (serviceBand p.lookahead st.switchFrame old
      (positionBand cfg p h st r orig ref read k none old)), contains b x) ↔
      raw x ∧ (old ↔ x < sw) := by
  have he := side_iff cfg p h st r orig ref read k none hr old x
  rw [span_iff hb hs ha,motion,true_and] at he
  rw [← he]
  constructor
  · rintro ⟨b,hb',hx⟩
    obtain ⟨iv,hiv,rfl⟩ := List.mem_map.mp hb'
    obtain ⟨hs',ht⟩ := (band_iff ..).mp hx
    exact ⟨⟨iv,hiv,hs'⟩,ht⟩
  · rintro ⟨⟨iv,hiv,hi⟩,ht⟩
    exact ⟨_, List.mem_map.mpr ⟨iv,hiv,rfl⟩, (band_iff ..).mpr ⟨hi,ht⟩⟩

/-- The union of the offered intervals is exactly the guard used by
the receiver before it looks at motion constraints. -/
theorem service_guard (hr : 0 < cfg.rate) (ha : 0 < p.lookahead)
    (hb : 0 < cfg.capBlock) (hs : AlignedSepHeld cfg.capBlock st.held)
    {now tgt : ℝ} (fresh : syncIsFresh cfg p.knobs h st now)
    (fence : stepAskedFenceOk cfg p h st now) (hc : st.capRef = some (ref,read,tgt)) :
    permits (serviceOffer cfg p h st now r orig k) = raw := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [permits_iff]
  simp only [serviceOffer,fresh,fence,hc,Bool.true_and,↓reduceIte,List.mem_append,
    or_and_right,exists_or,service_side cfg p h st r orig ref read k hr ha hb hs]
  by_cases hx : x < sw <;> simp [hx]

/-- On an inactive request every slot has an empty offer. Otherwise
the offers recover the very same guard and target as the sample loop. -/
theorem service_fold [WorldPrior ℝ] (hr : 0 < cfg.rate) (ha : 0 < p.lookahead)
    (hb : 0 < cfg.capBlock) (hs : AlignedSepHeld cfg.capBlock st.held)
    (now : ℝ) (outs : List ℕ) (rep : ℝ) :
    let o := serviceOffer cfg p h st now r (stepAskedOrig1 cfg p st now r outs rep)
    let ys := foldPlayStep p.knobs.speedBound p.playout (fun j => permits (o j))
      (fun j => (o j).target) (assocGet st.lastPlayed r none, []) outs
    let out := stepAsked cfg p h st now r outs rep
    assocGet out.state.lastPlayed r none = ys.1 ∧ out.plays = ys.2.reverse := by
  let base := stepAskedOrig1 cfg p st now r outs rep
  have hstep := stepAsked_eq_foldPlayStep cfg p h st now r outs rep
  dsimp only at hstep ⊢
  split at hstep
  next n a t hf he hc =>
    have hg := funext fun j => service_guard cfg p h st r base n a j hr ha hb hs hf he hc
    have ht : (fun j => (serviceOffer cfg p h st now r base j).target) =
        stepAskedTarget cfg p h st r base n a := by
      funext j
      simp only [serviceOffer,hf,he,hc,Bool.true_and,↓reduceIte]
    unfold base at hg ht
    rw [hg,ht]
    exact hstep
  next hinactive =>
    have he (j : ℕ) : serviceOffer cfg p h st now r base j = ⟨0,[]⟩ := by
      unfold serviceOffer
      split
      next hyes =>
        cases hc : st.capRef with
        | none => rfl
        | some a =>
          obtain ⟨n,x,t⟩ := a
          obtain ⟨hf,he⟩ := Bool.and_eq_true_iff.mp hyes
          exact False.elim (hinactive n x t hf he hc)
      · rfl
    have hn : permits ⟨0,[]⟩ = fun _ => false := by
      funext x
      simp [permits]
    unfold base at he
    simp only [he,hn,foldPlayStep_false,List.reverse_nil]
    exact hstep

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
    (last : Option (PlayMemory ℝ)) (a b x y : ℝ) (v : ℝ × ℝ)
    (hx : availablePosition p.knobs.speedBound ctrl a last k
      (stepAskedGuard cfg p h st r orig ref read k) = some x)
    (hy : availablePosition p.knobs.speedBound ctrl b (some (k,x,v)) (k+1)
      (stepAskedGuard cfg p h st r orig ref read (k+1)) = some y) :
    Callback.selected p st r y - Callback.selected p st r x ≤ bridgeLimit cfg p := by
  have gx : stepAskedGuard cfg p h st r orig ref read k x :=
    playSampleStep_guard_true (u := p.knobs.speedBound) (ctrl := ctrl) _ a last k hx
  have gy : stepAskedGuard cfg p h st r orig ref read (k+1) y :=
    playSampleStep_guard_true (u := p.knobs.speedBound) (ctrl := ctrl) _ b (some (k,x,v)) (k+1) hy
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

private theorem candidate {u target : ℝ} {ctrl : Playout ℝ}
    {last : Option (PlayMemory ℝ)} {k : ℕ} {cache delivered raw : ℝ → Bool}
    (hu : 0 ≤ u)
    (ok : candidateFailure u ctrl target last k cache delivered raw = none) :
    ∃ x, motion u k last x ∧ raw x := by
  unfold candidateFailure at ok
  split at ok
  next x hx =>
    split at ok
    next hp =>
      rcases Bool.or_eq_true_iff.mp hp with hg|hg
      · exact ⟨x,candidate_motion hu hx,hg⟩
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hg
      exact ⟨z,candidate_motion hu hz,
        playSampleStep_guard_true (u := u) (ctrl := ctrl) raw target last k hz⟩
    · contradiction
  · split_ifs at ok

private theorem block (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (start len : ℕ) (report : ℝ)
    (delivered : ℝ → Bool) (k : ℕ) (hr : 0 < cfg.rate) (ha : 0 < p.lookahead)
    (hb : 0 < cfg.capBlock) (hs : AlignedSepHeld cfg.capBlock st.held)
    (hu : 0 ≤ p.knobs.speedBound)
    (ok : checkBlock cfg p h st now r start len report delivered k = .fresh none) :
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
        exact candidate hu ok
    · simp at ok
  · simp at ok

variable [pop : WorldPrior ℝ] [TimingSupport pop] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- Only the schedule, synchronization state, timestamp inputs and
buffer at the actual request enter the offer at a slot. -/
def offers (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) : ℕ → ServiceOffer ℝ :=
  let w := W p
  let d := w.speaker r
  let h := dep.host r
  let st := tightHostStateAt dep la c kn w la h (requestStep dep la c hk p r b)
  let now := (w.clock h).read (d.asked b)
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  serviceOffer cfg tp h st now r (stepAskedOrig1 cfg tp st now r (d.block b) (d.reported b))

def offerAt (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ServiceOffer ℝ :=
  offers dep la c hk p r (((W p).speaker r).blockOf k) k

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
    (ok : outputCheck dep la c hk p r k = .fresh none) :
    closed dep la c hk p r k = false := by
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

theorem masks (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    (callbackClosed ((W p).speaker r) k → closed dep la c hk p r k) ∧
    (closed dep la c hk p r k → (S).plays (W p) la r k = none) := by
  refine ⟨fun a => Bool.or_eq_true_iff.mpr (Or.inl a),fun hc => ?_⟩
  have hn : ¬outputCheck dep la c hk p r k = .fresh none :=
    fun ho => Bool.false_ne_true ((open_of_check dep la c hk p r k ho).symm.trans hc)
  exact Option.not_isSome_iff_eq_none.mp (mt (outputCheck_agrees dep la c hk p r k).mpr hn)

/-- The cost of closing every slot with an empty admissible position
set lies between the callback floor and actual silence. -/
theorem optimum_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    Gap.optimum M (closed dep la c hk p r) K ∈ Set.Icc
      (Gap.optimum M (callbackClosed ((W p).speaker r)) K)
      (Gap.optimum M (receiverClosed dep la c hk p r) K) :=
  ⟨Gap.optimum_mono K c.missed.coe_nonneg (fun k => (masks dep la c hk p r k).1),
    Gap.optimum_mono K c.missed.coe_nonneg (fun k h =>
      (receiverClosed_iff dep la c hk p r k).mpr ((masks dep la c hk p r k).2 h))⟩

/-- Only a missed, physically timely output with a legal position
pays the search error on this realized request. -/
def errorAt (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℝ :=
  if closed dep la c hk p r k then 0
  else if receiverClosed dep la c hk p r k then M else 0

theorem errorAt_mem (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    errorAt dep la c hk p r k ∈ Set.Icc 0 M := by
  unfold errorAt
  split_ifs <;> constructor <;> first | exact le_rfl | exact c.missed.coe_nonneg

theorem play_error (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (hy : ((S).plays (W p) la r k).isSome) :
    errorAt dep la c hk p r k = 0 := by
  have h := mt (receiverClosed_iff dep la c hk p r k).mp (Option.isSome_iff_ne_none.mp hy)
  rw [errorAt,ite_eq_right h,ite_self]

/-- The mandatory part of receiver loss on the realized states.
Changing the history can change this cost. -/
def restriction (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.optimum M (closed dep la c hk p r) K -
    Gap.optimum M (callbackClosed ((W p).speaker r)) K

/-- Exact service loss on any finite prefix. -/
theorem receiver_eq (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K =
      restriction dep la c hk p r K + (∑ k ∈ range K, errorAt dep la c hk p r k) +
      M * Gap.skips K ((S).plays (W p) la r) := by
  have diff : Gap.optimum M (receiverClosed dep la c hk p r) K -
      Gap.optimum M (closed dep la c hk p r) K =
        ∑ k ∈ range K, errorAt dep la c hk p r k := by
    rw [Gap.optimum,Gap.optimum,← mul_sub,Gap.occurrences,Gap.occurrences,
      ← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hx : closed dep la c hk p r k
    · have hr := (receiverClosed_iff dep la c hk p r k).mpr ((masks dep la c hk p r k).2 hx)
      rw [errorAt,ite_eq_left hx,ite_eq_left hx,ite_eq_left hr,sub_self,mul_zero]
    · simp only [errorAt,ite_eq_right hx,sub_zero]
      split <;> simp
  rw [← diff]
  dsimp only [receiverLossAt,opportunityLoss,restriction]
  ring

/-- Omit only the local error of a muted startup slot. Its influence
on subsequent state and opportunity prices stays in the comparison. -/
def recurring (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  restriction dep la c hk p r K + (∑ k ∈ range K,
    if startupAt dep la c hk p r k = 1 then 0 else errorAt dep la c hk p r k) +
    M * Gap.skips K ((S).plays (W p) la r)

theorem recurring_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    receiverLossAt dep la c hk p r K - recurring dep la c hk p r K ∈
      Set.Icc 0 (M * ∑ k ∈ range K, (startupAt dep la c hk p r k : ℝ)) := by
  rw [receiver_eq,recurring,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,mul_sum]
  have bound (k : ℕ) :
      errorAt dep la c hk p r k -
        (if startupAt dep la c hk p r k = 1 then 0 else errorAt dep la c hk p r k) ∈
      Set.Icc 0 (M * (startupAt dep la c hk p r k : ℝ)) := by
    split
    next h => rw [h,Nat.cast_one,mul_one,sub_zero]; exact errorAt_mem dep la c hk p r k
    · rw [sub_self]
      exact ⟨le_rfl,by positivity⟩
  exact ⟨sum_nonneg fun k _ => (bound k).1,sum_le_sum fun k _ => (bound k).2⟩

end Unisono.Solutions.Tight.Bellman.Position
