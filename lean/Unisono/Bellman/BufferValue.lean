-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Buffer
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Bellman.Receiver

/-!
# Future misses already forced at a handover

Run a relaxed Bellman recursion backwards through physical deadlines.
It accepts every admissible continuation, including jumps and replays.
At a decision the bound uses only the common playback prefix and the
world trajectory. Future deadlines are available only to the proof.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.BufferValue
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

section Path

private def below (edge : Option ℝ) (x : ℝ) : Prop :=
  ∀ l, edge = some l → x < l

/-- With m extra misses, the incoming position can clear a strict
boundary only after allowing up to 1+s frames per miss. -/
private theorem price_iff (q : BufferLimit ℝ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) (m : ℕ) :
    q.price s x ≤ q.forced + m ↔ below q.limit (x - (1+s)*m) := by
  have hp : 0 < 1+s := by linarith only [hs]
  rw [BufferLimit.price, Nat.add_le_add_iff_left]
  cases q.limit with
  | none => simp [below]
  | some l =>
    simp only [below, Option.some.injEq, forall_eq']
    change (if decide (x-l-((0 : ℕ) : ℝ) < 0) then 0
      else ⌊(x-l-((0 : ℕ) : ℝ)) / (1+s)⌋₊ + 1) ≤ m ↔ _
    rw [Nat.cast_zero,sub_zero]
    simp only [decide_eq_true_eq]
    split
    next h =>
      exact iff_of_true (Nat.zero_le _) (by linarith only [h, mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) m)])
    next h =>
      rw [Nat.succ_le_iff, Nat.floor_lt (div_nonneg (not_lt.mp h) hp.le), div_lt_iff₀ hp]
      constructor <;> intro h1 <;> linarith only [h1]

private theorem room (q : BufferLimit ℝ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ∃ m : ℕ, q.price s x = q.forced + m ∧ below q.limit (x - (1+s)*m) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le
    (show q.forced ≤ q.price s x by rw [BufferLimit.price]; exact Nat.le_add_right ..)
  exact ⟨m,hm,(price_iff q hs x m).mp hm.le⟩

private theorem open_limit (q : BufferLimit ℝ) (s x : ℝ) (prev : Bool) (e : Option ℕ)
    (h : below q.limit (x+s)) (he : ∀ n, e = some n → x < n) :
    below (q.prepend s false prev e).limit x := by
  intro l hl
  cases e with
  | none =>
    cases ht : q.limit with
    | none => simp [BufferLimit.prepend, ht] at hl
    | some a =>
      simp only [BufferLimit.prepend, ht, Bool.false_eq_true, ↓reduceIte, Option.map_some,
        Bool.false_and, Option.some.injEq] at hl
      subst l
      exact lt_sub_iff_add_lt.mpr (h a ht)
  | some n =>
    cases ht : q.limit with
    | none =>
      simp [BufferLimit.prepend, ht] at hl
      subst l
      exact he n rfl
    | some a =>
      simp [BufferLimit.prepend, ht] at hl
      subst l
      exact lt_min (he n rfl) (lt_sub_iff_add_lt.mpr (h a ht))

private theorem closed_limit (q : BufferLimit ℝ) (s x : ℝ) (prev : Bool) (e : Option ℕ)
    (h : below q.limit (x - if prev then 0 else s))
    (he : ∀ n, e = some n → x - (if prev then 0 else s) < (n : ℝ)) :
    below (q.prepend s true prev e).limit x := by
  intro l hl
  generalize ht : q.limit = t at *
  have hb : below (match (generalizing := false) e, t with
      | none, _ => t
      | some n, none => some (n : ℝ)
      | some n, some a => some (min (n : ℝ) a)) (x - if prev then 0 else s) := by
    cases e with
    | none => exact h
    | some n =>
      cases t with
      | none => exact fun _ hl => Option.some.inj hl ▸ he n rfl
      | some a =>
        intro b hb
        change some (min (n : ℝ) a) = some b at hb
        rw [← Option.some.inj hb]
        exact lt_min (he n rfl) (h a rfl)
  cases prev
  · simp only [BufferLimit.prepend, ht, ↓reduceIte, Bool.not_false, Bool.and_self] at hl
    obtain ⟨a,ha,ha'⟩ := Option.map_eq_some_iff.mp hl
    rw [← ha']
    exact sub_lt_iff_lt_add.mp (hb a (by cases e <;> cases t <;> exact ha))
  · simp only [BufferLimit.prepend, ht, ↓reduceIte, Bool.not_true, Bool.and_false,
      Bool.false_eq_true] at hl
    simpa only [↓reduceIte, sub_zero] using hb l (by cases e <;> cases t <;> exact hl)

/-- Position due next at minimum speed. Following a mute the last
played position stays fixed until resumption. -/
def incoming (f : ℕ → Option ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => Arrival.cursor f s k + s

private theorem after_mute {f : ℕ → Option ℝ} (s : ℝ) {k : ℕ} (h : f k = none) :
    incoming f s (k+1) = (lastPlayed f k).getD 0 := by
  simp only [incoming,Arrival.cursor,lastPlayed_succ_none h,h,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,sub_add_cancel]

def priorClosed (gate : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => gate k

private theorem forced_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none)
    {k : ℕ} (h : f k = none) :
    incoming f s k - (if priorClosed gate k then 0 else s) ≤ incoming f s (k+1) := by
  rw [after_mute s h]
  cases k with
  | zero => simp [incoming,priorClosed,lastPlayed]
  | succ k =>
    rw [priorClosed]
    split
    · rename_i he
      simp only [after_mute s (hg k he), lastPlayed_succ_none (hg k he), sub_zero, le_refl]
    · rw [incoming, add_sub_cancel_right, Arrival.cursor]
      exact sub_le_self _ (by split <;> first | exact le_rfl | exact hs)

private theorem progress (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (k : ℕ) :
    incoming f s k + s ≤ incoming f s (k+1) + (1+s) * missedAt f k := by
  cases k with
  | zero =>
    cases h : f 0 with
    | none =>
      rw [after_mute s h, Unisono.Spec.missedAt_of_none h]
      simp [incoming, lastPlayed]
    | some x =>
      have hm : (0 : ℝ) ≤ (1+s) * missedAt f 0 := by positivity
      simp only [incoming,Arrival.cursor,lastPlayed_succ_some h,h,Option.isSome_some,
        ↓reduceIte,sub_zero,Option.getD_some]
      linarith only [hpos 0 x h, hm]
  | succ k =>
    rw [incoming,incoming]
    linarith only [Arrival.cursor_step f hs hpos step hs1 k]

/-- Bellman inequality for one output. A late callback pays exactly
one forced miss. A preceding forced mute already removed the restart
step, so the second slot cannot claim that step again. -/
theorem price_step (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n) (q : BufferLimit ℝ) (k : ℕ) :
    (q.prepend s (gate k) (priorClosed gate k) (edge k)).price s (incoming f s k) ≤
      missedAt f k + q.price s (incoming f s (k+1)) := by
  obtain ⟨m,hm,hr⟩ := room q hs (incoming f s (k+1))
  rw [hm]
  have hc (n : ℕ) (hn : edge k = some n) : Arrival.cursor f s k < n :=
    (Arrival.cursor_le f hs k).trans_lt (he k n hn)
  have hp : 0 ≤ (1+s) * (m : ℝ) := by positivity
  cases ht : gate k with
  | false =>
    have H := progress f hs hs1 hpos step k
    refine le_trans ((price_iff _ hs _ (missedAt f k + m)).mpr
      (open_limit _ _ _ _ _ ?_ ?_)) ?_
    · intro a ha
      rw [Nat.cast_add, mul_add]
      linarith only [H, hr a ha]
    · intro n hn
      rw [Nat.cast_add, mul_add]
      rw [incoming] at H
      linarith only [H, hc n hn, hp]
    · change q.forced + 0 + _ ≤ _
      omega
  | true =>
    have hy := hg k ht
    rw [Unisono.Spec.missedAt_of_none hy]
    have H := forced_step f hs gate hg hy
    have ht' (n : ℕ) (hn : edge k = some n) : incoming f s (k+1) < n := by
      rw [incoming,Arrival.cursor,hy]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,sub_add_cancel]
      apply lt_of_le_of_lt _ (he k n hn)
      cases hv : lastPlayed f (k+1) with
      | none => exact maxPlayed_nonneg _ _
      | some x =>
        obtain ⟨i,hx⟩ := lastPlayed_some hv
        exact le_maxPlayed hx (by omega)
    refine le_trans ((price_iff _ hs _ m).mpr (closed_limit _ _ _ _ _ ?_ ?_)) ?_
    · intro a ha
      linarith only [H, hr a ha]
    · intro n hn
      linarith only [H, ht' n hn, hp]
    · change q.forced + 1 + _ ≤ _
      omega

/-- At a cut only the incoming position and past miss count use plays.
The limit depends on physical data and the number of remaining slots. -/
def scan (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ) : ℕ → ℕ → BufferLimit ℝ
  | 0, _ => {}
  | t+1, k => (scan s gate edge t (k+1)).prepend s (gate k) (priorClosed gate k) (edge k)

def committed (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool) (edge : ℕ → Option ℕ)
    (K k : ℕ) : ℕ :=
  missedBefore f k + (scan s gate edge (K-k) k).price s (incoming f s k)

/-- An increase prices the opportunity lost in this interval.
Differences telescope over any subdivision of the same horizon. -/
theorem committed_mono (f : ℕ → Option ℝ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hpos : ∀ j y, f j = some y → 0 ≤ y)
    (step : ∀ j y z, f j = some y → f (j+1) = some z → y < z → z < y+2 → y+s ≤ z)
    (gate : ℕ → Bool) (hg : ∀ k, gate k → f k = none) (edge : ℕ → Option ℕ)
    (he : ∀ k n, edge k = some n → maxPlayed f (k+1) < n)
    {K i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    committed f s gate edge K i ≤ committed f s gate edge K j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    unfold committed
    rw [show K-j = (K-(j+1))+1 by omega,scan,missedBefore_succ,add_assoc]
    exact Nat.add_le_add_left (price_step f hs hs1 hpos step gate hg edge he _ j) _

theorem committed_end (f : ℕ → Option ℝ) (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K : ℕ) :
    committed f s gate edge K K = missedBefore f K := by
  rw [committed, Nat.sub_self, scan]
  rfl

private theorem last_eq {f g : ℕ → Option ℝ} {k : ℕ} (h : ∀ i < k, f i = g i) :
    lastPlayed f k = lastPlayed g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lastPlayed,lastPlayed,h k (Nat.lt_succ_self _), ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))]

theorem committed_eq {f g : ℕ → Option ℝ} (s : ℝ) (gate : ℕ → Bool)
    (edge : ℕ → Option ℕ) (K k : ℕ) (h : ∀ i < k, f i = g i) :
    committed f s gate edge K k = committed g s gate edge K k := by
  have he : missedBefore f k = missedBefore g k :=
    sum_congr rfl fun i hi => missedAt_congr i fun j hj => h j (hj.trans_lt (mem_range.mp hi))
  have hp : incoming f s k = incoming g s k := by
    cases k with
    | zero => rfl
    | succ k => rw [incoming,incoming,Arrival.cursor,Arrival.cursor,last_eq h,h k (Nat.lt_succ_self _)]
  rw [committed,committed,he,hp]

end Path

variable [pop : WorldPrior ℝ] [TimingSupport pop] {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "W" => unifiedWorld dep
local notation "U" => UnifiedSpace H R

/-- Count only positions the common history has already fixed.
Cut the continuation calculation off at the same horizon as the price. -/
def cut (p : U) (r : Fin R) (T : Time) (b : ℕ) : ℕ :=
  min (speakerSampleCount dep p r T)
    (speakerSampleCount dep p r (((W) p).source.handed b))

private theorem cut_mono (p : U) (r : Fin R) (T : Time) :
    Monotone (cut dep p r T) := by
  intro b b' hb
  refine min_le_min le_rfl ?_
  unfold speakerSampleCount
  exact Nat.find_min' _ ((((W) p).source.handed_mono hb).trans
    (Nat.find_spec (exists_out_ge dep p r (((W) p).source.handed b'))))

private theorem before_cut (p : U) (r : Fin R) (T : Time) (b : ℕ) {i : ℕ}
    (hi : i < cut dep p r T b) : (((W) p).speaker r).out i ≤ ((W) p).source.handed b :=
  (not_le.mp (Nat.find_min (exists_out_ge dep p r _) (lt_min_iff.mp hi).2)).le

/-- All speakers share a horizon, with their own output clocks. -/
def service (u : ℝ) (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ)
    (slot : Fin R → ℕ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal ((c.missed : ℝ) *
    committed (f r) (1-u) (Arrival.forcedAt dep p la r T) (Buffer.boundary dep la T p r)
      (speakerSampleCount dep p r T) (slot r))

private theorem service_end (u : ℝ) (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ) :
    service dep la c u T p f (fun r => speakerSampleCount dep p r T) = serviceCost c ((W) p) f T := by
  rw [serviceCost_eq dep c T p,service]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [committed_end, missedBefore, Nat.cast_sum, Gap.bill]

include hk in
private theorem service_mono (T : Time) (p : U) (τ : Policy dep la c kn)
    (hτ : τ.val.WithinStep ((W) p) la kn.speedBound)
    {a b : Fin R → ℕ} (hab : ∀ r, a r ≤ b r) (hb : ∀ r, b r ≤ speakerSampleCount dep p r T) :
    service dep la c kn.speedBound T p (τ.val.plays ((W) p) la) a ≤
      service dep la c kn.speedBound T p (τ.val.plays ((W) p) la) b := by
  have hc := τ.property.carriesFrames
  refine mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (committed_mono _
      (sub_nonneg.mpr hk.speedBound_lt_one.le) (sub_le_self _ hk.speedBound_nonneg)
      (fun _ _ hy => τ.val.nonneg_of_plays _ _ hy) ?_ _
      (Arrival.forced_none dep p la r τ.val hc T) _
      (Buffer.boundary_lt dep la τ.val T p r hc) (hab r) (hb r))) c.missed.coe_nonneg)) _
  intro j x y hx hy hxy hyx
  linarith only [(abs_le.mp (hτ r j x y hx hy hxy hyx)).1]

/-- First crossings, settled changes of speed, all misses already
incurred, and the forced part of future misses. Clip the sum once. -/
def cost (T : Time) (p : U) (f : Fin R → ℕ → Option ℝ) (u : ℝ) (b : ℕ) : ℝ≥0∞ :=
  let w := (W) p
  frameBill c w (observedPlays w f (w.source.handed b)) T +
    c.roughness * w.accruedOutputs (settledRoughness w f b) T +
    service dep la c u T p f (fun r => cut dep p r T b)

variable (L : ℝ≥0) (n : ℕ)

/-- Use the lower integral as for Buffer.floorPrice. We only need
measurability of the full objective for the policy comparison. -/
def floor (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, min (cap dep c L)
    (cost dep la c n p (τ.val.plays ((W) p) la) kn.speedBound b / ENNReal.ofReal (n : ℝ))
    ∂unifiedMeasure

include hk in
theorem floor_le (b : ℕ) (τ : Policy dep la c kn) :
    floor dep la c L n b τ ≤ price dep la c L n τ.val := by
  refine lintegral_mono_ae ?_
  filter_upwards [τ.property.withinStep] with p hs
  let f := τ.val.plays ((W) p) la
  have h := service_mono dep la c hk n p τ hs
    (a := fun r => cut dep p r n b) (b := fun r => speakerSampleCount dep p r n)
    (fun _ => min_le_left ..) (fun _ => le_rfl)
  rw [service_end] at h
  refine min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
  change _ ≤ ((W) p).accruedCost f c n
  rw [World.accruedCost]
  exact add_le_add (add_le_add (frameBill_le c _ _ _ _)
    (mul_le_mul_right (settled_rough_le _ _ _ _) _)) h

include hk in
theorem floor_mono (τ : Policy dep la c kn) :
    Monotone fun b => floor dep la c L n b τ := by
  intro b b' hb
  refine lintegral_mono_ae ?_
  filter_upwards [τ.property.withinStep] with p hs
  refine min_le_min le_rfl (ENNReal.div_le_div_right (add_le_add
    (add_le_add (frameBill_mono c _ _ _ (((W) p).source.handed_mono hb))
      (mul_le_mul_right (settled_rough_mono _ _ _ hb) _))
    (service_mono dep la c hk n p τ hs (fun r => cut_mono dep p r n hb)
      (fun _ => min_le_left ..))) _)

/-- The earlier inventory test also sees the alternative's future
positions. It can explain different misses, so keep the larger price. -/
def combined (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  max (Buffer.floorPrice dep la c kn.speedBound τ.val L n) (floor dep la c L n b τ)

include hk in
theorem combined_le (b : ℕ) (τ : Policy dep la c kn) :
    combined dep la c L n b τ ≤ price dep la c L n τ.val :=
  max_le (Buffer.floorPrice_le dep la c kn.speedBound τ.val L n τ.property)
    (floor_le dep la c hk L n b τ)

variable [Fintype H]

local notation "S" => unifiedTightSolution dep la c kn
local notation "P" => live dep la c hk

theorem floor_eq {b : ℕ} {τ : Policy dep la c kn} (hτ : before dep la c hk b τ) :
    floor dep la c L n b τ = floor dep la c L n b (P) := by
  refine lintegral_congr fun p => ?_
  let w := (W) p
  let x := (S).plays w la
  let y := τ.val.plays w la
  have hp (r : Fin R) (i : ℕ) (ht : (w.speaker r).out i ≤ w.source.handed b) : y r i = x r i :=
    CodedSolution.plays_eq_of_states (hτ.1 p) r i (ht.trans (handover_facts dep la c hk p b).1.ge)
  have hobs : observedPlays w y (w.source.handed b) = observedPlays w x (w.source.handed b) := by
    funext r k
    unfold observedPlays
    split
    · rename_i h
      exact hp r k h.le
    · rfl
  have hserv : service dep la c kn.speedBound n p y (fun r => cut dep p r n b) =
      service dep la c kn.speedBound n p x (fun r => cut dep p r n b) := by
    unfold service
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [committed_eq (f := y r) (g := x r) _ _ _ _ _ fun i hi =>
      hp r i (before_cut dep p r n b hi)]
  dsimp only [cost]
  rw [hobs,settledRoughness_eq_of_before w b hp,hserv]
  rfl

/-- This lower bound holds before either policy search. In particular,
it does not require evaluating a hypothetical receiver after the cut. -/
theorem floor_le_value (b : ℕ) : floor dep la c L n b (P) ≤ value dep la c L n hk b := by
  refine le_iInf fun τ => le_iInf fun h => ?_
  rw [← floor_eq dep la c hk L n h]
  exact floor_le dep la c hk L n b τ

theorem floor_le_combined {b : ℕ} {τ : Policy dep la c kn} (hτ : before dep la c hk b τ) :
    floor dep la c L n b (P) ≤ combined dep la c L n b τ :=
  (floor_eq dep la c hk L n hτ).ge.trans (le_max_right ..)

/-- Bound the entire suffix of the Bellman decomposition. The final
remaining loss is retained even if the handovers stop early. -/
theorem suffix_le {b B : ℕ} (hb : b ≤ B) :
    (∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) +
      remainingLoss dep la c L n hk B ≤ price dep la c L n (S) - floor dep la c L n b (P) := by
  have h : value dep la c L n hk b +
      (∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) =
      value dep la c L n hk B := by
    conv_lhs => lhs; rw [← telescope dep la c L n hk b]
    rw [add_assoc, sum_range_add_sum_Ico _ hb,telescope]
  have eq : value dep la c L n hk b +
      ((∑ j ∈ Ico b B, (senderLoss dep la c L n hk j + betweenLoss dep la c L n hk j)) +
        remainingLoss dep la c L n hk B) = price dep la c L n (S) := by
    rw [← add_assoc,h,remainingLoss,add_tsub_cancel_of_le (value_order dep la c L n hk B).2.2.2]
  have hfin := ne_top_of_le_ne_top (cap_ne_top dep c L)
    ((value_order dep la c L n hk b).2.2.2.trans (price_le_cap ..))
  refine le_trans ?_ (tsub_le_tsub_left (floor_le_value dep la c hk L n b) _)
  rw [← eq, ENNReal.add_sub_cancel_left hfin]

/-- The commitment caps the remaining regret once per horizon, for
any deterministic sequence of handover cuts. Earlier decisions, the
restriction on messages and overflow of the common cap still count. -/
theorem excess_le_cut (B : ℕ → ℕ) {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      limsup (fun k => initialLoss dep la c L k hk +
        (∑ j ∈ range (B k), (senderLoss dep la c L k hk j + betweenLoss dep la c L k hk j)) +
        (price dep la c L k (S) - floor dep la c L k (B k) (P)) +
        excess dep la c L k (S)) atTop := by
  refine (excess_le_losses dep la c L hk B hτ).trans (limsup_le_limsup
    (Eventually.of_forall fun k => add_le_add (add_le_add le_rfl ?_) le_rfl))
  exact tsub_le_tsub_left (floor_le_value dep la c hk L k (B k)) _

end Unisono.Solutions.Tight.Bellman.BufferValue
