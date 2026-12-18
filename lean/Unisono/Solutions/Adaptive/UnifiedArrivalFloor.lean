/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldLower
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel
import Unisono.Solutions.Adaptive.UnifiedTightSyncProb
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
import Unisono.Spec.Models.StreamingEndToEndObs

/-!
# A lower bound from capture, transmission and device requests

Each first crossing needs a frame at the far end of the resampler's
lookahead. Even a clairvoyant choice of playback time cannot precede
its handover, the earliest feasible network delivery and a usable
device callback. Charge the cheapest joint latency and tracking price
after that time. Subtract a capped allowance for frames a competing
controller may omit or replay under its speed constraint. Charge late
callbacks as forced misses, accounting for the crossings they can hide.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Arrival
open MeasureTheory Filter Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Spec.GenerativeWorld (backlog)
open Unisono.Spec.StreamingWorld (stretch_le_newFrames_add_missed)
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_capture_lt_bound)

variable {H M : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R)

section Network
open Unisono.Spec.UnifiedWorld.PathSample

/-- A lower bound on the time a message can arrive, from the handover
time, existing backlogs and propagation including both network interfaces.
The backlogs can overlap, so take their maximum. -/
def readyAt (t : Time) : Time :=
  let i := dep.sender
  let j := dep.host r
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  if j = i then t else
    t + max (baseSplit θ ω i j * baseRtt θ i j + txNicBase θ ω i + rxNicBase θ ω j)
      (max (backlog (outage θ ω i j) t) (max (backlog (linkPaused θ ω i j) t)
        (max (backlog (hostPaused θ ω i) t) (backlog (hostPaused θ ω j) t))))

private theorem ready_le {t s a : Time} {q : ℕ} (hr : dep.host r ≠ dep.sender) (ht : t ≤ s)
    (hd : (unifiedWorld dep p).network.deliver dep.sender (dep.host r) s q = some a) :
    readyAt dep p r t ≤ a := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let i := dep.sender
  let j := dep.host r
  have he : a = observed θ ω dep i j s q := by
    change delivery θ ω dep i j s q = some a at hd
    unfold delivery at hd
    split at hd
    · contradiction
    exact (Option.some.inj hd).symm
  have ht' : t + (baseSplit θ ω i j * baseRtt θ i j + txNicBase θ ω i + rxNicBase θ ω j) ≤ a := by
    rw [he,← add_assoc,← add_assoc]
    exact le_trans (by gcongr)
      ((s_add_baseFwd_le_reaches θ ω dep i j s q).trans (reaches_le_observed ..))
  have h₁ := remoteBlocked_of_outage_backlog dep p r (t_cut := t)
    (t_end := t + backlog (outage θ ω i j) t) (by rw [add_sub_cancel_left])
  have h₂ := remoteBlocked_of_linkPaused_backlog dep p r (t_cut := t)
    (t_end := t + backlog (linkPaused θ ω i j) t) (by rw [add_sub_cancel_left])
  have h₃ := remoteBlocked_of_sender_hostPaused_backlog dep p r (t_cut := t)
    (t_end := t + backlog (hostPaused θ ω i) t) (by rw [add_sub_cancel_left])
  have h₄ := remoteBlocked_of_rx_hostPaused_backlog dep p r (t_cut := t)
    (t_end := t + backlog (hostPaused θ ω j) t) (by rw [add_sub_cancel_left])
  simp only [readyAt,hr,↓reduceIte,add_max,max_le_iff]
  exact ⟨ht',h₁ s q a ht hd,h₂ s q a ht hd,h₃ s q a ht hd,h₄ s q a ht hd⟩

end Network

/-- Stop at the accounting horizon if no callback can yet use the frame. -/
def usableAt (t T : Time) : Time :=
  let d := (unifiedWorld dep p).speaker r
  let ready := readyAt dep p r t
  if h : ∃ b, ready ≤ d.asked b then
    min T (max ready (d.out (d.first (Nat.find h))))
  else T

private theorem usable_le {k b : ℕ} {t T : Time}
    (hb : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (ha : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k)
    (he : readyAt dep p r t ≤ ((unifiedWorld dep p).speaker r).asked b) :
    usableAt dep p r t T ≤ ((unifiedWorld dep p).speaker r).out k := by
  let d := (unifiedWorld dep p).speaker r
  have hex : ∃ j, readyAt dep p r t ≤ d.asked j := ⟨b,he⟩
  have hbk : d.first b ≤ k := (List.mem_range'_1.mp hb).1
  simp only [usableAt]
  rw [dite_eq_left hex]
  exact min_le_of_right_le (max_le (he.trans ha.le) (d.out_strictMono.monotone
    ((d.first_strictMono.monotone (Nat.find_min' hex he)).trans hbk)))

private theorem in_block (m : ℕ) :
    m ∈ (unifiedWorld dep p).source.block (m / dep.devBlockSize none) := by
  let B := dep.devBlockSize none
  rw [CaptureDevice.block,List.mem_range'_1]
  change m / B * B ≤ m ∧ m < m / B * B + ((m/B + 1)*B - m/B*B)
  rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  exact ⟨Nat.div_mul_le_self m B,Nat.lt_div_mul_add (dep.devBlockSize_pos none)⟩

private theorem near_end {y : ℝ} (hy : 0 ≤ y) :
    |((⌊y⌋₊ + (la.val - 1) : ℕ) : ℝ) - y| < la.val := by
  have hp : (1 : ℝ) ≤ la.val := by exact_mod_cast la.pos
  rw [Nat.cast_add,Nat.cast_sub la.pos,Nat.cast_one,abs_lt]
  constructor <;> linarith only [Nat.floor_le hy,Nat.lt_floor_add_one y,hp]

def handover (n : ℕ) : Time :=
  (unifiedWorld dep p).source.handed ((n + (la.val - 1)) / dep.devBlockSize none)

variable (τ : CodedSolution H R M) (hstar : τ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender)
include hstar in
private theorem needed_by {k n : ℕ} {y : ℝ} (T : Time)
    (hy : τ.plays (unifiedWorld dep p) la r k = some y) (hn : (n : ℝ) ≤ y) :
    let w := unifiedWorld dep p
    w.source.capture n < (w.speaker r).out k ∧
      usableAt dep p r (handover dep p la n) T ≤ (w.speaker r).out k := by
  intro w
  let m := ⌊y⌋₊ + (la.val - 1)
  let B := dep.devBlockSize none
  have hm := in_block dep p m
  have ht : handover dep p la n ≤ w.source.handed (m/B) :=
    w.source.handed_mono (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_floor hn) _))
  have hc : w.source.capture n ≤ w.source.handed (m/B) := by
    refine le_trans (w.source.capture_strictMono.monotone ?_) (w.source.handed_after (m/B))
    change n ≤ (m/B + 1)*B - 1
    rw [Nat.add_mul,one_mul]
    exact Nat.le_sub_one_of_lt (lt_of_le_of_lt ((Nat.le_floor hn).trans (Nat.le_add_right _ _))
      (Nat.lt_div_mul_add (dep.devBlockSize_pos none)))
  by_cases hr : dep.host r = dep.sender
  · obtain ⟨hy0,b,N,hb,ha,he,hh⟩ := τ.coded_plays_implies_held w la hy
    obtain ⟨b',hb',j,hj,hchain⟩ := coded_held_implies_causal_arrival τ w la (hh m (near_end la hy0))
    have hs : w.source.handed (m/B) ≤ (w.speaker r).asked b := by
      rw [← block_eq_of_mem hb' hm,← he]
      exact hchain.le.trans (τ.eventTime_mono w la hj.le)
    exact ⟨(hc.trans hs).trans_lt ha,usable_le dep p r hb ha
      (by simpa only [readyAt,hr,↓reduceIte] using ht.trans hs)⟩
  obtain ⟨hy0,b,hb,ha,hh⟩ := τ.coded_plays_implies_causal_arrival w la hstar hr hy
  obtain ⟨s,q,a,hs,hd,ha'⟩ := hh m (m/B) (near_end la hy0) hm
  have hsa : s < a := by
    obtain ⟨h₁,h₂⟩ := w.network.reach_mem _ _ _ _ _ hd
    exact h₁.trans_le h₂
  exact ⟨(hc.trans hs).trans_lt (hsa.trans (ha'.trans ha)),
    usable_le dep p r hb ha ((ready_le dep p r hr (ht.trans hs) hd).trans ha'.le)⟩

/-- Source frames in the prefix, independent of the competing policy. -/
def captured (T : Time) : Finset ℕ :=
  (range ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊).filter
    (fun n => (unifiedWorld dep p).source.capture n < T)

theorem mem_captured {T : Time} {n : ℕ} :
    n ∈ captured dep p T ↔ (unifiedWorld dep p).source.capture n < T := by
  rw [captured,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.cast_lt.mp
    ((unifiedWorld_capture_lt_bound dep p h).trans_le (Nat.le_ceil _)),h⟩⟩

/-- The interpolation that first crosses n can precede the later
sample of the step by at most one output period. -/
def delay (T : Time) (n : ℕ) : ℝ :=
  usableAt dep p r (handover dep p la n) T - Real.exp maxClockLogRate / dep.rate -
    (unifiedWorld dep p).source.capture n

def crossings (T : Time) : Finset ℕ :=
  newFrames (τ.plays (unifiedWorld dep p) la r) 0 (speakerSampleCount dep p r T - 1)

include hstar in
theorem crossing_delay {T : Time} {n : ℕ} (hn : n ∈ crossings dep p la r τ T) :
    n ∈ captured dep p T ∧
    ∃ l, (unifiedWorld dep p).latency (τ.plays (unifiedWorld dep p) la) r n = some l ∧
      delay dep p la r T n ≤ l := by
  let w := unifiedWorld dep p
  obtain ⟨k,_,hk,hg,hlo,hhi⟩ := exists_of_mem_newFrames _ _ _ hn
  obtain ⟨x,y,hx,hy,hxy,hy2,hmy⟩ := hg
  have hg' : NewGround (τ.plays w la r) k := ⟨x,y,hx,hy,hxy,hy2,hmy⟩
  rw [NewGround.maxPlayed_eq hg' hy] at hhi
  obtain ⟨hc,ht⟩ := needed_by dep p la r τ hstar T hy hhi
  have hbefore : (w.speaker r).out (k+1) < T := lt_of_not_ge
    (Nat.find_min (exists_out_ge dep p r T) (show k+1 < speakerSampleCount dep p r T by omega))
  refine ⟨(mem_captured dep p).mpr (hc.trans hbefore),?_⟩
  obtain ⟨l,hl,hle⟩ := w.le_latency_of_newGround (τ.plays w la) hg' hy hlo hhi
  have hstep : (w.speaker r).out (k+1) - (w.speaker r).out k ≤ Real.exp maxClockLogRate / dep.rate :=
    (outAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2) dep r k).2
  refine ⟨l,hl,le_trans (sub_le_sub ?_ le_rfl) hle⟩
  linarith only [ht,hstep]

section Price

private theorem quadratic_min {a b t d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : max 0 d ≤ x) :
    arrivalPrice a b t d ≤ a * x + b * (x-t)^2 := by
  change (let z := if decide (0 < b) then max (max 0 d) (t - a / (b + b)) else max 0 d
          a * z + b * ((z-t) * (z-t))) ≤ _
  dsimp only
  simp only [decide_eq_true_eq]
  by_cases hp : 0 < b
  · rw [ite_eq_left hp]
    let z := max (max 0 d) (t - a / (b+b))
    have hmul : (t - a / (b+b)) * (b+b) = t * (b+b) - a := by
      rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
    have hdiff : 0 ≤ (x-z)*(a + b*(x+z-2*t)) := by
      rcases le_or_gt z x with h | h
      · apply mul_nonneg (sub_nonneg.mpr h)
        have hz := mul_le_mul_of_nonneg_right (show t - a / (b+b) ≤ z from le_max_right ..)
          (add_nonneg hb hb)
        linarith only [hz,hmul,mul_le_mul_of_nonneg_left h hb]
      · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
        have hz : z = t - a / (b+b) := max_eq_right (by
          by_contra! hq
          have he : z = max 0 d := max_eq_left hq.le
          linarith only [he,h,hx])
        rw [← hz] at hmul
        linarith only [hmul,mul_le_mul_of_nonneg_left h.le hb]
    change a * z + b * ((z-t)*(z-t)) ≤ _
    linarith only [hdiff]
  have hb0 : b = 0 := le_antisymm (not_lt.mp hp) hb
  rw [ite_eq_right hp,hb0,zero_mul,zero_mul,add_zero,add_zero]
  exact mul_le_mul_of_nonneg_left hx ha

theorem arrivalPrice_le {a b t d l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hl : d ≤ l) :
    arrivalPrice a b t d ≤ a * max 0 l + b * (l-t)^2 := by
  refine le_trans (quadratic_min ha hb (max_le_max le_rfl hl) (t := t)) ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hb
  rcases le_total 0 l with h | h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg h ht, sq_nonneg l]

end Price

section Counting

private theorem count_crossings {K : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    let f := τ.plays (unifiedWorld dep p) la r
    (1-u) * ((K : ℝ)-1) ≤ ((newFrames f 0 (K-1)).card : ℝ) +
      crossingLoss (1-u) * missedBefore f K + (1 + (1-u)) := by
  intro f
  have hs0 : 0 < 1-u := sub_pos.mpr hu'
  have hc : crossingLoss (1-u) = (1 + 2*(1-u)) * (2 + 1/(1-u)) := by
    change (1 + ((1-u) + (1-u))) * (((2 : ℤ) : ℝ) / (↑(1 : ℕ)) + 1/(1-u)) = _
    norm_num [two_mul]
  rw [hc]
  cases K with
  | zero =>
    simp only [Nat.cast_zero,zero_sub,mul_neg,mul_one]
    exact le_trans (neg_nonpos.mpr hs0.le) (by positivity)
  | succ k =>
    have h := stretch_le_newFrames_add_missed (p := f) hu hu'
      (fun _ _ h => τ.nonneg_of_plays _ _ h) (fun j x y hx hy hxy hxy' => by
        have he := (abs_le.mp (hs r j x y hx hy hxy hxy')).1
        linarith only [he]) (Nat.zero_le k)
    rw [Nat.cast_zero,sub_zero] at h
    rw [Nat.cast_succ,add_sub_cancel_right,Nat.succ_sub_one]
    refine le_trans (mul_le_mul_of_nonneg_left h hs0.le) (le_of_eq ?_)
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
      mul_div_cancel₀ _ hs0.ne',mul_div_cancel₀ _ hs0.ne',mul_div_cancel₀ _ hs0.ne',one_mul]

/-- A callback on or after an output sample cannot fill that sample,
including when only part of the block was lost. -/
def forcedOutputs (T : Time) : ℕ :=
  let d := (unifiedWorld dep p).speaker r
  let B := dep.devBlockSize (some (dep.device r))
  ∑ k ∈ range (speakerSampleCount dep p r T), if d.out k ≤ d.asked (k / B) then 1 else 0

theorem forcedOutputs_le (T : Time) :
    forcedOutputs dep p r T ≤
      missedBefore (τ.plays (unifiedWorld dep p) la r) (speakerSampleCount dep p r T) := by
  let B := dep.devBlockSize (some (dep.device r))
  refine sum_le_sum fun k _ => ?_
  split
  next hk =>
    have hb : k ∈ ((unifiedWorld dep p).speaker r).block (k/B) := by
      rw [PlaybackDevice.block,List.mem_range'_1]
      change k/B*B ≤ k ∧ k < k/B*B + ((k/B+1)*B - k/B*B)
      rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
      exact ⟨Nat.div_mul_le_self k B,Nat.lt_div_mul_add (dep.devBlockSize_pos _)⟩
    rw [missedAt_of_none (τ.plays_eq_none_of_out_le (unifiedWorld dep p) la hb hk)]
  exact Nat.zero_le _

/-- No assumptions on which frames were selected, or on correlation
between selection, delay and the target. -/
private theorem capped_sum {A B : Finset ℕ} {price : ℕ → ℝ} {z s cost : ℝ} {K missed forced : ℕ}
    (hf : forced ≤ missed) (hc0 : 0 ≤ cost)
    (hsub : A ⊆ B) (hz : 0 ≤ z) (hc : z * crossingLoss s ≤ cost)
    (hcount : s * ((K : ℝ)-1) ≤ (A.card : ℝ) + crossingLoss s * missed + (1 + s)) :
    cost * forced + max 0 ((∑ n ∈ B, min z (price n)) -
      z * (max 0 (crossingDeficit s B.card K) + crossingLoss s * forced)) ≤
      (∑ n ∈ A, max 0 (price n)) + cost * missed := by
  have hmiss : (↑(B \ A).card : ℝ) ≤ max 0 (crossingDeficit s B.card K) + crossingLoss s * missed := by
    refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
    change (B.card : ℝ) - A.card ≤ (B.card - s * ((K : ℝ)-1) + (1+s)) + _
    linarith only [hcount]
  have h := mul_le_mul_of_nonneg_left hmiss hz
  have hu : (∑ n ∈ B \ A, min z (price n)) ≤ (↑(B \ A).card : ℝ) * z := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := B \ A) (fun n _ => min_le_left z (price n))
  have ha : (∑ n ∈ A, min z (price n)) ≤ ∑ n ∈ A, max 0 (price n) :=
    sum_le_sum fun n _ => le_trans (min_le_right _ _) (le_max_right ..)
  rw [← sum_sdiff hsub]
  have hfm : (forced : ℝ) ≤ missed := Nat.cast_le.mpr hf
  rw [add_max,add_zero]
  refine max_le (le_trans (mul_le_mul_of_nonneg_left hfm hc0)
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => le_max_left ..))) ?_
  linarith only [ha,hu,h,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hfm)]

end Counting

variable (c : Weights) (T : Time)

def framePrice (n : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  arrivalPrice (c.latency : ℝ) c.tracking (w.target n) (delay dep p la r T n) *
    (w.source.capture (n+1) - w.source.capture n)

/-- The cap is selected separately per speaker and prefix. The
subtraction pays for initial offsets, fractional progress and speed. -/
def speakerFloor (u : ℝ) : ℝ≥0∞ :=
  let B := captured dep p T
  let K := speakerSampleCount dep p r T
  let forced := (forcedOutputs dep p r T : ℝ)
  let deficit := max 0 (crossingDeficit (1-u) B.card K) + crossingLoss (1-u) * forced
  ⨆ z : {z : ℝ // 0 ≤ z ∧ z * crossingLoss (1-u) ≤ (c.missed : ℝ)},
    ENNReal.ofReal (c.missed * forced +
      max 0 ((∑ n ∈ B, min z.val (framePrice dep p la r c T n)) - z.val * deficit))

private theorem speakerFloor_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u)
    (hsub : crossings dep p la r τ T ⊆ captured dep p T) :
    speakerFloor dep p la r c T u ≤
      (∑ n ∈ crossings dep p la r τ T, ENNReal.ofReal (framePrice dep p la r c T n)) +
      (c.missed : ℝ≥0∞) * missedBefore (τ.plays (unifiedWorld dep p) la r) (speakerSampleCount dep p r T) := by
  refine iSup_le fun z => ?_
  have h := capped_sum (price := framePrice dep p la r c T)
    (forcedOutputs_le dep p la r τ T) c.missed.coe_nonneg hsub z.property.1 z.property.2
    (count_crossings dep p la r τ (K := speakerSampleCount dep p r T) hu hu' hs)
  refine le_trans (ENNReal.ofReal_le_ofReal h) ?_
  rw [ENNReal.ofReal_add (sum_nonneg fun _ _ => le_max_left ..) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left ..),
    ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_le,max_eq_right,le_refl]

private def duration (w : World H R) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (w.source.capture (n+1) - w.source.capture n)

include hstar in
private theorem crossing_price {n : ℕ} (hn : n ∈ crossings dep p la r τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    ENNReal.ofReal (framePrice dep p la r c T n) ≤
      ((c.latency : ℝ≥0∞) * w.latencyAt f r n + (c.tracking : ℝ≥0∞) * w.trackingAt f r n) *
        duration w n := by
  intro w f
  obtain ⟨_,l,hl,hd⟩ := crossing_delay dep p la r τ hstar hn
  have ht : 0 ≤ w.target n := (PathSample.targetLatencyAt_pos (extractHyper p.1) _).le
  have hm := arrivalPrice_le c.latency.coe_nonneg c.tracking.coe_nonneg ht hd
  have hdur := (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  refine le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hdur))) ?_
  change w.latency f r n = some l at hl
  simp only [World.latencyAt,World.trackingAt,hl]
  rw [ENNReal.ofReal_mul' (sub_nonneg.mpr hdur),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul c.latency.coe_nonneg,ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_max,ENNReal.ofReal_zero,
    max_eq_right zero_le]
  exact le_rfl

omit [DecidableEq H] in
private theorem frame_sum (w : World H R) (T : Time) (v : Fin R → ℕ → ℝ≥0∞)
    (S : Fin R → Finset ℕ) (hs : ∀ r, ∀ n ∈ S r, w.source.capture n < T) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, ∑ n ∈ S r, v r n * duration w n ≤
      w.accruedFrames (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r, v r n) T := by
  let A := univ.biUnion S
  have he (n) (hn : n ∈ A) : w.source.capture n < T := by
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hn
    exact hs r n hr
  refine le_trans (mul_le_mul_right (sum_le_sum (s := univ) fun r _ =>
    sum_le_sum_of_subset (f := fun n => v r n * duration w n)
      (show S r ⊆ A from subset_biUnion_of_mem S (mem_univ r))) _) ?_
  rw [sum_comm,Finset.mul_sum]
  unfold World.accruedFrames
  refine le_trans ?_ (sum_le_tsum A)
  refine sum_le_sum fun n hn => ?_
  rw [ite_eq_left (he n hn), ← sum_mul,mul_assoc]
  exact le_rfl

include hstar in
private theorem covered_le :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ∑ r, ∑ n ∈ crossings dep p la r τ T, ENNReal.ofReal (framePrice dep p la r c T n)
      ≤ c.latency * w.accruedFrames (w.latencyCost f) T +
        c.tracking * w.accruedFrames (w.trackingCost f) T := by
  intro w f
  let S := fun r => crossings dep p la r τ T
  have hs (r) (n) (hn : n ∈ S r) : w.source.capture n < T :=
    (mem_captured dep p).mp (crossing_delay dep p la r τ hstar hn).1
  refine le_trans (mul_le_mul_right (sum_le_sum fun r _ => sum_le_sum fun n hn =>
    crossing_price dep p la r τ hstar c T hn) _) ?_
  simp only [add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,mul_add]
  rw [mul_left_comm (R : ℝ≥0∞)⁻¹ (c.latency : ℝ≥0∞),
    mul_left_comm (R : ℝ≥0∞)⁻¹ (c.tracking : ℝ≥0∞)]
  exact add_le_add (mul_le_mul_right (frame_sum w T (w.latencyAt f) S hs) _)
    (mul_le_mul_right (frame_sum w T (w.trackingAt f) S hs) _)

private theorem missed_le :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ∑ r, (c.missed : ℝ≥0∞) * (missedBefore (f r) (speakerSampleCount dep p r T) : ℝ≥0∞)
      ≤ c.missed * w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T := by
  intro w f
  rw [← Finset.mul_sum,mul_left_comm,World.accruedOutputs]
  refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ => ?_) _) _
  unfold missedBefore
  rw [Nat.cast_sum]
  refine le_trans ?_ (sum_le_tsum (range (speakerSampleCount dep p r T)))
  refine sum_le_sum fun k hk => ?_
  have h : (w.speaker r).out k < T :=
    lt_of_not_ge (Nat.find_min (exists_out_ge dep p r T) (mem_range.mp hk))
  rw [ite_eq_left h]

/-- Finite prefix. Each speaker can choose its own cap. The comparison
accounts for missed samples once and drops the nonnegative sync,
roughness and discontinuity terms. -/
def prefixCharge (u : ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, speakerFloor dep p la r c T u

include hstar in
theorem prefixCharge_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    prefixCharge dep p la c T u ≤
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T := by
  have hsub (r) : crossings dep p la r τ T ⊆ captured dep p T :=
    fun _ hn => (crossing_delay dep p la r τ hstar hn).1
  refine le_trans (mul_le_mul_right (sum_le_sum fun r _ =>
    speakerFloor_le dep p la r τ c T hu hu' hs (hsub r)) _) ?_
  rw [sum_add_distrib,mul_add]
  refine le_trans (add_le_add (covered_le dep p la τ hstar c T) (missed_le dep p la τ c T)) ?_
  unfold World.accruedCost
  refine le_trans (add_le_add ?_ le_rfl) (le_add_right le_rfl)
  exact le_trans (add_le_add le_add_self le_rfl) (le_add_right le_rfl)

/-- A bounded observation for the two long-run expected cost conventions.
The truncation is the maximum output rate times the price of a miss. -/
def prefixRate (u : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
    (prefixCharge dep p la c T u / ENNReal.ofReal T)

/-- Full prior, before any realization of the controller. The supremum
over admissible caps is taken inside the expectation. -/
def arrivalFloor (u : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ∫⁻ p, prefixRate dep p la c ((n : ℝ)+1) u ∂unifiedMeasure) atTop

/-- Every admissible networked controller pays at least this much
under both expected-cost criteria. Only the comparison class's routing
and speed restrictions are used. -/
theorem arrivalFloor_le_leastExpectedCost {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hτ : UnifiedCompared dep la c u M τ) :
    arrivalFloor dep la c u ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine τ.limsup_lintegral_le_leastExpectedCost_of_part ht ENNReal.ofReal_ne_top
    (fun _ _ => min_le_left ..) (fun _ _ => le_rfl) ?_
  exact hτ.withinStep.mono fun p hs n => min_le_of_right_le
    (ENNReal.div_le_div_right (prefixCharge_le dep p la τ hτ.carriesFrames c _ hu hu' hs) _)

end Unisono.Solutions.Tight.Arrival
