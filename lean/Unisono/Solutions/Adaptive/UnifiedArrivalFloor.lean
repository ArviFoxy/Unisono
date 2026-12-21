-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedArrivalNetwork
public import Unisono.Solutions.Adaptive.UnifiedCrossingLoss
public import Unisono.Spec.Models.ProofPriorReal

/-!
# A lower bound from capture, transmission and device requests

Each first crossing needs a frame at the far end of the resampler's
lookahead. Even a clairvoyant choice of playback time cannot precede
its handover, the earliest feasible network delivery and a usable
device callback. Charge the cheapest joint latency and tracking price
after that time. Minimum playback speed propagates future constraints
back to earlier frames on the speaker’s actual output timeline. Each crossing can use its own future deadline
and price, subject to a common budget on overlapping intervals. Maximum
playback speed propagates past constraints forward. The price of each
omitted crossing includes its effect on later frames. Also price
waiting versus synchronization to a common reference on frames that
every speaker crosses. Subtract a capped
allowance for frames a competing controller may omit or replay under
its speed constraint. Charge outputs before first use and late callbacks
once. A run of forced misses can only restart once, and a miss before
the first possible play cannot interrupt an earlier crossing. At each
later block deadline, compare demand at minimum speed to the available
source. Only the largest shortage beyond forced outputs is additional.
Alternatively price both missed samples and breaks against the same
shortage. Take the better of these overlapping bounds for each speaker.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Arrival
open MeasureTheory Filter Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_capture_lt_bound)

variable {H M : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (p : UnifiedSpace H R) (la : ℕ+) (r : Fin R)

section Prefix
set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [TimingSupport pop]

/-- Stop at the accounting horizon if no callback can yet use the frame. -/
def usableAt (t T : Time) : Time :=
  let d := (unifiedWorld dep p).speaker r
  let ready := readyAt dep p r t T
  if h : ∃ b, ready ≤ d.asked b then
    min T (max ready (d.out (d.first (Nat.find h))))
  else T

private theorem usable_le {k b : ℕ} {t T : Time}
    (hb : k ∈ ((unifiedWorld dep p).speaker r).block b)
    (ha : ((unifiedWorld dep p).speaker r).asked b < ((unifiedWorld dep p).speaker r).out k)
    (he : readyAt dep p r t T ≤ ((unifiedWorld dep p).speaker r).asked b) :
    usableAt dep p r t T ≤ ((unifiedWorld dep p).speaker r).out k := by
  let d := (unifiedWorld dep p).speaker r
  have hex : ∃ j, readyAt dep p r t T ≤ d.asked j := ⟨b,he⟩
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

omit pop in
private theorem near_end {y : ℝ} (hy : 0 ≤ y) :
    |((⌊y⌋₊ + (la.val - 1) : ℕ) : ℝ) - y| < la.val := by
  have hp : (1 : ℝ) ≤ la.val := by exact_mod_cast la.pos
  rw [Nat.cast_add,Nat.cast_sub la.pos,Nat.cast_one,abs_lt]
  constructor <;> linarith only [Nat.floor_le hy,Nat.lt_floor_add_one y,hp]

def handover (n : ℕ) : Time :=
  (unifiedWorld dep p).source.handed ((n + (la.val - 1)) / dep.devBlockSize none)

variable (τ : CodedSolution H R M) (hstar : τ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender)

include hstar in
/-- First authorization, by any copy or by parity, cannot precede the
FIFO observation bound. The statement also covers local playback. -/
theorem held_after_ready {f b n : ℕ} {t : Time} (cutoff : Time)
    (hb : f ∈ (unifiedWorld dep p).source.block b)
    (ht : t ≤ (unifiedWorld dep p).source.handed b)
    (hh : f ∈ (τ.states (unifiedWorld dep p) la (n+1)).held (dep.host r)) :
    let w := unifiedWorld dep p
    w.source.handed b ≤ τ.eventTime w la n ∧ readyAt dep p r t cutoff ≤ τ.eventTime w la n := by
  intro w
  obtain ⟨b',hb',j,hj,hchain⟩ := coded_held_implies_causal_arrival τ w la hh
  rw [block_eq_of_mem hb' hb] at hchain
  have hs := hchain.le.trans (τ.eventTime_mono w la (Nat.le_of_lt_succ hj))
  refine ⟨hs, ?_⟩
  by_cases hr : dep.host r = dep.sender
  · simpa only [readyAt, hr, ↓reduceIte] using ht.trans hs
  let σ := τ.toUncoded la
  let E : H → Time → Time := fun h T =>
    if h = dep.host r ∧ t ≤ T then max T (readyAt dep p r t cutoff) else T
  have hle : ∀ h T, T ≤ E h T := by
    intro h T
    unfold E
    split
    · exact le_max_left ..
    · exact le_rfl
  have hE : ∀ h s q a, w.network.deliver w.sender h s q = some a → ∀ T ≤ s, E h T ≤ a := by
    intro h s q a hd T hT
    have hTa := hT.trans (w.network.after _ _ _ _ _ hd).le
    unfold E
    split
    · next hc =>
        obtain ⟨rfl, hcut⟩ := hc
        exact max_le hTa (ready_le dep p r cutoff hr (hcut.trans hT) hd)
    · exact hTa
  obtain ⟨i,hi,a,_,_,_,_,he,_,ha⟩ := σ.earliest_le_of_held w la hE hle
    (τ.toUncoded_carriesFramesOn la hstar) hr hb (τ.held_subset_toUncoded w la (n+1) _ hh)
  have hevent : σ.eventTime w la i = a := σ.handled_time w la he
  rw [← hevent] at ha
  rw [← τ.toUncoded_eventTime_eq]
  refine le_trans ?_ (ha.trans (σ.eventTime_mono w la (Nat.le_of_lt_succ hi)))
  unfold E
  rw [ite_eq_left ⟨rfl,ht⟩]
  exact le_max_right ..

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
  obtain ⟨hy0,b,N,hb,ha,he,hh⟩ := τ.coded_plays_implies_held w la hy
  have hf := hh m (near_end la hy0)
  cases N with
  | zero => simp [CodedSolution.states, CodedState.start, State.start] at hf
  | succ j =>
    obtain ⟨hs,hr⟩ := held_after_ready dep p la r τ hstar T hm ht hf
    have hj := (τ.eventTime_mono w la (Nat.le_succ j)).trans he.le
    exact ⟨(hc.trans (hs.trans hj)).trans_lt ha, usable_le dep p r hb ha (hr.trans hj)⟩

include hstar in
/-- Even the earliest playable position needs source frame zero.
Strictly earlier outputs contribute the same miss to every competitor. -/
theorem plays_none_before_capture {k : ℕ} (hk : ((unifiedWorld dep p).speaker r).out k < 0) :
    τ.plays (unifiedWorld dep p) la r k = none := by
  cases hy : τ.plays (unifiedWorld dep p) la r k with
  | none => rfl
  | some y =>
    have h : (↑(0 : ℕ) : ℝ) ≤ y := by
      rw [Nat.cast_zero]
      exact τ.nonneg_of_plays _ _ hy
    have hc := (needed_by dep p la r τ hstar 0 hy h).1
    rw [Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_zero] at hc
    exact False.elim (not_lt_of_ge hk.le hc)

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

section Advance

omit [DecidableEq H] pop in
private theorem before_position (f : ℕ → Option ℝ) {m : ℕ} (hm : 0 < m)
    (j : ℕ) (h : ∀ i < j, ∀ y, f i = some y → y < (m : ℝ)) :
    maxPlayed f j < m := by
  induction j with
  | zero => exact Nat.cast_pos.mpr hm
  | succ j ih =>
    have h' := ih (fun i hi => h i (by omega))
    cases hx : f j with
    | none => rwa [maxPlayed_succ_none hx]
    | some y => rw [maxPlayed_succ_some hx]; exact max_lt (h _ (by omega) _ hx) h'

include hstar in
private theorem advance_index (c : Weights) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) {T : Time} {n m W k : ℕ} {y : ℝ}
    (hy : τ.plays (unifiedWorld dep p) la r (k+1) = some y)
    (hn : (n : ℝ) ≤ y) (hnm : n ≤ m) (hm : m ≤ n+W) :
    let t := usableAt dep p r (handover dep p la m) T
    let f := τ.plays (unifiedWorld dep p) la r
    let M := nearbyUnits f (breakCredit c (1-u)) (speakerSampleCount dep p r T) W n
    (speakerSampleCount dep p r t : ℝ) - k ≤
      1 + 1 + ((m : ℝ) - n)/(1-u) + interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u) := by
  intro t f M
  let j := speakerSampleCount dep p r t
  have hp := sub_pos.mpr hu'
  have hL := interruptionLoss_pos hp.le (credit_bounds c hp).1
  have hM : 0 ≤ M := nearbyUnits_nonneg _ (credit_bounds c hp).1 _ _ _
  by_cases hj : j ≤ k+1
  · have ht : (j : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hj
    have hd : 0 ≤ ((m : ℝ) - n)/(1-u) :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm)) hp.le
    have hc : 0 ≤ interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u) := by positivity
    change (j : ℝ) - k ≤ _
    linarith only [ht,hd,hc]
  have htime : t ≤ T := by
    dsimp only [t, usableAt]
    split
    · exact min_le_left ..
    exact le_rfl
  have hjK : j ≤ speakerSampleCount dep p r T :=
    Nat.find_min' (exists_out_ge dep p r t) (htime.trans (Nat.find_spec (exists_out_ge dep p r T)))
  have he : ∀ i < j, ∀ z, f i = some z → z < (m : ℝ) := by
    intro i hi z hz
    exact lt_of_not_ge fun h => Nat.find_min (exists_out_ge dep p r t) hi
      (needed_by dep p la r τ hstar T hz h).2
  have hm' : 0 < m := Nat.cast_pos.mp ((Nat.cast_nonneg n).trans_lt
    (hn.trans_lt (he _ (not_le.mp hj) _ hy)))
  have htop := before_position f hm' j he
  rw [← Nat.sub_add_cancel (show 1 ≤ j by omega)] at htop
  have h := advance_count f hp.le (fun _ _ hx => τ.nonneg_of_plays _ _ hx)
    (fun i x z hx hz hxz hxz' => by
      linarith only [(abs_le.mp (hs r i x z hx hz hxz hxz')).1])
    (by linarith only [hu]) (credit_bounds c hp) hy hn hm (show k+1 ≤ j-1 by omega)
    (show j-1 < speakerSampleCount dep p r T by omega) htop
  rw [Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one, Nat.cast_succ] at h
  change (j : ℝ)-k ≤ 1 + 1 + ((m : ℝ) - n)/(1-u) + interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u)
  rw [add_assoc,← add_div,← sub_le_iff_le_add', le_div_iff₀ hp]
  unfold M
  linarith only [h]

omit pop in
/-- A bound on the number of steps back to the crossing also gives
a bound on the output clock. Both use the same interruption price P * e.
Truncating the earlier index at zero is safe even for late device starts. -/
theorem clockAdvanceDelay_le {out : ℕ → ℝ} {j k : ℕ} {P s t x a e : ℝ}
    (hP : 0 ≤ P) (hd : 0 ≤ x/s) (he : 0 ≤ e)
    (hmono : Monotone out)
    (hstep : ∀ i l : ℕ, i ≤ l → out l - out i ≤ P * ((l : ℝ)-i))
    (ht : t ≤ out j) (hi : (j : ℝ)-k ≤ 1+1+x/s+e) :
    clockAdvanceDelay P s t x a out j ≤ out k - a + P*e := by
  let d := 1+1+x/s
  have h (i : ℕ) {y : ℝ} (hy : 0 ≤ y) (hb : k < i → (i : ℝ)-k ≤ y) :
      out i - out k ≤ P*y := by
    rcases le_or_gt i k with hle | hgt
    · exact (sub_nonpos.mpr (hmono hle)).trans (mul_nonneg hP hy)
    exact (hstep _ _ hgt.le).trans (mul_le_mul_of_nonneg_left (hb hgt) hP)
  have hfrac := sub_nonneg.mpr (Nat.floor_le (show 0 ≤ d by unfold d; positivity))
  have hwhole := h j (show 0 ≤ d+e by unfold d; positivity) (fun _ => hi)
  have hslot := h (j - ⌊d⌋₊) (add_nonneg hfrac he) (by
    intro hk
    rw [Nat.cast_sub (show ⌊d⌋₊ ≤ j by omega)]
    change (j : ℝ)-k ≤ d+e at hi
    linarith only [hi])
  change max (t - P*d - a) (out (j - ⌊d⌋₊) - P*(d-⌊d⌋₊) - a) ≤ _
  exact max_le (by linarith only [ht,hwhole]) (by linarith only [hslot])

include hstar in
private theorem advance_delay_le (c : Weights) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) {T : Time} {n m W : ℕ}
    (hn : n ∈ crossings dep p la r τ T) (hnm : n ≤ m) (hm : m ≤ n+W) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    let P := Real.exp maxClockLogRate / dep.rate
    let M := nearbyUnits (f r) (breakCredit c (1-u)) (speakerSampleCount dep p r T) W n
    let t := usableAt dep p r (handover dep p la m) T
    ∃ l, w.latency f r n = some l ∧
      clockAdvanceDelay P (1-u) t ((m : ℝ)-n) (w.source.capture n)
        (w.speaker r).out (speakerSampleCount dep p r t) ≤
        l + P * (interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u)) := by
  intro w f P M t
  obtain ⟨k,_,_,hg,hlo,hhi⟩ := exists_of_mem_newFrames _ _ _ hn
  obtain ⟨x,y,hx,hy,hxy,hy2,hmy⟩ := hg
  have hg' : NewGround (f r) k := ⟨x,y,hx,hy,hxy,hy2,hmy⟩
  rw [NewGround.maxPlayed_eq hg' hy] at hhi
  obtain ⟨l,hl,hle⟩ := w.le_latency_of_newGround f hg' hy hlo hhi
  let j := speakerSampleCount dep p r t
  have ht : t ≤ (w.speaker r).out j := Nat.find_spec (exists_out_ge dep p r t)
  have hp := sub_pos.mpr hu'
  have hP : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  have hL := interruptionLoss_pos hp.le (credit_bounds c hp).1
  have hM : 0 ≤ M := nearbyUnits_nonneg _ (credit_bounds c hp).1 _ _ _
  let e := interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u)
  have hd := div_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hnm)) hp.le
  have hstep (i l : ℕ) (hil : i ≤ l) :
      (w.speaker r).out l - (w.speaker r).out i ≤ P * ((l : ℝ)-i) := by
    have h := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_out_sub_bounds dep p r hil).2
    rwa [← mul_div_assoc, ← div_mul_eq_mul_div] at h
  exact ⟨l,hl,(clockAdvanceDelay_le hP.le hd (show 0 ≤ e by unfold e; positivity)
    (w.speaker r).out_strictMono.monotone hstep ht
    (advance_index dep p la r τ hstar c hu hu' hs hy hhi hnm hm)).trans
      (add_le_add hle le_rfl)⟩

include hstar in
/-- Frames crossed after an earlier delivery need enough time even at
maximum speed. Allow a period at each end and pay for every hole in
[m,n), including frames bypassed by the very first playback. -/
private theorem recovery_delay_le {u : ℝ} (hu : 0 ≤ u)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) {T : Time} {n m : ℕ}
    (hn : n ∈ crossings dep p la r τ T) (hm : m ≤ n) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    let P := Real.exp (-maxClockLogRate) / dep.rate
    let holes := recoveryHoles (crossings dep p la r τ T) m n
    let t := usableAt dep p r (handover dep p la m) T
    ∃ l, w.latency f r n = some l ∧
      recoveryDelay P (Real.exp maxClockLogRate / dep.rate) (1+u) t
        ((n : ℝ)-m) (w.source.capture n) ≤ l + P * (holes / (1+u)) := by
  intro w f P holes t
  obtain ⟨k,_,_,hg,hlo,hhi⟩ := exists_of_mem_newFrames _ _ _ hn
  obtain ⟨x,y,hx,hy,hxy,hy2,hmy⟩ := hg
  have hg' : NewGround (f r) k := ⟨x,y,hx,hy,hxy,hy2,hmy⟩
  let j := speakerSampleCount dep p r t
  have ht : t ≤ (w.speaker r).out j := Nat.find_spec (exists_out_ge dep p r t)
  have hready (i : ℕ) (z : ℝ) (hz : f r i = some z) (hmz : (m : ℝ) ≤ z) : j ≤ i :=
    Nat.find_min' (exists_out_ge dep p r t) (needed_by dep p la r τ hstar T hz hmz).2
  have hj : j ≤ k+1 := hready _ _ hy ((Nat.cast_le.mpr hm).trans
    (hhi.trans_eq (NewGround.maxPlayed_eq hg' hy)))
  have hc := recovery_count (f r) (speed := 1+u) (le_add_of_nonneg_right hu)
    (fun i a b ha hb hab hab' => by
      linarith only [(abs_le.mp (hs r i a b ha hb hab hab')).2]) hm hj hn hhi hready
  have hdiv : ((n : ℝ)-m) / (1+u) - 1 ≤
      ((↑(k+1 : ℕ) : ℝ) - j) + holes / (1+u) := by
    rw [Nat.cast_succ, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 1+u)]
    rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : 1+u ≠ 0)]
    change (n : ℝ)-m ≤ (1+u) * ((k : ℝ)+1-j+1) + holes at hc
    linarith only [hc]
  have htime : P * ((↑(k+1 : ℕ) : ℝ) - j) ≤ (w.speaker r).out (k+1) - t := by
    have h := (Unisono.Solutions.Adaptive.Unified.unifiedWorld_out_sub_bounds dep p r hj).1
    rw [← mul_div_assoc, ← div_mul_eq_mul_div] at h
    exact h.trans (sub_le_sub le_rfl ht)
  rw [NewGround.maxPlayed_eq hg' hy] at hhi
  obtain ⟨l,hl,hle⟩ := w.le_latency_of_newGround f hg' hy hlo hhi
  have hstep : (w.speaker r).out (k+1) - (w.speaker r).out k ≤ Real.exp maxClockLogRate / dep.rate :=
    (outAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2) dep r k).2
  refine ⟨l,hl,?_⟩
  change t + P * (((n : ℝ)-m) / (1+u) - 1) - Real.exp maxClockLogRate / dep.rate -
    w.source.capture n ≤ l + P * (holes / (1+u))
  have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  linarith only [htime, hstep, hle, mul_le_mul_of_nonneg_left hdiv hp.le]

end Advance
section Price
omit pop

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

/-- The reference endpoint can also wait longer than its earliest
arrival. Below that deadline we can charge a squared distance to it.
Above it we only charge the price of waiting. -/
theorem pairedArrivalPrice_le {a b g t d e x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (ht : 0 ≤ t) (hd : d ≤ x) (he : e ≤ y) :
    pairedArrivalPrice a b g t d e ≤ g * (x-y)^2 + (a * max 0 x + b * (x-t)^2) := by
  unfold pairedArrivalPrice
  split
  next h =>
    obtain ⟨he0,hg0⟩ := Bool.and_eq_true_iff.mp h
    have ep : 0 < e := of_decide_eq_true he0
    have gp : 0 < g := of_decide_eq_true hg0
    have hp := add_pos_of_nonneg_of_pos hb gp
    change min (arrivalPrice a b t (max d e))
      (arrivalPrice a (b+g) ((b*t+g*e)/(b+g)) d + b*g/(b+g)*((t-e)*(t-e))) ≤ _
    rcases le_total e x with hxe | hxe
    · exact min_le_of_left_le (le_trans (arrivalPrice_le ha hb ht (max_le hd hxe))
        (le_add_of_nonneg_left (mul_nonneg hg (sq_nonneg _))))
    have hs := arrivalPrice_le ha hp.le (div_nonneg
      (add_nonneg (mul_nonneg hb ht) (mul_nonneg hg ep.le)) hp.le) hd
    have hsq : (b+g)*(x - (b*t+g*e)/(b+g))^2 + b*g/(b+g)*((t-e)*(t-e)) =
        b*(x-t)^2 + g*(x-e)^2 := by
      field_simp
      ring
    have hdist : g*(x-e)^2 ≤ g*(x-y)^2 := by
      rw [sub_sq_comm x e,sub_sq_comm x y]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hxe) (sub_le_sub he le_rfl) 2) hg
    apply min_le_of_right_le
    linarith only [hs,hsq,hdist]
  exact le_trans (arrivalPrice_le ha hb ht hd)
    (le_add_of_nonneg_left (mul_nonneg hg (sq_nonneg _)))

/-- The supporting line can overcharge by at most the slope budget
times the delay that interruptions erased. -/
theorem advancePrice_le {a b t d x L e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (he : 0 ≤ e) (hd : d ≤ x + e) :
    advancePrice a b t d L ≤ a * max 0 x + b * (x-t)^2 + L*e := by
  let z := min a L
  let q := if 0 < b then min (max 0 (d-t)) ((L-z)/(b+b)) else 0
  have hz : 0 ≤ z := le_min ha hL
  have hLz : z ≤ L := min_le_right ..
  have hq : 0 ≤ q := by
    unfold q
    split
    · exact le_min (le_max_left ..) (div_nonneg (sub_nonneg.mpr hLz) (add_nonneg hb hb))
    exact le_rfl
  have hgrad : z + (b+b)*q ≤ L := by
    unfold q
    split
    next hp =>
      have h := mul_le_mul_of_nonneg_left
        (min_le_right (max 0 (d-t)) ((L-z)/(b+b))) (add_nonneg hb hb)
      rw [mul_div_cancel₀ _ (by positivity)] at h
      linarith only [h]
    rw [mul_zero,add_zero]
    exact hLz
  have hbase : z*x ≤ a*max 0 x :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) hz).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (le_max_left ..))
  have hp : 0 ≤ z + (b+b)*q := by positivity
  change (let r := if decide (0 < b) then min (max 0 (d-t)) ((L-z)/(b+b)) else 0
          z*d + b*r*((d-t+(d-t))-r)) ≤ _
  dsimp only
  simp only [decide_eq_true_eq]
  change z*d + b*q*((d-t+(d-t))-q) ≤ _
  linarith only [hbase,mul_le_mul_of_nonneg_left hd hp,mul_le_mul_of_nonneg_right hgrad he,
    mul_nonneg hb (sq_nonneg (x-t-q))]

/-- A speaker can save at most one quadratic discount relative to the
reference. The reference itself pays no discount. -/
private theorem advance_discount {a b g t d x y q e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 < g) (hq : 0 ≤ q) (he : 0 ≤ e) (hd : d ≤ y + e) :
    advancePrice a b t d q ≤ g*(x-y)^2 + (a * max 0 x + b * (x-t)^2) + q*e + q*q/(4*g) := by
  have hs : q * max 0 (y-x) ≤ g * (x-y)^2 + q*q/(4*g) := by
    rcases le_total (y-x) 0 with h | h
    · rw [max_eq_left h, mul_zero]
      positivity
    rw [max_eq_right h, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (q - 2*g*(y-x))]
  have hl : d ≤ x + (e + max 0 (y-x)) := by
    linarith only [hd,le_max_right (0 : ℝ) (y-x)]
  have hp := advancePrice_le (t := t) ha hb hq (add_nonneg he (le_max_left ..)) hl
  linarith only [hp,hs]

/-- The *total* interruption allowance is L * e even with many speakers.
Only the R - 1 distinct incident pairs can trade delay against sync. -/
theorem jointAdvancePrice_le {a b g t d L e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hL : 0 ≤ L) (he : 0 ≤ e) (x : Fin R → ℝ) (j : Fin R) (hd : d ≤ x j + e) :
    jointAdvancePrice (R : ℝ) a b g t d L ≤
      (∑ i, (g*(x i-x j)^2 + (a * max 0 (x i) + b * (x i-t)^2))) + L*e := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  let q := L / R
  have hq : 0 ≤ q := div_nonneg hL hr.le
  let delta := q*q/(4*g)
  change (if decide (0 < g) then (R : ℝ) * advancePrice a b t d q -
    (R-1 : ℝ) * (q*q/((sQ 4 1 : ℝ)*g)) else 0) ≤ _
  rw [show (sQ 4 1 : ℝ) = 4 by change ((4 : ℤ) : ℝ) / (↑(1 : ℕ) : ℝ) = 4; norm_num]
  simp only [decide_eq_true_eq]
  split
  next hg' =>
    have h (i : Fin R) : advancePrice a b t d q ≤
        g*(x i-x j)^2 + (a * max 0 (x i) + b * (x i-t)^2) + q*e +
          (delta - if i = j then delta else 0) := by
      by_cases hij : i = j
      · subst i
        simpa only [sub_self, ite_true, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero]
          using advancePrice_le (t := t) ha hb hq he hd
      rw [ite_eq_right hij, sub_zero]
      exact advance_discount ha hb hg' hq he hd
    have hs := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_const, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
      sum_const, sum_const, sum_ite_eq', ite_eq_left (mem_univ j)] at hs
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [← mul_assoc (R : ℝ) q e, show (R : ℝ) * q = L from mul_div_cancel₀ L hr.ne'] at hs
    rw [sub_le_iff_le_add,sub_mul,one_mul]
    exact hs
  exact add_nonneg (sum_nonneg fun i _ => by positivity) (mul_nonneg hL he)

private theorem slope_charge {P s v loss : ℝ} (hP : 0 < P) (hs : 0 < s)
    (hl : 0 < loss) (hv : 0 ≤ v) (M : ℝ) :
    0 ≤ advanceSlope P s 1 v loss ∧
    advanceSlope P s 1 v loss * (P * (loss*M/s)) = v*M := by
  change 0 ≤ v*s/(loss*P*1) ∧ v*s/(loss*P*1) * (P * (loss*M/s)) = _
  constructor
  · positivity
  field_simp

end Price

section Counting

def firstUse (T : Time) : Time := usableAt dep p r (handover dep p la 0) T

def beforeSource (T : Time) (k : ℕ) : Bool :=
  decide (((unifiedWorld dep p).speaker r).out k < firstUse dep p la r T)

def earlyOutputs (T : Time) : ℕ :=
  ∑ k ∈ range (speakerSampleCount dep p r T), (beforeSource dep p la r T k).toNat

/-- The union of early outputs and late callbacks, including a
callback that is already too late for only part of its block. -/
def forcedAt (T : Time) (k : ℕ) : Bool :=
  let d := (unifiedWorld dep p).speaker r
  let B := dep.devBlockSize (some (dep.device r))
  outputForced (d.out k) (d.asked (k/B)) (firstUse dep p la r T)

def forcedOutputs (T : Time) : ℕ :=
  ∑ k ∈ range (speakerSampleCount dep p r T), (forcedAt dep p la r T k).toNat

include hstar in
private theorem early_none (T : Time) {k : ℕ} (hk : beforeSource dep p la r T k) :
    τ.plays (unifiedWorld dep p) la r k = none := by
  cases hy : τ.plays (unifiedWorld dep p) la r k with
  | none => rfl
  | some y =>
    have h : (↑(0 : ℕ) : ℝ) ≤ y := by
      rw [Nat.cast_zero]
      exact τ.nonneg_of_plays _ _ hy
    exact False.elim (not_lt_of_ge (needed_by dep p la r τ hstar T hy h).2 (of_decide_eq_true hk))

include hstar in
private theorem forced_none (T : Time) (k : ℕ) (hk : forcedAt dep p la r T k) :
    τ.plays (unifiedWorld dep p) la r k = none := by
  let d := (unifiedWorld dep p).speaker r
  let B := dep.devBlockSize (some (dep.device r))
  change (decide (d.out k ≤ d.asked (k/B)) || beforeSource dep p la r T k) = true at hk
  rcases Bool.or_eq_true_iff.mp hk with h | h
  · have hb : k ∈ d.block (k/B) := by
      rw [PlaybackDevice.block,List.mem_range'_1]
      change k/B*B ≤ k ∧ k < k/B*B + ((k/B+1)*B - k/B*B)
      rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
      exact ⟨Nat.div_mul_le_self k B,Nat.lt_div_mul_add (dep.devBlockSize_pos _)⟩
    exact τ.plays_eq_none_of_out_le (unifiedWorld dep p) la hb (of_decide_eq_true h)
  exact early_none dep p la r τ hstar T h

include hstar in
theorem forcedOutputs_le (T : Time) :
    forcedOutputs dep p la r T ≤
      missedBefore (τ.plays (unifiedWorld dep p) la r) (speakerSampleCount dep p r T) := by
  refine sum_le_sum fun k _ => ?_
  cases h : forcedAt dep p la r T k
  · exact Nat.zero_le _
  rw [missedAt_of_none (forced_none dep p la r τ hstar T k h)]
  exact le_rfl

/-- Extra misses forced by the demand for a later lookahead block.
Count only outputs strictly before its first possible use. Subtract
the forced outputs in this same prefix, including overlapping causes. -/
def shortageAt (T : Time) (u : ℝ) (b : ℕ) : ℕ :=
  let n := lookaheadStart (dep.devBlockSize none) la.val b
  if n = 0 ∨ (captured dep p T).card ≤ n then 0 else
    let gate := forcedAt dep p la r T
    let t := usableAt dep p r (handover dep p la n) T
    let k := min (speakerSampleCount dep p r T) (speakerSampleCount dep p r t)
    shortageCount (1-u) n k (adjacentMisses gate k) - ∑ i ∈ range k, (gate i).toNat

/-- Different deadlines can witness the same shortage. Keep the largest
additional count, then include the forced outputs of the entire prefix. -/
def supplyMisses (T : Time) (u : ℝ) : ℕ :=
  let bs := dep.devBlockSize none
  let blocks := ((captured dep p T).card + la.val - 1 + bs - 1) / bs
  forcedOutputs dep p la r T + (range blocks).sup (shortageAt dep p la r T u)

include hstar in
private theorem before_usable (T : Time) {n : ℕ} (hn : n ≠ 0) :
    let t := usableAt dep p r (handover dep p la n) T
    let k := min (speakerSampleCount dep p r T) (speakerSampleCount dep p r t)
    maxPlayed (τ.plays (unifiedWorld dep p) la r) k < n := by
  intro t k
  refine before_position _ (Nat.pos_of_ne_zero hn) k ?_
  intro i hi y hy
  exact lt_of_not_ge fun h => Nat.find_min (exists_out_ge dep p r t)
    (hi.trans_le (min_le_right ..)) (needed_by dep p la r τ hstar T hy h).2

include hstar in
theorem supplyMisses_le (T : Time) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    supplyMisses dep p la r T u ≤
      missedBefore (τ.plays (unifiedWorld dep p) la r) (speakerSampleCount dep p r T) := by
  let f := τ.plays (unifiedWorld dep p) la r
  let K := speakerSampleCount dep p r T
  let gate := forcedAt dep p la r T
  have hg : ∀ i, gate i → f i = none := forced_none dep p la r τ hstar T
  have base := forcedOutputs_le dep p la r τ hstar T
  unfold supplyMisses
  refine le_trans (Nat.add_le_add_left ?_ _) (Nat.add_sub_of_le base).le
  refine Finset.sup_le fun b _ => ?_
  let n := lookaheadStart (dep.devBlockSize none) la.val b
  let t := usableAt dep p r (handover dep p la n) T
  let k := min K (speakerSampleCount dep p r t)
  unfold shortageAt
  dsimp only
  split
  · exact Nat.zero_le _
  next hn =>
    have ht : maxPlayed f k < n := before_usable dep p la r τ hstar T (not_or.mp hn).1
    have h := shortageCount_le f (sub_nonneg.mpr hu'.le)
      (fun _ _ hy => τ.nonneg_of_plays _ _ hy) (fun j x y hx hy hxy hxy' => by
        have he := (abs_le.mp (hs r j x y hx hy hxy hxy')).1
        linarith only [he]) (sub_le_self _ hu) gate hg ht
    exact (Nat.sub_le_sub_right h _).trans (missed_surplus_mono f gate hg (min_le_left K _))

include hstar in
private theorem early_before_crossings (T : Time) (k : ℕ) (hk : beforeSource dep p la r T k) :
    let f := τ.plays (unifiedWorld dep p) la r
    f k = none ∧ ∀ n ∈ crossings dep p la r τ T, ⌊maxPlayed f k⌋₊ < n := by
  intro f
  have he (j : ℕ) (hj : j ≤ k) : f j = none := by
    apply early_none dep p la r τ hstar T
    exact decide_eq_true ((((unifiedWorld dep p).speaker r).out_strictMono.monotone hj).trans_lt
      (of_decide_eq_true hk))
  have hm (j : ℕ) (hj : j ≤ k) : maxPlayed f j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [maxPlayed_succ_none (he j (Nat.le_of_succ_le hj)),ih (Nat.le_of_succ_le hj)]
  refine ⟨he k le_rfl,fun n hn => ?_⟩
  obtain ⟨j,_,_,_,hlo,_⟩ := exists_of_mem_newFrames _ _ _ hn
  rw [hm k le_rfl, Nat.floor_zero]
  exact Nat.cast_pos.mp ((maxPlayed_nonneg f (j+1)).trans_lt hlo)

omit pop in
/-- No assumptions on which frames were selected, or on correlation
between selection, delay and the target. The same argument covers one
speaker or the intersection of all speakers' first crossings. -/
private theorem capped_sum {A B : Finset ℕ} {price : ℕ → ℝ} {z unitLoss cost gap : ℝ} {missed forced : ℝ}
    (hf : forced ≤ missed) (hc0 : 0 ≤ cost)
    (hsub : A ⊆ B) (hz : 0 ≤ z) (hc : z * unitLoss ≤ cost)
    (hmiss : (↑(B \ A).card : ℝ) ≤ gap + unitLoss * missed) :
    cost * forced + max 0 ((∑ n ∈ B, min z (price n)) -
      z * (gap + unitLoss * forced)) ≤
      (∑ n ∈ A, max 0 (price n)) + cost * missed := by
  have h := mul_le_mul_of_nonneg_left hmiss hz
  have hu : (∑ n ∈ B \ A, min z (price n)) ≤ (↑(B \ A).card : ℝ) * z := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := B \ A) (fun n _ => min_le_left z (price n))
  have ha : (∑ n ∈ A, min z (price n)) ≤ ∑ n ∈ A, max 0 (price n) :=
    sum_le_sum fun n _ => le_trans (min_le_right _ _) (le_max_right ..)
  rw [← sum_sdiff hsub]
  rw [add_max,add_zero]
  refine max_le (le_trans (mul_le_mul_of_nonneg_left hf hc0)
    (le_add_of_nonneg_left (sum_nonneg fun _ _ => le_max_left ..))) ?_
  linarith only [ha,hu,h,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hf)]

omit pop in
private theorem capped_recovery {A B : Finset ℕ} {price : ℕ → ℝ}
    {z unitLoss cost gap : ℝ} {missed forced : ℝ}
    (hf : forced ≤ missed) (hc0 : 0 ≤ cost) (hsub : A ⊆ B)
    (hz : 0 ≤ z) (hc : z * unitLoss ≤ cost)
    (hmiss : (↑(B \ A).card : ℝ) ≤ gap + unitLoss * missed)
    (past : RecoveryPlan) (hprev : ∀ n ∈ A, Ico (past.prior n) n ⊆ B) :
    cost * forced - (∑ n ∈ B, past.load B n) +
        max 0 ((∑ n ∈ B, min z (price n + past.load B n)) - z * (gap + unitLoss * forced)) ≤
      (∑ n ∈ A, max 0 (price n - past.charge A n)) + cost * missed := by
  have h := capped_sum (price := fun n => price n + past.load B n) hf hc0 hsub hz hc hmiss
  linarith only [h,past.sum_price_le hsub hprev price]

end Counting

variable (c : Weights) (T : Time)

omit pop in
/-- The cheaper payment per unit of lost progress works for every
mixture of replays, silences and breaks, including zero cost weights. -/
theorem restartPrice_le {s d : ℝ} {m b : ℕ} (hs : 0 < s) (hd : d ≤ m + s * b) :
    ENNReal.ofReal (restartPrice (c.missed : ℝ) c.discontinuities s d) ≤
      (c.missed : ℝ≥0∞) * m + (c.discontinuities : ℝ≥0∞) * b := by
  let z := min (c.missed : ℝ) (c.discontinuities / s)
  have hz : 0 ≤ z := le_min c.missed.coe_nonneg (div_nonneg c.discontinuities.coe_nonneg hs.le)
  have hb : z * s ≤ c.discontinuities := (le_div_iff₀ hs).mp (min_le_right ..)
  have hp : z * d ≤ (c.missed : ℝ) * m + (c.discontinuities : ℝ) * b := by
    refine (mul_le_mul_of_nonneg_left hd hz).trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  refine (ENNReal.ofReal_le_ofReal hp).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_mul c.discontinuities.coe_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- Unpaid progress at one deadline, after removing the forced outputs
that have already occurred. Later missed callbacks cannot pay for it. -/
def deficitAt (u : ℝ) (b : ℕ) : ℝ :=
  let n := lookaheadStart (dep.devBlockSize none) la.val b
  if n = 0 ∨ (captured dep p T).card ≤ n then 0 else
    let t := usableAt dep p r (handover dep p la n) T
    let k := min (speakerSampleCount dep p r T) (speakerSampleCount dep p r t)
    let forced := ∑ i ∈ range k, (forcedAt dep p la r T i).toNat
    restartDeficit (1-u) n k forced

/-- Include b=0, with zero deficit, even when there are no blocks. -/
def peakDeficit (u : ℝ) : ℝ :=
  let bs := dep.devBlockSize none
  let blocks := ((captured dep p T).card + la.val - 1 + bs - 1) / bs
  (insert 0 (range blocks)).sup' (insert_nonempty ..) (deficitAt dep p la r T u)

include hstar in
theorem peakDeficit_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    let f := τ.plays (unifiedWorld dep p) la r
    let K := speakerSampleCount dep p r T
    peakDeficit dep p la r T u ≤
      ((missedBefore f K - forcedOutputs dep p la r T : ℕ) : ℝ) + (1-u) * breaksBefore f K := by
  intro f K
  refine Finset.sup'_le (insert_nonempty ..) (deficitAt dep p la r T u) fun b _ => ?_
  unfold deficitAt
  dsimp only
  split
  · exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (sub_nonneg.mpr hu'.le) (Nat.cast_nonneg _))
  next hn =>
    have ht := before_usable dep p la r τ hstar T (not_or.mp hn).1
    refine restartDeficit_le f (sub_nonneg.mpr hu'.le) (fun _ _ hy => τ.nonneg_of_plays _ _ hy)
      ?_ (sub_le_self _ hu) (forcedAt dep p la r T) (forced_none dep p la r τ hstar T)
      (min_le_left K _) ht
    intro j x y hx hy hxy hxy'
    have h := (abs_le.mp (hs r j x y hx hy hxy hxy')).1
    linarith only [h]

/-- Forced misses over the whole horizon plus the peak shortfall at
one source deadline. This alternative uses no crossing prices. -/
def restartFloor (u : ℝ) : ℝ≥0∞ :=
  (c.missed : ℝ≥0∞) * forcedOutputs dep p la r T +
    ENNReal.ofReal (restartPrice (c.missed : ℝ) c.discontinuities (1-u) (peakDeficit dep p la r T u))

/-- In units of one miss, pay for the maximum extra miss count before
using the break price on the remaining deficit. This same count is
charged for omitted crossings and interruptions of earlier playback. -/
def pricedSupply (u : ℝ) : ℝ :=
  let a := forcedOutputs dep p la r T
  pricedShortage (breakFraction (1-u) c.missed c.discontinuities) a
    (supplyMisses dep p la r T u - a) (peakDeficit dep p la r T u)

private theorem pricedSupply_ge {u : ℝ} (hu : u < 1) :
    (supplyMisses dep p la r T u : ℝ) ≤ pricedSupply dep p la r c T u := by
  have h : forcedOutputs dep p la r T ≤ supplyMisses dep p la r T u := Nat.le_add_right _ _
  unfold pricedSupply pricedShortage
  dsimp only
  rw [Nat.add_sub_of_le h]
  exact le_add_of_nonneg_right (mul_nonneg (fraction_bounds c (sub_pos.mpr hu)).1 (le_max_left ..))

theorem early_le_pricedSupply {u : ℝ} (hu : u < 1) :
    (earlyOutputs dep p la r T : ℝ) ≤ pricedSupply dep p la r c T u := by
  have h : earlyOutputs dep p la r T ≤ forcedOutputs dep p la r T := by
    refine sum_le_sum fun k _ => ?_
    unfold forcedAt outputForced
    change (beforeSource dep p la r T k).toNat ≤ (_ || beforeSource dep p la r T k).toNat
    cases beforeSource dep p la r T k <;> simp
  exact (Nat.cast_le.mpr (h.trans (show forcedOutputs dep p la r T ≤
    supplyMisses dep p la r T u from Nat.le_add_right ..))).trans (pricedSupply_ge dep p la r c T hu)

include hstar in
theorem pricedSupply_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    pricedSupply dep p la r c T u ≤ interruptionUnits (τ.plays (unifiedWorld dep p) la r)
      (breakCredit c (1-u)) (speakerSampleCount dep p r T) := by
  apply pricedShortage_le _ c (sub_pos.mpr hu') _ (peakDeficit_le dep p la r τ hstar T hu hu' hs)
  rw [Nat.add_sub_of_le (show forcedOutputs dep p la r T ≤ supplyMisses dep p la r T u
    from Nat.le_add_right _ _)]
  exact supplyMisses_le dep p la r τ hstar T hu hu' hs

include hstar in
/-- Retain the signed source and output counts. A break contributes
to the interruption units exactly where its cost is billed. -/
private theorem uncovered_units {u : ℝ} (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u)
    (hsub : crossings dep p la r τ T ⊆ captured dep p T) :
    let K := speakerSampleCount dep p r T
    (↑((captured dep p T) \ crossings dep p la r τ T).card : ℝ) ≤
      crossingUnitGap (1-u) (holeLoss c u) (captured dep p T).card K
        (adjacentMisses (forcedAt dep p la r T) K) +
        holeLoss c u * interruptionUnits (τ.plays (unifiedWorld dep p) la r)
          (breakCredit c (1-u)) K := by
  intro K
  let f := τ.plays (unifiedWorld dep p) la r
  let A := adjacentMisses (forcedAt dep p la r T) K
  let L := holeLoss c u
  let units := interruptionUnits f (breakCredit c (1-u)) K
  have h : (1-u) * ((K : ℝ)-1) + (L-(1-u))*A ≤
      ((crossings dep p la r τ T).card : ℝ) + L * units + 1 :=
    first_crossing_count_units f (sub_nonneg.mpr hu'.le)
      (fun _ _ h => τ.nonneg_of_plays _ _ h) (fun j x y hx hy hxy hxy' => by
        have he := (abs_le.mp (hs r j x y hx hy hxy hxy')).1
        linarith only [he]) _ (forced_none dep p la r τ hstar T) (credit_bounds c (sub_pos.mpr hu')) K
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  change _ ≤ ((captured dep p T).card - (1-u) * ((K : ℝ)-1) + 1 - (L-(1-u))*A) + L*units
  linarith only [h]

omit [DecidableEq H] pop in
private theorem unit_cost (f : ℕ → Option ℝ) (K : ℕ) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (c.missed * interruptionUnits f (breakCredit c s) K) ≤
      (c.missed : ℝ≥0∞) * missedBefore f K + (c.discontinuities : ℝ≥0∞) * breaksBefore f K := by
  have h : (c.missed : ℝ) * interruptionUnits f (breakCredit c s) K ≤
      (c.missed : ℝ) * missedBefore f K + (c.discontinuities : ℝ) * breaksBefore f K := by
    unfold interruptionUnits
    rw [mul_add,← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (credit_price_le c hs) (Nat.cast_nonneg _))
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_mul c.discontinuities.coe_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

include hstar in
theorem restartFloor_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    let f := τ.plays (unifiedWorld dep p) la r
    let K := speakerSampleCount dep p r T
    restartFloor dep p la r c T u ≤
      (c.missed : ℝ≥0∞) * missedBefore f K + (c.discontinuities : ℝ≥0∞) * breaksBefore f K := by
  intro f K
  let a := forcedOutputs dep p la r T
  have ha : a ≤ missedBefore f K := forcedOutputs_le dep p la r τ hstar T
  have he : (missedBefore f K : ℝ≥0∞) = (a : ℝ≥0∞) + ((missedBefore f K - a : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_add,Nat.add_sub_of_le ha]
  rw [he, mul_add, add_assoc]
  exact add_le_add le_rfl (restartPrice_le c (sub_pos.mpr hu')
    (peakDeficit_le dep p la r τ hstar T hu hu' hs))

def framePrice (n : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  arrivalPrice (c.latency : ℝ) c.tracking (w.target n) (delay dep p la r T n) *
    (w.source.capture (n+1) - w.source.capture n)

/-- Choose the cap after observing prices, without knowing which
crossings the competing policy will omit. The minimum miss payment
is fixed and the deficit includes the crossings it can hide. -/
def cappedFloor (B : Finset ℕ) (price : ℕ → ℝ) (unitLoss cost fixed deficit : ℝ) : ℝ≥0∞ :=
  ⨆ z : {z : ℝ // 0 ≤ z ∧ z * unitLoss ≤ cost},
    ENNReal.ofReal (fixed + max 0 ((∑ n ∈ B, min z.val (price n)) - z.val * deficit))

omit [DecidableEq H] pop in
private theorem adjacentMisses_le (gate : ℕ → Bool) (K : ℕ) :
    adjacentMisses gate K ≤ ∑ i ∈ range K, (gate i).toNat := by
  induction K with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sum_range_succ]
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [adjacentMisses]
      refine Nat.add_le_add ih ?_
      split
      next h =>
        rw [(Bool.and_eq_true _ _ |>.mp h).2, Bool.toNat_true]
      exact Nat.zero_le _

/-- For any set of speakers, including a singleton or all speakers, the
old cap remains affordable and the debit for the same offers decreases.
No properties of the controller's playback enter the comparison. -/
theorem cappedFloor_break_credit {u : ℝ} (hu : u < 1) (I : Finset (Fin R))
    (price : ℕ → ℝ) (cost fixed : ℝ) :
    let B := captured dep p T
    let K := fun i => speakerSampleCount dep p i T
    let adj := fun i => adjacentMisses (forcedAt dep p la i T) (K i)
    let units := ∑ i ∈ I, pricedSupply dep p la i c T u
    let old := ∑ i ∈ I, crossingGap (1-u) B.card (K i) (adj i)
    let next := ∑ i ∈ I, crossingUnitGap (1-u) (holeLoss c u) B.card (K i) (adj i)
    cappedFloor B price (crossingLoss (1-u)) cost fixed (old + crossingLoss (1-u) * units) ≤
      cappedFloor B price (holeLoss c u) cost fixed (next + holeLoss c u * units) := by
  intro B K adj units old next
  have hl : holeLoss c u ≤ crossingLoss (1-u) :=
    (crossingUnitLoss_bounds (sub_nonneg.mpr hu.le) (credit_bounds c (sub_pos.mpr hu))).2.2.2
  have hd : next + holeLoss c u * units ≤ old + crossingLoss (1-u) * units := by
    unfold next old units
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h : (adj i : ℝ) ≤ pricedSupply dep p la i c T u :=
      (Nat.cast_le.mpr ((adjacentMisses_le _ _).trans (show forcedOutputs dep p la i T ≤
        supplyMisses dep p la i T u from Nat.le_add_right ..))).trans (pricedSupply_ge dep p la i c T hu)
    obtain ⟨eq,hp⟩ := crossingUnitGap_saving c hu B.card (K i) _ _ h
    exact (le_add_of_nonneg_right hp).trans_eq eq.symm
  unfold cappedFloor
  refine iSup_le fun z => le_iSup_of_le
    ⟨z.val,z.property.1,(mul_le_mul_of_nonneg_left hl z.property.1).trans z.property.2⟩ ?_
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (max_le_max le_rfl
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hd z.property.1))))

omit pop in
/-- Increasing the guaranteed number of misses also increases the
allowance for omitted crossings. At any admissible price cap the
allowance grows no faster than the payment, even with a fixed debit. -/
theorem cappedFloor_mono_misses (B : Finset ℕ) (price : ℕ → ℝ) (unitLoss gap credit : ℝ)
    {cost a b : ℝ} (hc : 0 ≤ cost) (hab : a ≤ b) :
    cappedFloor B price unitLoss cost (cost*a + credit) (gap + unitLoss * a) ≤
      cappedFloor B price unitLoss cost (cost*b + credit) (gap + unitLoss * b) := by
  unfold cappedFloor
  refine iSup_mono fun z => ENNReal.ofReal_le_ofReal ?_
  rw [add_max, add_max, add_zero, add_zero]
  refine max_le_max (add_le_add (mul_le_mul_of_nonneg_left hab hc) le_rfl) ?_
  linarith only [mul_nonneg (sub_nonneg.mpr z.property.2) (sub_nonneg.mpr hab)]

omit pop in
/-- A finite certificate for the supremum used by both arrival charges.
At a tie, count prices strictly above the cap for its right derivative
and prices at least the cap for its left derivative. The evaluator
checks these ranks over all frames. -/
theorem cappedFloor_eq_of_rank (B : Finset ℕ) (price : ℕ → ℝ) (fixed : ℝ)
    {unitLoss cost deficit z : ℝ} (hs : 0 < unitLoss) (hz : 0 ≤ z) (hc : z * unitLoss ≤ cost)
    (hr : z = cost / unitLoss ∨ ((B.filter fun n => z < price n).card : ℝ) ≤ deficit)
    (hl : z = 0 ∨ deficit ≤ ((B.filter fun n => z ≤ price n).card : ℝ)) :
    cappedFloor B price unitLoss cost fixed deficit =
      ENNReal.ofReal (fixed + max 0 ((∑ n ∈ B, min z (price n)) - z * deficit)) := by
  apply le_antisymm
  · refine iSup_le fun x => ENNReal.ofReal_le_ofReal (add_le_add le_rfl (max_le_max le_rfl ?_))
    rcases lt_trichotomy z x.val with h | h | h
    · have hr' := hr.resolve_left fun he => by
        exact (not_le.mpr h) (he ▸ (le_div_iff₀ hs).mpr x.property.2)
      have hg : (∑ n ∈ B, min x.val (price n)) - (∑ n ∈ B, min z (price n)) ≤
          deficit * (x.val-z) := by
        rw [← sum_sub_distrib]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr h.le))
        rw [← nsmul_eq_mul, ← sum_const, sum_filter]
        refine sum_le_sum fun n _ => ?_
        split
        next hzn =>
          rw [min_eq_left hzn.le]
          exact sub_le_sub (min_le_left ..) le_rfl
        next hzn =>
          rw [min_eq_right (le_of_not_gt hzn)]
          exact sub_nonpos.mpr (min_le_right ..)
      linarith only [hg]
    · rw [h]
    · have hl' := hl.resolve_left fun he => (not_le.mpr h) (he ▸ x.property.1)
      have hg : deficit * (z-x.val) ≤
          (∑ n ∈ B, min z (price n)) - (∑ n ∈ B, min x.val (price n)) := by
        rw [← sum_sub_distrib]
        refine le_trans (mul_le_mul_of_nonneg_right hl' (sub_nonneg.mpr h.le)) ?_
        rw [← nsmul_eq_mul, ← sum_const, sum_filter]
        refine sum_le_sum fun n _ => ?_
        split
        next hzn =>
          rw [min_eq_left hzn,min_eq_left (h.le.trans hzn)]
        exact sub_nonneg.mpr (min_le_min_right _ h.le)
      linarith only [hg]
  · exact le_iSup (fun x : {x : ℝ // 0 ≤ x ∧ x * unitLoss ≤ cost} =>
      ENNReal.ofReal (fixed + max 0 ((∑ n ∈ B, min x.val (price n)) - x.val * deficit)))
      ⟨z,hz,hc⟩

/-- The cap is selected separately per speaker and prefix. The
subtraction pays for initial offsets, fractional progress and speed. -/
def speakerFloor (u : ℝ) : ℝ≥0∞ :=
  let B := captured dep p T
  let K := speakerSampleCount dep p r T
  let forced := pricedSupply dep p la r c T u
  let deficit := crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
        holeLoss c u * forced
  cappedFloor B (framePrice dep p la r c T) (holeLoss c u) c.missed (c.missed * forced) deficit

def priceAtDeadline (u : ℝ) (n span : ℕ) (slope : ℝ) : ℝ :=
  let w := unifiedWorld dep p
  let P := Real.exp maxClockLogRate / dep.rate
  let dt := w.source.capture (n+1) - w.source.capture n
  let m := n + span
  let t := usableAt dep p r (handover dep p la m) T
  let d := clockAdvanceDelay P (1-u) t ((m : ℝ)-n) (w.source.capture n)
    (w.speaker r).out (speakerSampleCount dep p r t)
  max (framePrice dep p la r c T n)
    (advancePrice (c.latency*dt) (c.tracking*dt) (w.target n) d slope)

/-- A uniform price per interruption over a window of W frames. -/
def advanceFramePrice (u : ℝ) (W : ℕ+) (v : ℝ) (ref : ℕ → Fin (W.val+1)) (n : ℕ) : ℝ :=
  priceAtDeadline dep p la r c T u n (ref n).val
    (advanceSlope (Real.exp maxClockLogRate / dep.rate) (1-u) W.val v
      (interruptionLoss (1-u) (breakCredit c (1-u))))

/-- The interval [n,n+span) is charged only its own share of
an interruption. The base price can always be used for free. -/
def intervalFramePrice (u : ℝ) {v : ℝ} (plan : AdvancePlan v) (n : ℕ) : ℝ :=
  priceAtDeadline dep p la r c T u n (plan.span n)
    (advanceSlope (Real.exp maxClockLogRate / dep.rate) (1-u) 1 (plan.share n)
      (interruptionLoss (1-u) (breakCredit c (1-u))))

/-- Price a later frame using the earliest feasible request at a previous
frame. A hole in the stretch may save one fastest-frame period. -/
def recoveryPrice (u : ℝ) (plan : RecoveryPlan) (n : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let short := Real.exp (-maxClockLogRate) / dep.rate
  let dt := w.source.capture (n+1) - w.source.capture n
  let m := plan.prior n
  let t := usableAt dep p r (handover dep p la m) T
  let d := recoveryDelay short (Real.exp maxClockLogRate / dep.rate) (1+u) t
    ((n : ℝ)-m) (w.source.capture n)
  advancePrice (c.latency*dt) (c.tracking*dt) (w.target n) d
    (recoverySlope short (1+u) (plan.share n))

/-- Allocate v out of each missed output to earlier crossings and use
the remainder for omitted crossings and unavoidable misses.
The two uses of the missed price must fit together on each path. -/
def advanceFloor (u : ℝ) : ℝ≥0∞ :=
  let B := captured dep p T
  let K := speakerSampleCount dep p r T
  let forced := pricedSupply dep p la r c T u
  let deficit := crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
        holeLoss c u * forced
  ⨆ (v : Set.Icc (0 : ℝ) c.missed) (plan : AdvancePlan v.val),
    cappedFloor B (intervalFramePrice dep p la r c T u plan)
      (holeLoss c u) (c.missed-v.val) (forcedPrice c.missed v.val forced (earlyOutputs dep p la r T)) deficit

omit pop in
/-- A budget grid point is a lower bound only after reserving the
price of every omitted crossing. The interval load test then lets us
keep the full price of each selected frame. -/
private theorem ranked_le_capped {unitLoss cost forced early deficit z v b : ℝ}
    (B : Finset ℕ) (plan : AdvancePlan b) (base offer selected : ℕ → ℝ)
    (hz : 0 ≤ z) (hv : v ≤ advanceBudgetAfterHoles unitLoss cost z)
    (hbase : ∀ n, base n ≤ selected n)
    (hsel : ∀ n, plan.load n ≤ v → offer n ≤ selected n) :
    ENNReal.ofReal (cappedAdvanceValue cost forced early deficit z v
      (plan.receipts B base offer z v)) ≤
    cappedFloor B selected unitLoss (cost-v) (forcedPrice cost v forced early) deficit := by
  have hcap : z * unitLoss ≤ cost-v := by
    change v ≤ cost-z * unitLoss at hv
    exact le_sub_comm.mp hv
  refine le_iSup_of_le (⟨z,hz,hcap⟩ : {x : ℝ // 0 ≤ x ∧ x * unitLoss ≤ cost-v}) ?_
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl (max_le_max le_rfl
    (sub_le_sub (sum_le_sum fun n _ => min_le_min_left _ ?_) le_rfl)))
  split
  · exact max_le (hbase n) (hsel n (by assumption))
  · exact hbase n

omit pop in
private theorem budget_le_cost {unitLoss z v cost : ℝ} (hs : 0 ≤ unitLoss) (hz : 0 ≤ z)
    (hv : v ≤ advanceBudgetAfterHoles unitLoss cost z) : v ≤ cost := by
  change v ≤ cost - z * unitLoss at hv
  exact hv.trans (sub_le_self _ (by positivity))

/-- Every prefix of the reverse scan is feasible at its own charge.
The aggregate frame revenue here is exactly the capped base plus
the positive increments credited at or below that budget. -/
theorem ranked_le_advanceFloor {u : ℝ} (hu : u < 1) {z v b : ℝ}
    (plan : AdvancePlan b) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hv' : v ≤ advanceBudgetAfterHoles (holeLoss c u) c.missed z) :
    let B := captured dep p T
    let K := speakerSampleCount dep p r T
    let forced := pricedSupply dep p la r c T u
    let deficit := crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
        holeLoss c u * forced
    ENNReal.ofReal (cappedAdvanceValue c.missed forced (earlyOutputs dep p la r T) deficit z v
      (plan.receipts B (framePrice dep p la r c T)
        (intervalFramePrice dep p la r c T u plan) z v)) ≤ advanceFloor dep p la r c T u := by
  intro B K forced deficit
  unfold advanceFloor
  let cut : Set.Icc (0 : ℝ) c.missed :=
    ⟨v, hv, budget_le_cost (holeLoss_pos c hu).le hz hv'⟩
  refine le_iSup_of_le cut (le_iSup_of_le (plan.atBudget hv) ?_)
  refine ranked_le_capped _ _ _ _ _ hz hv' (fun _ => le_max_left ..) ?_
  intro n hn
  simp only [cut, intervalFramePrice, AdvancePlan.atBudget, ite_eq_left hn, le_refl]

/-- Each frame can use either a previous or a future constraint. Before
applying the cap, add the shares for later frames that would be affected
by a hole here. Subtract all shares once outside the capped sum. -/
def recoveryFloor (u : ℝ) : ℝ≥0∞ :=
  let B := captured dep p T
  let K := speakerSampleCount dep p r T
  let forced := pricedSupply dep p la r c T u
  let deficit := crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
        holeLoss c u * forced
  ⨆ (v : Set.Icc (0 : ℝ) c.missed) (plan : AdvancePlan v.val) (past : RecoveryPlan),
    cappedFloor B (fun n => max (intervalFramePrice dep p la r c T u plan n)
        (recoveryPrice dep p la r c T u past n) + past.load B n)
      (holeLoss c u) (c.missed-v.val)
      (forcedPrice (c.missed : ℝ) v.val forced (earlyOutputs dep p la r T) - ∑ n ∈ B, past.load B n)
      deficit

/-- The floor never decreases. A plan can assign zero to every recovery interval. -/
theorem advanceFloor_le_recoveryFloor (u : ℝ) :
    advanceFloor dep p la r c T u ≤ recoveryFloor dep p la r c T u := by
  let past : RecoveryPlan := ⟨id, fun _ => le_rfl, fun _ => 0, fun _ => le_rfl⟩
  have hzero (B : Finset ℕ) (k : ℕ) : past.load B k = 0 := by
    simp [RecoveryPlan.load, past]
  unfold advanceFloor recoveryFloor
  refine iSup_mono fun v => iSup_mono fun plan => le_iSup_of_le past ?_
  simp only [hzero, sum_const_zero, sub_zero, add_zero]
  unfold cappedFloor
  exact iSup_mono fun _ => ENNReal.ofReal_le_ofReal (add_le_add le_rfl (max_le_max le_rfl
    (sub_le_sub (sum_le_sum fun _ _ => min_le_min le_rfl (le_max_left ..)) le_rfl)))

/-- The previous fixed-window price is feasible path by path, at
every horizon, weight vector, budget and choice of references. -/
theorem uniform_le_advanceFloor (u : ℝ) (hu : u < 1) (W : ℕ+) (v : Set.Icc (0 : ℝ) c.missed)
    (ref : ℕ → Fin (W.val+1)) :
    let B := captured dep p T
    let K := speakerSampleCount dep p r T
    let forced := (forcedOutputs dep p la r T : ℝ)
    let deficit := crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K) +
        holeLoss c u * forced
    cappedFloor B (advanceFramePrice dep p la r c T u W v.val ref)
      (holeLoss c u) (c.missed-v.val) (forcedPrice c.missed v.val forced (earlyOutputs dep p la r T)) deficit ≤ advanceFloor dep p la r c T u := by
  have eq (P s loss : ℝ) : advanceSlope P s 1 (v.val/W.val) loss = advanceSlope P s W.val v.val loss := by
    change v.val/W.val*s/(loss*P*1) = v.val*s/(loss*P*W.val)
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have he : advanceFramePrice dep p la r c T u W v.val ref =
      intervalFramePrice dep p la r c T u (AdvancePlan.uniform v.property.1 W ref) := by
    funext n
    simp only [advanceFramePrice,intervalFramePrice,AdvancePlan.uniform,eq]
  intro B K forced deficit
  rw [he]
  refine le_iSup_of_le v (le_iSup_of_le (AdvancePlan.uniform v.property.1 W ref) ?_)
  exact cappedFloor_mono_misses B _
    (holeLoss c u) (crossingUnitGap (1-u) (holeLoss c u) B.card K (adjacentMisses (forcedAt dep p la r T) K))
    (v.val * earlyOutputs dep p la r T) (sub_nonneg.mpr v.property.2)
    ((Nat.cast_le.mpr (show forcedOutputs dep p la r T ≤ supplyMisses dep p la r T u from
      Nat.le_add_right _ _)).trans (pricedSupply_ge dep p la r c T hu))

include hstar in
private theorem speakerFloor_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u)
    (hsub : crossings dep p la r τ T ⊆ captured dep p T) :
    speakerFloor dep p la r c T u ≤
      (∑ n ∈ crossings dep p la r τ T, ENNReal.ofReal (framePrice dep p la r c T n)) +
      ((c.missed : ℝ≥0∞) * missedBefore (τ.plays (unifiedWorld dep p) la r) (speakerSampleCount dep p r T) +
       (c.discontinuities : ℝ≥0∞) * breaksBefore (τ.plays (unifiedWorld dep p) la r) (speakerSampleCount dep p r T)) := by
  refine iSup_le fun z => ?_
  have h := capped_sum (price := framePrice dep p la r c T)
    (pricedSupply_le dep p la r τ hstar c T hu hu' hs) c.missed.coe_nonneg hsub z.property.1 z.property.2
    (uncovered_units dep p la r τ hstar c T hu' hs hsub)
  refine le_trans ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le) ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left ..)]
  simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_le,max_eq_right]
  exact add_le_add le_rfl (unit_cost c _ _ (sub_pos.mpr hu'))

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

include hstar in
private theorem recovery_crossing_price {u : ℝ} (hu : 0 ≤ u)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) (plan : RecoveryPlan)
    {n : ℕ} (hn : n ∈ crossings dep p la r τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    ENNReal.ofReal (recoveryPrice dep p la r c T u plan n -
        plan.charge (crossings dep p la r τ T) n) ≤
      ((c.latency : ℝ≥0∞) * w.latencyAt f r n + (c.tracking : ℝ≥0∞) * w.trackingAt f r n) *
        duration w n := by
  intro w f
  let P := Real.exp (-maxClockLogRate) / dep.rate
  let M := (recoveryHoles (crossings dep p la r τ T) (plan.prior n) n : ℝ)
  have hP : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  have hs' : 0 < 1+u := by positivity
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hL : 0 ≤ recoverySlope P (1+u) (plan.share n) :=
    div_nonneg (mul_nonneg (plan.nonneg n) hs'.le) hP.le
  have hcharge : recoverySlope P (1+u) (plan.share n) * (P * (M / (1+u))) = plan.share n * M := by
    change plan.share n * (1+u) / P * (P * (M / (1+u))) = _
    field_simp
  obtain ⟨l,hl,hd⟩ := recovery_delay_le dep p la r τ hstar hu hs hn (plan.le_frame n)
  have he : 0 ≤ P * (M / (1+u)) := by positivity
  have ht := sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  have h := advancePrice_le (t := w.target n) (mul_nonneg c.latency.coe_nonneg ht)
    (mul_nonneg c.tracking.coe_nonneg ht) hL he hd
  rw [hcharge,mul_right_comm (c.latency : ℝ),mul_right_comm (c.tracking : ℝ),← add_mul] at h
  refine le_trans (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr h)) ?_
  change w.latency f r n = some l at hl
  simp only [World.latencyAt,World.trackingAt,hl]
  rw [ENNReal.ofReal_mul' ht, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_right zero_le]
  exact le_rfl

include hstar in
private theorem advance_crossing_price {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) {v : ℝ} (plan : AdvancePlan v)
    {n : ℕ} (hn : n ∈ crossings dep p la r τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    let M := nearbyUnits (f r) (breakCredit c (1-u)) (speakerSampleCount dep p r T) (plan.span n) n
    ENNReal.ofReal (intervalFramePrice dep p la r c T u plan n) ≤
      ((c.latency : ℝ≥0∞) * w.latencyAt f r n + (c.tracking : ℝ≥0∞) * w.trackingAt f r n) *
        duration w n + ENNReal.ofReal (plan.share n * M) := by
  intro w f M
  unfold intervalFramePrice priceAtDeadline
  rw [ENNReal.ofReal_max]
  refine max_le ((crossing_price dep p la r τ hstar c T hn).trans (le_add_right le_rfl)) ?_
  let P := Real.exp maxClockLogRate / dep.rate
  have hP : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  have hp := sub_pos.mpr hu'
  obtain ⟨l,hl,hd⟩ := advance_delay_le dep p la r τ hstar c hu hu' hs hn
    (Nat.le_add_right n (plan.span n)) le_rfl
  have hloss := interruptionLoss_pos hp.le (credit_bounds c hp).1
  have hM : 0 ≤ M := nearbyUnits_nonneg _ (credit_bounds c hp).1 _ _ _
  obtain ⟨hL,hcharge⟩ := slope_charge hP hp hloss (plan.nonneg n) M
  have he : 0 ≤ P * (interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u)) := by positivity
  have ht := sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  have h := advancePrice_le (t := w.target n) (mul_nonneg c.latency.coe_nonneg ht)
    (mul_nonneg c.tracking.coe_nonneg ht) hL he hd
  rw [hcharge,mul_right_comm (c.latency : ℝ),mul_right_comm (c.tracking : ℝ),← add_mul] at h
  refine le_trans (ENNReal.ofReal_le_ofReal h) ?_
  change w.latency f r n = some l at hl
  simp only [World.latencyAt,World.trackingAt,hl]
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (plan.nonneg n) hM),
    ENNReal.ofReal_mul' ht,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_right zero_le]
  exact le_rfl

omit [DecidableEq H] pop in
private theorem miss_budget (A : Finset ℕ) (f : ℕ → Option ℝ) (K : ℕ)
    {s v : ℝ} (hs : 0 < s) (plan : AdvancePlan v) (hv : 0 ≤ v) (hvc : v ≤ c.missed)
    (early : ℕ → Bool) (h : ∀ k, early k → f k = none ∧ ∀ n ∈ A, ⌊maxPlayed f k⌋₊ < n) :
    (∑ n ∈ A, ENNReal.ofReal (plan.share n * nearbyUnits f (breakCredit c s) K (plan.span n) n)) +
      ENNReal.ofReal ((c.missed-v) * interruptionUnits f (breakCredit c s) K +
        v * (↑(∑ k ∈ range K, (early k).toNat) : ℝ)) ≤
      (c.missed : ℝ≥0∞) * missedBefore f K + (c.discontinuities : ℝ≥0∞) * breaksBefore f K := by
  have hb := (credit_bounds c hs).1
  have hm := weighted_nearbyUnits f hb plan A K early h
  have he : 0 ≤ c.missed-v := sub_nonneg.mpr hvc
  have hn := (Nat.cast_nonneg (α := ℝ) _).trans (units_ge_misses f hb K)
  have hp (n : ℕ) (_ : n ∈ A) :
      0 ≤ plan.share n * nearbyUnits f (breakCredit c s) K (plan.span n) n :=
    mul_nonneg (plan.nonneg n) (nearbyUnits_nonneg f hb ..)
  rw [← ENNReal.ofReal_sum_of_nonneg hp,
    ← ENNReal.ofReal_add (sum_nonneg hp) (by positivity)]
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith only [hm])) (unit_cost c f K hs)

include hstar in
private theorem recoveryFloor_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u)
    (hsub : crossings dep p la r τ T ⊆ captured dep p T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    recoveryFloor dep p la r c T u ≤
      (∑ n ∈ crossings dep p la r τ T, ((c.latency : ℝ≥0∞) * w.latencyAt f r n +
        (c.tracking : ℝ≥0∞) * w.trackingAt f r n) * duration w n) +
      ((c.missed : ℝ≥0∞) * missedBefore (f r) (speakerSampleCount dep p r T) +
       (c.discontinuities : ℝ≥0∞) * breaksBefore (f r) (speakerSampleCount dep p r T)) := by
  intro w f
  refine iSup_le fun v => iSup_le fun plan => iSup_le fun past => iSup_le fun z => ?_
  have hv : 0 ≤ (c.missed : ℝ) - v.val := sub_nonneg.mpr v.property.2
  have hprev : ∀ n ∈ crossings dep p la r τ T, Ico (past.prior n) n ⊆ captured dep p T := by
    intro n hn m hm
    exact (mem_captured dep p).mpr (((unifiedWorld dep p).source.capture_strictMono
      (mem_Ico.mp hm).2).trans ((mem_captured dep p).mp (hsub hn)))
  have h := capped_recovery (price := fun n => max (intervalFramePrice dep p la r c T u plan n)
    (recoveryPrice dep p la r c T u past n))
    (pricedSupply_le dep p la r τ hstar c T hu hu' hs) hv hsub z.property.1 z.property.2
    (uncovered_units dep p la r τ hstar c T hu' hs hsub) past hprev
  let credit := v.val * earlyOutputs dep p la r T
  have hp : 0 ≤ credit := mul_nonneg v.property.1 (Nat.cast_nonneg _)
  have h' := add_le_add_left h credit
  rw [add_right_comm _ (max _ _) credit, sub_add_eq_add_sub, add_assoc (∑ _ ∈ _, _)] at h'
  refine le_trans ((ENNReal.ofReal_le_ofReal h').trans ENNReal.ofReal_add_le) ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left ..)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right]
  have hpast (n : ℕ) (hn : n ∈ crossings dep p la r τ T) :
      ENNReal.ofReal (max (intervalFramePrice dep p la r c T u plan n)
          (recoveryPrice dep p la r c T u past n) - past.charge (crossings dep p la r τ T) n) ≤
        ((c.latency : ℝ≥0∞) * w.latencyAt f r n + (c.tracking : ℝ≥0∞) * w.trackingAt f r n) *
          duration w n + ENNReal.ofReal (plan.share n *
            nearbyUnits (f r) (breakCredit c (1-u)) (speakerSampleCount dep p r T) (plan.span n) n) := by
    rw [← max_sub_sub_right, ENNReal.ofReal_max]
    refine max_le (le_trans (ENNReal.ofReal_le_ofReal (sub_le_self _ ?_))
      (advance_crossing_price dep p la r τ hstar c T hu hu' hs plan hn)) ?_
    · exact mul_nonneg (past.nonneg n) (Nat.cast_nonneg _)
    · exact (recovery_crossing_price dep p la r τ hstar c T hu hs past hn).trans le_self_add
  refine le_trans (add_le_add (sum_le_sum hpast) le_rfl) ?_
  rw [sum_add_distrib,add_assoc]
  exact add_le_add le_rfl (miss_budget c _ _ _ (sub_pos.mpr hu') plan v.property.1 v.property.2
    (beforeSource dep p la r T) (early_before_crossings dep p la r τ hstar T))

omit [DecidableEq H] pop in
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
    (R : ℝ≥0∞)⁻¹ * ∑ r, ∑ n ∈ crossings dep p la r τ T,
      ((c.latency : ℝ≥0∞) * w.latencyAt f r n + (c.tracking : ℝ≥0∞) * w.trackingAt f r n) * duration w n
      ≤ c.latency * w.accruedFrames (w.latencyCost f) T +
        c.tracking * w.accruedFrames (w.trackingCost f) T := by
  intro w f
  let S := fun r => crossings dep p la r τ T
  have hs (r) (n) (hn : n ∈ S r) : w.source.capture n < T :=
    (mem_captured dep p).mp (crossing_delay dep p la r τ hstar hn).1
  simp only [add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,mul_add]
  rw [mul_left_comm (R : ℝ≥0∞)⁻¹ (c.latency : ℝ≥0∞),
    mul_left_comm (R : ℝ≥0∞)⁻¹ (c.tracking : ℝ≥0∞)]
  exact add_le_add (mul_le_mul_right (frame_sum w T (w.latencyAt f) S hs) _)
    (mul_le_mul_right (frame_sum w T (w.trackingAt f) S hs) _)

private theorem output_count_le (price : ℝ≥0∞) (count : Fin R → ℕ → ℕ) :
    let w := unifiedWorld dep p
    (R : ℝ≥0∞)⁻¹ * ∑ r, price * ((∑ k ∈ range (speakerSampleCount dep p r T), count r k : ℕ) : ℝ≥0∞)
      ≤ price * w.accruedOutputs (fun r k => (count r k : ℝ≥0∞)) T := by
  intro w
  rw [← Finset.mul_sum,mul_left_comm,World.accruedOutputs]
  refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ => ?_) _) _
  rw [Nat.cast_sum]
  refine le_trans ?_ (sum_le_tsum (range (speakerSampleCount dep p r T)))
  refine sum_le_sum fun k hk => ?_
  have h : (w.speaker r).out k < T :=
    lt_of_not_ge (Nat.find_min (exists_out_ge dep p r T) (mem_range.mp hk))
  rw [ite_eq_left h]

private theorem output_cost_le :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ∑ r, ((c.missed : ℝ≥0∞) * missedBefore (f r) (speakerSampleCount dep p r T)
      + (c.discontinuities : ℝ≥0∞) * breaksBefore (f r) (speakerSampleCount dep p r T)) ≤
      c.missed * w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T +
      c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (f r) k : ℝ≥0∞)) T := by
  intro w f
  rw [sum_add_distrib,mul_add]
  exact add_le_add (output_count_le dep p T c.missed (fun r => missedAt (f r)))
    (output_count_le dep p T c.discontinuities (fun r => discontinuityAt (f r)))

/-- The reference is a physical lower bound on one speaker's play
time, chosen separately per frame. There is one incident pair per
other speaker. The factor here is inside the speaker average. -/
def jointFramePrice (j : Fin R) (n : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  ∑ i : Fin R, pairedArrivalPrice (c.latency : ℝ) c.tracking
    ((c.sync : ℝ) * (R : ℝ)⁻¹) (w.target n) (delay dep p la i T n)
    (delay dep p la j T n) * (w.source.capture (n+1) - w.source.capture n)

private def commonCrossings : Finset ℕ :=
  (captured dep p T).filter fun n => ∀ i : Fin R, n ∈ crossings dep p la i τ T

def gapSum (u : ℝ) : ℝ :=
  ∑ i : Fin R, crossingUnitGap (1-u) (holeLoss c u) (captured dep p T).card (speakerSampleCount dep p i T)
    (adjacentMisses (forcedAt dep p la i T) (speakerSampleCount dep p i T))

include hstar in
private theorem joint_uncovered {u : ℝ} (hu' : u < 1) (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    let misses := fun i => interruptionUnits (τ.plays (unifiedWorld dep p) la i)
      (breakCredit c (1-u)) (speakerSampleCount dep p i T)
    (↑((captured dep p T) \ commonCrossings dep p la τ T).card : ℝ) ≤
      gapSum dep p la c T u + holeLoss c u * (∑ i, misses i) := by
  intro misses
  let B := captured dep p T
  let S := fun i => crossings dep p la i τ T
  have hsub : B \ commonCrossings dep p la τ T ⊆ univ.biUnion (fun i => B \ S i) := by
    intro n hn
    obtain ⟨hb,hn'⟩ := mem_sdiff.mp hn
    by_contra h
    apply hn'
    exact mem_filter.mpr ⟨hb, fun i => by
      by_contra hni
      exact h (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hb,hni⟩⟩)⟩
  have hcard : (B \ commonCrossings dep p la τ T).card ≤ ∑ i, (B \ S i).card :=
    (card_le_card hsub).trans card_biUnion_le
  refine (Nat.cast_le.mpr hcard).trans ?_
  simp only [gapSum, Nat.cast_sum, Finset.mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => uncovered_units dep p la i τ hstar c T hu' hs
    (fun _ hn => (crossing_delay dep p la i τ hstar hn).1)

omit [DecidableEq H] pop in
/-- An incident pair is counted just once in the specification, even if
the reference precedes the other endpoint in the speaker order. -/
private theorem incident_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (n : ℕ) (j : Fin R) :
    (∑ i, w.pairCost f i j n) ≤
      ∑ q ∈ univ.filter (fun q : Fin R × Fin R => q.1 < q.2), w.pairCost f q.1 q.2 n := by
  let order := fun i => if i < j then (i,j) else (j,i)
  have hzero : w.pairCost f j j n = 0 := by
    unfold World.pairCost
    cases w.playTime f j n <;> simp
  rw [← add_sum_erase univ (fun i => w.pairCost f i j n) (mem_univ j),hzero,zero_add]
  refine sum_le_sum_of_injOn order ?_ ?_ ?_ (fun _ _ _ => zero_le)
  · intro i hi k hk he
    unfold order at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> grind
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hne := (mem_erase.mp hi).1
    unfold order
    split
    · assumption
    next h => exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
  · intro i _
    unfold order
    split
    · exact le_rfl
    · dsimp only
      unfold World.pairCost
      cases w.playTime f i n <;> cases w.playTime f j n <;> simp [sub_sq_comm]

omit [DecidableEq H] pop in
private theorem pairCost_of_latency (w : World H R) (f : Fin R → ℕ → Option ℝ)
    {n : ℕ} {i j : Fin R} {x y : ℝ} (hx : w.latency f i n = some x)
    (hy : w.latency f j n = some y) :
    w.pairCost f i j n = ENNReal.ofReal ((x-y)^2) := by
  unfold World.latency at hx hy
  unfold World.pairCost
  obtain ⟨tx,hpx,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ty,hpy,rfl⟩ := Option.map_eq_some_iff.mp hy
  rw [hpx,hpy]
  simp only [sub_sub_sub_cancel_right]

omit [DecidableEq H] pop in
private theorem incident_convert (w : World H R) (f : Fin R → ℕ → Option ℝ)
    {n : ℕ} {i j : Fin R} {x y : ℝ} (hx : w.latency f i n = some x)
    (hy : w.latency f j n = some y) :
    ENNReal.ofReal (((c.sync : ℝ) * (R : ℝ)⁻¹ * (x-y)^2 +
      (c.latency * max 0 x + c.tracking * (x-w.target n)^2)) *
        (w.source.capture (n+1) - w.source.capture n)) ≤
      ((c.sync : ℝ≥0∞) * (R : ℝ≥0∞)⁻¹ * w.pairCost f i j n +
        (c.latency * w.latencyAt f i n + c.tracking * w.trackingAt f i n)) * duration w n := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hdur := sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  rw [pairCost_of_latency w f hx hy]
  simp only [World.latencyAt,World.trackingAt,hx]
  rw [ENNReal.ofReal_mul' hdur, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (mul_nonneg c.sync.coe_nonneg (inv_nonneg.mpr hp.le)),
    ENNReal.ofReal_mul c.sync.coe_nonneg, ENNReal.ofReal_inv_of_pos hp,
    ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
  exact le_rfl

include hstar in
private theorem paired_crossing (i j : Fin R) {n : ℕ}
    (hn : n ∈ commonCrossings dep p la τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    ENNReal.ofReal (pairedArrivalPrice (c.latency : ℝ) c.tracking
      ((c.sync : ℝ) * (R : ℝ)⁻¹) (w.target n) (delay dep p la i T n)
      (delay dep p la j T n) * (w.source.capture (n+1) - w.source.capture n)) ≤
      ((c.sync : ℝ≥0∞) * (R : ℝ≥0∞)⁻¹ * w.pairCost f i j n +
        (c.latency * w.latencyAt f i n + c.tracking * w.trackingAt f i n)) * duration w n := by
  intro w f
  obtain ⟨_,x,hx,hd⟩ := crossing_delay dep p la i τ hstar ((mem_filter.mp hn).2 i)
  obtain ⟨_,y,hy,he⟩ := crossing_delay dep p la j τ hstar ((mem_filter.mp hn).2 j)
  change w.latency f i n = some x at hx
  change w.latency f j n = some y at hy
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ht : 0 ≤ w.target n := (PathSample.targetLatencyAt_pos (extractHyper p.1) _).le
  have hm := pairedArrivalPrice_le c.latency.coe_nonneg c.tracking.coe_nonneg
    (mul_nonneg c.sync.coe_nonneg (inv_nonneg.mpr hp.le)) ht hd he
  have hdur := sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm hdur)) ?_
  exact incident_convert c w f hx hy

omit [DecidableEq H] pop in
private theorem incident_total (w : World H R) (f : Fin R → ℕ → Option ℝ) (j : Fin R) (n : ℕ) :
    (R : ℝ≥0∞)⁻¹ * (∑ i, ((c.sync : ℝ≥0∞) * (R : ℝ≥0∞)⁻¹ * w.pairCost f i j n +
        (c.latency * w.latencyAt f i n + c.tracking * w.trackingAt f i n)) * duration w n) ≤
      c.sync * (w.syncCost f n * duration w n) +
        c.latency * (w.latencyCost f n * duration w n) +
        c.tracking * (w.trackingCost f n * duration w n) := by
  rw [← sum_mul,sum_add_distrib,sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  refine le_trans (mul_le_mul_right (mul_le_mul_left (add_le_add
    (mul_le_mul_right (incident_le w f n j) _) le_rfl) _) _) ?_
  unfold World.syncCost World.latencyCost World.trackingCost
  rw [ENNReal.inv_pow,pow_two]
  simp only [mul_add, add_assoc, mul_assoc, mul_left_comm, mul_comm]
  exact le_rfl

include hstar in
private theorem joint_frame_le (j : Fin R) {n : ℕ}
    (hn : n ∈ commonCrossings dep p la τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (jointFramePrice dep p la c T j n) ≤
      c.sync * (w.syncCost f n * duration w n) +
        c.latency * (w.latencyCost f n * duration w n) +
        c.tracking * (w.trackingCost f n * duration w n) := by
  intro w f
  refine le_trans (mul_le_mul_right ((ofReal_sum_le _ _).trans
    (sum_le_sum fun i _ => paired_crossing dep p la τ hstar c T i j hn)) _) ?_
  exact incident_total c w f j n

/-- The future reference is chosen from the physical requests at the end
of each interval. It need not be the reference for the current frame. -/
def futurePrice (u : ℝ) {v : ℝ} (plan : AdvancePlan v) (j : Fin R) (n : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let P := Real.exp maxClockLogRate / dep.rate
  let dt := w.source.capture (n+1) - w.source.capture n
  let m := n + plan.span n
  let t := usableAt dep p j (handover dep p la m) T
  let d := clockAdvanceDelay P (1-u) t ((m : ℝ)-n) (w.source.capture n)
    (w.speaker j).out (speakerSampleCount dep p j t)
  jointAdvancePrice (R : ℝ) (c.latency*dt) (c.tracking*dt) ((c.sync : ℝ) * (R : ℝ)⁻¹ * dt)
    (w.target n) d (advanceSlope P (1-u) 1 (plan.share n)
      (interruptionLoss (1-u) (breakCredit c (1-u))))

private def intervalDebit (u : ℝ) {v : ℝ} (plan : AdvancePlan v) (n : ℕ) (i : Fin R) : ℝ≥0∞ :=
  let f := τ.plays (unifiedWorld dep p) la
  ENNReal.ofReal (plan.share n * nearbyUnits (f i) (breakCredit c (1-u)) (speakerSampleCount dep p i T) (plan.span n) n)

/-- The reference speaker at the earlier frame limits how soon a
common crossing can occur. Its peers must either wait or pay sync. -/
def jointRecoveryPrice (u : ℝ) (past : RecoveryPlan) (j : Fin R) (n : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let P := Real.exp (-maxClockLogRate) / dep.rate
  let dt := w.source.capture (n+1) - w.source.capture n
  let m := past.prior n
  let t := usableAt dep p j (handover dep p la m) T
  let d := recoveryDelay P (Real.exp maxClockLogRate / dep.rate) (1+u) t
    ((n : ℝ)-m) (w.source.capture n)
  jointAdvancePrice (R : ℝ) (c.latency*dt) (c.tracking*dt) ((c.sync : ℝ) * (R : ℝ)⁻¹ * dt)
    (w.target n) d (recoverySlope P (1+u) (past.share n))

include hstar in
private theorem joint_delay_le (j : Fin R) {n : ℕ} (hn : n ∈ commonCrossings dep p la τ T)
    {l d L e : ℝ} (hl : (unifiedWorld dep p).latency (τ.plays (unifiedWorld dep p) la) j n = some l)
    (hd : d ≤ l + e) (hL : 0 ≤ L) (he : 0 ≤ e) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    let dt := w.source.capture (n+1) - w.source.capture n
    (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (jointAdvancePrice (R : ℝ) (c.latency*dt) (c.tracking*dt)
      ((c.sync : ℝ) * (R : ℝ)⁻¹ * dt) (w.target n) d L - L*e) ≤
      c.sync * (w.syncCost f n * duration w n) +
        c.latency * (w.latencyCost f n * duration w n) +
        c.tracking * (w.trackingCost f n * duration w n) := by
  intro w f dt
  have ht := sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self n)).le
  have hx (i : Fin R) : ∃ x, w.latency f i n = some x := by
    obtain ⟨_,x,h,_⟩ := crossing_delay dep p la i τ hstar ((mem_filter.mp hn).2 i)
    exact ⟨x,h⟩
  choose x hx using hx
  change w.latency f j n = some l at hl
  rw [hx j, Option.some.injEq] at hl
  rw [← hl] at hd
  have h := jointAdvancePrice_le (t := w.target n) (mul_nonneg c.latency.coe_nonneg ht)
    (mul_nonneg c.tracking.coe_nonneg ht)
    (mul_nonneg (mul_nonneg c.sync.coe_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))) ht)
    hL he x j hd
  refine le_trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mpr h)) _)
    (le_trans ?_ (incident_total c w f j n))
  refine mul_le_mul_right ((ofReal_sum_le _ _).trans (sum_le_sum fun i _ => ?_)) _
  rw [mul_right_comm ((c.sync : ℝ) * (R : ℝ)⁻¹), mul_right_comm (c.latency : ℝ),
    mul_right_comm (c.tracking : ℝ), ← add_mul, ← add_mul]
  exact incident_convert c w f (hx i) (hx j)

include hstar in
private theorem future_frame_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) {v : ℝ} (plan : AdvancePlan v)
    (j : Fin R) {n : ℕ} (hn : n ∈ commonCrossings dep p la τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (futurePrice dep p la c T u plan j n) ≤
      c.sync * (w.syncCost f n * duration w n) +
        c.latency * (w.latencyCost f n * duration w n) +
        c.tracking * (w.trackingCost f n * duration w n) +
        (R : ℝ≥0∞)⁻¹ * intervalDebit dep p la τ c T u plan n j := by
  intro w f
  let P := Real.exp maxClockLogRate / dep.rate
  let M := (nearbyUnits (f j) (breakCredit c (1-u)) (speakerSampleCount dep p j T) (plan.span n) n : ℝ)
  have hP : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  have hp := sub_pos.mpr hu'
  obtain ⟨l,hl,hd⟩ := advance_delay_le dep p la j τ hstar c hu hu' hs ((mem_filter.mp hn).2 j)
    (Nat.le_add_right n (plan.span n)) le_rfl
  have hloss := interruptionLoss_pos hp.le (credit_bounds c hp).1
  have hM : 0 ≤ M := nearbyUnits_nonneg _ (credit_bounds c hp).1 _ _ _
  obtain ⟨hL,hcharge⟩ := slope_charge hP hp hloss (plan.nonneg n) M
  have he : 0 ≤ P * (interruptionLoss (1-u) (breakCredit c (1-u))*M/(1-u)) := by positivity
  have h := joint_delay_le dep p la τ hstar c T j hn hl hd hL he
  dsimp only at h
  rw [hcharge] at h
  have hsplit (a b : ℝ) : ENNReal.ofReal a ≤ ENNReal.ofReal (a-b) + ENNReal.ofReal b :=
    (congrArg ENNReal.ofReal (sub_add_cancel a b).symm).le.trans ENNReal.ofReal_add_le
  refine le_trans (mul_le_mul_right (hsplit _ (plan.share n * M)) _) ?_
  rw [mul_add]
  exact add_le_add h le_rfl

include hstar in
private theorem recovery_frame_le {u : ℝ} (hu : 0 ≤ u)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) (past : RecoveryPlan)
    (j : Fin R) {n : ℕ} (hn : n ∈ commonCrossings dep p la τ T) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (jointRecoveryPrice dep p la c T u past j n -
      past.charge (commonCrossings dep p la τ T) n) ≤
      c.sync * (w.syncCost f n * duration w n) +
        c.latency * (w.latencyCost f n * duration w n) +
        c.tracking * (w.trackingCost f n * duration w n) := by
  let P := Real.exp (-maxClockLogRate) / dep.rate
  let A := commonCrossings dep p la τ T
  let M := (recoveryHoles A (past.prior n) n : ℝ)
  have hP : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  have hs' : 0 < 1+u := by positivity
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hL : 0 ≤ recoverySlope P (1+u) (past.share n) :=
    div_nonneg (mul_nonneg (past.nonneg n) hs'.le) hP.le
  have hcharge : recoverySlope P (1+u) (past.share n) * (P * (M / (1+u))) = past.charge A n := by
    change past.share n * (1+u) / P * (P * (M / (1+u))) = past.share n * M
    field_simp
  obtain ⟨l,hl,hd⟩ := recovery_delay_le dep p la j τ hstar hu hs
    ((mem_filter.mp hn).2 j) (past.le_frame n)
  have hholes : (recoveryHoles (crossings dep p la j τ T) (past.prior n) n : ℝ) ≤ M := by
    refine Nat.cast_le.mpr (card_le_card fun k hk => ?_)
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun h => (mem_sdiff.mp hk).2 ((mem_filter.mp h).2 j)⟩
  have he : 0 ≤ P * (M / (1+u)) := by positivity
  have h := joint_delay_le dep p la τ hstar c T j hn hl
    (hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hholes hs'.le) hP.le))) hL he
  dsimp only at h
  rw [hcharge] at h
  exact h

omit [DecidableEq H] pop in
private theorem accrued_subset (w : World H R) (A : Finset ℕ) (v : ℕ → ℝ≥0∞)
    (hs : ∀ n ∈ A, w.source.capture n < T) :
    (∑ n ∈ A, v n * duration w n) ≤ w.accruedFrames v T := by
  refine le_trans ?_ (sum_le_tsum A)
  exact sum_le_sum fun n hn => by rw [ite_eq_left (hs n hn)]; exact le_rfl

include hstar in
private theorem joint_covered_le (ref : ℕ → Fin R) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    (R : ℝ≥0∞)⁻¹ * ∑ n ∈ commonCrossings dep p la τ T,
          ENNReal.ofReal (jointFramePrice dep p la c T (ref n) n)
      ≤ c.sync * w.accruedFrames (w.syncCost f) T +
        c.latency * w.accruedFrames (w.latencyCost f) T +
        c.tracking * w.accruedFrames (w.trackingCost f) T := by
  intro w f
  let A := commonCrossings dep p la τ T
  have hs : ∀ n ∈ A, w.source.capture n < T :=
    fun _ hn => (mem_captured dep p).mp (mem_filter.mp hn).1
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum fun n hn => joint_frame_le dep p la τ hstar c T (ref n) hn) ?_
  rw [sum_add_distrib,sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_right (accrued_subset T w A _ hs) _)
    (mul_le_mul_right (accrued_subset T w A _ hs) _)) (mul_le_mul_right (accrued_subset T w A _ hs) _)

/-- On a frame with every speaker present, charge all individual costs
plus the incident sync pairs of one reference. Otherwise one cap pays
for the entire frame. The choice can use the physical path but cannot
use the playback of the comparator. -/
def jointPrefix (u : ℝ) : ℝ≥0∞ :=
  let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
  let deficit := gapSum dep p la c T u + holeLoss c u * forced
  ⨆ ref : ℕ → Fin R, (R : ℝ≥0∞)⁻¹ *
    cappedFloor (captured dep p T) (fun n => jointFramePrice dep p la c T (ref n) n)
      (holeLoss c u) c.missed ((c.missed : ℝ) * forced) deficit

include hstar in
theorem jointPrefix_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    jointPrefix dep p la c T u ≤
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T := by
  refine iSup_le fun ref => ?_
  unfold cappedFloor
  rw [ENNReal.mul_iSup]
  refine iSup_le fun z => ?_
  have hsub : commonCrossings dep p la τ T ⊆ captured dep p T := filter_subset _ _
  have h := capped_sum (price := fun n => jointFramePrice dep p la c T (ref n) n)
    (sum_le_sum (s := univ) fun i _ => pricedSupply_le dep p la i τ hstar c T hu hu' hs)
    c.missed.coe_nonneg hsub z.property.1 z.property.2
    (joint_uncovered dep p la τ hstar c T hu' hs)
  refine le_trans (mul_le_mul_right ((ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le) _) ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left ..),Finset.mul_sum,mul_add]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_right]
  have hp := sub_pos.mpr hu'
  refine le_trans (add_le_add (joint_covered_le dep p la τ hstar c T ref)
    (le_trans (mul_le_mul_right (le_trans (ofReal_sum_le _ _)
      (sum_le_sum fun i _ => unit_cost c _ _ hp)) _) (output_cost_le dep p la τ c T))) ?_
  unfold World.accruedCost
  rw [← add_assoc]
  exact add_le_add (add_le_add (le_add_right le_rfl) le_rfl) le_rfl

/-- Each common crossing pays the larger of the current request price
and the future request price. Their references may differ. The interval
plan is shared across all speakers, so changing references is safe. -/
def jointFuturePrefix (u : ℝ) : ℝ≥0∞ :=
  let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
  let early := ∑ i : Fin R, earlyOutputs dep p la i T
  let deficit := gapSum dep p la c T u + holeLoss c u * forced
  ⨆ (v : Set.Icc (0 : ℝ) c.missed) (plan : AdvancePlan v.val)
      (ref : ℕ → Fin R) (next : ℕ → Fin R),
    (R : ℝ≥0∞)⁻¹ * cappedFloor (captured dep p T)
      (fun n => max (jointFramePrice dep p la c T (ref n) n)
        (futurePrice dep p la c T u plan (next n) n))
      (holeLoss c u) (c.missed-v.val) (forcedPrice (c.missed : ℝ) v.val forced early) deficit

/-- Use the same load test when the future deadline comes from a
different speaker at each frame. Charge the selected intervals once
against the joint cap, before averaging over the speakers. -/
theorem ranked_le_jointFuturePrefix {u : ℝ} (hu : u < 1) {z v b : ℝ}
    (plan : AdvancePlan b) (ref next : ℕ → Fin R) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hv' : v ≤ advanceBudgetAfterHoles (holeLoss c u) c.missed z) :
    let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
    let early := ∑ i : Fin R, earlyOutputs dep p la i T
    let deficit := gapSum dep p la c T u + holeLoss c u * forced
    (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (cappedAdvanceValue c.missed forced early deficit z v
      (plan.receipts (captured dep p T) (fun n => jointFramePrice dep p la c T (ref n) n)
        (fun n => futurePrice dep p la c T u plan (next n) n) z v)) ≤
      jointFuturePrefix dep p la c T u := by
  intro forced early deficit
  unfold jointFuturePrefix
  let cut : Set.Icc (0 : ℝ) c.missed :=
    ⟨v, hv, budget_le_cost (holeLoss_pos c hu).le hz hv'⟩
  refine le_iSup_of_le cut (le_iSup_of_le (plan.atBudget hv)
    (le_iSup_of_le ref (le_iSup_of_le next (mul_le_mul_right ?_ _))))
  refine ranked_le_capped _ _ _ _ _ hz hv' (fun _ => le_max_left ..) ?_
  intro n hn
  refine le_trans ?_ (le_max_right ..)
  simp only [cut, futurePrice, AdvancePlan.atBudget, ite_eq_left hn, le_refl]

/-- Each reference speaker has its own interval plan. A missing common
crossing may be caused by any speaker, so the price cap must still
leave room for the largest interruption budget. -/
structure ReferencePlan (peak : ℝ) (R : ℕ) where
  spend : Fin R → Set.Icc (0 : ℝ) peak
  plan : ∀ i, AdvancePlan (spend i).val

/-- A speaker that reserves less than the peak can keep the difference
on its own guaranteed shortage. Pre-source outputs cannot interrupt
a previous crossing, so they keep the entire missed price. -/
def referenceCredit (u : ℝ) {v : ℝ} (orders : ReferencePlan v R) : ℝ :=
  ∑ i : Fin R, ((v - (orders.spend i).val) * pricedSupply dep p la i c T u +
    (orders.spend i).val * earlyOutputs dep p la i T)

/-- These are exactly the individual fixed payments used by the evaluator. -/
theorem referenceCredit_eq (u : ℝ) {v : ℝ} (orders : ReferencePlan v R) :
    ((c.missed : ℝ) - v) * (∑ i, pricedSupply dep p la i c T u) +
      referenceCredit dep p la c T u orders =
    ∑ i, forcedPrice (c.missed : ℝ) (orders.spend i).val (pricedSupply dep p la i c T u)
      (earlyOutputs dep p la i T) := by
  rw [referenceCredit, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_assoc, ← add_mul, sub_add_sub_cancel]
  rfl

/-- A common crossing may also use an earlier request. Each skipped
position can release several later crossings. Charge their total share
at that position before applying the cap, then subtract all shares. -/
def jointRecoveryPrefix (u : ℝ) : ℝ≥0∞ :=
  let B := captured dep p T
  let forced := ∑ i : Fin R, pricedSupply dep p la i c T u
  let deficit := gapSum dep p la c T u + holeLoss c u * forced
  ⨆ (v : Set.Icc (0 : ℝ) c.missed) (orders : ReferencePlan v.val R)
      (ref : ℕ → Fin R) (next : ℕ → Fin R) (past : RecoveryPlan) (prev : ℕ → Fin R),
    (R : ℝ≥0∞)⁻¹ * cappedFloor B
      (fun n => max (max (jointFramePrice dep p la c T (ref n) n)
        (futurePrice dep p la c T u (orders.plan (next n)) (next n) n))
        (jointRecoveryPrice dep p la c T u past (prev n) n) + past.load B n)
      (holeLoss c u) (c.missed-v.val)
      (((c.missed : ℝ)-v.val) * forced + referenceCredit dep p la c T u orders -
        ∑ n ∈ B, past.load B n) deficit

/-- Zero shares recover every previous choice of forward intervals and cap. -/
theorem jointFuturePrefix_le_jointRecoveryPrefix (u : ℝ) :
    jointFuturePrefix dep p la c T u ≤ jointRecoveryPrefix dep p la c T u := by
  let past : RecoveryPlan := ⟨id, fun _ => le_rfl, fun _ => 0, fun _ => le_rfl⟩
  have hzero (B : Finset ℕ) (k : ℕ) : past.load B k = 0 := by
    simp [RecoveryPlan.load, past]
  unfold jointFuturePrefix jointRecoveryPrefix
  refine iSup_mono fun v => iSup_le fun plan => ?_
  let orders : ReferencePlan v.val R := ⟨fun _ => ⟨v.val,v.property.1,le_rfl⟩, fun _ => plan⟩
  refine le_iSup_of_le orders (iSup_mono fun ref => iSup_mono fun next =>
    le_iSup_of_le past (le_iSup_of_le ref ?_))
  have credit : referenceCredit dep p la c T u orders =
      v.val * ((∑ i, earlyOutputs dep p la i T : ℕ) : ℝ) := by
    simp only [orders, referenceCredit, sub_self, zero_mul, zero_add, Nat.cast_sum, Finset.mul_sum]
  simp only [credit, hzero, sum_const_zero, sub_zero, add_zero]
  refine mul_le_mul_right ?_ _
  unfold cappedFloor
  exact iSup_mono fun _ => ENNReal.ofReal_le_ofReal (add_le_add le_rfl (max_le_max le_rfl
    (sub_le_sub (sum_le_sum fun _ _ => min_le_min le_rfl (le_max_left ..)) le_rfl)))

include hstar in
private theorem joint_recovery_covered {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) {v : ℝ} (orders : ReferencePlan v R)
    (ref next : ℕ → Fin R) (past : RecoveryPlan) (prev : ℕ → Fin R) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    let A := commonCrossings dep p la τ T
    (R : ℝ≥0∞)⁻¹ * ∑ n ∈ A, ENNReal.ofReal
      (max (max (jointFramePrice dep p la c T (ref n) n)
        (futurePrice dep p la c T u (orders.plan (next n)) (next n) n))
        (jointRecoveryPrice dep p la c T u past (prev n) n) - past.charge A n) ≤
      c.sync * w.accruedFrames (w.syncCost f) T +
        c.latency * w.accruedFrames (w.latencyCost f) T +
        c.tracking * w.accruedFrames (w.trackingCost f) T +
        (R : ℝ≥0∞)⁻¹ * ∑ i, ∑ n ∈ A, intervalDebit dep p la τ c T u (orders.plan i) n i := by
  intro w f A
  have hT : ∀ n ∈ A, w.source.capture n < T :=
    fun _ hn => (mem_captured dep p).mp (mem_filter.mp hn).1
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum (g := fun n =>
    c.sync * (w.syncCost f n * duration w n) +
    c.latency * (w.latencyCost f n * duration w n) +
    c.tracking * (w.trackingCost f n * duration w n) +
    (R : ℝ≥0∞)⁻¹ * ∑ i, intervalDebit dep p la τ c T u (orders.plan i) n i) fun n hn => ?_) ?_
  · rw [← max_sub_sub_right, ENNReal.ofReal_max, mul_max_of_nonneg _ _ zero_le]
    refine max_le ?_ ((recovery_frame_le dep p la τ hstar c T hu hs past (prev n) hn).trans
      (le_add_right le_rfl))
    have hc : 0 ≤ past.charge A n := mul_nonneg (past.nonneg n) (Nat.cast_nonneg _)
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_le_self _ hc)) _).trans ?_
    rw [ENNReal.ofReal_max, mul_max_of_nonneg _ _ zero_le]
    refine max_le ((joint_frame_le dep p la τ hstar c T (ref n) hn).trans (le_add_right le_rfl))
      ((future_frame_le dep p la τ hstar c T hu hu' hs (orders.plan (next n)) (next n) hn).trans ?_)
    exact add_le_add le_rfl (mul_le_mul_right (single_le_sum
      (f := fun i => intervalDebit dep p la τ c T u (orders.plan i) n i)
      (fun _ _ => zero_le) (mem_univ (next n))) _)
  rw [sum_add_distrib, ← Finset.mul_sum, sum_comm]
  refine add_le_add ?_ le_rfl
  rw [sum_add_distrib,sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_right (accrued_subset T w A _ hT) _)
    (mul_le_mul_right (accrued_subset T w A _ hT) _)) (mul_le_mul_right (accrued_subset T w A _ hT) _)

include hstar in
private theorem joint_miss_budget {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u)
    (v : Set.Icc (0 : ℝ) c.missed) (orders : ReferencePlan v.val R) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    let A := commonCrossings dep p la τ T
    let missed := ∑ i : Fin R, interruptionUnits (f i) (breakCredit c (1-u)) (speakerSampleCount dep p i T)
    (R : ℝ≥0∞)⁻¹ * (∑ i, ∑ n ∈ A, intervalDebit dep p la τ c T u (orders.plan i) n i) +
      (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((c.missed-v.val)*missed + referenceCredit dep p la c T u orders) ≤
      c.missed * w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T +
      c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (f r) k : ℝ≥0∞)) T := by
  intro w f A missed
  rw [← mul_add]
  refine le_trans (mul_le_mul_right ?_ _) (output_cost_le dep p la τ c T)
  dsimp only [missed,referenceCredit]
  rw [Finset.mul_sum,← sum_add_distrib]
  refine le_trans (add_le_add le_rfl (ofReal_sum_le _ _)) ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hb := (orders.spend i).property
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    (miss_budget c A (f i) (speakerSampleCount dep p i T) (sub_pos.mpr hu')
      (orders.plan i) hb.1 (hb.2.trans v.property.2) (beforeSource dep p la i T) ?_)
  · rw [← add_assoc]
    refine add_le_add ?_ le_rfl
    have hm := pricedSupply_le dep p la i τ hstar c T hu hu' hs
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hb.2))).trans ?_
    rw [← add_mul,sub_add_sub_cancel]
  intro k hk
  obtain ⟨h0,h1⟩ := early_before_crossings dep p la i τ hstar T k hk
  exact ⟨h0, fun n hn => h1 n ((mem_filter.mp hn).2 i)⟩

include hstar in
theorem jointRecoveryPrefix_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    jointRecoveryPrefix dep p la c T u ≤
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T := by
  refine iSup_le fun v => iSup_le fun orders => iSup_le fun ref => iSup_le fun next =>
    iSup_le fun past => iSup_le fun prev => ?_
  unfold cappedFloor
  rw [ENNReal.mul_iSup]
  refine iSup_le fun z => ?_
  have hsub : commonCrossings dep p la τ T ⊆ captured dep p T := filter_subset _ _
  have hv := sub_nonneg.mpr v.property.2
  have hprev : ∀ n ∈ commonCrossings dep p la τ T, Ico (past.prior n) n ⊆ captured dep p T := by
    intro n hn m hm
    exact (mem_captured dep p).mpr (((unifiedWorld dep p).source.capture_strictMono
      (mem_Ico.mp hm).2).trans ((mem_captured dep p).mp (hsub hn)))
  have h := capped_recovery (price := fun n => max (max (jointFramePrice dep p la c T (ref n) n)
      (futurePrice dep p la c T u (orders.plan (next n)) (next n) n))
      (jointRecoveryPrice dep p la c T u past (prev n) n))
    (sum_le_sum (s := univ) fun i _ => pricedSupply_le dep p la i τ hstar c T hu hu' hs)
    hv hsub z.property.1 z.property.2 (joint_uncovered dep p la τ hstar c T hu' hs) past hprev
  let credit := referenceCredit dep p la c T u orders
  have h' := add_le_add_left h credit
  rw [add_right_comm _ (max _ _) credit, sub_add_eq_add_sub, add_assoc (∑ _ ∈ _, _)] at h'
  refine le_trans (mul_le_mul_right ((ENNReal.ofReal_le_ofReal h').trans ENNReal.ofReal_add_le) _) ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left ..), mul_add]
  have clamp (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
  simp only [clamp]
  refine le_trans (add_le_add (joint_recovery_covered dep p la τ hstar c T hu hu' hs orders ref next past prev)
    le_rfl) ?_
  rw [add_assoc]
  refine le_trans (add_le_add le_rfl (joint_miss_budget dep p la τ hstar c T hu hu' hs v orders)) ?_
  unfold World.accruedCost
  rw [← add_assoc]
  exact add_le_add (add_le_add (le_add_right le_rfl) le_rfl) le_rfl

include hstar in
theorem jointFuturePrefix_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    jointFuturePrefix dep p la c T u ≤
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T :=
  (jointFuturePrefix_le_jointRecoveryPrefix dep p la c T u).trans
    (jointRecoveryPrefix_le dep p la τ hstar c T hu hu' hs)

/-- Each speaker can use its own crossing prices or price the supply
shortage using misses and breaks. Both include the forced misses. -/
def independentPrefix (u : ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, max (max (speakerFloor dep p la r c T u) (recoveryFloor dep p la r c T u))
    (restartFloor dep p la r c T u)

include hstar in
theorem independentPrefix_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    independentPrefix dep p la c T u ≤
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T := by
  have hsub (r) : crossings dep p la r τ T ⊆ captured dep p T :=
    fun _ hn => (crossing_delay dep p la r τ hstar hn).1
  have hprev (r) := max_le ((speakerFloor_le dep p la r τ hstar c T hu hu' hs (hsub r)).trans
      (add_le_add (sum_le_sum fun _ hn => crossing_price dep p la r τ hstar c T hn) le_rfl))
      (recoveryFloor_le dep p la r τ hstar c T hu hu' hs (hsub r))
  refine le_trans (mul_le_mul_right (sum_le_sum fun r _ =>
    max_le (hprev r) ((restartFloor_le dep p la r τ hstar c T hu hu' hs).trans le_add_self)) _) ?_
  rw [sum_add_distrib,mul_add]
  refine le_trans (add_le_add (covered_le dep p la τ hstar c T) (output_cost_le dep p la τ c T)) ?_
  unfold World.accruedCost
  rw [← add_assoc]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact le_trans (add_le_add le_add_self le_rfl) (le_add_right le_rfl)

/-- Choose among individual crossings, common crossings and common
crossings with past and future requests before integration. Never add overlapping costs. -/
def prefixCharge (u : ℝ) : ℝ≥0∞ :=
  max (max (independentPrefix dep p la c T u) (jointPrefix dep p la c T u))
    (jointRecoveryPrefix dep p la c T u)

include hstar in
theorem prefixCharge_le {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    prefixCharge dep p la c T u ≤
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T :=
  max_le (max_le (independentPrefix_le dep p la τ hstar c T hu hu' hs)
    (jointPrefix_le dep p la τ hstar c T hu hu' hs))
    (jointRecoveryPrefix_le dep p la τ hstar c T hu hu' hs)

/-- A bounded observation for the two long-run expected cost conventions.
The truncation is the maximum output rate times the price of a miss. -/
def prefixRate (u : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
    (prefixCharge dep p la c T u / ENNReal.ofReal T)

/-- Average unavoidable arrival charge, at the supplied law. -/
def arrivalLimit (u : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ∫⁻ p, prefixRate dep p la c ((n : ℝ)+1) u ∂unifiedMeasure) atTop

/-- Every admissible networked controller pays at least this much
under both expected-cost criteria. Only the comparison class's routing
and speed restrictions are used. -/
theorem arrivalLimit_le_leastExpectedCost {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hτ : UnifiedCompared dep la c u M τ) :
    arrivalLimit dep la c u ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  unfold arrivalLimit
  refine τ.limsup_lintegral_le_leastExpectedCost_of_part ht ENNReal.ofReal_ne_top
    (fun _ _ => min_le_left ..) (fun _ _ => le_rfl) ?_
  exact hτ.withinStep.mono fun p hs n => min_le_of_right_le
    (ENNReal.div_le_div_right (prefixCharge_le dep p la τ hτ.carriesFrames c _ hu hu' hs) _)

end Prefix

-- Only the separate analytic non-gauge floor still uses the historical law.
open scoped Unisono.Spec.ProofPrior
variable (τ : CodedSolution H R M) (c : Weights)

/-- Full prior, before any realization of the controller. The supremum
over admissible caps and reference speakers is inside the expectation.
Also retain the independent analytic floor for overruns and delivery. -/
def arrivalFloor (u : ℝ) : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u) (arrivalLimit dep la c u)

theorem arrivalFloor_pos (u : ℝ) (hR : 0 < R) (hm : 0 < c.missed) :
    0 < arrivalFloor dep la c u :=
  lt_of_lt_of_le (unifiedNonGaugeFloor_pos dep u hR hm) (le_max_left ..)

theorem arrivalFloor_le_leastExpectedCost {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hτ : UnifiedCompared dep la c u M τ) :
    arrivalFloor dep la c u ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c :=
  max_le hτ.nonGaugeFloor_le_leastExpectedCost
    (arrivalLimit_le_leastExpectedCost dep la τ c hu hu' hτ)

end Unisono.Solutions.Tight.Arrival
