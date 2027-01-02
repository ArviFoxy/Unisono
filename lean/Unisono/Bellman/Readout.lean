-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.PairTiming
public import Unisono.Bellman.Forecast
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightProbCore
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# From the receiver's accepted positions to the three timing prices

For the first step covering a source frame, take the delay estimate
tested by the guard at the right endpoint. Price synchronization about
a common center of the estimates, latency at each receiver and tracking
against the target of this very frame. The estimates use only request
histories. Coverage, the common center, the true target and the signed
error at the request are used only in the analysis.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Readout
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive (asked_step_eq block_le exists_asked_step_of_plays playAt)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open ProbeBand (rms rms_sq rms_sq_eq rms_add)

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (S) (W) la
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "E" => Real.exp maxClockLogRate
local notation "P" => Real.exp maxClockLogRate / dep.rate
local notation "dev" => deviceRead dep la c kn
local notation "Endpoint" => PlayedEndpoint (S) (W) la r

section Estimates

variable (kn) in
/-- At request time the local host can evaluate this quantity at any
candidate position. The source frame and its true capture time are absent. -/
def fromView (k : ℕ) (x : ℝ) (v : List (Event H R (AlgMsg H R ℝ × CodedSend))) : ℝ :=
  match v.getLast? with
  | some ⟨now, .asked j outputs rep⟩ =>
    let h := dep.host j
    let st := runTightHost cfg tp h (v.dropLast.map toAlgEvent)
    let orig := stepAskedOrig1 cfg tp st now j outputs rep
    match st.capRef with
    | some (ref, stamp, _) => delay dep.rate (stepAskedSyncPair cfg h st orig) ref stamp k x
    | none => 0
  | _ => 0

def atSlot (k : ℕ) (x : ℝ) : ℝ :=
  fromView dep la c kn k x (requestView dep la c hk r k p)

/-- Select only the first covering step. A second passage cannot
change the price of a frame, including at an integer boundary. -/
def sample (n : ℕ) : Option (ℝ × ℝ) :=
  if h : ∃ k, Covers (F r) k n then
    let k := Nat.find h + 1
    let z := atSlot dep la c hk p r k ((F r k).getD 0)
    some (z, uncertainty dep.rate z (ProbeBand.atSlot dep la c hk p r k))
  else none

private theorem atSlot_eq {n : ℕ} (a : Endpoint n) :
    let h := dep.host r
    let st := tightHostStateAt dep la c kn (W) la h a.m
    let now := ((W).clock h).read (((W).speaker r).asked a.b)
    let orig := stepAskedOrig1 cfg tp st now r (((W).speaker r).block a.b)
      (((W).speaker r).reported a.b)
    atSlot dep la c hk p r a.k a.x =
      match st.capRef with
      | some (ref, stamp, _) => delay dep.rate (stepAskedSyncPair cfg h st orig) ref stamp a.k a.x
      | none => 0 := by
  rw [atSlot, ProbeBand.requestView_eq dep la c hk p r a,fromView,List.getLast?_concat,List.dropLast_concat]
  rfl

omit [DecidableEq H] [Fintype H] pop in
private theorem correction (est sender raw host : ℝ) :
    |est - sender| ≤ |(est - raw) - (sender - host)| + |raw - host| := by
  rw [show est - sender = ((est - raw) - (sender - host)) + (raw - host) by ring]
  exact abs_add_le _ _

omit [Fintype H] in
private theorem physical (tOut tCap est cap raw host : ℝ) :
    let sender := ((W).clock dep.sender).read
    |tOut - (tCap + (est - cap))| ≤ E *
      (|(est - raw) - (sender tOut - host)| + (|cap - sender tCap| + |raw - host|) +
       (E - 1) * |est - cap|) := by
  intro sender
  have h := synced_endpoint_sub_capture_le (κ := maxClockLogRate) (eLqr := 0)
    (tOut := tOut) (tCap := tCap) (L := est - cap)
    (by unfold maxClockLogRate; norm_num)
    (fun s t h => (unifiedWorld_clock_sub_bounds dep p dep.sender h).1)
    (fun s t h => (unifiedWorld_clock_sub_bounds dep p dep.sender h).2)
    (correction est (sender tOut) raw host) (le_refl |cap - sender tCap|) (by rw [sub_self, abs_zero])
  rw [add_zero, add_assoc _ |raw - host|, add_comm |raw - host|] at h
  exact h

omit [Fintype H] in
private theorem physical_shift (tOut tCap est cap raw host shift : ℝ) :
    let sender := ((W).clock dep.sender).read
    |tOut - (tCap + (est - cap + shift))| ≤ E *
      (|(est - raw) - (sender tOut - host) + shift| + (|cap - sender tCap| + |raw - host|) +
       (E - 1) * |est - cap + shift|) := by
  have h := physical dep p tOut tCap (est + shift) cap raw host
  dsimp only at h
  rw [add_sub_right_comm est shift cap, add_sub_right_comm est shift raw,
    add_sub_right_comm (est - raw) shift] at h
  exact h

private theorem endpoint_shift {n : ℕ} (a : Endpoint n) (shift : ℝ) :
    let z := atSlot dep la c hk p r a.k a.x
    0 ≤ z ∧ z ≤ kn.maxLat + kn.lqrClampDur ∧
    |((W).speaker r).out a.k - ((W).source.capture n + (z + shift))| ≤
      E * (|ProbeBand.signedError dep la c p r a + shift| +
        endpointTimestampError dep la c kn r p n a + (E - 1) * |z + shift|) := by
  obtain ⟨b, m, he, hb, hn, _, ref, rd, tgt, hcr, _, hg⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := W) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
  subst hmeq
  rw [atSlot_eq dep la c hk p r a]
  dsimp only [endpointTimestampError, ProbeBand.signedError, tightHostStateAt]
  rw [hcr]
  unfold stepAskedGuard at hg
  simp only [Bool.and_eq_true] at hg
  refine ⟨of_decide_eq_true hg.2.1.1.1.1, of_decide_eq_true hg.2.1.1.1.2, ?_⟩
  dsimp only [delay, positionDelay]
  exact physical_shift dep p _ _ _ _ _ _ _

/-- The regulator has already chosen the position. Its tracking
error therefore enters the estimated delay itself. No second charge
for the width of the timing gate is required. -/
theorem endpoint_error {n : ℕ} (a : Endpoint n) :
    let z := atSlot dep la c hk p r a.k a.x
    0 ≤ z ∧ z ≤ kn.maxLat + kn.lqrClampDur ∧
    |((W).speaker r).out a.k - ((W).source.capture n + z)| ≤
      E * (endpointClockError dep la c kn r p n a + endpointTimestampError dep la c kn r p n a +
        (E - 1) * |z|) := by
  have h := endpoint_shift dep la c hk p r a 0
  simp only [add_zero] at h
  exact h

omit [Fintype H] in
private theorem interpolation (k : ℕ) {x y : ℝ} (hxy : x < y) {n : ℕ} (hx : x ≤ n) (hy : (n : ℝ) ≤ y) :
    let out := ((W).speaker r).out
    |out k + ((n : ℝ) - x) / (y - x) * (out (k+1) - out k) - out (k+1)| ≤ P := by
  intro out
  let α := ((n : ℝ) - x) / (y-x)
  have ha : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy.le)
  have hb : α ≤ 1 := (div_le_one (sub_pos.mpr hxy)).mpr (sub_le_sub hy le_rfl)
  have ho : 0 ≤ out (k+1) - out k :=
    sub_nonneg.mpr (((W).speaker r).out_strictMono.monotone (Nat.le_succ k))
  rw [show out k + α * (out (k+1) - out k) - out (k+1) =
    -((1-α)*(out (k+1) - out k)) by ring, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hb) ho)]
  refine (mul_le_of_le_one_left ho (sub_le_self _ ha)).trans ?_
  have h := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2
  rw [Nat.cast_succ, add_sub_cancel_left, mul_one_div] at h
  exact h

/-- Score the same right endpoint with a block adjustment. The selected
cover and the unadjusted estimate tested by the guard stay fixed. -/
def adjustedSample (q : ℕ → ℝ × ℝ) (n : ℕ) : Option (ℝ × ℝ) :=
  if h : ∃ k, Covers (F r) k n then
    let k := Nat.find h + 1
    let z := atSlot dep la c hk p r k ((F r k).getD 0) + (q k).1
    some (z, uncertainty dep.rate z (q k).2)
  else none

private theorem error_with (q : ℕ → ℝ × ℝ)
    (hq : ∀ {n : ℕ} (a : Endpoint n), |ProbeBand.signedError dep la c p r a + (q a.k).1| ≤ (q a.k).2)
    {n : ℕ} {t : ℝ} (ht : (W).playTime F r n = some t) :
    ∃ z u, adjustedSample dep la c hk p r q n = some (z,u) ∧
      |t - (W).source.capture n - z| ≤ dev r p n + u := by
  unfold World.playTime playTime at ht
  split_ifs at ht with h
  · obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p (Nat.find_spec h)
      (fun j hj => Nat.find_min h hj) (.inr rfl)
    let z := atSlot dep la c hk p r a.k a.x + (q a.k).1
    let u := uncertainty dep.rate z (q a.k).2
    refine ⟨z, u, ?_, ?_⟩
    · rw [adjustedSample,dite_eq_left h]
      simp only [← ha, a.played, Option.getD_some]
      rfl
    obtain ⟨x,y,hx,hy,hxy,_,hxn,hny⟩ := Nat.find_spec h
    rw [hx,hy] at ht
    obtain rfl := Option.some.inj ht
    have htime := interpolation dep p r (Nat.find h) hxy hxn hny
    rw [← ha] at htime ⊢
    rw [sub_sub]
    refine (abs_sub_le _ (((W).speaker r).out a.k) _).trans
      ((add_le_add htime (endpoint_shift dep la c hk p r a (q a.k).1).2.2).trans ?_)
    have hw := hq a
    have hd := (endpointTimestampError_le dep la c r hk p n a).2.trans (le_abs_self _)
    unfold u uncertainty deviceRead
    rw [maxClockLogRateK_eq]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hw hd) le_rfl) (Real.exp_pos _).le)) ?_
    change P + E * (_ + _ + (E - 1) * |z|) ≤ E * _ + (E * (_ + (E - 1) * |z|) + P)
    simp only [mul_add]; exact le_of_eq (by ac_rfl)

/-- Physical delay differs from the implemented estimate by the
probe interval, the two device errors and one interpolation step.
There is no symmetry or independence assumption on delivery. -/
theorem error {n : ℕ} {t : ℝ} (ht : (W).playTime F r n = some t) :
    ∃ z u, sample dep la c hk p r n = some (z,u) ∧
      |t - (W).source.capture n - z| ≤ dev r p n + u := by
  have h := error_with dep la c hk p r (fun k => (0, ProbeBand.atSlot dep la c hk p r k))
    (by
      intro i a
      rw [add_zero]
      exact (ProbeBand.endpoint_le dep la c hk p r a).trans_eq
        (ProbeBand.atSlot_eq dep la c hk p r a).symm) ht
  simpa only [sample, adjustedSample, add_zero] using h

/-- The shifted uncertainty also covers the physical first crossing.
Use the shifted delay itself in the clock stretch allowance. -/
theorem adjusted_error {n : ℕ} {t : ℝ} (ht : (W).playTime F r n = some t) :
    ∃ z u, adjustedSample dep la c hk p r (ProbeBand.slotAdjustment dep la c hk p r) n =
      some (z,u) ∧ |t - (W).source.capture n - z| ≤ dev r p n + u :=
  error_with dep la c hk p r _ (fun a => (ProbeBand.adjustment_le dep la c hk p r a).1) ht

end Estimates

section Moments

local notation "point" => sample dep la c hk
local notation "readLimit" j:max => E *
  (Real.sqrt (fpCapDevL2Sq dep kn) + Real.sqrt (fpOutDevL2Sq dep kn j))

/-- Synchronization uses a common reference over the receivers covering
this frame. The estimate is on the latency axis, in seconds. -/
def reference (n : ℕ) : ℝ :=
  center ((List.finRange R).map fun j => point p j n)

def terms (n : ℕ) : ℝ × ℝ × ℝ :=
  widths (reference dep la c hk p n) ((W).target n) (point p r n)

variable (kn) in
def deviceNorm (n : ℕ) : ℝ := rms fun j => dev j p n

local notation "D" => deviceNorm dep la c kn
local notation "B" => deviceSq cfg kn
local notation "termsAt" => terms dep la c hk

private theorem dev_meas (i : ℕ) : Measurable fun ω => dev r ω i :=
  measurable_const.mul ((measurable_capDevErrSup dep kn i).add (selected_measurable dep la c r i)).abs

private theorem norm_meas (i : ℕ) : Measurable fun ω => D ω i :=
  (measurable_const.mul (Finset.measurable_sum _
    (fun j _ => (dev_meas dep la c (kn := kn) j i).pow_const 2))).sqrt

include hk in
private theorem norm_bound (hR : 0 < R) : FrameBound dep (D) (Real.sqrt B) := by
  have h := Charge.mean (dep := dep) hR
    (b := fun j ω n => ENNReal.ofReal ((dev j ω n)^2))
    (a := fun j => (readLimit j)^2)
    (fun j => Charge.of_sq (deviceRead_bound dep la c hk j) (dev_meas dep la c j))
  have he : B = speakerMean (fun j => (readLimit j)^2) := by
    unfold deviceSq
    congr 1
    funext j
    rw [maxClockLogRateK_eq, captureFrameSq_real, playbackFrameSq_real, sq]
    rfl
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [he, Real.sq_sqrt h.nonneg]
  simp only [deviceNorm,rms_sq_eq hR]
  exact h.bound

def spread (n : ℕ) : ℝ := rms fun j => (termsAt p j n).1
def late (n : ℕ) : ℝ := (R : ℝ)⁻¹ * ∑ j, (termsAt p j n).2.1
def tracking (n : ℕ) : ℝ := rms fun j => (termsAt p j n).2.2

/-- Integrate each term with the actual capture duration. All three
moments use the same prior and the implemented receiver. -/
def accrual (f : UnifiedSpace H R → ℕ → ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
    (fun n => ENNReal.ofReal (f ω n)) T ∂unifiedMeasure

def spreadSq : ℝ≥0∞ := accrual dep fun ω n => (spread dep la c hk ω n)^2
def meanDelay : ℝ≥0∞ := accrual dep (late dep la c hk)
def trackingSq : ℝ≥0∞ := accrual dep fun ω n => (tracking dep la c hk ω n)^2

/- The following deterministic ceilings establish finiteness only.
The timing prices below always retain the actual estimated moments. -/
local notation "guard" => kn.maxLat + kn.lqrClampDur
local notation "peak" => ∑ j : Fin R, max 0 (startupClockError cfg tp j)
local notation "cap" => uncertainty dep.rate (guard) (peak)

include hk in
private theorem sample_bounds (n : ℕ) {z u : ℝ} (h : point p r n = some (z,u)) :
    z ∈ Set.Icc 0 (guard) ∧ u ∈ Set.Icc 0 (cap) := by
  unfold sample at h
  split at h
  next hc =>
    obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p (Nat.find_spec hc)
      (fun j hj => Nat.find_min hc hj) (.inr rfl)
    simp only [← ha,a.played,Option.getD_some, Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨hl,hh,_⟩ := endpoint_error dep la c hk p r a
    have hw := (abs_nonneg _).trans ((ProbeBand.endpoint_le dep la c hk p r a).trans_eq
      (ProbeBand.atSlot_eq dep la c hk p r a).symm)
    have hw' := ProbeBand.width_le dep la c (kn := kn) p r n
    rw [ProbeBand.width_eq dep la c hk p r (Nat.find_spec hc)
      (fun j hj => Nat.find_min hc hj),← ha] at hw'
    have hm : ProbeBand.atSlot dep la c hk p r a.k ≤ peak :=
      (le_max_right ..).trans (hw'.trans (single_le_sum
        (f := fun j => max 0 (startupClockError cfg tp j))
        (fun _ _ => le_max_left ..) (mem_univ r)))
    have he := (Real.exp_pos maxClockLogRate).le
    have hd : 0 ≤ E - 1 := sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
    refine ⟨⟨hl,hh⟩, ?_⟩
    unfold uncertainty
    rw [maxClockLogRateK_eq]
    change 0 ≤ E * (_ + (E-1)*|_|) + P ∧ E * (_ + (E-1)*|_|) + P ≤ E * (_ + (E-1)*|_|) + P
    rw [abs_of_nonneg hl, abs_of_nonneg (hl.trans hh)]
    exact ⟨add_nonneg (mul_nonneg he (add_nonneg hw (mul_nonneg hd hl))) (div_nonneg he dep.rate_pos.le),
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hm (mul_le_mul_of_nonneg_left hh hd)) he) le_rfl⟩
  · contradiction

omit [DecidableEq H] [Fintype H] pop in
private theorem center_le {m : ℝ} (hm : 0 ≤ m) (xs : List (Option (ℝ × ℝ)))
    (hx : ∀ z u, some (z,u) ∈ xs → z ∈ Set.Icc 0 m) : center xs ∈ Set.Icc 0 m := by
  let step := fun (a : ℝ × ℕ) (x : Option (ℝ × ℝ)) => match x with
    | none => a
    | some (z, _) => (sAdd a.1 z, a.2 + 1)
  have hb (a : ℝ × ℕ) (ha : a.1 ∈ Set.Icc 0 (a.2 * m)) :
      let b := xs.foldl step a
      b.1 ∈ Set.Icc 0 (b.2 * m) := by
    induction xs generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      refine ih (fun z u h => hx z u (List.mem_cons_of_mem _ h)) (step a x) ?_
      rcases x with _ | ⟨z,u⟩
      · exact ha
      obtain ⟨hl,hh⟩ := hx z u (List.mem_cons_self ..)
      change a.1 + z ∈ Set.Icc 0 (((a.2 + 1 : ℕ) : ℝ) * m)
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact ⟨add_nonneg ha.1 hl,add_le_add ha.2 hh⟩
  let b := xs.foldl step (s0,0)
  have h := hb (0,0) (by simp)
  have hp : (0 : ℝ) < (max 1 b.2 : ℕ) := by exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 b.2))
  have eq : center xs = b.1 / ((max 1 b.2 : ℕ) : ℝ) := by
    unfold center
    refine congrArg (fun v : ℝ × ℕ => v.1 / ((max 1 v.2 : ℕ) : ℝ)) ?_
    unfold b
    congr 1
    funext a x
    rcases x with _ | ⟨z,u⟩ <;> rfl
  rw [eq]
  change b.1 / ((max 1 b.2 : ℕ) : ℝ) ∈ Set.Icc 0 m
  refine ⟨div_nonneg h.1 hp.le, (div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm]
  exact h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) hm)

omit [Fintype H] pop in
private theorem cap_nonneg : 0 ≤ cap := by
  unfold uncertainty
  rw [maxClockLogRateK_eq]
  have hd : 0 ≤ E - 1 := sub_nonneg.mpr (Real.one_le_exp (by unfold maxClockLogRate; norm_num))
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (sum_nonneg (fun _ _ => le_max_left ..)) (mul_nonneg hd (abs_nonneg _))))
      (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)

local notation "ceiling" => (guard) + (cap)

private theorem term_bounds (n : ℕ) :
    |(termsAt p r n).1| ≤ ceiling ∧ (termsAt p r n).2.1 ≤ ceiling ∧
    |(termsAt p r n).2.2| ≤ ceiling + |(W).target n| := by
  have hg := add_nonneg hk.maxLat_pos.le hk.lqrClampDur_pos.le
  have hm := add_nonneg hg (cap_nonneg dep la c (kn := kn))
  let x := reference dep la c hk p n
  have hb : x ∈ Set.Icc 0 (guard) := by
    refine center_le hg _ (fun z u h => ?_)
    obtain ⟨j,_,hj⟩ := List.mem_map.mp h
    exact (sample_bounds dep la c hk p j n hj).1
  unfold terms
  cases he : point p r n with
  | none =>
    change |(0 : ℝ)| ≤ _ ∧ 0 ≤ _ ∧ |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact ⟨hm,hm,add_nonneg hm (abs_nonneg _)⟩
  | some v =>
    obtain ⟨z,u⟩ := v
    obtain ⟨hz,hu⟩ := sample_bounds dep la c hk p r n he
    change |(|z-x| + u)| ≤ _ ∧ max 0 z + u ≤ _ ∧ |(|z - (W).target n| + u)| ≤ _
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hu.1), max_eq_right hz.1,
      abs_of_nonneg (add_nonneg (abs_nonneg _) hu.1),add_right_comm (guard) (cap)]
    refine ⟨add_le_add (abs_sub_le_iff.mpr ⟨?_,?_⟩) hu.2, add_le_add hz.2 hu.2,
      add_le_add ((abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hz.1]; exact hz.2) le_rfl)) hu.2⟩
    · exact (sub_le_self _ hb.1).trans hz.2
    · exact (sub_le_self _ hz.1).trans hb.2

omit [DecidableEq H] [Fintype H] pop in
private theorem mean_le (hR : 0 < R) {x : Fin R → ℝ} {m : ℝ} (hx : ∀ j, x j ≤ m) :
    (R : ℝ)⁻¹ * ∑ j, x j ≤ m := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← div_eq_inv_mul, div_le_iff₀ hr, mul_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => hx j)

omit [DecidableEq H] [Fintype H] pop in
private theorem rms_le (hR : 0 < R) {x : Fin R → ℝ} {m : ℝ} (hx : ∀ j, |x j| ≤ m) :
    (rms x)^2 ≤ m^2 := by
  rw [rms_sq]
  refine mean_le hR (fun j => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2

omit [Fintype H] in
private theorem target_bound :
    FrameBound dep (fun ω n => |(unifiedWorld dep ω).target n|)
      (E * Real.sqrt (targetCenteredSq 0)) := by
  refine ⟨mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _), ?_⟩
  refine (longRun_accruedFrames_le_of_tail_uniform dep
    (f := fun ω n => ENNReal.ofReal (|(unifiedWorld dep ω).target n|^2))
    (C_cap := 0) (q := ENNReal.ofReal (targetCenteredSq 0))
    ?_ ENNReal.zero_ne_top 0 (fun _ _ h => False.elim (Nat.not_lt_zero _ h)) ?_).trans ?_
  · exact fun i => (((unifiedWorld_measurableWorld dep).target i).abs.pow_const 2).ennreal_ofReal
  · intro n _
    rw [← targetCenteredSq_capture dep n 0]
    simp only [sq_abs,zero_sub,neg_sq,le_refl]
  · rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, two_mul, Real.exp_add, ← sq]
    rw [Real.sq_sqrt']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _))

omit [Fintype H] in
private theorem accrual_mono {f g : UnifiedSpace H R → ℕ → ℝ}
    (h : ∀ ω i, f ω i ≤ g ω i) : accrual dep f ≤ accrual dep g := by
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono
    (fun i => ENNReal.ofReal_le_ofReal (h ω i)) T

/-- The target is unbounded. Only its prior second moment is needed
for finiteness, even when coverage depends on the target itself. -/
theorem finite (hR : 0 < R) :
    spreadSq dep la c hk ≠ ⊤ ∧ meanDelay dep la c hk ≠ ⊤ ∧ trackingSq dep la c hk ≠ ⊤ := by
  have hm := add_nonneg (add_nonneg hk.maxLat_pos.le hk.lqrClampDur_pos.le)
    (cap_nonneg dep la c (kn := kn))
  have hc : FrameBound dep (fun _ _ => ceiling) (ceiling) :=
    FrameBound.static hm (by rw [lintegral_const,measure_univ,mul_one])
  have ht := hc.add (target_bound dep) (fun _ => measurable_const)
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hc.2),
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ (Charge.const (dep := dep) hm).bound),
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ ht.2)⟩
  · exact accrual_mono dep fun ω n => rms_le hR (fun j => (term_bounds dep la c hk ω j n).1)
  · exact accrual_mono dep fun ω n => mean_le hR fun j => (term_bounds dep la c hk ω j n).2.1
  · exact accrual_mono dep fun ω n => rms_le hR (fun j => (term_bounds dep la c hk ω j n).2.2)

/-- Use the error at the first crossing of this frame. The true delay
enters the loss analysis only. The controller sees the right endpoint's
local estimate, never this error or the other receivers' estimates. -/
def matched (n : ℕ) : ℝ × ℝ × ℝ :=
  let estimate := match (W).playTime F r n, point p r n with
    | some t, some (z,_) => some (z, |t - (W).source.capture n - z|)
    | _, _ => none
  widths (reference dep la c hk p n) ((W).target n) estimate

local notation "atFrame" => matched dep la c hk

/-- Before averaging, the same realization pays for both the offset
of the playback estimate and its clock error. The probe bound is still
available for each term, including the selected endpoint. -/
theorem matched_le (n : ℕ) :
    let x := atFrame p r n
    let y := termsAt p r n
    x.1 ∈ Set.Icc 0 (dev r p n + y.1) ∧
    x.2.1 ∈ Set.Icc 0 (dev r p n + y.2.1) ∧
    x.2.2 ∈ Set.Icc 0 (dev r p n + y.2.2) := by
  have hd : 0 ≤ dev r p n := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  unfold matched terms
  cases ht : (W).playTime F r n with
  | none =>
    cases he : point p r n with
    | none =>
      change (0 : ℝ) ∈ Set.Icc 0 (dev r p n + 0) ∧ _
      exact ⟨⟨le_rfl,add_nonneg hd le_rfl⟩,⟨le_rfl,add_nonneg hd le_rfl⟩,
        ⟨le_rfl,add_nonneg hd le_rfl⟩⟩
    | some v =>
      obtain ⟨z,u⟩ := v
      have hu := (sample_bounds dep la c hk p r n he).2.1
      exact ⟨⟨le_rfl,add_nonneg hd (add_nonneg (abs_nonneg _) hu)⟩,
        ⟨le_rfl,add_nonneg hd (add_nonneg (le_max_left ..) hu)⟩,
        ⟨le_rfl,add_nonneg hd (add_nonneg (abs_nonneg _) hu)⟩⟩
  | some t =>
    obtain ⟨z,u,h,he⟩ := error dep la c hk p r ht
    rw [h]
    have aux {a : ℝ} (ha : 0 ≤ a) :
        a + |t - (W).source.capture n - z| ∈ Set.Icc 0 (dev r p n + (a + u)) :=
      ⟨add_nonneg ha (abs_nonneg _), (add_le_add le_rfl he).trans_eq (add_left_comm ..)⟩
    exact ⟨aux (abs_nonneg _),aux (le_max_left ..),aux (abs_nonneg _)⟩

private theorem at_play {n : ℕ} {t : ℝ} (ht : (W).playTime F r n = some t) :
    |t - ((W).source.capture n + reference dep la c hk p n)| ≤ (atFrame p r n).1 ∧
    t - (W).source.capture n ≤ (atFrame p r n).2.1 ∧
    |t - (W).source.capture n - (W).target n| ≤ (atFrame p r n).2.2 := by
  obtain ⟨z,u,h,_⟩ := error dep la c hk p r ht
  unfold matched
  rw [ht,h]
  let e := t - (W).source.capture n - z
  change |t - ((W).source.capture n + reference dep la c hk p n)| ≤
    |z - reference dep la c hk p n| + |e| ∧
    _ ≤ max 0 z + |e| ∧ _ ≤ |z - (W).target n| + |e|
  rw [← sub_sub]
  refine ⟨(abs_sub_le _ z _).trans_eq (add_comm ..), ?_, (abs_sub_le _ z _).trans_eq (add_comm ..)⟩
  exact (sub_le_iff_le_add'.mp (le_abs_self e)).trans (add_le_add (le_max_right ..) le_rfl)

def matchedSpread (n : ℕ) : ℝ := (rms fun j => (atFrame p j n).1)^2
def matchedDelay (n : ℕ) : ℝ := (R : ℝ)⁻¹ * ∑ j, (atFrame p j n).2.1
def matchedTracking (n : ℕ) : ℝ := (rms fun j => (atFrame p j n).2.2)^2

private theorem spread_le (hR : 0 < R) (i : ℕ) :
    (W).syncCost F i ≤ ENNReal.ofReal (matchedSpread dep la c hk p i) := by
  rw [matchedSpread, rms_sq_eq hR]
  refine syncCost_le_avg_sq_dev (W) F i ((W).source.capture i + reference dep la c hk p i)
    _ (fun _ => sq_nonneg _) (fun j t ht => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (at_play dep la c hk p j ht).1 _

private theorem tracking_le (hR : 0 < R) (i : ℕ) :
    (W).trackingCost F i ≤ ENNReal.ofReal (matchedTracking dep la c hk p i) := by
  rw [matchedTracking, rms_sq_eq hR]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  unfold World.trackingAt World.latency
  cases ht : (W).playTime F j i with
  | none => exact zero_le
  | some t =>
    dsimp only [Option.map_some]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (at_play dep la c hk p j ht).2.2 _

private theorem latency_le (hR : 0 < R) (i : ℕ) :
    (W).latencyCost F i ≤ ENNReal.ofReal (matchedDelay dep la c hk p i) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hn (j) := (matched_le dep la c hk p j i).2.1.1
  rw [matchedDelay, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  unfold World.latencyAt World.latency
  cases ht : (W).playTime F j i with
  | none => exact zero_le
  | some t => exact ENNReal.ofReal_le_ofReal (at_play dep la c hk p j ht).2.1

private theorem delay_cap (hR : 0 < R) (i : ℕ) :
    ENNReal.ofReal (matchedDelay dep la c hk p i) ≤
      ENNReal.ofReal (D p i) + ENNReal.ofReal (late dep la c hk p i) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    (matched_le dep la c hk p j i).2.1.2) (by positivity)) ?_
  rw [sum_add_distrib,mul_add]
  exact add_le_add (mean_le_rms hR _) le_rfl

omit [DecidableEq H] [Fintype H] pop in
private theorem sq_cap (u v x : Fin R → ℝ) (h : ∀ j, x j ∈ Set.Icc 0 (u j + v j)) :
    rms x ^ 2 ≤ (rms u + rms v)^2 := by
  refine le_trans ?_ (rms_add u v)
  rw [rms_sq,rms_sq]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => pow_le_pow_left₀ (h j).1 (h j).2 2) (by positivity)

include hk in
/-- Duration-weighted mean charge for device error, including the
zero-noise limit. -/
private theorem device_mean (hR : 0 < R) :
    Charge dep (fun ω n => ENNReal.ofReal (D ω n)) (Real.sqrt B) := by
  have hd := norm_bound dep la c hk hR
  have hm := norm_meas dep la c (kn := kn)
  refine ⟨hd.1,fun n => (hm n).ennreal_ofReal, ofReal_le_of_forall_pos hd.1 fun ε hε => ?_⟩
  exact (Charge.of_rms (u := D)
    ⟨add_nonneg hd.1 hε.le, hd.2.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hd.1 (le_add_of_nonneg_right hε.le) _))⟩ hm
    (add_pos_of_nonneg_of_pos hd.1 hε)).bound

include hk in
private theorem quadratic (hR : 0 < R) (g : UnifiedSpace H R → ℕ → ℝ)
    (hg : accrual dep (fun ω n => (g ω n)^2) ≠ ⊤)
    (f : UnifiedSpace H R → ℕ → ℝ)
    (hf : ∀ ω i, f ω i ≤ (D ω i + g ω i)^2) :
    accrual dep f ≤ ENNReal.ofReal (ProbeBand.sync B (accrual dep (fun ω n => (g ω n)^2)).toReal) := by
  let y := (accrual dep (fun ω n => (g ω n)^2)).toReal
  have hb : FrameBound dep g (Real.sqrt y) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (show 0 ≤ y from ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hg]
    exact le_rfl
  have h := (norm_bound dep la c hk hR).add hb (norm_meas dep la c)
  change accrual dep f ≤ ENNReal.ofReal ((Real.sqrt B + Real.sqrt y) * (Real.sqrt B + Real.sqrt y))
  rw [← sq]
  exact (accrual_mono dep hf).trans h.2

private theorem linear (hR : 0 < R) :
    accrual dep (matchedDelay dep la c hk) ≤
      ENNReal.ofReal (Real.sqrt B + (meanDelay dep la c hk).toReal) := by
  have hd := device_mean dep la c hk hR
  let f := fun ω n => ENNReal.ofReal (D ω n)
  let g := fun ω n => ENNReal.ofReal (late dep la c hk ω n)
  have he (ω : UnifiedSpace H R) (T : Time) :
      (unifiedWorld dep ω).accruedFrames (fun n => f ω n + g ω n) T =
        (unifiedWorld dep ω).accruedFrames (f ω) T + (unifiedWorld dep ω).accruedFrames (g ω) T := by
    simpa only [one_mul] using
      ((unifiedWorld dep ω).accruedFrames_weighted 1 1 (f ω) (g ω) T).symm
  rw [ENNReal.ofReal_add hd.nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (finite dep la c hk hR).2.1]
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hd.bound (le_refl (meanDelay dep la c hk))))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (hd.meas_acc T)]
  refine lintegral_mono fun ω => ?_
  exact ((unifiedWorld dep ω).accruedFrames_mono (delay_cap dep la c hk ω hR) T).trans_eq (he ω T)

local notation "ws" => EvalWeights.ofWeights c
local notation "values" => charges ws B (ENNReal.toReal (spreadSq dep la c hk))
  (ENNReal.toReal (meanDelay dep la c hk)) (ENNReal.toReal (trackingSq dep la c hk))

/-- The previous probe and device envelope remains a symbolic upper
bound, even when the actual errors are unavailable. -/
def probeRate : ℝ≥0∞ :=
  ENNReal.ofReal ((values).1 + (values).2.1 + (values).2.2)

local notation "syncM" => accrual dep (matchedSpread dep la c hk)
local notation "delayM" => accrual dep (matchedDelay dep la c hk)
local notation "trackM" => accrual dep (matchedTracking dep la c hk)

/-- Price a first-cover error only where it occurs. In the square,
keep its product with the offset of the estimate on the same frame.
The prior integral precedes the time limit. -/
def timingRate : ℝ≥0∞ :=
  c.sync * syncM + c.latency * delayM + c.tracking * trackM

private theorem caps (hR : 0 < R) :
    syncM ≤ ENNReal.ofReal (ProbeBand.sync B (spreadSq dep la c hk).toReal) ∧
    delayM ≤ ENNReal.ofReal (Real.sqrt B + (meanDelay dep la c hk).toReal) ∧
    trackM ≤ ENNReal.ofReal (ProbeBand.sync B (trackingSq dep la c hk).toReal) := by
  obtain ⟨fs,_,ft⟩ := finite dep la c hk hR
  refine ⟨quadratic dep la c hk hR _ fs _ ?_,linear dep la c hk hR,
    quadratic dep la c hk hR _ ft _ ?_⟩
  · exact fun ω i => sq_cap _ _ _ (fun j => (matched_le dep la c hk ω j i).1)
  · exact fun ω i => sq_cap _ _ _ (fun j => (matched_le dep la c hk ω j i).2.2)

theorem timingRate_le_probe (hR : 0 < R) :
    timingRate dep la c hk ≤ probeRate dep la c hk := by
  obtain ⟨hs,hl,ht⟩ := caps dep la c hk hR
  refine (add_le_add (add_le_add (mul_le_mul_right hs (c.sync : ℝ≥0∞))
    (mul_le_mul_right hl (c.latency : ℝ≥0∞))) (mul_le_mul_right ht (c.tracking : ℝ≥0∞))).trans_eq ?_
  have hx (x : ℝ) : 0 ≤ ProbeBand.sync B x := mul_self_nonneg _
  have hy := add_nonneg (Real.sqrt_nonneg B) (ENNReal.toReal_nonneg (a := meanDelay dep la c hk))
  change _ = ENNReal.ofReal ((c.sync : ℝ) * ProbeBand.sync B (spreadSq dep la c hk).toReal +
    (c.latency : ℝ) * (Real.sqrt B + (meanDelay dep la c hk).toReal) +
    (c.tracking : ℝ) * ProbeBand.sync B (trackingSq dep la c hk).toReal)
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg c.sync.coe_nonneg (hx _))
      (mul_nonneg c.latency.coe_nonneg hy)) (mul_nonneg c.tracking.coe_nonneg (hx _)),
    ENNReal.ofReal_add (mul_nonneg c.sync.coe_nonneg (hx _)) (mul_nonneg c.latency.coe_nonneg hy),
    ENNReal.ofReal_mul c.sync.coe_nonneg, ENNReal.ofReal_mul c.latency.coe_nonneg,
    ENNReal.ofReal_mul c.tracking.coe_nonneg]
  simp only [ENNReal.ofReal_coe_nnreal]

variable (kn) in
def bill (n : ℕ) : ℝ≥0∞ :=
  c.sync * (W).syncCost F n + c.latency * (W).latencyCost F n + c.tracking * (W).trackingCost F n

omit [Fintype H] in
private theorem from_accrual {f : UnifiedSpace H R → ℕ → ℝ≥0∞}
    {g : UnifiedSpace H R → ℕ → ℝ} {x : ℝ}
    (hg : accrual dep g ≤ ENNReal.ofReal x)
    (hm : ∀ i, Measurable fun ω => f ω i)
    (hf : ∀ ω i, f ω i ≤ ENNReal.ofReal (g ω i)) :
    Charge dep f (accrual dep g).toReal := by
  refine ⟨ENNReal.toReal_nonneg,hm,?_⟩
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg)]
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (hf ω) T

variable (kn) in
/-- Synchronization of the actual first crossings with their random
durations. The pair analysis below supplies its expected price. -/
def syncRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
    ((unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la)) t ∂unifiedMeasure

theorem syncRate_le (hR : 0 < R) : syncRate dep la c kn ≤ syncM := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono
    (spread_le dep la c hk ω hR) t

private theorem bill_bound (hR : 0 < R) :
    Charge dep (bill dep la c kn)
      ((c.sync : ℝ) * (syncRate dep la c kn).toReal + (c.latency : ℝ) * (delayM).toReal +
        (c.tracking : ℝ) * (trackM).toReal) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := unifiedWorld_measurableWorld dep
  obtain ⟨s, x, hs, hx, he⟩ := measurable_codedPlays_of_world hw
    (unifiedTightSolution_codedMeasurable dep la c kn) la
  have h (ω) : (S).plays (unifiedWorld dep ω) la = playsSG s x ω :=
    funext fun j => funext (he ω j)
  obtain ⟨fs,fl,ft⟩ := caps dep la c hk hR
  have hs' : Charge dep (fun ω => (unifiedWorld dep ω).syncCost
      ((S).plays (unifiedWorld dep ω) la)) (syncRate dep la c kn).toReal := by
    refine ⟨ENNReal.toReal_nonneg,by simp_rw [h]; exact measurable_syncCost_gen hw hs hx,?_⟩
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((syncRate_le dep la c hk hR).trans fs))]
    exact le_rfl
  have hl := from_accrual dep fl (by simp_rw [h]; exact measurable_latencyCost_gen hw hs hx)
    (fun ω => latency_le dep la c hk ω hR)
  have ht := from_accrual dep ft (by simp_rw [h]; exact measurable_trackingCost_gen hw hs hx)
    (fun ω => tracking_le dep la c hk ω hR)
  have total := ((hs'.scale c.sync.coe_nonneg).add
    (hl.scale c.latency.coe_nonneg)).add (ht.scale c.tracking.coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at total
  exact total

/-- Substitute a synchronization allowance without changing the latency
or tracking analysis. Both still refer to the same first crossings. -/
theorem timing_of_sync (hR : 0 < R) {s : ℝ≥0∞} (hsync : syncRate dep la c kn ≤ s) :
    TimingBound dep la c kn (c.sync * s + c.latency * delayM + c.tracking * trackM) := by
  have h := bill_bound dep la c hk hR
  refine ⟨fun t ω => (unifiedWorld dep ω).accruedFrames (bill dep la c kn ω) t,
    h.meas_acc, ?_, h.bound.trans ?_⟩
  · intro ω T w f
    rw [World.accruedFrames_weighted, ← one_mul (w.accruedFrames _ T), World.accruedFrames_weighted]
    simp only [one_mul]
    exact le_rfl
  · obtain ⟨hs,hl,ht⟩ := caps dep la c hk hR
    have h₁ := mul_nonneg c.sync.coe_nonneg (ENNReal.toReal_nonneg (a := syncRate dep la c kn))
    have h₂ := mul_nonneg c.latency.coe_nonneg (ENNReal.toReal_nonneg (a := delayM))
    have h₃ := mul_nonneg c.tracking.coe_nonneg (ENNReal.toReal_nonneg (a := trackM))
    rw [ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃, ENNReal.ofReal_add h₁ h₂,
      ENNReal.ofReal_mul c.sync.coe_nonneg, ENNReal.ofReal_mul c.latency.coe_nonneg,
      ENNReal.ofReal_mul c.tracking.coe_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((syncRate_le dep la c hk hR).trans hs)),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)]
    simp only [ENNReal.ofReal_coe_nnreal]
    exact add_le_add (add_le_add (mul_le_mul_right hsync _) le_rfl) le_rfl

/-- The same timing price enters the settled Bellman debit and the
joint savings bound. No error is charged for unplayed frames. -/
theorem timing_bounds (hR : 0 < R) :
    TimingBound dep la c kn (timingRate dep la c hk) :=
  timing_of_sync dep la c hk hR (syncRate_le dep la c hk hR)

variable (kn) in
/-- Only the device moment is taken out of the playback balance.
The two ratios are free analysis parameters, independent of the policy. -/
def deviceRate (a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (deviceCharge ws a b (Real.sqrt B))

include hk in
private theorem device_bill_bound (hR : 0 < R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Charge dep (fun ω i => deviceBill c a b (D ω i)) (deviceCharge ws a b (Real.sqrt B)) := by
  have hs := Charge.of_sq (norm_bound dep la c hk hR) (norm_meas dep la c (kn := kn))
  have h := ((((hs.scale (by positivity : 0 ≤ 1+a)).scale c.sync.coe_nonneg).add
    ((device_mean dep la c hk hR).scale c.latency.coe_nonneg)).add
      ((hs.scale (by positivity : 0 ≤ 1+b)).scale c.tracking.coe_nonneg))
  simp only [ENNReal.ofReal_coe_nnreal, sq (Real.sqrt B)] at h
  exact h

/-- Scale the spread only on frames with a listening pair. Keep the
room denominator, including speakers that miss this frame. -/
def sharedSpread (i : ℕ) : ℝ :=
  rms fun j => ProbeGrid.factor dep la c kn p i * (termsAt p j i).1

/-- This is the per-frame multiplier used by the native evaluator. -/
theorem sharedSpread_sq (i : ℕ) :
    (sharedSpread dep la c hk p i)^2 =
      ProbeGrid.syncShare R (ProbeGrid.active dep la c kn p i).card *
        (spread dep la c hk p i)^2 := by
  rw [sharedSpread, spread, rms_sq, rms_sq]
  simp only [mul_pow, ProbeGrid.factor, Real.sq_sqrt (ProbeGrid.syncShare_mem _).1, ← mul_sum]
  exact mul_left_comm ..

omit [Fintype H] in
private theorem common_spread_le (hR : 0 < R) (i : ℕ) (mid : ℝ) (e : Fin R → ℝ)
    (hs : ∀ j t, (W).playTime F j i = some t →
      |t - ((W).source.capture i + mid)| ≤ dev j p i + e j) :
    (W).syncCost F i ≤ ENNReal.ofReal
      ((D p i + rms fun j => ProbeGrid.factor dep la c kn p i * e j)^2) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (rms_add (fun j => dev j p i)
    (fun j => ProbeGrid.factor dep la c kn p i * e j)))
  refine ProbeGrid.sync_le_shared _ _ i hR ((W).source.capture i + mid) _ fun j t ht => ?_
  refine (mul_le_mul_of_nonneg_left (hs j t ht) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  have hd : 0 ≤ dev j p i := by unfold deviceRead; positivity
  exact add_le_add (mul_le_of_le_one_left hd (ProbeGrid.factor_le_one dep la c kn p i)) le_rfl

local notation "adjusted" j:max => adjustedSample dep la c hk p j (ProbeBand.slotAdjustment dep la c hk p j)

def adjustedCenter (i : ℕ) :=
  center ((List.finRange R).map fun j => (adjusted j) i)

def adjustedWidth (i : ℕ) (j : Fin R) :=
  (widths (adjustedCenter dep la c hk p i) ((W).target i) ((adjusted j) i)).1

/-- Each candidate price uses a common reference over the whole room.
Take their minimum only after summing speakers on this frame. -/
def refinedSpread (i : ℕ) : ℝ :=
  min (sharedSpread dep la c hk p i)
    (rms fun j => ProbeGrid.factor dep la c kn p i * adjustedWidth dep la c hk p i j)

/-- The evaluator uses the listener fraction once, after comparing
the two mean squares. Only jointly covered frames contribute. -/
theorem refinedSpread_sq (i : ℕ) :
    (refinedSpread dep la c hk p i)^2 =
      ProbeGrid.syncShare R (ProbeGrid.active dep la c kn p i).card *
        min ((spread dep la c hk p i)^2) ((rms (adjustedWidth dep la c hk p i))^2) := by
  have sqmin (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (min x y)^2 = min (x^2) (y^2) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hx h _)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hy h _)]
  rw [refinedSpread, sqmin, sharedSpread_sq, mul_min_of_nonneg _ _ (ProbeGrid.syncShare_mem _).1]
  case hx => exact Real.sqrt_nonneg _
  case hy => exact Real.sqrt_nonneg _
  refine congrArg (min _) ?_
  rw [rms_sq, rms_sq]
  simp only [mul_pow, ProbeGrid.factor, Real.sq_sqrt (ProbeGrid.syncShare_mem _).1, ← mul_sum]
  exact mul_left_comm ..

/-- Averaging with the actual capture durations preserves the improvement.
The synchronization term therefore has finite long-run rate even when
the receiver's clock error and the set of covered frames are dependent. -/
theorem refinedSpread_rate_le (hR : 0 < R) :
    let old := accrual dep (fun ω i => (sharedSpread dep la c hk ω i)^2)
    let new := accrual dep (fun ω i => (refinedSpread dep la c hk ω i)^2)
    new ≤ old ∧ old ≤ spreadSq dep la c hk ∧ new ≠ ⊤ := by
  intro old new
  have h₁ : new ≤ old := by
    refine accrual_mono dep fun ω i => ?_
    rw [refinedSpread_sq, sharedSpread_sq]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (ProbeGrid.syncShare_mem _).1
  have h₂ : old ≤ spreadSq dep la c hk := by
    refine accrual_mono dep fun ω i => ?_
    rw [sharedSpread_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (ProbeGrid.syncShare_mem _).2
  exact ⟨h₁,h₂,ne_top_of_le_ne_top (finite dep la c hk hR).1 (h₁.trans h₂)⟩

theorem refined_spread_le (hR : 0 < R) (i : ℕ) :
    (W).syncCost F i ≤ ENNReal.ofReal ((D p i + refinedSpread dep la c hk p i)^2) := by
  unfold refinedSpread
  rcases min_choice (sharedSpread dep la c hk p i)
    (rms fun j => ProbeGrid.factor dep la c kn p i * adjustedWidth dep la c hk p i j) with h|h <;> rw [h]
  · exact common_spread_le dep la c p hR i (reference dep la c hk p i) (fun j => (termsAt p j i).1)
      fun j _ ht => (at_play dep la c hk p j ht).1.trans (matched_le dep la c hk p j i).1.2
  refine common_spread_le dep la c p hR i (adjustedCenter dep la c hk p i)
    (adjustedWidth dep la c hk p i) fun j t ht => ?_
  obtain ⟨z,u,he,hz⟩ := adjusted_error dep la c hk p j ht
  rw [adjustedWidth, he, ← sub_sub]
  change _ ≤ dev j p i + (|z - adjustedCenter dep la c hk p i| + u)
  refine (abs_sub_le _ z _).trans ((add_le_add hz le_rfl).trans_eq ?_)
  ac_rfl

/-- The receiver's estimates and uncertainty at each first crossing.
The common center, coverage and source target are for scoring only. -/
def separateBill (a b : ℝ) (i : ℕ) : ℝ≥0∞ :=
  let z := readingCharges ws a b ((refinedSpread dep la c hk p i)^2)
    (late dep la c hk p i) ((tracking dep la c hk p i)^2)
  ENNReal.ofReal z.1 + ENNReal.ofReal z.2.1 + ENNReal.ofReal z.2.2

private theorem separate_bill_le (hR : 0 < R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    bill dep la c kn p i ≤ deviceBill c a b (D p i) + separateBill dep la c hk p a b i := by
  have hs := (refined_spread_le dep la c hk p hR i).trans (ProbeBand.split_square ha _ _)
  have ht := (tracking_le dep la c hk p hR i).trans ((ENNReal.ofReal_le_ofReal
    (sq_cap (fun j => dev j p i) (fun j => (termsAt p j i).2.2) (fun j => (atFrame p j i).2.2)
      (fun j => (matched_le dep la c hk p j i).2.2))).trans
    (ProbeBand.split_square hb (D p i) (tracking dep la c hk p i)))
  have hl := (latency_le dep la c hk p hR i).trans (delay_cap dep la c hk p hR i)
  refine (add_le_add (add_le_add (mul_le_mul_right hs (c.sync : ℝ≥0∞))
    (mul_le_mul_right hl (c.latency : ℝ≥0∞))) (mul_le_mul_right ht (c.tracking : ℝ≥0∞))).trans_eq ?_
  have hr {x : ℝ} (hx : 0 < x) : 0 ≤ ProbeBand.receiverPart x (1 : ℝ) := by
    change 0 ≤ (1 + 1/x) * 1
    positivity
  change _ = deviceBill c a b (D p i) +
    (ENNReal.ofReal ((c.sync : ℝ) * ProbeBand.receiverPart a 1 * (refinedSpread dep la c hk p i)^2) +
     ENNReal.ofReal ((c.latency : ℝ) * late dep la c hk p i) +
     ENNReal.ofReal ((c.tracking : ℝ) * ProbeBand.receiverPart b 1 * (tracking dep la c hk p i)^2))
  rw [mul_assoc (c.sync : ℝ), mul_assoc (c.tracking : ℝ), ENNReal.ofReal_mul c.sync.coe_nonneg,
    ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ENNReal.ofReal_mul (hr ha), ENNReal.ofReal_mul (hr hb)]
  simp only [ENNReal.ofReal_coe_nnreal, mul_add, deviceBill]
  ac_rfl

section Ranges
variable (q : Fin R → ℕ → ℝ × ℝ)

variable (kn) in
private def coversError : Prop :=
  ∀ (j : Fin R) {n : ℕ} (a : PlayedEndpoint (S) (W) la j n),
    |ProbeBand.signedError dep la c p j a + (q j a.k).1| ≤ (q j a.k).2

def heardRange (i : ℕ) (j : Fin R) : Option (ℝ × ℝ) :=
  ((W).playTime F j i).map fun _ =>
    let raw := (point p j i).getD (0,0)
    delayRange raw ((adjustedSample dep la c hk p j (q j) i).getD raw)

private theorem range_residual (hq : coversError dep la c kn p q) (i : ℕ) (j : Fin R) :
    ∃ e, |e| ≤ dev j p i ∧ PairPrice.fits (heardRange dep la c hk p q i j)
      (((W).latency F j i).map (· - e)) := by
  have hd : 0 ≤ dev j p i := by unfold deviceRead; positivity
  unfold World.latency heardRange
  cases ht : (W).playTime F j i with
  | none => exact ⟨0, by rw [abs_zero]; exact hd, trivial⟩
  | some t =>
    obtain ⟨z,u,he,hz⟩ := error dep la c hk p j ht
    obtain ⟨y,v,hs,hy⟩ := error_with dep la c hk p j (q j) (fun a => hq j a) ht
    simp only [he,hs,Option.getD_some,Option.map_some]
    exact delayRange_residual hd hz hy

def withPairs (a b : ℝ) (i : ℕ) (old : ℝ≥0∞) : ℝ≥0∞ :=
  if 2 ≤ R then min old (ENNReal.ofReal (Room.bound c a b ((W).target i)
    (heardRange dep la c hk p q i))) else old

private theorem withPairs_le (a b : ℝ) (i : ℕ) (old : ℝ≥0∞) :
    withPairs dep la c hk p q a b i old ≤ old := by
  unfold withPairs
  split
  · exact min_le_left ..
  exact le_rfl

private theorem bill_le_withPairs (hq : coversError dep la c kn p q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) {base : ℝ≥0∞}
    (old : bill dep la c kn p i ≤ deviceBill c a b (D p i) + base) :
    bill dep la c kn p i ≤ deviceBill c a b (D p i) + withPairs dep la c hk p q a b i base := by
  unfold withPairs
  split
  · next hr =>
    choose e hd he using range_residual dep la c hk p q hq i
    rw [← min_add_add_left]
    exact le_min old (Room.bill_le c (W) (F) i hr ha hb _ _ e hd he)
  exact old

end Ranges

local notation "localShifts" => (fun j => ProbeBand.slotAdjustment dep la c hk p j)
local notation "requestShifts" => (fun j => ProbeBand.offsetAtRequest dep la c hk p j)

/-- The timing budget using the two readings reconstructed from local events. -/
def localBill (a b : ℝ) (i : ℕ) : ℝ≥0∞ :=
  withPairs dep la c hk p localShifts a b i
    (separateBill dep la c hk p a b i)

/-- On each covered frame also allow the actual signed estimation error
at the request and the drift to output. The common device charge is
unchanged, so the minimum can be taken before summing over frames. -/
def readingBill (a b : ℝ) (i : ℕ) : ℝ≥0∞ :=
  withPairs dep la c hk p requestShifts a b i
    (localBill dep la c hk p a b i)

private theorem reading_bill_le (hR : 0 < R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : ℕ) :
    bill dep la c kn p i ≤ deviceBill c a b (D p i) + readingBill dep la c hk p a b i :=
  bill_le_withPairs dep la c hk p requestShifts
    (fun j {_} a => ProbeBand.offsetAtRequest_le dep la c hk p j a) ha hb i
    (bill_le_withPairs dep la c hk p localShifts
      (fun j {_} a => (ProbeBand.adjustment_le dep la c hk p j a).1) ha hb i
      (separate_bill_le dep la c hk p hR ha hb i))

def readingPrefix (a b : ℝ) (T : Time) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  (unifiedWorld dep ω).accruedFrames (readingBill dep la c hk ω a b) T

theorem readingPrefix_le_local (a b T : ℝ) :
    readingPrefix dep la c hk a b T p ≤
      (W).accruedFrames (localBill dep la c hk p a b) T :=
  (W).accruedFrames_mono (fun i => withPairs_le dep la c hk p
    requestShifts a b i _) T

/-- Both tests use the same heard frames, even for a partially
covered block or an output erased by a late callback. -/
theorem readingPrefix_le (a b T : ℝ) :
    readingPrefix dep la c hk a b T p ≤
      (W).accruedFrames (separateBill dep la c hk p a b) T := by
  exact (readingPrefix_le_local dep la c hk p a b T).trans
    ((W).accruedFrames_mono (fun i => withPairs_le dep la c hk p
      localShifts a b i _) T)

/-- A uniform finiteness bound for the receiver charge. Only the
target requires a prior moment. The controller comparison instead
uses the joint price and service credit on each realized prefix. -/
theorem reading_rate_le (hR : 0 < R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (longRun fun T => ∫⁻ ω, readingPrefix dep la c hk a b T ω ∂unifiedMeasure) ≤
      ENNReal.ofReal ((c.sync : ℝ) * (1 + 1/a) * (ceiling)^2 + (c.latency : ℝ) * (ceiling) +
        (c.tracking : ℝ) * (1 + 1/b) * ((ceiling) + E * Real.sqrt (targetCenteredSq 0))^2) := by
  have hm := add_nonneg (add_nonneg hk.maxLat_pos.le hk.lqrClampDur_pos.le)
    (cap_nonneg dep la c (kn := kn))
  have hc : FrameBound dep (fun _ _ => ceiling) (ceiling) :=
    FrameBound.static hm (by rw [lintegral_const,measure_univ,mul_one])
  have ht := hc.add (target_bound dep) (fun _ => measurable_const)
  have hs : 0 ≤ (c.sync : ℝ) * (1 + 1/a) := by positivity
  have hr : 0 ≤ (c.tracking : ℝ) * (1 + 1/b) := by positivity
  have sq := Charge.of_sq ht (fun i =>
    measurable_const.add ((unifiedWorld_measurableWorld dep).target i).abs)
  have capCharge := (((Charge.const (dep := dep) (sq_nonneg (ceiling))).scale hs).add
    ((Charge.const (dep := dep) hm).scale c.latency.coe_nonneg)).add (sq.scale hr)
  refine le_trans ?_ capCharge.bound
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right
    (lintegral_mono fun ω => (readingPrefix_le dep la c hk ω a b T).trans ?_) _)
  refine (unifiedWorld dep ω).accruedFrames_mono (fun i => ?_) T
  have h := fun j => term_bounds dep la c hk ω j i
  have hsync : (refinedSpread dep la c hk ω i)^2 ≤ (ceiling)^2 := by
    rw [refinedSpread_sq]
    refine (mul_le_of_le_one_left (le_min (sq_nonneg _) (sq_nonneg _))
      (ProbeGrid.syncShare_mem _).2).trans ?_
    exact (min_le_left ..).trans (rms_le hR (fun j => (h j).1))
  change ENNReal.ofReal ((c.sync : ℝ) * ((1 + 1/a) * 1) * _) +
    ENNReal.ofReal ((c.latency : ℝ) * _) +
    ENNReal.ofReal ((c.tracking : ℝ) * ((1 + 1/b) * 1) * _) ≤ _
  rw [mul_one, mul_one, ENNReal.ofReal_mul hs, ENNReal.ofReal_mul c.latency.coe_nonneg,
    ENNReal.ofReal_mul hr]
  exact add_le_add (add_le_add
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsync) _)
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mean_le hR (fun j => (h j).2.1))) _))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (rms_le hR (fun j => (h j).2.2))) _)

/-- On every prefix the receiver price and a measurable device charge
cover all three timing terms. Only the latter is averaged separately. -/
theorem reading_split (hR : 0 < R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ f : Time → UnifiedSpace H R → ℝ≥0∞, (∀ T, Measurable (f T)) ∧
      (longRun (fun T => ∫⁻ ω, f T ω ∂unifiedMeasure) ≤ deviceRate dep c kn a b) ∧
      ∀ T ω, let w := unifiedWorld dep ω
             let x := (S).plays w la
             c.sync * w.accruedFrames (w.syncCost x) T +
               c.latency * w.accruedFrames (w.latencyCost x) T +
               c.tracking * w.accruedFrames (w.trackingCost x) T ≤
               f T ω + readingPrefix dep la c hk a b T ω := by
  let g := fun ω i => deviceBill c a b (D ω i)
  have hd := device_bill_bound dep la c hk hR ha hb
  refine ⟨fun T ω => (unifiedWorld dep ω).accruedFrames (g ω) T, hd.meas_acc, hd.bound, ?_⟩
  intro T ω w x
  have he := w.accruedFrames_weighted 1 1 (g ω) (readingBill dep la c hk ω a b) T
  simp only [one_mul] at he
  unfold readingPrefix
  rw [he]
  refine le_trans (b := w.accruedFrames (bill dep la c kn ω) T) ?_
    (w.accruedFrames_mono (reading_bill_le dep la c hk ω hR ha hb) T)
  rw [World.accruedFrames_weighted, ← one_mul (w.accruedFrames _ T), World.accruedFrames_weighted]
  simp only [one_mul]
  exact le_rfl

end Moments

section Correction
open scoped Unisono.Spec.Streaming.RunMeasurable

/-- Replay the estimate from the post-request state. The callback has
already stored its origin and has left the sync and capture fields alone. -/
private def stored (k : ℕ) (x : ℝ) : ℝ :=
  let h := dep.host r
  let s := runTightHost cfg tp h ((requestView dep la c hk r k p).map toAlgEvent)
  let sp := stepAskedSyncPair cfg h s (assocGet s.outOrigin r 0)
  s.capRef.elim 0 fun a => delay dep.rate sp a.1 a.2.1 k x

private theorem stored_meas (k : ℕ) {x : UnifiedSpace H R → ℝ} (hx : Measurable x) :
    Measurable fun ω => stored dep la c hk ω r k (x ω) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let h := dep.host r
  let sp := fun ω =>
    let s := runTightHost cfg tp h ((requestView dep la c hk r k ω).map toAlgEvent)
    stepAskedSyncPair cfg h s (assocGet s.outOrigin r 0)
  have m := (measurable_delayFields cfg h r).comp
    ((measurable_tightState cfg tp h).comp (measurable_requestView dep la c hk r k))
  refine RunMeasurable.measurable_option_elim
    (h := fun ω (a : ℕ × ℝ × ℝ) =>
      delay dep.rate (sp ω) a.1 a.2.1 k (x ω)) (measurable_const (a := (0:ℝ))) ?_ m.snd
  have hr : Measurable fun q : UnifiedSpace H R × (ℕ × ℝ × ℝ) => (q.2.1 : ℝ) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp measurable_snd.fst
  exact ((m.fst.fst.comp measurable_fst).add
      ((m.fst.snd.comp measurable_fst).mul_const _)).sub
    (measurable_snd.snd.fst.add (((hx.comp measurable_fst).sub hr).mul_const _))

private theorem stored_eq {n : ℕ} (a : Endpoint n) :
    stored dep la c hk p r a.k a.x = atSlot dep la c hk p r a.k a.x := by
  let h := dep.host r
  let s := tightHostStateAt dep la c kn (W) la h a.m
  let orig := stepAskedOrig1 cfg tp s (((W).clock h).read (((W).speaker r).asked a.b))
    r (((W).speaker r).block a.b) (((W).speaker r).reported a.b)
  rw [atSlot_eq dep la c hk p r a,stored, ProbeBand.requestView_eq dep la c hk p r a,
    List.map_append,List.map_singleton]
  dsimp only
  rw [runTightHost_concat]
  change (s.capRef.elim 0 fun b =>
    delay dep.rate (stepAskedSyncPair cfg h s (assocGet (assocSet s.outOrigin r orig) r 0))
      b.1 b.2.1 a.k a.x) = _
  rw [assocGet_assocSet_self]
  change _ = match s.capRef with
    | some (ref,stamp,_) => delay dep.rate (stepAskedSyncPair cfg h s orig) ref stamp a.k a.x
    | none => 0
  cases s.capRef <;> rfl

variable (kn) in
/-- Actual delay and local estimate at the right endpoint of the first
cover. Both are zero on an uncovered frame. -/
def measured (n : ℕ) (ω : UnifiedSpace H R) : ℝ :=
  let w := unifiedWorld dep ω
  (w.latency ((S).plays w la) r n).getD 0

def estimate (n : ℕ) (ω : UnifiedSpace H R) : ℝ :=
  (sample dep la c hk ω r n).elim 0 Prod.fst

/-- Select the request responsible for the right endpoint of the first
crossing. Slot zero marks absence and cannot be a right endpoint.
Selection takes place only in the loss analysis. -/
def selectedRequest (n : ℕ) (ω : UnifiedSpace H R) :
    ℕ × List (Event H R (AlgMsg H R ℝ × CodedSend)) :=
  if h : ∃ k, Covers ((S).plays (unifiedWorld dep ω) la r) k n then
    let k := Nat.find h + 1
    (k, requestView dep la c hk r k ω)
  else (0,[])

private theorem covers_measurable (n k : ℕ) :
    MeasurableSet {ω | Covers ((S).plays (unifiedWorld dep ω) la r) k n} := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  obtain ⟨s,x,hs,hx,he⟩ := measurable_codedPlays_of_world
    (unifiedWorld_measurableWorld dep) (unifiedTightSolution_codedMeasurable dep la c kn) la
  have heq (ω) : (S).plays (unifiedWorld dep ω) la r = playsSG s x ω r := funext (he ω r)
  simp_rw [heq]
  exact measurableSet_covers_gen hs hx r n k

local notation "request" => selectedRequest dep la c hk r

private theorem selected_meas [MeasurableSpace H] [DiscreteMeasurableSpace H] (n : ℕ) :
    Measurable (request n) :=
  measurable_first (0,[]) (fun k ω => Covers ((S).plays (unifiedWorld dep ω) la r) k n)
    (covers_measurable dep la c (kn := kn) r n)
    (fun k ω => (k+1, requestView dep la c hk r (k+1) ω))
    (fun k => measurable_const.prodMk (measurable_requestView dep la c hk r (k+1)))

private theorem measurable_pair (n : ℕ) :
    Measurable (measured dep la c kn r n) ∧ Measurable (estimate dep la c hk r n) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := unifiedWorld_measurableWorld dep
  have hsol := unifiedTightSolution_codedMeasurable dep la c kn
  obtain ⟨s,x,_,hx,he⟩ := measurable_codedPlays_of_world hw hsol la
  let cov (k : ℕ) (ω : UnifiedSpace H R) := Covers ((S).plays (unifiedWorld dep ω) la r) k n
  have hm (k : ℕ) : MeasurableSet {ω | cov k ω} :=
    covers_measurable dep la c (kn := kn) r n k
  constructor
  · have ht := (measurable_playTime_of_world hw hsol la r n).sub (hw.capture n)
    have hc : MeasurableSet {ω | ∃ k, cov k ω} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion hm
    have hf : Measurable (fun ω => if ∃ k, cov k ω then
        ((unifiedWorld dep ω).playTime ((S).plays (unifiedWorld dep ω) la) r n).getD 0 -
          (unifiedWorld dep ω).source.capture n else 0) := Measurable.ite hc ht measurable_const
    convert hf using 1
    funext ω
    simp only [cov,measured,World.latency,World.playTime,playTime]
    split
    next h =>
      obtain ⟨a,b,ha,hb,_⟩ := Nat.find_spec h
      rw [ha,hb]
      rfl
    · rfl
  · convert measurable_first 0 cov hm (fun k ω => stored dep la c hk ω r (k+1) (x r (k+1) ω))
      (fun k => stored_meas dep la c hk r (k+1) (hx r (k+1))) using 1
    funext ω
    unfold estimate sample
    dsimp only [cov]
    split
    next h =>
      obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r ω (Nat.find_spec h)
        (fun j hj => Nat.find_min h hj) (.inr rfl)
      have hv := he ω r a.k
      rw [a.played,playsSG] at hv
      split at hv
      · simp only [← ha,a.played,Option.getD_some,← Option.some.inj hv,stored_eq dep la c hk ω r a]
        rfl
      · cases hv
    · rfl

local notation "Y" => measured dep la c kn r
local notation "Z" => estimate dep la c hk r

local notation "limit" => max (E / dep.rate) (tightSpeakerHardLatencyCap dep r kn)
local notation "horizon" => kn.maxLat + kn.lqrClampDur

omit [Fintype H] in
include hk in
private theorem measured_le (ω : UnifiedSpace H R) (n : ℕ) : |Y n ω| ≤ limit := by
  unfold measured World.latency
  dsimp only
  cases ht : (unifiedWorld dep ω).playTime ((S).plays (unifiedWorld dep ω) la) r n with
  | none => exact (abs_zero.le.trans
      (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)).trans (le_max_left ..)
  | some t =>
    obtain ⟨h₁,h₂⟩ := unifiedTightSolution_playTime_bounds dep la c hk ω r ht
    rw [neg_div] at h₁
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans h₁, h₂.trans (le_max_right ..)⟩

private theorem estimate_le (ω : UnifiedSpace H R) (n : ℕ) : |Z n ω| ≤ horizon := by
  unfold estimate
  cases hx : sample dep la c hk ω r n with
  | none => exact abs_zero.le.trans (add_nonneg hk.maxLat_pos.le hk.lqrClampDur_pos.le)
  | some v =>
    obtain ⟨z,u⟩ := v
    obtain ⟨l,u'⟩ := (sample_bounds dep la c hk ω r n hx).1
    exact (abs_of_nonneg l).le.trans u'

private theorem square_estimates (n : ℕ) :
    MemLp (Y n) 2 unifiedMeasure ∧ MemLp (Z n) 2 unifiedMeasure := by
  obtain ⟨hy,hz⟩ := measurable_pair dep la c hk r n
  exact ⟨MemLp.of_bound hy.aestronglyMeasurable _ (Eventually.of_forall fun ω =>
    (Real.norm_eq_abs _).le.trans (measured_le dep la c hk r ω n)),
    MemLp.of_bound hz.aestronglyMeasurable _ (Eventually.of_forall fun ω =>
    (Real.norm_eq_abs _).le.trans (estimate_le dep la c hk r ω n))⟩

/-- The three offline benchmarks all use the same selected slot and
delay estimate. Comparing them never rewards predicting the presence
of a cover. Neither true timestamps nor later callbacks are features. -/
@[instance_reducible] def information (n : ℕ) : MeasurableSpace (UnifiedSpace H R) :=
  MeasurableSpace.comap (fun ω => ((request n ω).1, Z n ω)) inferInstance

@[instance_reducible] def history (n : ℕ) : MeasurableSpace (UnifiedSpace H R) :=
  let _ : MeasurableSpace H := ⊤
  information dep la c hk r n ⊔ MeasurableSpace.comap (fun ω => (request n ω).2) inferInstance

@[instance_reducible] def retained (n : ℕ) : MeasurableSpace (UnifiedSpace H R) :=
  let _ : MeasurableSpace H := ⊤
  information dep la c hk r n ⊔ MeasurableSpace.comap
    (fun ω => runTightHost cfg tp (dep.host r) ((request n ω).2.map toAlgEvent)) inferInstance

private theorem nested (n : ℕ) :
    information dep la c hk r n ≤ retained dep la c hk r n ∧
    retained dep la c hk r n ≤ history dep la c hk r n ∧
    history dep la c hk r n ≤ Prod.instMeasurableSpace := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have h := selected_meas dep la c hk r n
  refine ⟨le_sup_left, sup_le_sup_left ?_ _, sup_le ?_ h.snd.comap_le⟩
  · exact ((measurable_tightState cfg tp (dep.host r)).comp
      (comap_measurable (fun ω => (request n ω).2))).comap_le
  · exact (h.fst.prodMk (measurable_pair dep la c hk r n).2).comap_le

def posterior (n : ℕ) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[Y n | information dep la c hk r n]

/-- Residual error given the selected local history, information lost
by the state update, information lost by the scalar readout and the
remaining error in its calibration, all under the full world prior. -/
def forecastError (n : ℕ) : ℝ :=
  let h := unifiedMeasure[Y n | history dep la c hk r n]
  let m := unifiedMeasure[Y n | retained dep la c hk r n]
  let z := posterior dep la c hk r n
  mse (Y n) h + mse h m + mse m z + mse z (Z n)

theorem estimation_error (n : ℕ) :
    mse (Y n) (Z n) = forecastError dep la c hk r n := by
  obtain ⟨hy,hz⟩ := square_estimates dep la c hk r n
  obtain ⟨hm,hh,hw⟩ := nested dep la c hk r n
  let z := posterior dep la c hk r n
  let m := unifiedMeasure[Y n | retained dep la c hk r n]
  have h₀ : StronglyMeasurable[information dep la c hk r n] (Z n) :=
    (comap_measurable (fun ω => ((request n ω).1, Z n ω))).snd.stronglyMeasurable
  have h₁ : StronglyMeasurable[information dep la c hk r n] z := stronglyMeasurable_condExp
  have h₂ : StronglyMeasurable[retained dep la c hk r n] m := stronglyMeasurable_condExp
  have a := projection_mse (hm.trans (hh.trans hw)) hy h₀ hz
  have b := projection_mse (hh.trans hw) hy (h₁.mono hm) (hy.condExp (by norm_num))
  have e := projection_mse hw hy (h₂.mono hh) (hy.condExp (by norm_num))
  change mse (Y n) (Z n) = mse (Y n) z + _ at a
  change mse (Y n) z = mse (Y n) m + _ at b
  rw [a,b,e]
  rfl

/-- The residual being projected is exactly the additive error inside
both quadratic charges. A missed frame has no timing contribution. -/
theorem error_in_price (n : ℕ) :
    let x := (Y n) p
    let z := (Z n) p
    let e := |x-z|
    matched dep la c hk p r n =
      match sample dep la c hk p r n with
      | some _ => (|z - reference dep la c hk p n| + e, max 0 z + e, |z - (W).target n| + e)
      | none => (0,0,0) := by
  dsimp only [measured,estimate,matched,World.latency]
  cases ht : (W).playTime F r n with
  | some t =>
    obtain ⟨z,u,h,_⟩ := error dep la c hk p r ht
    rw [h]
    rfl
  | none =>
    have hn : sample dep la c hk p r n = none := by
      unfold sample
      split
      · rename_i h
        obtain ⟨x,y,hx,hy,_⟩ := Nat.find_spec h
        rw [World.playTime,playTime,dite_eq_left h,hx,hy] at ht
        cases ht
      · rfl
    rw [hn]
    rfl

/-- Average squared error per second of captured audio. -/
def errorRate : ℝ≥0∞ :=
  accrual dep fun ω i => (Y i ω - Z i ω)^2

/-- Use the largest expected price from any frame after the startup
prefix. Clock stretch bounds both the number of frames and their
duration. No independence of coverage, device clocks or forecasts. -/
def errorBudget (start : ℕ) : ℝ≥0∞ :=
  (⨆ n, ⨆ _ : start ≤ n, ENNReal.ofReal (forecastError dep la c hk r n)) *
    ENNReal.ofReal (Real.exp (2 * maxClockLogRate))

private theorem squared_error_le (ω : UnifiedSpace H R) (n : ℕ) :
    (Y n ω - Z n ω)^2 ≤ ((limit) + (horizon))^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans
    (add_le_add (measured_le dep la c hk r ω n) (estimate_le dep la c hk r ω n))) _

private theorem frame_price (n : ℕ) :
    ENNReal.ofReal (forecastError dep la c hk r n) =
      ∫⁻ ω, ENNReal.ofReal ((Y n ω - Z n ω)^2) ∂unifiedMeasure := by
  obtain ⟨a,b⟩ := square_estimates dep la c hk r n
  rw [← estimation_error dep la c hk r n, mse]
  exact ofReal_integral_eq_lintegral_ofReal (a.sub b).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)

theorem errorBudget_finite (start : ℕ) : errorBudget dep la c hk r start ≠ ⊤ := by
  refine ENNReal.mul_ne_top (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
    (r := ((limit) + (horizon))^2)) ?_) ENNReal.ofReal_ne_top
  refine iSup_le fun n => iSup_le fun _ => (frame_price dep la c hk r n).le.trans ?_
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
    (squared_error_le dep la c hk r ω n)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem errorRate_le (start : ℕ) :
    errorRate dep la c hk r ≤ errorBudget dep la c hk r start := by
  refine longRun_accruedFrames_le_of_tail_uniform dep
    (f := fun ω n => ENNReal.ofReal ((Y n ω - Z n ω)^2)) (fun n => ?_)
    (C_cap := ENNReal.ofReal (((limit) + (horizon))^2)) ENNReal.ofReal_ne_top start ?_ ?_
  · obtain ⟨a,b⟩ := measurable_pair dep la c hk r n
    exact ((a.sub b).pow_const 2).ennreal_ofReal
  · exact fun ω n _ => ENNReal.ofReal_le_ofReal (squared_error_le dep la c hk r ω n)
  · exact fun n hn => le_iSup_of_le n (le_iSup_of_le hn (frame_price dep la c hk r n).ge)

/-- Disagreement of the receivers' chosen delays, measured only on
covered frames. This contains the effects of unequal commands,
clipping, feasibility checks and restarting at different times. -/
def offset (n : ℕ) : ℝ :=
  (sample dep la c hk p r n).elim 0 fun x => |x.1 - reference dep la c hk p n|

omit [Fintype H] pop in
private theorem block_action [WorldPrior ℝ] (config : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (h : H) (s : AlgState H R ℝ) (now report : ℝ) (start len k : ℕ) (x : ℝ)
    (hm : k ∈ List.range' start len)
    (hx : playAt (stepAsked config params h s now r (List.range' start len) report).plays k = some x) :
    let orig := stepAskedOrig1 config params s now r (List.range' start len) report
    let prev := previousProposal config params h s r orig start k
    ∃ ref rd l, s.capRef = some (ref,rd,l) ∧
      (playSampleStep params.knobs.speedBound params.playout
        (stepAskedGuard config params h s r orig ref rd k)
        (stepAskedTarget config params h s r orig ref rd k) prev k).2 = some x := by
  intro orig prev
  have he := stepAsked_eq_foldPlayStep config params h s now r (List.range' start len) report
  dsimp only at he
  cases hf : syncIsFresh config params.knobs h s now <;> rw [hf] at he
  · simp [he.2,playAt] at hx
  cases hb : stepAskedFenceOk config params h s now <;> rw [hb] at he
  · simp [he.2,playAt] at hx
  cases hc : s.capRef <;> rw [hc] at he
  · simp [he.2,playAt] at hx
  rename_i q
  obtain ⟨ref,rd,l⟩ := q
  refine ⟨ref,rd,l,rfl,?_⟩
  obtain ⟨h₁,h₂⟩ := List.mem_range'_1.mp hm
  obtain ⟨_,ys,hy,_,ha⟩ := foldPlayStep_range' params.knobs.speedBound params.playout
    (stepAskedGuard config params h s r orig ref rd) (stepAskedTarget config params h s r orig ref rd)
    start len (assocGet s.lastPlayed r none) []
  rw [he.2,hy,List.reverse_nil,List.nil_append] at hx
  have hj := ha (k-start) (by omega)
  rw [Nat.add_sub_cancel' h₁] at hj
  unfold prev previousProposal
  rw [hc]
  exact hj.symm.trans hx

/-- Reconstruct the control component on a covered frame from the
actual request. The memory includes earlier choices in this same block.
The signed position correction and the local command disagreement add
before taking the absolute value, so cancellation is retained. -/
theorem offset_action (n : ℕ) :
    (sample dep la c hk p r n = none ∧ offset dep la c hk p r n = 0) ∨
    ∃ a : Endpoint n, a.k = a.first+1 ∧
      let h := dep.host r
      let d := (W).speaker r
      let s := tightHostStateAt dep la c kn (W) la h a.m
      let orig := stepAskedOrig1 cfg tp s (((W).clock h).read (d.asked a.b)) r
        (d.block a.b) (d.reported a.b)
      let prev := previousProposal cfg tp h s r orig (d.first a.b) a.k
      ∃ ref rd l, s.capRef = some (ref,rd,l) ∧
        let target := stepAskedTarget cfg tp h s r orig ref rd a.k
        let gate := stepAskedGuard cfg tp h s r orig ref rd a.k
        (playSampleStep kn.speedBound (tp).playout gate target prev a.k).2 = some a.x ∧
          offset dep la c hk p r n =
            |atSlot dep la c hk p r a.k target - reference dep la c hk p n +
              (target - a.x) / dep.rate| := by
  by_cases hc : ∃ k, Covers (F r) k n
  · right
    obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p (Nat.find_spec hc)
      (fun j hj => Nat.find_min hc hj) (.inr rfl)
    obtain ⟨b,m,hb,hn,he,hx⟩ := exists_asked_step_of_plays (S) (W) la a.played
    have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
    subst hbeq
    have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
    subst hmeq
    rw [unifiedTightSolution_append] at hx
    simp only [AlgAction.toCodedAction] at hx
    let h := dep.host r
    let d := (W).speaker r
    let s := tightHostStateAt dep la c kn (W) la h a.m
    let orig := stepAskedOrig1 cfg tp s (((W).clock h).read (d.asked a.b)) r
      (d.block a.b) (d.reported a.b)
    obtain ⟨ref,rd,l,hs,hh⟩ := block_action r cfg tp h s (((W).clock h).read (d.asked a.b))
      (d.reported a.b) (d.first a.b) (d.first (a.b+1)-d.first a.b) a.k a.x a.inBlock hx
    refine ⟨a,?_,ref,rd,l,hs,hh,?_⟩
    · have hfi : a.first = Nat.find hc := le_antisymm
        (le_of_not_gt fun h => a.minimal _ h (Nat.find_spec hc)) (Nat.find_min' hc a.covers)
      exact ha.trans (congrArg (· + 1) hfi.symm)
    let target := stepAskedTarget cfg tp h s r orig ref rd a.k
    change offset dep la c hk p r n = |atSlot dep la c hk p r a.k target -
      reference dep la c hk p n + (target - a.x) / dep.rate|
    have diff : atSlot dep la c hk p r a.k a.x =
        atSlot dep la c hk p r a.k target + (target - a.x) / dep.rate := by
      rw [atSlot_eq dep la c hk p r a,atSlot,fromView,ProbeBand.requestView_eq dep la c hk p r a,
        List.getLast?_concat,List.dropLast_concat]
      change (match s.capRef with
        | some (j,t,_) => delay dep.rate (stepAskedSyncPair cfg h s orig) j t a.k a.x
        | none => 0) = (match s.capRef with
        | some (j,t,_) => delay dep.rate (stepAskedSyncPair cfg h s orig) j t a.k target
        | none => 0) + (target-a.x)/dep.rate
      rw [hs]
      generalize stepAskedSyncPair cfg h s orig = sp
      change sp.1 + sp.2 * ((a.k:ℝ) * (1/dep.rate)) - (rd + (a.x - ref) * (1/dep.rate)) =
        sp.1 + sp.2 * ((a.k:ℝ) * (1/dep.rate)) - (rd + (target - ref) * (1/dep.rate)) + _
      ring
    rw [offset,sample,dite_eq_left hc]
    simp only [← ha,a.played,Option.getD_some,Option.elim_some,diff,add_sub_right_comm]
  · left
    simp only [offset,sample,dite_eq_right hc,Option.elim_none,and_self]

private theorem offset_eq (n : ℕ) :
    (matched dep la c hk p r n).1 = |Y n p - Z n p| + offset dep la c hk p r n := by
  rw [error_in_price]
  unfold offset estimate
  cases hn : sample dep la c hk p r n with
  | some x => exact add_comm _ _
  | none =>
    have ht : (W).playTime F r n = none := by
      cases he : (W).playTime F r n with
      | none => rfl
      | some t =>
        obtain ⟨z,u,h,_⟩ := error dep la c hk p r he
        rw [hn] at h
        cases h
    simp only [measured,World.latency,ht,Option.map_none,Option.getD_none,Option.elim_none,
      sub_zero,abs_zero,add_zero]

def disagreement (n : ℕ) : ℝ := rms fun j => offset dep la c hk p j n
def controlSq : ℝ≥0∞ := accrual dep fun ω i => (disagreement dep la c hk ω i)^2

private theorem controlSq_finite (hR : 0 < R) : controlSq dep la c hk ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_trans ?_ (caps dep la c hk hR).1)
  refine accrual_mono dep fun ω i => ?_
  rw [disagreement,matchedSpread,rms_sq,rms_sq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  rw [offset_eq]
  apply pow_le_pow_left₀ _ (le_add_of_nonneg_left (abs_nonneg _))
  unfold offset
  cases sample dep la c hk ω j i
  · exact le_rfl
  · exact abs_nonneg _

private def residual (n : ℕ) : ℝ :=
  rms fun j => |measured dep la c kn j n p - estimate dep la c hk j n p|

private theorem residual_meas (n : ℕ) : Measurable fun ω => residual dep la c hk ω n := by
  refine (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)).sqrt
  obtain ⟨a,b⟩ := measurable_pair dep la c hk j n
  exact (a.sub b).abs.pow_const 2

def roomError (start : ℕ) : ℝ :=
  speakerMean fun j => (errorBudget dep la c hk j start).toReal

private theorem residual_bound (start : ℕ) (hR : 0 < R) :
    FrameBound dep (residual dep la c hk) (Real.sqrt (roomError dep la c hk start)) := by
  have h := Charge.mean (dep := dep) hR
    (b := fun j ω n => ENNReal.ofReal
      ((measured dep la c kn j n ω - estimate dep la c hk j n ω)^2))
    (a := fun j => (errorBudget dep la c hk j start).toReal)
    (fun j => by
      refine ⟨ENNReal.toReal_nonneg, fun n => ?_, ?_⟩
      · obtain ⟨a,b⟩ := measurable_pair dep la c hk j n
        exact ((a.sub b).pow_const 2).ennreal_ofReal
      · rw [ENNReal.ofReal_toReal (errorBudget_finite dep la c hk j start)]
        exact errorRate_le dep la c hk j start)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [roomError, Real.sq_sqrt h.nonneg]
  simp only [residual,rms_sq_eq hR,sq_abs]
  exact h.bound

/-- In the settled synchronization charge, receiver disagreement and
prediction error add in RMS. Both can be correlated with outages and
with each other. The finite startup prefix costs zero in the time
average, for any choice of the cutoff. -/
theorem sync_le_correction (start : ℕ) (hR : 0 < R) :
    accrual dep (matchedSpread dep la c hk) ≤ ENNReal.ofReal
      ((Real.sqrt (roomError dep la c hk start) + Real.sqrt (controlSq dep la c hk).toReal)^2) := by
  have hc : FrameBound dep (disagreement dep la c hk) (Real.sqrt (controlSq dep la c hk).toReal) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (controlSq_finite dep la c hk hR)]
    exact le_rfl
  have h := (residual_bound dep la c hk start hR).add hc (residual_meas dep la c hk)
  refine le_trans (accrual_mono dep (g := fun ω n =>
    (residual dep la c hk ω n + disagreement dep la c hk ω n)^2) ?_) h.2
  exact fun ω n => sq_cap _ _ _ (fun j => ⟨(matched_le dep la c hk ω j n).1.1,
    (offset_eq dep la c hk ω j n).le⟩)

/-- Alternative input to the settled part of betweenLoss. The control
and observation terms can be estimated separately for synchronization.
Latency and tracking retain their joint first-cover payments. -/
def correctionRate (start : ℕ) : ℝ≥0∞ :=
  let s := Real.sqrt (roomError dep la c hk start) + Real.sqrt (controlSq dep la c hk).toReal
  c.sync * ENNReal.ofReal (s^2) + c.latency * accrual dep (matchedDelay dep la c hk) +
    c.tracking * accrual dep (matchedTracking dep la c hk)

theorem timingRate_le_correction (start : ℕ) (hR : 0 < R) :
    timingRate dep la c hk ≤ correctionRate dep la c hk start :=
  add_le_add (add_le_add (mul_le_mul_right (sync_le_correction dep la c hk start hR)
    (c.sync : ℝ≥0∞)) le_rfl) le_rfl

theorem correction_bounds (start : ℕ) (hR : 0 < R) :
    TimingBound dep la c kn (correctionRate dep la c hk start) := by
  obtain ⟨f, hm, ht, hb⟩ := timing_bounds dep la c hk hR
  exact ⟨f, hm, ht, hb.trans (timingRate_le_correction dep la c hk start hR)⟩

end Correction


namespace Relative

section Projection
omit [DecidableEq H] [Fintype H] pop
variable {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} {y z : Ω → ℝ}

private theorem loss_nonneg (x v : Ω → ℝ) : 0 ≤ squaredLoss μ x v :=
  integral_nonneg fun _ => sq_nonneg _

private theorem loss_eq (hy : MemLp y 2 μ) (hz : MemLp z 2 μ) :
    ENNReal.ofReal (squaredLoss μ y z) = ∫⁻ p, ENNReal.ofReal ((y p-z p)^2) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (hy.sub hz).integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)

private theorem triangle (hy : MemLp y 2 μ) (hz : MemLp z 2 μ) (hm : Measurable z) :
    squaredLoss μ y 0 ≤ squaredLoss μ z 0 + squaredLoss μ y z +
      2 * Real.sqrt (squaredLoss μ z 0 * squaredLoss μ y z) := by
  have h₀ : MemLp (0 : Ω → ℝ) 2 μ := MemLp.zero
  have p := loss_nonneg (μ := μ) z 0
  have q := loss_nonneg (μ := μ) y z
  have h := lintegral_sq_add_le_sqrt_add (μ := μ) (f := z) (g := y-z) hm p q
    (by simpa only [Pi.zero_apply,sub_zero] using (loss_eq hz h₀).ge) (loss_eq hy hz).ge
  simp only [Pi.sub_apply, add_sub_cancel] at h
  have he := loss_eq hy h₀
  simp only [Pi.zero_apply, sub_zero] at he
  rw [← he] at h
  refine ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h).trans_eq ?_
  rw [Real.sqrt_mul p,add_sq,Real.sq_sqrt p,Real.sq_sqrt q]
  ring

/-- Compare the true difference y with the difference z between the two
local estimates. The residual about the conditional mean is orthogonal
to z. Thus only the predictable error enters the cross term. -/
theorem projection_bound [IsFiniteMeasure μ] (hm : m ≤ m₀) (hy : MemLp y 2 μ)
    (hz : MemLp z 2 μ) (ho : StronglyMeasurable[m] z) :
    let posterior := μ[y | m]
    let control := squaredLoss μ z 0
    let error := squaredLoss μ y z
    let calibration := squaredLoss μ posterior z
    squaredLoss μ y 0 ≤ pairCeiling control error calibration ∧
      pairCeiling control error calibration ≤ pairCeiling control error error := by
  intro posterior control error calibration
  have h₀ : MemLp (0 : Ω → ℝ) 2 μ := MemLp.zero
  have h₁ : squaredLoss μ y 0 = squaredLoss μ y posterior + squaredLoss μ posterior 0 :=
    projection_squaredLoss hm hy stronglyMeasurable_zero h₀
  have h₂ : error = squaredLoss μ y posterior + calibration :=
    projection_squaredLoss hm hy ho hz
  have h₃ := triangle (hy.condExp (m := m) (by norm_num)) hz (ho.mono hm).measurable
  change squaredLoss μ posterior 0 ≤ control + calibration + 2 * Real.sqrt (control * calibration) at h₃
  change squaredLoss μ y 0 ≤ control + error + (1+1) * Real.sqrt (control * calibration) ∧
    control + error + (1+1) * Real.sqrt (control * calibration) ≤
    control + error + (1+1) * Real.sqrt (control * error)
  refine ⟨by linarith only [h₁,h₂,h₃], ?_⟩
  have hc : calibration ≤ error := h₂.symm ▸ le_add_of_nonneg_left (loss_nonneg _ _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc (loss_nonneg _ _))) (by norm_num))

/-- Pooling the two moments before taking a square root also gives
an upper bound. Include infinite inputs explicitly since `toReal`
alone would send an infinite charge to zero. -/
def pooled (control error : ℝ≥0∞) : ℝ≥0∞ :=
  if control = ⊤ ∨ error = ⊤ then ⊤ else
    ENNReal.ofReal (pairCeiling control.toReal error.toReal error.toReal)

private theorem gross_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pairCeiling a b b = (Real.sqrt a + Real.sqrt b)^2 := by
  change a + b + (1+1) * Real.sqrt (a*b) = _
  rw [Real.sqrt_mul ha,add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

private theorem pool_le {ι : Type} [Countable ι] (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑' i, ENNReal.ofReal (pairCeiling (f i) (g i) (g i))) ≤
      pooled (∑' i, ENNReal.ofReal (f i)) (∑' i, ENNReal.ofReal (g i)) := by
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  unfold pooled
  split
  · exact le_top
  next h =>
    obtain ⟨h₁,h₂⟩ := not_or.mp h
    rw [gross_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    simp_rw [gross_eq (hf _) (hg _)]
    rw [← lintegral_count]
    refine lintegral_sq_add_le_sqrt_add (f := fun i => Real.sqrt (f i))
      (g := fun i => Real.sqrt (g i)) (measurable_of_countable _)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_
    · rw [lintegral_count, ENNReal.ofReal_toReal h₁]
      exact tsum_le_tsum fun i => (congrArg ENNReal.ofReal (Real.sq_sqrt (hf i))).le
    · rw [lintegral_count, ENNReal.ofReal_toReal h₂]
      exact tsum_le_tsum fun i => (congrArg ENNReal.ofReal (Real.sq_sqrt (hg i))).le

end Projection

section Frames
local notation "U" => UnifiedSpace H R
variable (T : Time) (n : ℕ)

/-- The objective weights each frame by its actual capture duration
and includes the entire frame when its capture starts before T.
These are integration weights only. No receiver sees the density. -/
def duration (ω : U) :=
  let f := (unifiedWorld dep ω).source.capture
  if f n < T then ENNReal.ofReal (f (n+1) - f n) else 0

omit [Fintype H] in
private theorem duration_meas : Measurable (duration dep T n) := by
  have h := (unifiedWorld_measurableWorld dep).capture
  exact Measurable.ite (measurableSet_lt (h n) measurable_const)
    ((h (n+1)).sub (h n)).ennreal_ofReal measurable_const

def frameMeasure : Measure U := unifiedMeasure.withDensity (duration dep T n)

omit [Fintype H] in
instance frameMeasure_finite : IsFiniteMeasure (frameMeasure dep T n) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := P)) ?_)
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal P) fun ω => ?_).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])
  simp only [duration]
  split
  · apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_succ,add_sub_cancel_left,mul_one_div] using
      (unifiedWorld_capture_sub_bounds dep ω (Nat.le_succ n)).2
  exact zero_le

variable (i j : Fin R)
local notation "μ" => frameMeasure dep T n
local notation "idx" j:max => fun ω => Prod.fst (selectedRequest dep la c hk j n ω)

/-- Both right endpoints must exist, even when an individual delay
estimate is zero. A lone speaker contributes zero to synchronization. -/
def both (ω : U) := (idx i) ω ≠ 0 ∧ (idx j) ω ≠ 0

def actual (ω : U) :=
  if both dep la c hk n i j ω then measured dep la c kn i n ω - measured dep la c kn j n ω else 0

def predicted (ω : U) :=
  if both dep la c hk n i j ω then estimate dep la c hk i n ω - estimate dep la c hk j n ω else 0

local notation "Yp" => actual dep la c hk n i j
local notation "Zp" => predicted dep la c hk n i j

private theorem covered_iff (ω : U) :
    (idx i) ω ≠ 0 ↔
      ((unifiedWorld dep ω).playTime ((S).plays (unifiedWorld dep ω) la) i n).isSome := by
  simp only [selectedRequest,World.playTime,playTime]
  split
  next h =>
    obtain ⟨x,y,hx,hy,_⟩ := Nat.find_spec h
    simp only [hx,hy,Nat.succ_ne_zero,ne_eq,not_false_eq_true,Option.isSome_some]
  simp

theorem pairCost_eq (ω : U) :
    (unifiedWorld dep ω).pairCost ((S).plays (unifiedWorld dep ω) la) i j n =
      ENNReal.ofReal ((Yp ω)^2) := by
  rw [actual,both,covered_iff dep la c hk n i,covered_iff dep la c hk n j]
  simp only [measured,World.latency,World.pairCost]
  cases (unifiedWorld dep ω).playTime ((S).plays (unifiedWorld dep ω) la) i n <;>
    cases (unifiedWorld dep ω).playTime ((S).plays (unifiedWorld dep ω) la) j n <;>
    simp [sub_sub_sub_cancel_right]

/-- Joint information for analysis of the pair. Its inputs are the
two selected slot indices and their individual delay estimates. -/
@[instance_reducible] def readings : MeasurableSpace U :=
  information dep la c hk i n ⊔ information dep la c hk j n

local notation "obs" => readings dep la c hk n i j

private theorem readings_le : obs ≤ Prod.instMeasurableSpace := by
  have e (k : Fin R) := nested dep la c hk k n
  have h (k : Fin R) := (e k).1.trans ((e k).2.1.trans (e k).2.2)
  exact sup_le (h i) (h j)

private theorem inputs (k : Fin R) (h : information dep la c hk k n ≤ obs) :
    Measurable[obs] (idx k) ∧ Measurable[obs] (estimate dep la c hk k n) := by
  have hm : Measurable[information dep la c hk k n]
      (fun ω => ((idx k) ω,estimate dep la c hk k n ω)) := comap_measurable _
  exact ⟨hm.fst.mono h le_rfl,hm.snd.mono h le_rfl⟩

private theorem observable : MeasurableSet[obs] {ω | both dep la c hk n i j ω} ∧
    Measurable[obs] Zp := by
  obtain ⟨hi,hx⟩ := inputs dep la c hk n i j i le_sup_left
  obtain ⟨hj,hy⟩ := inputs dep la c hk n i j j le_sup_right
  have ho : MeasurableSet[obs] {ω | both dep la c hk n i j ω} :=
    (measurableSet_eq_fun hi (measurable_const (a := 0))).compl.inter
      (measurableSet_eq_fun hj (measurable_const (a := 0))).compl
  exact ⟨ho,Measurable.ite ho (hx.sub hy) measurable_const⟩

private theorem actual_meas : Measurable Yp := by
  have he := (observable dep la c hk n i j).1
  refine Measurable.ite (readings_le dep la c hk n i j _ he) ?_ measurable_const
  exact (measurable_pair dep la c hk i n).1.sub (measurable_pair dep la c hk j n).1

private theorem square_pair : MemLp Yp 2 μ ∧ MemLp Zp 2 μ := by
  let cap (r : Fin R) := max (E / dep.rate) (tightSpeakerHardLatencyCap dep r kn)
  have hm := (observable dep la c hk n i j).2.mono (readings_le dep la c hk n i j) le_rfl
  constructor
  · refine MemLp.of_bound (actual_meas dep la c hk n i j).aestronglyMeasurable
      (cap i + cap j) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,actual]
    have h := (abs_sub ..).trans (add_le_add (measured_le dep la c hk i ω n)
      (measured_le dep la c hk j ω n))
    split
    · exact h
    exact abs_zero.le.trans ((abs_nonneg _).trans h)
  refine MemLp.of_bound hm.aestronglyMeasurable
    (kn.maxLat + kn.lqrClampDur + (kn.maxLat + kn.lqrClampDur)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,predicted]
  have h := (abs_sub ..).trans (add_le_add (estimate_le dep la c hk i ω n)
    (estimate_le dep la c hk j ω n))
  split
  · exact h
  exact abs_zero.le.trans ((abs_nonneg _).trans h)

/-- The two selected histories are joined only in this analysis. Neither
speaker receives the other speaker's state or observations. -/
def historyMean : U → ℝ :=
  μ[Yp | history dep la c hk i n ⊔ history dep la c hk j n]

def stateMean : U → ℝ :=
  μ[Yp | retained dep la c hk i n ⊔ retained dep la c hk j n]

def pairMean : U → ℝ := μ[Yp | obs]

local notation "Hf" => historyMean dep la c hk T n i j
local notation "Mf" => stateMean dep la c hk T n i j
local notation "Pf" => pairMean dep la c hk T n i j

/-- The conditional mean is the least-squares benchmark for relative
clock correction. The four terms are the residual for both histories,
state compression, scalar compression and calibration. None is a
lower bound for a policy with a different coverage pattern. -/
theorem estimation_error :
    squaredLoss μ Yp Zp =
      squaredLoss μ Yp Hf + squaredLoss μ Hf Mf +
        squaredLoss μ Mf Pf + squaredLoss μ Pf Zp := by
  obtain ⟨a,b,d⟩ := nested dep la c hk i n
  obtain ⟨e,f,g⟩ := nested dep la c hk j n
  have hs := sup_le_sup a e
  have hh := sup_le_sup b f
  have hw := sup_le d g
  obtain ⟨hy,hz⟩ := square_pair dep la c hk T n i j
  have ho := (observable dep la c hk n i j).2.stronglyMeasurable
  have h₀ : StronglyMeasurable[obs] Pf := stronglyMeasurable_condExp
  have h₁ : StronglyMeasurable[retained dep la c hk i n ⊔ retained dep la c hk j n] Mf :=
    stronglyMeasurable_condExp
  have hp := projection_squaredLoss (hs.trans (hh.trans hw)) hy ho hz
  have hq := projection_squaredLoss (hh.trans hw) hy (h₀.mono hs) (hy.condExp (by norm_num))
  have hr := projection_squaredLoss hw hy (h₁.mono hh) (hy.condExp (by norm_num))
  change squaredLoss μ Yp Zp = squaredLoss μ Yp Pf + _ at hp
  change squaredLoss μ Yp Pf = squaredLoss μ Yp Mf + _ at hq
  rw [hp,hq,hr]
  rfl

/-- After projection the squared synchronization loss separates
exactly. There is no cross term with the unpredictable error. -/
theorem sync_split :
    squaredLoss μ Yp 0 = squaredLoss μ Yp Pf + squaredLoss μ Pf 0 :=
  projection_squaredLoss (readings_le dep la c hk n i j)
    (square_pair dep la c hk T n i j).1 stronglyMeasurable_zero MemLp.zero

/-- Select the calibrated or the conservative price per pair and
frame. The latter needs only the two local estimates and the error
in their difference. -/
def price (usePosterior : Bool) : ℝ :=
  let error := squaredLoss μ Yp Zp
  pairCeiling (squaredLoss μ Zp 0) error (if usePosterior then squaredLoss μ Pf Zp else error)

theorem price_bounds :
    squaredLoss μ Yp 0 ≤ price dep la c hk T n i j true ∧
      price dep la c hk T n i j true ≤ price dep la c hk T n i j false := by
  obtain ⟨hy,hz⟩ := square_pair dep la c hk T n i j
  exact projection_bound (readings_le dep la c hk n i j) hy hz
    (observable dep la c hk n i j).2.stronglyMeasurable

private theorem duration_pair :
    (∫⁻ ω, duration dep T n ω *
        (unifiedWorld dep ω).pairCost ((S).plays (unifiedWorld dep ω) la) i j n ∂unifiedMeasure) =
      ENNReal.ofReal (squaredLoss μ Yp 0) := by
  rw [loss_eq (square_pair dep la c hk T n i j).1 MemLp.zero]
  simp_rw [pairCost_eq dep la c hk n i j,Pi.zero_apply,sub_zero]
  exact (lintegral_withDensity_eq_lintegral_mul _ (duration_meas dep T n)
    (((actual_meas dep la c hk n i j).pow_const 2).ennreal_ofReal)).symm

local notation "pairs" => Finset.filter (fun x : Fin R × Fin R => Prod.fst x < Prod.snd x) univ
local notation "weight" => ((R : ℝ≥0∞)^2)⁻¹
local notation "sync" ω:max => World.syncCost (unifiedWorld dep ω) (CodedSolution.plays (S) (unifiedWorld dep ω) la)

include hk in
private theorem meas_pair : Measurable fun ω =>
    (unifiedWorld dep ω).pairCost ((S).plays (unifiedWorld dep ω) la) i j n := by
  simp_rw [pairCost_eq dep la c hk n i j]
  exact ((actual_meas dep la c hk n i j).pow_const 2).ennreal_ofReal

private theorem duration_room (hR : 0 < R) :
    (∫⁻ ω, duration dep T n ω * (sync ω) n ∂unifiedMeasure) =
      weight * ∑ x ∈ pairs, ENNReal.ofReal
        (squaredLoss μ (actual dep la c hk n x.1 x.2) 0) := by
  have expand (ω : U) : duration dep T n ω * (sync ω) n =
      weight * ∑ x ∈ pairs, duration dep T n ω *
        (unifiedWorld dep ω).pairCost ((S).plays (unifiedWorld dep ω) la) x.1 x.2 n := by
    rw [World.syncCost,mul_left_comm,Finset.mul_sum]
  simp_rw [expand]
  have hi : weight ≠ ⊤ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hR.ne'))
  rw [lintegral_const_mul' _ _ hi,lintegral_finsetSum pairs
    (f := fun x ω => duration dep T n ω *
      (unifiedWorld dep ω).pairCost ((S).plays (unifiedWorld dep ω) la) x.1 x.2 n) (fun x _ =>
    (duration_meas dep T n).mul (meas_pair dep la c hk n x.1 x.2))]
  exact congrArg (weight * ·) (sum_congr rfl fun x _ => duration_pair dep la c hk T n x.1 x.2)

/-- An exact full-prior identity, including random truncation of the
source prefix and the normalization by all deployed speakers. -/
theorem expected_sync (hR : 0 < R) :
    (∫⁻ ω, (unifiedWorld dep ω).accruedFrames (sync ω) T ∂unifiedMeasure) =
      ∑' k, weight * ∑ x ∈ pairs, ENNReal.ofReal
        (squaredLoss (frameMeasure dep T k) (actual dep la c hk k x.1 x.2) 0) := by
  have he (ω) : (unifiedWorld dep ω).accruedFrames (sync ω) T =
      ∑' k, duration dep T k ω * (sync ω) k := by
    unfold World.accruedFrames
    refine tsum_congr fun k => ?_
    simp only [duration]
    split
    · exact mul_comm ..
    exact (zero_mul _).symm
  simp_rw [he]
  have hm (k : ℕ) : Measurable fun ω => duration dep T k ω * (sync ω) k :=
    (duration_meas dep T k).mul (measurable_const.mul
      (Finset.measurable_sum _ fun x _ => meas_pair dep la c hk k x.1 x.2))
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  exact tsum_congr fun k => duration_room dep la c hk T k hR

/-- Sum the duration-weighted pair prices over the whole prior before
taking the long-run limit. No independence across frames is needed. -/
def rate (usePosterior : Bool) : ℝ≥0∞ :=
  longRun fun t => ∑' k, weight * ∑ x ∈ pairs,
    ENNReal.ofReal (price dep la c hk t k x.1 x.2 usePosterior)

theorem syncRate_le_rate (hR : 0 < R) : syncRate dep la c kn ≤ rate dep la c hk true := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine (expected_sync dep la c hk t hR).le.trans ?_
  exact tsum_le_tsum fun k => mul_le_mul_right (sum_le_sum fun x _ =>
    ENNReal.ofReal_le_ofReal (price_bounds dep la c hk t k x.1 x.2).1) _

theorem rate_le : rate dep la c hk true ≤ rate dep la c hk false := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  exact tsum_le_tsum fun k => mul_le_mul_right (sum_le_sum fun x _ =>
    ENNReal.ofReal_le_ofReal (price_bounds dep la c hk t k x.1 x.2).2) _

omit pop in
private theorem fold_pairs (f : ℕ → Fin R × Fin R → ℝ) :
    (∑' k, weight * ∑ x ∈ pairs, ENNReal.ofReal (f k x)) =
      weight * ∑' p : ℕ × ↥pairs, ENNReal.ofReal (f p.1 p.2.1) := by
  rw [ENNReal.tsum_mul_left,tsum_prod']
  refine congrArg (weight * ·) (tsum_congr fun k => ?_)
  rw [tsum_fintype]
  exact (sum_attach pairs (fun x => ENNReal.ofReal (f k x))).symm

/-- The two moments can be accumulated independently, without
estimating the posterior or storing any previous pair readings. -/
def energy (error : Bool) : ℝ≥0∞ :=
  ∑' p : ℕ × ↥pairs,
    let z := predicted dep la c hk p.1 p.2.1.1 p.2.1.2
    let y := actual dep la c hk p.1 p.2.1.1 p.2.1.2
    ENNReal.ofReal (if error then squaredLoss (frameMeasure dep T p.1) y z
      else squaredLoss (frameMeasure dep T p.1) z 0)

/-- This is the full-prior counterpart of the evaluator's pooled
envelope. Pool before the long-run limit, with the same normalization
by the total number of speakers including those without a crossing. -/
def pooledRate : ℝ≥0∞ :=
  longRun fun t => weight * pooled (energy dep la c hk t false) (energy dep la c hk t true)

theorem rate_le_pooled : rate dep la c hk false ≤ pooledRate dep la c hk := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  let y (p : ℕ × ↥pairs) := actual dep la c hk p.1 p.2.1.1 p.2.1.2
  let z (p : ℕ × ↥pairs) := predicted dep la c hk p.1 p.2.1.1 p.2.1.2
  refine (fold_pairs (fun k x => price dep la c hk t k x.1 x.2 false)).le.trans ?_
  refine mul_le_mul_right ?_ weight
  simp only [price,energy,Bool.false_eq_true,↓reduceIte]
  exact pool_le (ι := ℕ × ↥pairs)
    (fun p => squaredLoss (frameMeasure dep t p.1) (z p) 0)
    (fun p => squaredLoss (frameMeasure dep t p.1) (y p) (z p))
    (fun _ => loss_nonneg _ _) (fun _ => loss_nonneg _ _)

/-- Retain the marginal bound when it is cheaper. Only the synchronization
term changes. The same covered frames pay latency and target tracking. -/
def timingRate : ℝ≥0∞ :=
  c.sync * min (accrual dep (matchedSpread dep la c hk)) (rate dep la c hk true) +
    c.latency * accrual dep (matchedDelay dep la c hk) +
    c.tracking * accrual dep (matchedTracking dep la c hk)

theorem timing_bounds (hR : 0 < R) : TimingBound dep la c kn (timingRate dep la c hk) :=
  timing_of_sync dep la c hk hR
    (le_min (syncRate_le dep la c hk hR) (syncRate_le_rate dep la c hk hR))

theorem timingRate_le : timingRate dep la c hk ≤ Readout.timingRate dep la c hk :=
  add_le_add (add_le_add (mul_le_mul_right (min_le_left _ _) _) le_rfl) le_rfl

end Frames

end Relative

end Unisono.Solutions.Tight.Bellman.Readout
