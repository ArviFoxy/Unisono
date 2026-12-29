-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timing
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
histories. Coverage, the common center and the true target are used in
the analysis, never as additional inputs to a receiver.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Readout
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive (asked_step_eq block_le)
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

/-- The regulator has already chosen the position. Its tracking
error therefore enters the estimated delay itself. No second charge
for the width of the timing gate is required. -/
theorem endpoint_error {n : ℕ} (a : Endpoint n) :
    let z := atSlot dep la c hk p r a.k a.x
    0 ≤ z ∧ z ≤ kn.maxLat + kn.lqrClampDur ∧
    |((W).speaker r).out a.k - ((W).source.capture n + z)| ≤
      E * (endpointClockError dep la c kn r p n a + endpointTimestampError dep la c kn r p n a +
        (E - 1) * |z|) := by
  obtain ⟨b, m, he, hb, hn, _, ref, rd, tgt, hcr, _, hg⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := W) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
  subst hmeq
  rw [atSlot_eq dep la c hk p r a]
  dsimp only [endpointTimestampError, endpointClockError, tightHostStateAt]
  rw [hcr]
  unfold stepAskedGuard at hg
  simp only [Bool.and_eq_true] at hg
  refine ⟨of_decide_eq_true hg.2.1.1.1.1, of_decide_eq_true hg.2.1.1.1.2, ?_⟩
  dsimp only [delay, positionDelay]
  exact physical dep p _ _ _ _ _ _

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

/-- Physical delay differs from the implemented estimate by the
probe interval, the two device errors and one interpolation step.
There is no symmetry or independence assumption on delivery. -/
theorem error {n : ℕ} {t : ℝ} (ht : (W).playTime F r n = some t) :
    ∃ z u, sample dep la c hk p r n = some (z,u) ∧
      |t - (W).source.capture n - z| ≤ dev r p n + u := by
  unfold World.playTime playTime at ht
  split_ifs at ht with h
  · obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p (Nat.find_spec h)
      (fun j hj => Nat.find_min h hj) (.inr rfl)
    let z := atSlot dep la c hk p r a.k a.x
    let u := uncertainty dep.rate z (ProbeBand.atSlot dep la c hk p r a.k)
    refine ⟨z, u, ?_, ?_⟩
    · rw [sample,dite_eq_left h]
      simp only [← ha, a.played, Option.getD_some]
      rfl
    obtain ⟨x,y,hx,hy,hxy,_,hxn,hny⟩ := Nat.find_spec h
    rw [hx,hy] at ht
    obtain rfl := Option.some.inj ht
    have htime := interpolation dep p r (Nat.find h) hxy hxn hny
    rw [← ha] at htime ⊢
    rw [sub_sub]
    refine (abs_sub_le _ (((W).speaker r).out a.k) _).trans
      ((add_le_add htime (endpoint_error dep la c hk p r a).2.2).trans ?_)
    have hw := (ProbeBand.endpoint_le dep la c hk p r a).trans_eq
      (ProbeBand.atSlot_eq dep la c hk p r a).symm
    have hd := (endpointTimestampError_le dep la c r hk p n a).2.trans (le_abs_self _)
    unfold u uncertainty deviceRead
    rw [maxClockLogRateK_eq]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hw hd) le_rfl) (Real.exp_pos _).le)) ?_
    change P + E * (_ + _ + (E - 1) * |z|) ≤ E * _ + (E * (_ + (E - 1) * |z|) + P)
    simp only [mul_add]; exact le_of_eq (by ac_rfl)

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

private theorem at_play {n : ℕ} {t : ℝ} (ht : (W).playTime F r n = some t) :
    |t - ((W).source.capture n + reference dep la c hk p n)| ≤ dev r p n + (termsAt p r n).1 ∧
    t - (W).source.capture n ≤ dev r p n + (termsAt p r n).2.1 ∧
    |t - (W).source.capture n - (W).target n| ≤ dev r p n + (termsAt p r n).2.2 := by
  obtain ⟨z,u,h,he⟩ := error dep la c hk p r ht
  unfold terms
  rw [h]
  change |t - ((W).source.capture n + reference dep la c hk p n)| ≤
    dev r p n + (|z - reference dep la c hk p n| + u) ∧
    _ ≤ dev r p n + (max 0 z + u) ∧ _ ≤ dev r p n + (|z - (W).target n| + u)
  rw [← sub_sub]
  refine ⟨(abs_sub_le _ z _).trans ?_, ?_, (abs_sub_le _ z _).trans ?_⟩
  · linarith only [he]
  · linarith only [(abs_le.mp he).2, le_max_right 0 z]
  · linarith only [he]

private theorem spread_le (hR : 0 < R) (i : ℕ) :
    (W).syncCost F i ≤ ENNReal.ofReal ((D p i + spread dep la c hk p i)^2) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (rms_add (fun j => dev j p i)
    (fun j => (termsAt p j i).1)))
  rw [rms_sq_eq hR]
  refine syncCost_le_avg_sq_dev (W) F i ((W).source.capture i + reference dep la c hk p i)
    _ (fun _ => sq_nonneg _) (fun j t ht => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (at_play dep la c hk p j ht).1 _

private theorem tracking_le (hR : 0 < R) (i : ℕ) :
    (W).trackingCost F i ≤ ENNReal.ofReal ((D p i + tracking dep la c hk p i)^2) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (rms_add (fun j => dev j p i)
    (fun j => (termsAt p j i).2.2)))
  rw [rms_sq_eq hR]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  unfold World.trackingAt World.latency
  cases ht : (W).playTime F j i with
  | none => exact zero_le
  | some t =>
    dsimp only [Option.map_some]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (at_play dep la c hk p j ht).2.2 _

omit [DecidableEq H] [Fintype H] pop in
private theorem mean_le_rms (hR : 0 < R) (x : Fin R → ℝ) :
    (R : ℝ)⁻¹ * ∑ j, x j ≤ rms x := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin R => (1 : ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [mul_pow,rms_sq]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [sq, mul_assoc, ← mul_assoc (R : ℝ)⁻¹ (R : ℝ),inv_mul_cancel₀ hr.ne',one_mul]

private theorem late_nonneg (n : ℕ) : 0 ≤ (termsAt p r n).2.1 := by
  unfold terms
  cases h : point p r n with
  | none => exact le_rfl
  | some v =>
    obtain ⟨z,u⟩ := v
    exact add_nonneg (le_max_left ..) (sample_bounds dep la c hk p r n h).2.1

private theorem latency_le (hR : 0 < R) (i : ℕ) :
    (W).latencyCost F i ≤ ENNReal.ofReal (D p i) + ENNReal.ofReal (late dep la c hk p i) := by
  let f := fun j => dev j p i + (termsAt p j i).2.1
  have hn (j) : 0 ≤ f j := add_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    (late_nonneg dep la c hk p j i)
  have hl : (W).latencyCost F i ≤ (R : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal (f j) := by
    refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
    unfold World.latencyAt World.latency
    cases ht : (W).playTime F j i with
    | none => exact zero_le
    | some t => exact ENNReal.ofReal_le_ofReal (at_play dep la c hk p j ht).2.1
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  refine hl.trans (le_trans ?_ ENNReal.ofReal_add_le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hr,← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [sum_add_distrib,mul_add]
  exact add_le_add (mean_le_rms hR _) le_rfl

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
    (f : UnifiedSpace H R → ℕ → ℝ≥0∞) (hm : ∀ i, Measurable fun ω => f ω i)
    (hf : ∀ ω i, f ω i ≤ ENNReal.ofReal ((D ω i + g ω i)^2)) :
    Charge dep f (ProbeBand.sync B (accrual dep (fun ω n => (g ω n)^2)).toReal) := by
  let y := (accrual dep (fun ω n => (g ω n)^2)).toReal
  have hb : FrameBound dep g (Real.sqrt y) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (show 0 ≤ y from ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hg]
    exact le_rfl
  have h := (norm_bound dep la c hk hR).add hb (norm_meas dep la c)
  change Charge dep f ((Real.sqrt B + Real.sqrt y) * (Real.sqrt B + Real.sqrt y))
  rw [← sq]
  refine ⟨sq_nonneg _, hm, le_trans ?_ h.2⟩
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (hf ω) T

private theorem linear (hR : 0 < R)
    (hm : ∀ n, Measurable fun ω =>
      (unifiedWorld dep ω).latencyCost ((S).plays (unifiedWorld dep ω) la) n) :
    Charge dep (fun ω => (unifiedWorld dep ω).latencyCost ((S).plays (unifiedWorld dep ω) la))
      (Real.sqrt B + (meanDelay dep la c hk).toReal) := by
  have hd := device_mean dep la c hk hR
  let f := fun ω n => ENNReal.ofReal (D ω n)
  let g := fun ω n => ENNReal.ofReal (late dep la c hk ω n)
  have he (ω : UnifiedSpace H R) (T : Time) :
      (unifiedWorld dep ω).accruedFrames (fun n => f ω n + g ω n) T =
        (unifiedWorld dep ω).accruedFrames (f ω) T + (unifiedWorld dep ω).accruedFrames (g ω) T := by
    simpa only [one_mul] using
      ((unifiedWorld dep ω).accruedFrames_weighted 1 1 (f ω) (g ω) T).symm
  refine ⟨add_nonneg hd.nonneg ENNReal.toReal_nonneg, hm, ?_⟩
  rw [ENNReal.ofReal_add hd.nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (finite dep la c hk hR).2.1]
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hd.bound (le_refl (meanDelay dep la c hk))))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (hd.meas_acc T)]
  refine lintegral_mono fun ω => ?_
  exact ((unifiedWorld dep ω).accruedFrames_mono (latency_le dep la c hk ω hR) T).trans_eq (he ω T)

local notation "ws" => EvalWeights.ofWeights c
local notation "values" => charges ws B (ENNReal.toReal (spreadSq dep la c hk))
  (ENNReal.toReal (meanDelay dep la c hk)) (ENNReal.toReal (trackingSq dep la c hk))

/-- All three timing prices use the same weighted averages as the
native evaluator. The prior expectation precedes the time limit,
which precedes the square roots. -/
def timingRate : ℝ≥0∞ :=
  ENNReal.ofReal ((values).1 + (values).2.1 + (values).2.2)

variable (kn) in
def bill (n : ℕ) : ℝ≥0∞ :=
  c.sync * (W).syncCost F n + c.latency * (W).latencyCost F n + c.tracking * (W).trackingCost F n

private theorem bill_bound (hR : 0 < R) :
    Charge dep (bill dep la c kn) ((values).1 + (values).2.1 + (values).2.2) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := unifiedWorld_measurableWorld dep
  obtain ⟨s, x, hs, hx, he⟩ := measurable_codedPlays_of_world hw
    (unifiedTightSolution_codedMeasurable dep la c kn) la
  have h (ω) : (S).plays (unifiedWorld dep ω) la = playsSG s x ω :=
    funext fun j => funext (he ω j)
  obtain ⟨fs,_,ft⟩ := finite dep la c hk hR
  have hs' := quadratic dep la c hk hR (spread dep la c hk) fs
    (fun ω => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la))
    (by simp_rw [h]; exact measurable_syncCost_gen hw hs hx) (fun ω => spread_le dep la c hk ω hR)
  have hl := linear dep la c hk hR (by simp_rw [h]; exact measurable_latencyCost_gen hw hs hx)
  have ht := quadratic dep la c hk hR (tracking dep la c hk) ft
    (fun ω => (unifiedWorld dep ω).trackingCost ((S).plays (unifiedWorld dep ω) la))
    (by simp_rw [h]; exact measurable_trackingCost_gen hw hs hx) (fun ω => tracking_le dep la c hk ω hR)
  have total := ((hs'.scale c.sync.coe_nonneg).add
    (hl.scale c.latency.coe_nonneg)).add (ht.scale c.tracking.coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal] at total
  exact total

/-- All three prices on the actual speaker trajectories. There is no
separate target-tail surcharge, including on unplayed frames. -/
theorem timing_bounds (hR : 0 < R) :
    TimingBound dep la c kn (timingRate dep la c hk) := by
  have h := bill_bound dep la c hk hR
  refine ⟨fun t ω => (unifiedWorld dep ω).accruedFrames (bill dep la c kn ω) t,
    h.meas_acc, ?_, h.bound⟩
  intro ω T w f
  rw [World.accruedFrames_weighted, ← one_mul (w.accruedFrames _ T), World.accruedFrames_weighted]
  simp only [one_mul]
  exact le_rfl

end Moments

end Unisono.Solutions.Tight.Bellman.Readout
