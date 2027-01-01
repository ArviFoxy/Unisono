-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Capture
public import Unisono.Bellman.ProbeGrid
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Bellman.Coordination
public import Unisono.Bellman.FirstLate
public import Unisono.Bellman.Decision
public import Unisono.Bellman.Restart
public import Unisono.Solutions.Adaptive.UnifiedTightClockRead
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightProbCore
import Unisono.Solutions.Adaptive.UnifiedTightMissed
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# Pricing actual playback times

The controller checks the estimated latency at both ends of each
interpolation interval. Use the later endpoint to bound physical
latency, and pay for its clock and device errors under the full law.
The observed frame, the endpoint and all its errors may be dependent.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.TraceObjectives (square)
open Unisono.Solutions.Adaptive (asked_step_eq block_le)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem guard_le (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (r : Fin R) (orig : ℝ) (ref : ℕ) (rd : ℝ) (k : ℕ) (x : ℝ)
    (hl : 0 ≤ tp.knobs.maxLat) (hg : stepAskedGuard cfg tp h st r orig ref rd k x = true) :
    let sp := stepAskedSyncPair cfg h st orig
    let est := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
    let cap := sAdd rd (sMul (sSub x (AlgScalar.ofNat ref)) (sDiv s1 cfg.rate))
    est - cap ≤ guardLatency tp := by
  intro sp est cap
  unfold stepAskedGuard at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨_, ⟨⟨⟨⟨_, hd⟩, hs⟩, _⟩, _⟩⟩ := hg
  change est - cap ≤ tp.knobs.maxLat + min tp.knobs.lqrClampDur
    (tp.knobs.lqrGateFrac * tp.syncErrGate)
  rw [← min_add_add_left]
  refine le_min (of_decide_eq_true hd) ?_
  have hs' := of_decide_eq_true hs
  have hb := (abs_le.mp hs').2
  change est - cap - _ ≤ tp.knobs.lqrGateFrac * tp.syncErrGate at hb
  refine (sub_le_iff_le_add'.mp hb).trans (add_le_add ?_ le_rfl)
  split <;> exact max_le hl (min_le_right ..)

private theorem reading_le (est cap raw host sender source bound : ℝ) (he : est - cap ≤ bound) :
    sender - source ≤ bound + (|(est - raw) - (sender - host)| +
        (|cap - source| + |raw - host|)) := by
  linarith only [he, neg_le_abs ((est - raw) - (sender - host)),
    le_abs_self (cap - source), neg_le_abs (raw - host)]

variable [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (r : Fin R) (p : UnifiedSpace H R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "F" => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la
local notation "C" => EvalWeights.ofWeights c
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "G" => guardSeconds (tightParamsOfDeployment dep la c kn)
local notation "P" => Real.exp maxClockLogRate / dep.rate

omit [DecidableEq H] pop support in
include hk in
private theorem guard_pos : 0 < guardLatency tp :=
  add_pos_of_pos_of_nonneg hk.maxLat_pos (le_min hk.lqrClampDur_pos.le
    (mul_nonneg hk.lqrGateFrac_pos.le (tightParams_syncErrGate_nonneg dep la c hk)))

omit [DecidableEq H] pop support in
private theorem seconds_eq : G = Real.exp maxClockLogRate * guardLatency tp := by
  change Real.exp maxClockLogRateK * guardLatency tp = _
  rw [maxClockLogRateK_eq]

omit [DecidableEq H] pop support in
include hk in
theorem seconds_pos : 0 < G := by
  rw [seconds_eq]
  exact mul_pos (Real.exp_pos _) (guard_pos dep la c hk)

include hk in
private theorem endpoint_le (n : ℕ) (a : PlayedEndpoint (S) (W) la r n) :
    ((W).speaker r).out a.k - (W).source.capture n ≤ Real.exp maxClockLogRate *
      (guardLatency tp + (endpointClockError dep la c kn r p n a +
        endpointTimestampError dep la c kn r p n a)) := by
  obtain ⟨b, m, he, hb, hn, _, ref, rd, tgt, hcr, _, hg⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := W) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
  subst hmeq
  refine unifiedWorld_clock_sub_le_inv dep p dep.sender
    (add_nonneg (guard_pos dep la c hk).le (add_nonneg (abs_nonneg _)
      (endpointTimestampError_le dep la c r hk p n a).1)) ?_
  have h := guard_le cfg tp (dep.host r) _ r _ ref rd a.k a.x hk.maxLat_pos.le hg
  dsimp only [endpointTimestampError, endpointClockError, tightHostStateAt]
  rw [hcr]
  exact reading_le _ _ _ _ _ _ _ h

omit pop support in
theorem measurable_first {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] (fallback : α)
    (cov : ℕ → Ω → Prop) (hm : ∀ k, MeasurableSet {ω | cov k ω})
    (val : ℕ → Ω → α) (hv : ∀ k, Measurable (val k)) :
    Measurable fun ω => @dite α (∃ k, cov k ω) (Classical.propDecidable _)
      (fun h => val (@Nat.find _ (Classical.decPred _) h) ω) (fun _ => fallback) := by
  let U : Set Ω := {ω | ∃ k, cov k ω}
  have hu : MeasurableSet U := by
    unfold U
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hm
  have hc (k) : MeasurableSet {ω : U | cov k ω.1} := measurable_subtypeVal (hm k)
  have hm' (k) : Measurable fun ω : U => val k ω.1 := (hv k).comp measurable_subtypeVal
  exact Measurable.dite (Measurable.find (p := fun k ω => cov k ω.1)
    hm' hc (fun ω => ω.2)) (g := fun _ => fallback) measurable_const hu

/-- The index selected for the read is random. On the measurable set
of covered frames take the least covering sample, then read the two
corresponding playback blocks. -/
theorem selected_measurable [Fintype H] (n : ℕ) :
    Measurable fun ω => speakerOutDevErrFrame dep la c kn r ω n := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  obtain ⟨s, x, hs, hx, he⟩ := measurable_codedPlays_of_world
    (unifiedWorld_measurableWorld dep) (unifiedTightSolution_codedMeasurable dep la c kn) la
  let cov (k : ℕ) (ω : UnifiedSpace H R) := Covers ((S).plays (unifiedWorld dep ω) la r) k n
  have hm (k : ℕ) : MeasurableSet {ω | cov k ω} := by
    have heq (ω) : (S).plays (unifiedWorld dep ω) la r = playsSG s x ω r := funext (he ω r)
    simp_rw [cov, heq]
    exact measurableSet_covers_gen hs hx r n k
  let b := (cfg).outBlock r
  exact measurable_first 0 cov hm (fun k ω => max (outDevErrAt dep kn r ω (k / b))
    (outDevErrAt dep kn r ω ((k+1) / b))) (fun k =>
      (measurable_outDevErrAt dep kn r _).max (measurable_outDevErrAt dep kn r _))

/-- Retain the skip reserve even on excluded routes. Played endpoints
must lie inside the gate, where the directional deduction applies. -/
def retainedClock (i : H) (s z gate : ℝ) (ω : UnifiedSpace H R) : ℝ :=
  s - min (s-z) (effectiveCredit dep i (s-z) gate ω)

omit support in
private theorem retainedClock_measurable (i : H) (s z gate : ℝ) :
    Measurable (retainedClock dep i s z gate) :=
  measurable_const.sub (measurable_const.min (effectiveCredit_measurable dep i (s-z) gate))

private theorem retainedClock_bound (i : H) {s z gate : ℝ} (hz : 0 ≤ z) (hs : z ≤ s)
    (hg : 0 < gate) (hi : 0 < s-z → dep.sender ≠ i) (pairs : ℕ) :
    FrameBound dep (fun ω _ => retainedClock dep i s z gate ω) (fixedClockRms Real.pi s z gate pairs) := by
  let d (ω : UnifiedSpace H R) := min (s-z) (effectiveCredit dep i (s-z) gate ω)
  let saved := gatedClockSaving Real.pi s z gate pairs
  have hp (ω : UnifiedSpace H R) :
      ENNReal.ofReal ((retainedClock dep i s z gate ω)^2) +
        ENNReal.ofReal ((s+s-d ω)*d ω) = ENNReal.ofReal (s^2) := by
    have hd : 0 ≤ d ω := le_min (sub_nonneg.mpr hs)
      (effectiveCredit_nonneg dep i (sub_nonneg.mpr hs) gate ω)
    have hb : d ω ≤ s+s := (min_le_left ..).trans
      ((sub_le_self _ hz).trans (le_add_of_nonneg_right (hz.trans hs)))
    rw [← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hb) hd)]
    change ENNReal.ofReal ((s - d ω)^2 + (s+s-d ω) * d ω) = _
    congr 1
    ring
  have hh := lintegral_congr (μ := unifiedMeasure) hp
  rw [lintegral_add_left ((retainedClock_measurable dep i s z gate).pow_const 2).ennreal_ofReal,
    lintegral_const, measure_univ, mul_one] at hh
  have hl : (∫⁻ ω, ENNReal.ofReal ((retainedClock dep i s z gate ω)^2) ∂unifiedMeasure) +
      ENNReal.ofReal saved ≤ ENNReal.ofReal (s^2) :=
    (add_le_add le_rfl (gatedClockSaving_le dep i hz hs hg hi pairs)).trans_eq hh
  have he : fixedClockRms Real.pi s z gate pairs = Real.sqrt (max (z^2) (s^2 - saved)) := by
    rw [pow_two, pow_two]
    rfl
  rw [he]
  refine FrameBound.static (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (le_max_of_le_left (sq_nonneg _))]
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hl.trans ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_max_right _ _))).trans
    ENNReal.ofReal_add_le

local notation "fixed" => ClockTerms.network (clockTerms cfg tp r) + ClockTerms.slope (clockTerms cfg tp r)
local notation "reserve" => clockReserve (fixed) dep.rate C
local notation "rttGate" => baseRttCeiling (DerivedParams.syncBudget tp) (TightKnobs.maxReplyLag kn)
local notation "retained" => retainedClock dep (dep.host r) (fixed) (reserve) (rttGate)

omit [DecidableEq H] pop support in
include hk in
private theorem rttGate_pos : 0 < rttGate := by
  rw [baseRttCeiling_real]
  exact syncBaseRttGate_pos dep la c hk

omit pop support in
include hk in
private theorem reserve_bounds : reserve ∈ Set.Icc 0 (fixed) := by
  have h := (clockTerms_nonneg dep la c r hk).1
  unfold clockReserve
  split
  · exact ⟨le_min h (Real.sqrt_nonneg _), min_le_left ..⟩
  · exact ⟨h, le_rfl⟩

variable (kn) in
/-- Convert a clock allowance into a physical error at a frame. A
zero fixed allowance leaves drift and the two device errors. -/
def errorAt (z : UnifiedSpace H R → ℝ) (p : UnifiedSpace H R) (n : ℕ) : ℝ :=
  Real.exp maxClockLogRate * |timingEnvelope dep la c kn r 1 z p n|

include hk in
private theorem errorAt_bound {z : UnifiedSpace H R → ℝ} {a : ℝ} (hm : Measurable z)
    (hf : FrameBound dep (fun ω _ => z ω) a) :
    FrameBound dep (errorAt dep la c kn r z)
      (Real.exp maxClockLogRate * timingFrameRms cfg tp r 1 a) := by
  have ht := timingEnvelope_frameBound dep la c r hk zero_le_one hm hf
  refine FrameBound.scale (f := fun ω n => |timingEnvelope dep la c kn r 1 z ω n|)
    ?_ (Real.exp_pos _).le
  exact ⟨ht.1, by simp only [sq_abs]; exact ht.2⟩

private theorem errorAt_measurable [Fintype H] {z : UnifiedSpace H R → ℝ}
    (hm : Measurable z) (n : ℕ) : Measurable fun ω => errorAt dep la c kn r z ω n := by
  unfold errorAt timingEnvelope
  exact measurable_const.mul (Measurable.abs ((hm.add
    (measurable_const.mul (measurable_pairRate (dep := dep) (dep.host r)))).add
    ((measurable_const.mul (measurable_capDevErrSup dep kn n)).add
      (measurable_const.mul (selected_measurable dep la c r n)))))

variable (kn) in
def reading := errorAt dep la c kn r (retained)

variable (pairs : ℕ)
local notation "X" => reading dep la c kn
local notation "E" => lateRms cfg tp C Real.pi pairs

include hk in
theorem reading_bound : FrameBound dep (X r) (E r) := by
  obtain ⟨hz, hs⟩ := reserve_bounds dep la c hk r
  have hi : 0 < (fixed) - (reserve) → dep.sender ≠ dep.host r := by
    intro hp he
    have h : (fixed) = 0 := by
      unfold clockTerms
      rw [ite_eq_left (show (cfg).host r = (cfg).sender from he.symm)]
      exact add_zero _
    linarith only [hz, h, hp]
  have hf := retainedClock_bound dep (dep.host r) hz hs (rttGate_pos dep la c hk) hi pairs
  unfold lateRms
  rw [maxClockLogRateK_eq]
  exact errorAt_bound dep la c hk r
    (retainedClock_measurable dep (dep.host r) (fixed) (reserve) (rttGate)) hf

theorem reading_measurable [Fintype H] (n : ℕ) : Measurable fun ω => X r ω n :=
  errorAt_measurable dep la c r
    (retainedClock_measurable dep (dep.host r) (fixed) (reserve) (rttGate)) n

private theorem reading_nonneg (i : ℕ) : 0 ≤ X r p i :=
  mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

local notation "rest" => errorAt dep la c kn r (fun _ => 0)

include hk in
private theorem reading_split (i : ℕ) :
    X r p i ≤ Real.exp maxClockLogRate * (fixed) + rest p i := by
  obtain ⟨hz, hs⟩ := reserve_bounds dep la c hk r
  have hlo : 0 ≤ retained p := hz.trans (le_sub_comm.mpr (min_le_left ..))
  have hup : retained p ≤ (fixed) := sub_le_self _
    (le_min (sub_nonneg.mpr hs) (effectiveCredit_nonneg dep _ (sub_nonneg.mpr hs) _ p))
  have h : timingEnvelope dep la c kn r 1 (retained) p i =
      retained p + timingEnvelope dep la c kn r 1 (fun _ => 0) p i := by
    simp only [timingEnvelope, zero_add, add_assoc]
  unfold reading errorAt
  rw [← mul_add, h]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
    (add_le_add (by rwa [abs_of_nonneg hlo]) le_rfl)) (Real.exp_pos _).le

include hk in
private theorem endpoint_reading (n : ℕ) (a : PlayedEndpoint (S) (W) la r n) :
    Real.exp maxClockLogRate * (endpointClockError dep la c kn r p n a +
      endpointTimestampError dep la c kn r p n a) ≤ X r p n := by
  have hadm : tightInGate dep la c kn r p.1 := by
    by_contra hng
    have hnone := unifiedTightSolution_plays_none_of_not_inGate dep la c kn p r hng a.k
    rw [a.played] at hnone
    contradiction
  have hgate : PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ rttGate := by
    rcases (tightInGate_iff_rtt dep la c kn r p.1).mp hadm with he|he
    · rw [he, PathSample.baseRtt_self]
      exact (rttGate_pos dep la c hk).le
    rw [baseRttCeiling_real]
    exact he
  have h := (endpoint_le_timingEnvelope dep la c r hk zero_le_one (retained) p n a (by
    unfold retainedClock effectiveCredit
    rw [ite_eq_right (not_lt.mpr hgate)]
    exact sub_le_sub_left (min_le_right ..) _)).2
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (Real.exp_pos _).le

include hk in
/-- The latency guard applies to either sample covering a frame,
including the timestamp errors of the actual selected request. -/
theorem output_delay_le (i : ℕ) (a : PlayedEndpoint (S) (W) la r i) :
    ((W).speaker r).out a.k - (W).source.capture i ≤ G + X r p i := by
  have he := endpoint_le dep la c hk r p i a
  rw [mul_add] at he
  rw [seconds_eq]
  exact he.trans (add_le_add le_rfl (endpoint_reading dep la c hk r p i a))

variable (kn) in
private def coversRead (i : ℕ) (x : ℝ) : Prop :=
  ∀ a : PlayedEndpoint (S) (W) la r i,
    Real.exp maxClockLogRate * (endpointClockError dep la c kn r p i a +
      endpointTimestampError dep la c kn r p i a) ≤ x

include hk in
private theorem delay_of_read {i : ℕ} {t : Time} {x : ℝ} (hread : coversRead dep la c kn r p i x)
    (ht : (W).playTime F r i = some t) :
    t - (W).source.capture i ≤ G + x := by
  unfold World.playTime playTime at ht
  split_ifs at ht with h
  · obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p (Nat.find_spec h)
      (fun j hj => Nat.find_min h hj) (.inr rfl)
    obtain ⟨x,y,hx,hy,hxy,_,_,hny⟩ := Nat.find_spec h
    rw [hx, hy] at ht
    obtain rfl := Option.some.inj ht
    have he := endpoint_le dep la c hk r p i a
    rw [mul_add] at he
    rw [seconds_eq]
    refine le_trans (b := ((W).speaker r).out a.k - (W).source.capture i) (sub_le_sub ?_ le_rfl)
      (he.trans (add_le_add le_rfl (hread a)))
    rw [ha]
    have ho := ((W).speaker r).out_strictMono.monotone (Nat.le_succ (Nat.find h))
    have hf : ((i : ℝ) - x) / (y - x) ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hxy)]
      exact sub_le_sub hny le_rfl
    exact (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr ho) hf) _).trans_eq
      (add_sub_cancel ..)

include hk in
private theorem delay_le {i : ℕ} {t : Time} (ht : (W).playTime F r i = some t) :
    t - (W).source.capture i ≤ G + X r p i :=
  delay_of_read dep la c hk r p (endpoint_reading dep la c hk r p i) ht

section Charges

/-- A measurable price for each frame, with a bound per second.
The integration includes the random duration of the frame. -/
structure Charge (f : UnifiedSpace H R → ℕ → ℝ≥0∞) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  meas : ∀ n, Measurable fun ω => f ω n
  bound : longRun (fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames (f ω) T ∂unifiedMeasure)
    ≤ ENNReal.ofReal x

variable {dep} {f g : UnifiedSpace H R → ℕ → ℝ≥0∞} {x y : ℝ}

omit pop support in
private theorem measurable_fixed_frames {Ω : Type} [MeasurableSpace Ω]
    {world : Ω → World H R} (hw : MeasurableWorld dep world) {bill : Ω → ℕ → ℝ≥0∞}
    (hm : ∀ n, Measurable fun ω => bill ω n) (T : Time) :
    Measurable fun ω => (world ω).accruedFrames (bill ω) T := by
  have h : Measurable (fun ω : Ω => (T, ω)) := measurable_const.prodMk measurable_id
  exact (measurable_accruedFrames_of_world hw (cost := bill) hm).comp h

theorem Charge.meas_acc (hf : Charge dep f x) (T : Time) :
    Measurable fun ω => (unifiedWorld dep ω).accruedFrames (f ω) T :=
  measurable_fixed_frames (unifiedWorld_measurableWorld dep) hf.meas T

private theorem Charge.mono (hf : Charge dep f x) (hm : ∀ n, Measurable fun ω => g ω n)
    (h : ∀ ω i, g ω i ≤ f ω i) : Charge dep g x := by
  refine ⟨hf.nonneg, hm, le_trans ?_ hf.bound⟩
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (h ω) T

theorem Charge.min (hf : Charge dep f x) (hg : Charge dep g y) :
    Charge dep (fun ω n => min (f ω n) (g ω n)) (min x y) := by
  have hm := fun n => (hf.meas n).min (hg.meas n)
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact hf.mono hm (fun _ _ => min_le_left ..)
  rw [min_eq_right h]
  exact hg.mono hm (fun _ _ => min_le_right ..)

theorem Charge.const (hx : 0 ≤ x) :
    Charge dep (fun _ _ => ENNReal.ofReal x) x := by
  refine ⟨hx, fun _ => measurable_const, ?_⟩
  have he : (∫⁻ _ω : UnifiedSpace H R, ENNReal.ofReal x ∂unifiedMeasure) = ENNReal.ofReal x := by
    rw [lintegral_const, measure_univ, mul_one]
  exact (longRun_accruedFrames_const_le dep (Z := fun _ => ENNReal.ofReal x)
    (by rw [he]; exact ENNReal.ofReal_ne_top)).trans_eq he

/-- A measurable background charge plus an excess that may depend
on nonmeasurable selections. Only the background needs to be measurable. -/
theorem Charge.split_rate (hf : Charge dep f x)
    {y : UnifiedSpace H R → ℕ → ℝ≥0∞} (h : ∀ ω n, y ω n ≤ f ω n + g ω n) :
    longRun (fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames (y ω) T ∂unifiedMeasure) ≤
      ENNReal.ofReal x +
        longRun (fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames (g ω) T ∂unifiedMeasure) := by
  have he (ω : UnifiedSpace H R) (T : Time) :
      (unifiedWorld dep ω).accruedFrames (fun n => f ω n + g ω n) T =
        (unifiedWorld dep ω).accruedFrames (f ω) T + (unifiedWorld dep ω).accruedFrames (g ω) T := by
    simpa only [one_mul] using
      ((unifiedWorld dep ω).accruedFrames_weighted 1 1 (f ω) (g ω) T).symm
  refine le_trans (b := longRun (fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
    (fun n => f ω n + g ω n) T ∂unifiedMeasure)) ?_ ?_
  · refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
    exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (h ω) T
  simp_rw [he,lintegral_add_left (hf.meas_acc _)]
  exact (longRun_add_le _ _).trans (add_le_add hf.bound le_rfl)

theorem Charge.add (hf : Charge dep f x) (hg : Charge dep g y) :
    Charge dep (fun ω n => f ω n + g ω n) (x+y) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, fun n => (hf.meas n).add (hg.meas n), ?_⟩
  rw [ENNReal.ofReal_add hf.nonneg hg.nonneg]
  exact (Charge.split_rate (g := g) hf (fun _ _ => le_rfl)).trans (add_le_add le_rfl hg.bound)

/-- Scaling a remaining rate only needs finiteness of the multiplier.
Keep the same lower integral even for a nonmeasurable trajectory cost. -/
theorem Charge.scale_rate (f : UnifiedSpace H R → ℕ → ℝ≥0∞) (y : ℝ) :
    longRun (fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
      (fun n => ENNReal.ofReal y * f ω n) T ∂unifiedMeasure) ≤
    ENNReal.ofReal y * longRun (fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
      (f ω) T ∂unifiedMeasure) := by
  refine le_trans ?_ (longRun_const_mul_le ENNReal.ofReal_ne_top _)
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  unfold World.accruedFrames
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  split
  · rw [mul_assoc]
  exact zero_le

theorem Charge.scale (hf : Charge dep f x) (hy : 0 ≤ y) :
    Charge dep (fun ω n => ENNReal.ofReal y * f ω n) (y*x) := by
  refine ⟨mul_nonneg hy hf.nonneg, fun n => measurable_const.mul (hf.meas n), ?_⟩
  rw [ENNReal.ofReal_mul hy]
  exact (Charge.scale_rate f y).trans (mul_le_mul_of_nonneg_left hf.bound zero_le)

theorem Charge.mean (hR : 0 < R)
    {b : Fin R → UnifiedSpace H R → ℕ → ℝ≥0∞} {a : Fin R → ℝ}
    (hb : ∀ j, Charge dep (b j) (a j)) :
    Charge dep (fun ω n => (R : ℝ≥0∞)⁻¹ * ∑ j, b j ω n) (speakerMean a) := by
  have hs (s : Finset (Fin R)) :
      Charge dep (fun ω n => ∑ j ∈ s, b j ω n) (∑ j ∈ s, a j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (hb j).add ih
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  have h := (hs univ).scale (inv_nonneg.mpr hp.le)
  rw [ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast] at h
  unfold speakerMean
  rw [foldl_sum_finRange]
  change Charge dep _ ((∑ j, a j) / (R : ℝ))
  rw [div_eq_inv_mul]
  exact h

theorem Charge.of_sq {u : UnifiedSpace H R → ℕ → ℝ}
    (hf : FrameBound dep u x) (hm : ∀ n, Measurable fun ω => u ω n) :
    Charge dep (fun ω n => ENNReal.ofReal (u ω n ^ 2)) (x^2) :=
  ⟨sq_nonneg _, fun n => ((hm n).pow_const 2).ennreal_ofReal, hf.2⟩

/-- A tangent to the square turns the RMS allowance into a mean allowance. -/
theorem Charge.of_rms {u : UnifiedSpace H R → ℕ → ℝ}
    (hf : FrameBound dep u x) (hm : ∀ n, Measurable fun ω => u ω n) (hx : 0 < x) :
    Charge dep (fun ω n => ENNReal.ofReal (u ω n)) x := by
  have hi : 0 < (2*x)⁻¹ := by positivity
  have hb := ((Charge.of_sq hf hm).add (Charge.const (sq_nonneg x))).scale hi.le
  rw [show (2*x)⁻¹ * (x^2 + x^2) = x by field_simp; ring] at hb
  refine hb.mono (fun n => (hm n).ennreal_ofReal) fun ω i => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul hi.le]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2*x)]
  nlinarith only [sq_nonneg (u ω i - x)]

end Charges

include hk in
/-- Remove the choice of playback time from the clock allowance. The
remaining term prices the absence of a short probe in some possible
open probe interval relative to capture. It requires no independence assumptions. -/
theorem ProbeGrid.moment_le (d : Fin R → ℝ) (hd : ∀ j, 0 ≤ d j) :
    ProbeGrid.moment dep la c kn ≤ ENNReal.ofReal (ProbeGrid.ordinary dep la c kn d) +
      ProbeGrid.shortfall dep la c kn d :=
  Charge.split_rate (dep := dep) (g := fun ω n => ENNReal.ofReal (ProbeGrid.excess dep la c kn ω d n))
    (y := fun ω n => ENNReal.ofReal (ProbeGrid.risk dep la c kn ω n ^ 2))
    (Charge.const (x := ProbeGrid.ordinary dep la c kn d) (sq_nonneg _))
    (fun ω => ProbeGrid.energy_le dep la c hk ω d hd)

theorem ProbeGrid.shortfall_le (d : Fin R → ℝ) :
    ProbeGrid.shortfall dep la c kn d ≤
      ENNReal.ofReal (ProbeGrid.ordinary dep la c kn (fun _ => (tp).syncBudget)) := by
  have h := Charge.const (dep := dep) (x := ProbeGrid.ordinary dep la c kn
    (fun _ => (tp).syncBudget)) (sq_nonneg _)
  refine le_trans ?_ h.bound
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono
    (fun n => ENNReal.ofReal_le_ofReal (ProbeGrid.excess_le dep la c ω d n)) T

include hk in
theorem ProbeGrid.moment_toReal_le (d : Fin R → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (ProbeGrid.moment dep la c kn).toReal ≤ ProbeGrid.ordinary dep la c kn d +
      (ProbeGrid.shortfall dep la c kn d).toReal := by
  have h := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (ProbeGrid.shortfall_le dep la c (kn := kn) d)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,h⟩)
    (ProbeGrid.moment_le dep la c hk d hd)
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top h, ENNReal.toReal_ofReal
    (show 0 ≤ ProbeGrid.ordinary dep la c kn d from sq_nonneg _)] at ht

include hk in
private theorem shifted_bound {a : ℝ} (ha : 0 ≤ a) :
    FrameBound dep (fun ω n => a + X r ω n) (a + E r) := by
  have hf : FrameBound dep (fun _ _ => a) a :=
    FrameBound.static ha (by rw [lintegral_const, measure_univ, mul_one])
  exact hf.add (reading_bound dep la c hk r pairs) (fun _ => measurable_const)

local notation "fallback" => ((G + P) / 2)
local notation "radius" => syncRadius (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "chosen" => coordinatedRadius (AlgConfig.ofDeployment dep)
  (tightParamsOfDeployment dep la c kn)
local notation "width" => commandRadius (AlgConfig.ofDeployment dep)
  (tightParamsOfDeployment dep la c kn)
local notation "startFrame" => (tightStartupBlocks dep kn * AlgConfig.capBlock (AlgConfig.ofDeployment dep) + 2)

local notation "LC" => commandLimit cfg tp
local notation "envelope" d:max => commandEnvelope cfg tp d
local notation "LG" => latencySeconds cfg tp
local notation "mid" => crossingRadius cfg tp
local notation "floorAt" => crossingFloor cfg tp C

omit [DecidableEq H] pop support in
private theorem le_peak (f : Fin R → ℝ) :
    f r ≤ (List.finRange R).foldr (fun j a => max (f j) a) 0 := by
  have aux (l : List (Fin R)) (hr : r ∈ l) :
      f r ≤ l.foldr (fun j a => max (f j) a) 0 := by
    induction l with
    | nil => contradiction
    | cons j l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hr with rfl | h
      · exact le_max_left ..
      exact (ih h).trans (le_max_right ..)
  exact aux _ (List.mem_finRange _)

omit pop support in
private theorem crossing_span :
    LG + P + Real.exp maxClockLogRate * (fixed) ≤ mid + mid := by
  let f (j : Fin R) := (clockTerms cfg tp j).network + (clockTerms cfg tp j).slope
  let top := (List.finRange R).foldr (fun j a => max (f j) a) 0
  have he : mid = (LG + P + Real.exp maxClockLogRate * top) / 2 := by
    change (LG + Real.exp maxClockLogRateK / dep.rate + Real.exp maxClockLogRateK * top) /
      (1 + 1) = _
    rw [maxClockLogRateK_eq, one_add_one_eq_two]
  rw [he, add_halves]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_peak r f) (Real.exp_pos _).le)

omit support in
private theorem floor_eq :
    floorAt r = max mid (radius + Real.exp maxClockLogRate * (reserve)) := by
  change max mid (radius + Real.exp maxClockLogRateK * (reserve)) = _
  rw [maxClockLogRateK_eq]

omit [DecidableEq H] pop support in
private theorem envelope_eq (d : ℝ) :
    envelope d = Real.exp maxClockLogRate * (d + kn.lqrGateFrac * (tp).syncErrGate) + P := by
  unfold commandEnvelope
  rw [maxClockLogRateK_eq]
  rfl

omit [DecidableEq H] support in
private theorem radius_eq : radius = min ((LG + P)/2) chosen := by
  change min ((LG + Real.exp maxClockLogRateK / dep.rate) / (1+1)) chosen = _
  rw [maxClockLogRateK_eq, one_add_one_eq_two]

include hk in
omit [DecidableEq H] pop support in
private theorem envelope_pos {d : ℝ} (hd : 0 ≤ d) : 0 < envelope d := by
  rw [envelope_eq]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.exp_pos _).le (add_nonneg hd
      (mul_nonneg hk.lqrGateFrac_pos.le (tightParams_syncErrGate_nonneg dep la c hk))))
    (div_pos (Real.exp_pos _) dep.rate_pos)

include hk in
omit [DecidableEq H] pop support in
private theorem latency_pos : 0 < LG :=
  lt_min (seconds_pos dep la c hk)
    (envelope_pos dep la c hk (commandLimit_valid dep la c hk).1)

include hk in
omit [DecidableEq H] support in
theorem syncRadius_nonneg : 0 ≤ radius := by
  rw [radius_eq]
  have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  exact le_min (div_nonneg (add_nonneg (latency_pos dep la c hk).le hp.le) (by norm_num))
    (envelope_pos dep la c hk (commandRadius_nonneg cfg tp (commandLimit_valid dep la c hk).1)).le

variable (kn) in
private def initial (n : ℕ) : ℝ := if n < startFrame then fallback else 0

local notation "offset" => initial dep la c kn

/-- A local speaker can play before the first sender decision. The old
guard is sufficient for these finitely many frames, on every trajectory. -/
private theorem initial_bound : FrameBound dep (fun _ n => offset n) 0 := by
  refine ⟨le_rfl, ?_⟩
  have h := longRun_accruedFrames_le_of_tail_uniform dep
    (f := fun _ n => ENNReal.ofReal ((offset n)^2)) (fun _ => measurable_const)
    (C_cap := ENNReal.ofReal (fallback^2)) (q := 0) ENNReal.ofReal_ne_top
    startFrame (fun _ n hn => by rw [initial, ite_eq_left hn])
    (fun n hn => by simp [initial, not_lt.mpr hn])
  simpa using h

include hk in
private theorem command_bound :
    FrameBound dep (fun ω n => offset n + (radius + X r ω n)) (radius + E r) := by
  have h := (initial_bound dep la c (kn := kn)).add
    (shifted_bound dep la c hk r pairs (syncRadius_nonneg dep la c hk)) (fun _ => measurable_const)
  rwa [zero_add] at h

variable (kn) in
private def syncWidth (cross : Bool) (ω : UnifiedSpace H R) (i : ℕ) : ℝ :=
  if cross then offset i + offset i + (floorAt r + rest ω i)
  else offset i + (radius + X r ω i)

local notation "dist" => syncWidth dep la c kn

variable (kn) in
private def widthRms (cross : Bool) : ℝ :=
  if cross then floorAt r + Real.exp maxClockLogRate * timingFrameRms cfg tp r 1 0
  else radius + E r

include hk in
private theorem sync_bound (cross : Bool) :
    FrameBound dep (dist r cross) (widthRms dep la c kn r pairs cross) := by
  cases cross
  · exact command_bound dep la c hk r pairs
  have h0 : FrameBound dep (fun _ _ => 0) 0 :=
    FrameBound.static le_rfl (by rw [lintegral_const, measure_univ, mul_one])
  have hn : 0 ≤ floorAt r := by
    rw [floor_eq]
    exact le_max_of_le_right (add_nonneg (syncRadius_nonneg dep la c hk)
      (mul_nonneg (Real.exp_pos _).le (reserve_bounds dep la c hk r).1))
  have hf : FrameBound dep (fun _ _ => floorAt r) (floorAt r) :=
    FrameBound.static hn (by rw [lintegral_const, measure_univ, mul_one])
  have hr := hf.add (errorAt_bound dep la c hk r (z := fun _ => 0) measurable_const h0)
    (fun _ => measurable_const)
  have hi := initial_bound dep la c (kn := kn)
  have h := (hi.add hi (fun _ => measurable_const)).add hr (fun _ => measurable_const)
  rw [zero_add, zero_add] at h
  exact h

private theorem sync_measurable [Fintype H] (cross : Bool) (i : ℕ) :
    Measurable fun ω => dist r cross ω i := by
  cases cross
  · exact measurable_const.add (measurable_const.add (reading_measurable dep la c r i))
  exact measurable_const.add (measurable_const.add
    (errorAt_measurable dep la c (kn := kn) r (z := fun _ => 0) measurable_const i))

include hk in
/-- Before the first command, twice the initial radius covers the whole
delay interval. This finite prefix contributes zero to the long-run rate. -/
private theorem latency_bound {f : UnifiedSpace H R → ℕ → ℝ} {x : ℝ} (hf : FrameBound dep f x) :
    FrameBound dep (fun ω n => offset n + offset n + (LG + f ω n)) (LG + x) := by
  have hi := initial_bound dep la c (kn := kn)
  have hg : FrameBound dep (fun _ _ => LG) LG :=
    FrameBound.static (latency_pos dep la c hk).le (by rw [lintegral_const, measure_univ, mul_one])
  have h := (hi.add hi (fun _ => measurable_const)).add
    (hg.add hf (fun _ => measurable_const)) (fun _ => measurable_const)
  rwa [zero_add, zero_add] at h

local notation "extra" => skipRemainder (AlgConfig.ofDeployment dep)
  (tightParamsOfDeployment dep la c kn) (EvalWeights.ofWeights c)
local notation "scores" => timingCharges cfg tp C Real.pi pairs

/-- Only the distance to the midpoint varies. Clip at the half-span
and keep the existing fourth-moment charge for targets past the guard. -/
private theorem centered_bound (x a : ℝ) (ha : 0 ≤ a) :
    FrameBound dep (fun ω n => min a |x - (unifiedWorld dep ω).target n|)
      (Real.exp maxClockLogRate * Real.sqrt (targetCenteredSq x)) := by
  refine ⟨mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _), ?_⟩
  refine (longRun_accruedFrames_le_of_tail_uniform dep
    (f := fun ω n => ENNReal.ofReal ((min a |x - (unifiedWorld dep ω).target n|)^2))
    (C_cap := 0) (q := ENNReal.ofReal (targetCenteredSq x))
    ?_ ENNReal.zero_ne_top 0 (fun _ _ h => False.elim (Nat.not_lt_zero _ h)) ?_).trans ?_
  · intro n
    exact (measurable_const.min (measurable_const.sub
      ((unifiedWorld_measurableWorld dep).target n)).abs).pow_const 2 |>.ennreal_ofReal
  · intro n _
    rw [← targetCenteredSq_capture dep n x]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    exact (pow_le_pow_left₀ (le_min ha (abs_nonneg _)) (min_le_right ..) 2).trans_eq (sq_abs _)
  · rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, two_mul, Real.exp_add, ← sq]
    rw [Real.sq_sqrt']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _))

variable (kn) in
private def targetWidth (n : ℕ) : ℝ :=
  if useTargetMoments cfg tp C r then
    fallback + min fallback |(G-P)/2 - (W).target n|
  else G + P

local notation "Z" => targetWidth dep la c kn
local notation "TR" => trackingRadius cfg tp C

private theorem targetWidth_measurable (i : ℕ) : Measurable fun ω => Z r ω i := by
  unfold targetWidth
  split
  · exact measurable_const.add (measurable_const.min
      (measurable_const.sub ((unifiedWorld_measurableWorld dep).target i)).abs)
  · exact measurable_const

include hk in
private theorem targetWidth_bound : FrameBound dep (Z r) (TR r) := by
  have hs := add_pos (seconds_pos dep la c hk) (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos)
  have ha := half_pos hs
  have he : TR r = if useTargetMoments cfg tp C r then
      fallback + Real.exp maxClockLogRate * Real.sqrt (targetCenteredSq ((G-P)/2))
      else G + P := by
    change (if useTargetMoments cfg tp C r then targetEndpointRms G
      (Real.exp maxClockLogRateK / dep.rate) else G + Real.exp maxClockLogRateK / dep.rate) = _
    rw [maxClockLogRateK_eq]
    change (if useTargetMoments cfg tp C r then (G + P)/(1+1) + Real.exp maxClockLogRateK *
      Real.sqrt (targetCenteredSq ((G-P)/(1+1))) else G + P) = _
    rw [maxClockLogRateK_eq, one_add_one_eq_two]
  change FrameBound dep (fun ω n => Z r ω n) (TR r)
  rw [he]
  split <;> rename_i h
  · have hc : FrameBound dep (fun _ _ => fallback) fallback :=
      FrameBound.static ha.le (by rw [lintegral_const, measure_univ, mul_one])
    simpa only [targetWidth, ite_eq_left h] using
      hc.add (centered_bound dep ((G-P)/2) _ ha.le) (fun _ => measurable_const)
  · have hc : FrameBound dep (fun _ _ => G + P) (G + P) :=
      FrameBound.static hs.le (by rw [lintegral_const, measure_univ, mul_one])
    simpa only [targetWidth, ite_eq_right h] using hc

include hk in
private theorem targetWidth_floor (i : ℕ) :
    0 ≤ trackingFloor cfg tp C r ∧ trackingFloor cfg tp C r ≤ Z r p i := by
  have hs := add_pos (seconds_pos dep la c hk) (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos)
  let span := G + Real.exp maxClockLogRateK / dep.rate
  change 0 ≤ (if useTargetMoments cfg tp C r then span/(1+1) else span) ∧
    (if useTargetMoments cfg tp C r then span/(1+1) else span) ≤ Z r p i
  unfold span targetWidth
  rw [maxClockLogRateK_eq, one_add_one_eq_two]
  split
  · exact ⟨(half_pos hs).le, le_add_of_nonneg_right (le_min (half_pos hs).le (abs_nonneg _))⟩
  exact ⟨hs.le, le_rfl⟩

private theorem targetWidth_cases (i : ℕ) :
    Z r p i = G + P ∨
      (G - (W).target i ≤ Z r p i ∧ P + (W).target i ≤ Z r p i) := by
  unfold targetWidth
  split
  · rcases le_total fallback |(G-P)/2 - (W).target i| with h|h
    · rw [min_eq_left h]
      exact Or.inl (add_halves _)
    · rw [min_eq_right h]
      right
      constructor
      · linarith only [le_abs_self ((G-P)/2 - (W).target i)]
      · linarith only [neg_le_abs ((G-P)/2 - (W).target i)]
  exact Or.inl rfl

variable (kn) in
private def timingAtRead (n : ℕ) (x : Fin R → ℝ) (value : ℝ≥0∞) : ℝ≥0∞ :=
  c.sync * value +
  c.latency * ((R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (offset n + offset n + (LG + x j))) +
  c.tracking * ((R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal ((Z j p n + x j)^2))

variable (kn) in
private def timingAtSync (n : ℕ) (value : ℝ≥0∞) : ℝ≥0∞ :=
  timingAtRead dep la c kn p n (fun j => X j p n) value

variable (kn) in
private def timingOnly (cross : Bool) (n : ℕ) : ℝ≥0∞ :=
  timingAtSync dep la c kn p n
    ((R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal ((dist j cross p n)^2))

variable (kn) in
private def timingBillWith (cross : Bool) (n : ℕ) : ℝ≥0∞ :=
  timingOnly dep la c kn p cross n + (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (extra j)

local notation "missPrice" => playbackRateCap (c.missed : ℝ) dep.rate

local notation "shift" => timingShift C
local notation "premium" => crossingPremium cfg tp C
local notation "frameRate" => timingFrameRate cfg tp C Real.pi pairs

omit pop support in
include hk in
private theorem crossing_nonneg (hR : 0 < R) : 0 ≤ mid := by
  let j : Fin R := ⟨0, hR⟩
  have hf := mul_nonneg (Real.exp_pos maxClockLogRate).le (clockTerms_nonneg dep la c j hk).1
  have hp := div_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le
  have hl := latency_pos dep la c hk
  linarith only [crossing_span dep la c (kn := kn) j, hf, hp, hl]

omit pop support in
private theorem premium_eq :
    premium = max ((c.latency : ℝ) * mid + (c.sync : ℝ) * shift^2)
      (missPrice - (c.sync : ℝ) * mid^2) := by
  simp only [sq]
  rfl

variable (kn) in
private def shiftedBill (n : ℕ) : ℝ≥0∞ :=
  c.sync * ((R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal ((dist j true p n)^2)) +
  ENNReal.ofReal premium +
  c.tracking * ((R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal ((Z j p n + X j p n)^2))

variable (kn) in
private def separateBill (n : ℕ) : ℝ≥0∞ :=
  min (timingBillWith dep la c kn p false n) (timingBillWith dep la c kn p true n)

variable (kn) in
private def timingBill (n : ℕ) : ℝ≥0∞ :=
  let sep := separateBill dep la c kn p n
  if 0 < (c.sync : ℝ) then min sep (shiftedBill dep la c kn p n) else sep

local notation "syncPrice" => syncMeanSq cfg tp C Real.pi pairs

omit support in
private theorem syncPrice_eq (cross : Bool) :
    syncPrice cross = speakerMean (fun j => (widthRms dep la c kn j pairs cross)^2) := by
  cases cross
  · simp only [syncMeanSq, widthRms, Bool.false_eq_true, ite_false, sq]
    rfl
  simp only [syncMeanSq, widthRms, ite_true, sq, maxClockLogRateK_eq]
  rfl

include hk in
private theorem sync_charge [Fintype H] (hR : 0 < R) (cross : Bool) :
    Charge dep (fun ω n => (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal ((dist j cross ω n)^2)) (syncPrice cross) := by
  rw [syncPrice_eq]
  exact Charge.mean hR (b := fun j ω n => ENNReal.ofReal ((dist j cross ω n)^2))
    fun j => Charge.of_sq (sync_bound dep la c hk j pairs cross) (sync_measurable dep la c j cross)

include hk in
private theorem tracking_charge (hR : 0 < R) {x : Fin R → UnifiedSpace H R → ℕ → ℝ} {e : Fin R → ℝ}
    (hb : ∀ j, FrameBound dep (x j) (e j)) (hm : ∀ j n, Measurable fun ω => x j ω n) :
    Charge dep (fun ω n => (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal ((Z j ω n + x j ω n)^2)) (speakerMean fun j => (TR j + e j)^2) :=
    Charge.mean hR (b := fun j ω n => ENNReal.ofReal ((Z j ω n + x j ω n)^2))
      fun j => Charge.of_sq ((targetWidth_bound dep la c hk j).add
        (hb j) (targetWidth_measurable dep la c j))
        (fun i => (targetWidth_measurable dep la c j i).add (hm j i))

include hk in
private theorem timingAtRead_charge (hR : 0 < R) {x : Fin R → UnifiedSpace H R → ℕ → ℝ} {e : Fin R → ℝ}
    (hb : ∀ j, FrameBound dep (x j) (e j)) (hm : ∀ j n, Measurable fun ω => x j ω n)
    {f : UnifiedSpace H R → ℕ → ℝ≥0∞} {v : ℝ} (hc : Charge dep f v) :
    Charge dep (fun ω n => timingAtRead dep la c kn ω n (fun j => x j ω n) (f ω n))
      ((c.sync : ℝ) * v + (c.latency : ℝ) * speakerMean (fun j => LG + e j) +
        (c.tracking : ℝ) * speakerMean (fun j => (TR j + e j)^2)) := by
  have hg := latency_pos dep la c hk
  have hl : Charge dep (fun ω n => (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal (offset n + offset n + (LG + x j ω n)))
      (speakerMean fun j => LG + e j) :=
    Charge.mean hR (b := fun j ω n => ENNReal.ofReal (offset n + offset n + (LG + x j ω n)))
      fun j => Charge.of_rms (latency_bound dep la c hk (hb j))
        (fun i => measurable_const.add (measurable_const.add (hm j i)))
        (add_pos_of_pos_of_nonneg hg (hb j).1)
  have hs := tracking_charge dep la c hk hR hb hm
  have h := ((hc.scale c.sync.coe_nonneg).add
    (hl.scale c.latency.coe_nonneg)).add (hs.scale c.tracking.coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal, sq] at h
  unfold timingAtRead
  simp only [sq]
  exact h

include hk in
private theorem timingAtSync_charge [Fintype H] (hR : 0 < R)
    {f : UnifiedSpace H R → ℕ → ℝ≥0∞} {v : ℝ} (hc : Charge dep f v) :
    Charge dep (fun ω n => timingAtSync dep la c kn ω n (f ω n))
      ((c.sync : ℝ) * v + (scores).2.1 + (scores).2.2) := by
  have h := timingAtRead_charge dep la c hk hR
    (fun j => reading_bound dep la c hk j pairs) (fun j n => reading_measurable dep la c j n) hc
  simp only [sq] at h
  exact h

include hk in
private theorem timingOnly_charge [Fintype H] (hR : 0 < R) (cross : Bool) :
    Charge dep (fun ω => timingOnly dep la c kn ω cross)
      ((c.sync : ℝ) * syncPrice cross + (scores).2.1 + (scores).2.2) :=
  timingAtSync_charge dep la c hk pairs hR (sync_charge dep la c hk pairs hR cross)

include hk in
private theorem timing_charge_with [Fintype H] (hR : 0 < R) (cross : Bool) :
    Charge dep (fun ω => timingBillWith dep la c kn ω cross)
      ((c.sync : ℝ) * syncPrice cross + (scores).2.1 + (scores).2.2 + speakerMean extra) := by
  have hsupp : Charge dep (fun _ _ => (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (extra j))
      (speakerMean extra) :=
    Charge.mean hR (b := fun j _ _ => ENNReal.ofReal (extra j))
      fun _ => Charge.const (le_max_left _ _)
  exact (timingOnly_charge dep la c hk pairs hR cross).add hsupp

local notation "netFrames" => (scores).1 + (scores).2.1 + (scores).2.2

variable (kn) in
private def timingOnlyBill (n : ℕ) : ℝ≥0∞ :=
  timingAtSync dep la c kn p n ((W).syncCost F n)

include hk in
/-- Either center covers the full frame cost. Compare the two bills
only after summing over speakers, keeping all other charges identical. -/
private theorem separate_charge [Fintype H] (hR : 0 < R) :
    Charge dep (separateBill dep la c kn) ((scores).1 + (scores).2.1 + (scores).2.2 + speakerMean extra) := by
  change Charge dep _ ((c.sync : ℝ) * min (syncPrice false) (syncPrice true) +
    (scores).2.1 + (scores).2.2 + speakerMean extra)
  rw [mul_min_of_nonneg _ _ c.sync.coe_nonneg, ← min_add_add_right,
    ← min_add_add_right, ← min_add_add_right]
  exact (timing_charge_with dep la c hk pairs hR false).min (timing_charge_with dep la c hk pairs hR true)

include hk in
private theorem shifted_charge [Fintype H] (hR : 0 < R) :
    Charge dep (shiftedBill dep la c kn)
      ((c.sync : ℝ) * syncPrice true + premium + (scores).2.2) := by
  have hp : 0 ≤ premium := by
    rw [premium_eq]
    exact le_max_of_le_left (add_nonneg
      (mul_nonneg c.latency.coe_nonneg (crossing_nonneg dep la c hk hR))
      (mul_nonneg c.sync.coe_nonneg (sq_nonneg _)))
  have hc := sync_charge dep la c hk pairs hR true
  have hs := tracking_charge dep la c hk hR
    (fun j => reading_bound dep la c hk j pairs) (fun j n => reading_measurable dep la c j n)
  have h := ((hc.scale c.sync.coe_nonneg).add (Charge.const hp)).add (hs.scale c.tracking.coe_nonneg)
  simp only [ENNReal.ofReal_coe_nnreal, sq] at h
  unfold shiftedBill
  simp only [sq]
  exact h

include hk in
/-- The choice is between full frame bills. In particular, a skipped
speaker is charged once even when the shifted comparison wins. -/
private theorem timing_charge [Fintype H] (hR : 0 < R) :
    Charge dep (timingBill dep la c kn) frameRate := by
  have h := separate_charge dep la c hk pairs hR
  have test : AlgScalar.lt (s0 : ℝ) (C).sync = true ↔ 0 < (c.sync : ℝ) := decide_eq_true_iff
  unfold timingFrameRate timingBill
  by_cases hs : 0 < (c.sync : ℝ)
  · simp only [test, ite_eq_left hs]
    exact h.min (shifted_charge dep la c hk pairs hR)
  simp only [test, ite_eq_right hs]
  exact h

local notation "senderRead" => Clock.read (World.clock (W) (Deployment.sender dep))

private theorem inverse_read {t u d : ℝ} (h : |senderRead t - senderRead u| ≤ d) :
    |t - u| ≤ Real.exp maxClockLogRate * d := by
  have hd := (abs_nonneg _).trans h
  exact abs_sub_le_iff.mpr ⟨unifiedWorld_clock_sub_le_inv dep p dep.sender hd (abs_sub_le_iff.mp h).1,
    unifiedWorld_clock_sub_le_inv dep p dep.sender hd (abs_sub_le_iff.mp h).2⟩

include hk in
/-- A command within D of a reference in sender seconds gives the same
bound around its true-time preimage, regardless of the reference delay. -/
private theorem delay_from_command {i : ℕ} {t : Time} (hi : startFrame ≤ i)
    {x : ℝ} (hread : coversRead dep la c kn r p i x) (ht : (W).playTime F r i = some t) :
    ∃ e : TightEpoch R, canonicalEpochAt dep la c kn (W) la i = some e ∧
      ∀ a u D : ℝ, senderRead u = senderRead ((W).source.capture i) + a →
        |e.lv r - a| ≤ D → |t - u| ≤ envelope D + x := by
  have ready : tightStartupBlocks dep kn * (cfg).capBlock ≤ i - 2 := by omega
  obtain ⟨e, b, he, _, _, hb, hs⟩ :=
    unifiedTightSolution_playTime_sender dep la c r hk p ht (.inr ready)
  refine ⟨e, he, fun a u D hu hd => ?_⟩
  have h := (abs_sub_le _ (e.lv r) a).trans (add_le_add hs hd)
  rw [sub_sub, ← hu] at h
  have hev := inverse_read dep p h
  refine (abs_sub_le t _ u).trans ((add_le_add hb hev).trans ?_)
  rw [envelope_eq]
  linarith only [hread b]

include hk in
private theorem delay_after_start {i : ℕ} {t : Time} (hi : startFrame ≤ i)
    {x : ℝ} (hread : coversRead dep la c kn r p i x) (ht : (W).playTime F r i = some t) :
    t - (W).source.capture i ≤ LG + x := by
  change _ ≤ min G (envelope LC) + x
  rw [← min_add_add_right]
  refine le_min (delay_of_read dep la c hk r p hread ht) ?_
  obtain ⟨e, he, hb⟩ := delay_from_command dep la c hk r p hi hread ht
  obtain ⟨hl, hu⟩ := (canonical_levels_le dep la c hk p (Fin.pos r) he).1 r
  exact (le_abs_self _).trans (hb 0 _ _ (add_zero _).symm (by rwa [sub_zero, abs_of_nonneg hl]))

include hk in
private theorem coordinated_center (i : ℕ) (hR : 0 < R) (hi : startFrame ≤ i)
    {d : Fin R → ℝ} (hd : ∀ j, coversRead dep la c kn j p i (d j)) :
    ∃ a : ℝ, ∀ j t, (W).playTime F j i = some t →
      |t - a| ≤ chosen + d j := by
  cases he : canonicalEpochAt dep la c kn (W) la i with
  | none =>
    refine ⟨0, fun j t ht => ?_⟩
    obtain ⟨e, h, _⟩ := delay_from_command dep la c hk j p hi (hd j) ht
    rw [he] at h
    contradiction
  | some e =>
    obtain ⟨a, ha⟩ := (canonical_levels_le dep la c hk p hR he).2
    obtain ⟨u, _, hu⟩ := unifiedWorld_clock_timeAt_some dep p dep.sender
      (senderRead ((W).source.capture i) + a)
    refine ⟨u, fun j t ht => ?_⟩
    obtain ⟨e', he', hb⟩ := delay_from_command dep la c hk j p hi (hd j) ht
    obtain rfl := Option.some.inj (he'.symm.trans he)
    exact hb a u (width) hu (ha j)

include hk in
private theorem sync_center (i : ℕ) (hR : 0 < R)
    {d : Fin R → ℝ} (hn : ∀ j, 0 ≤ d j) (hd : ∀ j, coversRead dep la c kn j p i (d j)) :
    ∃ a : ℝ, ∀ j t, (W).playTime F j i = some t →
      |t - a| ≤ offset i + (radius + d j) := by
  let limit := if i < startFrame then G else LG
  by_cases h : (limit + P)/2 ≤ offset i + radius
  · refine ⟨(W).source.capture i + (limit-P)/2, fun j t ht => ?_⟩
    have hl := (unifiedTightSolution_playTime_bounds dep la c hk p j ht).1
    rw [neg_div] at hl
    have hu : t - (W).source.capture i ≤ limit + d j := by
      unfold limit
      split
      · exact delay_of_read dep la c hk j p (hd j) ht
      next hi => exact delay_after_start dep la c hk j p (not_lt.mp hi) (hd j) ht
    exact abs_le.mpr ⟨by linarith only [h, hl, hn j], by linarith only [h, hu]⟩
  have hi : startFrame ≤ i := by
    by_contra! hi
    apply h
    unfold initial limit
    rw [ite_eq_left hi, ite_eq_left hi]
    exact le_add_of_nonneg_right (syncRadius_nonneg dep la c hk)
  simp only [initial, limit, ite_eq_right (not_lt.mpr hi), zero_add, radius_eq] at h ⊢
  have hle : chosen ≤ (LG + P)/2 := by
    by_contra! hh
    exact h (le_min le_rfl hh.le)
  rw [min_eq_right hle]
  exact coordinated_center dep la c hk p i hR hi hd

section ProbePrice
open ProbeBand (rms rms_sq_eq rms_add)

variable (kn) in
def deviceRead (n : ℕ) : ℝ :=
  Real.exp maxClockLogRate *
    |capDevErrSup dep kn p n + speakerOutDevErrFrame dep la c kn r p n|

local notation "reads" => deviceRead dep la c kn
local notation "readLimit" j:max => Real.exp maxClockLogRate *
  (Real.sqrt (fpCapDevL2Sq dep kn) + Real.sqrt (fpOutDevL2Sq dep kn j))

include hk in
theorem deviceRead_bound : FrameBound dep (reads r) (readLimit r) := by
  have cap : FrameBound dep (capDevErrSup dep kn) (Real.sqrt (fpCapDevL2Sq dep kn)) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (fpCapDevL2Sq_nonneg dep kn)]
    exact unified_capDevErrSup_longRun_sq_le dep hk
  have play : FrameBound dep (speakerOutDevErrFrame dep la c kn r)
      (Real.sqrt (fpOutDevL2Sq dep kn r)) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (fpOutDevL2Sq_nonneg dep hk r)]
    exact unifiedTightSolution_outDev_longRun_sq_le dep la c hk r
  have h := cap.add play (measurable_capDevErrSup dep kn)
  refine FrameBound.scale (f := fun ω n => |capDevErrSup dep kn ω n +
    speakerOutDevErrFrame dep la c kn r ω n|) ?_ (Real.exp_pos _).le
  exact ⟨h.1, by simp only [sq_abs]; exact h.2⟩

private theorem sync_meas [Fintype H] (n : ℕ) :
    Measurable fun ω => (unifiedWorld dep ω).syncCost
      ((S).plays (unifiedWorld dep ω) la) n := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  obtain ⟨s, x, hs, hx, he⟩ := measurable_codedPlays_of_world
    (unifiedWorld_measurableWorld dep) (unifiedTightSolution_codedMeasurable dep la c kn) la
  have h (ω) : (S).plays (unifiedWorld dep ω) la = playsSG s x ω :=
    funext fun j => funext (he ω j)
  simp_rw [h]
  exact measurable_syncCost_gen (unifiedWorld_measurableWorld dep) hs hx n

omit [DecidableEq H] pop support in
include hk in
private theorem initial_nonneg (i : ℕ) : 0 ≤ offset i := by
  have hg := seconds_pos dep la c hk
  have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  exact ite_nonneg (by positivity) le_rfl

variable (kn) in
/-- Keep the command and device radius separate from the receiver's
clock interval until the playback and delivery charges can be combined. -/
private def HistoryBound (v : ℝ) (z : UnifiedSpace H R → Fin R → ℕ → ℝ) : Prop :=
  ∃ g : UnifiedSpace H R → ℕ → ℝ, (∀ n, Measurable fun ω => g ω n) ∧
    FrameBound dep g (Real.sqrt v) ∧ 0 ≤ v ∧
    ∀ ω i, (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la) i ≤
      ENNReal.ofReal ((g ω i + rms fun j => Real.exp maxClockLogRate * z ω j i)^2)

include hk in
/-- Charge the causal clock error once, at the first crossing of each
source frame. Both proofs can use this step even though they separate
device and oscillator errors differently. -/
private theorem history_bound [Fintype H] (hR : 0 < R)
    (b : ℝ) (hb : 0 ≤ b) (u : Fin R → UnifiedSpace H R → ℕ → ℝ) (v : Fin R → ℝ)
    (x z : UnifiedSpace H R → Fin R → ℕ → ℝ)
    (hu : ∀ j, FrameBound dep (u j) (v j)) (hm : ∀ j i, Measurable fun ω => u j ω i)
    (hn : ∀ ω j i, 0 ≤ u j ω i ∧ 0 ≤ x ω j i)
    (hw : ∀ ω j i, radius + Real.exp maxClockLogRate *
        (ProbeGrid.factor dep la c kn ω i * x ω j i) ≤ b + Real.exp maxClockLogRate * z ω j i)
    (hd : ∀ ω j i, coversRead dep la c kn j ω i (u j ω i + Real.exp maxClockLogRate * x ω j i)) :
    HistoryBound dep la c kn (speakerMean fun j => (b + v j)^2) z := by
  let f := fun j ω i => offset i + (b + u j ω i)
  let g := fun ω i => rms fun j => f j ω i
  have hf (j i) : Measurable fun ω => f j ω i :=
    measurable_const.add (measurable_const.add (hm j i))
  have hg (i) : Measurable fun ω => g ω i :=
    (measurable_const.mul (Finset.measurable_sum _ (fun j _ => (hf j i).pow_const 2))).sqrt
  have hf' (j) : FrameBound dep (f j) (b + v j) := by
    have hc : FrameBound dep (fun _ _ => b) b :=
      FrameBound.static hb
        (by rw [lintegral_const, measure_univ, mul_one])
    have h := (initial_bound dep la c (kn := kn)).add (hc.add (hu j) (fun _ => measurable_const))
      (fun _ => measurable_const)
    rwa [zero_add] at h
  have h := Charge.mean (dep := dep) hR (b := fun j ω i => ENNReal.ofReal ((f j ω i)^2))
    (a := fun j => (b + v j)^2) (fun j => Charge.of_sq (hf' j) (hf j))
  refine ⟨g,hg,⟨Real.sqrt_nonneg _,?_⟩,h.nonneg,?_⟩
  · rw [Real.sq_sqrt h.nonneg]
    simp only [g,rms_sq_eq hR]
    exact h.bound
  intro ω i
  obtain ⟨a,ha⟩ := sync_center dep la c hk ω i hR (fun j =>
    add_nonneg (hn ω j i).1 (mul_nonneg (Real.exp_pos _).le (hn ω j i).2)) (fun j => hd ω j i)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (rms_add (fun j => f j ω i)
    (fun j => Real.exp maxClockLogRate * z ω j i)))
  refine ProbeGrid.sync_le_shared _ _ i hR a _ fun j t ht => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (ha j t ht) (Real.sqrt_nonneg _)) ?_
  rw [← add_assoc, ← add_assoc, mul_add, mul_left_comm _ (Real.exp maxClockLogRate)]
  have hf₀ : 0 ≤ offset i + radius + u j ω i :=
    add_nonneg (add_nonneg (initial_nonneg dep la c hk i) (syncRadius_nonneg dep la c hk)) (hn ω j i).1
  refine (add_le_add (mul_le_of_le_one_left hf₀ (ProbeGrid.factor_le_one dep la c kn ω i))
    le_rfl).trans ?_
  have hwidth := hw ω j i
  unfold ProbeGrid.factor ProbeGrid.active at hwidth
  unfold f
  linarith only [hwidth]

private theorem history_charge [Fintype H] {v : ℝ} {z : UnifiedSpace H R → Fin R → ℕ → ℝ}
    (hz : FrameBound dep (fun ω i => rms fun j => Real.exp maxClockLogRate * z ω j i)
      (Real.sqrt (ProbeBand.widthMoment dep z).toReal))
    (hb : HistoryBound dep la c kn v z) :
    Charge dep (fun ω => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la))
      (ProbeBand.sync v (ProbeBand.widthMoment dep z).toReal) := by
  obtain ⟨g,hm,hg,_,h⟩ := hb
  let total := Real.sqrt v + Real.sqrt (ProbeBand.widthMoment dep z).toReal
  change Charge dep _ (total * total)
  rw [← sq]
  refine ⟨sq_nonneg _, sync_meas dep la c, le_trans ?_ (hg.add hz hm).2⟩
  exact limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right
    (lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (h ω) T) _)

include hk in
private theorem receiver_history [Fintype H] (hR : 0 < R) (z : UnifiedSpace H R → Fin R → ℕ → ℝ)
    (hz : ∀ ω j i, ProbeGrid.factor dep la c kn ω i *
      ProbeBand.directedWidth dep la c kn ω j i ≤ z ω j i) :
    HistoryBound dep la c kn (ProbeBand.base cfg tp) z := by
  have he : ProbeBand.base cfg tp = speakerMean (fun j => (radius + readLimit j)^2) := by
    unfold ProbeBand.base
    congr 1
    funext j
    rw [maxClockLogRateK_eq, captureFrameSq_real, playbackFrameSq_real, sq]
    rfl
  rw [he]
  refine history_bound dep la c hk hR (radius) (syncRadius_nonneg dep la c hk)
    (reads) (fun j => readLimit j) (ProbeBand.directedWidth dep la c kn)
    z (deviceRead_bound dep la c hk) ?_ ?_ ?_ ?_
  · exact fun j i => measurable_const.mul
      ((measurable_capDevErrSup dep kn i).add (selected_measurable dep la c j i)).abs
  · exact fun ω j i => ⟨mul_nonneg (Real.exp_pos _).le (abs_nonneg _),
      ProbeBand.directedWidth_nonneg dep la c hk ω j i⟩
  · exact fun ω j i => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hz ω j i) (Real.exp_pos _).le)
  · intro ω j i a
    rw [mul_add, add_comm (reads j ω i)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ProbeBand.error_le_directedWidth dep la c hk ω j a) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left ((endpointTimestampError_le dep la c j hk ω i a).2.trans
        (le_abs_self _)) (Real.exp_pos _).le)

include hk in
private theorem probe_charge [Fintype H] (hR : 0 < R) :
    Charge dep (fun ω => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la))
      (ProbeBand.sync (ProbeBand.base cfg tp) (ProbeBand.directedMoment dep la c kn).toReal) := by
  exact history_charge dep la c (ProbeBand.directedRisk_bound dep la c hk)
    (receiver_history dep la c hk hR _ fun ω j i => mul_le_of_le_one_left
      (ProbeBand.directedWidth_nonneg dep la c hk ω j i) (ProbeGrid.factor_le_one dep la c kn ω i))

local notation "clockStretch" => Real.exp maxClockLogRate
local notation "device" j:max => clockStretch * timingFrameRms cfg tp j 1 0

include hk in
private theorem sender_history [Fintype H] (hR : 0 < R) (b : ℝ) (hb : 0 ≤ b)
    (z : UnifiedSpace H R → Fin R → ℕ → ℝ)
    (hz : ∀ ω j i, radius + clockStretch * ProbeGrid.sharedWidth dep la c kn ω j i ≤
      b + clockStretch * z ω j i) :
    HistoryBound dep la c kn (speakerMean fun j => (b + device j)^2) z := by
  refine history_bound dep la c hk hR b hb
    (fun j => errorAt dep la c kn j (fun _ => 0)) (fun j => device j)
    (ProbeGrid.width dep la c kn) z ?_
    (fun j => errorAt_measurable dep la c j measurable_const) ?_ hz ?_
  · exact fun j => errorAt_bound dep la c hk j measurable_const
      (FrameBound.static le_rfl (by rw [lintegral_const, measure_univ, mul_one]))
  · exact fun ω j i => ⟨mul_nonneg (Real.exp_pos _).le (abs_nonneg _),
      (ProbeGrid.width_mem dep la c hk ω j i).1⟩
  · intro ω j i a
    unfold errorAt
    rw [← mul_add, add_comm (|_|)]
    exact mul_le_mul_of_nonneg_left ((ProbeGrid.error_le_width dep la c hk ω j a).trans
      (add_le_add le_rfl (le_abs_self _))) (Real.exp_pos _).le

include hk in
private theorem sender_charge [Fintype H] (hR : 0 < R) :
    Charge dep (fun ω => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la))
      (ProbeBand.sync (ProbeGrid.base cfg tp) (ProbeGrid.moment dep la c kn).toReal) := by
  have he : ProbeGrid.base cfg tp = speakerMean (fun j => (radius + device j)^2) := by
    unfold ProbeGrid.base
    congr 1
    funext j
    rw [maxClockLogRateK_eq, sq]
    rfl
  rw [he]
  exact history_charge dep la c (ProbeGrid.risk_bound dep la c hk)
    (sender_history dep la c hk hR (radius) (syncRadius_nonneg dep la c hk) _ fun _ _ _ => le_rfl)

variable (kn) in
/-- Put the common tolerance in the clock interval before taking the
mean of its square. The factor clockStretch is applied by widthMoment. -/
def ProbeGrid.guardedWidth (ω : UnifiedSpace H R) (j : Fin R) (n : ℕ) : ℝ :=
  radius / clockStretch + ProbeGrid.sharedWidth dep la c kn ω j n

variable (kn) in
theorem ProbeGrid.guardedWidth_eq (ω : UnifiedSpace H R) (j : Fin R) (n : ℕ) :
    clockStretch * ProbeGrid.guardedWidth dep la c kn ω j n =
      radius + clockStretch * ProbeGrid.sharedWidth dep la c kn ω j n := by
  rw [ProbeGrid.guardedWidth, mul_add, mul_div_cancel₀ _ (Real.exp_pos _).ne']

variable (kn) in
def ProbeGrid.guardedWidthMoment : ℝ≥0∞ :=
  ProbeBand.widthMoment dep (ProbeGrid.guardedWidth dep la c kn)

include hk in
private theorem guarded_charge [Fintype H] (hR : 0 < R) :
    Charge dep (fun ω => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la))
      (ProbeBand.sync (ProbeGrid.deviceBase cfg tp)
        (ProbeGrid.guardedWidthMoment dep la c kn).toReal) := by
  have he : ProbeGrid.deviceBase cfg tp = speakerMean (fun j => (0 + device j)^2) := by
    unfold ProbeGrid.deviceBase
    congr 1
    funext j
    rw [maxClockLogRateK_eq, zero_add, sq]
    rfl
  rw [he]
  refine history_charge dep la c
    (ProbeBand.rms_bound dep (w := ProbeGrid.guardedWidth dep la c kn)
      (ceiling := fun j => radius / clockStretch + ProbeGrid.radius cfg tp j (tp).syncBudget) ?_)
    (sender_history dep la c hk hR 0 le_rfl _ ?_)
  · intro ω j n
    obtain ⟨hn,hw⟩ := ProbeGrid.sharedWidth_mem dep la c hk ω j n
    exact ⟨add_nonneg (div_nonneg (syncRadius_nonneg dep la c hk) (Real.exp_pos _).le) hn,
      add_le_add le_rfl (hw.trans (ProbeGrid.width_mem dep la c hk ω j n).2)⟩
  · intro ω j n
    rw [zero_add, ProbeGrid.guardedWidth_eq]

variable (kn) in
/-- Radius at the first covering step. A frame with no listening pair
has zero synchronization cost even when a single clock is uncertain. -/
def ProbeBand.shared (ω : UnifiedSpace H R) (j : Fin R) (n : ℕ) :=
  ProbeGrid.factor dep la c kn ω n * ProbeBand.directedWidth dep la c kn ω j n

variable (kn) in
def ProbeBand.jointEnergy (ω : UnifiedSpace H R) (n : ℕ) :=
  (rms fun j => Real.exp maxClockLogRate * ProbeBand.shared dep la c kn ω j n)^2

/-- Same speaker average as the evaluator, with empty and singleton
sets of listeners charged zero. The directed width of an absent
listener is zero by definition of the first covering step. -/
theorem ProbeBand.jointEnergy_eq (n : ℕ) :
    ProbeBand.jointEnergy dep la c kn p n =
      (R : ℝ)⁻¹ * (ProbeGrid.syncShare R (ProbeGrid.active dep la c kn p n).card *
        ∑ j ∈ ProbeGrid.active dep la c kn p n,
          (Real.exp maxClockLogRate * ProbeBand.directedWidth dep la c kn p j n)^2) := by
  rw [ProbeBand.jointEnergy,ProbeBand.rms_sq,Finset.mul_sum _ _ (ProbeGrid.syncShare R _ : ℝ)]
  refine congrArg ((R : ℝ)⁻¹ * ·) ?_
  refine (sum_subset (s₁ := ProbeGrid.active dep la c kn p n) (subset_univ _) ?_).symm.trans ?_
  · intro i _ hi
    have h : ¬ PlaysFrame (F i) n := by
      intro hy
      exact hi (mem_filter.mpr ⟨mem_univ _, (playTime_isSome_iff ((W).speaker i).out (F i) n).mpr hy⟩)
    rw [ProbeBand.shared, ProbeBand.uncovered_directedWidth dep la c p i h,mul_zero,mul_zero]
    norm_num
  refine sum_congr rfl fun j _ => ?_
  rw [ProbeBand.shared,mul_left_comm, mul_pow,ProbeGrid.factor,
    Real.sq_sqrt (ProbeGrid.syncShare_mem _).1]

omit pop support in
theorem ProbeBand.split_square {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    ENNReal.ofReal ((x+y)^2) ≤ ENNReal.ofReal (1+a) * ENNReal.ofReal (x^2) +
      ENNReal.ofReal (ProbeBand.receiverPart a 1) * ENNReal.ofReal (y^2) := by
  change _ ≤ _ + ENNReal.ofReal ((1+1/a)*1) * _
  rw [mul_one,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+a),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+1/a),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_iff_right₀ ha).mp ?_)
  have he : a*(1+1/a) = a+1 := by rw [mul_add,mul_one,mul_one_div,div_self ha.ne']
  rw [mul_add,← mul_assoc a (1+1/a),he]
  linarith only [sq_nonneg (a*x-y)]

/-- The coefficient is constant across frames, so the evaluator can
multiply the time integral by it just once. -/
def ProbeBand.clockPrice (a : ℝ) : ℝ≥0∞ :=
  c.sync * ENNReal.ofReal (ProbeBand.receiverPart a 1)

variable (kn) in
def ProbeBand.clockPrefix (a : ℝ) (T : Time) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  ProbeBand.clockPrice c a * (unifiedWorld dep ω).accruedFrames
    (fun i => ENNReal.ofReal (ProbeBand.jointEnergy dep la c kn ω i)) T

include hk in
private theorem split_history [Fintype H] (hR : 0 < R) {a : ℝ} (ha : 0 < a)
    {x : Fin R → UnifiedSpace H R → ℕ → ℝ} {e : Fin R → ℝ}
    (hb : ∀ j, FrameBound dep (x j) (e j)) (hx : ∀ j n, Measurable fun ω => x j ω n) :
    ∃ f : UnifiedSpace H R → ℕ → ℝ≥0∞,
      Charge dep f ((c.sync : ℝ) * ProbeBand.fixedPart a (ProbeBand.base cfg tp) +
        (c.latency : ℝ) * speakerMean (fun j => LG + e j) +
        (c.tracking : ℝ) * speakerMean (fun j => (TR j + e j)^2)) ∧
      ∀ ω i, timingAtRead dep la c kn ω i (fun j => x j ω i)
        ((unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la) i) ≤ f ω i +
        ProbeBand.clockPrice c a * ENNReal.ofReal (ProbeBand.jointEnergy dep la c kn ω i) := by
  obtain ⟨g,hm,hg,hv,hs⟩ := receiver_history dep la c hk hR
    (ProbeBand.shared dep la c kn) (fun _ _ _ => le_rfl)
  have hc := (Charge.of_sq hg hm).scale (by positivity : 0 ≤ 1+a)
  rw [Real.sq_sqrt hv] at hc
  refine ⟨_,timingAtRead_charge dep la c hk hR hb hx hc,?_⟩
  intro ω i
  unfold timingAtRead ProbeBand.clockPrice
  rw [add_right_comm _ _ (_ * ENNReal.ofReal _), add_right_comm _ _ (_ * ENNReal.ofReal _),
    mul_assoc, ← mul_add]
  exact add_le_add (add_le_add (mul_le_mul_right ((hs ω i).trans (ProbeBand.split_square ha _ _)) _)
    le_rfl) le_rfl

end ProbePrice

private theorem played_of_some {i : ℕ} {t : ℝ} (ht : (W).playTime F r i = some t) :
    PlaysFrame (F r) i := by
  apply (playTime_isSome_iff ((W).speaker r).out (F r) i).mp
  change ((W).playTime F r i).isSome
  rw [ht]
  rfl

/-- The timing cost at this speaker vanishes on every uncovered frame. -/
private def covered (f : ℕ → Option ℝ) (i : ℕ) (a : ℝ) : ℝ :=
  if PlaysFrame f i then a else 0

include hk in
private theorem charged_delay_of_read {i : ℕ} {t : Time} {x : ℝ}
    (hread : coversRead dep la c kn r p i x) (ht : (W).playTime F r i = some t) :
    t - (W).source.capture i ≤ offset i + offset i + (LG + x) := by
  unfold initial
  split
  · have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
    linarith only [delay_of_read dep la c hk r p hread ht, hp, latency_pos dep la c hk]
  next hi =>
    rw [zero_add, zero_add]
    exact delay_after_start dep la c hk r p (not_lt.mp hi) hread ht

include hk in
private theorem charged_delay {i : ℕ} {t : Time} (ht : (W).playTime F r i = some t) :
    t - (W).source.capture i ≤ offset i + offset i + (LG + X r p i) :=
  charged_delay_of_read dep la c hk r p (endpoint_reading dep la c hk r p i) ht

include hk in
/-- The clock allowance extends only the late endpoint. Even if the
estimate is arbitrarily early, interpolation cannot advance a crossing
by more than one output period. The center is common to every speaker. -/
private theorem crossing_center {i : ℕ} {t : Time} (ht : (W).playTime F r i = some t) :
    |t - ((W).source.capture i + mid - P)| ≤ dist r true p i := by
  have hl := (unifiedTightSolution_playTime_bounds dep la c hk p r ht).1
  rw [neg_div] at hl
  have ho := initial_nonneg dep la c hk i
  have hr : 0 ≤ rest p i := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hf : mid ≤ floorAt r := by rw [floor_eq]; exact le_max_left ..
  change _ ≤ offset i + offset i + (floorAt r + rest p i)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hl, ho, hr, hf]
  linarith only [charged_delay dep la c hk r p ht, reading_split dep la c hk r p i,
    crossing_span dep la c (kn := kn) r, hf]

include hk in
private theorem sync_le (i : ℕ) (hR : 0 < R) (cross : Bool) :
    (W).syncCost F i ≤ (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal (covered (F j) i ((dist j cross p i)^2)) := by
  have center : ∃ a, ∀ j t, (W).playTime F j i = some t → |t-a| ≤ dist j cross p i := by
    cases cross
    · exact sync_center dep la c hk p i hR
        (fun j => reading_nonneg dep la c (kn := kn) j p i)
        (fun j => endpoint_reading dep la c hk j p i)
    exact ⟨(W).source.capture i + mid - P, fun j _ ht => crossing_center dep la c hk j p ht⟩
  obtain ⟨a, ha⟩ := center
  refine syncCost_le_avg_sq_dev (W) F i a _ (fun _ => ite_nonneg (sq_nonneg _) le_rfl)
    fun j t ht => ?_
  rw [covered, ite_eq_left (played_of_some dep la c j p ht), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha j t ht) 2

include hk in
/-- The actual synchronization objective, before the latency,
tracking or source-skip prices. Both centers use the admitted radius. -/
theorem admittedSync_charge [Fintype H] (hR : 0 < R) :
    Charge dep (fun ω => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la))
      (min (syncPrice false) (syncPrice true)) := by
  have hc := (sync_charge dep la c hk pairs hR false).min
    (sync_charge dep la c hk pairs hR true)
  refine hc.mono (sync_meas dep la c) ?_
  intro ω i
  have hb (cross : Bool) : (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la) i ≤
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal ((dist j cross ω i)^2) := by
    refine (sync_le dep la c hk ω i hR cross).trans
      (mul_le_mul_right (sum_le_sum fun j _ => ?_) _)
    unfold covered
    split
    · exact le_rfl
    · rw [ENNReal.ofReal_zero]; exact zero_le
  exact le_min (hb false) (hb true)

include hk in
private theorem timingOnlyBill_charge [Fintype H] (hR : 0 < R) :
    Charge dep (timingOnlyBill dep la c kn) (netFrames) :=
  timingAtSync_charge dep la c hk pairs hR (admittedSync_charge dep la c hk pairs hR)

variable (kn) in
private def delayLimit (i : ℕ) (x : Fin R → ℝ) : Prop :=
  ∀ j, 0 ≤ x j ∧ ∀ t, (W).playTime F j i = some t →
    t - (W).source.capture i ≤ G + x j ∧
    t - (W).source.capture i ≤ offset i + offset i + (LG + x j)

include hk in
private theorem reading_limit (i : ℕ) :
    delayLimit dep la c kn p i (fun j => X j p i) :=
  fun j => ⟨reading_nonneg dep la c (kn := kn) j p i, fun _ ht =>
    ⟨delay_le dep la c hk j p ht, charged_delay dep la c hk j p ht⟩⟩

private theorem latency_le (i : ℕ) {x : Fin R → ℝ} (hd : delayLimit dep la c kn p i x) :
    (W).latencyCost F i ≤ (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal (covered (F j) i (offset i + offset i + (LG + x j))) := by
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  unfold World.latencyAt World.latency
  cases ht : (W).playTime F j i with
  | none => exact zero_le
  | some t =>
    rw [covered, ite_eq_left (played_of_some dep la c j p ht)]
    exact ENNReal.ofReal_le_ofReal ((hd j).2 t ht).2

/-- Include the target once per frame even if it is correlated with
the set of playing speakers. -/
private def targetRemainder (g : ℝ) (t : ℝ) : ℝ :=
  (1 + P / Real.sqrt (g^2)) * (t^4 / (4*g^2))

include hk in
private theorem tracking_le (i : ℕ) (hR : 0 < R)
    {x : Fin R → ℝ} (hd : delayLimit dep la c kn p i x) :
    (W).trackingCost F i ≤
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (covered (F j) i ((Z j p i + x j)^2)) +
        ENNReal.ofReal (targetRemainder dep G ((W).target i)) := by
  have hg := seconds_pos dep la c hk
  have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  let target := (W).target i
  let rem := ENNReal.ofReal (targetRemainder dep G target)
  have ht : 0 ≤ target := (PathSample.targetLatencyAt_pos (extractHyper p.1)
    ((W).source.capture i)).le
  have hb (j : Fin R) : (W).trackingAt F j i ≤
      ENNReal.ofReal (covered (F j) i ((Z j p i + x j)^2)) + rem := by
    unfold World.trackingAt World.latency
    cases he : (W).playTime F j i with
    | none => exact zero_le
    | some t =>
      rw [covered, ite_eq_left (played_of_some dep la c j p he)]
      dsimp only [Option.map_some]
      have hx := (hd j).1
      have hl := (unifiedTightSolution_playTime_bounds dep la c hk p j he).1
      rw [neg_div] at hl
      have hu := ((hd j).2 t he).1
      rcases (targetWidth_cases dep la c (kn := kn) j p i).symm with ⟨h₁,h₂⟩ | hz
      · have ha : |t - (W).source.capture i - (W).target i| ≤ Z j p i + x j :=
          abs_le.mpr ⟨by linarith only [hl, h₂, hx], by linarith only [hu, h₁]⟩
        refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ha 2)
      rw [hz]
      have hd : (t - (W).source.capture i - target)^2 ≤
          max ((G + P + x j)^2) ((P+target)^2) := by
        rcases le_total (t - (W).source.capture i) target with hy|hy
        · rw [← neg_sq, neg_sub]
          exact le_max_of_le_right (pow_le_pow_left₀ (sub_nonneg.mpr hy)
            (by linarith only [hl]) 2)
        · exact le_max_of_le_left (pow_le_pow_left₀ (sub_nonneg.mpr hy)
            (by linarith only [hu, ht, hp]) 2)
      have hs := tracking_split hp.le (G + P + x j) target (sq_pos_of_pos hg)
      have hm : (P + Real.sqrt (G^2))^2 ≤ (G + P + x j)^2 := by
        rw [Real.sqrt_sq hg.le]
        exact pow_le_pow_left₀ (add_pos hp hg).le (by linarith only [hx]) _
      rw [max_eq_left hm] at hs
      exact (ENNReal.ofReal_le_ofReal (hd.trans hs)).trans ENNReal.ofReal_add_le
  refine (mul_le_mul_right (sum_le_sum (fun j _ => hb j)) _).trans_eq ?_
  rw [sum_add_distrib, mul_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hR.ne') (ENNReal.natCast_ne_top R), one_mul]

local notation "V" => dep.rate * Real.exp maxClockLogRate
local notation "Y" => fourthPrice dep.rate C (G^2)
local notation "bill" => timingBill dep la c kn

omit [DecidableEq H] pop support in
private theorem remainder_price (g t : ℝ) (hg : 0 < g) :
    c.tracking * ENNReal.ofReal (targetRemainder dep g t) * ENNReal.ofReal P =
      ENNReal.ofReal (fourthPrice dep.rate C (g^2)) * ENNReal.ofReal (t^4) := by
  have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
  have ht : 0 ≤ targetRemainder dep g t := by unfold targetRemainder; positivity
  rw [← ENNReal.ofReal_coe_nnreal (p := c.tracking), ← ENNReal.ofReal_mul c.tracking.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg c.tracking.coe_nonneg ht),
    ← ENNReal.ofReal_mul (fourth_nonneg dep c (sq_pos_of_pos hg)), fourthPrice_real]
  unfold targetRemainder
  congr 1
  ring

include hk in
private theorem remainder_le (T : Time) :
    (W).accruedFrames (fun n =>
      c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target n))) T ≤
        ENNReal.ofReal Y * targetSum dep p T := by
  unfold World.accruedFrames targetSum
  rw [tsum_eq_sum (s := range (sampleBudget dep T)), mul_sum]
  · refine sum_le_sum fun i _ => ?_
    split
    · have hp := (unifiedWorld_capture_sub_bounds dep p i.le_succ).2
      rw [Nat.cast_succ, add_sub_cancel_left, mul_one_div] at hp
      exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal hp) _).trans_eq
        (remainder_price dep c G _ (seconds_pos dep la c hk))
    exact zero_le
  intro i hi
  apply ite_eq_right
  intro hc
  exact hi (mem_range.mpr (Nat.cast_lt.mp
    ((unifiedWorld_capture_lt_bound dep p hc).trans_le (Nat.le_ceil _))))

omit support in
/-- Least nonnegative addition that covers a skip on top of the deterministic
timing allowance. This compares prices for one frame, before taking means. -/
theorem skipRemainder_le_iff (x : ℝ) :
    extra r ≤ x ↔ 0 ≤ x ∧ missPrice ≤ timingBase cfg tp C r + x := by
  change max 0 (missPrice - timingBase cfg tp C r) ≤ x ↔ _
  rw [max_le_iff, sub_le_iff_le_add']

omit [DecidableEq H] in
include hk in
private theorem capture_nonneg (n : ℕ) : 0 ≤ capDevErrSup dep kn p n := by
  have hr := dep.rate_pos
  have hb : 0 ≤ (cfg).blockDur := div_nonneg (Nat.cast_nonneg _) hr.le
  have hc : 0 ≤ (cfg).capBufDur := mul_nonneg (Nat.cast_nonneg _) hb
  have hq := devQErrEnv_nonneg p none
  have hd : 0 ≤ hostClockRateEnv p dep.sender + devClockRateEnv dep p none :=
    add_nonneg (hostClockRateEnv_nonneg p dep.sender)
      ((hostClockRateEnv_nonneg p (PathSample.devHost dep none)).trans (le_max_left _ _))
  have hl := hk.maxLat_pos
  have ha := hk.lqrClampDur_pos
  unfold capDevErrSup capRefSlipEnv capReadErrSup
  dsimp only
  split
  · positivity
  · unfold capCleanEnv
    dsimp only
    positivity

include hk in
private theorem base_le (i : ℕ) (h : ¬PlaysFrame (F r) i) (cross : Bool) :
    timingBase cfg tp C r ≤
      (c.sync : ℝ) * (dist r cross p i)^2 + c.latency * (offset i + offset i + (LG + X r p i)) +
        c.tracking * (Z r p i + X r p i)^2 := by
  let b := Real.exp maxClockLogRate * (reserve)
  have harm := (clockTerms_nonneg dep la c r hk).2.1
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (reserve_bounds dep la c hk r).1
  have hX : b ≤ X r p i := by
    have hz : speakerOutDevErrFrame dep la c kn r p i = 0 := by
      unfold speakerOutDevErrFrame
      exact dite_eq_right (show ¬ ∃ k, Covers (F r) k i from h)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) (Real.exp_pos _).le
    unfold timingEnvelope
    dsimp only
    rw [hz, mul_zero, add_zero, one_mul]
    have hz' : reserve ≤ retained p := le_sub_comm.mpr (min_le_left ..)
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hz'
      (mul_nonneg harm (hostPairClockRate_nonneg dep p _))) (capture_nonneg dep hk p i)
  have ho := initial_nonneg dep la c hk i
  have hs : radius + b ≤ dist r cross p i := by
    cases cross
    · exact le_add_of_nonneg_of_le ho (add_le_add le_rfl hX)
    have hf : radius + b ≤ floorAt r := by rw [floor_eq]; exact le_max_right ..
    have hr : 0 ≤ rest p i := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    exact le_add_of_nonneg_of_le (add_nonneg ho ho) (le_add_of_le_of_nonneg hf hr)
  obtain ⟨hf, hz⟩ := targetWidth_floor dep la c hk r p i
  unfold timingBase timingAtRadius
  rw [maxClockLogRateK_eq]
  change (c.sync : ℝ) * ((radius + b) * (radius + b)) + c.latency * (LG + b) +
    c.tracking * ((trackingFloor cfg tp C r + b) * (trackingFloor cfg tp C r + b)) ≤ _
  rw [← sq, ← sq]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ c.sync.coe_nonneg)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (add_nonneg ho ho)
      (add_le_add le_rfl hX)) c.latency.coe_nonneg))
    (mul_le_mul_of_nonneg_left ?_ c.tracking.coe_nonneg)
  · exact pow_le_pow_left₀ (add_nonneg (syncRadius_nonneg dep la c hk) hb) hs _
  · exact pow_le_pow_left₀ (add_nonneg hf hb) (add_le_add hz hX) _

variable (mode : OutputCharge)
local notation "J" => stepPrice dep.rate kn.speedBound C
local notation "rebate" => deliveryCredit cfg tp C mode
local notation "replacement" => (c.missed : ℝ) + rebate
local notation "skipPrice" => playbackRateCap (replacement) dep.rate
local notation "shiftedFloor" => (c.sync : ℝ) * mid^2 + premium
local notation "skipFloor" => List.foldr (fun j a => min (timingBase cfg tp C j) a)
  (shiftedFloor) (List.finRange R)

omit support in
private theorem skipPrice_le : skipPrice ≤ max missPrice skipFloor := by
  have hv := mul_pos dep.rate_pos (Real.exp_pos maxClockLogRateK)
  have hr : skipRoom cfg tp C = max 0 (skipFloor - missPrice) /
      (dep.rate * Real.exp maxClockLogRateK) := by
    simp only [sq]
    rfl
  have hx : rebate ≤ skipRoom cfg tp C := min_le_right ..
  rw [hr,le_div_iff₀ hv] at hx
  have he : skipPrice = missPrice + rebate * (dep.rate * Real.exp maxClockLogRateK) := by
    change ((c.missed : ℝ) + rebate) * dep.rate * Real.exp maxClockLogRateK =
      c.missed * dep.rate * Real.exp maxClockLogRateK + _
    ring
  rw [he]
  refine (add_le_add le_rfl hx).trans_eq ?_
  rw [← max_add_add_left, add_zero, add_sub_cancel]

omit support in
private theorem timingBase_min (init : ℝ) :
    (List.finRange R).foldr (fun j a => min (timingBase cfg tp C j) a) init ≤
      timingBase cfg tp C r := by
  have h (l : List (Fin R)) (hr : r ∈ l) :
      l.foldr (fun j a => min (timingBase cfg tp C j) a) init ≤ timingBase cfg tp C r := by
    induction l with
    | nil => contradiction
    | cons j l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hr with rfl|h
      · exact min_le_left ..
      exact (min_le_right ..).trans (ih h)
  exact h _ (List.mem_finRange _)

local notation "room" => unplayedRoom cfg tp C

omit support in
include hk in
/-- The two allocations together never exceed an individual speaker's
timing allowance on an uncovered frame, even when misses are free. -/
theorem unplayedRoom_bounds :
    0 ≤ room ∧ playbackRateCap (room * (c.missed : ℝ)) dep.rate ≤ timingBase cfg tp C r := by
  let m := playbackRateCap (c.missed : ℝ) dep.rate
  let least (rs : List (Fin R)) := rs.foldr (fun i a => min (timingBase cfg tp C i) a) (m+m)
  have hbase : 0 ≤ timingBase cfg tp C r := by
    let b := Real.exp maxClockLogRate * (reserve)
    have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (reserve_bounds dep la c hk r).1
    change 0 ≤ (c.sync : ℝ) * square (radius + Real.exp maxClockLogRateK * (reserve)) +
        c.latency * (LG + Real.exp maxClockLogRateK * (reserve)) +
        c.tracking * square (trackingFloor cfg tp C r + Real.exp maxClockLogRateK * (reserve))
    rw [maxClockLogRateK_eq]
    exact add_nonneg (add_nonneg (mul_nonneg c.sync.coe_nonneg (mul_self_nonneg _))
      (mul_nonneg c.latency.coe_nonneg (add_nonneg (latency_pos dep la c hk).le hb)))
      (mul_nonneg c.tracking.coe_nonneg (mul_self_nonneg _))
  have he : playbackRateCap (room * (c.missed : ℝ)) dep.rate = room * m := by
    unfold m playbackRateCap
    change (room * (c.missed : ℝ)) * dep.rate * Real.exp maxClockLogRateK =
      room * ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRateK)
    simp only [mul_assoc]
  rw [he]
  change 0 ≤ (if decide (0 < m) then max 0 (least (List.finRange R)) / m else 0) ∧
    (if decide (0 < m) then max 0 (least (List.finRange R)) / m else 0) * m ≤ _
  simp only [decide_eq_true_eq]
  split
  · next hm =>
      refine ⟨div_nonneg (le_max_left ..) hm.le, ?_⟩
      rw [div_mul_cancel₀ _ hm.ne']
      exact max_le hbase (timingBase_min dep la c (kn := kn) r (m+m))
  · rw [zero_mul]
    exact ⟨le_rfl,hbase⟩

omit support in
private theorem skipPrice_speaker :
    skipPrice ≤ timingBase cfg tp C r + extra r := by
  obtain ⟨hn,hm⟩ := (skipRemainder_le_iff dep la c (kn := kn) r (extra r)).mp le_rfl
  exact (skipPrice_le dep la c (kn := kn) mode).trans
    (max_le hm ((timingBase_min dep la c (kn := kn) r (shiftedFloor)).trans
      (le_add_of_nonneg_right hn)))

omit support in
private theorem skipPrice_shifted : skipPrice ≤ shiftedFloor := by
  have h (l : List (Fin R)) :
      l.foldr (fun j a => min (timingBase cfg tp C j) a) (shiftedFloor) ≤ shiftedFloor := by
    induction l with
    | nil => exact le_rfl
    | cons j l ih => exact (min_le_right ..).trans ih
  refine (skipPrice_le dep la c (kn := kn) mode).trans (max_le ?_ (h _))
  rw [premium_eq]
  exact sub_le_iff_le_add'.mp (le_max_right ..)

include hk in
/-- Replace all three unused timing charges by the price of a skipped
source frame. Keep this comparison inside the sum over receivers. -/
private theorem joint_le {rate supplement : ℝ}
    (hm : rate ≤ timingBase cfg tp C r + supplement) (i : ℕ) (cross : Bool) :
    c.sync * ENNReal.ofReal (covered (F r) i ((dist r cross p i)^2)) +
      c.latency * ENNReal.ofReal (covered (F r) i (offset i + offset i + (LG + X r p i))) +
      c.tracking * ENNReal.ofReal (covered (F r) i ((Z r p i + X r p i)^2)) +
      ENNReal.ofReal rate * (unplayedAt (F r) i : ℝ≥0∞) ≤
    c.sync * ENNReal.ofReal ((dist r cross p i)^2) +
      c.latency * ENNReal.ofReal (offset i + offset i + (LG + X r p i)) +
      c.tracking * ENNReal.ofReal ((Z r p i + X r p i)^2) + ENNReal.ofReal supplement := by
  by_cases h : PlaysFrame (F r) i
  · simp only [covered,ite_eq_left h,unplayedAt_of h,Nat.cast_zero,mul_zero]
    exact add_le_add le_rfl zero_le
  simp only [covered,ite_eq_right h,unplayedAt_of_not h,Nat.cast_one,mul_one,
    ENNReal.ofReal_zero,mul_zero,zero_add]
  refine (ENNReal.ofReal_le_ofReal
    (hm.trans (add_le_add (base_le dep la c hk r p i h cross) le_rfl))).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  refine ENNReal.ofReal_add_le.trans (add_le_add
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) ?_)
  all_goals rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

omit pop support in
/-- Moving the comparison time by the price ratio cancels the entire
linear dependence on the location of a crossing within the interval. -/
theorem timingShift_cost (hs : 0 < (c.sync : ℝ)) (a y : ℝ) :
    (c.sync : ℝ) * (y - shift)^2 + c.latency * (a + y) =
      c.sync * y^2 + (c.latency * a + c.sync * shift^2) := by
  have eq : ((c.sync : ℝ) + c.sync) * shift = c.latency := by
    unfold timingShift
    rw [ite_eq_left (show AlgScalar.lt s0 (C).sync = true from decide_eq_true hs)]
    exact mul_div_cancel₀ _ (add_pos hs hs).ne'
  have h := congrArg (fun x : ℝ => x * y) eq
  linarith only [h]

/-- One shift b and supplement x must work for every allowed width w.
The relaxed latency a + y includes the early interpolation period.
A skip costs m and can occur at the minimum width a. -/
def CoversCrossing (m a b x : ℝ) : Prop :=
  (∀ w y : ℝ, a ≤ w → -a ≤ y → y ≤ w →
    (c.sync : ℝ) * (y-b)^2 + c.latency * (a+y) ≤ c.sync * w^2 + x) ∧
  m ≤ c.sync * a^2 + x

omit pop support in
theorem crossingPremium_covers (hs : 0 < (c.sync : ℝ)) :
    CoversCrossing c missPrice mid shift premium := by
  rw [premium_eq]
  refine ⟨fun w y hw hl hu => ?_, sub_le_iff_le_add'.mp (le_max_right ..)⟩
  have hy : |y| ≤ w := abs_le.mpr ⟨(neg_le_neg hw).trans hl, hu⟩
  rw [timingShift_cost c hs mid y]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hs.le) (le_max_left ..)
  rw [← sq_abs y]
  exact pow_le_pow_left₀ (abs_nonneg _) hy 2

omit pop support in
include hk in
/-- No other common center lowers the fixed supplement for this
interval comparison. The interval may include unrealizable crossings. -/
theorem crossingPremium_le_of_covers (hR : 0 < R) (hs : 0 < (c.sync : ℝ))
    {b x : ℝ} (h : CoversCrossing c missPrice mid b x) : premium ≤ x := by
  rw [premium_eq]
  refine max_le ?_ (sub_le_iff_le_add'.mpr h.2)
  have hm := crossing_nonneg dep la c hk hR
  have hδ : 0 ≤ shift := by
    unfold timingShift
    rw [ite_eq_left (show AlgScalar.lt s0 (C).sync = true from decide_eq_true hs)]
    exact div_nonneg c.latency.coe_nonneg (add_pos hs hs).le
  have endpoint (w y : ℝ) (hw : mid ≤ w) (hl : -mid ≤ y) (hu : y ≤ w)
      (he : y^2 = w^2) (hd : (y-shift)^2 ≤ (y-b)^2) :
      (c.latency : ℝ) * mid + c.sync * shift^2 ≤ x := by
    have hp := (add_le_add (mul_le_mul_of_nonneg_left hd hs.le) le_rfl).trans (h.1 w y hw hl hu)
    rw [timingShift_cost c hs, he] at hp
    exact le_of_add_le_add_left hp
  have hn : -mid ≤ mid := (neg_nonpos.mpr hm).trans hm
  rcases le_total b shift with hb | hb
  · let w := max mid shift
    have hw : mid ≤ w := le_max_left ..
    exact endpoint w w hw (hn.trans hw) le_rfl rfl
      (pow_le_pow_left₀ (sub_nonneg.mpr (le_max_right ..)) (sub_le_sub_left hb w) 2)
  refine endpoint mid (-mid) le_rfl le_rfl hn (neg_sq _) ?_
  rw [← neg_sq (-mid - shift), ← neg_sq (-mid - b), neg_sub, neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((neg_nonpos.mpr hm).trans hδ)) (sub_le_sub hb le_rfl) 2

include hk in
private theorem crossing_width (i : ℕ) : mid ≤ dist r true p i := by
  have ho := initial_nonneg dep la c hk i
  have hr : 0 ≤ rest p i := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hf : mid ≤ floorAt r := by rw [floor_eq]; exact le_max_left ..
  exact le_add_of_nonneg_of_le (add_nonneg ho ho) (le_add_of_le_of_nonneg hf hr)

include hk in
private theorem shifted_play_le (hs : 0 < (c.sync : ℝ)) {i : ℕ} {t : ℝ}
    (ht : (W).playTime F r i = some t) :
    c.sync * ENNReal.ofReal ((t - ((W).source.capture i + mid - P + shift))^2) +
      c.latency * ENNReal.ofReal (t - (W).source.capture i) ≤
    c.sync * ENNReal.ofReal ((dist r true p i)^2) + ENNReal.ofReal premium := by
  let y := t - ((W).source.capture i + mid - P)
  have hd : t - (W).source.capture i ≤ mid + y := by
    have hp : 0 < P := div_pos (Real.exp_pos _) dep.rate_pos
    unfold y
    linarith only [hp]
  have hy : 0 ≤ mid + y := by
    have hl := (unifiedTightSolution_playTime_bounds dep la c hk p r ht).1
    rw [neg_div] at hl
    unfold y
    linarith only [hl]
  refine (add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal hd) _)).trans ?_
  rw [← sub_sub, ← ENNReal.ofReal_coe_nnreal (p := c.sync),
    ← ENNReal.ofReal_coe_nnreal (p := c.latency),
    ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul c.latency.coe_nonneg,
    ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_add (mul_nonneg hs.le (sq_nonneg _))
      (mul_nonneg c.latency.coe_nonneg hy)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  exact (crossingPremium_covers dep la c (kn := kn) hs).1 _ y
    (crossing_width dep la c hk r p i) (neg_le_iff_add_nonneg'.mpr hy)
    (abs_le.mp (crossing_center dep la c hk r p ht)).2

include hk in
private theorem shifted_skip_le (i : ℕ) :
    ENNReal.ofReal skipPrice ≤
      c.sync * ENNReal.ofReal ((dist r true p i)^2) + ENNReal.ofReal premium := by
  have hw := crossing_width dep la c hk r p i
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (crossing_nonneg dep la c hk (Fin.pos r)) hw 2) c.sync.coe_nonneg
  rw [← ENNReal.ofReal_coe_nnreal (p := c.sync), ← ENNReal.ofReal_mul c.sync.coe_nonneg]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  exact (skipPrice_shifted dep la c (kn := kn) mode).trans (add_le_add he le_rfl)

variable (kn) in
private def shiftedSq (i : ℕ) : ℝ :=
  match (W).playTime F r i with
  | none => 0
  | some t => (t - ((W).source.capture i + mid - P + shift))^2

include hk in
private theorem shifted_speaker_le (hs : 0 < (c.sync : ℝ)) (i : ℕ) :
    c.sync * ENNReal.ofReal (shiftedSq dep la c kn r p i) +
      c.latency * (W).latencyAt F r i +
      c.tracking * ENNReal.ofReal (covered (F r) i ((Z r p i + X r p i)^2)) +
      ENNReal.ofReal skipPrice * (unplayedAt (F r) i : ℝ≥0∞) ≤
    c.sync * ENNReal.ofReal ((dist r true p i)^2) + ENNReal.ofReal premium +
      c.tracking * ENNReal.ofReal ((Z r p i + X r p i)^2) := by
  unfold shiftedSq World.latencyAt World.latency
  cases ht : (W).playTime F r i with
  | some t =>
    have h := played_of_some dep la c r p ht
    simp only [Option.map_some, covered, ite_eq_left h, unplayedAt_of h, Nat.cast_zero,
      mul_zero, add_zero]
    exact add_le_add (shifted_play_le dep la c hk r p hs ht) le_rfl
  | none =>
    have h : ¬ PlaysFrame (F r) i := by
      intro he
      have ht' := (playTime_isSome_iff ((W).speaker r).out (F r) i).mpr he
      change ((W).playTime F r i).isSome at ht'
      rw [ht] at ht'
      contradiction
    simp only [Option.map_none, covered, ite_eq_right h, unplayedAt_of_not h, Nat.cast_one,
      mul_one, ENNReal.ofReal_zero, mul_zero, zero_add]
    exact le_add_right (shifted_skip_le dep la c hk r p mode i)

/-- Convert the count of unplayed frames into a duration-weighted
cost using the shortest possible source period. -/
private theorem unplayed_le {rep : ℝ} (hm : 0 ≤ rep) (T : Time) (hex : ∃ n, T ≤ (W).source.capture n) :
    (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal rep * (neverPlayed (F j) (Nat.find hex) : ℝ≥0∞) ≤
    (W).accruedFrames (fun i => (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal (playbackRateCap rep dep.rate) * (unplayedAt (F j) i : ℝ≥0∞)) T := by
  have hd (i : ℕ) : ENNReal.ofReal rep ≤ ENNReal.ofReal (playbackRateCap rep dep.rate) *
      ENNReal.ofReal ((W).source.capture (i+1) - (W).source.capture i) := by
    have hp := (unifiedWorld_capture_sub_bounds dep p i.le_succ).1
    rw [Nat.cast_succ, add_sub_cancel_left, mul_one_div, Real.exp_neg] at hp
    refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal hp) _)
    have hr := dep.rate_pos
    change ENNReal.ofReal rep ≤ ENNReal.ofReal
      (rep * dep.rate * Real.exp maxClockLogRateK) * _
    rw [maxClockLogRateK_eq, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hm hr.le) (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by field_simp)
  rw [World.accruedFrames_eq_sum _ _ hex]
  simp only [neverPlayed_eq_sum, Nat.cast_sum, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  exact (mul_le_mul_right (mul_le_mul_left (hd i) (unplayedAt (F j) i : ℝ≥0∞)) _).trans_eq
    (by ac_rfl)

include hk in
private theorem timingAtRead_le (hR : 0 < R) (i : ℕ)
    {x : Fin R → ℝ} (hd : delayLimit dep la c kn p i x) :
    c.sync * (W).syncCost F i + c.latency * (W).latencyCost F i + c.tracking * (W).trackingCost F i ≤
    timingAtRead dep la c kn p i x ((W).syncCost F i) +
      c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target i)) := by
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_right (latency_le dep la c p i hd) _))
    (mul_le_mul_right (tracking_le dep la c hk p i hR hd) _)).trans ?_
  rw [mul_add, ← add_assoc]
  unfold timingAtRead
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) le_rfl
  all_goals
    refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun j _ => ?_) _) _
    unfold covered
    split
    · exact le_rfl
    · rw [ENNReal.ofReal_zero]; exact zero_le

include hk in
private theorem frame_price_le {rate : ℝ} (supplement : Fin R → ℝ)
    (hm : ∀ j, rate ≤ timingBase cfg tp C j + supplement j)
    (hR : 0 < R) (i : ℕ) (cross : Bool) :
    c.sync * (W).syncCost F i + c.latency * (W).latencyCost F i + c.tracking * (W).trackingCost F i +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal rate * (unplayedAt (F j) i : ℝ≥0∞) ≤
    timingOnly dep la c kn p cross i +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (supplement j) +
      c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target i)) := by
  have hd := reading_limit dep la c hk p i
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_right (sync_le dep la c hk p i hR cross) _)
    (mul_le_mul_right (latency_le dep la c p i hd) _))
    (mul_le_mul_right (tracking_le dep la c hk p i hR hd) _)) le_rfl).trans ?_
  rw [mul_add, ← add_assoc, add_right_comm]
  refine add_le_add ?_ le_rfl
  unfold timingOnly timingAtSync timingAtRead
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [mul_left_comm (c.sync : ℝ≥0∞) (R : ℝ≥0∞)⁻¹,
    mul_left_comm (c.latency : ℝ≥0∞) (R : ℝ≥0∞)⁻¹,
    mul_left_comm (c.tracking : ℝ≥0∞) (R : ℝ≥0∞)⁻¹, ← mul_add]
  exact mul_le_mul_right (joint_le dep la c hk j p (hm j) i cross) _

include hk in
private theorem frame_shifted_le (hR : 0 < R) (hs : 0 < (c.sync : ℝ)) (i : ℕ) :
    c.sync * (W).syncCost F i + c.latency * (W).latencyCost F i + c.tracking * (W).trackingCost F i +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal skipPrice * (unplayedAt (F j) i : ℝ≥0∞) ≤
    shiftedBill dep la c kn p i +
      c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target i)) := by
  have hsync := syncCost_le_avg_sq_dev (W) F i ((W).source.capture i + mid - P + shift)
    (fun j => shiftedSq dep la c kn j p i)
    (fun j => by unfold shiftedSq; split; exact le_rfl; exact sq_nonneg _)
    (fun j t ht => by rw [shiftedSq, ht])
  have hp : ENNReal.ofReal premium = (R : ℝ≥0∞)⁻¹ * ∑ _j : Fin R, ENNReal.ofReal premium := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hR.ne') (ENNReal.natCast_ne_top R), one_mul]
  have hd := reading_limit dep la c hk p i
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_right hsync _) le_rfl)
    (mul_le_mul_right (tracking_le dep la c hk p i hR hd) _)) le_rfl).trans ?_
  rw [mul_add, ← add_assoc, add_right_comm]
  refine add_le_add ?_ le_rfl
  unfold shiftedBill World.latencyCost
  rw [hp]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [mul_left_comm (c.sync : ℝ≥0∞) (R : ℝ≥0∞)⁻¹,
    mul_left_comm (c.latency : ℝ≥0∞) (R : ℝ≥0∞)⁻¹,
    mul_left_comm (c.tracking : ℝ≥0∞) (R : ℝ≥0∞)⁻¹, ← mul_add]
  exact mul_le_mul_right (shifted_speaker_le dep la c hk j p mode hs i) _

include hk in
private theorem accruedAtRead_le (hR : 0 < R) (T : Time) {x : ℕ → Fin R → ℝ}
    (hd : ∀ i, delayLimit dep la c kn p i (x i)) :
    c.sync * (W).accruedFrames ((W).syncCost F) T +
      c.latency * (W).accruedFrames ((W).latencyCost F) T +
      c.tracking * (W).accruedFrames ((W).trackingCost F) T ≤
    (W).accruedFrames (fun i => timingAtRead dep la c kn p i (x i) ((W).syncCost F i)) T +
      ENNReal.ofReal Y * targetSum dep p T := by
  refine le_trans ?_ (add_le_add le_rfl (remainder_le dep la c hk p T))
  rw [World.accruedFrames_weighted, ← one_mul ((W).accruedFrames _ T),
    World.accruedFrames_weighted, ← one_mul ((W).accruedFrames
      (fun i => timingAtRead dep la c kn p i (x i) ((W).syncCost F i)) T),
    ← one_mul ((W).accruedFrames (fun n =>
      c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target n))) T),
    World.accruedFrames_weighted]
  refine (W).accruedFrames_mono (fun i => ?_) T
  simp only [one_mul]
  exact timingAtRead_le dep la c hk p hR i (hd i)

include hk in
private theorem timingOnlyBill_le (hR : 0 < R) (T : Time) (hex : ∃ n, T ≤ (W).source.capture n) :
    c.sync * (W).accruedFrames ((W).syncCost F) T +
      c.latency * (W).accruedFrames ((W).latencyCost F) T +
      c.tracking * (W).accruedFrames ((W).trackingCost F) T +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (0 : ℝ) * (neverPlayed (F j) (Nat.find hex) : ℝ≥0∞) ≤
    (W).accruedFrames (timingOnlyBill dep la c kn p) T + ENNReal.ofReal Y * targetSum dep p T := by
  simp only [ENNReal.ofReal_zero,zero_mul,sum_const_zero,mul_zero,add_zero]
  exact accruedAtRead_le dep la c hk p hR T (reading_limit dep la c hk p)

include hk in
private theorem accrue_frame_price {rep : ℝ} (hr : 0 ≤ rep) (frames : ℕ → ℝ≥0∞)
    (h : ∀ i, c.sync * (W).syncCost F i + c.latency * (W).latencyCost F i +
      c.tracking * (W).trackingCost F i +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (playbackRateCap rep dep.rate) *
        (unplayedAt (F j) i : ℝ≥0∞) ≤
      frames i + c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target i)))
    (T : Time) (hex : ∃ n, T ≤ (W).source.capture n) :
    c.sync * (W).accruedFrames ((W).syncCost F) T +
      c.latency * (W).accruedFrames ((W).latencyCost F) T +
      c.tracking * (W).accruedFrames ((W).trackingCost F) T +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal rep * (neverPlayed (F j) (Nat.find hex) : ℝ≥0∞) ≤
    (W).accruedFrames frames T + ENNReal.ofReal Y * targetSum dep p T := by
  refine (add_le_add le_rfl (unplayed_le dep la c (kn := kn) p hr T hex)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (remainder_le dep la c hk p T))
  rw [World.accruedFrames_weighted, ← one_mul ((W).accruedFrames _ T),
    World.accruedFrames_weighted, ← one_mul ((W).accruedFrames _ T),
    ← one_mul ((W).accruedFrames (fun i => (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
      ENNReal.ofReal (playbackRateCap rep dep.rate) * (unplayedAt (F j) i : ℝ≥0∞)) T),
    World.accruedFrames_weighted, ← one_mul ((W).accruedFrames frames T),
    ← one_mul ((W).accruedFrames (fun n =>
      c.tracking * ENNReal.ofReal (targetRemainder dep G ((W).target n))) T),
    World.accruedFrames_weighted]
  simpa only [one_mul] using (W).accruedFrames_mono h T

include hk in
private theorem frame_bill_le (hR : 0 < R) (T : Time) (hex : ∃ n, T ≤ (W).source.capture n) :
    c.sync * (W).accruedFrames ((W).syncCost F) T +
      c.latency * (W).accruedFrames ((W).latencyCost F) T +
      c.tracking * (W).accruedFrames ((W).trackingCost F) T +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal (replacement) * (neverPlayed (F j) (Nat.find hex) : ℝ≥0∞) ≤
    (W).accruedFrames (bill p) T + ENNReal.ofReal Y * targetSum dep p T := by
  have hr := add_nonneg c.missed.coe_nonneg (deliveryCredit_bounds dep la c hk mode).1
  refine accrue_frame_price dep la c hk p hr (bill p) (fun i => ?_) T hex
  have ht := frame_price_le dep la c hk p extra (fun j => skipPrice_speaker dep la c
    (kn := kn) j mode) hR i
  have h := le_min (ht false) (ht true)
  rw [min_add_add_right] at h
  unfold timingBill
  split
  · next hs =>
      rw [← min_add_add_right]
      exact le_min h (frame_shifted_le dep la c hk p mode hR hs i)
  exact h

omit support in
private theorem smoothRoughRate_eq :
    smoothRoughRate cfg tp = tightSmoothRoughRate dep la c kn := by
  unfold smoothRoughRate
  let u := kn.speedBound
  let q := fun n : ℕ => (n : ℝ)
  change ((dep.rate+dep.rate) * Real.exp (q 5 * maxClockLogRateK) *
    square (min (u+u) ((tp).playout.gain * (u+u))) +
    q 200 * square (1+u) * Real.exp (q 11 * maxClockLogRateK) *
      ((R : ℝ) * wanderPairSq) / dep.rate) * (dep.rate * Real.exp maxClockLogRateK) = _
  rw [← two_mul u, ← two_mul dep.rate, maxClockLogRateK_eq]
  have hsq (x : ℝ) : square x = x^2 := (sq _).symm
  norm_num only [hsq, q, Nat.cast_ofNat]
  rfl

variable (kn) in
private def smoothSum (T : Time) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  (unifiedWorld dep ω).accruedOutputs
    (smoothRoughness (unifiedWorld dep ω) ((S).plays (unifiedWorld dep ω) la)) T

local notation "startup" => chargeStartup dep c mode kn.speedBound rebate
local notation "A" => (mode.price (c.missed : ℝ) J kn.speedBound rebate -
  slotDiscount rebate)
local notation "bias" => (chargeBias mode (c.missed : ℝ) J kn.speedBound rebate +
  creditBoundary dep kn rebate)
private def smoothWeight (b : Bool) (weights : Weights) : ℝ≥0 := if b then weights.roughness else 0
local notation "deferred" => smoothWeight mode.separatesSmooth c
local notation "charge" => ENNReal.ofReal A + ENNReal.ofReal Y * ENNReal.ofReal targetFourth
local notation "smooth" => smoothSum dep la c kn

/-- The frame and output comparisons must agree on the transfer price
of each uncovered frame. Set it to zero if outputs pay all skips. -/
private def FrameBudget (rep : ℝ) (frames : UnifiedSpace H R → ℕ → ℝ≥0∞) : Prop :=
  ∀ (p : UnifiedSpace H R) (T : Time) (hex : ∃ n, T ≤ (unifiedWorld dep p).source.capture n),
    let w := unifiedWorld dep p
    let f := (S).plays w la
    c.sync * w.accruedFrames (w.syncCost f) T +
      c.latency * w.accruedFrames (w.latencyCost f) T +
      c.tracking * w.accruedFrames (w.trackingCost f) T +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal rep * (neverPlayed (f j) (Nat.find hex) : ℝ≥0∞) ≤
    w.accruedFrames (frames p) T + ENNReal.ofReal Y * targetSum dep p T

private def OutputBudget (rep : ℝ) (early : Weights) (initialFee slot : ℝ)
    (addend : Time → UnifiedSpace H R → ℝ≥0∞) : Prop :=
  ∀ (p : UnifiedSpace H R) (T : Time) (N : ℕ),
    (∀ n, (unifiedWorld dep p).source.capture n < T → n < N) →
    let w := unifiedWorld dep p
    let f := (S).plays w la
    c.roughness * w.accruedOutputs (billedRoughness mode.separatesSmooth w f) T +
      c.missed * w.accruedOutputs (fun i k => (missedAt (f i) k : ℝ≥0∞)) T ≤
    preCaptureCost dep early p +
      (ENNReal.ofReal initialFee + ENNReal.ofReal slot * sampleBudget dep T) +
      (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R,
        ENNReal.ofReal rep * (neverPlayed (f j) N : ℝ≥0∞) + addend T p

local notation "slotCharge " x:max => (ENNReal.ofReal x + ENNReal.ofReal Y * ENNReal.ofReal targetFourth)

private theorem integrated_le [Fintype H]
    {rep cost : ℝ} {frames : UnifiedSpace H R → ℕ → ℝ≥0∞}
    (chargeF : Charge dep frames cost)
    (cover : FrameBudget dep la c (kn := kn) rep frames)
    (early : Weights) (initialFee slot : ℝ) (addend : Time → UnifiedSpace H R → ℝ≥0∞)
    (hpay : OutputBudget dep la c (kn := kn) mode rep early initialFee slot addend)
    (T : Time) :
    (∫⁻ ω, (unifiedWorld dep ω).accruedCost ((S).plays (unifiedWorld dep ω) la) c T
        ∂unifiedMeasure) ≤
    (((preCaptureMean dep early + ENNReal.ofReal initialFee) +
        slotCharge slot * (sampleBudget dep T : ℝ≥0∞)) +
      ∫⁻ ω, (unifiedWorld dep ω).accruedFrames (frames ω) T ∂unifiedMeasure) +
      (∫⁻ ω, addend T ω + deferred * smooth T ω ∂unifiedMeasure) := by
  have h (ω : UnifiedSpace H R) :
      (unifiedWorld dep ω).accruedCost ((S).plays (unifiedWorld dep ω) la) c T ≤
      ((preCaptureCost dep early ω + ((ENNReal.ofReal initialFee +
          ENNReal.ofReal slot * sampleBudget dep T) + ENNReal.ofReal Y * targetSum dep ω T)) +
        (unifiedWorld dep ω).accruedFrames (frames ω) T) + (addend T ω + deferred * smooth T ω) := by
    unfold World.accruedCost
    have regroup (a b d e : ℝ≥0∞) : a+(b+d)+e = (a+(b+e))+d := by ac_rfl
    have hdef : c.roughness * (if mode.separatesSmooth then smooth T ω else 0) =
        (deferred : ℝ≥0∞) * smooth T ω := by cases mode.separatesSmooth <;> simp [smoothWeight]
    rw [accrued_roughness_eq mode.separatesSmooth, mul_add, regroup, ← add_assoc _ (addend T ω)]
    refine add_le_add ?_ hdef.le
    have hex : ∃ n, T ≤ (unifiedWorld dep ω).source.capture n := by
      refine ⟨sampleBudget dep T, le_of_not_gt fun h => ?_⟩
      exact (Nat.lt_irrefl (sampleBudget dep T)) (Nat.cast_lt.mp
        ((unifiedWorld_capture_lt_bound dep ω h).trans_le (Nat.le_ceil _)))
    have hn (n : ℕ) (ht : (unifiedWorld dep ω).source.capture n < T) : n < Nat.find hex :=
      lt_of_not_ge fun h => ht.not_ge ((Nat.find_spec hex).trans
        ((unifiedWorld dep ω).source.capture_strictMono.monotone h))
    refine (add_le_add le_rfl (hpay ω T (Nat.find hex) hn)).trans ?_
    rw [← add_assoc, add_left_comm]
    exact (add_le_add (add_le_add le_rfl (cover ω T hex))
      le_rfl).trans_eq (by ac_rfl)
  have hm : Measurable (fun ω => targetSum dep ω T) :=
    Finset.measurable_sum _ fun i _ =>
      ((unifiedWorld_measurableWorld dep).target i |>.pow_const 4).ennreal_ofReal
  have hf := chargeF.meas_acc T
  have hmain : Measurable fun ω => (preCaptureCost dep early ω + ((ENNReal.ofReal initialFee +
      ENNReal.ofReal slot * sampleBudget dep T) + ENNReal.ofReal Y * targetSum dep ω T)) +
      (unifiedWorld dep ω).accruedFrames (frames ω) T :=
    ((measurable_preCaptureCost dep _).add
      (measurable_const.add (measurable_const.mul hm))).add hf
  refine (lintegral_mono (μ := unifiedMeasure) h).trans_eq ?_
  rw [lintegral_add_left hmain, lintegral_add_right _ hf,
    lintegral_add_left (measurable_preCaptureCost dep _), lintegral_add_left measurable_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, targetSum_mean,
    lintegral_const, measure_univ, mul_one, add_mul]
  unfold preCaptureMean
  ac_rfl

local notation "U" => timingRate cfg tp C Real.pi pairs
local notation "L" => tightSmoothRoughRate dep la c kn

variable (kn) in
private def comparisonRate : ℝ≥0∞ :=
  (ENNReal.ofReal V * charge + ENNReal.ofReal frameRate) + deferred * ENNReal.ofReal L

local notation "comparison" => comparisonRate dep la c kn pairs

include hk in
private theorem drift_floor :
    0 ≤ Real.exp maxClockLogRate * timingFrameRms cfg tp r 1 0 := by
  have hz : FrameBound dep (fun _ _ => 0) 0 :=
    FrameBound.static le_rfl (by rw [lintegral_const, measure_univ, mul_one])
  exact (errorAt_bound dep la c hk r (z := fun _ => 0) measurable_const hz).1

include hk in
private theorem reading_floor :
    Real.exp maxClockLogRate * (reserve) ≤ E r := by
  let f := fixedClockRms Real.pi (fixed) (reserve) (rttGate) pairs
  have hr : reserve ≤ f := by
    unfold f fixedClockRms
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact le_max_left ..
  have he : E r = Real.exp maxClockLogRate * f +
      Real.exp maxClockLogRate * timingFrameRms cfg tp r 1 0 := by
    unfold lateRms
    rw [maxClockLogRateK_eq, ← mul_add]
    have h (x y : ℝ) : f + x + y = f + (0 + x + y) := by rw [zero_add, add_assoc]
    change Real.exp maxClockLogRate * timingFrameRms cfg tp r 1 f = _
    exact congrArg (fun z => Real.exp maxClockLogRate * z)
      (h ((clockTerms cfg tp r).driftArm * pairRateRms)
        (1 * Real.sqrt (captureFrameSq cfg kn) +
          ((clockTerms cfg tp r).readFactor + 1) * Real.sqrt (playbackFrameSq cfg kn r)))
  rw [he]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
    (drift_floor dep la c hk r)

include hk in
omit support in
private theorem tracking_floor_le :
    0 ≤ trackingFloor cfg tp C r ∧ trackingFloor cfg tp C r ≤ TR r := by
  let span := G + Real.exp maxClockLogRateK / dep.rate
  have hs : 0 < span := add_pos (seconds_pos dep la c hk) (div_pos (Real.exp_pos _) dep.rate_pos)
  unfold trackingFloor trackingRadius
  split
  · refine ⟨div_nonneg hs.le (add_nonneg zero_le_one zero_le_one), ?_⟩
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  exact ⟨hs.le,le_rfl⟩

include hk in
private theorem base_le_rms (cross : Bool) :
    timingBase cfg tp C r ≤ (c.sync : ℝ) * (widthRms dep la c kn r pairs cross)^2 +
      c.latency * (LG + E r) + c.tracking * (TR r + E r)^2 := by
  let b := Real.exp maxClockLogRate * (reserve)
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (reserve_bounds dep la c hk r).1
  have hx := reading_floor dep la c hk r pairs
  have hd : radius + b ≤ widthRms dep la c kn r pairs cross := by
    cases cross
    · exact add_le_add le_rfl hx
    have hf : radius + b ≤ floorAt r := by rw [floor_eq]; exact le_max_right ..
    exact le_add_of_le_of_nonneg hf (drift_floor dep la c hk r)
  obtain ⟨ht,hu⟩ := tracking_floor_le dep la c hk r
  unfold timingBase timingAtRadius
  rw [maxClockLogRateK_eq]
  change (c.sync : ℝ) * ((radius + b) * (radius + b)) + c.latency * (LG + b) +
    c.tracking * ((trackingFloor cfg tp C r + b) * (trackingFloor cfg tp C r + b)) ≤ _
  rw [← sq, ← sq]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (syncRadius_nonneg dep la c hk) hb) hd 2)
      c.sync.coe_nonneg)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) c.latency.coe_nonneg))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg ht hb) (add_le_add hu hx) 2)
      c.tracking.coe_nonneg)

omit pop support in
private theorem mean_sum (hR : 0 < R) {f : Fin R → ℝ} {x : ℝ}
    (h : ∀ j, x ≤ f j) : x ≤ speakerMean f := by
  have ht : (0 : ℝ) < R := by exact_mod_cast hR
  have hh := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hh
  unfold speakerMean
  rw [foldl_sum_finRange]
  exact (le_div_iff₀ ht).mpr hh

omit pop support in
private theorem mean_scale (x : ℝ) (f : Fin R → ℝ) :
    x * speakerMean f = speakerMean (fun j => x * f j) := by
  unfold speakerMean
  rw [foldl_sum_finRange, foldl_sum_finRange]
  change x * ((∑ j, f j) / R) = (∑ j, x * f j) / (R : ℝ)
  rw [← mul_div_assoc, mul_sum]

omit pop support in
private theorem mean_add (f g : Fin R → ℝ) :
    speakerMean f + speakerMean g = speakerMean (fun j => f j + g j) := by
  unfold speakerMean
  rw [foldl_sum_finRange, foldl_sum_finRange, foldl_sum_finRange]
  change (∑ j, f j) / (R : ℝ) + (∑ j, g j) / R = (∑ j, (f j + g j)) / (R : ℝ)
  rw [← add_div, sum_add_distrib]

include hk in
private theorem skipPrice_separate (hR : 0 < R) (cross : Bool) :
    skipPrice ≤ (c.sync : ℝ) * syncPrice cross + (scores).2.1 + (scores).2.2 +
      speakerMean extra := by
  rw [syncPrice_eq]
  change _ ≤ (c.sync : ℝ) * speakerMean (fun j => (widthRms dep la c kn j pairs cross)^2) +
    c.latency * speakerMean (fun j => LG + E j) +
    c.tracking * speakerMean (fun j => square (TR j + E j)) + speakerMean extra
  rw [mean_scale, mean_scale, mean_scale, mean_add, mean_add, mean_add]
  refine mean_sum hR fun j => ?_
  have h := (skipPrice_speaker dep la c (kn := kn) j mode).trans
    (add_le_add (base_le_rms dep la c hk j pairs cross) le_rfl)
  simp only [sq] at h ⊢
  exact h

include hk in
private theorem skipPrice_joint (hR : 0 < R) :
    skipPrice ≤ (c.sync : ℝ) * syncPrice true + premium + (scores).2.2 := by
  have ht : 0 ≤ (scores).2.2 := by
    change 0 ≤ (c.tracking : ℝ) * speakerMean (fun j => square (TR j + E j))
    exact mul_nonneg c.tracking.coe_nonneg (mean_sum hR fun _ => mul_self_nonneg _)
  refine le_add_of_le_of_nonneg ((skipPrice_shifted dep la c (kn := kn) mode).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ c.sync.coe_nonneg) le_rfl)) ht
  rw [syncPrice_eq]
  refine mean_sum hR fun j => pow_le_pow_left₀ (crossing_nonneg dep la c hk hR) ?_ 2
  have hf : mid ≤ floorAt j := by rw [floor_eq]; exact le_max_left ..
  exact le_add_of_le_of_nonneg hf (drift_floor dep la c hk j)

include hk in
/-- The skip comparison still covers the full replacement price after
taking the speaker mean, including any credit claimed on the slot side. -/
private theorem skipPrice_rate (hR : 0 < R) : skipPrice ≤ frameRate := by
  have h : skipPrice ≤ (scores).1 + (scores).2.1 + (scores).2.2 + speakerMean extra := by
    change _ ≤ (c.sync : ℝ) * min (syncPrice false) (syncPrice true) +
      (scores).2.1 + (scores).2.2 + speakerMean extra
    rw [mul_min_of_nonneg _ _ c.sync.coe_nonneg, ← min_add_add_right,
      ← min_add_add_right, ← min_add_add_right]
    exact le_min (skipPrice_separate dep la c hk pairs mode hR false)
      (skipPrice_separate dep la c hk pairs mode hR true)
  let sep := (scores).1 + (scores).2.1 + (scores).2.2 + speakerMean extra
  change skipPrice ≤ if AlgScalar.lt s0 (C).sync then
    min sep ((c.sync : ℝ) * syncPrice true + premium + (scores).2.2) else sep
  split
  · exact le_min h (skipPrice_joint dep la c hk pairs mode hR)
  exact h

variable [Fintype H]

include hk in
private theorem comparison_eq (hR : 0 < R) :
    ENNReal.ofReal (((V * A + (deferred : ℝ) * L) + V * (Y * targetFourth)) + frameRate) =
      comparison mode := by
  have hv := (mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)).le
  have ha : 0 ≤ A := sub_nonneg.mpr (slotDiscount_le_chargePrice mode c.missed.coe_nonneg
    (step_nonneg dep c kn.speedBound) hk.speedBound_nonneg (deliveryCredit_bounds dep la c hk mode))
  have hy := fourth_nonneg dep c (sq_pos_of_pos (seconds_pos dep la c hk))
  have ht : 0 ≤ (targetFourth : ℝ) := mul_self_nonneg _
  have hs := tightSmoothRoughRate_nonneg dep la c hk
  have hw := NNReal.coe_nonneg deferred
  have hf := (timing_charge dep la c hk pairs hR).nonneg
  have hm := mul_nonneg hw hs
  have hh := mul_nonneg hy ht
  have hmain := add_nonneg (mul_nonneg hv ha) hm
  unfold comparisonRate
  rw [ENNReal.ofReal_add (add_nonneg hmain (mul_nonneg hv hh)) hf,
    ENNReal.ofReal_add hmain (mul_nonneg hv hh), ENNReal.ofReal_add (mul_nonneg hv ha) hm,
    ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hw, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hy, mul_add]
  ac_rfl

include hk in
private theorem timingRate_eq (hR : 0 < R) :
    ENNReal.ofReal U = min (comparison .uniform)
      (min (comparison .restart) (comparison .advance)) := by
  rw [← comparison_eq dep la c hk pairs .uniform hR,
    ← comparison_eq dep la c hk pairs .restart hR,
    ← comparison_eq dep la c hk pairs .advance hR]
  change ENNReal.ofReal ((min
    (dep.rate * Real.exp maxClockLogRateK * creditedSlot cfg tp C .uniform)
    (min (dep.rate * Real.exp maxClockLogRateK * creditedSlot cfg tp C .restart +
      c.roughness * smoothRoughRate cfg tp)
    (dep.rate * Real.exp maxClockLogRateK * creditedSlot cfg tp C .advance +
      c.roughness * smoothRoughRate cfg tp))
    + dep.rate * Real.exp maxClockLogRateK * (fourthPrice dep.rate C (G*G) * targetFourth))
    + frameRate) = _
  rw [maxClockLogRateK_eq, ← sq G, smoothRoughRate_eq dep la c (kn := kn)]
  simp only [← min_add_add_right, ENNReal.ofReal_min, smoothWeight,
    OutputCharge.separatesSmooth, Bool.false_eq_true, ite_false, ite_true,
    NNReal.coe_zero, zero_mul, add_zero]
  rfl

private theorem controller_from_budgets
    {rep cost : ℝ} {frames : UnifiedSpace H R → ℕ → ℝ≥0∞}
    (chargeF : Charge dep frames cost)
    (cover : FrameBudget dep la c (kn := kn) rep frames)
    (early : Weights) (initialFee slot : ℝ) (addend : Time → UnifiedSpace H R → ℝ≥0∞)
    (hpay : OutputBudget dep la c (kn := kn) mode rep early initialFee slot addend) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      (ENNReal.ofReal V * slotCharge slot + ENNReal.ofReal cost) +
        longRun (fun T => ∫⁻ ω, addend T ω + deferred * smooth T ω ∂unifiedMeasure) := by
  have ha : preCaptureMean dep early + ENNReal.ofReal initialFee ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨preCaptureMean_ne_top dep _, ENNReal.ofReal_ne_top⟩
  have hb : slotCharge slot ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have main := (longRun_add_le _ _).trans
    (add_le_add (budget_rate dep ha hb) chargeF.bound)
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add main le_rfl))
  exact limsup_le_limsup (Eventually.of_forall fun T =>
    ENNReal.div_le_div_right (integrated_le dep la c mode chargeF cover early initialFee slot addend hpay T) _)

include hk in
private theorem controller_le_slot_extra (hR : 0 < R)
    (early : Weights) (initialFee slot : ℝ) (addend : Time → UnifiedSpace H R → ℝ≥0∞)
    (hpay : OutputBudget dep la c (kn := kn) mode (replacement) early initialFee slot addend) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      (ENNReal.ofReal V * slotCharge slot + ENNReal.ofReal frameRate) +
        longRun (fun T => ∫⁻ ω, addend T ω + deferred * smooth T ω ∂unifiedMeasure) :=
  controller_from_budgets dep la c mode (timing_charge dep la c hk pairs hR)
    (fun ω => frame_bill_le dep la c hk ω mode hR) early initialFee slot addend hpay

include hk in
private theorem controller_le_slot (hR : 0 < R)
    (early : Weights) (initialFee slot : ℝ)
    (hpay : OutputBudget dep la c (kn := kn) mode (replacement) early initialFee slot (fun _ _ => 0)) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      (ENNReal.ofReal V * slotCharge slot + ENNReal.ofReal frameRate) +
        deferred * ENNReal.ofReal L := by
  refine (controller_le_slot_extra dep la c hk pairs mode hR early initialFee slot _ hpay).trans ?_
  simp only [zero_add,lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  have hs := unifiedTightSolution_longRun_smooth_le dep la c hk
  have hdef := (longRun_const_mul_le (a := deferred) ENNReal.coe_ne_top
    (fun T => ∫⁻ ω, smooth T ω ∂unifiedMeasure)).trans (mul_le_mul_right hs _)
  exact add_le_add le_rfl hdef

include hk in
private theorem controller_le_comparison (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ comparison mode :=
  controller_le_slot dep la c hk pairs mode hR startup bias A fun ω T _ hn => by
    simpa only [add_zero] using billed_outputs_with_credit_le dep la c hk ω mode T hn
      (deliveryCredit_bounds dep la c hk mode)

variable {pause : Fin R → ℝ}
  (hpa : ∀ i, pause i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

local notation "fixedCoverage" => coverageFixed cfg tp C Real.pi pairs
local notation "muteCharge" => mutePrice dep.rate kn.speedBound C
local notation "skipBase" => restartSkipRate dep.rate kn.speedBound (c.missed : ℝ)

variable (kn) in
/-- The second term is a functional of actual closed-loop playback.
The evaluator reports its coefficient and the required rate separately. -/
def coverageRate : ℝ≥0∞ :=
  ENNReal.ofReal fixedCoverage +
    ENNReal.ofReal muteCharge * Restart.muteRate dep la c kn

include hk in
private theorem fixedCoverage_eq (hR : 0 < R) :
    ENNReal.ofReal fixedCoverage =
      (ENNReal.ofReal V * slotCharge (0 : ℝ) + ENNReal.ofReal (netFrames)) +
        (ENNReal.ofReal skipBase + c.roughness * ENNReal.ofReal L) := by
  have hv := (mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)).le
  have hp : 0 ≤ skipBase :=
    mul_nonneg c.missed.coe_nonneg (deficit_pos dep kn.speedBound hk.speedBound_nonneg).le
  have hy := fourth_nonneg dep c (sq_pos_of_pos (seconds_pos dep la c hk))
  have ht : 0 ≤ (targetFourth : ℝ) := mul_self_nonneg _
  have hf := (timingOnlyBill_charge dep la c hk pairs hR).nonneg
  have hs := mul_nonneg c.roughness.coe_nonneg (tightSmoothRoughRate_nonneg dep la c hk)
  have h := mul_nonneg hv (mul_nonneg hy ht)
  have he : fixedCoverage =
      skipBase + V * (Y * targetFourth) + (netFrames) + (c.roughness : ℝ) * L := by
    change skipBase +
      dep.rate * Real.exp maxClockLogRateK * (fourthPrice dep.rate C (G*G) * targetFourth) +
      (netFrames) + (c.roughness : ℝ) * smoothRoughRate cfg tp = _
    rw [maxClockLogRateK_eq, ← sq G, smoothRoughRate_eq dep la c (kn := kn)]
  rw [he,ENNReal.ofReal_add (add_nonneg (add_nonneg hp h) hf) hs,
    ENNReal.ofReal_add (add_nonneg hp h) hf, ENNReal.ofReal_add hp h,
    ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hy, ENNReal.ofReal_mul c.roughness.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_zero,zero_add]
  ac_rfl

include hk in
private theorem coverage_with_timing (hR : 0 < R) {billRate : ℝ}
    (hf : Charge dep (timingOnlyBill dep la c kn) billRate) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      ((ENNReal.ofReal V * slotCharge (0 : ℝ) + ENNReal.ofReal billRate) +
        (ENNReal.ofReal skipBase + c.roughness * ENNReal.ofReal L)) +
      ENNReal.ofReal muteCharge * Restart.muteRate dep la c kn := by
  rw [add_assoc,add_right_comm (ENNReal.ofReal skipBase)]
  have h := controller_from_budgets dep la c .restart hf
    (rep := 0) (fun ω => timingOnlyBill_le dep la c hk ω hR)
    c (J/3) 0
    (Restart.debit dep la c kn muteCharge)
    (fun ω T _ _ => by
      simp only [ENNReal.ofReal_zero,zero_mul,sum_const_zero,mul_zero,add_zero]
      exact (Restart.outputs_le dep la c hk T ω).trans (add_le_add (le_add_left le_rfl) le_rfl))
  refine h.trans (add_le_add le_rfl ?_)
  simp only [lintegral_add_left' (Restart.debit_aemeasurable dep la c (kn := kn) muteCharge _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (longRun_add_le _ _).trans (add_le_add (Restart.debit_rate dep la c muteCharge) ?_)
  exact (longRun_const_mul_le ENNReal.coe_ne_top _).trans
    (mul_le_mul_right (unifiedTightSolution_longRun_smooth_le dep la c hk) _)

include hk in
/-- Price the same five objectives without charging every sample as
missed. The fixed prefix fees vanish in the long-run average. -/
theorem controller_le_coverageRate (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ coverageRate dep la c kn pairs := by
  rw [coverageRate,fixedCoverage_eq dep la c hk pairs hR]
  exact coverage_with_timing dep la c hk hR (timingOnlyBill_charge dep la c hk pairs hR)

include hk hpa in
/-- Use the forecast made before each command. Only the erasure
allowance is added to the forecast rate. Its full-prior value is open. -/
theorem controller_le_commandPrediction (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      ENNReal.ofReal fixedCoverage + ENNReal.ofReal muteCharge *
        (Restart.predictionRate dep la c hk + ENNReal.ofReal (Callback.erasureLimit dep pause)) :=
  (controller_le_coverageRate dep la c hk pairs hR).trans
    (add_le_add le_rfl (mul_le_mul_right (Restart.muteRate_bounds dep la c hk hR hpa).2 _))

local notation "supply" a:max =>
  Restart.predictionRate dep la c hk + ENNReal.ofReal (Callback.erasureLimit dep a)

variable (kn) in
/-- Three bounds on the same synchronization cost. The last two put
the common guard on different sides of the RMS triangle inequality. -/
def probeSync : ℝ :=
  min (ProbeBand.sync (ProbeBand.base cfg tp) (ProbeBand.directedMoment dep la c kn).toReal)
    (min (ProbeBand.sync (ProbeGrid.base cfg tp) (ProbeGrid.moment dep la c kn).toReal)
      (ProbeBand.sync (ProbeGrid.deviceBase cfg tp) (ProbeGrid.guardedWidthMoment dep la c kn).toReal))

variable (kn) in
/-- Clock uncertainty is weighted by covered seconds. The remaining
two frame prices are the same latency and tracking charges as before. -/
def probeFrames : ℝ :=
  (c.sync : ℝ) * probeSync dep la c kn + (scores).2.1 + (scores).2.2

variable (kn) in
/-- Measurable bill for the three timing objectives on the actual
trajectory. The target tail is shared with the full cost comparison. -/
private def probeTiming (T : Time) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal Y * targetSum dep ω T +
    (unifiedWorld dep ω).accruedFrames (timingOnlyBill dep la c kn ω) T

variable (kn) in
/-- Analytic ceiling on the three accrued frame prices. The fixed
clock part is computed from the same threshold as sender admission.
No coverage, service or probe moment is an input. -/
def admittedTimingRate : ℝ≥0∞ :=
  ENNReal.ofReal V * slotCharge (0 : ℝ) + ENNReal.ofReal (netFrames)

variable (kn) in
/-- Both arguments cover the same bill. Narrow probe intervals can
lower the price, but a loose estimate of their moment can never raise
it above the explicit admission bound. -/
def probeTimingRate : ℝ≥0∞ :=
  ENNReal.ofReal V * slotCharge (0 : ℝ) +
    ENNReal.ofReal (min (probeFrames dep la c kn pairs) (netFrames))

variable (kn) in
omit [Fintype H] in
theorem probeTimingRate_le :
    probeTimingRate dep la c kn pairs ≤ admittedTimingRate dep la c kn pairs :=
  add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_right ..))

variable (kn) in
/-- Keep the admission cap if the supplied sync bound is loose. -/
def clockTimingRate (x : ℝ) : ℝ≥0∞ :=
  let frames := (c.sync : ℝ) * x + (scores).2.1 + (scores).2.2
  ENNReal.ofReal V * slotCharge (0 : ℝ) + ENNReal.ofReal (min frames (netFrames))

omit [Fintype H] in
private theorem probeTimingRate_le_clock {a x y : ℝ}
    (ha : probeSync dep la c kn ≤ ProbeBand.sync a x) (h : x ≤ y) :
    probeTimingRate dep la c kn pairs ≤ clockTimingRate dep la c kn pairs (ProbeBand.sync a y) := by
  have mono : ProbeBand.sync a x ≤ ProbeBand.sync a y := by
    change (Real.sqrt a + Real.sqrt x) * _ ≤ (Real.sqrt a + Real.sqrt y) * _
    have hxy := add_le_add (le_refl (Real.sqrt a)) (Real.sqrt_le_sqrt h)
    exact mul_self_le_mul_self (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hxy
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (min_le_min ?_ le_rfl))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.trans mono)
    c.sync.coe_nonneg) le_rfl) le_rfl

variable (kn) in
def senderTimingRate (m : ℝ) : ℝ≥0∞ :=
  clockTimingRate dep la c kn pairs (ProbeBand.sync (ProbeGrid.base cfg tp) m)

omit [Fintype H] in
theorem probeTimingRate_le_sender {m : ℝ} (hm : (ProbeGrid.moment dep la c kn).toReal ≤ m) :
    probeTimingRate dep la c kn pairs ≤ senderTimingRate dep la c kn pairs m :=
  probeTimingRate_le_clock dep la c pairs ((min_le_right ..).trans (min_le_left ..)) hm

variable (kn) in
def guardedTimingRate (m : ℝ) : ℝ≥0∞ :=
  clockTimingRate dep la c kn pairs (ProbeBand.sync (ProbeGrid.deviceBase cfg tp) m)

omit [Fintype H] in
theorem probeTimingRate_le_guarded {m : ℝ}
    (hm : (ProbeGrid.guardedWidthMoment dep la c kn).toReal ≤ m) :
    probeTimingRate dep la c kn pairs ≤ guardedTimingRate dep la c kn pairs m :=
  probeTimingRate_le_clock dep la c pairs ((min_le_right ..).trans (min_le_right ..)) hm

variable (kn) in
/-- A measurable prefix price for the three frame objectives, with its
joint long-run rate under the full prior. -/
def TimingBound (budget : ℝ≥0∞) : Prop :=
    ∃ billFn : Time → UnifiedSpace H R → ℝ≥0∞,
    (∀ T, Measurable (billFn T)) ∧
    (∀ (ω : UnifiedSpace H R) (T : Time),
      let w := unifiedWorld dep ω
      let f := (S).plays w la
      c.sync * w.accruedFrames (w.syncCost f) T +
        c.latency * w.accruedFrames (w.latencyCost f) T +
        c.tracking * w.accruedFrames (w.trackingCost f) T ≤ billFn T ω) ∧
    longRun (fun T => ∫⁻ ω, billFn T ω ∂unifiedMeasure) ≤ budget

include hk in
private theorem admitted_probe_charge (hR : 0 < R) :
    Charge dep (timingOnlyBill dep la c kn) (min (probeFrames dep la c kn pairs) (netFrames)) := by
  have hp : Charge dep (timingOnlyBill dep la c kn) (probeFrames dep la c kn pairs) :=
    timingAtSync_charge dep la c hk pairs hR
      (((probe_charge dep la c hk hR).min
        ((sender_charge dep la c hk hR).min (guarded_charge dep la c hk hR))).mono
        (sync_meas dep la c) (fun _ _ => le_min le_rfl (le_min le_rfl le_rfl)))
  exact (hp.min (timingOnlyBill_charge dep la c hk pairs hR)).mono hp.meas
      (fun _ _ => le_min le_rfl le_rfl)

omit [Fintype H] in
private theorem frames_with_tail {f : UnifiedSpace H R → ℕ → ℝ≥0∞} {x : ℝ}
    (h : Charge dep f x) :
    let billFn := fun T ω => ENNReal.ofReal Y * targetSum dep ω T +
      (unifiedWorld dep ω).accruedFrames (f ω) T
    (∀ T, Measurable (billFn T)) ∧
      longRun (fun T => ∫⁻ ω, billFn T ω ∂unifiedMeasure) ≤
        ENNReal.ofReal V * slotCharge (0 : ℝ) + ENNReal.ofReal x := by
  dsimp only
  have hm (T : Time) : Measurable (fun ω => targetSum dep ω T) :=
    Finset.measurable_sum _ fun i _ =>
      ((unifiedWorld_measurableWorld dep).target i |>.pow_const 4).ennreal_ofReal
  refine ⟨fun T => (measurable_const.mul (hm T)).add (h.meas_acc T), ?_⟩
  have hb := budget_rate dep ENNReal.zero_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Y)) (ENNReal.ofReal_ne_top (r := targetFourth)))
  simp only [lintegral_add_right _ (h.meas_acc _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, targetSum_mean,
    ENNReal.ofReal_zero, zero_add, mul_comm (sampleBudget dep _ : ℝ≥0∞) (ENNReal.ofReal targetFourth),
    ← mul_assoc]
  simp only [zero_add, ← mul_assoc] at hb
  exact (longRun_add_le _ _).trans (add_le_add hb h.bound)

omit [Fintype H] in
include hk in
private theorem probeTiming_prefix (hR : 0 < R) (ω : UnifiedSpace H R) (T : Time) :
    let w := unifiedWorld dep ω
    let f := (S).plays w la
    c.sync * w.accruedFrames (w.syncCost f) T +
      c.latency * w.accruedFrames (w.latencyCost f) T +
      c.tracking * w.accruedFrames (w.trackingCost f) T ≤ probeTiming dep la c kn T ω := by
  have hex : ∃ n, T ≤ (unifiedWorld dep ω).source.capture n := by
    refine ⟨sampleBudget dep T, le_of_not_gt fun ht => ?_⟩
    exact (Nat.lt_irrefl (sampleBudget dep T)) (Nat.cast_lt.mp
      ((unifiedWorld_capture_lt_bound dep ω ht).trans_le (Nat.le_ceil _)))
  have ht := timingOnlyBill_le dep la c hk ω hR T hex
  simp only [ENNReal.ofReal_zero,zero_mul,sum_const_zero,mul_zero,add_zero] at ht
  exact ht.trans_eq (add_comm ..)

include hk in
theorem probeTiming_bounds (hR : 0 < R) :
    TimingBound dep la c kn (probeTimingRate dep la c kn pairs) := by
  have hb := frames_with_tail dep la c (kn := kn) (admitted_probe_charge dep la c hk pairs hR)
  exact ⟨probeTiming dep la c kn, hb.1, probeTiming_prefix dep la c hk hR, hb.2⟩

variable (kn) in
/-- All timing charges other than the receiver clock intervals.
Any positive ratio is valid simultaneously for all network draws. -/
def splitTimingRate (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal V * slotCharge (0 : ℝ) +
    ENNReal.ofReal ((c.sync : ℝ) * ProbeBand.fixedPart a (ProbeBand.base cfg tp) +
      (scores).2.1 + (scores).2.2)

include hk in
private theorem splitTiming_with (hR : 0 < R) {a : ℝ} (ha : 0 < a)
    {x : Fin R → UnifiedSpace H R → ℕ → ℝ} {e : Fin R → ℝ}
    (hb : ∀ j, FrameBound dep (x j) (e j)) (hx : ∀ j n, Measurable fun ω => x j ω n)
    (hd : ∀ ω i, delayLimit dep la c kn ω i (fun j => x j ω i)) :
    ∃ f : Time → UnifiedSpace H R → ℝ≥0∞, (∀ T, Measurable (f T)) ∧
      (longRun (fun T => ∫⁻ ω, f T ω ∂unifiedMeasure) ≤
        ENNReal.ofReal V * slotCharge (0 : ℝ) +
          ENNReal.ofReal ((c.sync : ℝ) * ProbeBand.fixedPart a (ProbeBand.base cfg tp) +
            (c.latency : ℝ) * speakerMean (fun j => LG + e j) +
            (c.tracking : ℝ) * speakerMean (fun j => (TR j + e j)^2))) ∧
      ∀ T ω, let w := unifiedWorld dep ω
             let x := (S).plays w la
             c.sync * w.accruedFrames (w.syncCost x) T +
               c.latency * w.accruedFrames (w.latencyCost x) T +
               c.tracking * w.accruedFrames (w.trackingCost x) T ≤
               f T ω + ProbeBand.clockPrefix dep la c kn a T ω := by
  obtain ⟨g,hg,hs⟩ := split_history dep la c hk hR ha hb hx
  have hb := frames_with_tail dep la c (kn := kn) hg
  refine ⟨_,hb.1,hb.2,?_⟩
  intro T ω
  refine (accruedAtRead_le dep la c hk ω hR T (hd ω)).trans ?_
  unfold ProbeBand.clockPrefix
  rw [add_comm _ (ENNReal.ofReal Y * _), add_assoc]
  refine add_le_add le_rfl ?_
  have he := (unifiedWorld dep ω).accruedFrames_weighted 1 (ProbeBand.clockPrice c a)
    (g ω) (fun i => ENNReal.ofReal (ProbeBand.jointEnergy dep la c kn ω i)) T
  simp only [one_mul] at he
  rw [he]
  exact (unifiedWorld dep ω).accruedFrames_mono (hs ω) T

include hk in
/-- Keep the receiver's uncertainty inside the playback prefix.
Only the fixed part needs measurability to split the expectation. -/
theorem splitTiming_bounds (hR : 0 < R) {a : ℝ} (ha : 0 < a) :
    ∃ f : Time → UnifiedSpace H R → ℝ≥0∞, (∀ T, Measurable (f T)) ∧
      (longRun (fun T => ∫⁻ ω, f T ω ∂unifiedMeasure) ≤ splitTimingRate dep la c kn pairs a) ∧
      ∀ T ω, let w := unifiedWorld dep ω
             let x := (S).plays w la
             c.sync * w.accruedFrames (w.syncCost x) T +
               c.latency * w.accruedFrames (w.latencyCost x) T +
               c.tracking * w.accruedFrames (w.trackingCost x) T ≤
               f T ω + ProbeBand.clockPrefix dep la c kn a T ω := by
  have h := splitTiming_with dep la c hk hR ha
    (fun j => reading_bound dep la c hk j pairs) (fun j n => reading_measurable dep la c j n)
    (reading_limit dep la c hk)
  unfold splitTimingRate
  simp only [sq] at h ⊢
  exact h

variable (kn) in
/-- One prefix price covers both timing and a specified amount for
each source frame the receiver never plays. -/
def UnplayedTiming (rep : ℝ) (limit : ℝ≥0∞) : Prop :=
    ∃ billFn : Time → UnifiedSpace H R → ℝ≥0∞,
    (∀ T, Measurable (billFn T)) ∧
    (∀ (ω : UnifiedSpace H R) (T : Time) (hex : ∃ n, T ≤ (unifiedWorld dep ω).source.capture n),
      let w := unifiedWorld dep ω
      let f := (S).plays w la
      c.sync * w.accruedFrames (w.syncCost f) T +
        c.latency * w.accruedFrames (w.latencyCost f) T +
        c.tracking * w.accruedFrames (w.trackingCost f) T +
        (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, ENNReal.ofReal rep * (neverPlayed (f j) (Nat.find hex) : ℝ≥0∞)
          ≤ billFn T ω) ∧
    longRun (fun T => ∫⁻ ω, billFn T ω ∂unifiedMeasure) ≤ limit

include hk in
/-- At any common price below every speaker’s unused timing allowance,
charge for unplayed frames and actual timing on the same prefix.
The choice of sync center is common to the entire group. -/
theorem unplayed_timing_bound (hR : 0 < R) {rep : ℝ} (hr : 0 ≤ rep)
    (hrep : ∀ j, playbackRateCap rep dep.rate ≤ timingBase cfg tp C j) :
    UnplayedTiming dep la c kn rep (admittedTimingRate dep la c kn pairs) := by
  let frames := fun ω i => min (timingOnly dep la c kn ω false i) (timingOnly dep la c kn ω true i)
  have h : Charge dep frames (netFrames) := by
    change Charge dep _ ((c.sync : ℝ) * min (syncPrice false) (syncPrice true) +
      (scores).2.1 + (scores).2.2)
    rw [mul_min_of_nonneg _ _ c.sync.coe_nonneg, ← min_add_add_right, ← min_add_add_right]
    exact (timingOnly_charge dep la c hk pairs hR false).min
      (timingOnly_charge dep la c hk pairs hR true)
  have hb := frames_with_tail dep la c (kn := kn) h
  refine ⟨_, hb.1, ?_, hb.2⟩
  intro ω T hex
  dsimp only
  rw [add_comm (ENNReal.ofReal Y * _)]
  refine accrue_frame_price dep la c hk ω hr (frames ω) (fun i => ?_) T hex
  have ht := frame_price_le dep la c hk ω (fun _ => 0)
    (fun j => (hrep j).trans_eq (add_zero _).symm) hR i
  simp only [ENNReal.ofReal_zero, sum_const_zero, mul_zero, add_zero] at ht
  unfold frames
  rw [← min_add_add_right]
  exact le_min (ht false) (ht true)

section Reserve
open ProbeBand (rms rms_sq_eq)
local notation "device" j:max => Real.exp maxClockLogRate * timingFrameRms cfg tp j 1 0

variable (kn) in
/-- Measurable excess of the actual first crossing above the two delay
limits. A missing crossing contributes zero. This avoids requiring a
measurable choice of a successful probe inside a capture interval. -/
private def crossingExcess (i : ℕ) : ℝ :=
  max 0 (((W).playTime F r i).getD 0 - (W).source.capture i - min G (offset i + offset i + LG))

private theorem crossingExcess_measurable (i : ℕ) :
    Measurable fun ω => crossingExcess dep la c kn r ω i := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := unifiedWorld_measurableWorld dep
  have ht := measurable_playTime_of_world hw (unifiedTightSolution_codedMeasurable dep la c kn) la r i
  exact measurable_const.max ((ht.sub (hw.capture i)).sub measurable_const)

omit [Fintype H] in
private theorem crossingExcess_limit (i : ℕ) :
    delayLimit dep la c kn p i (fun j => crossingExcess dep la c kn j p i) := by
  refine fun j => ⟨le_max_left ..,fun t ht => ?_⟩
  have h : t - (W).source.capture i - min G (offset i + offset i + LG) ≤
      crossingExcess dep la c kn j p i := by
    rw [crossingExcess,ht]
    exact le_max_right ..
  rw [sub_le_iff_le_add', ← min_add_add_right, add_assoc (offset i + offset i)] at h
  exact le_min_iff.mp h

omit [Fintype H] in
include hk in
private theorem crossingExcess_le (i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hread : coversRead dep la c kn r p i x) :
    crossingExcess dep la c kn r p i ≤ x := by
  unfold crossingExcess
  refine max_le hx ?_
  rw [sub_le_iff_le_add', ← min_add_add_right, add_assoc (offset i + offset i)]
  cases ht : (W).playTime F r i with
  | some t =>
    exact le_min (delay_of_read dep la c hk r p hread ht)
      (charged_delay_of_read dep la c hk r p hread ht)
  | none =>
    have h₀ : 0 ≤ (W).source.capture i := (unifiedWorld_capture_zero dep p).symm.le.trans
      ((W).source.capture_strictMono.monotone (Nat.zero_le _))
    have hi := initial_nonneg dep la c hk i
    exact (sub_nonpos.mpr h₀).trans (le_min (add_nonneg (seconds_pos dep la c hk).le hx)
      (add_nonneg (add_nonneg hi hi) (add_nonneg (latency_pos dep la c hk).le hx)))

omit [Fintype H] in
include hk in
private theorem crossingExcess_bound {f : UnifiedSpace H R → ℕ → ℝ} {x : ℝ}
    (hf : FrameBound dep f x) (hn : ∀ ω i, 0 ≤ f ω i)
    (hd : ∀ ω i, coversRead dep la c kn r ω i (f ω i)) :
    FrameBound dep (crossingExcess dep la c kn r) x := by
  refine ⟨hf.1, le_trans ?_ hf.2⟩
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (fun i => ?_) T
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_left ..)
    (crossingExcess_le dep la c hk r ω i (hn ω i) (hd ω i)) 2)

include hk in
/-- Use the whole clock width, including frames heard at just one
speaker. Only synchronization may discount these frames. -/
private theorem crossingExcess_playback {m : ℝ}
    (hm : FrameBound dep (fun ω n => Real.exp maxClockLogRate *
      ProbeGrid.width dep la c kn ω r n) (Real.sqrt m)) :
    FrameBound dep (crossingExcess dep la c kn r)
      (ProbeGrid.playbackReadRms cfg tp C Real.pi pairs r m) := by
  unfold ProbeGrid.playbackReadRms
  rw [maxClockLogRateK_eq]
  change FrameBound dep _ (min (E r) (device r + Real.sqrt m))
  rcases le_total (E r) (device r + Real.sqrt m) with h|h
  · rw [min_eq_left h]
    exact crossingExcess_bound dep la c hk r (reading_bound dep la c hk r pairs)
      (reading_nonneg dep la c r) (endpoint_reading dep la c hk r)
  rw [min_eq_right h]
  have hd : FrameBound dep (rest) (device r) := errorAt_bound dep la c hk r measurable_const
    (FrameBound.static le_rfl (by rw [lintegral_const, measure_univ, mul_one]))
  refine crossingExcess_bound dep la c hk r
    (hd.add hm (errorAt_measurable dep la c r measurable_const)) ?_ ?_
  · exact fun ω n => add_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (ProbeGrid.width_mem dep la c hk ω r n).1)
  intro ω n a
  unfold errorAt
  rw [← mul_add, add_comm (|_|)]
  exact mul_le_mul_of_nonneg_left ((ProbeGrid.error_le_width dep la c hk ω r a).trans
    (add_le_add le_rfl (le_abs_self _))) (Real.exp_pos _).le

variable (kn) in
/-- Keep the actual receiver clock charge in the service comparison,
using the playback deadlines only for latency and target tracking. -/
def splitPlaybackRate (a : ℝ) (m : Fin R → ℝ) : ℝ≥0∞ :=
  let charges := ProbeGrid.playbackCharges cfg tp C Real.pi pairs m
  ENNReal.ofReal V * slotCharge (0 : ℝ) +
    ENNReal.ofReal ((c.sync : ℝ) * ProbeBand.fixedPart a (ProbeBand.base cfg tp) +
      charges.1 + charges.2)

include hk in
theorem splitPlayback_bounds (hR : 0 < R) {a : ℝ} (ha : 0 < a) {m : Fin R → ℝ}
    (hu : ∀ j, FrameBound dep (fun ω n => Real.exp maxClockLogRate *
      ProbeGrid.width dep la c kn ω j n) (Real.sqrt (m j))) :
    ∃ f : Time → UnifiedSpace H R → ℝ≥0∞, (∀ T, Measurable (f T)) ∧
      (longRun (fun T => ∫⁻ ω, f T ω ∂unifiedMeasure) ≤ splitPlaybackRate dep la c kn pairs a m) ∧
      ∀ T ω, let w := unifiedWorld dep ω
             let x := (S).plays w la
             c.sync * w.accruedFrames (w.syncCost x) T +
               c.latency * w.accruedFrames (w.latencyCost x) T +
               c.tracking * w.accruedFrames (w.trackingCost x) T ≤
               f T ω + ProbeBand.clockPrefix dep la c kn a T ω := by
  have h := splitTiming_with dep la c hk hR ha
    (fun j => crossingExcess_playback dep la c hk j pairs (hu j))
    (fun j n => crossingExcess_measurable dep la c j n) (crossingExcess_limit dep la c (kn := kn))
  unfold splitPlaybackRate
  simp only [sq] at h ⊢
  exact h

variable (kn) in
private def unusedClock (e : Fin R → ℝ) (ω : UnifiedSpace H R) (n : ℕ) :=
  (R : ℝ≥0∞)⁻¹ * ∑ j, if PlaysFrame ((S).plays (unifiedWorld dep ω) la j) n then 0 else ENNReal.ofReal (e j)

private theorem unused_measurable (e : Fin R → ℝ) (n : ℕ) :
    Measurable fun ω => unusedClock dep la c kn e ω n := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  obtain ⟨s,x,hs,hx,he⟩ := measurable_codedPlays_of_world
    (unifiedWorld_measurableWorld dep) (unifiedTightSolution_codedMeasurable dep la c kn) la
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    Measurable.ite ?_ measurable_const measurable_const)
  have h (ω) : (S).plays (unifiedWorld dep ω) la = playsSG s x ω :=
    funext fun r => funext (he ω r)
  simp_rw [h,PlaysFrame,Set.ofPred_exists]
  exact MeasurableSet.iUnion (measurableSet_covers_gen hs hx j n)

omit [Fintype H] pop support in
private theorem add_unused {a x y : ℝ} {d : ℝ≥0∞} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ENNReal.ofReal (x^2) + d ≤ ENNReal.ofReal (y^2)) :
    ENNReal.ofReal ((a+x)^2) + d ≤ ENNReal.ofReal ((|a|+y)^2) := by
  have hxy := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg y)).mp ((le_add_right le_rfl).trans h)
  have hle : x ≤ y := le_of_sq_le_sq hxy hy
  have hm := mul_le_mul (le_abs_self a) hle hx (abs_nonneg a)
  have he : (a+x)^2 ≤ (a^2+2 * |a| * y) + x^2 := by linarith only [hm]
  refine le_trans (add_le_add ((ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le) le_rfl) ?_
  rw [add_assoc]
  refine (add_le_add le_rfl h).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _),add_sq (|a|),sq_abs]

include hk in
/-- Every unused speaker gets its own reserve. No assumption about
which speakers actually play, or independence of their clocks, enters
the root-mean-square estimate. -/
private theorem sync_with_unused (hR : 0 < R) (e : Fin R → ℝ)
    (z : UnifiedSpace H R → Fin R → ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hz : ProbeBand.widthMoment dep z ≤ ENNReal.ofReal m)
    (hw : ∀ ω j i, ENNReal.ofReal ((Real.exp maxClockLogRate *
      ProbeGrid.sharedWidth dep la c kn ω j i)^2) +
      (if PlaysFrame ((S).plays (unifiedWorld dep ω) la j) i then 0 else ENNReal.ofReal (e j)) ≤
      ENNReal.ofReal ((Real.exp maxClockLogRate * z ω j i)^2)) :
    Charge dep (fun ω i => (unifiedWorld dep ω).syncCost ((S).plays (unifiedWorld dep ω) la) i +
      unusedClock dep la c kn e ω i) (ProbeBand.sync (ProbeGrid.base cfg tp) m) := by
  have he : ProbeGrid.base cfg tp = speakerMean (fun j => (radius + device j)^2) := by
    unfold ProbeGrid.base
    congr 1
    funext j
    rw [maxClockLogRateK_eq, sq]
    rfl
  rw [he]
  obtain ⟨g,hg,hb,_,h⟩ := sender_history dep la c hk hR (radius) (syncRadius_nonneg dep la c hk)
    (ProbeGrid.sharedWidth dep la c kn) (fun _ _ _ => le_rfl)
  have ha : FrameBound dep (fun ω i => |g ω i|) (Real.sqrt (speakerMean fun j => (radius + device j)^2)) :=
    ⟨hb.1,by simp only [sq_abs]; exact hb.2⟩
  have hu : FrameBound dep (fun ω i => rms fun j => Real.exp maxClockLogRate * z ω j i)
      (Real.sqrt m) := ⟨Real.sqrt_nonneg _, by rw [Real.sq_sqrt hm]; exact hz⟩
  have hv := ha.add hu (fun i => (hg i).abs)
  rw [ProbeBand.sync]
  change Charge dep _ ((Real.sqrt (speakerMean fun j => (radius + device j)^2) + Real.sqrt m) *
    (Real.sqrt (speakerMean fun j => (radius + device j)^2) + Real.sqrt m))
  rw [← sq]
  refine ⟨sq_nonneg _,fun i => (sync_meas dep la c i).add (unused_measurable dep la c e i),
    le_trans ?_ hv.2⟩
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right
    (lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (fun i => ?_) T) _)
  refine (add_le_add (h ω i) le_rfl).trans (add_unused (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_)
  rw [rms_sq_eq hR,rms_sq_eq hR,unusedClock,← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hw ω j i) zero_le

variable (kn) in
/-- Reuse the full clock moment of each speaker for the two individual
charges. The group moment also covers the reserve on unplayed frames. -/
def reservedTimingRate (m : Fin R → ℝ) : ℝ≥0∞ :=
  let charges := ProbeGrid.playbackCharges cfg tp C Real.pi pairs m
  ENNReal.ofReal V * slotCharge (0 : ℝ) + ENNReal.ofReal
    ((c.sync : ℝ) * ProbeBand.sync (ProbeGrid.base cfg tp) (speakerMean m) + charges.1 + charges.2)

include hk in
theorem reserved_timing_bound (hR : 0 < R) {rep : ℝ} (hr : 0 ≤ rep) (e : Fin R → ℝ)
    (hrep : ∀ j, playbackRateCap rep dep.rate ≤ (c.sync : ℝ) * e j)
    (z : UnifiedSpace H R → Fin R → ℕ → ℝ) {m : Fin R → ℝ}
    (hm : 0 ≤ speakerMean m)
    (hz : ProbeBand.widthMoment dep z ≤ ENNReal.ofReal (speakerMean m))
    (hu : ∀ j, FrameBound dep (fun ω n => Real.exp maxClockLogRate *
      ProbeGrid.width dep la c kn ω j n) (Real.sqrt (m j)))
    (hw : ∀ ω j i, ENNReal.ofReal ((Real.exp maxClockLogRate *
      ProbeGrid.sharedWidth dep la c kn ω j i)^2) +
      (if PlaysFrame ((S).plays (unifiedWorld dep ω) la j) i then 0 else ENNReal.ofReal (e j)) ≤
      ENNReal.ofReal ((Real.exp maxClockLogRate * z ω j i)^2)) :
    UnplayedTiming dep la c kn rep (reservedTimingRate dep la c kn pairs m) := by
  have hc := timingAtRead_charge dep la c hk hR
    (fun j => crossingExcess_playback dep la c hk j pairs (hu j))
    (fun j n => crossingExcess_measurable dep la c j n) (sync_with_unused dep la c hk hR e z hm hz hw)
  simp only [sq] at hc
  have hb := frames_with_tail dep la c (kn := kn) hc
  refine ⟨_,hb.1,?_,hb.2⟩
  intro ω T hex
  dsimp only
  rw [add_comm (ENNReal.ofReal Y * _)]
  refine accrue_frame_price dep la c hk ω hr _ (fun i => ?_) T hex
  have h := timingAtRead_le dep la c hk ω hR i
    (crossingExcess_limit dep la c (kn := kn) ω i)
  refine (add_le_add h le_rfl).trans ?_
  rw [add_right_comm]
  refine add_le_add ?_ le_rfl
  unfold timingAtRead
  rw [mul_add, add_right_comm _ (↑c.sync * unusedClock dep la c kn e ω i),
    add_right_comm _ (↑c.sync * unusedClock dep la c kn e ω i)]
  refine add_le_add le_rfl ?_
  rw [unusedClock,mul_left_comm (c.sync : ℝ≥0∞),Finset.mul_sum _ _ (c.sync : ℝ≥0∞)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  split
  · next h => rw [unplayedAt_of h,Nat.cast_zero,mul_zero,mul_zero]
  next h =>
    rw [unplayedAt_of_not h,Nat.cast_one,mul_one]
    exact (ENNReal.ofReal_le_ofReal (hrep j)).trans_eq (by
      rw [ENNReal.ofReal_mul c.sync.coe_nonneg,ENNReal.ofReal_coe_nnreal])

end Reserve

/-- Combine the admitted clock moment with command predictions,
device erasures, skipped samples and changes of playback speed. -/
def probeCost (a : Fin R → ℝ) : ℝ≥0∞ :=
  (probeTimingRate dep la c kn pairs +
    (ENNReal.ofReal skipBase + c.roughness * ENNReal.ofReal L)) +
  ENNReal.ofReal muteCharge * (supply a)

include hk hpa in
/-- The clock moment and coverage still need full-prior estimates. -/
theorem controller_le_probeCost (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ probeCost dep la c hk pairs pause :=
  (coverage_with_timing dep la c hk hR (admitted_probe_charge dep la c hk pairs hR)).trans
    (add_le_add le_rfl (mul_le_mul_right (Restart.muteRate_bounds dep la c hk hR hpa).2 _))

include hk in
/-- Sufficient test only. The inequality on the actual full-prior
mute rate is an open obligation, not a certified weight region. -/
theorem savings_of_coverage (hR : 0 < R)
    (h : coverageRate dep la c kn pairs <
      ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate))) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c <
      (CodedSolution.silence : CodedSolution H R Unit).leastExpectedCost unifiedMeasure
        (unifiedWorld dep) la c :=
  (controller_le_coverageRate dep la c hk pairs hR).trans_lt
    (h.trans_le (unified_silence_leastExpectedCost_ge dep la c hR))

include hk in
/-- Full-population timing and output bound for the implemented controller.
All three charges in the minimum cover the same playback for every weight vector. -/
theorem controller_le_timingRate (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ ENNReal.ofReal U := by
  rw [timingRate_eq dep la c hk pairs hR]
  exact le_min (controller_le_comparison dep la c hk pairs .uniform hR)
    (le_min (controller_le_comparison dep la c hk pairs .restart hR)
      (controller_le_comparison dep la c hk pairs .advance hR))

omit [Fintype H] in
include hk in
private theorem silence_comparison (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * V + c.missed * V) ≤ comparison mode := by
  have hv := mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)
  have hd := (slotDiscount_bounds (deliveryCredit_bounds dep la c hk mode).1).2
  have hp : (replacement) * V ≤ frameRate := by
    have he : skipPrice = (replacement) * V := by
      change (replacement) * dep.rate * Real.exp maxClockLogRateK = _
      rw [maxClockLogRateK_eq, mul_assoc]
    exact he.symm.le.trans (skipPrice_rate dep la c hk pairs mode hR)
  have hl : (c.missed : ℝ) * V + c.missed * V ≤ V * A + frameRate := by
    have ha := mul_le_mul_of_nonneg_right
      (missed_le_chargePrice mode (c.missed : ℝ) J kn.speedBound rebate) hv.le
    linarith only [ha,hp,mul_le_mul_of_nonneg_right hd hv.le]
  unfold comparisonRate
  refine le_add_right ((ENNReal.ofReal_le_ofReal hl).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)))
  rw [ENNReal.ofReal_mul hv.le]
  exact mul_le_mul_right (le_add_right le_rfl) _

include hk in
/-- The output credit is repaid on every skip. All three comparisons
still allow a missed output and a skipped source on every tick. -/
theorem twice_silence_le_timingRate (hR : 0 < R) :
    2 * (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ ENNReal.ofReal U := by
  rw [timingRate_eq dep la c hk pairs hR]
  refine (twice_silence_le_clockCharge dep la c).trans ?_
  exact le_min (silence_comparison dep la c hk pairs .uniform hR)
    (le_min (silence_comparison dep la c hk pairs .restart hR)
      (silence_comparison dep la c hk pairs .advance hR))

include hk in
theorem silence_le_timingRate (hR : 0 < R) :
    (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ ENNReal.ofReal U := by
  have h := twice_silence_le_timingRate dep la c hk pairs hR
  rw [two_mul] at h
  exact (le_add_right le_rfl).trans h

local notation "D" => frameDrain (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "credit" => trackingCredit dep.rate c.tracking
local notation "slope" => trackingSlope (c.tracking : ℝ)

include hk in
/-- Both analytic allowances remain coarse for every choice of weights. -/
theorem twice_silence_le_upper (hR : 0 < R) (x : ℝ) :
    2 * (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤
      ENNReal.ofReal (min (coarseRate dep.rate kn.speedBound D C x) U) := by
  rw [ENNReal.ofReal_min]
  exact le_min (twice_silence_le_coarseRate dep la c x)
    (twice_silence_le_timingRate dep la c hk pairs hR)

include hk in
private theorem controller_le_analytic (hR : 0 < R) {x : ℝ} (hx : 0 < x) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      ENNReal.ofReal (min (coarseRate dep.rate kn.speedBound D C x) U) := by
  rw [ENNReal.ofReal_min]
  exact le_min (controller_le_coarseRate dep la c hk hx)
    (controller_le_timingRate dep la c hk pairs hR)

/-- A coarse finiteness bound for all decisions at any clipping
threshold. This is the same analytic upper rate as in the evaluator.
The physical floor is deducted once from the sum, never once per
handover. No small estimation or service error is assumed. -/
theorem allLosses_le_timing (clip : ℝ≥0) (hR : 0 < R) {x z : ℝ} (hx : 0 < x)
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound C)) :
    limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      ENNReal.ofReal (min (coarseRate dep.rate kn.speedBound D C x) U) - deviceFloor dep la c kn.speedBound z pairs := by
  have h := (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs).trans
    (controller_le_analytic dep la c hk pairs hR hx)
  exact ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_right le_rfl).trans h)) h

include hk hpa in
/-- Combine accepted outputs, proposed commands and restart decisions
with the coarse replay and timing rates. The analytic rates ensure finiteness. An
improvement over silence requires estimating the joint expectation. -/
theorem controller_excess_le_timing {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R)
    {x a z v w : ℝ} (hx : 0 < x) (ha : a ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound C))
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap kn.speedBound C)
    (tilt : Fin R → ℝ → ℝ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      min (jointRate dep la c hk)
        (min (ENNReal.ofReal (min (coarseRate dep.rate kn.speedBound D C x) U))
          (min (coverageRate dep la c kn pairs) (probeCost dep la c hk pairs pause))) -
        comparisonLower dep la c kn.speedBound a z v w tilt pairs := by
  exact tsub_le_tsub (le_min (controller_le_jointRate dep la c hk)
    (le_min (controller_le_analytic dep la c hk pairs hR hx)
      (le_min (controller_le_coverageRate dep la c hk pairs hR)
        (controller_le_probeCost dep la c hk pairs hpa hR))))
    (comparisonLower_le dep la c _ hτ hR hk.speedBound_nonneg hk.speedBound_lt_one
      ha hv hw hs hz hm tilt pairs)

end Unisono.Solutions.Tight.Bellman
