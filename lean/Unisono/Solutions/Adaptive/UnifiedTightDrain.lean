/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightService
public import Unisono.Spec.TraceObjectives
public import Unisono.Solutions.Adaptive.UnifiedTightDrainKernel
import Unisono.Solutions.Adaptive.UnifiedTightCausal
import Unisono.Solutions.Adaptive.UnifiedTightMissed

/-!
# Scoring source frames through a finite playback horizon

A first cover needs both endpoints. On a given execution a played
position settles all strictly earlier source frames, including gaps.
Even on paths with no later playback, the hard latency bound limits
the interval of captures that could still gain a first cover.

Only the three source-frame objectives are stopped at the drain here.
The roughness, discontinuity and deadline charges stay on the full path.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight
open MeasureTheory Filter Finset
open scoped ENNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.TraceObjectives (frameFrontier)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ}

section Observation
variable (w : World H R) (f : Fin R → ℕ → Option ℝ) (U : Time) (r : Fin R) (n : ℕ)

/-- Restrict observations after running the controller. This operation
does not alter any decision or resend. -/
def observedPlays (r : Fin R) (k : ℕ) : Option ℝ :=
  if (w.speaker r).out k < U then f r k else none

private theorem observed_covers (k : ℕ) :
    Covers (observedPlays w f U r) k n ↔
      Covers (f r) k n ∧ (w.speaker r).out (k+1) < U := by
  by_cases h : (w.speaker r).out (k+1) < U
  · have h' := lt_trans ((w.speaker r).out_strictMono (Nat.lt_succ_self k)) h
    simp only [Covers, observedPlays, h, h', ite_true, and_true]
  · simp [Covers, observedPlays, h]

private theorem observed_first (h : ∃ k, Covers (observedPlays w f U r) k n) :
    w.playTime (observedPlays w f U) r n = w.playTime f r n := by
  have a := (observed_covers w f U r n _).mp (Nat.find_spec h)
  have b : ∃ k, Covers (f r) k n := ⟨_, a.1⟩
  have le := Nat.find_min' b a.1
  have hu := lt_of_le_of_lt ((w.speaker r).out_strictMono.monotone (Nat.succ_le_succ le)) a.2
  have eq : Nat.find h = Nat.find b :=
    le_antisymm (Nat.find_min' h ((observed_covers w f U r n _).mpr ⟨Nat.find_spec b,hu⟩)) le
  have hv := lt_trans ((w.speaker r).out_strictMono (Nat.lt_succ_self _)) hu
  unfold World.playTime Spec.playTime
  rw [dite_eq_left h, dite_eq_left b, eq]
  simp only [observedPlays, ite_eq_left hu, ite_eq_left hv]

private theorem observed_partial :
    w.playTime (observedPlays w f U) r n = none ∨
      w.playTime (observedPlays w f U) r n = w.playTime f r n := by
  by_cases h : ∃ k, Covers (observedPlays w f U r) k n
  · exact Or.inr (observed_first w f U r n h)
  exact Or.inl (playTime_eq_none_of_not_covers w _ r n fun k hk => h ⟨k,hk⟩)

private theorem observed_or_absent (h : ¬ ∃ k, Covers (f r) k n) :
    w.playTime (observedPlays w f U) r n = w.playTime f r n := by
  rcases observed_partial w f U r n with h' | h'
  · exact h'.trans (playTime_eq_none_of_not_covers w _ r n fun k hk => h ⟨k,hk⟩).symm
  exact h'

private theorem frameCosts_le_of_partial (g : Fin R → ℕ → Option ℝ)
    (h : ∀ i, w.playTime g i n = none ∨ w.playTime g i n = w.playTime f i n) :
    w.syncCost g n ≤ w.syncCost f n ∧ w.latencyCost g n ≤ w.latencyCost f n ∧
      w.trackingCost g n ≤ w.trackingCost f n := by
  refine ⟨mul_le_mul_right (sum_le_sum fun ij _ => ?_) _,
    mul_le_mul_right (sum_le_sum fun i _ => ?_) _, mul_le_mul_right (sum_le_sum fun i _ => ?_) _⟩
  · rcases h ij.1 with ha | ha
    · rw [pairCost_eq_zero_of_playTime_none_left w g _ _ _ ha]
      exact zero_le
    rcases h ij.2 with hb | hb
    · rw [pairCost_eq_zero_of_playTime_none_right w g _ _ _ hb]
      exact zero_le
    exact le_of_eq (by rw [World.pairCost, ha, hb, World.pairCost])
  · rcases h i with hi | hi
    · rw [latencyAt_eq_zero_of_playTime_none w g _ _ hi]
      exact zero_le
    exact le_of_eq (by simp only [World.latencyAt, World.latency, hi])
  · rcases h i with hi | hi
    · rw [trackingAt_eq_zero_of_playTime_none w g _ _ hi]
      exact zero_le
    exact le_of_eq (by simp only [World.trackingAt, World.latency, hi])

end Observation

variable [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

private theorem foldDrain (f : Fin R → ℝ) (b : ℝ) (l : List (Fin R)) :
    let a := l.foldr (fun i m => max (f i) m) b
    b ≤ a ∧ ∀ i ∈ l, f i ≤ a := by
  induction l with
  | nil => exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons j l ih =>
    refine ⟨ih.1.trans (le_max_right _ _),fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_max_left _ _
    exact (ih.2 _ h).trans (le_max_right _ _)

/-- The evaluator uses the same device error as the startup calculation.
It bounds the local slip and leaves the remote latency limit unchanged. -/
theorem tightHardLatencyCap_le_frameDrain (kn : TightKnobs ℝ) :
    tightHardLatencyCap dep kn ≤
      frameDrain (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) := by
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  have h := foldDrain (speakerFrameDrain cfg tp) (Real.exp maxClockLogRate / dep.rate)
    (List.finRange R)
  unfold tightHardLatencyCap frameDrain
  rw [maxClockLogRateK_eq]
  refine (Finset.fold_max_le _).mpr ⟨h.1,fun r _ => le_trans ?_ (h.2 r (List.mem_finRange _))⟩
  dsimp only [cfg,tp]
  dsimp only [tightSpeakerHardLatencyCap, speakerFrameDrain]
  rw [startupDeviceError_real,maxClockLogRateK_eq,
    show (sQ 2 1 : ℝ) = 2 by
      change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
      norm_num]
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left hr, ite_eq_left (show (AlgConfig.ofDeployment dep).host r =
        (AlgConfig.ofDeployment dep).sender from hr)]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (show tightLocalDevSlip dep r kn ≤ tightOutDevErrCap dep r kn from le_max_left _ _))
        le_rfl) (Real.exp_pos _).le
  rw [ite_eq_right hr, ite_eq_right (show (AlgConfig.ofDeployment dep).host r ≠
        (AlgConfig.ofDeployment dep).sender from hr)]
  exact le_rfl

section Closure
local notation "W" => unifiedWorld dep p
local notation "F" => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la

include hk in
/-- A later step cannot change the first cover below a position already
played. Equality with an integer position needs a visible step. -/
theorem observed_playTime_of_frontier (U : Time) (r : Fin R) {j n : ℕ} {x : ℝ}
    (hj : ((W).speaker r).out j < U) (hx : F r j = some x) (hn : n < frameFrontier x) :
    (W).playTime (observedPlays W F U) r n = (W).playTime F r n := by
  have hnx : (n : ℝ) < x := by
    change n < (-⌊(0 : ℝ) - x⌋).toNat at hn
    by_contra! h
    have hf : -(n : ℤ) ≤ ⌊(0 : ℝ) - x⌋ := Int.le_floor.mpr (by push_cast; linarith only [h])
    omega
  by_cases h : ∃ k, Covers (F r) k n
  · obtain ⟨k,hk'⟩ := h
    obtain ⟨a,b,ha,_,_,_,han,_⟩ := id hk'
    have hkj : k < j := by
      rcases lt_trichotomy k j with h | h | h
      · exact h
      · subst k
        rw [hx, Option.some.injEq] at ha
        exact (hnx.not_ge (ha.symm ▸ han)).elim
      · have hxa := unifiedTightSolution_plays_strictMono dep la c kn hk.speedBound_nonneg
          hk.speedBound_lt_one W la r h hx ha
        exact (hnx.not_ge (hxa.le.trans han)).elim
    exact observed_first W F U r n ⟨k,(observed_covers W F U r n k).mpr
      ⟨hk',lt_of_le_of_lt (((W).speaker r).out_strictMono.monotone hkj) hj⟩⟩
  exact observed_or_absent W F U r n h

include hk in
/-- The existing hard cap already accounts for the last output period.
Bound the start of a covering step by the sample lag and its end by
the maximum time for one step. -/
theorem observed_playTime_of_age (U : Time) (r : Fin R) (n : ℕ)
    (hn : (W).source.capture n + tightHardLatencyCap dep kn < U) :
    (W).playTime (observedPlays W F U) r n = (W).playTime F r n := by
  by_cases h : ∃ k, Covers (F r) k n
  · obtain ⟨k,hk'⟩ := h
    obtain ⟨x,_,hx,_,_,_,hxn,_⟩ := id hk'
    have hcap := unifiedTightSolution_played_sample_lag_le dep la c hk p r hx hxn
    have hstep := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2
    rw [Nat.cast_succ, add_sub_cancel_left, mul_one_div] at hstep
    refine observed_first W F U r n ⟨k, (observed_covers W F U r n k).mpr ⟨hk', ?_⟩⟩
    linarith only [hn,hcap,hstep,tightSpeakerHardLatencyCap_le dep r kn]
  exact observed_or_absent W F U r n h

end Closure

/-! ## Six-objective comparison -/

variable [Fintype H]

/-- Replace only the frame terms of the schedule charge by the
corresponding prefix observations. All weights and knobs are free. -/
def observedSchedulePrefix (T D : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  let g := observedPlays w f (T + D)
  c.sync * w.accruedFrames (w.syncCost g) T
    + c.latency * w.accruedFrames (w.latencyCost g) T
    + c.tracking * w.accruedFrames (w.trackingCost g) T
    + c.roughness * w.accruedOutputs (w.roughnessCost f) T
    + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (f r) k : ℝ≥0∞)) T
    + c.missed * w.accruedOutputs (fun r k => scheduledMaximum dep la c hk p r k) T

omit [DecidableEq H] [Fintype H] in
private theorem frame_sum_le (w : World H R) {S T : Time} (h : S ≤ T) {a b : ℕ → ℝ≥0∞}
    (hab : ∀ n, w.source.capture n < S → a n ≤ b n) :
    w.accruedFrames a S ≤ w.accruedFrames b T := by
  refine tsum_le_tsum fun n => ?_
  by_cases hv : w.source.capture n < S
  · rw [ite_eq_left hv,ite_eq_left (hv.trans_le h)]
    exact mul_le_mul_left (hab n hv) _
  rw [ite_eq_right hv]
  exact zero_le

/-- At fixed T the observations can only undercount the full charge. -/
theorem observedSchedulePrefix_le (T D : Time) (p : UnifiedSpace H R) :
    observedSchedulePrefix dep la c hk T D p ≤ schedulePrefix dep la c hk T p := by
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  have hf (n : ℕ) := frameCosts_le_of_partial w f n (observedPlays w f (T+D))
    (fun i => observed_partial w f (T+D) i n)
  unfold observedSchedulePrefix schedulePrefix nonMissPrefix
  rw [← accrued_scheduled_eq_deadlines]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl)
    le_rfl) le_rfl
  · exact mul_le_mul_right (frame_sum_le w le_rfl fun n _ => (hf n).1) _
  · exact mul_le_mul_right (frame_sum_le w le_rfl fun n _ => (hf n).2.1) _
  · exact mul_le_mul_right (frame_sum_le w le_rfl fun n _ => (hf n).2.2) _

private theorem schedulePrefix_le_of_settled {S T D : Time} (h : S ≤ T)
    (p : UnifiedSpace H R) (hp :
      let w := unifiedWorld dep p
      let f := (unifiedTightSolution dep la c kn).plays w la
      ∀ n, w.source.capture n < S → ∀ i,
        w.playTime (observedPlays w f (T+D)) i n = w.playTime f i n) :
    schedulePrefix dep la c hk S p ≤ observedSchedulePrefix dep la c hk T D p := by
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  let g := observedPlays w f (T+D)
  have hf (n : ℕ) (hn : w.source.capture n < S) :=
    frameCosts_le_of_partial w g n f (fun i => Or.inr (hp n hn i).symm)
  unfold observedSchedulePrefix schedulePrefix nonMissPrefix
  rw [← accrued_scheduled_eq_deadlines]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_right (frame_sum_le w h fun n hn => (hf n hn).1) _
  · exact mul_le_mul_right (frame_sum_le w h fun n hn => (hf n hn).2.1) _
  · exact mul_le_mul_right (frame_sum_le w h fun n hn => (hf n hn).2.2) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ h) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ h) _
  · exact mul_le_mul_right (w.accruedOutputs_monotone _ h) _

/-- Deterministic loss of scoring horizon. Every term up to S is covered
by the observed charge at T when T+D extends far enough past S. -/
theorem schedulePrefix_le_observed {S T D : Time} (h : S ≤ T)
    (hd : S + tightHardLatencyCap dep kn ≤ T + D) (p : UnifiedSpace H R) :
    schedulePrefix dep la c hk S p ≤ observedSchedulePrefix dep la c hk T D p := by
  apply schedulePrefix_le_of_settled dep la c hk h p
  intro _ _ n hn r
  exact observed_playTime_of_age dep la c hk p (T+D) r n
    ((add_lt_add_of_lt_of_le hn le_rfl).trans_le hd)

/-- Exact at the original horizon once the full cap fits in the drain. -/
theorem observedSchedulePrefix_eq {D : Time} (hd : tightHardLatencyCap dep kn ≤ D)
    (T : Time) (p : UnifiedSpace H R) :
    observedSchedulePrefix dep la c hk T D p = schedulePrefix dep la c hk T p :=
  le_antisymm (observedSchedulePrefix_le dep la c hk T D p)
    (schedulePrefix_le_observed dep la c hk le_rfl (add_le_add le_rfl hd) p)

/-- Each first cover is already visible or behind an observed position.
The latter includes gaps that no later continuous step can fill. -/
def framesSettled (w : World H R) (f : Fin R → ℕ → Option ℝ) (T D : Time) : Prop :=
  ∀ n, w.source.capture n < T → ∀ r,
    (∃ k, Covers (observedPlays w f (T+D) r) k n) ∨
    ∃ j x, (w.speaker r).out j < T+D ∧ f r j = some x ∧ n < frameFrontier x

/-- Only extend observation if the prefix has an unresolved frame.
The decision uses the observed positions and the public hardware
and controller parameters. No delivery or eventual playback is assumed. -/
def replayDrain (kn : TightKnobs ℝ) (T D : Time) (p : UnifiedSpace H R) : Time :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  if framesSettled w f T D then D else
    max D (frameDrain (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn))

/-- With the fallback the three frame charges are exact on every finite
prefix, including paths that never resume. The remaining charges are
evaluated on their original outputs. -/
theorem observedSchedulePrefix_replay (T D : Time) (p : UnifiedSpace H R) :
    observedSchedulePrefix dep la c hk T (replayDrain dep la c kn T D p) p =
      schedulePrefix dep la c hk T p := by
  dsimp only [replayDrain]
  split
  · rename_i hs
    refine le_antisymm (observedSchedulePrefix_le dep la c hk T D p)
      (schedulePrefix_le_of_settled dep la c hk le_rfl p ?_)
    intro _ _ n hn r
    rcases hs n hn r with h | ⟨j,x,hj,hx,hf⟩
    · exact observed_first _ _ _ _ _ h
    exact observed_playTime_of_frontier dep la c hk p _ r hj hx hf
  exact observedSchedulePrefix_eq dep la c hk
    ((tightHardLatencyCap_le_frameDrain dep la c kn).trans (le_max_right _ _)) T p

private theorem rate_le_of_shift {a b : Time → ℝ≥0∞} {d : Time} (hd : 0 ≤ d)
    (hab : ∀ t, a t ≤ b (t+d)) : longRun a ≤ longRun b := by
  let e := fun t : Time => ENNReal.ofReal ((t+d)/t)
  let v := fun t : Time => b (t+d) / ENNReal.ofReal (t+d)
  have he : Tendsto e atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => 1 + d / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := d)).div_atTop tendsto_id)
    have h' : Tendsto (fun t : ℝ => (t+d)/t) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [add_div,div_self ht.ne']
    have hh := (ENNReal.continuous_ofReal.tendsto 1).comp h'
    rw [ENNReal.ofReal_one] at hh
    exact hh
  have ht : Tendsto (fun t : ℝ => t+d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d tendsto_id
  have hv : limsup v atTop ≤ longRun b :=
    ht.limsup_comp_le_limsup (u := fun t => b t / ENNReal.ofReal t)
  have hmul : limsup (e * v) atTop ≤ limsup v atTop := by
    have h := ENNReal.limsup_mul_le' (u := e) (v := v) (f := atTop)
      (Or.inl (by rw [he.limsup_eq]; exact one_ne_zero))
      (Or.inl (by rw [he.limsup_eq]; exact ENNReal.one_ne_top))
    simpa only [he.limsup_eq,one_mul] using h
  refine le_trans (limsup_le_limsup ?_) (hmul.trans hv)
  filter_upwards [eventually_gt_atTop (0 : Time)] with t ht'
  have hp := (ENNReal.ofReal_pos.mpr (add_pos_of_pos_of_nonneg ht' hd)).ne'
  refine (ENNReal.div_le_div_right (hab t) (ENNReal.ofReal t)).trans_eq ?_
  change _ = ENNReal.ofReal ((t+d)/t) * (b (t+d) / ENNReal.ofReal (t+d))
  rw [ENNReal.ofReal_div_of_pos ht', show ∀ a b c : ℝ≥0∞, a / b * c = a * c / b from
      fun a b c => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm],
    ENNReal.mul_div_cancel hp ENNReal.ofReal_ne_top]

/-- The same long-run six-weight charge over the full prior for every
fixed drain. No assumption about resumed playback or eventual delivery.
The finite comparison shifts time by at most the uncovered part of
the latency cap. -/
theorem observedScheduleRate_eq (D : Time) :
    (longRun fun t => ∫⁻ p, observedSchedulePrefix dep la c hk t D p ∂unifiedMeasure) =
      scheduleRate dep la c hk := by
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono (observedSchedulePrefix_le dep la c hk t D)) _)) ?_
  let d := max 0 (tightHardLatencyCap dep kn - D)
  have hd : 0 ≤ d := le_max_left _ _
  have hcap : tightHardLatencyCap dep kn - D ≤ d := le_max_right _ _
  refine rate_le_of_shift hd fun t => lintegral_mono
    (schedulePrefix_le_observed dep la c hk (le_add_of_nonneg_right hd) ?_)
  linarith only [hcap]

/-- The arrival floor still compares against all admissible transports.
Only frame observation stops at the drain. This identity supplies no
finite-sample confidence interval for the long-run ratio. -/
theorem unifiedTightSolution_excess_le_observed_sub_arrival (D : Time) {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ p, observedSchedulePrefix dep la c hk t D p ∂unifiedMeasure) -
      Arrival.arrivalFloor dep la c kn.speedBound := by
  rw [observedScheduleRate_eq dep la c hk D]
  exact unifiedTightSolution_excess_le_schedule_sub_arrival dep la c hk τ hτ

end Unisono.Solutions.Tight
