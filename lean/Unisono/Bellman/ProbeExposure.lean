-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Bellman.ProbeKernel
public import Unisono.Bellman.ProbeOverlap
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Probe slots exposed to host pauses, link outages, FIFO pauses and MAC stalls

Align one lattice of possible attempts to each capture. Account for a
slot touched by the selected queues once, across all failed intervals
that can affect a header or playback reference. Price the private
draws on the remaining clear slots jointly with queue exposure.
Restrict the full admission window using either the handover deadline
or the latest possible reference. The receiver never sees the masks.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Spec.Processes (Tame backlog valueAfter_eq measurable_valueAfter)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "E" => Real.exp maxClockLogRate
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "γ" => shiftedPeriod cfg
local notation "rs" p:max => Clock.read (World.clock (unifiedWorld dep p) dep.sender)
local notation "cap" p:max => CaptureDevice.capture (World.source (unifiedWorld dep p))

section Shift

/-- Shift one capture by a fixed offset on the actual sender clock. -/
def moved (x : ℝ) (p : U) (n : ℕ) : Time :=
  (((unifiedWorld dep p).clock dep.sender).timeAt ((rs p) ((cap p) n) + x)).getD 0

private theorem moved_read (x : ℝ) (p : U) (n : ℕ) :
    (rs p) (moved dep x p n) = (rs p) ((cap p) n) + x := by
  obtain ⟨t,he,hr⟩ := unifiedWorld_clock_timeAt_some dep p dep.sender ((rs p) ((cap p) n) + x)
  unfold moved
  rw [he]
  exact hr

omit pop support in
private theorem world_moved_meas {Ω : Type} [MeasurableSpace Ω]
    {world : Ω → World H R} (hw : MeasurableWorld dep world) (x : ℝ) (n : ℕ) :
    Measurable (fun p =>
      ((world p).clock dep.sender).timeAt
        (((world p).clock dep.sender).read ((world p).source.capture n) + x) |>.getD 0) := by
  have ht := (hw.clock_read dep.sender).comp (measurable_id.prodMk (hw.capture n))
  exact measurable_option_getD (g := fun _ => (0 : Time)) measurable_const
    ((hw.clock_timeAt dep.sender).comp (measurable_id.prodMk (ht.add_const x)))

private theorem moved_meas (x : ℝ) (n : ℕ) : Measurable (fun p => moved dep x p n) :=
  world_moved_meas dep (unifiedWorld_measurableWorld dep) x n

private theorem moved_mono (x : ℝ) (p : U) : Monotone (moved dep x p) := by
  intro n m h
  rw [← ((unifiedWorld dep p).clock dep.sender).strictMono.le_iff_le,moved_read,moved_read]
  exact add_le_add_left (((unifiedWorld dep p).clock dep.sender).strictMono.monotone
    ((unifiedWorld dep p).source.capture_strictMono.monotone h)) _

private theorem moved_dist (x : ℝ) (p : U) (n : ℕ) :
    |moved dep x p n - (cap p) n| ≤ E * |x| := by
  refine abs_sub_le_iff.mpr ⟨clock_duration dep p dep.sender (abs_nonneg _) ?_,
    clock_duration dep p dep.sender (abs_nonneg _) ?_⟩
  · rw [moved_read,add_sub_cancel_left]; exact le_abs_self x
  rw [moved_read]
  linarith only [neg_le_abs x]

omit pop support [DecidableEq H] in
private theorem period_eq : γ = E * E * (E / dep.rate) := by
  rw [shiftedPeriod,maxClockLogRateK_eq]
  rfl

omit pop support [DecidableEq H] in
private theorem period_pos : 0 < γ := by
  rw [period_eq]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (div_pos (Real.exp_pos _) dep.rate_pos)

/-- The transported intervals remain disjoint. Both the original
measure of a frame and its transported length have explicit bounds. -/
private theorem moved_length (x : ℝ) (p : U) (n : ℕ) :
    (cap p) (n+1) - (cap p) n ≤ E * E * (moved dep x p (n+1) - moved dep x p n) ∧
    moved dep x p (n+1) - moved dep x p n ≤ γ := by
  have he := (Real.exp_pos maxClockLogRate).le
  have hc := (unifiedWorld dep p).source.capture_strictMono.monotone (Nat.le_succ n)
  have hm := moved_mono dep x p (Nat.le_succ n)
  have h₁ := (unifiedWorld_clock_sub_bounds dep p dep.sender hc).2
  have h₂ := (unifiedWorld_clock_sub_bounds dep p dep.sender hm).2
  rw [moved_read,moved_read,add_sub_add_right_eq_sub] at h₂
  constructor
  · rw [mul_assoc]
    exact clock_duration dep p dep.sender (mul_nonneg he (sub_nonneg.mpr hm)) h₂
  rw [period_eq,mul_assoc]
  apply clock_duration dep p dep.sender (mul_nonneg he (div_nonneg he dep.rate_pos.le))
  rw [moved_read,moved_read,add_sub_add_right_eq_sub]
  exact h₁.trans (mul_le_mul_of_nonneg_left (frame_duration_le dep p n) he)

end Shift

section Exposure
variable (i j : H)
/-- The queues whose activity can be priced before revealing
the packet draws. All use the same capture and probe clocks. -/
inductive ProbeQueue where
  | outage
  | stall
  | fifo
  | host
  | medium
  | channel

variable (kind : ProbeQueue)

def queueWork (p : U) : Time → ℝ :=
  match kind with
  | .outage => linkWork i j p
  | .stall => stallWork i j p
  | .fifo => fifoWork i j p
  | .host => PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) i
  | .medium => PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) i
  | .channel => PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)

private def queueRates (B : ℝ) (pairs : ℕ) : ℝ × ℝ :=
  match kind with
  | .outage => (routeOutageLoad Real.pi B pairs, routeOutageStarts Real.pi B pairs)
  | .stall => routeStallMoments Real.pi B pairs
  | .fifo => routeFifoMoments Real.pi B pairs
  | .host => routeHostMoments Real.pi B pairs
  | .medium => mediumMoments Real.pi B pairs
  | .channel => routeChannelMoments Real.pi B pairs

local notation "X" => queueWork (R := R) i j kind
local notation "gate" B:max => Transit.gate (R := R) i j B

omit [DecidableEq H] in
private theorem queue_meas : WorkMeasurable X := by
  cases kind
  · exact workMeasurable_outage i j
  · exact workMeasurable_macHolPaused i j
  · exact workMeasurable_linkPaused i j
  · exact workMeasurable_hostPaused i
  · exact workMeasurable_mediumStorm i
  exact workMeasurable_channelStorm

omit support [DecidableEq H] in
private theorem queue_tame (p : U) : Tame (X p) := by
  cases kind <;> exact switchedCox_tame ..

omit support [DecidableEq H] in
private theorem queue_mono (p : U) : Monotone (X p) := by
  cases kind <;> exact switchedCox_monotone ..

private theorem queue_inc (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ (queueRates kind B pairs).1 ∧ ∀ s t, s ≤ t →
    (∫⁻ p : U, (gate B).indicator (fun q =>
      ENNReal.ofReal (X q t - X q s)) p ∂μ) ≤
        ENNReal.ofReal ((queueRates kind B pairs).1 * (t-s)) := by
  cases kind
  · exact route_inc hij B pairs
  · have h := route_stalls (R := R) hij B pairs
    exact ⟨h.1,fun s t hst => (h.2.2 s t hst).1⟩
  · have h := route_fifo (R := R) hij B pairs
    exact ⟨h.1,fun s t hst => (h.2.2 s t hst).1⟩
  · have h := route_host (R := R) hij B pairs
    exact ⟨h.1,fun s t hst => (h.2.2 s t hst).1⟩
  · have h := route_medium (R := R) hij B pairs
    exact ⟨h.1,fun s t hst => (h.2.2 s t hst).1⟩
  · have h := route_channel (R := R) hij B pairs
    exact ⟨h.1,fun s t hst => (h.2.2 s t hst).1⟩

private theorem queue_jump (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ (queueRates kind B pairs).2 ∧ ∀ s t, s ≤ t →
      μ {p | p ∈ gate B ∧ X p s < X p t} ≤
        ENNReal.ofReal ((queueRates kind B pairs).2 * (t-s)) := by
  cases kind
  · exact route_jump hij B pairs
  · have h := route_stalls (R := R) hij B pairs
    exact ⟨h.2.1,fun s t hst => (h.2.2 s t hst).2⟩
  · have h := route_fifo (R := R) hij B pairs
    exact ⟨h.2.1,fun s t hst => (h.2.2 s t hst).2⟩
  · have h := route_host (R := R) hij B pairs
    exact ⟨h.2.1,fun s t hst => (h.2.2 s t hst).2⟩
  · have h := route_medium (R := R) hij B pairs
    exact ⟨h.2.1,fun s t hst => (h.2.2 s t hst).2⟩
  · have h := route_channel (R := R) hij B pairs
    exact ⟨h.2.1,fun s t hst => (h.2.2 s t hst).2⟩

/-- The queue may already be busy at the start. Its work can also
increase at any instant of the attempted exchange, including its end. -/
def touched (x w : ℝ) (p : U) (n : ℕ) : Prop :=
  let a := moved dep x p n
  0 < backlog (X p) a ∨ X p a < X p (a+E*w)

omit [DecidableEq H] in
private theorem work_meas {Ω : Type} [MeasurableSpace Ω] {p : Ω → U} {s : Ω → Time}
    (hp : Measurable p) (ht : Measurable s) : Measurable fun z => X (p z) (s z) := by
  have hw := queue_meas (R := R) i j kind
  have he : (fun z => X (p z) (s z)) =
      (fun q : (Time → ℝ) × ℝ => Processes.valueAfter q.1 q.2) ∘
        (fun z => (X (p z),s z)) := funext fun z => (valueAfter_eq (hw.right _ _)).symm
  rw [he]
  exact measurable_valueAfter.comp ((hw.path.comp hp).prodMk ht)

theorem touched_meas (x w : ℝ) (n : ℕ) :
    MeasurableSet {p | touched dep i j kind x w p n} := by
  have hm := moved_meas dep x n
  exact (measurableSet_lt measurable_const ((queue_meas i j kind).busy hm)).union
    (measurableSet_lt (work_meas i j kind measurable_id hm)
      (work_meas i j kind measurable_id (hm.add_const _)))

theorem touched_of_busy (p : U) (n : ℕ) {x w s : ℝ} (hw : 0 ≤ w)
    (hl : (rs p) ((cap p) n) + x < (rs p) s)
    (hu : (rs p) s ≤ (rs p) ((cap p) n) + x + w)
    (hb : 0 < backlog (X p) s) : touched dep i j kind x w p n := by
  have ha : moved dep x p n ≤ s :=
    ((unifiedWorld dep p).clock dep.sender).strictMono.le_iff_le.mp
      ((moved_read dep x p n).le.trans hl.le)
  have htime : s ≤ moved dep x p n + E*w := by
    rw [← moved_read dep x p n] at hu
    exact sub_le_iff_le_add'.mp (clock_duration dep p dep.sender hw (sub_le_iff_le_add'.mpr hu))
  have hm : Monotone (X p) := queue_mono i j kind p
  by_cases h : 0 < backlog (X p) (moved dep x p n)
  · exact .inl h
  refine .inr (lt_of_not_ge fun he => ?_)
  have hs := backlog_step_le (show Tame (X p) from queue_tame i j kind p) hm ha
  have hno := (hm htime).trans he
  have hz := not_lt.mp h
  have h₀ : backlog (X p) (moved dep x p n) - (s - moved dep x p n) ≤ 0 := by
    linarith only [ha,hz]
  rw [max_eq_left h₀] at hs
  linarith only [hs,hno,hb]

private def startsNear (B w : ℝ) (p : U) (s : Time) : ℝ≥0∞ :=
  if p ∈ gate B ∧ X p (s-γ) < X p (s+γ+E*w) then 1 else 0

private theorem startsNear_meas (B w : ℝ) :
    Measurable (Function.uncurry (startsNear dep i j kind B w)) :=
  Measurable.ite ((measurable_fst (Transit.gate_ms i j B)).inter
    (measurableSet_lt (work_meas i j kind measurable_fst (measurable_snd.sub_const _))
      (work_meas i j kind measurable_fst ((measurable_snd.add_const _).add_const _))))
    measurable_const measurable_const

private theorem startsNear_cost (B : ℝ) {w : ℝ} (hw : 0 ≤ w) (pairs : ℕ)
    (hij : i ≠ j) (s : Time) :
    ∫⁻ p, startsNear dep i j kind B w p s ∂μ ≤ ENNReal.ofReal
      ((queueRates kind B pairs).2 * (E*w+(γ+γ))) := by
  have hm : MeasurableSet {p | p ∈ gate B ∧ X p (s-γ) < X p (s+γ+E*w)} :=
    (Transit.gate_ms i j B).inter (measurableSet_lt (work_meas i j kind measurable_id measurable_const)
      (work_meas i j kind measurable_id measurable_const))
  have he := mul_nonneg (Real.exp_pos maxClockLogRate).le hw
  have hp := period_pos dep
  rw [show E*w+(γ+γ) = s+γ+E*w-(s-γ) by ring]
  refine le_trans ?_ ((queue_jump (R := R) i j kind hij B pairs).2 (s-γ) (s+γ+E*w)
    (by linarith only [he,hp]))
  rw [← setLIntegral_one,← lintegral_indicator hm]
  refine lintegral_mono fun p => ?_
  unfold startsNear
  split
  · next h => rw [Set.indicator_of_mem h]
  exact zero_le

private def piece (F : Time → ℝ) (G : Time → ℝ≥0∞) (s t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (F t - F s) + ∫⁻ u in Set.Ioc s t, G u

omit pop support in
private theorem piece_add {F : Time → ℝ} (hf : Monotone F) (G : Time → ℝ≥0∞)
    {a b c : Time} (hab : a ≤ b) (hbc : b ≤ c) :
    piece F G a b + piece F G b c = piece F G a c := by
  have hd : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
  unfold piece
  rw [add_add_add_comm,← lintegral_union measurableSet_Ioc hd,Set.Ioc_union_Ioc_eq_Ioc hab hbc,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hf hab)) (sub_nonneg.mpr (hf hbc)),
    add_comm (F b - F a),sub_add_sub_cancel]

omit pop support in
private theorem piece_le {F : Time → ℝ} (hf : Monotone F) (G : Time → ℝ≥0∞)
    {a b c d : Time} (ha : a ≤ b) (hb : c ≤ d) : piece F G b c ≤ piece F G a d :=
  add_le_add (ENNReal.ofReal_le_ofReal (sub_le_sub (hf hb) (hf ha)))
    (lintegral_mono_set (Set.Ioc_subset_Ioc ha hb))

/-- Left endpoints of disjoint intervals ending before the start
of each attempt. The displacement is one maximum shifted period. -/
private def priorTime (x : ℝ) (p : U) (n : ℕ) : Time :=
  moved dep x p n - γ

private theorem prior_mono (x : ℝ) (p : U) : Monotone (priorTime dep x p) :=
  fun _ _ h => sub_le_sub (moved_mono dep x p h) le_rfl

private theorem touched_piece {x w B : ℝ} (p : U) (n : ℕ) (hw : 0 ≤ w) (hg : p ∈ gate B)
    (ht : touched dep i j kind x w p n) :
    ENNReal.ofReal (priorTime dep x p (n+1) - priorTime dep x p n) ≤
      piece (served (X p)) (startsNear dep i j kind B w p)
        (priorTime dep x p n) (priorTime dep x p (n+1)) := by
  let a := priorTime dep x p n
  let b := priorTime dep x p (n+1)
  let t := moved dep x p n
  have hab : a ≤ b := prior_mono dep x p (Nat.le_succ n)
  have hbt : b ≤ t := sub_le_iff_le_add.mpr
    (sub_le_iff_le_add'.mp (moved_length dep x p n).2)
  have hm : Monotone (X p) := queue_mono i j kind p
  by_cases hj : X p a < X p (t+E*w)
  · refine le_add_left ?_
    rw [← Real.volume_Ioc,← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    have hlo : s-γ ≤ a := sub_le_sub (hs.2.trans hbt) le_rfl
    have hhi : t ≤ s+γ := sub_le_iff_le_add.mp hs.1.le
    exact le_of_eq (ite_eq_left (And.intro hg
      (((hm hlo).trans_lt hj).trans_le (hm (add_le_add_left hhi (E*w)))))).symm
  have he : X p a = X p t := by
    rcases ht with h|h
    · exact le_antisymm (hm (hab.trans hbt)) (le_trans
        (hm (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hw))) (not_lt.mp hj))
    exact False.elim (hj ((hm (hab.trans hbt)).trans_lt h))
  have hb : 0 < backlog (X p) t :=
    Or.resolve_right ht fun h => hj ((hm (hab.trans hbt)).trans_lt h)
  have htame : Tame (X p) := queue_tame i j kind p
  have h := drained htame hm (hab.trans hbt) he hb
  have hu := served_le htame hm hbt
  exact le_add_right (ENNReal.ofReal_le_ofReal (by
    change b-a ≤ served (X p) b - served (X p) a
    linarith only [h,hu]))

def touchCharge (B x w : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if p ∈ gate B ∧ touched dep i j kind x w p n then 1 else 0

private theorem touch_prefix (B x : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (p : U) (hg : p ∈ gate B) {T : Time} (hT : 0 ≤ T) :
    (unifiedWorld dep p).accruedFrames (touchCharge dep i j kind B x w p) T ≤
      ENNReal.ofReal (E*E) * piece (served (X p)) (startsNear dep i j kind B w p)
        (-(E*|x|+γ)) (T+E*|x|) := by
  let a := priorTime dep x p
  let b := -(E*|x|+γ)
  let u := T+E*|x|
  let F := served (X p)
  let G := startsNear dep i j kind B w p
  have he := mul_nonneg (Real.exp_pos maxClockLogRate).le (abs_nonneg x)
  have hp := period_pos dep
  have hu : b ≤ u := by dsimp only [b,u]; linarith only [he,hT,hp]
  have ha : Monotone a := prior_mono dep x p
  have hb (n) : b ≤ a n := by
    refine le_trans ?_ (ha (Nat.zero_le n))
    have h := (abs_le.mp (moved_dist dep x p 0)).1
    rw [unifiedWorld_capture_zero dep p] at h
    dsimp only [a,b,priorTime]
    linarith only [h]
  have hend (n) (hn : (cap p) n < T) : a (n+1) ≤ u := by
    have h := (abs_le.mp (moved_dist dep x p n)).2
    dsimp only [a,u,priorTime]
    linarith only [h,hn,(moved_length dep x p n).2]
  have hm : Monotone F := served_mono (show Tame (X p) from queue_tame i j kind p)
    (queue_mono i j kind p)
  rw [World.accruedFrames,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => le_trans (b := ENNReal.ofReal (E*E) * piece F G b (min (a N) u))
    ?_ (mul_le_mul_of_nonneg_left (piece_le hm G le_rfl (min_le_right ..)) zero_le)
  induction N with
  | zero => rw [range_zero,sum_empty]; exact zero_le
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hn : (cap p) n < T
    · have hn' := hend n hn
      have hn'' := (ha (Nat.le_succ n)).trans hn'
      rw [min_eq_left hn''] at ih
      rw [min_eq_left hn']
      rw [← piece_add hm G (hb n) (ha (Nat.le_succ n)),mul_add,ite_eq_left hn]
      refine add_le_add ih ?_
      unfold touchCharge
      split
      · next ht =>
        rw [one_mul]
        refine le_trans (ENNReal.ofReal_le_ofReal (moved_length dep x p n).1) ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        have ha' : a (n+1) - a n = moved dep x p (n+1) - moved dep x p n :=
          sub_sub_sub_cancel_right ..
        rw [← ha']
        exact mul_le_mul_of_nonneg_left (touched_piece dep i j kind p n hw hg ht.2) zero_le
      rw [zero_mul]
      exact zero_le
    rw [ite_eq_right hn,add_zero]
    exact ih.trans (mul_le_mul_of_nonneg_left
      (piece_le hm G le_rfl (min_le_min (ha (Nat.le_succ n)) le_rfl)) zero_le)

/-- Price a single shifted attempt across all captures. The integration
is over the original prior. Neither the inverse clock nor the probe times
are assumed independent of the queue processes. -/
private theorem touch_rate (hij : i ≠ j) (B x : ℝ) {w : ℝ} (hw : 0 ≤ w) (pairs : ℕ) :
    Charge dep (touchCharge dep i j kind B x w)
      (E*E*((queueRates kind B pairs).1 +
        (queueRates kind B pairs).2 * (E*w+(γ+γ)))) := by
  let a := -(E*|x|+γ)
  let b := E*|x|
  let jmp := (queueRates kind B pairs).2 * (E*w+(γ+γ))
  have he := (Real.exp_pos maxClockLogRate).le
  have hg := (period_pos dep).le
  have hab : a ≤ b := by unfold a b; linarith only [hg,mul_nonneg he (abs_nonneg x)]
  obtain ⟨hl,hi⟩ := queue_inc (R := R) i j kind hij B pairs
  have hj : 0 ≤ jmp := mul_nonneg (queue_jump (R := R) i j kind hij B pairs).1
    (add_nonneg (mul_nonneg he hw) (add_nonneg hg hg))
  refine ⟨mul_nonneg (mul_nonneg he he) (add_nonneg hl hj),fun n =>
    Measurable.ite ((Transit.gate_ms i j B).inter (touched_meas dep i j kind x w n))
      measurable_const measurable_const,?_⟩
  let servedPart T := ∫⁻ p, (gate B).indicator (fun q =>
    ENNReal.ofReal (served (X q) (T+b) - served (X q) a)) p ∂μ
  let jumpPart T := ENNReal.ofReal (jmp*T + jmp*(b-a))
  have hs : longRun servedPart ≤ ENNReal.ofReal ((queueRates kind B pairs).1) :=
    served_average (X) (queue_tame i j kind) (queue_mono i j kind)
      (queue_meas i j kind) (gate B) hab hi
  have h : longRun (fun T => servedPart T + jumpPart T) ≤
      ENNReal.ofReal ((queueRates kind B pairs).1 + jmp) := by
    rw [ENNReal.ofReal_add hl hj]
    exact (longRun_add_le _ _).trans
      (add_le_add hs (longRun_ofReal_linear_add_const_le jmp (jmp*(b-a))))
  rw [ENNReal.ofReal_mul (mul_nonneg he he)]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_of_nonneg_left h zero_le))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  let G := startsNear dep i j kind B w
  have hm := startsNear_meas dep i j kind B w
  have hJ : (∫⁻ p, (∫⁻ s in Set.Ioc a (T+b), G p s) ∂μ) ≤ jumpPart T := by
    rw [lintegral_lintegral_swap (f := G) hm.aemeasurable]
    refine (lintegral_mono (fun s => startsNear_cost dep i j kind B hw pairs hij s)).trans ?_
    unfold jumpPart
    rw [setLIntegral_const,Real.volume_Ioc,← ENNReal.ofReal_mul hj,← mul_add,← add_sub_assoc]
  have hmg : Measurable fun p => ∫⁻ s in Set.Ioc a (T+b), G p s := hm.lintegral_prod_right
  refine ENNReal.div_le_div_right (le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hJ) zero_le)) _
  unfold servedPart
  rw [← lintegral_add_right _ hmg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ gate B
  · rw [Set.indicator_of_mem hp]
    exact touch_prefix dep i j kind B x hw p hp hT
  simp only [World.accruedFrames,touchCharge,hp,false_and,ite_false,zero_mul,ite_self,tsum_zero,zero_le]

end Exposure

variable (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
  (r : Fin R)
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "w" d:max => attemptSpan tp d
local notation "sendWidth" leg:max d:max => (ite (leg = true) (DerivedParams.tick tp) (w d))

/-- Use the same attempts, masks and private packet law on the
full admission history and on each restricted interval. -/
def historyBack (t : DerivedParams ℝ) : ProbeHistory → ℝ
  | .handover _ => headerLookback t
  | _ => span t

def historyAhead (params : AlgConfig H R ℝ) (t : DerivedParams ℝ) : ProbeHistory → ℝ
  | .admission => t.knobs.syncWin
  | .playback limit _ => min t.knobs.syncWin limit
  | .handover τ => headerAhead params t τ

def historySlots (params : AlgConfig H R ℝ) (t : DerivedParams ℝ) (d : ℝ) : ProbeHistory → ℕ
  | .admission => admissionSlots t d
  | .playback limit _ => playbackSlots t d limit
  | .handover τ => headerSlots params t d τ

variable (τ : ProbeHistory)
local notation "slots" d:max => historySlots cfg tp d τ
local notation "back" => historyBack tp τ
local notation "ahead" => historyAhead cfg tp τ

omit pop support in
theorem history_subset (t : ℝ) :
    searchLeft dep la c kn r .admission t ≤ searchLeft dep la c kn r (.bounded τ) t ∧
    searchRight dep la c kn r (.bounded τ) t ≤ searchRight dep la c kn r .admission t := by
  cases τ with
  | admission => exact ⟨le_rfl,le_rfl⟩
  | playback => exact ⟨le_rfl,min_le_min le_rfl (add_le_add le_rfl (min_le_left ..))⟩
  | handover a => exact handover_subset dep la c kn r a t

omit pop support [DecidableEq H] in
private theorem history_count (d : ℝ) :
    slots d = ⌊(back + ahead) / w d⌋₊ + 1 := by
  cases τ <;> rfl

local notation "trialSpan" => ProbeUse.interval tp (ProbeUse.bounded τ)
local notation "tries" d:max => attemptsIn tp d trialSpan

section Pricing

omit support [DecidableEq H]

omit pop in
theorem coverSlope_nonneg (b : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    0 ≤ coverSlope b f n := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih => exact le_max_of_le_left ih

omit pop in
theorem coverSlope_bound {b : ℝ} {f : ℕ → ℝ} (h₀ : f 0 ≤ b) {a n : ℕ} (ha : a ≤ n) :
    f a ≤ b + coverSlope b f n * a := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero ha,Nat.cast_zero,mul_zero,add_zero]; exact h₀
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le ha with h|h
    · subst a
      rw [← sub_le_iff_le_add',← div_le_iff₀ (by positivity : (0 : ℝ) < ↑(n+1 : ℕ))]
      exact le_max_right _ _
    exact (ih (Nat.le_of_lt_succ h)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) _)

omit pop in
private theorem raiseTest_spec (b : ℝ) (f : ℕ → ℝ) (k j : ℕ) (h : f k ≤ b) :
    k ≤ raiseTest b f k j ∧ f (raiseTest b f k j) ≤ b := by
  induction j with
  | zero => exact ⟨le_rfl,h⟩
  | succ j ih =>
    rw [raiseTest]
    split
    · next he => exact ⟨by omega,of_decide_eq_true he⟩
    exact ih

variable (t : DerivedParams ℝ) (d : ℝ) (trials : ℕ) (z : ℝ) (count m k : ℕ) (mac : Option ℝ) (trim : Option ℕ)
local notation "L₀" => exposureLineFor trials z count m k mac trim
local notation "risk" a:max b:max => selectedRisk count z a b mac

private theorem risk_nonneg : 0 ≤ risk m k :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg count)
    (quietTail_nonneg ({ MarkBudget.screen z mac with maxQuiet := k }) m))

private theorem risk_anti : Antitone (fun v => risk v k) :=
  fun _ _ h => min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (quietTail_antitone (.screen z mac) k h) (Nat.cast_nonneg count))

private theorem interval_le (a : ℕ) :
    intervalRisk count trials z a k mac trim ≤ risk (trials - a) k := by
  cases trim with
  | none => exact le_rfl
  | some _ => exact min_le_left ..

/-- The price dominates the selected-packet probability at the
actual number of exposed slots, even after raising the test. -/
theorem exposureTest_spec {a : ℕ} (ha : a ≤ trials) :
    k ≤ exposureTestFor trials z L₀ count k a mac trim ∧
    intervalRisk count trials z a (exposureTestFor trials z L₀ count k a mac trim)
      mac trim ≤ (L₀).cost a :=
  raiseTest_spec _ _ _ _ (coverSlope_bound
    (f := fun j => intervalRisk count trials z j k mac trim) (le_max_right _ _) ha)

private theorem line_base (hm : m ≤ trials) : (L₀).base = risk m k := by
  dsimp only [exposureLineFor]
  rw [ite_eq_left hm]
  exact max_eq_left ((interval_le trials z count k mac trim 0).trans (risk_anti z count k mac hm))

/-- The old unit charge after N−m+1 touches also dominates every
row of the new table, hence bounds its slope. -/
private theorem slope_le (hm : m ≤ trials) :
    (L₀).slope ≤ 1 / (((trials - m + 1 : ℕ) : ℝ)) := by
  let n := trials
  let D : ℝ := (↑(n - m + 1 : ℕ) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  let f := fun a => intervalRisk count n z a k mac trim
  have hb (a : ℕ) : (f (a+1) - (L₀).base) / ↑(a+1 : ℕ) ≤ 1 / D := by
    rw [line_base trials z count m k mac trim hm]
    have hu := interval_le trials z count k mac trim (a+1)
    by_cases he : a+1 ≤ n-m
    · have hv : m ≤ n - (a+1) := by omega
      exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu.trans (risk_anti z count k mac hv)))
        (Nat.cast_nonneg _)).trans (by positivity)
    have ht : f (a+1) ≤ 1 := hu.trans (min_le_left _ _)
    exact (div_le_div_of_nonneg_right ((sub_le_self _ (risk_nonneg z count m k mac)).trans ht)
      (Nat.cast_nonneg _)).trans
      (one_div_le_one_div_of_le hd (Nat.cast_le.mpr (by omega)))
  suffices ∀ j, coverSlope (L₀).base f j ≤ 1/D from this n
  intro j
  induction j with
  | zero => exact div_nonneg zero_le_one hd.le
  | succ j ih => exact max_le ih (hb j)

/-- Even with a stronger failure test, the explicit cost never
exceeds the sum of the two separate allowances. -/
theorem combinedShare_le (params : AlgConfig H R ℝ) (load starts : ℝ)
    (hm : m ≤ attempts t d) (hl : 0 ≤ slotExposure params t d load starts) :
    combinedShare count (slotExposure params t d load starts) (exposureLine t d z count m k mac trim) ≤
      blockedShare params t d load starts count m + risk m k := by
  let leg := slotExposure params t d load starts
  let hits : ℝ := count * (leg + leg)
  have hh : 0 ≤ hits := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hl hl)
  let row := exposureLineFor (attempts t d) z count m k mac trim
  change min 1 (row.base + row.slope * hits) ≤
    min 1 (hits / ↑(attempts t d - m + 1 : ℕ)) + risk m k
  unfold row
  rw [line_base (attempts t d) z count m k mac trim hm,add_comm (risk m k),← min_add_add_right]
  refine min_le_min (le_add_of_nonneg_right (risk_nonneg z count m k mac)) (add_le_add_left ?_ _)
  rw [div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_right (slope_le (attempts t d) z count m k mac trim hm) hh

omit pop in
private theorem coverSlope_mono {base : ℝ} {f g : ℕ → ℝ} (h : ∀ a, f a ≤ g a) (n : ℕ) :
    coverSlope base f n ≤ coverSlope base g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact max_le_max ih (div_le_div_of_nonneg_right (sub_le_sub (h _) le_rfl) (Nat.cast_nonneg _))

private theorem combinedShare_le_of_risk (leg base : ℝ) (g : ℕ → ℝ)
    (he : (L₀).base = base)
    (hg : ∀ a, intervalRisk count trials z a k mac trim ≤ g a) (hl : 0 ≤ leg) :
    combinedShare count leg L₀ ≤
      combinedShare count leg ⟨base,coverSlope base g trials⟩ := by
  have hs : (L₀).slope ≤ coverSlope base g trials := by
    change coverSlope (L₀).base _ _ ≤ _
    rw [he]
    exact coverSlope_mono hg _
  let hits : ℝ := count * (leg + leg)
  change min 1 ((L₀).base + (L₀).slope * hits) ≤
    min 1 (base + coverSlope base g trials * hits)
  exact min_le_min le_rfl (add_le_add he.le (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hl hl))))

/-- Grouping intervals retains the original intercept and can only
decrease the price per exposed slot. -/
theorem combinedShare_le_untrimmed (leg : ℝ)
    (hm : m ≤ trials) (hl : 0 ≤ leg) :
    combinedShare count leg L₀ ≤ combinedShare count leg (exposureLineFor trials z count m k mac) :=
  combinedShare_le_of_risk trials z count m k mac trim leg
    (exposureLineFor trials z count m k mac).base (fun a => risk (trials - a) k)
    ((line_base trials z count m k mac trim hm).trans (line_base trials z count m k mac none hm).symm)
    (interval_le trials z count k mac trim) hl

/-- The earlier group calculation covers the same event as the
sliding calculation, at every queue count. Thus the sliding calculation
cannot raise the price per exposed slot at the same intercept. -/
theorem combinedShare_le_grouped (b : ℕ) (leg : ℝ)
    (hm : m ≤ trials) (hl : 0 ≤ leg) :
    combinedShare count leg (exposureLineFor trials z count m k mac (some b)) ≤
      let n := trials
      let old := fun a => min (selectedRisk count z (n-a) k mac)
        (overlapRisk count n (trialRisk (.screen z mac)) a k b)
      let base := selectedRisk count z m k mac
      combinedShare count leg ⟨base,coverSlope base old n⟩ := by
  refine combinedShare_le_of_risk trials z count m k mac (some b) leg _ _
    (line_base trials z count m k mac (some b) hm) ?_ hl
  intro a
  dsimp only [intervalRisk]
  refine min_le_min le_rfl ?_
  split
  · exact min_le_left ..
  exact le_rfl

end Pricing

variable (screen : ProbeScreen)

section Lattice

/-- Index the whole admission history once. Each probe interval uses a
consecutive subset, which can overlap other intervals. Anchor the
first slot to the capture, before any packet draws are revealed. -/
def offsetAt (d : ℝ) (l : ℕ) : ℝ := -back + l * w d

local notation "lastWidth" d:max => max (0 : ℝ) (w d - replyDeadlineStart d)

/-- For the ping's host require a hit in the whole attempt and in
one of the two windows that contain the send and reply deadline.
Either accounting can therefore pay for the same mask. -/
def hostHit (i j : H) (ping : Bool) (x d : ℝ) (p : U) (n : ℕ) : Prop :=
  touched dep i j .host x (w d) p n ∧
    (ping = false ∨ touched dep i j .host x (tp).tick p n ∨
      touched dep i j .host (x + replyDeadlineStart d) (lastWidth d) p n)

def hostBill (i j : H) (ping : Bool) (B x d : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let all := touchCharge dep i j .host B x (w d) p n
  if ping then min all (touchCharge dep i j .host B x (tp).tick p n +
    touchCharge dep i j .host B (x + replyDeadlineStart d) (lastWidth d) p n)
  else all

private theorem hostBill_ge {i j : H} {ping : Bool} {B x d : ℝ} {p : U} {n : ℕ}
    (hg : p ∈ Transit.gate i j B) (ha : hostHit dep la c kn i j ping x d p n) :
    1 ≤ hostBill dep la c kn i j ping B x d p n := by
  have ge (a v) (h : touched dep i j .host a v p n) :
      1 ≤ touchCharge dep i j .host B a v p n := (ite_eq_left ⟨hg,h⟩).ge
  cases ping
  · exact ge _ _ ha.1
  refine le_min (ge _ _ ha.1) ?_
  rcases ha.2 with h|h|h
  · cases h
  · exact le_add_right (ge _ _ h)
  exact le_add_left (ge _ _ h)

/-- Select on queue paths alone. Packet marks are still private
when the identity and number of unexposed attempts become known. -/
def hitLeg (i j : H) (ping : Bool) (x d fifoWidth : ℝ) (p : U) (n : ℕ) : Prop :=
  let send := sendWidth ping d
  touched dep i j .outage x (w d) p n ∨
    (screen.stalls = true ∧ touched dep i j .stall x (screen.departureEnd send (w d)) p n) ∨
    (screen.fifoPaid = true ∧ touched dep i j .fifo x (screen.departureEnd send fifoWidth) p n) ∨
    (screen.hostsPaid = true ∧ hostHit dep la c kn i j ping x d p n) ∨
    (screen = .storms ∧ touched dep i j .medium x send p n)

private theorem hitLeg_meas (i j : H) (ping : Bool) (x d fifoWidth : ℝ) (n : ℕ) :
    MeasurableSet {p | hitLeg dep la c kn screen i j ping x d fifoWidth p n} := by
  let send := sendWidth ping d
  have hh : MeasurableSet {p | hostHit dep la c kn i j ping x d p n} :=
    (touched_meas dep i j .host x (w d) n).inter ((MeasurableSet.const _).union
      ((touched_meas dep i j .host x (tp).tick n).union
        (touched_meas dep i j .host (x + replyDeadlineStart d) (lastWidth d) n)))
  exact (touched_meas dep i j .outage x (w d) n).union
    (((MeasurableSet.const _).inter (touched_meas dep i j .stall x (screen.departureEnd send (w d)) n)).union
      (((MeasurableSet.const _).inter (touched_meas dep i j .fifo x (screen.departureEnd send fifoWidth) n)).union
        (((MeasurableSet.const _).inter hh).union
          ((MeasurableSet.const _).inter (touched_meas dep i j .medium x send n)))))

def legBill (i j : H) (ping : Bool) (B x d fifoWidth : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let send := sendWidth ping d
  let loss := touchCharge dep i j .outage B x (w d) p n
  let base := if screen.stalls then
    loss + touchCharge dep i j .stall B x (screen.departureEnd send (w d)) p n else loss
  let links := if screen.fifoPaid then
    base + touchCharge dep i j .fifo B x (screen.departureEnd send fifoWidth) p n else base
  let hosts := if screen.hostsPaid then links + hostBill dep la c kn i j ping B x d p n else links
  if screen = .storms then hosts + touchCharge dep i j .medium B x send p n else hosts

omit pop support [DecidableEq H] in
private theorem extendBill (P : Prop) [Decidable P] {a b : ℝ≥0∞} (h : 1 ≤ a) :
    1 ≤ if P then a + b else a := by
  split
  · exact le_add_right h
  exact h

private theorem legBill_ge {i j : H} {ping : Bool} {p : U} {B x d f : ℝ} {n : ℕ}
    (hg : p ∈ Transit.gate i j B) (ha : hitLeg dep la c kn screen i j ping x d f p n) :
    1 ≤ legBill dep la c kn screen i j ping B x d f p n := by
  unfold legBill
  have covered (kind u) (h : touched dep i j kind x u p n) :
      touchCharge dep i j kind B x u p n = 1 := ite_eq_left ⟨hg,h⟩
  rcases ha with h|⟨hs,h⟩|⟨hf,h⟩|⟨hh,h⟩|⟨hm,h⟩
  · exact extendBill _ (extendBill _ (extendBill _ (extendBill _ (covered _ _ h).ge)))
  · refine extendBill _ (extendBill _ (extendBill _ ?_))
    rw [ite_eq_left hs,covered _ _ h]
    exact le_add_left le_rfl
  · refine extendBill _ (extendBill _ ?_)
    rw [ite_eq_left hf,covered _ _ h]
    exact le_add_left le_rfl
  · refine extendBill _ ?_
    rw [ite_eq_left hh]
    exact le_add_left (hostBill_ge dep la c kn hg h)
  rw [ite_eq_left hm,covered _ _ h]
  exact le_add_left le_rfl

/-- Each side pays once for its host, including its receiving window. -/
def sidePrice (ping : Bool) (d B f : ℝ) (pairs : ℕ) : ℝ :=
  let send := sendWidth ping d
  let loss := legExposure cfg tp Real.pi d B pairs false
  let mac := routeStallMoments Real.pi B pairs
  let base := if screen.stalls then
    loss + exposureAt cfg (screen.departureEnd send (w d)) mac.1 mac.2 else loss
  let rate := routeFifoMoments Real.pi B pairs
  let links := if screen.fifoPaid then
    base + exposureAt cfg (screen.departureEnd send f) rate.1 rate.2 else base
  let host := routeHostMoments Real.pi B pairs
  let pause := if ping then senderHostExposure cfg tp d host.1 host.2
    else slotExposure cfg tp d host.1 host.2
  let hosts := if screen.hostsPaid then links + pause else links
  let medium := mediumMoments Real.pi B pairs
  if screen = .storms then hosts + exposureAt cfg send medium.1 medium.2 else hosts

def meanPrice (d B : ℝ) (pairs : ℕ) : ℝ :=
  match screen with
  | .storms => releasedExposure cfg tp Real.pi d B pairs + survivingExposure cfg tp Real.pi d B pairs
  | .hosts =>
    let h := routeHostMoments Real.pi B pairs
    fifoExposure cfg tp Real.pi d B pairs + hostPairExposure cfg tp d h.1 h.2
  | .fifo => fifoExposure cfg tp Real.pi d B pairs
  | _ => legExposure cfg tp Real.pi d B pairs screen.stalls

omit pop support [DecidableEq H] in
private theorem ping_nonneg (hk : TightKnobsValid kn) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ replyLag tp d := by
  rw [replyLag,maxClockLogRateK_eq]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hd)
    (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le

omit support [DecidableEq H] in
private theorem meanPrice_sum (d B : ℝ) (pairs : ℕ) :
    let avg := meanPrice dep la c kn screen d B pairs
    let legs := sidePrice dep la c kn screen true d B (replyLag tp d) pairs +
      sidePrice dep la c kn screen false d B (w d) pairs
    let ch := routeChannelMoments Real.pi B pairs
    avg + avg = if screen = .storms then legs + slotExposure cfg tp d ch.1 ch.2 else legs := by
  let a := legExposure cfg tp Real.pi d B pairs true
  let rate := routeFifoMoments Real.pi B pairs
  let x := exposureAt cfg (replyLag tp d) rate.1 rate.2
  let y := slotExposure cfg tp d rate.1 rate.2
  let host := routeHostMoments Real.pi B pairs
  let h := slotExposure cfg tp d host.1 host.2
  let s := senderHostExposure cfg tp d host.1 host.2
  let avg := (s+h)/(1+1)
  cases screen
  · rfl
  · rfl
  · change a + (x+y)/(1+1) + (a + (x+y)/(1+1)) = a + x + (a+y)
    ring
  · change a + (x+y)/(1+1) + avg + (a + (x+y)/(1+1) + avg) = a + x + s + (a+y+h)
    unfold avg
    ring
  let medium := mediumMoments Real.pi B pairs
  let o := legExposure cfg tp Real.pi d B pairs false
  let mac := routeStallMoments Real.pi B pairs
  let mf := exposureAt cfg (tp).tick mac.1 mac.2
  let mr := slotExposure cfg tp d mac.1 mac.2
  let fx := exposureAt cfg (tp).tick rate.1 rate.2
  let front := exposureAt cfg (tp).tick medium.1 medium.2
  let rear := slotExposure cfg tp d medium.1 medium.2
  let ch := routeChannelMoments Real.pi B pairs
  let both := slotExposure cfg tp d ch.1 ch.2
  let price := o + (mf+mr)/(1+1) + (fx+y)/(1+1) + (avg + ((front+rear)/(1+1) + both/(1+1)))
  change price + price = o + mf + fx + s + front + (o+mr+y+h+rear) + both
  unfold price avg
  ring

private theorem legBill_rate (i j : H) (hij : i ≠ j) (ping : Bool) {d f : ℝ}
    (B x : ℝ) (hw : 0 ≤ w d) (hf : 0 ≤ f) (ht : 0 ≤ (tp).tick) (pairs : ℕ) :
    Charge dep (legBill dep la c kn screen i j ping B x d f)
      (sidePrice dep la c kn screen ping d B f pairs) := by
  have h (kind) {u : ℝ} (hu : 0 ≤ u) (start : ℝ := x) : Charge dep (touchCharge dep i j kind B start u)
      (exposureAt cfg u (queueRates kind B pairs).1 (queueRates kind B pairs).2) := by
    rw [exposureAt,maxClockLogRateK_eq]
    exact touch_rate dep i j kind hij B start hu pairs
  have hosts : Charge dep (hostBill dep la c kn i j ping B x d)
      (let host := routeHostMoments Real.pi B pairs
       if ping then senderHostExposure cfg tp d host.1 host.2
       else slotExposure cfg tp d host.1 host.2) := by
    cases ping
    · exact h .host hw
    exact (h .host hw).min ((h .host ht).add
      (h .host (le_max_left 0 (w d - replyDeadlineStart d)) (x + replyDeadlineStart d)))
  cases screen
  · exact h .outage hw
  · exact (h .outage hw).add (h .stall hw)
  · exact ((h .outage hw).add (h .stall hw)).add (h .fifo hf)
  · exact (((h .outage hw).add (h .stall hw)).add (h .fifo hf)).add hosts
  have hs : 0 ≤ sendWidth ping d := by split <;> assumption
  exact ((((h .outage hw).add (h .stall hs)).add (h .fifo hs)).add hosts).add (h .medium hs)

def affected (d : ℝ) (p : U) (n l : ℕ) : Prop :=
  let x := offsetAt dep la c kn τ d l
  hitLeg dep la c kn screen i₀ j₀ true x d (replyLag tp d) p n ∨
    hitLeg dep la c kn screen j₀ i₀ false x d (w d) p n ∨
    (screen = .storms ∧ touched dep i₀ j₀ .channel x (w d) p n)

private theorem affected_meas (d : ℝ) (n l : ℕ) :
    MeasurableSet {p | affected dep la c kn r τ screen d p n l} :=
  (hitLeg_meas dep la c kn screen i₀ j₀ true _ _ _ _).union
    ((hitLeg_meas dep la c kn screen j₀ i₀ false _ _ _ _).union
      ((MeasurableSet.const _).inter (touched_meas dep i₀ j₀ .channel _ _ _)))

private theorem affected_stable {a b : H} {Q : ℕ} {p p' : U} (he : p.1 = p'.1)
    (ha : ∀ v, ¬isLinkPktCoordGe a b Q v → p.2 v = p'.2 v) (d : ℝ) (n l : ℕ) :
    affected dep la c kn r τ screen d p n l ↔ affected dep la c kn r τ screen d p' n l := by
  rcases p with ⟨θ,ω⟩
  rcases p' with ⟨θ',ω'⟩
  change θ = θ' at he
  subst θ'
  dsimp only at ha
  obtain ⟨hc,hs,_⟩ := unifiedWorld_eq_off_pktGe dep θ a b Q ha
  have hw (i j : H) : linkWork i j (θ,ω) = linkWork i j (θ,ω') := by
    have h (k : Fin 2) : (fun m => extractDyn ω (.outageCells i j k m)) =
        (fun m => extractDyn ω' (.outageCells i j k m)) := by
      funext m
      unfold extractDyn
      rw [ha (.outageCells i j k m) (by simp [isLinkPktCoordGe])]
    unfold linkWork PathSample.outage
    dsimp only
    rw [h 0,h 1]
  have hsw (i j : H) : stallWork i j (θ,ω) = stallWork i j (θ,ω') := by
    have h (k : Fin 2) : (fun m => extractDyn ω (.macHolCells i j k m)) =
        (fun m => extractDyn ω' (.macHolCells i j k m)) := by
      funext m
      unfold extractDyn
      rw [ha (.macHolCells i j k m) (by simp [isLinkPktCoordGe])]
    unfold stallWork PathSample.macHolPaused
    dsimp only
    rw [h 0,h 1]
  have hfw (i j : H) : fifoWork i j (θ,ω) = fifoWork i j (θ,ω') := by
    have h (k : Fin 2) : (fun m => extractDyn ω (.linkPauseCells i j k m)) =
        (fun m => extractDyn ω' (.linkPauseCells i j k m)) := by
      funext m
      unfold extractDyn
      rw [ha (.linkPauseCells i j k m) (by simp [isLinkPktCoordGe])]
    unfold fifoWork PathSample.linkPaused
    dsimp only
    rw [h 0,h 1]
  have hhost (i : H) : PathSample.hostPaused (extractHyper θ) (extractDyn ω) i =
      PathSample.hostPaused (extractHyper θ) (extractDyn ω') i := by
    have h (k : Fin 2) : (fun m => extractDyn ω (.hostPauseCells i k m)) =
        (fun m => extractDyn ω' (.hostPauseCells i k m)) := by
      funext m
      unfold extractDyn
      rw [ha (.hostPauseCells i k m) (by simp [isLinkPktCoordGe])]
    unfold PathSample.hostPaused
    rw [h 0,h 1]
  have hmedium (i : H) : PathSample.mediumStorm (extractHyper θ) (extractDyn ω) i =
      PathSample.mediumStorm (extractHyper θ) (extractDyn ω') i := by
    have h (k : Fin 2) : (fun m => extractDyn ω (.hostStormCells i k m)) =
        (fun m => extractDyn ω' (.hostStormCells i k m)) := by
      funext m
      unfold extractDyn
      rw [ha (.hostStormCells i k m) (by simp [isLinkPktCoordGe])]
    unfold PathSample.mediumStorm
    rw [h 0,h 1]
  have hchannel : PathSample.channelStorm (extractHyper θ) (extractDyn ω) =
      PathSample.channelStorm (extractHyper θ) (extractDyn ω') := by
    have h (k : Fin 2) : (fun m => extractDyn ω (.chStormCells k m)) =
        (fun m => extractDyn ω' (.chStormCells k m)) := by
      funext m
      unfold extractDyn
      rw [ha (.chStormCells k m) (by simp [isLinkPktCoordGe])]
    unfold PathSample.channelStorm
    rw [h 0,h 1]
  simp only [affected,hitLeg,hostHit,touched,moved,hc,hs,queueWork,hw,hsw,hfw,hhost,hmedium,hchannel]

def slotBill (d B : ℝ) (l : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let x := offsetAt dep la c kn τ d l
  let legs := legBill dep la c kn screen i₀ j₀ true B x d (replyLag tp d) p n +
    legBill dep la c kn screen j₀ i₀ false B x d (w d) p n
  if screen = .storms then legs + touchCharge dep i₀ j₀ .channel B x (w d) p n else legs

/-- The entire queue mask is fixed before reading packet marks. -/
def hitSet (d : ℝ) (p : U) (n : ℕ) : Finset ℕ :=
  (range (slots d)).filter (affected dep la c kn r τ screen d p n)

/-- Count each affected lattice slot once, including when both
directions are busy. No probe interval ever needs more than N slots. -/
def hits (d B : ℝ) (p : U) (n : ℕ) : ℕ :=
  if p ∈ Transit.gate i₀ j₀ B then
    min (tries d) (hitSet dep la c kn r τ screen d p n).card
  else 0

private theorem hits_le (d B : ℝ) (p : U) (n : ℕ) :
    hits dep la c kn r τ screen d B p n ≤ tries d := by
  unfold hits
  split
  · exact min_le_left ..
  exact Nat.zero_le _

theorem hitSet_meas (d : ℝ) (n : ℕ) :
    Measurable (fun p => hitSet dep la c kn r τ screen d p n) := by
  have hf (s : Finset ℕ) : Measurable fun p => s.filter (affected dep la c kn r τ screen d p n) := by
    induction s using Finset.induction_on with
    | empty => simp only [filter_empty]; exact measurable_const
    | @insert l s _ ih =>
      simp only [filter_insert]
      exact Measurable.ite (affected_meas dep la c kn r τ screen d n l)
        ((measurable_of_countable (fun t : Finset ℕ => insert l t)).comp ih) ih
  exact hf _

private theorem hits_meas (d B : ℝ) (n : ℕ) :
    Measurable (fun p => hits dep la c kn r τ screen d B p n) := by
  exact Measurable.ite (Transit.gate_ms i₀ j₀ B)
    ((measurable_of_countable fun s : Finset ℕ => min (tries d) s.card).comp
      (hitSet_meas dep la c kn r τ screen d n)) measurable_const

theorem hitSet_stable {a b : H} {Q : ℕ} {p p' : U} (he : p.1 = p'.1)
    (ha : ∀ v, ¬isLinkPktCoordGe a b Q v → p.2 v = p'.2 v) (d : ℝ) (n : ℕ) :
    hitSet dep la c kn r τ screen d p n = hitSet dep la c kn r τ screen d p' n :=
  filter_congr fun l _ => affected_stable dep la c kn r τ screen (a := a) (b := b) (Q := Q) he ha d n l

private theorem hits_stable {a b : H} {Q : ℕ} {p p' : U} (he : p.1 = p'.1)
    (ha : ∀ v, ¬isLinkPktCoordGe a b Q v → p.2 v = p'.2 v) (d B : ℝ) (n : ℕ) :
    hits dep la c kn r τ screen d B p n = hits dep la c kn r τ screen d B p' n := by
  have hf := hitSet_stable dep la c kn r τ screen (a := a) (b := b) (Q := Q) he ha d n
  have hg : p ∈ Transit.gate i₀ j₀ B ↔ p' ∈ Transit.gate i₀ j₀ B := by
    simp only [Transit.gate,Set.mem_ofPred_eq,he]
  simp only [hits,hf,hg]

private theorem sum_charge {f : ℕ → U → ℕ → ℝ≥0∞} {u : ℝ}
    (hf : ∀ l, Charge dep (f l) u) (I : Finset ℕ) :
    Charge dep (fun p n => ∑ l ∈ I, f l p n) (I.card*u) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa only [card_empty,sum_empty,Nat.cast_zero,zero_mul,ENNReal.ofReal_zero] using
      (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | @insert l I h ih =>
    simp only [sum_insert h,card_insert_of_notMem h,Nat.cast_add_one,add_mul,one_mul,
      add_comm (I.card * u) u]
    exact (hf l).add ih

include hk in
theorem slotSet_rate (hr : j₀ ≠ i₀) {d : ℝ} (hd : 0 ≤ d) (B : ℝ) (pairs : ℕ) (I : Finset ℕ) :
    let leg := meanPrice dep la c kn screen d B pairs
    Charge dep (fun p n => ∑ l ∈ I, slotBill dep la c kn r τ screen d B l p n)
      (I.card * (leg+leg)) := by
  let leg := meanPrice dep la c kn screen d B pairs
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le.trans
    (span_ge dep la c kn hk hd)
  have h (l) : Charge dep (slotBill dep la c kn r τ screen d B l) (leg+leg) := by
    let x := offsetAt dep la c kn τ d l
    rw [show leg + leg = _ from meanPrice_sum dep la c kn screen d B pairs]
    have ht := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le
    have both := (legBill_rate dep la c kn screen i₀ j₀ (Ne.symm hr) true B x hw
      (ping_nonneg dep la c kn hk hd) ht pairs).add
      (legBill_rate dep la c kn screen j₀ i₀ hr false B x hw hw ht pairs)
    unfold slotBill
    by_cases hs : screen = .storms
    · simp only [ite_eq_left hs]
      refine both.add ?_
      rw [slotExposure,exposureAt,maxClockLogRateK_eq]
      exact touch_rate dep i₀ j₀ .channel (Ne.symm hr) B x hw pairs
    simp only [ite_eq_right hs]
    exact both
  exact sum_charge dep h I

include hk in
theorem lattice_rate (hr : j₀ ≠ i₀) {d : ℝ} (hd : 0 ≤ d) (B : ℝ) (pairs : ℕ) :
    let leg := meanPrice dep la c kn screen d B pairs
    Charge dep (fun p n => ∑ l ∈ range (slots d), slotBill dep la c kn r τ screen d B l p n)
      (slots d * (leg+leg)) := by
  simpa only [card_range] using slotSet_rate dep la c kn hk r τ screen hr hd B pairs (range (slots d))

end Lattice

variable (mac : Option ℝ) (trim : Option ℕ)

section Selection

theorem slotBill_ge {p : U} {d B : ℝ} {n l : ℕ}
    (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ B) (ha : affected dep la c kn r τ screen d p n l) :
    1 ≤ slotBill dep la c kn r τ screen d B l p n := by
  have hg' : baseRtt (extractHyper p.1) j₀ i₀ ≤ B := by rw [baseRtt_symm]; exact hg
  unfold slotBill
  rcases ha with h|h|⟨hs,h⟩
  · exact extendBill _ (le_add_right (legBill_ge dep la c kn screen hg h))
  · exact extendBill _ (le_add_left (legBill_ge dep la c kn screen hg' h))
  rw [ite_eq_left hs]
  exact le_add_left (show (1 : ℝ≥0∞) ≤ touchCharge dep i₀ j₀ .channel B
    (offsetAt dep la c kn τ d l) (w d) p n from (ite_eq_left ⟨hg,h⟩).ge)

private theorem hits_bill (d B : ℝ) (p : U) (n : ℕ) :
    (hits dep la c kn r τ screen d B p n : ℝ≥0∞) ≤
      ∑ l ∈ range (slots d), slotBill dep la c kn r τ screen d B l p n := by
  unfold hits
  split
  · next hg =>
    let s := (range (slots d)).filter (affected dep la c kn r τ screen d p n)
    let f := fun l => slotBill dep la c kn r τ screen d B l p n
    calc
      _ ≤ (s.card : ℝ≥0∞) := Nat.cast_le.mpr (min_le_right ..)
      _ = ∑ _ ∈ s, (1 : ℝ≥0∞) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ ∑ l ∈ s, f l := sum_le_sum fun _ hl => slotBill_ge dep la c kn r τ screen hg (mem_filter.mp hl).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => zero_le
  rw [Nat.cast_zero]
  exact zero_le

/-- Test every clear attempt in a full interval. The grouping used
to price this event never changes the witnesses returned below. -/
def privateRun (d z : ℝ) (a k : ℕ) (p : U) (n : ℕ) : Prop :=
  ∃ A : Finset ℕ, hitSet dep la c kn r τ screen d p n = A ∧ min (tries d) A.card ≤ a ∧
    scarceIn dep la c kn r n (-back) (w d) (.screen z mac) (slots d) (tries d) k A p

variable [Fintype H]

private theorem privateRun_meas (d z : ℝ) (a k n : ℕ) :
    MeasurableSet {p | privateRun dep la c kn r τ screen mac d z a k p n} := by
  simp only [privateRun,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun A =>
    (measurableSet_eq_fun (hitSet_meas dep la c kn r τ screen d n) measurable_const).inter
      ((MeasurableSet.const _).inter (scarceIn_meas dep la c kn r n (-back) (w d)
        (.screen z mac) (slots d) (tries d) k A))

include hk in
private theorem privateRun_bound {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (a k n : ℕ) {B : Set U} (hb : MeasurableSet B)
    (hp : ∀ (p p' : U) (i j : H) (Q : ℕ), p.1 = p'.1 →
      (∀ v, ¬isLinkPktCoordGe i j Q v → p.2 v = p'.2 v) → p ∈ B → p' ∈ B) :
    μ (B ∩ {p | privateRun dep la c kn r τ screen mac d z a k p n}) ≤
      μ B * ENNReal.ofReal (intervalRisk (slots d) (tries d) z a k mac trim) := by
  let F (A : Finset ℕ) := B ∩ {p | hitSet dep la c kn r τ screen d p n = A}
  let J (A : Finset ℕ) := {p | min (tries d) A.card ≤ a ∧
    scarceIn dep la c kn r n (-back) (w d) (.screen z mac) (slots d) (tries d) k A p}
  let q := intervalRisk (slots d) (tries d) z a k mac trim
  have hf (A) : MeasurableSet (F A) := hb.inter
    (measurableSet_eq_fun (hitSet_meas dep la c kn r τ screen d n) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint F) := by
    intro s t h
    exact Set.disjoint_left.mpr fun _ hs ht => h (hs.2.symm.trans ht.2)
  have hi (A) : μ (F A ∩ J A) ≤ μ (F A) * ENNReal.ofReal q := by
    by_cases ha : min (tries d) A.card ≤ a
    · refine le_trans ?_ (scarceIn_bound dep la c kn hk r n (-back) (w d) (F A) (hf A) ?_
        (span_ge dep la c kn hk hd) A ha hz mac trim)
      · exact measure_mono fun p h => ⟨h.1,h.2.2⟩
      rintro p p' i j Q he hq ⟨h,hm⟩
      exact ⟨hp p p' i j Q he hq h,(hitSet_stable dep la c kn r τ screen
        (a := i) (b := j) (Q := Q) he hq d n).symm.trans hm⟩
    simp only [J,ha,false_and,Set.ofPred_false,Set.inter_empty,measure_empty,zero_le]
  calc
    _ ≤ μ (⋃ A, F A ∩ J A) := by
      apply measure_mono
      rintro p ⟨h,A,hm,ha,hk'⟩
      exact Set.mem_iUnion.mpr ⟨A,⟨h,hm⟩,ha,hk'⟩
    _ ≤ ∑' A, μ (F A) * ENNReal.ofReal q :=
      (measure_iUnion_le _).trans (tsum_le_tsum hi)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion hdis hf]
      exact mul_le_mul_of_nonneg_right
        (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)) zero_le

end Selection

section FrameRate

/-- Compare two payments before multiplying by the actual frame
duration. Their integrals may differ on individual paths. It suffices
to compare them on every event fixed by the source and the hyperprior. -/
theorem charge_on_source {f g : U → ℕ → ℝ≥0∞} {x : ℝ}
    (hf : ∀ n, Measurable (fun p => f p n)) (hg : Charge dep g x)
    (h : ∀ n (B : Set U), MeasurableSet B →
      (∀ p p' : U, p.1 = p'.1 → (unifiedWorld dep p).source = (unifiedWorld dep p').source →
        p ∈ B → p' ∈ B) →
      (∫⁻ p in B, f p n ∂μ) ≤ ∫⁻ p in B, g p n ∂μ) : Charge dep f x := by
  refine ⟨hg.nonneg,hf,le_trans ?_ hg.bound⟩
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  let dur (n : ℕ) (p : U) := if (cap p) n < T then ENNReal.ofReal ((cap p) (n+1) - (cap p) n)
    else 0
  have hd (n) : Measurable (dur n) := by
    have hc := (unifiedWorld_measurableWorld dep).capture
    exact Measurable.ite (measurableSet_lt (hc n) measurable_const)
      ((hc (n+1)).sub (hc n)).ennreal_ofReal measurable_const
  have he {u : U → ℕ → ℝ≥0∞} (hu : ∀ n, Measurable fun p => u p n) :
      (∫⁻ p, (unifiedWorld dep p).accruedFrames (u p) T ∂μ) =
        ∑' n, ∫⁻ p, u p n * dur n p ∂μ := by
    rw [← lintegral_tsum (f := fun n p => u p n * dur n p)
      (fun n => ((hu n).mul (hd n)).aemeasurable)]
    simp only [World.accruedFrames,dur,mul_ite,mul_zero]
  dsimp only
  rw [he hf,he hg.meas]
  refine tsum_le_tsum fun n => ?_
  have hm : ((μ).withDensity (fun p => f p n)).map (dur n) ≤
      ((μ).withDensity (fun p => g p n)).map (dur n) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.map_apply (hd n) hs,Measure.map_apply (hd n) hs,
      withDensity_apply _ ((hd n) hs),withDensity_apply _ ((hd n) hs)]
    refine h n _ ((hd n) hs) ?_
    intro p p' _ hs' hp
    change dur n p' ∈ s
    unfold dur
    rw [← hs']
    exact hp
  have hi := lintegral_mono' hm (le_refl (id : ℝ≥0∞ → ℝ≥0∞))
  rw [lintegral_map measurable_id (hd n),lintegral_map measurable_id (hd n)] at hi
  simp only [id_eq] at hi
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf n) (hd n),
    lintegral_withDensity_eq_lintegral_mul _ (hg.meas n) (hd n)] at hi
  exact hi

end FrameRate

section Failures

local notation "now" p:max n:max => (rs p) ((cap p) n)
local notation "atIx" d:max j:max => offsetAt dep la c kn τ d j
local notation "fwd" => linkWork (R := R) i₀ j₀
local notation "rev" => linkWork (R := R) j₀ i₀

include hk in
private theorem host_empty (u v : H) {ping : Bool} {p : U} {d f x t : ℝ} {n : ℕ}
    (hw : 0 ≤ w d) (hc : ¬hitLeg dep la c kn screen u v ping x d f p n)
    (ha : now p n + x < (rs p) t) (hb : (rs p) t ≤ now p n + x + w d)
    (hpart : ping = true → (rs p) t ≤ now p n + x + (tp).tick ∨
        now p n + x + replyDeadlineStart d < (rs p) t)
    (hs : screen.hostsPaid = true) :
    backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) u) t = 0 := by
  refine le_antisymm (le_of_not_gt fun h => hc (.inr (.inr (.inr (.inl ⟨hs,
    touched_of_busy dep u v .host p n hw ha hb h, ?_⟩))))) (backlog_nonneg _ _)
  cases ping
  · exact .inl rfl
  right
  rcases hpart rfl with hfront|hlate
  · exact .inl (touched_of_busy dep u v .host p n
      (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le ha hfront h)
  right
  refine touched_of_busy dep u v .host p n (le_max_left 0 (w d - replyDeadlineStart d)) ?_ ?_ h
  · rwa [← add_assoc]
  rw [← add_assoc (now p n) x]
  linarith only [hb,le_max_right (0 : ℝ) (w d - replyDeadlineStart d)]

include hk in
private theorem clear_of_unhit (u v : H) (ping : Bool) {p : U} {d f f' : ℝ} {n idx : ℕ}
    (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hc : ¬hitLeg dep la c kn screen u v ping (atIx d idx) d f p n)
    (hr : ¬hitLeg dep la c kn screen v u (!ping) (atIx d idx) d f' p n)
    (hch : screen = .storms → ¬touched dep i₀ j₀ .channel (atIx d idx) (w d) p n) :
    queuesClear dep p u v (now p n + atIx d idx)
      (now p n + atIx d idx + w d) (now p n + atIx d idx + f)
      (now p n + atIx d idx + sendWidth ping d)
      (if ping then now p n + atIx d idx else now p n + atIx d idx + replyDeadlineStart d)
      screen := by
  have ht := span_ge dep la c kn hk hd
  have tick := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le
  have hw := tick.trans ht
  have hsend : 0 ≤ sendWidth ping d := by split <;> assumption
  have nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ screen.departureEnd (sendWidth ping d) a := by
    unfold ProbeScreen.departureEnd
    split <;> assumption
  have endpoint (x a : ℝ) : screen.departureEnd (x + sendWidth ping d) (x + a) =
      x + screen.departureEnd (sendWidth ping d) a := by
    unfold ProbeScreen.departureEnd
    split <;> rfl
  constructor
  · intro t ha hb hs
    rw [endpoint] at hb
    exact le_antisymm (le_of_not_gt fun h => hc
      (.inr (.inl ⟨hs,touched_of_busy dep u v .stall p n (nonneg hw) ha hb h⟩))) (backlog_nonneg _ _)
  constructor
  · intro t ha hb hs
    rw [endpoint] at hb
    exact le_antisymm (le_of_not_gt fun h => hc
      (.inr (.inr (.inl ⟨hs,touched_of_busy dep u v .fifo p n (nonneg hf) ha hb h⟩)))) (backlog_nonneg _ _)
  constructor
  · constructor
    · intro t ha hb hs
      refine host_empty dep la c kn hk screen u v hw hc ha (hb.trans (add_le_add le_rfl ?_)) ?_ hs
      · split
        · exact ht
        exact le_rfl
      intro he
      left
      simpa only [ite_eq_left he] using hb
    intro t ha hb hs
    refine host_empty dep la c kn hk screen v u hw hr ?_ hb ?_ hs
    · refine lt_of_le_of_lt ?_ ha
      split
      · exact le_rfl
      apply le_add_of_nonneg_right
      rw [replyDeadlineStart,maxClockLogRateK_eq]
      exact mul_nonneg (Real.exp_pos _).le hd
    intro he
    cases ping
    · exact .inr ha
    cases he
  constructor
  · intro t ha hb hs
    exact le_antisymm (le_of_not_gt fun h => hc
      (.inr (.inr (.inr (.inr ⟨hs,touched_of_busy dep u v .medium p n hsend ha hb h⟩))))) (backlog_nonneg _ _)
  intro t ha hb hs
  exact le_antisymm (le_of_not_gt fun h => hch hs
    (touched_of_busy dep i₀ j₀ .channel p n hw ha hb h)) (backlog_nonneg _ _)

private theorem empty_at {p : U} {s d : ℝ} {n idx : ℕ} (hw : 0 ≤ w d)
    (hc : ¬affected dep la c kn r τ screen d p n idx)
    (ha : now p n + atIx d idx < (rs p) s)
    (hb : (rs p) s ≤ now p n + atIx d idx + w d) :
    backlog (fwd p) s = 0 ∧ backlog (rev p) s = 0 := by
  exact ⟨le_antisymm (le_of_not_gt fun h => hc
      (.inl (.inl (touched_of_busy dep i₀ j₀ .outage p n hw ha hb h)))) (backlog_nonneg _ _),
    le_antisymm (le_of_not_gt fun h => hc
      (.inr (.inl (.inl (touched_of_busy dep j₀ i₀ .outage p n hw ha hb h))))) (backlog_nonneg _ _)⟩

omit pop support in
theorem aligned_admission {d t l : ℝ} (hw : 0 < w d) (hf : Fits tp d)
    (hl : searchLeft dep la c kn r (.bounded τ) t ≤ l)
    (hu : l + trialSpan ≤ searchRight dep la c kn r (.bounded τ) t) :
    ∃ j < slots d, (∀ q < tries d, j+q < slots d) ∧
      ∀ q : ℕ, q < tries d → l ≤ t + (atIx d j + q*w d) ∧
        t + (atIx d j + q*w d) + w d < l + trialSpan := by
  have hl' : t - back ≤ l := by
    cases τ <;> exact (le_max_right _ _).trans hl
  have hu' : l + trialSpan ≤ t + ahead := by
    cases τ <;> exact hu.trans (min_le_right _ _)
  rw [history_count dep la c kn τ d]
  have ha : -back ≤ l-t := by linarith only [hl']
  have hb : l-t + trialSpan ≤ -back + (back + ahead) := by linarith only [hu']
  obtain ⟨j,hj,hfit⟩ := aligned hw (hf.room.trans_le (ProbeUse.interval_ge tp (.bounded τ))) ha hb
  refine ⟨j,hj,fun q hq => ?_,fun q hq => ?_⟩
  · refine Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hw).mpr ?_))
    change ((j+q : ℕ) : ℝ)*w d ≤ back + ahead
    rw [Nat.cast_add,add_mul]
    linarith only [(hfit q hq).2,hb,hw]
  obtain ⟨h₁,h₂⟩ := hfit q hq
  unfold offsetAt
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

include hk in
/-- A failed, unmasked, quiet trial locates a physical obstruction.
The position of the trial within a particular test is immaterial. -/
theorem clear_attempt {p : U} {d cut z forward : ℝ} {n idx : ℕ}
    (hr : j₀ ≠ i₀) (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut)
    (hf : Fits tp d) (hd : dropPaid dep la c kn r d cut z p n < 1) (hfwd : forward ≤ d)
    (hclear : ¬affected dep la c kn r τ screen d p n idx)
    (hquiet : ¬noisy dep la c kn p r n (atIx d idx) (w d) (.screen z mac))
    (hfail : failed dep la c kn p r d (now p n + atIx d idx))
    (hlo : searchLeft dep la c kn r (.bounded τ) (now p n) ≤ now p n + atIx d idx)
    (hhi : now p n + atIx d idx + w d ≤ searchRight dep la c kn r (.bounded τ) (now p n)) :
    ∃ s, now p n + atIx d idx < (rs p) s ∧ (rs p) s ≤ now p n + atIx d idx + w d ∧
      routeObstacle dep r p z d forward s screen mac ∧
      backlog (fwd p) s = 0 ∧ backlog (rev p) s = 0 := by
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  have hsides := history_subset dep la c kn r τ (now p n)
  have hbound := bounded_of_quiet dep la c kn p r hquiet hfail
  have hphy := physical_of_retry dep la c kn hk r p hf hr hg hd (hsides.1.trans hlo)
    (hhi.trans hsides.2) (retry_of_bounded dep la c kn p r hbound)
  have hch : screen = .storms → ¬touched dep i₀ j₀ .channel (atIx d idx) (w d) p n :=
    fun hh h => hclear (.inr (.inr ⟨hh,h⟩))
  obtain ⟨s,ha,hb,hx⟩ := obstacle_of_attempt dep la c kn hk r p hf hfwd hphy
    (clear_of_unhit dep la c kn hk r τ screen i₀ j₀ true (idx := idx) (f' := w d) hf.nonneg
      (ping_nonneg dep la c kn hk hf.nonneg) (fun h => hclear (.inl h)) (fun h => hclear (.inr (.inl h))) hch)
    (clear_of_unhit dep la c kn hk r τ screen j₀ i₀ false (idx := idx) (f' := replyLag tp d) hf.nonneg hw.le
      (fun h => hclear (.inr (.inl h))) (fun h => hclear (.inl h)) hch)
  exact ⟨s,ha,hb,hx,empty_at dep la c kn r τ screen hw.le hclear ha hb⟩

include hk in
/-- If the RTT, drop, exposure and selected-packet charges do not
pay for a failed admission interval, k+1 disjoint attempts must still
fail with clear outage queues. Paying for MAC stalls excludes those
delays. Paying for FIFO pauses also removes their contribution to
late releases and to late arrivals after a timely release. -/
theorem remaining_others {p : U} {d cut z : ℝ} {a k n : ℕ}
    (hr : j₀ ≠ i₀) (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut)
    (hf : Fits tp d) (ha : a = hits dep la c kn r τ screen d (min d cut) p n)
    (ho : outage dep la c kn p r (.bounded τ) d n)
    (hn : ¬privateRun dep la c kn r τ screen mac d z a k p n)
    (hd : dropPaid dep la c kn r d cut z p n < 1) :
    otherFailures dep la c kn r p d cut z (k+1) n screen (.bounded τ) mac := by
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  obtain ⟨l,hl,hu,fail⟩ := ho
  obtain ⟨j,hj,hmemb,hfit⟩ := aligned_admission dep la c kn r τ hw hf hl hu
  let A := hitSet dep la c kn r τ screen d p n
  have hA : min (tries d) A.card ≤ a := by
    rw [ha,hits,ite_eq_left (show p ∈ Transit.gate i₀ j₀ (min d cut) from hg)]
  have hend : j + tries d ≤ slots d := by
    by_cases zero : tries d = 0
    · rw [zero,add_zero]; exact hj.le
    have h := hmemb (tries d - 1) (by omega)
    omega
  let qs := quietIn dep la c kn p r n (-back) (w d) (.screen z mac) (Ico j (j + tries d) \ A)
  have hcount : k < qs.card :=
    lt_of_not_ge fun h => hn ⟨A,rfl,hA,j,mem_range.mpr hj,hend,h⟩
  let atSlot (q : ℕ) := now p n + (-back + q*w d)
  have mono : StrictMono atSlot := fun _ _ h =>
    add_lt_add_right (add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) hw) _) _
  refine ⟨hr,hg,fun forward hfwd => ⟨l,qs.image atSlot,hl,hu,?_,?_,?_⟩⟩
  · rw [card_image_of_injective _ mono.injective]
    exact hcount
  · intro x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have h : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a+1 ≤ b from mono.lt_iff_lt.mp hxy)
    dsimp only [atSlot]
    linarith only [mul_le_mul_of_nonneg_right h hw.le]
  intro x hx
  obtain ⟨idx,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨hq',hquiet⟩ := mem_filter.mp hq
  obtain ⟨hidx,hfree⟩ := mem_sdiff.mp hq'
  obtain ⟨hj₀,hend'⟩ := mem_Ico.mp hidx
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hj₀
  have hq₀ : q < tries d := Nat.lt_of_add_lt_add_left hend'
  have hclear : ¬affected dep la c kn r τ screen d p n (j+q) :=
    fun h => hfree (mem_filter.mpr ⟨mem_range.mpr (hmemb q hq₀),h⟩)
  have he : -back + ↑(j+q : ℕ) * w d = atIx d j + q * w d := by
    rw [Nat.cast_add,add_mul,← add_assoc]
    rfl
  rw [he] at hquiet
  rw [show atSlot (j+q) = now p n + (atIx d j + q*w d) by unfold atSlot; rw [he]]
  obtain ⟨hlo,hhi⟩ := hfit q hq₀
  have hfail : failed dep la c kn p r d (now p n + (atIx d j + q*w d)) := by
    apply fail _ hlo
    change now p n + (atIx d j + q*w d) + ((tp).tick + (roundTrip tp d + (tp).tick)) < _ at hhi
    simpa only [add_assoc] using hhi
  refine ⟨hlo,hhi,?_⟩
  have hi : atIx d (j+q) = atIx d j + q*w d := he
  rw [← hi] at hquiet hfail hlo hhi ⊢
  exact clear_attempt dep la c kn hk r τ screen mac hr hg hf hd hfwd hclear hquiet hfail
    (hl.trans hlo) (hhi.le.trans hu)

end Failures

section Combined

variable (d B z : ℝ) (m k : ℕ) [Fintype H]
local notation "line" => exposureLineFor (tries d) z (slots d) m k mac trim
local notation "testAt" a:max => exposureTestFor (tries d) z line (slots d) k a mac trim
local notation "chance" a:max => intervalRisk (slots d) (tries d) z a (testAt a) mac trim
local notation "badAt" a:max n:max => Set.ofPred (fun p => privateRun dep la c kn r τ screen mac d z a (testAt a) p n)
local notation "countAt" p:max n:max => hits dep la c kn r τ screen d B p n

/-- At a fixed number of exposures, keep the part left over after
the private test. At unit cost the entire failure is covered. -/
def creditAt (a : ℕ) : ℝ≥0∞ :=
  if 1 ≤ (line).cost a then 1 else ENNReal.ofReal ((line).cost a - chance a)

def fixedPaid (a n : ℕ) (p : U) : ℝ≥0∞ :=
  if 1 ≤ (line).cost a then 1 else
    ENNReal.ofReal ((line).cost a - chance a) + (badAt a n).indicator 1 p

def combinedPaid (p : U) (n : ℕ) : ℝ≥0∞ :=
  fixedPaid dep la c kn r τ screen mac trim d z m k (countAt p n) n p

omit pop support [DecidableEq H] [Fintype H] in
private theorem measurable_payment (idx : U → ℕ) (hi : Measurable idx)
    (budget : ℕ → ℝ) (credit : ℕ → ℝ≥0∞) (A : ℕ → Set U) (ha : ∀ a, MeasurableSet (A a)) :
    Measurable fun p => if 1 ≤ budget (idx p) then (1 : ℝ≥0∞)
      else credit (idx p) + (A (idx p)).indicator 1 p := by
  let f (a : ℕ) (p : U) := if 1 ≤ budget a then (1 : ℝ≥0∞)
    else credit a + (A a).indicator 1 p
  have hf (a) : Measurable (f a) := by
    have h₁ : Measurable (1 : U → ℝ≥0∞) := measurable_const
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      (measurable_const.add (h₁.indicator (ha a)))
  have hm : Measurable (fun y : U × ℕ => f y.2 y.1) := measurable_from_prod_countable_left hf
  exact hm.comp (measurable_id.prodMk hi)

private theorem combined_meas (n : ℕ) :
    Measurable (fun p => combinedPaid dep la c kn r τ screen mac trim d B z m k p n) :=
  measurable_payment _ (hits_meas dep la c kn r τ screen d B n) (line).cost
    (fun a => ENNReal.ofReal ((line).cost a - chance a)) (fun a => badAt a n)
    (fun a => privateRun_meas dep la c kn r τ screen mac d z a (testAt a) n)

include hk in
private theorem fixedPaid_bound (hd : 0 ≤ d) (hz : 0 ≤ z) {a : ℕ} (ha : a ≤ tries d)
    (n : ℕ) {S : Set U} (hs : MeasurableSet S)
    (hp : ∀ (p p' : U) (i j : H) (Q : ℕ), p.1 = p'.1 →
      (∀ v, ¬isLinkPktCoordGe i j Q v → p.2 v = p'.2 v) → p ∈ S → p' ∈ S) :
    (∫⁻ p in S, fixedPaid dep la c kn r τ screen mac trim d z m k a n p ∂μ) ≤
      min 1 (ENNReal.ofReal ((line).cost a)) * μ S := by
  by_cases hw : 1 ≤ (line).cost a
  · have h : 1 ≤ ENNReal.ofReal ((line).cost a) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hw
    simp only [fixedPaid,ite_eq_left hw,min_eq_left h,setLIntegral_const,one_mul,le_refl]
  have hb := privateRun_bound dep la c kn hk r τ screen mac trim hd hz a (testAt a) n hs hp
  have hm : MeasurableSet (badAt a n) :=
    privateRun_meas dep la c kn r τ screen mac d z a (testAt a) n
  have hv : ENNReal.ofReal ((line).cost a) ≤ 1 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_of_not_ge hw)
  have hc := (exposureTest_spec (tries d) z (slots d) m k mac trim ha).2
  simp only [fixedPaid,ite_eq_right hw,min_eq_right hv]
  rw [lintegral_add_left measurable_const,setLIntegral_const,lintegral_indicator_one hm,
    Measure.restrict_apply hm,Set.inter_comm]
  refine (add_le_add le_rfl hb).trans ?_
  rw [mul_comm (μ S),← add_mul,← ENNReal.ofReal_add (sub_nonneg.mpr hc)
    (intervalRisk_nonneg (slots d) (tries d) z a (testAt a) mac trim),sub_add_cancel]

include hk in
/-- Partition the source event by exposure count. Every packet
selection is fixed before reading its own private innovations. -/
private theorem combined_bound (hd : 0 ≤ d) (hz : 0 ≤ z)
    (n : ℕ) (S : Set U) (hs : MeasurableSet S)
    (hp : ∀ p p' : U, p.1 = p'.1 → (unifiedWorld dep p).source = (unifiedWorld dep p').source →
      p ∈ S → p' ∈ S) :
    (∫⁻ p in S, combinedPaid dep la c kn r τ screen mac trim d B z m k p n ∂μ) ≤
      ∫⁻ p in S, min 1 (ENNReal.ofReal ((line).cost (countAt p n))) ∂μ := by
  let C (a : ℕ) := S ∩ {p | countAt p n = a}
  have hm (a) : MeasurableSet (C a) :=
    hs.inter (measurableSet_eq_fun (hits_meas dep la c kn r τ screen d B n) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint C) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (ha.2.symm.trans hb.2)
  have hu : S = ⋃ a, C a := Set.Subset.antisymm
    (fun p h => Set.mem_iUnion.mpr ⟨_,h,rfl⟩) (Set.iUnion_subset fun _ => Set.inter_subset_left)
  rw [hu,lintegral_iUnion hm hdis,lintegral_iUnion hm hdis]
  refine tsum_le_tsum fun a => ?_
  rcases (C a).eq_empty_or_nonempty with he|⟨p,hp'⟩
  · rw [he,setLIntegral_empty,setLIntegral_empty]
  have ha : a ≤ tries d := hp'.2.symm.le.trans (hits_le dep la c kn r τ screen d B p n)
  have hf : Set.EqOn (fun p => combinedPaid dep la c kn r τ screen mac trim d B z m k p n)
      (fixedPaid dep la c kn r τ screen mac trim d z m k a n) (C a) := by
    intro p h
    dsimp only [combinedPaid]
    rw [show countAt p n = a from h.2]
  have hw : Set.EqOn (fun p => min 1 (ENNReal.ofReal ((line).cost (countAt p n))))
      (fun _ => min 1 (ENNReal.ofReal ((line).cost a))) (C a) := by
    intro p h
    dsimp only
    rw [show countAt p n = a from h.2]
  rw [setLIntegral_congr_fun (hm a) hf,setLIntegral_congr_fun (hm a) hw,setLIntegral_const]
  refine fixedPaid_bound dep la c kn hk r τ screen mac trim d z m k hd hz ha n (hm a) ?_
  rintro ⟨θ,ω⟩ ⟨θ',ω'⟩ i j Q he hq ⟨hs',hc⟩
  refine ⟨hp _ _ he ?_ hs', (hits_stable dep la c kn r τ screen (a := i) (b := j) (Q := Q)
    he hq d B n).symm.trans hc⟩
  change θ = θ' at he
  subst θ'
  exact (unifiedWorld_eq_off_pktGe dep θ i j Q hq).2.1

include hk in
/-- Full-prior cost of the joint test. The price per exposed slot
multiplies the expected *count*, without any independence assumption
between link directions, overlapping windows or shifted clocks. -/
theorem combinedPaid_rate (hr : j₀ ≠ i₀) (hd : 0 ≤ d) (hz : 0 ≤ z) (pairs : ℕ) :
    let leg := meanPrice dep la c kn screen d B pairs
    Charge dep (combinedPaid dep la c kn r τ screen mac trim d B z m k) (combinedShare (slots d) leg line) := by
  have hb : 0 ≤ (line).base := by
    dsimp only [exposureLineFor]
    apply le_max_of_le_left
    split
    · exact risk_nonneg z (slots d) m k mac
    · exact le_rfl
  have hs : 0 ≤ (line).slope := coverSlope_nonneg _ _ _
  have hc : Charge dep (fun _ _ => 1) 1 := by
    simpa only [ENNReal.ofReal_one] using (Charge.const (dep := dep) zero_le_one)
  have ht := lattice_rate dep la c kn hk r τ screen hr hd B pairs
  refine charge_on_source dep (combined_meas dep la c kn r τ screen mac trim d B z m k)
    (hc.min ((Charge.const hb).add (ht.scale hs))) ?_
  intro n S hm hp
  refine (combined_bound dep la c kn hk r τ screen mac trim d B z m k hd hz n S hm hp).trans
    (lintegral_mono fun p => min_le_min le_rfl ?_)
  change ENNReal.ofReal ((line).base + (line).slope * (countAt p n : ℝ)) ≤ _
  rw [ENNReal.ofReal_add hb (mul_nonneg hs (Nat.cast_nonneg _)),ENNReal.ofReal_mul hs,
    ENNReal.ofReal_natCast]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hits_bill dep la c kn r τ screen d B p n) zero_le)

end Combined

section Rate

/-- Discount the remaining physical obstruction by the unused part
of the row price. Both the test and the discount depend on the
queue paths, independently of any choice by the receiver. -/
def residualFor (d cut z : ℝ) (m k : ℕ) (p : U) (n : ℕ) (failure : ℕ → Prop) : ℝ≥0∞ :=
  let a := hits dep la c kn r τ screen d (min d cut) p n
  let threshold := exposureTestFor (tries d) z (exposureLineFor (tries d) z (slots d) m k mac trim) (slots d) k a mac trim
  if failure (threshold+1) then 1 - creditAt dep la c kn τ mac trim d z m k a else 0

def residual (d cut z : ℝ) (m k : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  residualFor dep la c kn r τ screen mac trim d cut z m k p n fun count =>
    otherFailures dep la c kn r p d cut z count n screen (.bounded τ) mac

/-- Compare the raised test with the fixed test on the same history
and interval width. No event measurability is needed. -/
theorem residual_le (d cut z : ℝ) (m k : ℕ) (p : U) (n : ℕ) :
    residual dep la c kn r τ screen mac trim d cut z m k p n ≤
      if otherFailures dep la c kn r p d cut z (k+1) n screen (.bounded τ) mac then 1 else 0 := by
  have ht := (exposureTest_spec (tries d) z (slots d) m k mac trim (hits_le dep la c kn r τ screen d (min d cut) p n)).1
  unfold residual residualFor
  dsimp only
  split
  · next h =>
    have hh : otherFailures dep la c kn r p d cut z (k+1) n screen (.bounded τ) mac := by
      refine ⟨h.1,h.2.1,fun f hf => ?_⟩
      obtain ⟨l,o,hl,hu,hc,hobs⟩ := h.2.2 f hf
      exact ⟨l,o,hl,hu,(Nat.succ_le_succ ht).trans hc,hobs⟩
    rw [ite_eq_left hh]
    exact tsub_le_self
  exact zero_le

include hk in
private theorem remaining_split {d cut z : ℝ} (m k : ℕ) (p : U) (n : ℕ)
    (hr : j₀ ≠ i₀) (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut)
    (hf : Fits tp d) (ho : outage dep la c kn p r (.bounded τ) d n)
    (hd : dropPaid dep la c kn r d cut z p n < 1) :
    1 ≤ combinedPaid dep la c kn r τ screen mac trim d (min d cut) z m k p n +
      residual dep la c kn r τ screen mac trim d cut z m k p n := by
  let a := hits dep la c kn r τ screen d (min d cut) p n
  let l := exposureLineFor (tries d) z (slots d) m k mac trim
  let t := exposureTestFor (tries d) z l (slots d) k a mac trim
  by_cases hw : 1 ≤ l.cost a
  · rw [combinedPaid,fixedPaid,ite_eq_left hw]
    exact le_add_right le_rfl
  let A := {q | privateRun dep la c kn r τ screen mac d z a t q n}
  by_cases hn : p ∈ A
  · rw [combinedPaid,fixedPaid,ite_eq_right hw,Set.indicator_of_mem hn]
    exact le_add_right (le_add_left le_rfl)
  have hh := remaining_others dep la c kn hk r τ screen mac (k := t) (z := z) hr hg hf rfl ho hn hd
  rw [combinedPaid,fixedPaid,ite_eq_right hw,Set.indicator_of_notMem hn,add_zero]
  dsimp only [residual,residualFor]
  rw [ite_eq_left hh,creditAt,ite_eq_right hw]
  exact le_add_tsub

/-- Combine the propagation and ordinary-drop allowances with the
joint payment for outage exposure and private packet draws. -/
def exposedPaid (d cut z : ℝ) (m k : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if j₀ = i₀ then 0 else
    (baseTail dep r d p 0 - baseTail dep r cut p 0 + dropPaid dep la c kn r d cut z p n) +
    combinedPaid dep la c kn r τ screen mac trim d (min d cut) z m k p n

def exposureAllowance (d cut z β : ℝ) (m k pairs : ℕ) : ℝ :=
  let B := min d cut
  let leg := meanPrice dep la c kn screen d B pairs
  if j₀ = i₀ then 0 else
    (pathBand Real.pi d cut pairs + dropShare cfg tp r Real.pi d cut z β) +
    combinedShare (slots d) leg (exposureLineFor (tries d) z (slots d) m k mac trim)

include hk in
theorem exposedPaid_rate [Fintype H] {d z β : ℝ} (hd : 0 < d) (cut : ℝ)
    (hz : 0 ≤ z) (hβ : 0 ≤ β) (m k pairs : ℕ) :
    Charge dep (exposedPaid dep la c kn r τ screen mac trim d cut z m k)
      (exposureAllowance dep la c kn r τ screen mac trim d cut z β m k pairs) := by
  unfold exposedPaid exposureAllowance
  by_cases hr : j₀ = i₀
  · simp only [ite_eq_left hr]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  simp only [ite_eq_right hr]
  exact ((band_rate dep r hr hd cut pairs).add (dropPaid_rate dep la c kn hk r hd.le cut z hβ)).add
    (combinedPaid_rate dep la c kn hk r τ screen mac trim d (min d cut) z m k hr hd.le hz pairs)

include hk in
private theorem exposure_split {d : ℝ} (cut z : ℝ) (m k : ℕ) (hf : Fits tp d) (p : U) (n : ℕ) :
    (if covered dep r cut p then 0 else admissionOutage dep la c kn r d p n (.bounded τ)) ≤
      exposedPaid dep la c kn r τ screen mac trim d cut z m k p n +
      residual dep la c kn r τ screen mac trim d cut z m k p n := by
  split
  · exact zero_le
  next hc =>
    unfold admissionOutage
    split
    · next h =>
      have hs : baseRtt (extractHyper p.1) i₀ j₀ ≤ cut := le_of_not_gt fun he => hc ⟨h.1,he⟩
      rw [exposedPaid,ite_eq_right h.1]
      by_cases hd : d < baseRtt (extractHyper p.1) i₀ j₀
      · rw [baseTail,baseTail,ite_eq_left hd,ite_eq_right hs.not_gt,tsub_zero]
        exact le_add_right (le_add_right (le_add_right le_rfl))
      by_cases hv : 1 ≤ dropPaid dep la c kn r d cut z p n
      · exact le_add_right (le_add_right (le_add_left hv))
      rw [add_assoc]
      exact le_add_left (remaining_split dep la c kn hk r τ screen mac trim m k p n h.1
        (le_min (le_of_not_gt hd) hs) hf h.2 (lt_of_not_ge hv))
    exact zero_le

variable (budgets : Fin R → ProbeHistory) (τs δ cut z β : Fin R → ℝ) (m k : Fin R → ℕ)

def otherRate :=
  frameRate dep (fun j => residual dep la c kn j (budgets j) screen none none (δ j) (cut j) (z j) (m j) (k j))

def exposureFor (pairs : ℕ) :=
  ENNReal.ofReal (speakerMean fun j =>
    exposureAllowance dep la c kn j (budgets j) screen none none (δ j) (cut j) (z j) (β j) (m j) (k j) pairs) +
    otherRate dep la c kn screen budgets δ cut z m k

include hk in
/-- Full-prior reduction of the stale-admission term. The number
of remaining obstructions required depends on actual queue exposure.
The receiver has no access to these paths or packet draws. -/
theorem admissionOutage_le_for [Fintype H] (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j) (pairs : ℕ) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n (.bounded (budgets j))) ≤
      exposureFor dep la c kn screen budgets δ cut z β m k pairs := by
  have hb := Charge.mean hR fun j =>
    exposedPaid_rate dep la c kn hk j (budgets j) screen none none (hd j) (cut j) (hz j) (hβ j) (m j) (k j) pairs
  refine Charge.split_rate (g := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, residual dep la c kn j (budgets j) screen none none (δ j) (cut j) (z j) (m j) (k j) p n)
    (y := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if covered dep j (cut j) p then 0 else
        admissionOutage dep la c kn j (δ j) p n (.bounded (budgets j))) hb ?_
  intro p n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    exposure_split dep la c kn hk j (budgets j) screen none none (cut j) (z j) (m j) (k j) (hf j) p n) zero_le

/-- Keep the same count and the same unused credit as in the
storm calculation. Only the physical witness changes. -/
def varyingResidual (d cut z : ℝ) (m k : ℕ) (b : InterfaceBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  residualFor dep la c kn r τ .storms mac trim d cut z m k p n fun count =>
    varyingFailures dep la c kn r p d cut z b count n (.bounded τ) mac

private theorem residual_le_fixed_add {d z : ℝ} (cut : ℝ) (m k : ℕ) (b : InterfaceBudget d)
    (hz : 0 ≤ z) (p : U) (n : ℕ) :
    residual dep la c kn r τ .storms mac trim d cut z m k p n ≤
      fixedPaidAt dep r cut b p n + varyingResidual dep la c kn r τ mac trim d cut z m k b p n := by
  unfold residual varyingResidual residualFor
  dsimp only
  split
  next h =>
    rcases fixed_or_varying dep la c kn r p b hz h with hpaid|hv
    · exact le_add_right ((tsub_le_self ..).trans hpaid)
    rw [ite_eq_left hv]
    exact le_add_left le_rfl
  exact zero_le

/-- All charges for the history through the shared channel, plus a
static payment and a test on the time-varying paths. Each route may
choose its own propagation gate, interface reserve and moment order. -/
def interfaceShare (pairs : ℕ) (b : ∀ j, InterfaceBudget (δ j)) :=
  ENNReal.ofReal (speakerMean fun j =>
    exposureAllowance dep la c kn j (budgets j) .storms none none (δ j) (cut j) (z j) (β j) (m j) (k j) pairs) +
    (ENNReal.ofReal (speakerMean fun j => fixedAllowance dep j (cut j) (b j) pairs) +
      frameRate dep (fun j =>
        varyingResidual dep la c kn j (budgets j) none none (δ j) (cut j) (z j) (m j) (k j) (b j)))

/-- A single full-prior payment covers every header affected by the
fixed delay. The varying part keeps the original queue discount. -/
theorem storms_le_interface (hR : 0 < R) (hz : ∀ j, 0 ≤ z j)
    (pairs : ℕ) (b : ∀ j, InterfaceBudget (δ j)) :
    exposureFor dep la c kn .storms budgets δ cut z β m k pairs ≤
      interfaceShare dep la c kn budgets δ cut z β m k pairs b := by
  have hb := Charge.mean hR fun j => fixedPaidAt_rate dep j (cut j) (b j) pairs
  refine add_le_add le_rfl (Charge.split_rate (g := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, varyingResidual dep la c kn j (budgets j) none none (δ j) (cut j) (z j) (m j) (k j) (b j) p n)
    (y := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, residual dep la c kn j (budgets j) .storms none none (δ j) (cut j) (z j) (m j) (k j) p n) hb ?_)
  intro p n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    residual_le_fixed_add dep la c kn j (budgets j) none none (cut j) (m j) (k j) (b j) (hz j) p n) zero_le

/-- Compare complete allowances. Each choice of queues changes the
remaining event and the number of attempts available for selection. -/
def historyShare (pairs : ℕ) :=
  min (exposureFor dep la c kn .outage budgets δ cut z β m k pairs)
    (min (exposureFor dep la c kn .mac budgets δ cut z β m k pairs)
      (min (exposureFor dep la c kn .fifo budgets δ cut z β m k pairs)
        (min (exposureFor dep la c kn .hosts budgets δ cut z β m k pairs)
          (exposureFor dep la c kn .storms budgets δ cut z β m k pairs))))

include hk in
private theorem admissionOutage_le_history [Fintype H] (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j) (pairs : ℕ) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n (.bounded (budgets j))) ≤
      historyShare dep la c kn budgets δ cut z β m k pairs :=
  le_min (admissionOutage_le_for dep la c kn hk .outage budgets δ cut z β m k hR hf hd hz hβ pairs)
    (le_min (admissionOutage_le_for dep la c kn hk .mac budgets δ cut z β m k hR hf hd hz hβ pairs)
      (le_min (admissionOutage_le_for dep la c kn hk .fifo budgets δ cut z β m k hR hf hd hz hβ pairs)
        (le_min (admissionOutage_le_for dep la c kn hk .hosts budgets δ cut z β m k hR hf hd hz hβ pairs)
          (admissionOutage_le_for dep la c kn hk .storms budgets δ cut z β m k hR hf hd hz hβ pairs))))

/-- Moving the grid can change which opportunities are clear. Keep
each price paired with the residual for its own grid, retaining the
previous guarantee for every deployment and every choice of weights. -/
def exposureShare (pairs : ℕ) :=
  min (historyShare dep la c kn (fun j => .handover (τs j)) δ cut z β m k pairs)
    (historyShare dep la c kn (fun _ => .admission) δ cut z β m k pairs)

/-- Substitute the interface payment and the time-varying failure
test into the admission term used by the receiver and betweenLoss. -/
theorem exposureShare_le_interface (hR : 0 < R) (hz : ∀ j, 0 ≤ z j)
    (pairs : ℕ) (b : ∀ j, InterfaceBudget (δ j)) :
    exposureShare dep la c kn τs δ cut z β m k pairs ≤
      interfaceShare dep la c kn (fun j => .handover (τs j)) δ cut z β m k pairs b := by
  refine (min_le_left ..).trans ?_
  refine (min_le_right ..).trans ((min_le_right ..).trans ?_)
  refine (min_le_right ..).trans ((min_le_right ..).trans ?_)
  exact storms_le_interface dep la c kn _ δ cut z β m k hR hz pairs b

include hk in
theorem admissionOutage_le_exposure [Fintype H] (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j) (pairs : ℕ) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n (.handover (τs j))) ≤
      exposureShare dep la c kn τs δ cut z β m k pairs := by
  refine le_min (admissionOutage_le_history dep la c kn hk (fun j => .handover (τs j))
    δ cut z β m k hR hf hd hz hβ pairs) ?_
  refine le_trans ?_ (admissionOutage_le_history dep la c kn hk (fun _ => .admission)
    δ cut z β m k hR hf hd hz hβ pairs)
  refine frameRate_mono dep fun j p n => ?_
  split
  · exact zero_le
  exact handoverOutage_le dep la c kn j (δ j) (τs j) p n

include hk in
/-- Comparison with fixed-size selection on the same network.
The right side pays the link and private allowances separately and
charges the full indicator for the old k+1 obstruction test. -/
theorem exposureShare_le_separate (hd : ∀ j, 0 ≤ δ j) (hm : ∀ j, m j ≤ attempts tp (δ j))
    (pairs : ℕ) :
    exposureShare dep la c kn τs δ cut z β m k pairs ≤
      ENNReal.ofReal (speakerMean fun j =>
        let d := δ j
        let B := min d (cut j)
        let count := admissionSlots tp d
        if dep.host j = dep.sender then 0 else
          (pathBand Real.pi d (cut j) pairs + dropShare cfg tp j Real.pi d (cut j) (z j) (β j)) +
          (blockedShare cfg tp d (routeOutageLoad Real.pi B pairs)
            (routeOutageStarts Real.pi B pairs) count (m j) + selectedRisk count (z j) (m j) (k j))) +
      frameRate dep (fun j p n =>
        if otherFailures dep la c kn j p (δ j) (cut j) (z j) (k j + 1) n then 1 else 0) := by
  refine (min_le_right ..).trans ((min_le_left ..).trans ?_)
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_)
    (frameRate_mono dep fun j => residual_le dep la c kn j .admission .outage none none (δ j) (cut j) (z j) (m j) (k j))
  unfold speakerMean
  rw [foldl_sum_finRange,foldl_sum_finRange]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg R)
  dsimp only [exposureAllowance,meanPrice,ProbeScreen.stalls,legExposure,Bool.false_eq_true,ite_false]
  split
  · exact le_rfl
  next hr =>
    let B := min (δ j) (cut j)
    have hh := (lattice_rate dep la c kn hk j .admission .outage hr (hd j) B pairs).nonneg
    have hu : (0 : ℝ) < admissionSlots tp (δ j) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hb := nonneg_of_mul_nonneg_right hh hu
    exact add_le_add le_rfl (combinedShare_le tp (δ j) (z j) (admissionSlots tp (δ j))
      (m j) (k j) none none cfg _ _ (hm j)
      (by rw [← two_mul] at hb; exact nonneg_of_mul_nonneg_right hb zero_lt_two))

section Beacons

/-- Charge the propagation band once, before assessing queue exposure
and drop risk. These are the routes that the original transit estimate
keeps but the new, shorter deadline rules out. -/
def earlyPaid (cut gate : ℝ) (p : U) (_ : ℕ) : ℝ≥0∞ :=
  if j₀ = i₀ then 0 else baseTail dep r gate p 0 - baseTail dep r cut p 0

def earlyAllowance (cut gate : ℝ) (pairs : ℕ) : ℝ :=
  if j₀ = i₀ then 0 else pathBand Real.pi gate cut pairs

theorem earlyPaid_rate (cut : ℝ) {g : ℝ} (hg : 0 < g) (pairs : ℕ) :
    Charge dep (earlyPaid dep r cut g) (earlyAllowance dep r cut g pairs) := by
  unfold earlyPaid earlyAllowance
  by_cases hr : j₀ = i₀
  · simp only [ite_eq_left hr]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  simp only [ite_eq_right hr]
  exact band_rate dep r hr hg cut pairs

theorem earlier_cut (d cut g : ℝ) (p : U) (n : ℕ) :
    (if covered dep r cut p then 0 else admissionOutage dep la c kn r d p n (.bounded τ)) ≤
      earlyPaid dep r cut g p n +
      (if covered dep r (min cut g) p then 0 else
        admissionOutage dep la c kn r d p n (.bounded τ)) := by
  split
  · exact zero_le
  next old =>
    split
    next new =>
      have h : ¬cut < baseRtt (extractHyper p.1) i₀ j₀ := fun h => old ⟨new.1,h⟩
      have hg := (min_lt_iff.mp new.2).resolve_left h
      rw [earlyPaid,ite_eq_right new.1,baseTail,baseTail,ite_eq_left hg,ite_eq_right h,
        tsub_zero,add_zero]
      unfold admissionOutage
      split
      · exact le_rfl
      exact zero_le
    exact le_add_left le_rfl

/-- The queue count, selection threshold and unused credit are the
ones computed on the shorter routes. Only the delay witness changes. -/
def jitterResidual (d cut z : ℝ) (m k : ℕ) (b : BeaconBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  residualFor dep la c kn r τ .storms b.retry.floor b.trim d cut z m k p n fun count =>
    jitterFailures dep la c kn r p d cut z b count n (.bounded τ)

/-- The varying-delay term can matter only if there really was a
failed interval in the header history. A slow instant on a history
with a successful probe in every window costs nothing here. -/
def unpaidJitter (d cut z : ℝ) (m k : ℕ) (b : BeaconBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  min (admissionOutage dep la c kn r d p n (.bounded τ))
    (jitterResidual dep la c kn r τ d cut z m k b p n)

/-- Keep a common physical test across choices of interval grouping.
It asks for the original number of obstructions and drops the discount
for prepaid queue hits. Its value is independent of m and b.trim. -/
def commonJitter (d cut z : ℝ) (k : ℕ) (b : BeaconBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if jitterFailures dep la c kn r p d cut z b (k+1) n (.bounded τ) then
    admissionOutage dep la c kn r d p n (.bounded τ) else 0

theorem unpaidJitter_le (d cut z : ℝ) (m k : ℕ) (b : BeaconBudget d) (p : U) (n : ℕ) :
    unpaidJitter dep la c kn r τ d cut z m k b p n ≤
      commonJitter dep la c kn r τ d cut z k b p n := by
  have ht := (exposureTest_spec (tries d) z (slots d) m k b.retry.floor b.trim
    (hits_le dep la c kn r τ .storms d (min d cut) p n)).1
  unfold unpaidJitter commonJitter
  split
  · exact min_le_left ..
  next hn =>
    refine (min_le_right ..).trans ?_
    unfold jitterResidual residualFor
    dsimp only
    split
    · next h =>
      exfalso
      refine hn ⟨h.1,h.2.1,h.2.2.1,fun u hu => ?_⟩
      obtain ⟨l,o,hl,hr,hc,ho⟩ := h.2.2.2 u hu
      exact ⟨l,o,hl,hr,(Nat.succ_le_succ ht).trans hc,ho⟩
    exact le_rfl

include hk in
private theorem varying_le_beacon_add {d : ℝ} (cut z : ℝ) (m k : ℕ) (b : BeaconBudget d)
    (hd : 0 ≤ d) (p : U) (n : ℕ) :
    varyingResidual dep la c kn r τ b.retry.floor b.trim d cut z m k b.toInterfaceBudget p n ≤
      (beaconPaid dep la c kn r (min b.gate (min d cut)) d b.allowance p n +
        failurePaid dep la c kn r (min b.gate (min d cut)) d b.retry.ceiling p n) +
      jitterResidual dep la c kn r τ d cut z m k b p n := by
  unfold varyingResidual jitterResidual residualFor
  dsimp only
  split
  next h =>
    rcases beacon_or_jitter dep la c kn r hk p b hd (history_subset dep la c kn r τ) h with hp|hj
    · exact le_add_right ((tsub_le_self ..).trans hp)
    rw [ite_eq_left hj]
    exact le_add_left le_rfl
  exact zero_le

/-- Use the same cutoff for drops, queue hits, fixed interfaces
and beacon waits. The private packet bound still includes the
baseline allowance for a window with zero queue hits. -/
def beaconWindowPaid (d cut z : ℝ) (m k : ℕ) (b : BeaconBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let q := min cut b.gate
  earlyPaid dep r cut b.gate p n + exposedPaid dep la c kn r τ .storms b.retry.floor b.trim d q z m k p n +
    fixedPaidAt dep r q b.toInterfaceBudget p n +
    (beaconPaid dep la c kn r (min b.gate (min d q)) d b.allowance p n +
      failurePaid dep la c kn r (min b.gate (min d q)) d b.retry.ceiling p n)

def beaconWindowAllowance (d cut z β : ℝ) (m k pairs : ℕ) (b : BeaconBudget d) : ℝ :=
  let q := min cut b.gate
  earlyAllowance dep r cut b.gate pairs +
    exposureAllowance dep la c kn r τ .storms b.retry.floor b.trim d q z β m k pairs +
    fixedAllowance dep r q b.toInterfaceBudget pairs +
    (beaconAllowance dep la c kn r (min b.gate (min d q)) d b.allowance +
      failureAllowance dep la c kn r (min b.gate (min d q)) d b.retry.ceiling)

omit support in
/-- The remote charges including any logit ceiling. In particular,
the two internal propagation bands vanish at the earlier cutoff. -/
theorem beaconWindowAllowance_eq (hr : j₀ ≠ i₀) (d cut z β : ℝ) (m k pairs : ℕ)
    (b : BeaconBudget d) :
    beaconWindowAllowance dep la c kn r τ d cut z β m k pairs b =
      let q := min cut b.gate
      pathBand Real.pi b.gate cut pairs +
        dropShare cfg tp r Real.pi d q z β +
        combinedShare (slots d) (meanPrice dep la c kn .storms d q pairs)
          (exposureLineFor (tries d) z (slots d) m k b.retry.floor b.trim) +
        interfaceRisk Real.pi q b.reserve b.order +
        beaconRisk Real.pi q (releaseWindow cfg tp d) b.allowance +
        failureRisk Real.pi q (releaseWindow cfg tp d) b.retry.ceiling := by
  have ht : b.reserve + b.reserve ≤ d - b.gate := sub_nonneg.mp b.fit
  have hd : min cut b.gate ≤ d := (min_le_right ..).trans
    (sub_nonneg.mp ((add_nonneg b.pos.le b.pos.le).trans ht))
  have hg : min cut b.gate ≤ b.gate := min_le_right ..
  have empty (t : ℝ) (h : min cut b.gate ≤ t) : pathBand Real.pi t (min cut b.gate) pairs = 0 := by
    rw [pathBand,ite_eq_right (show ¬ AlgScalar.lt t (min cut b.gate) = true from
      Bool.eq_false_iff.mp (decide_eq_false h.not_gt))]
    rfl
  simp only [beaconWindowAllowance,earlyAllowance,exposureAllowance,fixedAllowance,
    beaconAllowance,failureAllowance,ite_eq_right hr,min_eq_right hd,min_eq_right hg,empty _ hd,empty _ hg,
    zero_add,add_assoc]

include hk in
/-- The explicit allowance for a receiver never increases with grouped
intervals. The remaining failure event uses the corresponding raised test. -/
theorem beaconWindowAllowance_le_untrimmed (d cut z β : ℝ) (m k pairs : ℕ)
    (b : BeaconBudget d) (hd : 0 ≤ d) (hm : m ≤ tries d) :
    beaconWindowAllowance dep la c kn r τ d cut z β m k pairs b ≤
      beaconWindowAllowance dep la c kn r τ d cut z β m k pairs { b with trim := none } := by
  by_cases hr : j₀ = i₀
  · simp only [beaconWindowAllowance,earlyAllowance,exposureAllowance,fixedAllowance,
      beaconAllowance,failureAllowance,ite_eq_left hr,le_refl]
  rw [beaconWindowAllowance_eq dep la c kn r τ hr,beaconWindowAllowance_eq dep la c kn r τ hr]
  have hh := (lattice_rate dep la c kn hk r τ .storms hr hd (min cut b.gate) pairs).nonneg
  have hu : (0 : ℝ) < slots d := Nat.cast_pos.mpr
    (by rw [history_count dep la c kn τ d]; exact Nat.succ_pos _)
  have hb := nonneg_of_mul_nonneg_right hh hu
  rw [← two_mul] at hb
  have hl := nonneg_of_mul_nonneg_right hb zero_lt_two
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (combinedShare_le_untrimmed (tries d) z (slots d) m k b.retry.floor b.trim _ hm hl))
    le_rfl) le_rfl) le_rfl

include hk in
theorem beaconWindowPaid_rate [Fintype H] {d z β : ℝ} (hd : 0 < d) (cut : ℝ)
    (hz : 0 ≤ z) (hβ : 0 ≤ β) (m k pairs : ℕ) (b : BeaconBudget d) :
    Charge dep (beaconWindowPaid dep la c kn r τ d cut z m k b)
      (beaconWindowAllowance dep la c kn r τ d cut z β m k pairs b) :=
  let q := min cut b.gate
  (((earlyPaid_rate dep r cut b.positive pairs).add
    (exposedPaid_rate dep la c kn hk r τ .storms b.retry.floor b.trim hd q hz hβ m k pairs)).add
    (fixedPaidAt_rate dep r q b.toInterfaceBudget pairs)).add
    ((beaconPaid_rate dep la c kn hk r (min b.gate (min d q)) hd.le b.allowance).add
      (failurePaid_rate dep la c kn hk r (min b.gate (min d q)) hd.le b.retry.ceiling))

include hk in
theorem beacon_window_split {d z : ℝ} (cut : ℝ) (m k : ℕ) (b : BeaconBudget d)
    (hf : Fits tp d) (hd : 0 ≤ d) (hz : 0 ≤ z) (p : U) (n : ℕ) :
    (if covered dep r cut p then 0 else admissionOutage dep la c kn r d p n (.bounded τ)) ≤
      beaconWindowPaid dep la c kn r τ d cut z m k b p n +
      unpaidJitter dep la c kn r τ d (min cut b.gate) z m k b p n := by
  rw [unpaidJitter,← min_add_add_left]
  refine le_min ?_ ?_
  · split
    · exact zero_le
    exact le_add_left le_rfl
  let q := min cut b.gate
  unfold beaconWindowPaid
  dsimp only
  rw [add_assoc,add_assoc,add_assoc]
  refine (earlier_cut dep la c kn r τ d cut b.gate p n).trans (add_le_add le_rfl ?_)
  refine (exposure_split dep la c kn hk r τ .storms b.retry.floor b.trim q z m k hf p n).trans (add_le_add le_rfl ?_)
  exact (residual_le_fixed_add dep la c kn r τ b.retry.floor b.trim q m k b.toInterfaceBudget hz p n).trans
    (add_le_add le_rfl (varying_le_beacon_add dep la c kn hk r τ q z m k b hd p n))

def beaconShare (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :=
  ENNReal.ofReal (speakerMean fun j =>
    beaconWindowAllowance dep la c kn j (.handover (τs j)) (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
    frameRate dep (fun j => unpaidJitter dep la c kn j (.handover (τs j)) (δ j)
      (min (cut j) (b j).gate) (z j) (m j) (k j) (b j))

/-- The same full-prior test for every method of counting the
overlapping windows. Changing the selection m or grouping affects
only the explicit price. -/
theorem beaconShare_le_common (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    beaconShare dep la c kn τs δ cut z β m k pairs b ≤
      ENNReal.ofReal (speakerMean fun j => beaconWindowAllowance dep la c kn j (.handover (τs j))
        (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
      frameRate dep (fun j => commonJitter dep la c kn j (.handover (τs j)) (δ j)
        (min (cut j) (b j).gate) (z j) (k j) {b j with trim := none}) :=
  add_le_add le_rfl (frameRate_mono dep fun j =>
    unpaidJitter_le dep la c kn j (.handover (τs j)) _ _ _ (m j) (k j) (b j))

include hk in
/-- Bound stale admission for every header over the full network
prior. The delay event left over excludes beacon waits and fixed
interface times. It retains dynamic propagation and MAC retries. -/
theorem admissionOutage_le_beacons [Fintype H] (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j)
    (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n (.handover (τs j))) ≤
      beaconShare dep la c kn τs δ cut z β m k pairs b := by
  have hb := Charge.mean hR fun j =>
    beaconWindowPaid_rate dep la c kn hk j (.handover (τs j)) (hd j) (cut j) (hz j) (hβ j)
      (m j) (k j) pairs (b j)
  refine Charge.split_rate (g := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, unpaidJitter dep la c kn j (.handover (τs j)) (δ j) (min (cut j) (b j).gate)
        (z j) (m j) (k j) (b j) p n)
    (y := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if covered dep j (cut j) p then 0 else
        admissionOutage dep la c kn j (δ j) p n (.handover (τs j))) hb ?_
  intro p n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    beacon_window_split dep la c kn hk j (.handover (τs j)) (cut j) (m j) (k j) (b j)
      (hf j) (hd j).le (hz j) p n) zero_le

end Beacons

end Rate

end Unisono.Solutions.Tight.Bellman.ProbeGrid
