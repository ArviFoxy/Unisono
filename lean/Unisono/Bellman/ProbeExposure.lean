-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeOutage
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Probe slots exposed to either link outage

Align one lattice of possible attempts to each capture. Account for a
slot touched by a link outage only once, across all failed quarters in
the history. On each remaining quarter select a prescribed number of
slots without reading the packet marks, then apply the private tail to
that selection. The receiver itself never sees these masks.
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
local notation "X" => linkWork (R := R) i j
local notation "gate" B:max => Transit.gate (R := R) i j B

/-- The queue may already be busy at the start. Its work can also
increase at any instant of the attempted exchange, including its end. -/
def touched (x w : ℝ) (p : U) (n : ℕ) : Prop :=
  let a := moved dep x p n
  0 < backlog (X p) a ∨ X p a < X p (a+E*w)

omit [DecidableEq H] in
private theorem work_meas {Ω : Type} [MeasurableSpace Ω] {p : Ω → U} {s : Ω → Time}
    (hp : Measurable p) (ht : Measurable s) : Measurable fun z => X (p z) (s z) := by
  have hw := workMeasurable_outage (R := R) i j
  have he : (fun z => X (p z) (s z)) =
      (fun q : (Time → ℝ) × ℝ => Processes.valueAfter q.1 q.2) ∘
        (fun z => (X (p z),s z)) := funext fun z => (valueAfter_eq (hw.right _ _)).symm
  rw [he]
  exact measurable_valueAfter.comp ((hw.path.comp hp).prodMk ht)

theorem touched_meas (x w : ℝ) (n : ℕ) :
    MeasurableSet {p | touched dep i j x w p n} := by
  have hm := moved_meas dep x n
  exact (measurableSet_lt measurable_const ((workMeasurable_outage i j).busy hm)).union
    (measurableSet_lt (work_meas i j measurable_id hm)
      (work_meas i j measurable_id (hm.add_const _)))

theorem touched_of_busy (p : U) (n : ℕ) {x w s : ℝ} (hw : 0 ≤ w)
    (hl : (rs p) ((cap p) n) + x < (rs p) s)
    (hu : (rs p) s ≤ (rs p) ((cap p) n) + x + w)
    (hb : 0 < backlog (X p) s) : touched dep i j x w p n := by
  have ha : moved dep x p n ≤ s :=
    ((unifiedWorld dep p).clock dep.sender).strictMono.le_iff_le.mp
      ((moved_read dep x p n).le.trans hl.le)
  have htime : s ≤ moved dep x p n + E*w := by
    rw [← moved_read dep x p n] at hu
    exact sub_le_iff_le_add'.mp (clock_duration dep p dep.sender hw (sub_le_iff_le_add'.mpr hu))
  have hm : Monotone (X p) := switchedCox_monotone ..
  by_cases h : 0 < backlog (X p) (moved dep x p n)
  · exact .inl h
  refine .inr (lt_of_not_ge fun he => ?_)
  have hs := backlog_step_le (show Tame (X p) from switchedCox_tame ..) hm ha
  have hno := (hm htime).trans he
  have hz := not_lt.mp h
  have h₀ : backlog (X p) (moved dep x p n) - (s - moved dep x p n) ≤ 0 := by
    linarith only [ha,hz]
  rw [max_eq_left h₀] at hs
  linarith only [hs,hno,hb]

private def startsNear (B w : ℝ) (p : U) (s : Time) : ℝ≥0∞ :=
  if p ∈ gate B ∧ X p (s-γ) < X p (s+γ+E*w) then 1 else 0

private theorem startsNear_meas (B w : ℝ) :
    Measurable (Function.uncurry (startsNear dep i j B w)) :=
  Measurable.ite ((measurable_fst (Transit.gate_ms i j B)).inter
    (measurableSet_lt (work_meas i j measurable_fst (measurable_snd.sub_const _))
      (work_meas i j measurable_fst ((measurable_snd.add_const _).add_const _))))
    measurable_const measurable_const

private theorem startsNear_cost (B : ℝ) {w : ℝ} (hw : 0 ≤ w) (pairs : ℕ)
    (hij : i ≠ j) (s : Time) :
    ∫⁻ p, startsNear dep i j B w p s ∂μ ≤ ENNReal.ofReal
      (routeOutageStarts Real.pi B pairs * (E*w+(γ+γ))) := by
  have hm : MeasurableSet {p | p ∈ gate B ∧ X p (s-γ) < X p (s+γ+E*w)} :=
    (Transit.gate_ms i j B).inter (measurableSet_lt (work_meas i j measurable_id measurable_const)
      (work_meas i j measurable_id measurable_const))
  have he := mul_nonneg (Real.exp_pos maxClockLogRate).le hw
  have hp := period_pos dep
  rw [show E*w+(γ+γ) = s+γ+E*w-(s-γ) by ring]
  refine le_trans ?_ ((route_jump (R := R) hij B pairs).2 (s-γ) (s+γ+E*w)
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
    (ht : touched dep i j x w p n) :
    ENNReal.ofReal (priorTime dep x p (n+1) - priorTime dep x p n) ≤
      piece (served (X p)) (startsNear dep i j B w p)
        (priorTime dep x p n) (priorTime dep x p (n+1)) := by
  let a := priorTime dep x p n
  let b := priorTime dep x p (n+1)
  let t := moved dep x p n
  have hab : a ≤ b := prior_mono dep x p (Nat.le_succ n)
  have hbt : b ≤ t := sub_le_iff_le_add.mpr
    (sub_le_iff_le_add'.mp (moved_length dep x p n).2)
  have hm : Monotone (X p) := switchedCox_monotone ..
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
  have htame : Tame (X p) := switchedCox_tame ..
  have h := drained htame hm (hab.trans hbt) he hb
  have hu := served_le htame hm hbt
  exact le_add_right (ENNReal.ofReal_le_ofReal (by
    change b-a ≤ served (X p) b - served (X p) a
    linarith only [h,hu]))

def touchCharge (B x w : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if p ∈ gate B ∧ touched dep i j x w p n then 1 else 0

private theorem touch_prefix (B x : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (p : U) (hg : p ∈ gate B) {T : Time} (hT : 0 ≤ T) :
    (unifiedWorld dep p).accruedFrames (touchCharge dep i j B x w p) T ≤
      ENNReal.ofReal (E*E) * piece (served (X p)) (startsNear dep i j B w p)
        (-(E*|x|+γ)) (T+E*|x|) := by
  let a := priorTime dep x p
  let b := -(E*|x|+γ)
  let u := T+E*|x|
  let F := served (X p)
  let G := startsNear dep i j B w p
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
  have hm : Monotone F := served_mono (show Tame (X p) from switchedCox_tame ..)
    (switchedCox_monotone ..)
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
        exact mul_le_mul_of_nonneg_left (touched_piece dep i j p n hw hg ht.2) zero_le
      rw [zero_mul]
      exact zero_le
    rw [ite_eq_right hn,add_zero]
    exact ih.trans (mul_le_mul_of_nonneg_left
      (piece_le hm G le_rfl (min_le_min (ha (Nat.le_succ n)) le_rfl)) zero_le)

/-- Price a single shifted attempt across all captures. The integration
is over the original prior. Neither the inverse clock nor the probe times
are assumed independent of the two outage processes. -/
private theorem touch_rate (hij : i ≠ j) (B x : ℝ) {w : ℝ} (hw : 0 ≤ w) (pairs : ℕ) :
    Charge dep (touchCharge dep i j B x w)
      (E*E*(routeOutageLoad Real.pi B pairs +
        routeOutageStarts Real.pi B pairs * (E*w+(γ+γ)))) := by
  let a := -(E*|x|+γ)
  let b := E*|x|
  let jmp := routeOutageStarts Real.pi B pairs * (E*w+(γ+γ))
  have he := (Real.exp_pos maxClockLogRate).le
  have hg := (period_pos dep).le
  have hab : a ≤ b := by unfold a b; linarith only [hg,mul_nonneg he (abs_nonneg x)]
  obtain ⟨hl,hi⟩ := route_inc (R := R) hij B pairs
  have hj : 0 ≤ jmp := mul_nonneg (route_jump (R := R) hij B pairs).1
    (add_nonneg (mul_nonneg he hw) (add_nonneg hg hg))
  refine ⟨mul_nonneg (mul_nonneg he he) (add_nonneg hl hj),fun n =>
    Measurable.ite ((Transit.gate_ms i j B).inter (touched_meas dep i j x w n))
      measurable_const measurable_const,?_⟩
  let servedPart T := ∫⁻ p, (gate B).indicator (fun q =>
    ENNReal.ofReal (served (X q) (T+b) - served (X q) a)) p ∂μ
  let jumpPart T := ENNReal.ofReal (jmp*T + jmp*(b-a))
  have hs : longRun servedPart ≤ ENNReal.ofReal (routeOutageLoad Real.pi B pairs) :=
    served_average (X) (fun _ => switchedCox_tame ..) (fun _ => switchedCox_monotone ..)
      (workMeasurable_outage i j) (gate B) hab hi
  have h : longRun (fun T => servedPart T + jumpPart T) ≤
      ENNReal.ofReal (routeOutageLoad Real.pi B pairs + jmp) := by
    rw [ENNReal.ofReal_add hl hj]
    exact (longRun_add_le _ _).trans
      (add_le_add hs (longRun_ofReal_linear_add_const_le jmp (jmp*(b-a))))
  rw [ENNReal.ofReal_mul (mul_nonneg he he)]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_of_nonneg_left h zero_le))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  let G := startsNear dep i j B w
  have hm := startsNear_meas dep i j B w
  have hJ : (∫⁻ p, (∫⁻ s in Set.Ioc a (T+b), G p s) ∂μ) ≤ jumpPart T := by
    rw [lintegral_lintegral_swap (f := G) hm.aemeasurable]
    refine (lintegral_mono (fun s => startsNear_cost dep i j B hw pairs hij s)).trans ?_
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
    exact touch_prefix dep i j B x hw p hp hT
  simp only [World.accruedFrames,touchCharge,hp,false_and,ite_false,zero_mul,ite_self,tsum_zero,zero_le]

end Exposure

variable (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
  (r : Fin R)
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "w" d:max => attemptSpan tp d
local notation "slots" d:max => admissionSlots tp d
local notation "tries" d:max => attempts tp d

section Lattice

/-- Index the whole admission history once. Each quarter uses a
consecutive subset, which can overlap other quarters. -/
def offsetAt (d : ℝ) (l : ℕ) : ℝ := -span tp + l * w d

def affected (d : ℝ) (p : U) (n l : ℕ) : Prop :=
  let x := offsetAt dep la c kn d l
  touched dep i₀ j₀ x (w d) p n ∨ touched dep j₀ i₀ x (w d) p n

private theorem affected_meas (d : ℝ) (n l : ℕ) :
    MeasurableSet {p | affected dep la c kn r d p n l} :=
  (touched_meas dep i₀ j₀ _ _ _).union (touched_meas dep j₀ i₀ _ _ _)

private theorem affected_stable {a b : H} {Q : ℕ} {p p' : U} (he : p.1 = p'.1)
    (ha : ∀ v, ¬isLinkPktCoordGe a b Q v → p.2 v = p'.2 v) (d : ℝ) (n l : ℕ) :
    affected dep la c kn r d p n l ↔ affected dep la c kn r d p' n l := by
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
  simp only [affected,touched,moved,hc,hs,hw]

def slotBill (d B : ℝ) (l : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let x := offsetAt dep la c kn d l
  touchCharge dep i₀ j₀ B x (w d) p n + touchCharge dep j₀ i₀ B x (w d) p n

/-- Every window with fewer than m usable attempts consumes at
least N-m+1 distinct affected slots on the common lattice. -/
def blockedPaid (d B : ℝ) (m : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (1 / ((tries d - m + 1 : ℕ) : ℝ)) *
    ∑ l ∈ range (slots d), slotBill dep la c kn r d B l p n)

private theorem sum_charge {f : ℕ → U → ℕ → ℝ≥0∞} {u : ℝ}
    (hf : ∀ l, Charge dep (f l) u) (N : ℕ) :
    Charge dep (fun p n => ∑ l ∈ range N, f l p n) (N*u) := by
  induction N with
  | zero =>
    simpa only [range_zero,sum_empty,Nat.cast_zero,zero_mul,ENNReal.ofReal_zero] using
      (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | succ N ih =>
    simp only [sum_range_succ,Nat.cast_add_one,add_mul,one_mul]
    exact ih.add (hf N)

local notation "ρ" B:max pairs:max => routeOutageLoad Real.pi B pairs
local notation "λ₀" B:max pairs:max => routeOutageStarts Real.pi B pairs

include hk in
theorem blockedPaid_rate (hr : j₀ ≠ i₀) {d : ℝ} (hd : 0 ≤ d) (B : ℝ) (m pairs : ℕ) :
    Charge dep (blockedPaid dep la c kn r d B m)
      (blockedShare cfg tp d (ρ B pairs) (λ₀ B pairs) m) := by
  let leg := slotExposure cfg tp d (ρ B pairs) (λ₀ B pairs)
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).le.trans
    (span_ge dep la c kn hk hd)
  have h (l) : Charge dep (slotBill dep la c kn r d B l) (leg+leg) := by
    let x := offsetAt dep la c kn d l
    have he : leg = E*E*(ρ B pairs + λ₀ B pairs * (E*w d+(γ+γ))) := by
      unfold leg
      rw [slotExposure,maxClockLogRateK_eq]
      rfl
    rw [he]
    exact (touch_rate dep i₀ j₀ (Ne.symm hr) B x hw pairs).add
      (touch_rate dep j₀ i₀ hr B x hw pairs)
  have hc : Charge dep (fun _ _ => 1) 1 := by
    simpa only [ENNReal.ofReal_one] using (Charge.const (dep := dep) zero_le_one)
  change Charge dep _ (min 1 ((slots d : ℝ) * (leg+leg) / ((tries d - m + 1 : ℕ) : ℝ)))
  rw [div_eq_inv_mul,← one_div]
  exact hc.min ((sum_charge dep h (slots d)).scale (by positivity))

end Lattice


section Selection

/-- Local indices within the quarter starting at lattice index j. -/
def clearSlots (d : ℝ) (p : U) (n j : ℕ) : Finset ℕ :=
  (range (tries d)).filter fun l => ¬affected dep la c kn r d p n (j+l)

def pick (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  if h : m ≤ s.card then (exists_subset_card_eq h).choose else ∅

omit pop support in
private theorem pick_spec {s : Finset ℕ} {m : ℕ} (h : m ≤ s.card) :
    pick m s ⊆ s ∧ (pick m s).card = m := by
  rw [pick,dite_eq_left h]
  exact (exists_subset_card_eq h).choose_spec

private theorem clear_meas (d : ℝ) (n j : ℕ) :
    Measurable fun p => clearSlots dep la c kn r d p n j := by
  unfold clearSlots
  induction range (tries d) using Finset.induction_on with
  | empty => simp only [filter_empty]; exact measurable_const
  | @insert a s _ ih =>
    simp only [filter_insert]
    exact Measurable.ite (affected_meas dep la c kn r d n (j+a)).compl
      ((measurable_of_countable (fun t : Finset ℕ => insert a t)).comp ih) ih

private theorem clear_stable {a b : H} {Q : ℕ} {p p' : U} (he : p.1 = p'.1)
    (ha : ∀ v, ¬isLinkPktCoordGe a b Q v → p.2 v = p'.2 v) (d : ℝ) (n j : ℕ) :
    clearSlots dep la c kn r d p n j = clearSlots dep la c kn r d p' n j :=
  filter_congr fun l _ => not_congr
    (affected_stable dep la c kn r (a := a) (b := b) (Q := Q) he ha d n (j+l))

private theorem slotBill_ge {p : U} {d B : ℝ} {n l : ℕ}
    (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ B) (ha : affected dep la c kn r d p n l) :
    1 ≤ slotBill dep la c kn r d B l p n := by
  have hg' : baseRtt (extractHyper p.1) j₀ i₀ ≤ B := by rw [baseRtt_symm]; exact hg
  unfold slotBill touchCharge
  dsimp only
  rcases ha with h|h
  · exact le_add_right (le_of_eq (ite_eq_left ⟨hg,h⟩).symm)
  exact le_add_left (le_of_eq (ite_eq_left ⟨hg',h⟩).symm)

private theorem enough {p : U} {d B : ℝ} {m n j : ℕ}
    (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ B) (hm : m ≤ tries d)
    (hj : ∀ l < tries d, j+l < slots d) (hp : blockedPaid dep la c kn r d B m p n < 1) :
    m ≤ (clearSlots dep la c kn r d p n j).card := by
  by_contra! h
  let D := (range (tries d)).filter fun l => affected dep la c kn r d p n (j+l)
  have hD : tries d - m + 1 ≤ D.card := by
    have hc : D.card + (clearSlots dep la c kn r d p n j).card = tries d :=
      (card_filter_add_card_filter_not (fun l => affected dep la c kn r d p n (j+l))).trans (card_range _)
    omega
  have hi : D.image (j+·) ⊆ range (slots d) := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hj l (mem_range.mp (mem_filter.mp hl).1))
  let f := fun l => slotBill dep la c kn r d B l p n
  have hs : ((tries d - m + 1 : ℕ) : ℝ≥0∞) ≤ ∑ l ∈ range (slots d), f l := calc
    _ ≤ (D.card : ℝ≥0∞) := Nat.cast_le.mpr hD
    _ = ∑ _l ∈ D.image (j+·), (1 : ℝ≥0∞) := by
      rw [sum_const,card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),nsmul_eq_mul,mul_one]
    _ ≤ ∑ l ∈ D.image (j+·), f l := sum_le_sum fun a ha => by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
      exact slotBill_ge dep la c kn r hg (mem_filter.mp hl).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => zero_le
  unfold blockedPaid at hp
  refine (not_le.mpr ((min_lt_iff.mp hp).resolve_left (lt_irrefl _))) (le_trans ?_
    (mul_le_mul_of_nonneg_left hs zero_le))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    one_div_mul_cancel (by positivity),ENNReal.ofReal_one]



def scarce (d z : ℝ) (m k n j : ℕ) (p : U) : Prop :=
  ∃ s : Finset ℕ, pick m (clearSlots dep la c kn r d p n j) = s ∧ s.card = m ∧
    (quietIn dep la c kn p r n (offsetAt dep la c kn d j) (w d) (.retry z) s).card ≤ k

def privateRun (d z : ℝ) (m k : ℕ) (p : U) (n : ℕ) : Prop :=
  ∃ j ∈ range (slots d), scarce dep la c kn r d z m k n j p

variable [Fintype H]

omit [Fintype H] in
private theorem pick_meas (d : ℝ) (m n j : ℕ) (s : Finset ℕ) :
    MeasurableSet {p | pick m (clearSlots dep la c kn r d p n j) = s} :=
  measurableSet_eq_fun ((measurable_of_countable (pick m)).comp
    (clear_meas dep la c kn r d n j)) measurable_const

private theorem privateRun_meas (d z : ℝ) (m k n : ℕ) :
    MeasurableSet {p | privateRun dep la c kn r d z m k p n} := by
  simp only [privateRun,scarce,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun j => (MeasurableSet.const _).inter (.iUnion fun s =>
    (pick_meas dep la c kn r d m n j s).inter ((MeasurableSet.const _).inter
      (measurableSet_le (measurable_quietIn dep la c kn r n _ _ _ s) measurable_const)))



local notation "tail" z:max m:max k:max => quietTail (trialRisk (MarkBudget.retry z)) m k

include hk in
private theorem scarce_bound {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (m k n j : ℕ) {B : Set U} (hb : MeasurableSet B)
    (hp : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B) :
    μ (B ∩ {p | scarce dep la c kn r d z m k n j p}) ≤
      μ B * ENNReal.ofReal (tail z m k) := by
  let F (s : Finset ℕ) := B ∩ {p | pick m (clearSlots dep la c kn r d p n j) = s}
  let J (s : Finset ℕ) := {p | s.card = m ∧
    (quietIn dep la c kn p r n (offsetAt dep la c kn d j) (w d) (.retry z) s).card ≤ k}
  have hf (s) : MeasurableSet (F s) := hb.inter (pick_meas dep la c kn r d m n j s)
  have hdis : Pairwise (Function.onFun Disjoint F) := by
    intro s t h
    exact Set.disjoint_left.mpr fun _ hs ht => h (hs.2.symm.trans ht.2)
  have hi (s) : μ (F s ∩ J s) ≤ μ (F s) * ENNReal.ofReal (tail z m k) := by
    by_cases hs : s.card = m
    · rw [← hs]
      refine le_trans ?_ (quietIn_bound dep la c kn hk r n
        (offsetAt dep la c kn d j) (w d) (.retry z) (F s) (hf s) ?_
        (span_ge dep la c kn hk hd) hz s k)
      · exact measure_mono fun p h => ⟨h.1,h.2.2⟩
      rintro p p' a b Q he ha ⟨h,hsel⟩
      refine ⟨hp p p' he ?_ h,?_⟩
      · rcases p with ⟨θ,ω⟩
        rcases p' with ⟨θ',ω'⟩
        change θ = θ' at he
        subst θ'
        exact (unifiedWorld_eq_off_pktGe dep θ a b Q ha).2.1
      exact (congrArg (pick m) (clear_stable dep la c kn r (a := a) (b := b) (Q := Q)
        he ha d n j)).symm.trans hsel
    simp only [J,hs,false_and,Set.ofPred_false,Set.inter_empty,measure_empty,zero_le]
  calc
    _ ≤ μ (⋃ s, F s ∩ J s) := by
      apply measure_mono
      rintro p ⟨h,s,hsel,hs,hk'⟩
      exact Set.mem_iUnion.mpr ⟨s,⟨h,hsel⟩,hs,hk'⟩
    _ ≤ ∑' s, μ (F s) * ENNReal.ofReal (tail z m k) :=
      (measure_iUnion_le _).trans (tsum_le_tsum hi)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion hdis hf]
      exact mul_le_mul_of_nonneg_right
        (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)) zero_le

include hk in
private theorem privateRun_bound {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (m k n : ℕ) {B : Set U} (hb : MeasurableSet B)
    (hp : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B) :
    μ (B ∩ {p | privateRun dep la c kn r d z m k p n}) ≤
      μ B * ENNReal.ofReal (selectedRisk tp d z m k) := by
  let F (j : ℕ) := B ∩ {p | scarce dep la c kn r d z m k n j p}
  change _ ≤ μ B * ENNReal.ofReal (min 1 ((slots d : ℝ) * tail z m k))
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  calc
    _ ≤ μ (⋃ j ∈ range (slots d), F j) := by
      apply measure_mono
      rintro p ⟨h,j,hj,hb'⟩
      exact Set.mem_iUnion₂.mpr ⟨j,hj,h,hb'⟩
    _ ≤ ∑ j ∈ range (slots d), μ (F j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range (slots d), μ B * ENNReal.ofReal (tail z m k) :=
      sum_le_sum fun j _ => scarce_bound dep la c kn hk r hd hz m k n j hb hp
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_left_comm]

def privatePaid (d z : ℝ) (m k : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if privateRun dep la c kn r d z m k p n then 1 else 0

include hk in
theorem privatePaid_rate {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z) (m k : ℕ) :
    Charge dep (privatePaid dep la c kn r d z m k) (selectedRisk tp d z m k) := by
  have ht : 0 ≤ selectedRisk tp d z m k :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg (slots d))
      (quietTail_nonneg (.repeated z k) m))
  unfold privatePaid
  simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_one,mul_one] using
    sourceCharge_mul dep (fun n => {p | privateRun dep la c kn r d z m k p n}) ht
      (privateRun_meas dep la c kn r d z m k)
      (fun n _ => privateRun_bound dep la c kn hk r hd hz m k n)
      (Charge.const zero_le_one) (fun _ _ _ _ => rfl)

end Selection


section Failures

local notation "now" p:max n:max => (rs p) ((cap p) n)
local notation "atIx" d:max j:max => offsetAt dep la c kn d j
local notation "fwd" => linkWork (R := R) i₀ j₀
local notation "rev" => linkWork (R := R) j₀ i₀

private theorem empty_at {p : U} {s d : ℝ} {n j l : ℕ} (hw : 0 ≤ w d)
    (hc : ¬affected dep la c kn r d p n (j+l))
    (ha : now p n + (atIx d j + l*w d) < (rs p) s)
    (hb : (rs p) s ≤ now p n + (atIx d j + l*w d) + w d) :
    backlog (fwd p) s = 0 ∧ backlog (rev p) s = 0 := by
  have h : atIx d j + l*w d = atIx d (j+l) := by
    unfold offsetAt
    rw [Nat.cast_add,add_mul,add_assoc]
  rw [h] at ha hb
  exact ⟨le_antisymm (le_of_not_gt fun h => hc
      (.inl (touched_of_busy dep i₀ j₀ p n hw ha hb h))) (backlog_nonneg _ _),
    le_antisymm (le_of_not_gt fun h => hc
      (.inr (touched_of_busy dep j₀ i₀ p n hw ha hb h))) (backlog_nonneg _ _)⟩

omit pop support in
private theorem aligned_admission {d t l : ℝ} (hw : 0 < w d) (hf : Fits tp d)
    (hl : searchLeft dep la c kn r .admission t ≤ l)
    (hu : l + probeWindow tp ≤ searchRight dep la c kn r .admission t) :
    ∃ j < slots d, (∀ q < tries d, j+q < slots d) ∧
      ∀ q : ℕ, q < tries d → l ≤ t + (atIx d j + q*w d) ∧
        t + (atIx d j + q*w d) + w d < l + probeWindow tp := by
  have hl' : t - span tp ≤ l := (le_max_right _ _).trans hl
  have hu' : l + probeWindow tp ≤ t + kn.syncWin := hu.trans (min_le_right _ _)
  have ha : -span tp ≤ l-t := by linarith only [hl']
  have hb : l-t + probeWindow tp ≤ -span tp + (span tp + kn.syncWin) := by linarith only [hu']
  obtain ⟨j,hj,hfit⟩ := aligned hw hf.room ha hb
  refine ⟨j,hj,fun q hq => ?_,fun q hq => ?_⟩
  · refine Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hw).mpr ?_))
    change ((j+q : ℕ) : ℝ)*w d ≤ span tp + kn.syncWin
    rw [Nat.cast_add,add_mul]
    linarith only [(hfit q hq).2,hb,hw]
  obtain ⟨h₁,h₂⟩ := hfit q hq
  unfold offsetAt
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

include hk in
/-- If the RTT, drop, exposure and selected-packet charges do not
pay for a failed admission quarter, k+1 disjoint attempts must still
fail for reasons other than a directed link outage. -/
theorem remaining_others {p : U} {d cut z : ℝ} {m k n : ℕ}
    (hr : j₀ ≠ i₀) (hg : baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut)
    (hf : Fits tp d) (hm : m ≤ tries d)
    (ho : outage dep la c kn p r .admission d n) (hn : ¬privateRun dep la c kn r d z m k p n)
    (hp : blockedPaid dep la c kn r d (min d cut) m p n < 1)
    (hd : dropPaid dep la c kn r d cut z p n < 1) :
    otherFailures dep la c kn r p d cut z (k+1) n := by
  have hw := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  obtain ⟨l,hl,hu,fail⟩ := ho
  obtain ⟨j,hj,hmemb,hfit⟩ := aligned_admission dep la c kn r hw hf hl hu
  let S := pick m (clearSlots dep la c kn r d p n j)
  have hs := pick_spec (enough dep la c kn r hg hm hmemb hp)
  let qs := quietIn dep la c kn p r n (atIx d j) (w d) (.retry z) S
  have hcount : k < qs.card :=
    lt_of_not_ge fun h => hn ⟨j,mem_range.mpr hj,S,rfl,hs.2,h⟩
  let atSlot (q : ℕ) := now p n + (atIx d j + q*w d)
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
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨hq',hquiet⟩ := mem_filter.mp hq
  obtain ⟨hidx,hclear⟩ := mem_filter.mp (hs.1 hq')
  obtain ⟨hlo,hhi⟩ := hfit q (mem_range.mp hidx)
  have hfail : failed dep la c kn p r d (atSlot q) := by
    apply fail _ hlo
    change atSlot q + ((tp).tick + (roundTrip tp d + (tp).tick)) < _ at hhi
    simpa only [atSlot,add_assoc] using hhi
  have hbound := bounded_of_quiet dep la c kn p r hquiet hfail
  have hphy := physical_of_retry dep la c kn hk r p hf hr hg hd (hl.trans hlo)
    (hhi.le.trans hu) (retry_of_bounded dep la c kn p r hbound)
  obtain ⟨s,ha,hb,hx⟩ := obstacle_of_attempt dep la c kn hk r p hf hfwd hphy
  exact ⟨hlo,hhi,s,ha,hb,hx,empty_at dep la c kn r hw.le hclear ha hb⟩

end Failures


section Rate

/-- On a remote path, either the propagation band, an elevated drop
probability, too few unaffected slots, or too few private draws within
budget can pay for admission before charging the remaining failures. -/
def exposedPaid (d cut z : ℝ) (m k : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if j₀ = i₀ then 0 else
    (baseTail dep r d p 0 - baseTail dep r cut p 0 + dropPaid dep la c kn r d cut z p n) +
    (blockedPaid dep la c kn r d (min d cut) m p n + privatePaid dep la c kn r d z m k p n)

def exposureAllowance (d cut z β : ℝ) (m k pairs : ℕ) : ℝ :=
  let B := min d cut
  if j₀ = i₀ then 0 else
    (pathBand Real.pi d cut pairs + dropShare cfg tp r Real.pi d cut z β) +
    (blockedShare cfg tp d (routeOutageLoad Real.pi B pairs) (routeOutageStarts Real.pi B pairs) m +
      selectedRisk tp d z m k)

include hk in
theorem exposedPaid_rate [Fintype H] {d z β : ℝ} (hd : 0 < d) (cut : ℝ)
    (hz : 0 ≤ z) (hβ : 0 ≤ β) (m k pairs : ℕ) :
    Charge dep (exposedPaid dep la c kn r d cut z m k)
      (exposureAllowance dep la c kn r d cut z β m k pairs) := by
  unfold exposedPaid exposureAllowance
  by_cases hr : j₀ = i₀
  · simp only [ite_eq_left hr]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  simp only [ite_eq_right hr]
  exact ((band_rate dep r hr hd cut pairs).add (dropPaid_rate dep la c kn hk r hd.le cut z hβ)).add
    ((blockedPaid_rate dep la c kn hk r hr hd.le (min d cut) m pairs).add
      (privatePaid_rate dep la c kn hk r hd.le hz m k))

include hk in
private theorem exposure_split {d : ℝ} (cut z : ℝ) {m : ℕ} (k : ℕ)
    (hf : Fits tp d) (hm : m ≤ tries d) (p : U) (n : ℕ) :
    (if covered dep r cut p then 0 else admissionOutage dep la c kn r d p n) ≤
      exposedPaid dep la c kn r d cut z m k p n +
      (if otherFailures dep la c kn r p d cut z (k+1) n then 1 else 0) := by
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
      by_cases hb : 1 ≤ blockedPaid dep la c kn r d (min d cut) m p n
      · exact le_add_right (le_add_left (le_add_right hb))
      by_cases hn : privateRun dep la c kn r d z m k p n
      · rw [privatePaid,ite_eq_left hn]
        exact le_add_right (le_add_left (le_add_left le_rfl))
      rw [ite_eq_left (remaining_others dep la c kn hk r h.1 (le_min (le_of_not_gt hd) hs)
        hf hm h.2 hn (lt_of_not_ge hb) (lt_of_not_ge hv))]
      exact le_add_left le_rfl
    exact zero_le

variable (δ cut z β : Fin R → ℝ) (m k : Fin R → ℕ)

def otherRate :=
  frameRate dep (fun j p n =>
    if otherFailures dep la c kn j p (δ j) (cut j) (z j) (k j + 1) n then 1 else 0)

def exposureShare (pairs : ℕ) :=
  ENNReal.ofReal (speakerMean fun j =>
    exposureAllowance dep la c kn j (δ j) (cut j) (z j) (β j) (m j) (k j) pairs) +
    otherRate dep la c kn δ cut z k

include hk in
/-- Full-prior reduction of the stale-admission term. The residual
requires k+1 obstructions with empty link queues in one quarter. -/
theorem admissionOutage_le_exposure [Fintype H] (hR : 0 < R) (hf : ∀ j, Fits tp (δ j))
    (hd : ∀ j, 0 < δ j) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j)
    (hm : ∀ j, m j ≤ tries (δ j)) (pairs : ℕ) :
    frameRate dep (fun j p n => if covered dep j (cut j) p then 0 else
      admissionOutage dep la c kn j (δ j) p n) ≤
      exposureShare dep la c kn δ cut z β m k pairs := by
  have hb := Charge.mean hR fun j =>
    exposedPaid_rate dep la c kn hk j (hd j) (cut j) (hz j) (hβ j) (m j) (k j) pairs
  refine Charge.split_rate (g := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if otherFailures dep la c kn j p (δ j) (cut j) (z j) (k j + 1) n then 1 else 0)
    (y := fun p n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if covered dep j (cut j) p then 0 else admissionOutage dep la c kn j (δ j) p n) hb ?_
  intro p n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    exposure_split dep la c kn hk j (cut j) (z j) (k j) (hf j) (hm j) p n) zero_le

end Rate

end Unisono.Solutions.Tight.Bellman.ProbeGrid
