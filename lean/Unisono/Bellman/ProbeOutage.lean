-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeDrops
public import Unisono.Bellman.TransitMoments
import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightMoments

/-!
# Sustained link outages during clock acquisition

Charge time spent draining either directed outage queue only on routes
inside the admission cutoffs. The event stays coupled to the queue load
through their shared network score under the full prior. The history
moves with the actual source clock. Overlapping histories count each
unit of service at most once per frame of the shift. Initial backlog
costs zero in the long-run average even without a first moment.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Spec.Processes (Tame backlog isBacklog_backlog valueAfter_eq measurable_valueAfter)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

/-- Differences of this function count completed work, including
partial service of an episode that has yet to end. -/
def served (X : Time → ℝ) (t : Time) : ℝ := X t - backlog X t

section Paths
variable {X Y : Time → ℝ} (ht : Tame X) (hm : Monotone X)
include ht hm

private theorem served_step {a b : Time} (hab : a ≤ b) :
    min (backlog X a) (b-a) ≤ served X b - served X a := by
  have h := backlog_step_le ht hm hab
  unfold served
  rcases le_total (backlog X a) (b-a) with hl|hl
  · rw [max_eq_left (sub_nonpos.mpr hl)] at h
    rw [min_eq_left hl]
    linarith only [h]
  rw [max_eq_right (sub_nonneg.mpr hl)] at h
  rw [min_eq_right hl]
  linarith only [h]

private theorem served_mono : Monotone (served X) := by
  intro a b hab
  exact sub_nonneg.mp ((le_min (backlog_nonneg X a) (sub_nonneg.mpr hab)).trans
    (served_step ht hm hab))

private theorem served_le {a b : Time} (hab : a ≤ b) :
    served X b - served X a ≤ b-a := by
  have h : backlog X a ≤ backlog X b - (X b - X a) + (b-a) := by
    refine (isBacklog_backlog ht hm a).2 ?_
    rintro _ ⟨s,hs,rfl⟩
    have h := (isBacklog_backlog ht hm b).1
      (show X b - X s - (b-s) ∈ {x | ∃ t ≤ b, x = X b - X t - (b-t)} from
        ⟨s,hs.trans hab,rfl⟩)
    linarith only [h]
  unfold served
  linarith only [h]

/-- With no common clear instant the queues jointly serve at least
one second of work per second. The busy direction may change, even
infinitely often. -/
theorem served_pair_ge (hy : Tame Y) (hn : Monotone Y) {a b : Time} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, 0 < backlog X t ∨ 0 < backlog Y t) :
    b-a ≤ (served X b - served X a) + (served Y b - served Y a) := by
  let S := {t ∈ Set.Icc a b | t-a ≤ (served X t - served X a) + (served Y t - served Y a)}
  have ha : a ∈ S := ⟨⟨le_rfl,hab⟩,by simp only [sub_self,add_zero,le_refl]⟩
  have hne : S.Nonempty := ⟨a,ha⟩
  have hb : b ∈ upperBounds S := fun _ ht => ht.1.2
  let u := sSup S
  have hu : u ∈ Set.Icc a b := ⟨le_csSup ⟨b,hb⟩ ha,csSup_le hne hb⟩
  have hlim : u-a ≤ (served X u - served X a) + (served Y u - served Y a) := by
    refine sub_le_iff_le_add.mpr (csSup_le hne fun t ht' => sub_le_iff_le_add.mp ?_)
    have htu : t ≤ u := le_csSup ⟨b,hb⟩ ht'
    exact ht'.2.trans (add_le_add (sub_le_sub (served_mono ht hm htu) le_rfl)
      (sub_le_sub (served_mono hy hn htu) le_rfl))
  suffices b ≤ u by rwa [le_antisymm hu.2 this] at hlim
  by_contra! hub
  let v := min b (u + max (backlog X u) (backlog Y u))
  have hpos : 0 < max (backlog X u) (backlog Y u) := lt_max_iff.mpr (h u hu)
  have huv : u < v := lt_min hub (lt_add_of_pos_right _ hpos)
  have hstep : v-u ≤ (served X v - served X u) + (served Y v - served Y u) := by
    have hinc : v-u ≤ max (backlog X u) (backlog Y u) := by
      exact sub_le_iff_le_add'.mpr (min_le_right ..)
    rcases le_max_iff.mp hinc with hx|hy'
    · exact le_add_of_le_of_nonneg ((le_min hx le_rfl).trans (served_step ht hm huv.le))
        (sub_nonneg.mpr (served_mono hy hn huv.le))
    exact le_add_of_nonneg_of_le (sub_nonneg.mpr (served_mono ht hm huv.le))
      ((le_min hy' le_rfl).trans (served_step hy hn huv.le))
  exact huv.not_ge (le_csSup (s := S) ⟨b,hb⟩
    ⟨⟨hu.1.trans huv.le,min_le_left ..⟩,by linarith only [hlim,hstep]⟩)

end Paths

private theorem shift_sum_le (Y : ℕ → ℝ) (u : ℝ) (hu : ∀ n, Y n ≤ u)
    (hl : ∀ n, Y 0 ≤ Y n) (K N : ℕ) :
    ∑ n ∈ range N, (Y (n+K) - Y n) ≤ K * (u - Y 0) := by
  have he : ∑ n ∈ range N, (Y (n+K) - Y n) = ∑ k ∈ range K, (Y (k+N) - Y k) := by
    have h := congrArg (fun m => ∑ i ∈ range m, Y i) (Nat.add_comm K N)
    simp only [sum_range_add] at h
    rw [sum_sub_distrib,sum_sub_distrib]
    simp_rw [Nat.add_comm _ K, Nat.add_comm _ N]
    linarith only [h]
  rw [he]
  refine (sum_le_sum fun k _ => sub_le_sub (hu (k+N)) (hl k)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (hk : TightKnobsValid kn)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "E" => Real.exp maxClockLogRate
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "L" => E * span tp
local notation "V" => E * kn.syncWin
local notation "shiftN" => historyShift cfg tp
local notation "duration" => historyDuration cfg tp

section Windows

omit pop support [DecidableEq H] in
include hk in
private theorem window_nonneg : 0 ≤ L + V := by
  have hs : 0 ≤ span tp :=
    add_nonneg (add_nonneg hk.syncWin_pos.le hk.syncWin_pos.le)
      (tightParams_fenceAge_pos dep la c hk).le
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le hs)
    (mul_nonneg (Real.exp_pos _).le hk.syncWin_pos.le)

omit pop support [DecidableEq H] in
private theorem duration_eq : duration = E / dep.rate * (shiftN : ℝ) := by
  rw [historyDuration,maxClockLogRateK_eq]
  rfl

private theorem shift_covers (p : U) (n : ℕ) :
    let t := (unifiedWorld dep p).source.capture
    t n + V ≤ t (n+shiftN) - L := by
  have hs : E * dep.rate * (L+V) ≤ (shiftN : ℝ) := by
    rw [historyShift,maxClockLogRateK_eq]
    change E * dep.rate * (L+V) ≤ (↑(⌊E * dep.rate * (L+V)⌋₊ + 1) : ℝ)
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  have he := (unifiedWorld_capture_sub_bounds dep p (Nat.le_add_right n (shiftN))).1
  rw [Nat.cast_add,add_sub_cancel_left,Real.exp_neg] at he
  have h : L+V ≤ E⁻¹ * ((shiftN : ℝ) / dep.rate) := by
    rw [le_inv_mul_iff₀ (Real.exp_pos _),le_div_iff₀ dep.rate_pos]
    rwa [mul_right_comm]
  dsimp only
  linarith only [h.trans he]

/-- Service accumulated over the complete range of admission probes
for one captured frame. The endpoints depend on the source clock. -/
def historyWork (X : U → Time → ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let t := (unifiedWorld dep p).source.capture n
  ENNReal.ofReal (served (X p) (t+V) - served (X p) (t-L))

omit pop support [DecidableEq H] in
private theorem served_meas {X : U → Time → ℝ} (hx : WorkMeasurable X)
    {s : U → Time} (hs : Measurable s) :
    Measurable fun p => served (X p) (s p) := by
  have hv : Measurable fun p => X p (s p) := by
    have he : (fun p => X p (s p)) = (fun q : (Time → ℝ) × ℝ => Processes.valueAfter q.1 q.2)
        ∘ (fun p => (X p,s p)) := funext fun p => (valueAfter_eq (hx.right p (s p))).symm
    rw [he]
    exact measurable_valueAfter.comp (hx.path.prodMk hs)
  exact hv.sub (hx.busy hs)

include hk in
private theorem history_prefix (X : U → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (p : U) {T : Time} (hT : 0 ≤ T) :
    (unifiedWorld dep p).accruedFrames (historyWork dep la c kn X p) T ≤
      ENNReal.ofReal (duration) * ENNReal.ofReal (served (X p) (T+V) - served (X p) (-L)) := by
  let t := (unifiedWorld dep p).source.capture
  let F := served (X p)
  let Y := fun n => F (min (t n - L) (T+V))
  have mono := served_mono (ht p) (hm p)
  have hy : Monotone Y := fun _ _ h => mono (min_le_min
    (sub_le_sub ((unifiedWorld dep p).source.capture_strictMono.monotone h) le_rfl) le_rfl)
  have hi : Y 0 = F (-L) := by
    have h := window_nonneg dep la c kn hk
    have h0 : t 0 = 0 := unifiedWorld_capture_zero dep p
    dsimp only [Y]
    rw [h0,zero_sub,min_eq_left (by linarith only [h,hT])]
  have hu (n : ℕ) : Y n ≤ F (T+V) := mono (min_le_right ..)
  have he := (Real.exp_pos maxClockLogRate).le
  have hr := div_nonneg he dep.rate_pos.le
  rw [World.accruedFrames,ENNReal.tsum_eq_iSup_nat,duration_eq]
  refine iSup_le fun N => ?_
  have hm' (n : ℕ) : 0 ≤ Y (n+shiftN) - Y n :=
    sub_nonneg.mpr (hy (Nat.le_add_right ..))
  calc
    _ ≤ ∑ n ∈ range N, ENNReal.ofReal ((E / dep.rate) * (Y (n+shiftN) - Y n)) := by
      refine sum_le_sum fun n _ => ?_
      split
      · next hn =>
        rw [ENNReal.ofReal_mul hr,mul_comm]
        have hw := shift_covers dep la c kn p n
        have hw' : F (t n+V) ≤ Y (n+shiftN) := mono (le_min hw (add_le_add hn.le le_rfl))
        have hd := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
        rw [Nat.cast_add_one,add_sub_cancel_left,mul_one_div] at hd
        have hy' : Y n ≤ F (t n-L) := mono (min_le_left ..)
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hd) (ENNReal.ofReal_le_ofReal (sub_le_sub hw' hy'))
      exact zero_le
    _ = ENNReal.ofReal ((E / dep.rate) * ∑ n ∈ range N, (Y (n+shiftN) - Y n)) := by
      rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg hr (hm' n))]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hr (Nat.cast_nonneg _)),mul_assoc]
      have h := shift_sum_le Y _ hu (fun n => hy (Nat.zero_le n)) (shiftN) N
      rw [hi] at h
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hr)

omit pop [DecidableEq H] support in
private theorem served_average (X : U → Time → ℝ) (ht : ∀ p, Tame (X p))
    (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X) {a b l : ℝ}
    (A : Set U) (hab : a ≤ b) (hinc : ∀ s t, s ≤ t →
      ∫⁻ p, A.indicator (fun q => ENNReal.ofReal (X q t - X q s)) p ∂μ ≤ ENNReal.ofReal (l * (t-s))) :
    longRun (fun T => ∫⁻ p, A.indicator (fun q =>
      ENNReal.ofReal (served (X q) (T+b) - served (X q) a)) p ∂μ)
      ≤ ENNReal.ofReal l := by
  let B := fun p => ENNReal.ofReal (backlog (X p) a)
  let start := fun T => ∫⁻ p, min (ENNReal.ofReal (2*T)) (B p) ∂μ
  have hb : Measurable B := (hx.busy measurable_const).ennreal_ofReal
  have hs : longRun start = 0 := longRun_min_linear_finite_eq_zero (P := μ) hb
    (fun _ => ENNReal.ofReal_ne_top) (by norm_num)
  let future := fun T => ENNReal.ofReal (l*T + l*(b-a))
  have h : longRun (fun T => start T + future T) ≤ ENNReal.ofReal l := by
    refine (longRun_add_le start future).trans ?_
    rw [hs,zero_add]
    exact longRun_ofReal_linear_add_const_le ..
  refine le_trans ?_ h
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (b-a)] with T hT
  have ha : a ≤ T+b := by linarith only [hab,hT]
  have hwork : (∫⁻ p, A.indicator (fun q => ENNReal.ofReal (X q (T+b) - X q a)) p ∂μ)
      ≤ future T := by
    unfold future
    rw [← mul_add,← add_sub_assoc]
    exact hinc _ _ ha
  refine ENNReal.div_le_div_right (le_trans ?_ (add_le_add le_rfl hwork)) _
  unfold start
  rw [← lintegral_add_left (measurable_const.min hb)]
  refine lintegral_mono fun p => ?_
  by_cases hmem : p ∈ A
  case neg => rw [Set.indicator_of_notMem hmem]; exact zero_le
  rw [Set.indicator_of_mem hmem,Set.indicator_of_mem hmem]
  rw [← min_add_add_right]
  refine le_min (le_add_right (ENNReal.ofReal_le_ofReal
    ((served_le (ht p) (hm p) ha).trans (by linarith only [hT])))) ?_
  unfold B
  rw [← ENNReal.ofReal_add (backlog_nonneg _ _)
    (sub_nonneg.mpr (hm p ha))]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold served
  linarith only [backlog_nonneg (X p) (T+b)]

include hk in
private theorem history_rate (X : U → Time → ℝ)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p)) (hx : WorkMeasurable X)
    (A : Set U) (ha : MeasurableSet A) {l : ℝ} (hl : 0 ≤ l) (hinc : ∀ s t, s ≤ t →
      ∫⁻ p, A.indicator (fun q => ENNReal.ofReal (X q t - X q s)) p ∂μ ≤ ENNReal.ofReal (l * (t-s))) :
    Charge dep (fun p n => A.indicator (fun q => historyWork dep la c kn X q n) p) (duration * l) := by
  have hw : 0 ≤ duration := by
    rw [duration_eq]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le dep.rate_pos.le) (Nat.cast_nonneg _)
  refine ⟨mul_nonneg hw hl,?_,?_⟩
  · intro n
    have h := (unifiedWorld_measurableWorld dep).capture n
    exact (((served_meas hx (h.add_const _)).sub
      (served_meas hx (h.sub_const _))).ennreal_ofReal).indicator ha
  have hab : -L ≤ V := by linarith only [window_nonneg dep la c kn hk]
  have h := served_average X ht hm hx A hab hinc
  rw [ENNReal.ofReal_mul hw]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_of_nonneg_left h zero_le))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  refine ENNReal.div_le_div_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  by_cases hmem : p ∈ A
  · simp only [Set.indicator_of_mem hmem]
    exact history_prefix dep la c kn hk X ht hm p hT
  simp only [Set.indicator_of_notMem hmem,World.accruedFrames,ite_self,mul_zero,zero_mul,
    tsum_zero,le_refl]

end Windows

section Outages

/-- Work arriving at the loss queue of a directed link. -/
def linkWork (i j : H) (p : U) : Time → ℝ :=
  PathSample.outage (extractHyper p.1) (extractDyn p.2) i j

omit support [DecidableEq H] in
private theorem outageLoad_eq : (outageLoad : ℝ) = QueueModulation.ratio * fpOutageLoad := by
  rw [outageLoad,show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,
    queueModulationRatio,QueueModulation.ratioAt_real]
  rfl

omit support [DecidableEq H] in
private theorem route_load_eq (B : ℝ) (pairs : ℕ) :
    routeOutageLoad Real.pi B pairs = min (QueueModulation.ratio * fpOutageLoad)
      (QueueModulation.ratio * (pop.linkLoadCap *
        Transit.gatedMoment Real.pi pop.outageLoad.slope B pairs true *
        Real.exp (pop.outageLoad.intercept + 1 + pop.outageLoad.sd ^ 2 / 2))) := by
  rw [routeOutageLoad,outageLoad_eq,queueModulationRatio,QueueModulation.ratioAt_real,
    show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two,sq]
  rfl

private theorem route_inc {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ routeOutageLoad Real.pi B pairs ∧ ∀ s t, s ≤ t →
    (∫⁻ p : U, (Transit.gate i j B).indicator (fun q =>
      ENNReal.ofReal (linkWork i j q t - linkWork i j q s)) p ∂μ) ≤
        ENNReal.ofReal (routeOutageLoad Real.pi B pairs * (t-s)) := by
  let event := {θ : HyperSpace H R | baseRtt (extractHyper θ) i j ≤ B}
  have he : MeasurableSet event := measurableSet_le (measurable_baseRtt_hyper i j) measurable_const
  have hs := gated_pair_reads (R := R) hij pop.outageLoad.slope B measurable_id
  have a := Transit.pair_score (R := R) hij pop.outageLoad.slope B pairs
  have hint : (∫⁻ θ, ENNReal.ofReal (event.indicator (fun x =>
      Real.exp (pop.outageLoad.slope * PathSample.xiPairNet (extractHyper x) i j)) θ)
      ∂hyperMeasure) ≤ ENNReal.ofReal (Transit.gatedMoment Real.pi pop.outageLoad.slope B pairs true) := by
    refine le_trans (lintegral_unified_fst hs.meas.ennreal_ofReal).symm.le ?_
    refine le_trans (lintegral_mono fun p => ?_) a.avg
    by_cases hp : p ∈ Transit.gate i j B
    · rw [Set.indicator_of_mem (show p.1 ∈ event from hp),Set.indicator_of_mem hp]
      exact le_rfl
    rw [Set.indicator_of_notMem (show p.1 ∉ event from hp),ENNReal.ofReal_zero]
    exact zero_le
  have hc := (support.fractions pop.linkLoadCap (by simp [WorldPrior.fractions])).1.le
  rw [route_load_eq]
  refine ⟨le_min (mul_nonneg QueueModulation.ratio_mem.1.le fpOutageLoad_nonneg)
    (mul_nonneg QueueModulation.ratio_mem.1.le
      (mul_nonneg (mul_nonneg hc a.pos) (Real.exp_pos _).le)),fun s t h => ?_⟩
  rw [min_mul_of_nonneg _ _ (sub_nonneg.mpr h),ENNReal.ofReal_min]
  refine le_min ?_ (unified_outage_inc_on_le hij event he hs a.pos hint h)
  exact le_trans (lintegral_mono fun p => Set.indicator_le_self' (fun _ _ => zero_le) p)
    (unified_outage_inc_and_jump_le_modulated i j h).1

/-- Service in the admission history on a fixed set of routes. -/
def routeWork (i j : H) (A : Set U) (p : U) (n : ℕ) : ℝ≥0∞ :=
  A.indicator (fun q => historyWork dep la c kn (linkWork i j) q n) p

include hk in
private theorem leg_rate {i j : H} (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    Charge dep (routeWork dep la c kn i j (Transit.gate i j B))
      (duration * routeOutageLoad Real.pi B pairs) := by
  obtain ⟨hl,hi⟩ := route_inc (R := R) hij B pairs
  exact history_rate dep la c kn hk _ (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) (workMeasurable_outage i j)
    (Transit.gate i j B) (Transit.gate_ms i j B) hl hi

variable (r : Fin R)
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "fwd" => linkWork (R := R) i₀ j₀
local notation "rev" => linkWork (R := R) j₀ i₀

/-- Each directed queue pays in proportion to the time it drains.
A single admission window pays at most once in total. -/
def sustainedPaid (A : Set U) (gap : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if j₀ = i₀ then 0 else
    if 0 < gap then min 1 (ENNReal.ofReal (1/gap) *
      (routeWork dep la c kn i₀ j₀ A p n + routeWork dep la c kn j₀ i₀ A p n))
    else 1

include hk in
theorem sustainedPaid_rate (B gap : ℝ) (pairs : ℕ) :
    Charge dep (sustainedPaid dep la c kn r (Transit.gate i₀ j₀ B) gap)
      (sustainedShare cfg tp r gap (routeOutageLoad Real.pi B pairs)) := by
  unfold sustainedShare sustainedPaid
  by_cases hr : j₀ = i₀
  · simp only [ite_eq_left (show (cfg).host r = (cfg).sender from hr),ite_eq_left hr,
      show (s0 : ℝ) = 0 from rfl]
    simpa only [ENNReal.ofReal_zero] using Charge.const (dep := dep) (le_refl (0 : ℝ))
  have h : AlgScalar.lt s0 gap = true ↔ 0 < gap := decide_eq_true_iff
  rw [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
  have hb : Charge dep (fun _ _ => 1) 1 := by
    simpa only [ENNReal.ofReal_one] using Charge.const (dep := dep) zero_le_one
  simp only [ite_eq_right hr,h]
  split
  · next hg =>
    have hrev := leg_rate dep la c kn hk hr B pairs
    have he : Transit.gate (R := R) j₀ i₀ B = Transit.gate i₀ j₀ B := by
      ext p
      change baseRtt (extractHyper p.1) j₀ i₀ ≤ B ↔ baseRtt (extractHyper p.1) i₀ j₀ ≤ B
      rw [baseRtt_symm]
    rw [he] at hrev
    exact hb.min (((leg_rate dep la c kn hk (Ne.symm hr) B pairs).add hrev).scale
      (one_div_nonneg.mpr hg.le))
  exact hb

/-- Only the fraction left after accounting for service on both
directions remains in the physical failure rate. -/
def intermittent (d cut z y : ℝ) (k width : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  screenedResidual dep la c kn r d cut z y k width p n -
    sustainedPaid dep la c kn r Set.univ (obstructionSpan tp d (max k width)) p n

/-- Restricting the work estimate to routes inside both cutoffs leaves
the unpriced part of each frame unchanged, even before taking means. -/
theorem intermittent_eq (d cut z y : ℝ) (k width : ℕ) (p : U) (n : ℕ) :
    intermittent dep la c kn r d cut z y k width p n =
    screenedResidual dep la c kn r d cut z y k width p n -
      sustainedPaid dep la c kn r (Transit.gate i₀ j₀ (min d cut))
        (obstructionSpan tp d (max k width)) p n := by
  unfold intermittent
  by_cases ha : p ∈ Transit.gate i₀ j₀ (min d cut)
  · simp only [sustainedPaid,routeWork,Set.indicator_of_mem ha,Set.indicator_univ]
  have hg : ¬ baseRtt (extractHyper p.1) i₀ j₀ ≤ min d cut := ha
  have hz (v : ℝ) : admissionResidual dep la c kn r d cut (.repeated v k width) p n = 0 := by
    by_cases hc : baseRtt (extractHyper p.1) i₀ j₀ ≤ cut
    · have hd : ¬ baseRtt (extractHyper p.1) i₀ j₀ ≤ d := fun h => hg (le_min h hc)
      simp only [admissionResidual,filteredFailure,remainingFailure,hd,false_and,ite_false,ite_self]
    simp only [admissionResidual,hc,and_false,ite_false]
  simp only [screenedResidual,physicalResidual,hz,zero_tsub]

private theorem drain_lt (p : U) {n : ℕ} {gap : ℝ} (hr : j₀ ≠ i₀)
    (hp : sustainedPaid dep la c kn r Set.univ gap p n < 1) :
    let t := (unifiedWorld dep p).source.capture n
    0 < gap ∧ served (fwd p) (t+V) - served (fwd p) (t-L) +
      (served (rev p) (t+V) - served (rev p) (t-L)) < gap := by
  simp only [sustainedPaid,ite_eq_right hr,routeWork,Set.indicator_univ] at hp
  split at hp
  · next hg =>
    have h := (min_lt_iff.mp hp).resolve_left (lt_irrefl _)
    rw [one_div,ENNReal.ofReal_inv_of_pos hg,mul_comm,← div_eq_mul_inv,
      ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr hg).ne') (.inl ENNReal.ofReal_ne_top),
      one_mul] at h
    exact ⟨hg,lt_of_not_ge fun he => h.not_ge
      ((ENNReal.ofReal_le_ofReal he).trans ENNReal.ofReal_add_le)⟩
  exact (lt_irrefl _ hp).elim

omit pop [DecidableEq H] support in
private theorem clear_between {X Y : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    (hy : Tame Y) (hn : Monotone Y) {s t a b g : Time}
    (hs : s ≤ a) (ht' : b ≤ t) (hg : 0 < g) (hd : g < b-a)
    (hu : served X t - served X s + (served Y t - served Y s) < g) :
    ∃ u ∈ Set.Ioo a b, backlog X u = 0 ∧ backlog Y u = 0 := by
  let e := (b-a-g)/4
  have he : 0 < e := div_pos (by linarith only [hd]) (by norm_num)
  have hgap : g ≤ b-e-(a+e) := by unfold e; linarith only [hd]
  have h₁ : s ≤ a+e := hs.trans (le_add_of_nonneg_right he.le)
  have h₂ : b-e ≤ t := (sub_le_self _ he.le).trans ht'
  by_contra hall
  have h := served_pair_ge ht hm hy hn (sub_nonneg.mp (hg.le.trans hgap))
  have hlow := h fun u ⟨ha,hb⟩ => by
    by_cases hx : 0 < backlog X u
    · exact .inl hx
    refine .inr (lt_of_not_ge fun h => hall ⟨u,?_,?_,?_⟩)
    · exact ⟨(lt_add_of_pos_right _ he).trans_le ha,hb.trans_lt (sub_lt_self _ he)⟩
    · exact le_antisymm (not_lt.mp hx) (backlog_nonneg _ _)
    exact le_antisymm h (backlog_nonneg _ _)
  exact hu.not_ge (hgap.trans (hlow.trans (add_le_add
    (sub_le_sub (served_mono ht hm h₂) (served_mono ht hm h₁))
    (sub_le_sub (served_mono hy hn h₂) (served_mono hy hn h₁)))))

include hk in
/-- The remaining physical failures straddle an instant when both
outage queues are clear. Storm losses, late replies and repeated
outages with a recovery between them still need to be priced. -/
theorem intermittent_witness (p : U) {d cut z y : ℝ} {n k width : ℕ}
    (hf : Fits tp d) (hy : y ≤ z)
    (hp : intermittent dep la c kn r d cut z y k width p n ≠ 0)
    {forward : ℝ} (hforward : forward ≤ d) :
    obstructed dep la c kn r p d cut z k width n ∧
    ∃ a b, (unifiedWorld dep p).source.capture n - L ≤ a ∧
      b ≤ (unifiedWorld dep p).source.capture n + V ∧
      obstructionSpan tp d (max k width) < b-a ∧ b-a ≤ E * probeWindow tp ∧
      routeObstacle dep r p z d forward a ∧ routeObstacle dep r p z d forward b ∧
      ∃ u ∈ Set.Ioo a b, backlog (fwd p) u = 0 ∧ backlog (rev p) u = 0 := by
  have hlt : sustainedPaid dep la c kn r Set.univ (obstructionSpan tp d (max k width)) p n <
      screenedResidual dep la c kn r d cut z y k width p n :=
    tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hp)
  have h := screenedResidual_obstructed dep la c kn hk r p hf hy (ne_of_gt (zero_le.trans_lt hlt))
  have hpaid := hlt.trans_le (screenedResidual_le_one dep la c kn r _ _ _ _ _ _ p n)
  obtain ⟨hg,hu⟩ := drain_lt dep la c kn r p h.1 hpaid
  have hpos : 0 < max k width := by
    by_contra! hz
    rw [obstructionSpan,show max k width - 1 = 0 by omega] at hg
    change 0 < _ * ((↑(0 : ℕ) : ℝ) * _) at hg
    simp only [Nat.cast_zero,zero_mul,mul_zero,lt_self_iff_false] at hg
  obtain ⟨a,b,ha,hb,hd,hs,ox,oy⟩ := obstructed_span dep la c kn hk r p hf h hpos hforward
  exact ⟨h,a,b,ha,hb,hd,hs,ox,oy,clear_between (switchedCox_tame ..) (switchedCox_monotone ..)
    (switchedCox_tame ..) (switchedCox_monotone ..) ha hb hg hd hu⟩

end Outages

section Rate
variable (δ cut z β y α : Fin R → ℝ) (k width : Fin R → ℕ)

/-- The part of the rate left after charging outage work on both
directions. The residual keeps the service credit on the same frame. -/
def sustainedEstimate (pairs : ℕ) :=
  withPhysicalRate dep la c kn δ cut z β y α k width pairs
    (ENNReal.ofReal (speakerMean fun j =>
      sustainedShare cfg tp j (obstructionSpan tp (δ j) (max (k j) (width j)))
        (routeOutageLoad Real.pi (min (δ j) (cut j)) pairs)) +
    frameRate dep (fun j => intermittent dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j)))

include hk in
/-- No condition on the observed outage rate, request times or link
dependence. The remaining term can be nonzero only on histories
covered by `intermittent_witness`. -/
theorem physicalShare_le_sustained (hR : 0 < R) (pairs : ℕ) :
    physicalShare dep la c kn δ cut z β y α k width pairs ≤
    sustainedEstimate dep la c kn δ cut z β y α k width pairs := by
  have hp := Charge.mean hR fun j =>
    sustainedPaid_rate dep la c kn hk j (min (δ j) (cut j))
      (obstructionSpan tp (δ j) (max (k j) (width j))) pairs
  refine add_le_add le_rfl (add_le_add le_rfl (Charge.split_rate
    (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, intermittent dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) ω n)
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) ω n) hp ?_))
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) zero_le
  rw [intermittent_eq]
  exact le_add_tsub

end Rate
end Unisono.Solutions.Tight.Bellman.ProbeGrid
