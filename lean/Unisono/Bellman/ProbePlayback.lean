-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.PlaybackKernel
public import Unisono.Bellman.ProbePrice
public import Unisono.Bellman.RequestClock
public import Unisono.Bellman.Recovery
import Unisono.Bellman.Forward
import Unisono.Bellman.ProbeOutage
import Unisono.Solutions.Adaptive.UnifiedFullPriorDelays
import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightDevClosedLoop
import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission

/-!
# The sender's probe history at the receiver's playback time

The clock in use at playback can be older than the header attached
to a particular source frame. Shift the probe test by a fixed number
of source frames. Charge errors beyond the time margin separately.
The same shift applies to every draw, regardless of what gets played.
Stop counting probe slots at the latest reference compatible with the
margin. Keep all later slots in the physical delay envelopes.
On the final deadline keep the shorter one-way propagation time on
paths that were charged in full. Earlier deadlines retain their full
increments, so a single path cannot earn this saving twice.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Finset Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "C" => EvalWeights.ofWeights c
local notation "F" => DerivedParams.fenceAge tp
local notation "B" => DerivedParams.syncBudget tp
local notation "shares" => skipShares kn.speedBound (unplayedRoom cfg tp C)
local notation "rep" => ((shares).1 + (shares).2) * (c.missed : ℝ)

variable (kn) in
/-- Only parameters of the calculation and inequalities between known
inputs. No event, success probability or closed-loop statistic occurs
in the requirements. -/
structure PlaybackPlan where
  /-- Requested duration of the exchange test. The kernel limits
  this to the range from the header test to the full active half. -/
  width : ℝ
  shift : ℕ
  margin : ℝ
  deadline : ℝ
  packet : Fin R → ℝ
  tilt : Fin R → ℝ
  jitter : Fin R → ℝ
  intercept : Fin R → ℕ
  quiet : Fin R → ℕ
  budget : Fin R → BeaconBudget deadline
  margin_pos : 0 < margin
  deadline_pos : 0 < deadline
  fits : Fits tp deadline
  packet_nonneg : ∀ j, 0 ≤ packet j
  tilt_nonneg : ∀ j, 0 ≤ tilt j
  jitter_nonneg : ∀ j, 0 ≤ jitter j
  admitted : exchangePrice tp deadline ≤ B
  early : ∀ j, dep.host j ≠ dep.sender →
    advance cfg tp j width ≤ D * (D * ((shift : ℝ) / dep.rate))
  late : latest cfg tp shift margin ≤ kn.syncWin
  range : ∀ j, dep.host j ≠ dep.sender →
    kn.syncWin ≤ E * remoteLag cfg tp j + outputSyncAge cfg tp j
  reserve : ∀ j, playbackRateCap (rep) dep.rate ≤
    (c.sync : ℝ) * energy cfg tp j (exchangePrice tp deadline)

variable (q : PlaybackPlan dep la c kn)
local notation "d" => q.deadline
local notation "horizon" => latest cfg tp q.shift q.margin
local notation "window" => ProbeHistory.playback (horizon) q.width
local notation "testSpan" => playbackWindow tp q.width
local notation "lookback" => (1/2 * kn.syncWin + testSpan)
local notation "purpose" => ProbeUse.bounded (window)
local notation "cost" => exchangePrice tp d
local notation "back" => span tp + kn.syncWin
local notation "test" j:max => q.budget j
local notation "gateAt" j:max => InterfaceBudget.gate (BeaconBudget.toInterfaceBudget (test j))

section Alignment
variable (p : UnifiedSpace H R) (r : Fin R)
local notation "cap" => CaptureDevice.capture (World.source (W p))
local notation "rs" => Clock.read (World.clock (W p) dep.sender)
local notation "age" => tightSyncAgeCap dep la c r kn
local notation "End" n:max => PlayedEndpoint (S) (W p) la r n

private theorem shift_bounds (i N : ℕ) :
    D * (D * ((N : ℝ) / dep.rate)) ≤ rs (cap (i+N)) - rs (cap i) ∧
    rs (cap (i+N)) - rs (cap i) ≤ E * (E * ((N : ℝ) / dep.rate)) := by
  have h := Nat.le_add_right i N
  have ht := Tight.unifiedWorld_capture_sub_bounds dep p h
  rw [Nat.cast_add,add_sub_cancel_left] at ht
  have hs := unifiedWorld_clock_sub_bounds dep p dep.sender
    ((W p).source.capture_strictMono.monotone h)
  exact ⟨(mul_le_mul_of_nonneg_left ht.1 (Real.exp_pos _).le).trans hs.1,
    hs.2.trans (mul_le_mul_of_nonneg_left ht.2 (Real.exp_pos _).le)⟩

include hk in
private theorem reference_window {i : ℕ} (hr : dep.host r ≠ dep.sender)
    (a : End (i+q.shift)) (hb : reading dep la c kn r p (i+q.shift) ≤ q.margin)
    {info : AlgSyncInfo R ℝ}
    (hs : (tightHostStateAt dep la c kn (W p) la (dep.host r) a.m).sync = some info)
    (ha : |rs (((W p).speaker r).out a.k) - info.refTime| ≤ age)
    (ht : ((W p).speaker r).asked a.b < ((W p).speaker r).out a.k) :
    searchLeft dep la c kn r (purpose) (rs (cap i)) ≤ info.refTime - F - lookback ∧
    info.refTime ≤ searchRight dep la c kn r (purpose) (rs (cap i)) := by
  obtain ⟨hl,hu⟩ := shift_bounds dep p i q.shift
  constructor
  · have h₀ := (span_of_cover dep la c hk p r a).1
    have hx := q.early r hr
    rw [advance,outputAge_eq dep la c kn r,maxClockLogRateK_eq] at hx
    change E * (E / dep.rate) + age + testSpan - kn.syncWin ≤ _ at hx
    have hp := mul_nonneg (Real.exp_pos maxClockLogRate).le
      (div_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
    have hn := (abs_nonneg _).trans ha
    simp only [searchLeft,span_eq]
    change max (rs (cap i) - E * (E / dep.rate) - age - (3/2 * kn.syncWin + F))
      (rs (cap i) - (3/2 * kn.syncWin + F)) ≤ info.refTime - F - (1/2 * kn.syncWin + testSpan)
    exact max_le (by linarith only [hp,hn,hl,hx,h₀,(abs_le.mp ha).2])
      (by linarith only [hl,hx,h₀,(abs_le.mp ha).2])
  have ht' : (S).eventTime (W p) la a.m = ((W p).speaker r).asked a.b := by
    unfold CodedSolution.eventTime
    rw [a.requested]
    rfl
  have href := (RequestBuffer.reference_le dep la c p _ hr a.m hs).trans
    (((W p).clock dep.sender).strictMono.monotone (ht'.trans_lt ht).le)
  have hd := unifiedWorld_clock_sub_le_of_time_le dep p dep.sender
    (add_nonneg (seconds_pos dep la c hk).le q.margin_pos.le)
    ((output_delay_le dep la c hk r p _ a).trans (add_le_add le_rfl hb))
  have hx := q.late
  rw [latest,maxClockLogRateK_eq] at hx
  change E * (E * ((q.shift : ℝ) / dep.rate)) + E * (guardSeconds tp + q.margin) ≤ kn.syncWin at hx
  have hright := q.range r hr
  rw [remoteLag_eq dep la c kn r hr,outputAge_eq dep la c kn r] at hright
  rw [searchRight,min_eq_right q.late]
  refine le_min (by linarith only [href,hd,hu,hx,hright]) ?_
  rw [latest,maxClockLogRateK_eq]
  change info.refTime ≤ rs (cap i) +
    (E * (E * ((q.shift : ℝ) / dep.rate)) + E * (guardSeconds tp + q.margin))
  linarith only [href,hd,hu]

include hk in
/-- The rightmost interval in the active half is protected. An
initial state lacking any older reply is charged only once. -/
private theorem price_at_reference {i : ℕ} {ref : ℝ}
    (hl : searchLeft dep la c kn r (purpose) (rs (cap i)) ≤ ref - F - lookback)
    (hu : ref ≤ searchRight dep la c kn r (purpose) (rs (cap i)))
    (hfirst : ¬ firstWindow dep la c kn r (back) p i)
    (h : ¬ TooSlow dep la c kn p r (purpose) (cost) i) :
    price dep la c kn p r ref ≤ cost := by
  have good (l : ℝ) (ha : ref - F - lookback ≤ l) (hb : l + testSpan ≤ ref) :
      timely dep la c kn p r (cost) l testSpan := by
    by_contra hn
    exact h ⟨l,hl.trans ha,hb.trans hu,hn⟩
  refine price_le dep la c p r
    ⟨price_nonnegative dep la c hk q.deadline_pos.le,.inr (.inr ⟨?_,q.width,good⟩)⟩
  have hv : ref - F - lookback + testSpan ≤ ref := by
    linarith only [hk.syncWin_pos,tightParams_fenceAge_pos dep la c hk]
  obtain ⟨x,hx,_,hx',_⟩ := good _ le_rfl hv
  by_contra he
  have hcap : ref ≤ rs (cap i) + kn.syncWin :=
    (hu.trans (min_le_right ..)).trans (add_le_add le_rfl (min_le_left ..))
  refine hfirst ⟨⟨x,hx,hx'.trans_le (hv.trans hcap)⟩,?_⟩
  rintro ⟨y,hy,hy'⟩
  refine he ⟨y,hy,hy'.trans_le ?_⟩
  have ha : rs (cap i) - span tp ≤ ref - F - lookback := (le_max_right ..).trans hl
  have hpos : 0 < lookback := (replyLookback_pos tp hk.syncWin_pos).trans_le
    (add_le_add le_rfl (le_max_left ..))
  linarith only [ha,hpos]

/-- Only a missing interval ending by the latest sender reference
can affect the price. A larger reading error is paid separately in
`shiftedPayment`, before this history is used. -/
def initialGap (p : U) (n : ℕ) : ℝ≥0∞ :=
  firstCost dep la c kn r (back) p n +
    (startup dep la c kn r p n + admissionOutage dep la c kn r d p n (purpose))

include hk in
private theorem width_on_time [Fintype H] (i : ℕ)
    (hb : reading dep la c kn r p (i+q.shift) ≤ q.margin)
    (hg : initialGap dep la c q r p i < 1) :
    width dep la c kn p r (i+q.shift) ≤ radius cfg tp r (cost) := by
  refine (width_le_raw dep la c hk p r _).trans
    (Real.sSup_le ?_ (radius_nonneg dep la c hk r (price_nonnegative dep la c hk q.deadline_pos.le)))
  rintro x ⟨a,rfl⟩
  by_cases hr : dep.host r = dep.sender
  · simp only [endpoint,radius,ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    exact le_rfl
  obtain ⟨hs,ht⟩ := ready dep la c hk p r a hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨info,t,hsy,_,hti,hage,_⟩,_⟩ := hs
  rw [hti] at hage
  obtain ⟨hl,hu⟩ := reference_window dep la c hk q p r hr a hb hsy hage ht
  unfold endpoint
  rw [hsy,Option.elim_some]
  refine radius_mono dep la c r (price_at_reference dep la c hk q p r hl hu ?_ ?_)
  · intro h
    rw [initialGap,firstCost,ite_eq_left h] at hg
    exact hg.not_ge (le_add_right le_rfl)
  intro h
  have hp : prefixEnd dep la c kn p r < cap i := by
    by_contra! he
    rw [initialGap,startup,ite_eq_left he] at hg
    exact hg.not_ge (le_add_left (le_add_right le_rfl))
  have ho := outage_of_slow dep la c hk p r hr q.fits hp h
  rw [initialGap,admissionOutage,ite_eq_left ⟨hr,ho⟩] at hg
  exact hg.not_ge (le_add_left (le_add_left le_rfl))

end Alignment

section Shift
/-- A lag on the frame index preserves the individual observations.
The only loss in reindexing duration is the ratio of clock rates. -/
private def earlier (N : ℕ) (f : U → ℕ → ℝ≥0∞) (p : U) (n : ℕ) :=
  if N ≤ n then f p (n-N) else 0

omit pop support [DecidableEq H] in
private theorem reindex (N : ℕ) (f g : ℕ → ℝ≥0∞)
    (hz : ∀ i < N, g i = 0) (hle : ∀ i, g (i+N) ≤ ENNReal.ofReal (E * E) * f i) :
    ∑' i, g i ≤ ENNReal.ofReal (E * E) * ∑' i, f i := by
  have h : ∑ i ∈ range N, g i = 0 := sum_eq_zero fun i hi => hz i (mem_range.mp hi)
  have hs : Summable fun i => g (i+N) := CompleteLattice.summable
  rw [← hs.sum_add_tsum_nat_add',h,zero_add,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum hle

private theorem duration_ratio (p : U) (i j : ℕ) :
    ENNReal.ofReal ((W p).source.capture (j+1) - (W p).source.capture j) ≤
      ENNReal.ofReal (E * E) * ENNReal.ofReal ((W p).source.capture (i+1) - (W p).source.capture i) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ E * E)]
  have hl := (Tight.unifiedWorld_capture_sub_bounds dep p (Nat.le_succ i)).1
  rw [Nat.cast_add_one,add_sub_cancel_left] at hl
  have he : E * E * (D * (1/dep.rate)) = E / dep.rate := by
    rw [← mul_assoc, mul_assoc E E D,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,mul_one_div]
  exact ENNReal.ofReal_le_ofReal ((frame_duration_le dep p j).trans
    (he.ge.trans (mul_le_mul_of_nonneg_left hl (by positivity))))

private theorem earlier_rate (N : ℕ) {f : U → ℕ → ℝ≥0∞} {x : ℝ}
    (hf : PrefixCharge dep f x) : PrefixCharge dep (earlier N f) (E * E * x) := by
  refine hf.scale_le (by positivity) fun T p => ?_
  unfold World.accruedFrames
  apply reindex N
  · intro i hi
    simp only [earlier,ite_eq_right (not_le.mpr hi),zero_mul,ite_self]
  intro i
  by_cases h : (W p).source.capture (i+N) < T
  · have h' := ((W p).source.capture_strictMono.monotone (Nat.le_add_right i N)).trans_lt h
    rw [ite_eq_left h,ite_eq_left h',earlier,ite_eq_left (Nat.le_add_left N i),Nat.add_sub_cancel,
      mul_left_comm (ENNReal.ofReal (E * E))]
    exact mul_le_mul_of_nonneg_left (duration_ratio dep p i (i+N)) zero_le
  rw [ite_eq_right h]
  exact zero_le

end Shift

section FailureRate

private def tailCharge (r : Fin R) (g : ℝ) (p : U) (_ : ℕ) : ℝ≥0∞ :=
  if covered dep r g p then 1 else 0

def tailPrice (r : Fin R) (g : ℝ) (pairs : ℕ) :=
  if dep.host r = dep.sender then (0 : ℝ) else Transit.routeTail Real.pi g pairs

private theorem tail_rate (r : Fin R) {g : ℝ} (hg : 0 < g) (pairs : ℕ) :
    Charge dep (tailCharge dep r g) (tailPrice dep r g pairs) := by
  by_cases hr : dep.host r = dep.sender
  · have he : tailCharge dep r g = fun _ _ => ENNReal.ofReal 0 := by
      funext ω n
      rw [tailCharge,ite_eq_right (fun h => h.1 hr),ENNReal.ofReal_zero]
    rw [he,tailPrice,ite_eq_left hr]
    exact Charge.const le_rfl
  rw [tailPrice,ite_eq_right hr]
  have hi := baseTail_integral dep r hr hg pairs
  refine ⟨Transit.routeTail_nonneg _ _,fun _ =>
    Measurable.ite (covered_measurable dep r g) measurable_const measurable_const,?_⟩
  have he (ω : U) : tailCharge dep r g ω = fun _ => baseTail dep r g ω 0 := by
    funext n
    simp only [tailCharge,covered,ne_eq,hr,not_false_eq_true,true_and,baseTail]
  simp_rw [he]
  exact (longRun_accruedFrames_const_le dep (Z := fun ω => baseTail dep r g ω 0)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)).trans hi

variable (pairs : ℕ)
def routeAt (j : Fin R) : ℝ :=
  let exposure := playbackExposure cfg tp j Real.pi d (gateAt j) (q.packet j) (q.tilt j)
    (test j).reserve (test j).allowance pairs (test j).order
  playbackRoute cfg tp j Real.pi d (gateAt j) (horizon) exposure (test j).retry
    (exposureLineFor (attemptsIn tp d testSpan) (q.packet j) (playbackSlots tp d (horizon))
      (q.intercept j) (q.quiet j) (test j).retry.floor (test j).trim)

omit support in
private theorem route_eq (j : Fin R) :
    routeAt dep la c q pairs j = tailPrice dep j (gateAt j) pairs +
      beaconWindowAllowance dep la c kn j (window) d (gateAt j) (q.packet j) (q.tilt j)
        (q.intercept j) (q.quiet j) pairs (test j) := by
  unfold routeAt
  by_cases hr : dep.host j = dep.sender
  · simp only [playbackRoute,ite_eq_left (show (cfg).host j = (cfg).sender from hr),
      tailPrice,beaconWindowAllowance,earlyAllowance,exposureAllowance,fixedAllowance,
      beaconAllowance,failureAllowance,ite_eq_left hr,add_zero]
    rfl
  rw [beaconWindowAllowance_eq dep la c kn j (window) hr, min_self, tailPrice,ite_eq_right hr,
    playbackRoute,ite_eq_right (show (cfg).host j ≠ (cfg).sender from hr)]
  have he : pathBand Real.pi (gateAt j) (gateAt j) pairs = 0 := by
    rw [pathBand,ite_eq_right (show ¬ AlgScalar.lt (gateAt j) (gateAt j) = true from
      Bool.eq_false_iff.mp (decide_eq_false (lt_irrefl _)))]
    rfl
  simp only [he,zero_add]
  rfl

def delayAt (j : Fin R) :=
  probeDelayRisk dep la c kn pairs j d (gateAt j) (q.jitter j) (q.packet j) (test j)

private def shiftedRoute (j : Fin R) (last : Bool) :=
  if last then routeAt dep la c q pairs j - tailPrice dep j (gateAt j) pairs
  else routeAt dep la c q pairs j

private def shiftedGap (j : Fin R) (last : Bool) (p : U) (n : ℕ) :=
  if last ∧ covered dep j (gateAt j) p then 0 else initialGap dep la c q j p n

private def settled (j : Fin R) (last : Bool) (ω : U) (n : ℕ) :=
  startup dep la c kn j ω n + ((if last then 0 else tailCharge dep j (gateAt j) ω n) +
    beaconWindowPaid dep la c kn j (window) d (gateAt j) (q.packet j)
      (q.intercept j) (q.quiet j) (test j) ω n)

include hk in
private theorem settled_rate [Fintype H] (j : Fin R) (last : Bool) :
    Charge dep (settled dep la c q j last) (shiftedRoute dep la c q pairs j last) := by
  have hb := beaconWindowPaid_rate dep la c kn hk j (window) q.deadline_pos (gateAt j)
    (q.packet_nonneg j) (q.tilt_nonneg j) (q.intercept j) (q.quiet j) pairs (test j)
  have hs := startup_rate dep la c kn j
  unfold shiftedRoute settled
  rw [route_eq dep la c q pairs j]
  cases last
  · simpa only [Bool.false_eq_true,ite_false,zero_add] using hs.add ((tail_rate dep j (test j).positive pairs).add hb)
  simp only [ite_true,add_sub_cancel_left,zero_add]
  simpa only [zero_add] using hs.add hb

include hk in
private theorem settle (j : Fin R) (last : Bool) (p : U) (n : ℕ)
    (ht : ¬ (last ∧ covered dep j (gateAt j) p)) :
    startup dep la c kn j p n + admissionOutage dep la c kn j d p n (purpose) ≤
      settled dep la c q j last p n +
        windowDelay dep la c kn j d (gateAt j) (q.jitter j) (q.packet j) (test j) p n := by
  rw [settled,add_assoc,add_assoc]
  refine add_le_add le_rfl ?_
  by_cases hc : covered dep j (gateAt j) p
  · rw [ite_eq_right (show ¬ last = true from fun h => ht ⟨h,hc⟩),tailCharge,ite_eq_left hc]
    refine le_add_right ?_
    unfold admissionOutage
    split
    · exact le_rfl
    exact zero_le
  refine le_add_left ?_
  have h := beacon_window_split dep la c kn hk j (window) (gateAt j) (q.intercept j)
    (q.quiet j) (test j) q.fits q.deadline_pos.le (q.packet_nonneg j) p n
  rw [ite_eq_right hc,min_self] at h
  refine h.trans (add_le_add le_rfl (le_iInf fun s => le_iInf fun hs => ?_))
  exact unpaidJitter_le_joint dep la c kn hk j q.deadline_pos (q.jitter_nonneg j)
    (q.packet_nonneg j) (gateAt j) (window) (q.intercept j) (q.quiet j) (test j) p n hs

private theorem first_charge (j : Fin R) :
    PrefixCharge dep (firstCost dep la c kn j (back)) 0 := by
  let L := E * (kn.syncWin + (back)) + E / dep.rate
  refine ⟨le_rfl,fun _ _ => ENNReal.ofReal L,fun _ => measurable_const,
    fun t p => first_accrued dep la c kn p j (back) t,?_⟩
  simp only [lintegral_const,measure_univ,mul_one]
  simpa only [zero_mul,zero_add] using longRun_ofReal_linear_add_const_le 0 L

include hk in
private theorem shifted_gap_rate [Fintype H] (j : Fin R) (last : Bool) :
    PrefixCharge dep (shiftedGap dep la c q j last)
      (shiftedRoute dep la c q pairs j last + delayAt dep la c q pairs j) := by
  have hi := first_charge dep la c (kn := kn) j
  have hr := PrefixCharge.ofCharge (settled_rate dep la c hk q pairs j last)
  have hd := windowDelay_charge dep la c kn hk (fun _ => d) (fun r => gateAt r) q.packet q.jitter
    (fun _ => q.deadline_pos) q.jitter_nonneg q.packet_nonneg pairs q.budget j
  have h := hi.add (hr.add hd)
  rw [zero_add] at h
  refine h.mono fun p n => ?_
  unfold shiftedGap
  split
  · exact zero_le
  next ht => exact add_le_add le_rfl (settle dep la c hk q j last p n ht)

include hk in
/-- Retain a measurable upper bound at every horizon for each
speaker. This lets several deadlines use the same capture history
without assuming independent failures or a measurable first reply. -/
theorem playback_gap_rate [Fintype H] (j : Fin R) :
    PrefixCharge dep (initialGap dep la c q j)
      (routeAt dep la c q pairs j + delayAt dep la c q pairs j) := by
  have he : shiftedGap dep la c q j false = initialGap dep la c q j := by
    funext p n
    simp only [shiftedGap,Bool.false_eq_true,false_and,ite_false]
  have h := shifted_gap_rate dep la c hk q pairs j false
  rwa [he,shiftedRoute,ite_eq_right Bool.false_ne_true] at h

end FailureRate

section LastRoute
variable (j : Fin R) (g s z limit : ℝ)

/-- Deduction in sender seconds. Even when the admission gate
excludes a path entirely, the last deadline's radius z stays
reserved. -/
def routeDeduction (p : U) : ℝ :=
  min (s-z) (effectiveCredit dep (dep.host j) (s-z) limit p)

private def recovered (p : U) : ℝ≥0∞ :=
  let a := routeDeduction dep j s z limit p
  if covered dep j g p then ENNReal.ofReal ((s+s-a)*a) else 0

/-- Remaining squared radius above z on the static tail, converted
to physical seconds squared. -/
def unpaidRoute (p : U) : ℝ≥0∞ :=
  let a := routeDeduction dep j s z limit p
  if covered dep j g p then ENNReal.ofReal (E^2 * ((s-a)^2 - z^2)) else 0

omit support in
private theorem deduction_meas :
    Measurable (routeDeduction dep j s z limit) :=
  measurable_const.min (effectiveCredit_measurable dep (dep.host j) _ _)

omit support in
private theorem remaining_meas : Measurable (unpaidRoute dep j g s z limit) := by
  have ha := deduction_meas dep j s z limit
  exact Measurable.ite (covered_measurable dep j g)
    ((((measurable_const.sub ha).pow_const 2).sub_const _).const_mul _).ennreal_ofReal
    measurable_const

private theorem deduction_mem (hs : z ≤ s) (p : U) :
    routeDeduction dep j s z limit p ∈ Set.Icc 0 (s-z) :=
  ⟨le_min (sub_nonneg.mpr hs) (effectiveCredit_nonneg dep _ (sub_nonneg.mpr hs) _ p),
    min_le_left ..⟩

private theorem short_saving (hz : 0 ≤ z) (hs : z ≤ s) (hl : g ≤ limit) (p : U)
    (hp : baseRtt (extractHyper p.1) dep.sender (dep.host j) ≤ g) :
    let a := routeDeduction dep j s z limit p
    (s+s-a)*a ≤ s*g := by
  intro a
  have ha : 0 ≤ a := (deduction_mem dep j s z limit hs p).1
  have hb : a ≤ g/2 := by
    refine (min_le_right ..).trans ?_
    rw [effectiveCredit,ite_eq_right (not_lt.mpr (hp.trans hl))]
    unfold propagationCredit
    dsimp only
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) (Real.exp_pos _).le).trans ?_
    exact (mul_le_of_le_one_left (div_nonneg (PathSample.baseRtt_nonneg ..) (by norm_num))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr maxClockLogRate_pos.le))).trans
        (div_le_div_of_nonneg_right hp (by norm_num))
  calc
    _ ≤ (s+s)*a := mul_le_mul_of_nonneg_right (sub_le_self _ ha) ha
    _ ≤ (s+s)*(g/2) := mul_le_mul_of_nonneg_left hb (add_nonneg (hz.trans hs) (hz.trans hs))
    _ = _ := by ring

/-- The shorter direction can depend on the RTT. Remove an upper
bound for the entire short-route contribution before using the
full-prior estimate on the complementary event. -/
private theorem recovered_integral (hr : dep.host j ≠ dep.sender) (hg : 0 < g)
    (hz : 0 ≤ z) (hs : z ≤ s) (hl : g ≤ limit) (pairs : ℕ) :
    ENNReal.ofReal (tailSaving s g (routePass Real.pi g pairs)
      (gatedClockSaving Real.pi s z limit pairs)) ≤
        ∫⁻ p, recovered dep j g s z limit p ∂μ := by
  let A := {θ : HyperSpace H R | baseRtt (extractHyper θ) dep.sender (dep.host j) ≤ g}
  let short := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hA := route_pass (R := R) (Ne.symm hr) g pairs
  have hm : Measurable short := measurable_const.indicator hA.measurable
  have hp : (∫⁻ p : U, short p.1 ∂μ) ≤ ENNReal.ofReal (routePass Real.pi g pairs) := by
    rw [lintegral_unified_fst hm,lintegral_indicator hA.measurable,setLIntegral_one,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hA.bound
  have hn := mul_nonneg (hz.trans hs) hg.le
  change ENNReal.ofReal (max 0 (_ - s*g*routePass Real.pi g pairs)) ≤ _
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_max,ENNReal.ofReal_sub _
    (mul_nonneg hn hA.nonneg),tsub_le_iff_right,ENNReal.ofReal_mul hn]
  refine (gatedClockSaving_le dep (dep.host j) hz hs (hg.trans_le hl)
    (fun _ => Ne.symm hr) pairs).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right hp _))
  have hb : Measurable fun p : U => ENNReal.ofReal (s*g) * short p.1 :=
    measurable_const.mul (hm.comp measurable_fst)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ hb]
  refine lintegral_mono fun p => ?_
  by_cases h : p.1 ∈ A
  · rw [show short p.1 = 1 from Set.indicator_of_mem h _,mul_one]
    exact le_add_left (ENNReal.ofReal_le_ofReal (short_saving dep j g s z limit hz hs hl p h))
  have hc : covered dep j g p := ⟨hr,lt_of_not_ge h⟩
  simp only [recovered,ite_eq_left hc]
  exact le_add_right le_rfl

private theorem remaining_add (hr : dep.host j ≠ dep.sender) (hz : 0 ≤ z) (hs : z ≤ s)
    (p : U) :
    unpaidRoute dep j g s z limit p +
        ENNReal.ofReal (E^2) * recovered dep j g s z limit p =
      ENNReal.ofReal ((E*s)^2 - (E*z)^2) * baseTail dep j g p 0 := by
  obtain ⟨ha,hb⟩ := deduction_mem dep j s z limit hs p
  let a := routeDeduction dep j s z limit p
  have h₁ : 0 ≤ (s-a)^2-z^2 := sub_nonneg.mpr
    (pow_le_pow_left₀ hz (le_sub_comm.mpr hb) 2)
  have h₂ : 0 ≤ (s+s-a)*a := mul_nonneg (sub_nonneg.mpr
    (hb.trans ((sub_le_self _ hz).trans (le_add_of_nonneg_right (hz.trans hs))))) ha
  simp only [unpaidRoute,recovered,covered,ne_eq,hr,not_false_eq_true,true_and,baseTail]
  split
  · rw [mul_one,← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) h₁) (mul_nonneg (sq_nonneg _) h₂)]
    congr 1
    ring
  rw [mul_zero,mul_zero,add_zero]

private theorem remaining_integral (hr : dep.host j ≠ dep.sender) (hg : 0 < g)
    (hz : 0 ≤ z) (hs : z ≤ s) (hl : g ≤ limit) (pairs : ℕ) :
    (∫⁻ p, unpaidRoute dep j g s z limit p ∂μ) ≤
      ENNReal.ofReal (max 0 (((E*s)^2 - (E*z)^2) * Transit.routeTail Real.pi g pairs -
        E^2 * tailSaving s g (routePass Real.pi g pairs)
          (gatedClockSaving Real.pi s z limit pairs))) := by
  have hx := sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hz)
    (mul_le_mul_of_nonneg_left hs (Real.exp_pos maxClockLogRate).le) 2)
  have ht : 0 ≤ tailSaving s g (routePass Real.pi g pairs)
      (gatedClockSaving Real.pi s z limit pairs) := le_max_left ..
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_max,
    ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) ht),
    ENNReal.ofReal_mul hx,ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) ?_
  refine (add_le_add le_rfl (mul_le_mul_right
    (recovered_integral dep j g s z limit hr hg hz hs hl pairs) _)).trans ?_
  refine le_trans ?_ (mul_le_mul_right (baseTail_integral dep j hr hg pairs) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (remaining_meas dep j g s z limit),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (lintegral_congr (remaining_add dep j g s z limit hr hz hs)).le

end LastRoute

section Moment
variable (pairs : ℕ)

def reserved (p : U) (j : Fin R) (n : ℕ) :=
  max (width dep la c kn p j n) (radius cfg tp j (cost))

local notation "basis" r:max => energy cfg tp r (cost)
local notation "plans" => List (PlaybackPlan dep la c kn)
local notation "actual" p:max j:max n:max =>
  ENNReal.ofReal ((E * width dep la c kn p j n)^2)
local notation "upper" j:max => radius cfg tp j B
local notation "startAt" j:max => radius cfg tp j (cost)
local notation "limitAt" j:max => max (gateAt j) (baseRttCeiling B kn.maxReplyLag)

private def shiftedPayment (j : Fin R) (last : Bool) (x : ℝ) (p : U) (n : ℕ) :=
  ENNReal.ofReal (x / q.margin^2) * ENNReal.ofReal (reading dep la c kn j p n ^ 2) +
    ENNReal.ofReal x * (if (W p).source.capture n ≤ (W p).source.capture q.shift then 1 else 0) +
    ENNReal.ofReal x * earlier q.shift (shiftedGap dep la c q j last) p n

def finalCharge (j : Fin R) (p : U) (_ : ℕ) :=
  unpaidRoute dep j (gateAt j) (upper j) (startAt j) (limitAt j) p

private def payment (j : Fin R) (last : Bool) (x : ℝ) (p : U) (n : ℕ) :=
  if last then shiftedPayment dep la c q j last x p n + finalCharge dep la c q j p n
  else shiftedPayment dep la c q j last x p n

def layerAt (j : Fin R) (x : ℝ) (last : Bool := false) :=
  let rms := lateRms cfg tp C Real.pi pairs j
  let routes := routeAt dep la c q pairs j
  let delays := delayAt dep la c q pairs j
  if last then finalLayer x q.margin rms routes delays (tailPrice dep j (gateAt j) pairs)
    (finalRoute cfg tp j Real.pi d (gateAt j) pairs)
  else playbackLayer x q.margin rms routes delays

include hk in
private theorem shifted_payment_rate [Fintype H] (j : Fin R) (last : Bool) {x : ℝ} (hx : 0 ≤ x) :
    PrefixCharge dep (shiftedPayment dep la c q j last x)
      (playbackLayer x q.margin (lateRms cfg tp C Real.pi pairs j)
        (shiftedRoute dep la c q pairs j last) (delayAt dep la c q pairs j)) := by
  have hm := (Charge.of_sq (reading_bound dep la c hk j pairs)
    (reading_measurable dep la c j)).scale (div_nonneg hx (sq_nonneg q.margin))
  have hf := (prefix_free dep ((unifiedWorld_measurableWorld dep).capture q.shift)).scale hx
  have hr := shifted_gap_rate dep la c hk q pairs j last
  have hb := (earlier_rate dep q.shift hr).scale hx
  have h := (PrefixCharge.ofCharge (hm.add hf)).add hb
  rw [mul_zero,add_zero] at h
  have ha := (settled_rate dep la c hk q pairs j last).nonneg
  have hd : 0 ≤ delayAt dep la c q pairs j :=
    (windowDelay_charge dep la c kn hk (fun _ => d) (fun r => (q.budget r).gate) q.packet q.jitter
      (fun _ => q.deadline_pos) q.jitter_nonneg q.packet_nonneg pairs q.budget j).nonneg
  rw [playbackLayer,playbackMoment,maxClockLogRateK_eq]
  change PrefixCharge dep _ (x / (q.margin * q.margin) *
    (lateRms cfg tp C Real.pi pairs j * lateRms cfg tp C Real.pi pairs j) +
    x * (E * E * (max 0 (shiftedRoute dep la c q pairs j last) + max 0 (delayAt dep la c q pairs j))))
  rwa [← sq,← sq,max_eq_right ha,max_eq_right hd]

omit support in
include hk in
private theorem ordinary_eq (j : Fin R) (ds : List ℝ) :
    initialEnergy cfg tp j (d :: ds) = basis j := by
  rw [initialEnergy]
  apply min_eq_right
  rw [energy_eq,energy_eq]
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
    (radius_nonneg dep la c hk j (price_nonnegative dep la c hk q.deadline_pos.le)))
    (mul_le_mul_of_nonneg_left (radius_mono dep la c j q.admitted) (Real.exp_pos _).le) 2

include hk in
/-- A static tail uses the original source durations. The same
admission cap and directional credit apply to every frame. -/
theorem finalCharge_rate (j : Fin R) :
    Charge dep (finalCharge dep la c q j) (finalRoute cfg tp j Real.pi d (gateAt j) pairs) := by
  by_cases hr : dep.host j = dep.sender
  · have he : finalCharge dep la c q j = fun _ _ => ENNReal.ofReal 0 := by
      funext p n
      rw [finalCharge,unpaidRoute,ite_eq_right (fun h => h.1 hr),ENNReal.ofReal_zero]
    rw [he,finalRoute,ite_eq_left (show (cfg).host j = (cfg).sender from hr)]
    exact Charge.const le_rfl
  have hz := radius_nonneg dep la c hk j (price_nonnegative dep la c hk q.deadline_pos.le)
  have hs := radius_mono dep la c (kn := kn) j q.admitted
  have hi := remaining_integral dep j (gateAt j) (upper j) (startAt j) (limitAt j)
    hr (test j).positive hz hs (le_max_left ..) pairs
  have hx : increment cfg tp j d [] = (E * upper j)^2 - (E * startAt j)^2 := by
    rw [increment,ordinary_eq dep la c hk q j,initialEnergy,energy_eq,energy_eq]
    exact max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hz)
      (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le) 2))
  rw [finalRoute,ite_eq_right (show (cfg).host j ≠ (cfg).sender from hr),hx,maxClockLogRateK_eq]
  refine ⟨le_max_left ..,fun _ => remaining_meas dep j _ _ _ _,?_⟩
  exact (longRun_accruedFrames_const_le dep
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)).trans (by simpa only [sq] using! hi)

include hk in
/-- For any admissible plan the last increment costs no more
than charging all failures on the shifted grid. The comparison
keeps the proof parameters and the receiver fixed. -/
theorem finalLayer_le [Fintype H] (j : Fin R) :
    let x := increment cfg tp j d []
    layerAt dep la c q pairs j x true ≤ layerAt dep la c q pairs j x false := by
  intro x
  let t := tailPrice dep j (gateAt j) pairs
  let r := routeAt dep la c q pairs j
  let a := delayAt dep la c q pairs j
  let f := finalRoute cfg tp j Real.pi d (gateAt j) pairs
  have hx : 0 ≤ x := le_max_left ..
  have ht : 0 ≤ t := (tail_rate dep j (test j).positive pairs).nonneg
  have hr : 0 ≤ r - t := (settled_rate dep la c hk q pairs j true).nonneg
  have hf : f ≤ x * t := by
    unfold f finalRoute t tailPrice
    by_cases hj : dep.host j = dep.sender
    · rw [ite_eq_left (show (cfg).host j = (cfg).sender from hj),ite_eq_left hj,mul_zero]
      exact le_rfl
    rw [ite_eq_right (show (cfg).host j ≠ (cfg).sender from hj),ite_eq_right hj]
    refine max_le (mul_nonneg hx (Transit.routeTail_nonneg ..)) (sub_le_self _ ?_)
    exact mul_nonneg (mul_self_nonneg _) (le_max_left ..)
  have he := Real.one_le_exp maxClockLogRate_pos.le
  have h := hf.trans (le_mul_of_one_le_left (mul_nonneg hx ht)
    (one_le_mul_of_one_le_of_one_le he he))
  let m := lateRms cfg tp C Real.pi pairs j
  let w := x / (q.margin * q.margin) * (m*m)
  simp only [layerAt,Bool.false_eq_true,ite_false,ite_true,finalLayer,playbackLayer,
    playbackMoment,maxClockLogRateK_eq]
  change w + x * (E * E * (max 0 (r-t) + max 0 a)) + f ≤
    w + x * (E * E * (max 0 r + max 0 a))
  rw [max_eq_right hr,max_eq_right (ht.trans (sub_nonneg.mp hr))]
  exact (add_le_add le_rfl h).trans_eq (by ring)

include hk in
private theorem payment_rate [Fintype H] (j : Fin R) (last : Bool) {x : ℝ} (hx : 0 ≤ x) :
    PrefixCharge dep (payment dep la c q j last x) (layerAt dep la c q pairs j x last) := by
  have hs := shifted_payment_rate dep la c hk q pairs j last hx
  cases last
  · exact hs
  exact hs.add (PrefixCharge.ofCharge (finalCharge_rate dep la c hk q pairs j))

include hk in
private theorem final_width (j : Fin R) (p : U) (n : ℕ) (hr : dep.host j ≠ dep.sender) :
    width dep la c kn p j n ≤ upper j -
      routeDeduction dep j (upper j) (startAt j) (limitAt j) p := by
  have hz := radius_nonneg dep la c hk j (price_nonnegative dep la c hk q.deadline_pos.le)
  have h₀ : 0 ≤ upper j - routeDeduction dep j (upper j) (startAt j) (limitAt j) p :=
    hz.trans (le_sub_comm.mpr (min_le_left ..))
  by_cases hp : PlaysFrame ((S).plays (W p) la j) n
  · obtain ⟨k,x,y,hx,_⟩ := hp
    have hadm : tightInGate dep la c kn j p.1 := by
      by_contra h
      rw [unifiedTightSolution_plays_none_of_not_inGate dep la c kn p j h k] at hx
      contradiction
    have hg : baseRtt (extractHyper p.1) dep.sender (dep.host j) ≤ limitAt j := by
      apply le_max_of_le_right
      rw [baseRttCeiling_real]
      exact ((tightInGate_iff_rtt dep la c kn j p.1).mp hadm).resolve_left hr
    refine (min_le_left ..).trans (max_le h₀ (sub_le_sub (rawWidth_mem dep la c hk p j n).2 ?_))
    rw [routeDeduction,effectiveCredit,ite_eq_right (not_lt.mpr hg)]
    exact min_le_right ..
  rw [uncovered_width dep la c p j hp]
  exact h₀

include hk in
private theorem final_paid (j : Fin R) (p : U) (n : ℕ) (hc : covered dep j (gateAt j) p) :
    actual p j n ≤ ENNReal.ofReal (basis j) + finalCharge dep la c q j p n := by
  have h₀ := (width_mem dep la c hk p j n).1
  have h := final_width dep la c hk q j p n hc.1
  rw [energy_eq,finalCharge,unpaidRoute,ite_eq_left hc]
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le h₀)
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) 2)).trans ?_
  refine le_trans ?_ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

include hk in
private theorem actual_le (p : U) (j : Fin R) (n : ℕ) {x : ℝ}
    (h : width dep la c kn p j n ≤ radius cfg tp j x) :
    actual p j n ≤ ENNReal.ofReal (energy cfg tp j x) := by
  have hw := width_mem dep la c hk p j n
  rw [energy_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hw.1)
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) 2)

include hk in
private theorem on_time_or_paid [Fintype H] (j : Fin R) (last : Bool) (p : U) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    actual p j n ≤ ENNReal.ofReal (basis j) + payment dep la c q j last x p n ∨
      ENNReal.ofReal x ≤ payment dep la c q j last x p n := by
  by_cases hc : last ∧ covered dep j (gateAt j) p
  · left
    rw [payment,ite_eq_left hc.1]
    exact (final_paid dep la c hk q j p n hc.2).trans (add_le_add le_rfl (le_add_left le_rfl))
  have hs : shiftedPayment dep la c q j last x p n ≤ payment dep la c q j last x p n := by
    unfold payment
    split
    · exact le_add_right le_rfl
    exact le_rfl
  by_cases hn : q.shift ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    by_cases hb : reading dep la c kn j p (i+q.shift) ≤ q.margin
    · rcases lt_or_ge (initialGap dep la c q j p i) 1 with hg | hg
      · exact .inl (le_add_right (actual_le dep la c hk p j _ (width_on_time dep la c hk q p j i hb hg)))
      right
      refine le_trans ?_ hs
      rw [shiftedPayment,earlier,ite_eq_left hn,Nat.add_sub_cancel,shiftedGap,ite_eq_right hc]
      exact le_add_left (le_mul_of_one_le_right zero_le hg)
    right
    have hpos := sq_pos_of_pos q.margin_pos
    refine le_trans ?_ hs
    rw [shiftedPayment]
    refine le_add_right (le_add_right ?_)
    rw [← ENNReal.ofReal_mul (div_nonneg hx hpos.le)]
    exact ENNReal.ofReal_le_ofReal ((div_mul_cancel₀ _ hpos.ne').ge.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.margin_pos.le (le_of_not_ge hb) 2)
        (div_nonneg hx hpos.le)))
  right
  refine le_trans ?_ hs
  rw [shiftedPayment,ite_eq_left ((W p).source.capture_strictMono.monotone (le_of_not_ge hn)),mul_one]
  exact le_add_right (le_add_left le_rfl)

private def payments (j : Fin R) : plans → U → ℕ → ℝ≥0∞
  | [] => fun _ _ => 0
  | a :: rest => fun p n =>
    payment dep la c a j rest.isEmpty (increment cfg tp j a.deadline (rest.map PlaybackPlan.deadline)) p n +
      payments j rest p n

def layersAt (j : Fin R) : plans → ℝ
  | [] => 0
  | a :: rest => layerAt dep la c a pairs j
      (increment cfg tp j a.deadline (rest.map PlaybackPlan.deadline)) rest.isEmpty + layersAt j rest

include hk in
private theorem payments_rate [Fintype H] (j : Fin R) (qs : plans) :
    PrefixCharge dep (payments dep la c j qs) (layersAt dep la c pairs j qs) := by
  induction qs with
  | nil =>
    simpa only [payments,layersAt,ENNReal.ofReal_zero] using
      PrefixCharge.ofCharge (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | cons a rest ih =>
    rw [payments,layersAt]
    exact (payment_rate dep la c hk a pairs j rest.isEmpty (le_max_left ..)).add ih

include hk in
/-- Stop at the first successful deadline. Failure pays only the
increase to the next radius, including the final jump to the cap. -/
private theorem frame_paid [Fintype H] (j : Fin R) (p : U) (n : ℕ) (qs : plans) :
    actual p j n ≤ ENNReal.ofReal (initialEnergy cfg tp j (qs.map PlaybackPlan.deadline)) +
      payments dep la c j qs p n := by
  induction qs with
  | nil =>
    rw [List.map_nil,initialEnergy]
    exact le_add_right (actual_le dep la c hk p j n (width_mem dep la c hk p j n).2)
  | cons a rest ih =>
    let ds := rest.map PlaybackPlan.deadline
    have hx : 0 ≤ increment cfg tp j a.deadline ds := le_max_left ..
    rw [List.map_cons,payments,← add_assoc]
    rcases on_time_or_paid dep la c hk a j rest.isEmpty p n hx with h|h
    · rw [ordinary_eq dep la c hk a j]
      exact le_add_right h
    exact ih.trans (add_le_add ((next_le_first_add_increment dep la c (kn := kn) j
      a.deadline ds).trans (add_le_add le_rfl h)) le_rfl)

variable (rest : List (PlaybackPlan dep la c kn))

/-- The first radius and all remaining increments for one speaker.
The list is fixed before drawing the world. -/
def playbackPriceAt (j : Fin R) := basis j + layersAt dep la c pairs j (q :: rest)

def playbackPrice := speakerMean (playbackPriceAt dep la c q pairs rest)

include hk in
private theorem reserved_charge [Fintype H] (j : Fin R) :
    PrefixCharge dep (fun p n => ENNReal.ofReal ((E * reserved dep la c q p j n)^2))
      (playbackPriceAt dep la c q pairs rest j) := by
  have hb : 0 ≤ basis j := by rw [energy_eq]; exact sq_nonneg _
  refine ((PrefixCharge.ofCharge (Charge.const (dep := dep) hb)).add
    (payments_rate dep la c hk pairs j (q :: rest))).mono ?_
  intro p n
  have ht := frame_paid dep la c hk j p n (q :: rest)
  rw [List.map_cons,ordinary_eq dep la c hk q j] at ht
  unfold reserved
  rcases le_total (width dep la c kn p j n) (radius cfg tp j (cost)) with hu|hu
  · rw [max_eq_right hu,energy_eq]
    exact le_add_right le_rfl
  rw [max_eq_left hu]
  exact ht

include hk in
/-- The actual clock width before the listener-count discount. A single
speaker may still pay for latency and for deviation from the target. -/
theorem playback_width_bound [Fintype H] (j : Fin R) :
    FrameBound dep (fun p n => E * width dep la c kn p j n)
      (Real.sqrt (playbackPriceAt dep la c q pairs rest j)) := by
  have h := reserved_charge dep la c hk q pairs rest j
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt h.nonneg]
  refine (h.mono (g := fun p n => actual p j n) ?_).bound
  intro p n
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
    (mul_nonneg (Real.exp_pos _).le (width_mem dep la c hk p j n).1)
    (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.exp_pos _).le) 2)

include hk in
theorem playback_moment [Fintype H] (hR : 0 < R) :
    0 ≤ playbackPrice dep la c q pairs rest ∧ ProbeBand.widthMoment dep (reserved dep la c q) ≤
      ENNReal.ofReal (playbackPrice dep la c q pairs rest) := by
  have h := PrefixCharge.mean hR (reserved_charge dep la c hk q pairs rest)
  refine ⟨h.nonneg,(h.mono (g := fun p n =>
    ENNReal.ofReal ((ProbeBand.rms fun j => E * reserved dep la c q p j n)^2)) ?_).bound⟩
  intro p n
  rw [ProbeBand.rms_sq_eq hR]

include hk in
private theorem reserve_le (p : U) (j : Fin R) (i : ℕ) :
    ENNReal.ofReal ((E * sharedWidth dep la c kn p j i)^2) +
      (if PlaysFrame ((S).plays (W p) la j) i then 0 else ENNReal.ofReal (basis j)) ≤
      ENNReal.ofReal ((E * reserved dep la c q p j i)^2) := by
  rw [energy_eq dep j]
  unfold reserved
  split
  · rw [add_zero]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (sharedWidth_mem dep la c hk p j i).1)
      (mul_le_mul_of_nonneg_left ((sharedWidth_mem dep la c hk p j i).2.trans
        (le_max_left ..)) (Real.exp_pos _).le) 2)
  next h =>
    rw [sharedWidth,uncovered_width dep la c p j h,mul_zero,mul_zero,
      zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,zero_add,
      max_eq_right (radius_nonneg dep la c hk j (price_nonnegative dep la c hk q.deadline_pos.le))]

end Moment

section Cost
variable [Fintype H] (pairs : ℕ) (rest : List (PlaybackPlan dep la c kn))
local notation "bill" => reservedTimingRate dep la c kn pairs (playbackPriceAt dep la c q pairs rest)

/-- A bound on the implemented controller. It remains a coarse
finiteness bound even when the clock allowance improves. -/
def playbackUpper (z : ℝ) : ℝ≥0∞ :=
  min (Coverage.evaluated dep la c kn pairs z) (Coverage.jointWith dep la c kn (bill))

include hk in
private theorem playback_timing (hR : 0 < R) :
    UnplayedTiming dep la c kn (rep) (bill) := by
  have hx := Coverage.skipShares_spec hk.speedBound_nonneg hk.speedBound_lt_one
    (unplayedRoom_bounds dep la c hk ⟨0,hR⟩).1
  obtain ⟨hn,hm⟩ := playback_moment dep la c hk q pairs rest hR
  exact reserved_timing_bound dep la c hk pairs hR
    (mul_nonneg (add_nonneg hx.first hx.second) c.missed.coe_nonneg)
    (fun j => energy cfg tp j (cost)) q.reserve (reserved dep la c q) hn hm
    (playback_width_bound dep la c hk q pairs rest) (reserve_le dep la c hk q)

include hk in
theorem controller_le_playback (hR : 0 < R) {z : ℝ} (hz : 0 < z) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ playbackUpper dep la c q pairs rest z :=
  le_min (Coverage.controller_le_evaluated dep la c hk pairs hR hz)
    (Coverage.controller_le_jointWith dep la c hk hR (playback_timing dep la c hk q pairs rest hR))

include hk in
theorem silence_le_playback (hR : 0 < R) (z : ℝ) :
    (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure (W) la c ≤
      playbackUpper dep la c q pairs rest z :=
  le_min (Coverage.silence_le_evaluated dep la c hk pairs hR z)
    (le_add_right (unified_silence_avgExpectedCost_le dep la c))

include hk in
/-- All accumulated Bellman losses under the full law, with the
same device and network comparator as the coverage bound. -/
theorem playback_losses_le (clip : ℝ≥0) (hR : 0 < R) {x z : ℝ} (hx : 0 < x)
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound C)) :
    limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      playbackUpper dep la c q pairs rest x - deviceFloor dep la c kn.speedBound z pairs := by
  have h := (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs).trans
    (controller_le_playback dep la c hk q pairs rest hR hx)
  exact ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (((le_add_right le_rfl).trans h).trans
      ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))))) h

/-- Joint cap on the settled part of `betweenLoss`. Retain the actual
excess service cost when it improves on the uniform playback bound. -/
def playbackBetween (z : ℝ) : ℝ≥0∞ :=
  min (settledRate dep la c hk pairs) (min (playbackUpper dep la c q pairs rest z)
    ((bill) + (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
      serviceExcessRate dep la c (kn := kn))))

/-- Every newly settled crossing, change of speed and excess miss is
charged at most once over the entire sequence of sender handovers. -/
theorem settledBetween_le_playback (clip : ℝ≥0) (n : ℕ → ℕ) (hR : 0 < R) {z : ℝ} (hz : 0 < z) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop ≤
      playbackBetween dep la c hk q pairs rest z := by
  refine le_min (settledBetween_rate dep la c clip hk n hR pairs)
    ((settledBetween_le_receiver dep la c clip hk n).trans (le_min ?_ ?_))
  · refine le_trans ?_ (controller_le_playback dep la c hk q pairs rest hR hz)
    refine limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun p => ?_) _)
    change receiverPrefix dep la c (kn := kn) t p ≤
      (W p).accruedCost ((S).plays (W p) la) c t
    rw [receiverPrefix,serviceExcess,World.accruedCost]
    exact add_le_add le_rfl (tsub_le_self ..)
  refine Pace.physical_add_le dep la c hk (a := (bill)) ?_
    (serviceExcess dep la c (kn := kn))
  obtain ⟨f,hm,hf,hr⟩ := playback_timing dep la c hk q pairs rest hR
  exact ⟨f,hm,fun p t => (le_add_right le_rfl).trans (hf p t (capture_end dep p t)),hr⟩

/-- Keep the unsettled receiver decisions, sender and continuation
terms when comparing with any admissible network policy. -/
theorem excess_le_playback (hR : 0 < R) {z : ℝ} (hz : 0 < z)
    {Msg : Type} {τ : CodedSolution H R Msg} (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
        playbackBetween dep la c hk q pairs rest z) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_remaining dep la c l j hk true)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (settledBetween_le_playback dep la c hk q pairs rest l _ hR hz))

/-- Substitute the reference motion estimate for the actual excess
miss rate in the comparison with any admissible causal policy. Keep
both earlier caps, including the uniform playback estimate. -/
theorem excess_le_motion (hR : 0 < R) {z step : ℝ} (hz : 0 < z) (hs : 0 < step)
    (guide : U → Fin R → ℕ → Option (ℝ × ℝ))
    {Msg : Type} {τ : CodedSolution H R Msg} (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
        min (settledRate dep la c hk pairs) (min (playbackUpper dep la c q pairs rest z)
          ((bill) + (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
            (c.missed * servicePriceRate dep (Service.motionMutes dep la c hk step guide) +
              Pace.jumpRate dep la c kn))))) atTop := by
  refine (excess_le_playback dep la c hk q pairs rest hR hz hτ).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => add_le_add le_rfl ?_))
  exact min_le_min le_rfl (min_le_min le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (Service.serviceExcessRate_le_motion dep la c hk step guide hs))))

/-- Use the better of the two offer counts at each speaker's cutoff
in the settled part of `betweenLoss`. The remaining decisions and the
other three charges keep their existing bounds. -/
theorem excess_le_recovery (hR : 0 < R) {z step : ℝ} (hz : 0 < z) (hs : 0 < step)
    (guide : U → Fin R → ℕ → Option (ℝ × ℝ))
    {Msg : Type} {τ : CodedSolution H R Msg} (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c - τ.leastExpectedCost unifiedMeasure (W) la c ≤
      liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
        min (settledRate dep la c hk pairs) (min (playbackUpper dep la c q pairs rest z)
          ((bill) + (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
            (c.missed * servicePriceRate dep (Service.combinedMutes dep la c hk step guide) +
              Pace.jumpRate dep la c kn))))) atTop := by
  refine (excess_le_playback dep la c hk q pairs rest hR hz hτ).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => add_le_add le_rfl ?_))
  exact min_le_min le_rfl (min_le_min le_rfl (add_le_add le_rfl (add_le_add le_rfl
    (Service.serviceExcessRate_le_combined dep la c hk step guide hs))))

end Cost
end Unisono.Solutions.Tight.Bellman.ProbeGrid
