-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeNoise
public import Unisono.Solutions.Adaptive.UnifiedTightPhysical
import Unisono.Bellman.Forward
import Unisono.Solutions.Adaptive.UnifiedTightMoments
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightProbCore

/-!
# Pricing repeated private extremes at the actual probe deadlines

Align a grid to the capture of each frame. Every failed probe interval contains
a whole run on that grid. Charge runs with few bounded private draws
to the binomial tail. Optionally also charge runs with every bounded
attempt in one short block. The rest need disjoint failures with
bounded draws and the required separation. Each deadline pays its own
increment in the receiver's squared clock error.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)

/-- Left-align at the first grid point at or after the probe interval boundary.
The last attempt must end strictly before the right boundary. -/
theorem aligned {a y w s L : ℝ} (hL : 0 < L) (hs : L < s)
    (ha : a ≤ y) (hy : y + s ≤ a + w) :
    ∃ j : ℕ, j < ⌊w/L⌋₊ + 1 ∧ ∀ m : ℕ, m < ⌊s/L⌋₊ - 1 →
      y ≤ a + j*L + m*L ∧ a + j*L + m*L + L < y + s := by
  let j := ⌈(y-a)/L⌉₊
  have ht : y - a ≤ j*L := (div_le_iff₀ hL).mp (Nat.le_ceil _)
  have hb : (j : ℝ) < (y-a)/L + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ha) hL.le)
  have hu := mul_lt_mul_of_pos_right hb hL
  rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul] at hu
  refine ⟨j, Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hL).mpr ?_)),fun m hm => ?_⟩
  · linarith only [hs,hy,hu]
  have hm' : (m : ℝ) + 1 + 1 ≤ ⌊s/L⌋₊ := by exact_mod_cast (show m+1+1 ≤ ⌊s/L⌋₊ by omega)
  have hm'' := (le_div_iff₀ hL).mp (hm'.trans (Nat.floor_le (div_nonneg (hL.trans hs).le hL.le)))
  exact ⟨by linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hL.le],
    by linarith only [hm'',hu]⟩

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "W" => unifiedWorld dep p
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "rh" => Clock.read (World.clock (W) (dep.host r))
local notation "A" => tightSyncAgeCap dep la c r kn
local notation "lag" => tightSpeakerHardLatencyCap dep r kn

section Grid
variable (kn)

def anchor : ℝ := -(E * (E / dep.rate)) - A - span tp

omit pop support [DecidableEq H] in
theorem outputAge_eq : outputSyncAge cfg tp r = A := by
  rw [outputSyncAge,maxClockLogRateK_eq]
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num]
  rfl

omit pop support in
theorem remoteLag_eq (hr : dep.host r ≠ dep.sender) : remoteLag cfg tp r = lag := by
  rw [remoteLag,maxClockLogRateK_eq,tightSpeakerHardLatencyCap,ite_eq_right hr]
  change E * ((dep.speakerLead r + (cfg).outBlockDur r +
    ((1+1)*kn.maxLat + kn.lqrClampDur)) + (((1+1)+(physRateBoundK : ℝ))*kn.syncWin +
    ((1+1)*(cfg).capBufDur + 1/dep.rate))) = _
  ring

omit pop support in
theorem search_eq (hr : dep.host r ≠ dep.sender) :
    anchor dep la c kn r + searchSpan cfg tp r = E * lag + A := by
  rw [searchSpan,outputAge_eq dep la c kn r,remoteLag_eq dep la c kn r hr,maxClockLogRateK_eq,anchor]
  change -(E * (E / dep.rate)) - A - span tp +
    (E * (E / dep.rate) + (A + span tp) + (E * lag + A)) = _
  ring

/-- A run at any possible grid start for this frame. -/
def extremeRun (d : ℝ) (z : MarkBudget ℝ) (n : ℕ) : Prop :=
  ∃ j < starts cfg tp r d, windowBad dep la c kn p r n
    (anchor dep la c kn r + j * attemptSpan tp d) (attemptSpan tp d) z (attempts tp d)

private theorem meas_run [Fintype H] (d : ℝ) (z : MarkBudget ℝ) (n : ℕ) :
    MeasurableSet {ω | extremeRun dep la c kn ω r d z n} := by
  simp only [extremeRun,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun j => (MeasurableSet.const _).inter
    (measurable_windowBad dep la c kn r n _ _ _ _)

omit pop support in
include hk in
theorem span_ge {d : ℝ} (hd : 0 ≤ d) : (tp).tick ≤ attemptSpan tp d := by
  change (tp).tick ≤ (tp).tick + (roundTrip tp d + (tp).tick)
  rw [rtt_eq]
  have ht := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  have he := Real.one_le_exp maxClockLogRate_pos.le
  have hu := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le he he)
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq H] pop support in
private theorem noise_eq (d : ℝ) (z : MarkBudget ℝ) :
    noiseRisk cfg tp r d z = min 1 ((starts cfg tp r d : ℝ) *
      windowRisk z (attempts tp d)) := rfl

include hk in
theorem extremeRun_bound [Fintype H] {d : ℝ} {z : MarkBudget ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z.limit)
    (n : ℕ) {B : Set U} (hb : MeasurableSet B)
    (hp : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B) :
    μ (B ∩ {ω | extremeRun dep la c kn ω r d z n}) ≤
      μ B * ENNReal.ofReal (noiseRisk cfg tp r d z) := by
  let J := starts cfg tp r d
  let F (j : ℕ) := B ∩ {ω | windowBad dep la c kn ω r n
    (anchor dep la c kn r + j * attemptSpan tp d) (attemptSpan tp d) z (attempts tp d)}
  have h (j) : μ (F j) ≤
      μ B * ENNReal.ofReal (windowRisk z (attempts tp d)) :=
    windowBad_bound dep la c kn hk r n _ _ _ B hb hp (span_ge dep la c kn hk hd) hz _
  rw [noise_eq,ENNReal.ofReal_min,ENNReal.ofReal_one,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  calc
    _ ≤ μ (⋃ j ∈ range J, F j) := by
      apply measure_mono
      rintro ω ⟨hw,j,hj,hs⟩
      exact Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,hw,hs⟩
    _ ≤ ∑ j ∈ range J, μ (F j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range J,
        μ B * ENNReal.ofReal (windowRisk z (attempts tp d)) :=
      sum_le_sum fun j _ => h j
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_left_comm]

/-- Push forward by the frame weight itself. The event estimate for
each preimage then integrates against the exact random duration. -/
private theorem source_weighted (bad : ℕ → Set U) {q : ℝ}
    (hb : ∀ (n : ℕ) (B : Set U), MeasurableSet B →
      (∀ ω ω' : U, ω.1 = ω'.1 →
       (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B) →
      μ (B ∩ bad n) ≤ μ B * ENNReal.ofReal q) (n : ℕ) {f : U → ℝ≥0∞} (hm : Measurable f)
    (hs : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → f ω = f ω') :
    (∫⁻ ω in bad n, f ω ∂μ) ≤
      ENNReal.ofReal (q) * ∫⁻ ω, f ω ∂μ := by
  have h : ((μ).restrict (bad n)).map f ≤ ENNReal.ofReal q • (μ).map f := by
    refine Measure.le_iff.mpr fun s hms => ?_
    rw [Measure.map_apply hm hms,Measure.restrict_apply (hm hms),smul_apply,
      Measure.map_apply hm hms,smul_eq_mul,mul_comm]
    refine hb n _ (hm hms) ?_
    intro ω ω' he hw hmem
    change f ω' ∈ s
    rw [← hs ω ω' he hw]
    exact hmem
  have hi := lintegral_mono' h (le_refl (id : ℝ≥0∞ → ℝ≥0∞))
  rw [lintegral_map measurable_id hm,lintegral_smul_measure,lintegral_map measurable_id hm] at hi
  exact hi

/-- A probability bound uniform on events determined by the source and
the hyperparameters can be charged at the actual frame durations. -/
theorem sourceCharge_mul (bad : ℕ → Set U) {q : ℝ} (ht : 0 ≤ q)
    (hm : ∀ n, MeasurableSet (bad n))
    (hb : ∀ (n : ℕ) (B : Set U), MeasurableSet B →
      (∀ ω ω' : U, ω.1 = ω'.1 →
       (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B) →
      μ (B ∩ bad n) ≤ μ B * ENNReal.ofReal q) {f : U → ℕ → ℝ≥0∞} {x : ℝ} (hf : Charge dep f x)
    (hs : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → f ω = f ω') :
    Charge dep (fun ω n => (if ω ∈ bad n then 1 else 0) * f ω n) (q * x) := by
  refine ⟨mul_nonneg ht hf.nonneg,fun n =>
    (Measurable.ite (hm n) measurable_const measurable_const).mul (hf.meas n),?_⟩
  rw [ENNReal.ofReal_mul ht]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_of_nonneg_left hf.bound zero_le))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  let g (n : ℕ) (ω : U) :=
    let t := (unifiedWorld dep ω).source.capture
    if t n < T then f ω n * ENNReal.ofReal (t (n+1) - t n) else 0
  have hg (n) : Measurable (g n) := by
    have hc := (unifiedWorld_measurableWorld dep).capture
    exact Measurable.ite (measurableSet_lt (hc n) measurable_const)
      ((hf.meas n).mul ((hc (n+1)).sub (hc n)).ennreal_ofReal) measurable_const
  have he (ω : U) : (unifiedWorld dep ω).accruedFrames
      (fun n => (if ω ∈ bad n then 1 else 0) * f ω n) T =
        ∑' n, (bad n).indicator (g n) ω := by
    unfold World.accruedFrames
    refine tsum_congr fun n => ?_
    by_cases hp : ω ∈ bad n
    · rw [Set.indicator_of_mem hp]
      simp only [hp,ite_true,one_mul,g]
    rw [Set.indicator_of_notMem hp]
    simp only [hp,ite_false,zero_mul,ite_self]
  simp_rw [he]
  change (∫⁻ ω, ∑' n, (bad n).indicator (g n) ω ∂μ) ≤
    ENNReal.ofReal (q) * ∫⁻ ω, ∑' n, g n ω ∂μ
  rw [lintegral_tsum (fun n => ((hg n).indicator (hm n)).aemeasurable),
    lintegral_tsum (fun n => (hg n).aemeasurable),← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [lintegral_indicator (hm n)]
  refine source_weighted dep bad hb n (hg n) ?_
  intro ω ω' he hw
  unfold g
  rw [hs ω ω' he hw,hw]

end Grid

section Rate
variable (kn)

def extremeCharge (d : ℝ) (z : MarkBudget ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if extremeRun dep la c kn ω r d z n then 1 else 0

include hk in
/-- The packet test costs at most its private risk times any charge
determined by source timing and the hyperprior. Sum over precisely
the frames captured before the horizon, including their durations. -/
theorem extremeCharge_mul [Fintype H] {d : ℝ} {z : MarkBudget ℝ} (hd : 0 ≤ d)
    (hz : 0 ≤ z.limit) {f : U → ℕ → ℝ≥0∞} {x : ℝ} (hf : Charge dep f x)
    (hs : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → f ω = f ω') :
    Charge dep (fun ω n => extremeCharge dep la c kn r d z ω n * f ω n)
      (noiseRisk cfg tp r d z * x) := by
  have ht : 0 ≤ noiseRisk cfg tp r d z := by
    rw [noise_eq]
    exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (windowRisk_nonneg z _))
  let bad (n : ℕ) := {ω | extremeRun dep la c kn ω r d z n}
  have hm (n) : MeasurableSet (bad n) := meas_run dep la c kn r d z n
  exact sourceCharge_mul dep bad ht hm
    (fun n _ => extremeRun_bound dep la c kn hk r hd hz n) hf hs

include hk in
theorem extremeCharge_rate [Fintype H] {d : ℝ} {z : MarkBudget ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z.limit) :
    Charge dep (extremeCharge dep la c kn r d z) (noiseRisk cfg tp r d z) := by
  simpa only [ENNReal.ofReal_one,mul_one] using
    (extremeCharge_mul dep la c kn hk r hd hz (Charge.const zero_le_one) (fun _ _ _ _ => rfl))

end Rate

section Failure
variable (kn)

/-- A real ping fails despite bounded draws. If it arrives within
budget, the first reply has bounded draws and fails to make the
remaining deadline. There is no assumption on unrelated traffic. -/
def boundedFailure (δ x : ℝ) (z : MarkBudget ℝ) : Prop :=
  ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
    sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
    ¬extreme dep.sender (dep.host r) q z p ∧
    ∀ a, (W).network.deliver dep.sender (dep.host r) t q = some a → a-t ≤ δ →
      ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
        firstReplyTimer (unifiedTightSolution dep la c kn) (W) la (dep.host r) k j a ∧
        sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
        ¬extreme (dep.host r) dep.sender v z p ∧
        ∀ u, (W).network.deliver (dep.host r) dep.sender b v = some u → δ < (a-t) + (u-b)

/-- A timely ping and the peer's first response timer fit in the
same sender-clock interval, including the wait at the peer. -/
theorem reply_inside {d x t a b : ℝ} {q : ℕ} (hu : rs t ≤ x + (tp).tick)
    (ha : (W).network.deliver dep.sender (dep.host r) t q = some a) (hδ : a-t ≤ d)
    (hab : a ≤ b) (hb : rh b ≤ rh a + (tp).tick) :
    t ≤ a ∧ rs t ≤ rs b ∧ rs b ≤ x + attemptSpan tp d := by
  have hta := (W).network.reach_mem _ _ _ _ _ ha
  have htb := (hta.1.le.trans hta.2).trans hab
  have hab' : b ≤ a + E * (tp).tick := by
    have h := (unifiedWorld_clock_sub_bounds dep p (dep.host r) hab).1
    have h' := mul_le_mul_of_nonneg_left (show D * (b-a) ≤ (tp).tick by linarith only [h,hb])
      (Real.exp_pos maxClockLogRate).le
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h'
    linarith only [h']
  have hl := (unifiedWorld_clock_sub_bounds dep p dep.sender htb).2.trans
    (duration tp (t := t) (z := b) (δ := d) hab' (by rw [sub_self,add_zero]; exact hδ))
  refine ⟨hta.1.le.trans hta.2,((W).clock dep.sender).strictMono.monotone htb,?_⟩
  change rs b ≤ x + ((tp).tick + (roundTrip tp d + (tp).tick))
  linarith only [hu,hl]

theorem bounded_of_quiet {d x : ℝ} {z : MarkBudget ℝ} {n : ℕ}
    (hq : ¬noisy dep la c kn p r n x (attemptSpan tp d) z)
    (hf : failed dep la c kn p r d (rs ((W).source.capture n) + x)) :
    boundedFailure dep la c kn p r d (rs ((W).source.capture n) + x) z := by
  obtain ⟨k,t,q,ht,hu,hs,hf⟩ := hf
  refine ⟨k,t,q,ht,hu,hs,?_,?_⟩
  · exact fun he => hq (noisy_ping dep la c kn p r n x _ z
      (by linarith only [ht]) (by linarith only [hu]) hs he)
  intro a ha hδ
  obtain ⟨j,b,v,hj,hab,hb,hfirst,hs',hr⟩ := hf a ha
  refine ⟨j,b,v,hj,hab,hb,hfirst,hs',?_,hr⟩
  intro he
  obtain ⟨_,htb,hl⟩ := reply_inside dep la c kn p r hu ha hδ hab hb
  refine hq (noisy_reply dep la c kn p r n x _ z (by linarith only [ht])
    (by linarith only [hu]) hs ha hj hab hfirst ?_ ?_ hs' he)
  · linarith only [ht,htb]
  · linarith only [hl]

/-- More than k disjoint exchange intervals inside a single failed
probe interval, each with the indicated obstruction. The first and last starts
span at least width attempt lengths. The open left endpoint prevents
one transmission from serving two witnesses. -/
def failedCell (purpose : ProbeUse) (n : ℕ) (d : ℝ) (k width : ℕ) (P : ℝ → Prop) : Prop :=
  let now := rs ((W).source.capture n)
  ∃ (l : ℝ) (xs : Finset ℝ), searchLeft dep la c kn r purpose now ≤ l ∧
    l + probeWindow tp ≤ searchRight dep la c kn r purpose now ∧
    k < xs.card ∧
    (∃ x ∈ xs, ∃ y ∈ xs, x + width * attemptSpan tp d ≤ y) ∧
    (∀ x ∈ xs, ∀ y ∈ xs, x < y → x + attemptSpan tp d ≤ y) ∧
    ∀ x ∈ xs, l ≤ x ∧ x + attemptSpan tp d < l + probeWindow tp ∧ P x

theorem failedCell_map {purpose : ProbeUse} {n k width : ℕ} {d : ℝ} {P Q : ℝ → Prop}
    (h : failedCell dep la c kn p r purpose n d k width P)
    (hf : ∀ x, searchLeft dep la c kn r purpose (rs ((W).source.capture n)) ≤ x →
      x + attemptSpan tp d ≤ searchRight dep la c kn r purpose (rs ((W).source.capture n)) → P x → Q x) :
    failedCell dep la c kn p r purpose n d k width Q := by
  obtain ⟨l,xs,hl,hu,hk,hspan,hs,hp⟩ := h
  refine ⟨l,xs,hl,hu,hk,hspan,hs,fun x hx => ?_⟩
  obtain ⟨ha,hb,hx⟩ := hp x hx
  exact ⟨ha,hb,hf x (hl.trans ha) (hb.le.trans hu) hx⟩

include hk in
theorem outage_without_extremes (hr : dep.host r ≠ dep.sender) {d : ℝ} {z : MarkBudget ℝ} {n : ℕ}
    {purpose : ProbeUse} (hf : Fits tp d) (ho : outage dep la c kn p r purpose d n)
    (hn : ¬extremeRun dep la c kn p r d z n) :
    failedCell dep la c kn p r purpose n d z.maxQuiet z.cluster
      (fun x => boundedFailure dep la c kn p r d x z) := by
  let now := rs ((W).source.capture n)
  let L := attemptSpan tp d
  let a := anchor dep la c kn r
  have hL := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  obtain ⟨l,hl,hu,ho⟩ := ho
  -- The generic noise test needs only the common prefix, even
  -- when the playback history supplies a longer failed interval.
  have hsub := add_le_add_right (purpose.interval_ge tp) l
  have hu := hsub.trans hu
  obtain ⟨hl',hu'⟩ := search_contains dep la c kn r purpose now
  have h₁ : a ≤ l - now := by
    dsimp only [a,anchor]
    linarith only [hl'.trans hl]
  have h₂ : l - now + probeWindow tp ≤ a + searchSpan cfg tp r := by
    rw [search_eq dep la c kn r hr]
    linarith only [hu.trans hu']
  obtain ⟨j,hj,hfit⟩ := aligned hL hf.room h₁ h₂
  have hh : ¬windowBad dep la c kn p r n (a+j*L) L z (attempts tp d) := fun h => hn ⟨j,hj,h⟩
  obtain ⟨hcount,i,hi,b,hb,hib⟩ := windowBad_separation dep la c kn p r n (a+j*L) L z hh
  let slots := quiet dep la c kn p r n (a+j*L) L z (attempts tp d)
  let atSlot (m : ℕ) := now + (a + j*L + m*L)
  have mono : StrictMono atSlot := fun _ _ h =>
    add_lt_add_right (add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) hL) _) _
  refine ⟨l,slots.image atSlot,hl,hu,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ mono.injective]
    exact hcount
  · refine ⟨_,mem_image_of_mem atSlot hi,_,mem_image_of_mem atSlot hb,?_⟩
    have h : (i : ℝ) + z.cluster ≤ b := by exact_mod_cast hib
    dsimp only [atSlot,L]
    linarith only [mul_le_mul_of_nonneg_right h hL.le]
  · intro x hx y hy hxy
    obtain ⟨m,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have h : (m : ℝ) + 1 ≤ i := by exact_mod_cast (show m+1 ≤ i from mono.lt_iff_lt.mp hxy)
    dsimp only [atSlot]
    linarith only [mul_le_mul_of_nonneg_right h hL.le]
  intro x hx
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨hmt,hq⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := hfit m (mem_range.mp hmt)
  have hx : l ≤ atSlot m := by dsimp only [atSlot,L]; linarith only [hlo]
  have hx' : atSlot m + L < l + probeWindow tp := by dsimp only [atSlot,L]; linarith only [hhi]
  refine ⟨hx,hx',bounded_of_quiet dep la c kn p r hq (ho _ hx ?_)⟩
  change atSlot m + ((tp).tick + (roundTrip tp d + (tp).tick)) < _ at hx'
  simpa only [atSlot,now,add_assoc] using hx'.trans_le hsub

/-- The unpriced event still requires the whole outage at this deadline. -/
def filteredFailure (purpose : ProbeUse) (d : ℝ) (z : MarkBudget ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if extremeRun dep la c kn ω r d z n then 0 else remainingFailure dep la c kn r purpose d ω n

include hk in
theorem filteredFailure_witness (hr : dep.host r ≠ dep.sender) {d : ℝ} {z : MarkBudget ℝ} {n : ℕ}
    {purpose : ProbeUse} (hf : Fits tp d) (hp : filteredFailure dep la c kn r purpose d z p n ≠ 0) :
    baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ d ∧
    failedCell dep la c kn p r purpose n d z.maxQuiet z.cluster
      (fun x => boundedFailure dep la c kn p r d x z) := by
  unfold filteredFailure remainingFailure at hp
  split at hp
  · exact (hp rfl).elim
  next hn =>
    have extract {P : Prop} [Decidable P] (h : (if P then (1 : ℝ≥0∞) else 0) ≠ 0) : P := by
      by_contra hh
      exact h (ite_eq_right hh)
    have h := extract hp
    exact ⟨h.1,outage_without_extremes dep la c kn hk p r hr hf h.2 hn⟩

end Failure

section Admission

omit support in
private theorem tail_measurable (d : ℝ) : Measurable fun ω => baseTail dep r d ω 0 :=
  Measurable.ite (measurableSet_lt measurable_const
    ((measurable_baseRtt_hyper dep.sender (dep.host r)).comp measurable_fst))
    measurable_const measurable_const

omit support in
private theorem tail_mono (ω : U) {d cut : ℝ} (h : d ≤ cut) :
    baseTail dep r cut ω 0 ≤ baseTail dep r d ω 0 := by
  unfold baseTail
  split
  · next h' => rw [ite_eq_left (h.trans_lt h')]
  exact zero_le

theorem band_rate (hr : dep.host r ≠ dep.sender) {d : ℝ} (hd : 0 < d)
    (cut : ℝ) (pairs : ℕ) :
    Charge dep (fun ω _ => baseTail dep r d ω 0 - baseTail dep r cut ω 0)
      (pathBand Real.pi d cut pairs) := by
  by_cases h : d < cut
  · have hl : ENNReal.ofReal (longRttMass Real.pi cut pairs) ≤
        ∫⁻ ω, baseTail dep r cut ω 0 ∂μ := by
      have hm : Measurable fun θ : HyperSpace H R =>
          if cut < baseRtt (extractHyper θ) dep.sender (dep.host r)
            then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite (measurableSet_lt measurable_const (measurable_baseRtt_hyper ..))
          measurable_const measurable_const
      exact (longRttMass_le (R := R) hr.symm (hd.trans h) pairs).trans_eq
        (lintegral_unified_fst hm).symm
    obtain ⟨hn,hi⟩ := deduct_integral (Transit.routeTail_nonneg d pairs)
      (baseTail_integral dep r hr hd pairs) hl (tail_measurable dep r cut)
      (fun ω => tail_mono dep r ω h.le)
    rw [pathBand,ite_eq_left (show AlgScalar.lt d cut = true from decide_eq_true h)]
    change Charge dep _ (max 0 (Transit.routeTail Real.pi d pairs - longRttMass Real.pi cut pairs))
    rw [max_eq_right hn]
    refine ⟨hn,fun _ => (tail_measurable dep r d).sub (tail_measurable dep r cut),?_⟩
    exact (longRun_accruedFrames_const_le dep (Z := fun ω =>
      baseTail dep r d ω 0 - baseTail dep r cut ω 0)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)).trans hi
  rw [pathBand,ite_eq_right (show ¬ AlgScalar.lt d cut = true from
    Bool.eq_false_iff.mp (decide_eq_false h))]
  simp only [tsub_eq_zero_of_le (tail_mono dep r _ (le_of_not_gt h))]
  change Charge dep (fun _ _ => 0) (0 : ℝ)
  simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))

variable (kn)

private def admissionPaid (d cut : ℝ) (z : MarkBudget ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0
  else baseTail dep r d ω 0 - baseTail dep r cut ω 0 + extremeCharge dep la c kn r d z ω n

include hk in
private theorem admissionPaid_rate [Fintype H] {d : ℝ} {z : MarkBudget ℝ} (hd : 0 < d) (cut : ℝ)
    (hz : 0 ≤ z.limit) (pairs : ℕ) :
    Charge dep (admissionPaid dep la c kn r d cut z)
      (admissionShare cfg tp r Real.pi d cut z pairs) := by
  unfold admissionPaid
  by_cases hr : dep.host r = dep.sender
  · simp only [admissionShare,show (cfg).host r = (cfg).sender from hr,hr,ite_true]
    change Charge dep (fun _ _ => 0) (0 : ℝ)
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  simp only [admissionShare,show (cfg).host r ≠ (cfg).sender from hr,hr,ite_false]
  exact (band_rate dep r hr hd cut pairs).add (extremeCharge_rate dep la c kn hk r hd.le hz)

/-- Outage with bounded failed attempts and base propagation inside
both the probe deadline and the wire cutoff. -/
def admissionResidual (d cut : ℝ) (z : MarkBudget ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r ≠ dep.sender ∧ baseRtt (extractHyper ω.1) dep.sender (dep.host r) ≤ cut then
    filteredFailure dep la c kn r .admission d z ω n else 0

include hk in
theorem admissionResidual_witness {d cut : ℝ} {z : MarkBudget ℝ} {n : ℕ} (hf : Fits tp d)
    (hp : admissionResidual dep la c kn r d cut z p n ≠ 0) :
    dep.host r ≠ dep.sender ∧ baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ min d cut ∧
    failedCell dep la c kn p r .admission n d z.maxQuiet z.cluster
      (fun x => boundedFailure dep la c kn p r d x z) := by
  unfold admissionResidual at hp
  split at hp
  · next h =>
    obtain ⟨hd,hw⟩ := filteredFailure_witness dep la c kn hk p r h.1 hf hp
    exact ⟨h.1,le_min hd h.2,hw⟩
  exact (hp rfl).elim

/-- An outstanding probe leg needs a real outage, storm loss, ordinary
drop above the uniform cutoff, or a delivery after its budget. The
last case includes delays from retries that ultimately succeeded. -/
def serviceObstacle (i j : H) (t : Time) (q : ℕ) (z δ : ℝ) : Prop :=
  let x := lossInputsAt dep p i j t
  x.outage = true ∨ x.storm = true ∨
    (Real.exp (-z) ≤ p.2 (.pktDropU i j q) ∧ p.2 (.pktDropU i j q) < x.drop) ∨
    ∃ a, (W).network.deliver i j t q = some a ∧ δ < a-t

/-- The cap applies even in a storm. No independence between the two
directions or the time of transmission and the link state is needed. -/
theorem exhaustion_le_macCut (i j : H) (t : Time) (z : ℝ) :
    (lossInputsAt dep p i j t).mac ≤ macCut (.retry z) := by
  have hc : pop.failureCap ∈ Set.Ioo (0 : ℝ) 1 :=
    support.fractions _ (by simp [WorldPrior.fractions])
  have bound (v : ℝ) : (pop.failureCap * sigmoid v) ^ (pop.retryLimit + 1) ≤
      pop.failureCap ^ (pop.retryLimit + 1) :=
    pow_le_pow_left₀ (mul_nonneg hc.1.le (sigmoid_pos v).le)
      (mul_le_of_le_one_right hc.1.le (sigmoid_lt_one v).le) _
  change _ ≤ max (Real.exp (-z)) (min 1 (macExhaustionK pop.failureCap))
  rw [macExhaustionK_eq]
  exact (bound _).trans (le_max_of_le_right (le_min (pow_le_one₀ hc.1.le hc.2.le) le_rfl))

omit support in
/-- Rejecting more small MAC uniforms still excludes retry exhaustion. -/
theorem macCut_screen (z : ℝ) (mac : Option ℝ) :
    macCut (.retry z) ≤ macCut (.screen z mac) := by
  cases mac with
  | none => exact le_rfl
  | some u =>
    exact max_le_max le_rfl (min_le_min le_rfl (le_max_right _ _))

open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel in
private theorem obstacle_of_late {i j : H} {t : Time} {q : ℕ} {z δ : ℝ} {mac : Option ℝ}
    (he : ¬extreme i j q (.screen z mac) p)
    (hl : ∀ a, (W).network.deliver i j t q = some a → δ < a-t) :
    serviceObstacle dep p i j t q z δ := by
  let x := lossInputsAt dep p i j t
  have hm : ¬p.2 (.pktMacU i j q) < x.mac :=
    fun h => he (.inl (h.trans_le ((exhaustion_le_macCut dep p i j t z).trans (macCut_screen z mac))))
  have hd : Real.exp (-z) ≤ p.2 (.pktDropU i j q) :=
    le_of_not_gt fun h => he (.inr (.inl h))
  by_cases ho : x.outage = true
  · exact .inl ho
  by_cases hs : x.storm = true
  · exact .inr (.inl hs)
  by_cases hp : p.2 (.pktDropU i j q) < x.drop
  · exact .inr (.inr (.inl ⟨hd,hp⟩))
  have hn : lossAtSend dep p i j t q = none := by
    change packetLoss x.outage x.storm (decide (p.2 (.pktMacU i j q) < x.mac))
      (decide (p.2 (.pktDropU i j q) < x.drop)) = none
    simp only [packetLoss,ho,hs,decide_eq_false hm,decide_eq_false hp,ite_false,Bool.false_eq_true]
  have ha : (W).network.deliver i j t q =
      some (PathSample.observed (extractHyper p.1) (extractDyn p.2) dep i j t q) := by
    change PathSample.delivery _ _ _ _ _ _ _ = _
    exact ite_eq_right ((lossAtSend_none dep p i j t q).mp hn)
  exact .inr (.inr (.inr ⟨_,ha,hl _ ha⟩))

/-- One bounded exchange with a service obstacle on at least one leg. -/
def retryObstacle (d z x : ℝ) (mac : Option ℝ := none) : Prop :=
  ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
    sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
    ¬extreme dep.sender (dep.host r) q (.screen z mac) p ∧
    (serviceObstacle dep p dep.sender (dep.host r) t q z d ∨
      ∃ a, (W).network.deliver dep.sender (dep.host r) t q = some a ∧ a-t ≤ d ∧
      ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
        firstReplyTimer (unifiedTightSolution dep la c kn) (W) la (dep.host r) k j a ∧
        sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
        ¬extreme (dep.host r) dep.sender v (.screen z mac) p ∧
        serviceObstacle dep p (dep.host r) dep.sender b v z (d-(a-t)))

theorem retry_of_bounded {d z x : ℝ} {mac : Option ℝ}
    (h : boundedFailure dep la c kn p r d x (.screen z mac)) :
    retryObstacle dep la c kn p r d z x mac := by
  obtain ⟨k,t,q,ht,ht',hs,he,reply⟩ := h
  refine ⟨k,t,q,ht,ht',hs,he,?_⟩
  by_cases timely : ∃ a, (W).network.deliver dep.sender (dep.host r) t q = some a ∧ a-t ≤ d
  · obtain ⟨a,ha,hd⟩ := timely
    obtain ⟨j,b,v,hj,hb,hb',hfirst,hpong,hv,late⟩ := reply a ha hd
    refine .inr ⟨a,ha,hd,j,b,v,hj,hb,hb',hfirst,hpong,hv,obstacle_of_late dep p hv ?_⟩
    exact fun u h => sub_lt_iff_lt_add'.mpr (late u h)
  exact .inl (obstacle_of_late dep p he fun a ha => lt_of_not_ge fun h => timely ⟨a,ha,h⟩)

include hk in
/-- Support of the actual residual in both Transit comparisons. A timely
ping leaves exactly the unused part of d for its reply. The peer timer
wait has already been included in the length of the attempt. -/
theorem admissionResidual_retry_witness {d cut z : ℝ} {n k width : ℕ} (hf : Fits tp d)
    (hp : admissionResidual dep la c kn r d cut (.repeated z k width) p n ≠ 0) :
    dep.host r ≠ dep.sender ∧ baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ min d cut ∧
    failedCell dep la c kn p r .admission n d k width (fun x => retryObstacle dep la c kn p r d z x) := by
  obtain ⟨hr,hc,hcell⟩ := admissionResidual_witness dep la c kn hk p r hf hp
  refine ⟨hr,hc,failedCell_map dep la c kn p r hcell ?_⟩
  exact fun _ _ _ h => retry_of_bounded dep la c kn p r (mac := none) h

/-- Paying for retry exhaustion can only reduce the unknown part of
the long-run charge at the same deadlines and delay thresholds. It can
increase the explicit private-draw price. -/
theorem residualRate_retry_le (δ cut z : Fin R → ℝ) :
    frameRate dep (fun j => admissionResidual dep la c kn j (δ j) (cut j) (.retry (z j))) ≤
    frameRate dep (fun j => admissionResidual dep la c kn j (δ j) (cut j) (.ordinary (z j))) := by
  refine frameRate_mono dep fun j ω n => ?_
  unfold admissionResidual filteredFailure
  split
  · by_cases h : extremeRun dep la c kn ω j (δ j) (.ordinary (z j)) n
    · have hm : macCut (.ordinary (z j)) ≤ macCut (.retry (z j)) := by
        change max (Real.exp (-(z j))) (min 1 0) ≤ max (Real.exp (-(z j))) _
        exact max_le (le_max_left ..)
          ((min_le_right ..).trans ((Real.exp_pos _).le.trans (le_max_left ..)))
      have liftDraw (i k : H) (q : ℕ) :
          extreme i k q (.ordinary (z j)) ω → extreme i k q (.retry (z j)) ω :=
        fun he => he.imp_left (fun hq => hq.trans_le hm)
      obtain ⟨l,hl,hs⟩ := h
      have hr : extremeRun dep la c kn ω j (δ j) (.retry (z j)) n := by
        refine ⟨l,hl,.inl ((streak_zero dep la c kn ω j n _ _ _ rfl).mpr ?_)⟩
        have hh := (streak_zero dep la c kn ω j n _ _ (.ordinary (z j)) rfl).mp
          (hs.resolve_right (fun h => Nat.lt_irrefl 0 h.1))
        intro m h'
        rcases hh m h' with ⟨u,hu,he⟩|⟨v,⟨hv,u,hu,_,hf⟩,he⟩
        · exact .inl ⟨u,hu,liftDraw _ _ _ he⟩
        by_cases hq : extreme dep.sender (dep.host j) u.2 (.retry (z j)) ω
        · exact .inl ⟨u,hu,hq⟩
        exact .inr ⟨v,⟨hv,u,hu,hq,hf⟩,liftDraw _ _ _ he⟩
      rw [ite_eq_left hr]
      exact zero_le
    rw [ite_eq_right h]
    split <;> first | exact le_rfl | exact zero_le
  exact le_rfl

private theorem admission_split (d cut : ℝ) (z : MarkBudget ℝ) (ω : U) (n : ℕ) :
    (if covered dep r cut ω then 0 else admissionOutage dep la c kn r d ω n) ≤
      admissionPaid dep la c kn r d cut z ω n + admissionResidual dep la c kn r d cut z ω n := by
  split
  · exact zero_le
  next hc =>
    unfold admissionOutage
    split
    · next h =>
      have hs : baseRtt (extractHyper ω.1) dep.sender (dep.host r) ≤ cut :=
        le_of_not_gt fun he => hc ⟨h.1,he⟩
      rw [admissionPaid,ite_eq_right h.1]
      by_cases hd : d < baseRtt (extractHyper ω.1) dep.sender (dep.host r)
      · rw [baseTail,baseTail,ite_eq_left hd,ite_eq_right hs.not_gt,tsub_zero]
        exact le_add_right (le_add_right le_rfl)
      rw [admissionResidual,ite_eq_left ⟨h.1,hs⟩,filteredFailure,extremeCharge]
      split
      · exact le_add_right (le_add_left le_rfl)
      rw [remainingFailure,ite_eq_left ⟨le_of_not_gt hd,h.2⟩]
      exact le_add_left le_rfl
    exact zero_le

variable (δ cut : Fin R → ℝ) (z : Fin R → MarkBudget ℝ)

/-- Explicit propagation band and private-draw allowance plus one
joint residual. All three refer to the sender's actual schedule. -/
def attemptShare (pairs : ℕ) :=
  ENNReal.ofReal (speakerMean fun j => admissionShare cfg tp j Real.pi (δ j) (cut j) (z j) pairs) +
    frameRate dep (fun j => admissionResidual dep la c kn j (δ j) (cut j) (z j))

include hk in
theorem admissionOutage_le [Fintype H] (hR : 0 < R) (hd : ∀ j, 0 < δ j)
    (hz : ∀ j, 0 ≤ (z j).limit) (pairs : ℕ) :
    frameRate dep (fun j ω n => if covered dep j (cut j) ω then 0 else
      admissionOutage dep la c kn j (δ j) ω n) ≤ attemptShare dep la c kn δ cut z pairs := by
  have hb := Charge.mean hR fun j => admissionPaid_rate dep la c kn hk j (hd j) (cut j) (hz j) pairs
  refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, admissionResidual dep la c kn j (δ j) (cut j) (z j) ω n)
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, if covered dep j (cut j) ω then 0 else admissionOutage dep la c kn j (δ j) ω n) hb ?_
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    admission_split dep la c kn j (δ j) (cut j) (z j) ω n) zero_le

end Admission

section Budget

def Thresholds (ds : Fin R → List ℝ) (z : Fin R → ℝ → ℝ) : Prop :=
  ∀ j, ∀ d ∈ ds j, 0 ≤ z j d

variable (kn) (ds : Fin R → List ℝ) (z : Fin R → ℝ → ℝ)

def filteredPaid (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => filteredFailure dep la c kn r .timing d (.ordinary (z r d)) ω n) (ds r)

/-- Only the joint event with an actual bounded-draw failure remains.
An empty deadline list leaves the original fallback cost unchanged. -/
def filteredRate : ℝ≥0∞ :=
  frameRate dep fun j => filteredPaid dep la c kn j ds z

/-- A frame can require an additional allowance only when the sender
failed and the receiver interval exceeds the path allowance. -/
def overlapPaid (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (filteredPaid dep la c kn r ds z ω n) (receiverExcess dep la c kn r ω n)

/-- Apply the individual outage caps and the common frame cap before
integrating. The latter is zero if the frame has no listening pair. -/
def overlapRate : ℝ≥0∞ :=
  totalRate dep (cappedTotal dep la c kn fun j => overlapPaid dep la c kn j ds z)

/-- For the mixed term with the guard, keep the two-history cap on
each listener, with zero charge unless a second speaker is present. -/
def pairedRate : ℝ≥0∞ :=
  frameRate dep fun j => paired dep la c kn (overlapPaid dep la c kn j ds z)

/-- The guarded estimate can use the entire directional allowance
before charging either probe history. -/
def guardRate (pairs : ℕ) : ℝ≥0∞ :=
  totalRate dep (guardTotal dep la c kn ds pairs (fun j => overlapPaid dep la c kn j ds z))

theorem overlapRate_le_paired : overlapRate dep la c kn ds z ≤ pairedRate dep la c kn ds z := by
  refine totalRate_mono dep fun ω n => ?_
  by_cases h : (active dep la c kn ω n).card < 2
  · exact (min_le_right ..).trans ((jointExcess_eq_zero dep la c kn ω n h).le.trans zero_le)
  simp only [paired, ite_eq_right h]
  exact min_le_left ..

theorem pairedRate_le : pairedRate dep la c kn ds z ≤ filteredRate dep la c kn ds z :=
  frameRate_mono dep fun _ ω n => (paired_le dep la c kn _ ω n).trans (min_le_left ..)

theorem guardRate_le_paired (pairs : ℕ) :
    guardRate dep la c kn ds z pairs ≤ pairedRate dep la c kn ds z :=
  guardTotal_le dep la c kn ds pairs _

/-- The receiver measurement alone bounds the pooled rate, even when
the sender's private marks have not been reconstructed. -/
theorem guardRate_le_receiver (pairs : ℕ) :
    guardRate dep la c kn ds z pairs ≤
      totalRate dep (guardTotal dep la c kn ds pairs (receiverExcess dep la c kn)) := by
  refine totalRate_mono dep fun ω n => min_le_min (sum_le_sum fun j _ => ?_) le_rfl
  unfold paired
  split
  · exact le_rfl
  exact min_le_right ..

theorem overlapRate_le_individual : overlapRate dep la c kn ds z ≤
    frameRate dep (fun j => overlapPaid dep la c kn j ds z) :=
  cappedTotal_le dep la c kn _

theorem overlapRate_le : overlapRate dep la c kn ds z ≤
    filteredRate dep la c kn ds z :=
  (overlapRate_le_paired dep la c kn ds z).trans (pairedRate_le dep la c kn ds z)

theorem overlapRate_le_joint : overlapRate dep la c kn ds z ≤
    totalRate dep (jointExcess dep la c kn) :=
  totalRate_mono dep fun _ _ => min_le_right ..

theorem overlapRate_le_receiver : overlapRate dep la c kn ds z ≤
    frameRate dep (receiverExcess dep la c kn) :=
  (overlapRate_le_joint dep la c kn ds z).trans
    (totalRate_mono dep (jointExcess_le dep la c kn))

private def noisePaid (cut : ℝ → ℝ) (xs : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => extremeCharge dep la c kn r d (.ordinary (cut d)) ω n) xs

include hk in
private theorem noise_paid_rate [Fintype H] (cut : ℝ → ℝ) (xs : List ℝ)
    (hf : FitsAll tp xs) (hz : ∀ d ∈ xs, 0 ≤ cut d) :
    Charge dep (noisePaid dep la c kn r cut xs) (noiseEnergy cfg tp r cut xs) := by
  induction xs with
  | nil =>
    change Charge dep (fun _ _ => 0) (0 : ℝ)
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | cons d xs ih =>
    have ht := extremeCharge_rate dep la c kn hk r (z := .ordinary (cut d))
      (hf d List.mem_cons_self).1.le
      (hz d List.mem_cons_self)
    have ha := ih (fun a h => hf a (List.mem_cons_of_mem _ h))
      (fun a h => hz a (List.mem_cons_of_mem _ h))
    have hi : 0 ≤ increment cfg tp r d xs := le_max_left ..
    exact (ht.scale hi).add ha

private theorem paid_split (ω : U) (n : ℕ) :
    filteredPaid dep la c kn r ds z ω n ≤
      remainingPaid dep la c kn r (ds r) ω n ∧
    remainingPaid dep la c kn r (ds r) ω n ≤
      noisePaid dep la c kn r (z r) (ds r) ω n + filteredPaid dep la c kn r ds z ω n := by
  unfold remainingPaid noisePaid filteredPaid
  induction ds r with
  | nil => simp only [paid,zero_add,le_refl,and_self]
  | cons d xs ih =>
    have h : filteredFailure dep la c kn r .timing d (.ordinary (z r d)) ω n ≤
        remainingFailure dep la c kn r .timing d ω n ∧
        remainingFailure dep la c kn r .timing d ω n ≤
        extremeCharge dep la c kn r d (.ordinary (z r d)) ω n + filteredFailure dep la c kn r .timing d (.ordinary (z r d)) ω n := by
      unfold filteredFailure extremeCharge
      by_cases hh : extremeRun dep la c kn ω r d (.ordinary (z r d)) n
      · rw [ite_eq_left hh,ite_eq_left hh,add_zero]
        refine ⟨zero_le,?_⟩
        unfold remainingFailure
        split_ifs <;> first | exact le_rfl | exact zero_le
      rw [ite_eq_right hh,ite_eq_right hh,zero_add]
      exact ⟨le_rfl,le_rfl⟩
    simp only [paid]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 zero_le) ih.1,?_⟩
    rw [add_add_add_comm,← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left h.2 zero_le) ih.2

theorem filteredRate_le :
    filteredRate dep la c kn ds z ≤ remainingRate dep la c kn ds :=
  frameRate_mono dep fun j ω n => (paid_split dep la c kn j ds z ω n).1

include hk in
private theorem split_noise [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (ds j)) (hz : Thresholds ds z)
    {a b : U → ℕ → ℝ≥0∞}
    (h : ∀ ω n, a ω n ≤ (∑ j, noisePaid dep la c kn j (z j) (ds j) ω n) + b ω n)
    (hle : totalRate dep b ≤ filteredRate dep la c kn ds z) :
    (totalRate dep a).toReal ≤
      (speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) + (totalRate dep b).toReal := by
  have hb := Charge.mean hR (fun j => noise_paid_rate dep la c kn hk j
    (z j) (ds j) (hf j) (hz j))
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hle.trans ((filteredRate_le dep la c kn ds z).trans
      (remainingRate_le dep la c kn hR ds)))
  have he : totalRate dep a ≤
      ENNReal.ofReal (speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) + totalRate dep b := by
    refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ * b ω n)
      (y := fun ω n => (R : ℝ≥0∞)⁻¹ * a ω n) hb ?_
    intro ω n
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h ω n) zero_le
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hp⟩) he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal hb.nonneg] at hm
  exact hm

include hk in
theorem remainingRate_split [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (ds j)) (hz : Thresholds ds z) :
    (remainingRate dep la c kn ds).toReal ≤
      (speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) +
      (filteredRate dep la c kn ds z).toReal := by
  refine split_noise dep la c kn hk ds z hR hf hz
    (a := fun ω n => ∑ j, remainingPaid dep la c kn j (ds j) ω n)
    (b := fun ω n => ∑ j, filteredPaid dep la c kn j ds z ω n) ?_ le_rfl
  intro ω n
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => (paid_split dep la c kn j ds z ω n).2

/-- All threshold choices are analysis parameters. Increasing z
reduces the private tail charge and broadens the remaining event. -/
def attemptMoment (pairs : ℕ) : ℝ :=
  scheduledMoment cfg tp Real.pi pairs ds z (filteredRate dep la c kn ds z).toReal

include hk in
theorem moment_le_attempts [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (ds j)) (hz : Thresholds ds z) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ attemptMoment dep la c kn ds z pairs :=
  (moment_le_deadlines dep la c hk hR hf pairs).trans
    (add_le_add le_rfl (remainingRate_split dep la c kn hk ds z hR hf hz))

/-- Only simultaneous failures of the two histories are unresolved.
The same propagation, drift and private noise budgets still apply. -/
def overlapMoment (pairs : ℕ) : ℝ :=
  scheduledMoment cfg tp Real.pi pairs ds z (overlapRate dep la c kn ds z).toReal

theorem overlapMoment_le (hR : 0 < R) (pairs : ℕ) :
    overlapMoment dep la c kn ds z pairs ≤ attemptMoment dep la c kn ds z pairs := by
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((filteredRate_le dep la c kn ds z).trans (remainingRate_le dep la c kn hR ds))
  exact add_le_add le_rfl (add_le_add le_rfl
    (ENNReal.toReal_mono hp (overlapRate_le dep la c kn ds z)))

private theorem cappedPaid_split (ω : U) (n : ℕ) :
    cappedPaid dep la c kn r ds ω n ≤ noisePaid dep la c kn r (z r) (ds r) ω n +
      overlapPaid dep la c kn r ds z ω n := by
  rw [overlapPaid, ← min_add_add_left]
  exact le_min ((min_le_left ..).trans (paid_split dep la c kn r ds z ω n).2)
    (le_add_left (min_le_right ..))

include hk in
/-- Bound the joint moment under the full prior, with no assumption on
how often either history succeeds. -/
theorem moment_le_overlap [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (ds j)) (hz : Thresholds ds z) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ overlapMoment dep la c kn ds z pairs := by
  refine (moment_le_capped dep la c hk hR hf pairs).trans (add_le_add le_rfl ?_)
  refine split_noise dep la c kn hk ds z hR hf hz
    (a := cappedTotal dep la c kn fun j => cappedPaid dep la c kn j ds)
    (b := cappedTotal dep la c kn fun j => overlapPaid dep la c kn j ds z) ?_
    (overlapRate_le dep la c kn ds z)
  intro ω n
  rw [cappedTotal, cappedTotal, ← min_add_add_left]
  refine le_min ((min_le_left ..).trans ?_) (le_add_left (min_le_right ..))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => cappedPaid_split dep la c kn j ds z ω n

/-- Combine the shifted path moment with the private tails and the
remaining individual failures. All use the same deadlines and draws. -/
def pairedMoment (pairs : ℕ) : ℝ :=
  guardedMoment cfg tp Real.pi pairs ds
    ((speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) +
      (pairedRate dep la c kn ds z).toReal)

/-- The guarded estimate uses the smaller residual on every frame.
The private draw allowance retains its original normalization. -/
def guardMoment (pairs : ℕ) : ℝ :=
  guardedMoment cfg tp Real.pi pairs ds
    ((speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) +
      (guardRate dep la c kn ds z pairs).toReal)

include hk in
theorem guardMoment_le_paired (hR : 0 < R) (pairs : ℕ) :
    guardMoment dep la c kn ds z pairs ≤ pairedMoment dep la c kn ds z pairs := by
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((pairedRate_le dep la c kn ds z).trans ((filteredRate_le dep la c kn ds z).trans
      (remainingRate_le dep la c kn hR ds)))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (ENNReal.toReal_mono hp (guardRate_le_paired dep la c kn ds z pairs))) ?_)
  exact add_nonneg zero_le_one (div_nonneg (syncRadius_nonneg dep la c hk)
    (guardFloor_pos dep la c pairs ds).le)

include hk in
theorem guardedWidthMoment_le_pool [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (ds j)) (hz : Thresholds ds z) (pairs : ℕ) :
    (guardedWidthMoment dep la c kn).toReal ≤ guardMoment dep la c kn ds z pairs := by
  refine (guardedWidthMoment_le dep la c hk hR hf pairs).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_))
  · refine split_noise dep la c kn hk ds z hR hf hz
      (a := guardTotal dep la c kn ds pairs (fun j => cappedPaid dep la c kn j ds))
      (b := guardTotal dep la c kn ds pairs (fun j => overlapPaid dep la c kn j ds z)) ?_
      ((guardRate_le_paired dep la c kn ds z pairs).trans (pairedRate_le dep la c kn ds z))
    intro ω n
    rw [guardTotal, guardTotal, ← min_add_add_left]
    refine le_min ((min_le_left ..).trans ?_) (le_add_left (min_le_right ..))
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold paired
    split
    · exact zero_le
    exact cappedPaid_split dep la c kn j ds z ω n
  exact add_nonneg zero_le_one (div_nonneg (syncRadius_nonneg dep la c hk)
    (guardFloor_pos dep la c pairs ds).le)

include hk in
theorem guardedWidthMoment_le_paired [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (ds j)) (hz : Thresholds ds z) (pairs : ℕ) :
    (guardedWidthMoment dep la c kn).toReal ≤ pairedMoment dep la c kn ds z pairs :=
  (guardedWidthMoment_le_pool dep la c kn hk ds z hR hf hz pairs).trans
    (guardMoment_le_paired dep la c kn hk ds z hR pairs)

end Budget
end Unisono.Solutions.Tight.Bellman.ProbeGrid
