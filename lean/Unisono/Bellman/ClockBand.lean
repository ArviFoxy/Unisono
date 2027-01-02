-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Bellman.Commands
public import Unisono.Solutions.Adaptive.UnifiedTightClockRead
import Unisono.Solutions.Adaptive.UnifiedTightStartup

/-!
# Pricing clock correction on the receiver's own history

Bound the clock contribution to synchronization by the intersection of
the causal inequalities from probe replies and other timestamped packets.
No symmetry of the paths, stationarity of the probes or independence from
the playback decisions is required.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.ProbeBand
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive (asked_step_eq asked_step_views block_le handle_views_eq)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H]
  [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "readAt" => fun h => Clock.read (World.clock (W) h)

omit pop support in
private theorem stretch_eq : (stretch : ℝ) = Real.exp (2 * maxClockLogRate) := by
  unfold stretch
  rw [maxClockLogRateK_eq, two_mul]
  rfl

omit pop support in
private theorem drift_eq : (drift : ℝ) = tightSkewSlope := by
  unfold drift
  rw [stretch_eq]
  rfl

omit pop support in
private theorem drift_nonneg : (0 : ℝ) ≤ drift := drift_eq.symm ▸ tightSkewSlope_pos.le

private theorem comparison (h j : H) {s t : Time} (ht : s ≤ t) :
    (readAt) j t - (readAt) j s ≤ stretch * ((readAt) h t - (readAt) h s) := by
  have hp := sub_nonneg.mpr (((W).clock h).strictMono.monotone ht)
  have hd := unifiedWorld_clock_sub_le_inv dep p h hp le_rfl
  rw [stretch_eq, two_mul, Real.exp_add, mul_assoc]
  exact unifiedWorld_clock_sub_le_of_time_le dep p j (mul_nonneg (Real.exp_pos _).le hp) hd

private theorem offset_drift (h peer : H) {s t : Time} (ht : s ≤ t) :
    let d := fun u => (readAt) peer u - (readAt) h u
    |d t - d s| ≤ drift * ((readAt) h t - (readAt) h s) := by
  have a := comparison dep p h peer ht
  have b := comparison dep p peer h ht
  change |(_ - _) - (_ - _)| ≤ ((stretch : ℝ) - 1) * _
  have hn : 0 ≤ (stretch : ℝ) - 1 := drift_nonneg
  apply abs_le.mpr
  constructor
  · rcases le_total ((readAt) h t - (readAt) h s)
        ((readAt) peer t - (readAt) peer s) with hl | hl
    · have hm := mul_nonneg hn (sub_nonneg.mpr (((W).clock h).strictMono.monotone ht))
      linarith only [hm, hl]
    · have hm := mul_le_mul_of_nonneg_left hl hn
      linarith only [hm, b]
  · linarith only [a]

/-- A clock comparison in units of the observing host's clock. -/
private def RateBound (h peer : H) (rate : ℝ) : Prop :=
  ∀ ⦃s t : Time⦄, s ≤ t →
    |((readAt) peer t - (readAt) h t) - ((readAt) peer s - (readAt) h s)| ≤
      rate * ((readAt) h t - (readAt) h s)

private theorem global_rate (h peer : H) : RateBound dep p h peer drift :=
  fun _ _ ht => offset_drift dep p h peer ht

/-- The cap used only in the analysis of this path. -/
def receiverRate (h : H) : ℝ :=
  pairDrift (hostOscillator p dep.sender) (hostOscillator p h)

omit [DecidableEq H] support in
theorem receiverRate_eq (h : H) :
    receiverRate dep p h = min drift (stretch * hostPairClockRate dep p h) := by
  rw [receiverRate, pairDrift, pairRateEnvelope_real dep p h]
  rfl

omit [DecidableEq H] support in
theorem receiverRate_mem (h : H) : receiverRate dep p h ∈ Set.Icc 0 drift := by
  rw [receiverRate_eq]
  have hs : (0 : ℝ) ≤ stretch := stretch_eq.symm ▸ (Real.exp_pos _).le
  exact ⟨le_min drift_nonneg (mul_nonneg hs (hostPairClockRate_nonneg ..)), min_le_left ..⟩

/-- The oscillator bound uses elapsed sender time. Convert that duration
to local time before accumulating the intercepts on this receiver. -/
theorem receiver_drift (h : H) {s t : Time} (ht : s ≤ t) :
    |((readAt) dep.sender t - (readAt) h t) - ((readAt) dep.sender s - (readAt) h s)| ≤
      receiverRate dep p h * ((readAt) h t - (readAt) h s) := by
  have hn (j : H) := sub_nonneg.mpr (((W).clock j).strictMono.monotone ht)
  rw [receiverRate_eq, min_mul_of_nonneg _ _ (hn h)]
  refine le_min (offset_drift dep p _ _ ht) ?_
  have hpair := unifiedWorld_clockOffset_sub_abs_le_pair dep p h s t
  dsimp only at hpair
  rw [abs_of_nonneg (hn dep.sender)] at hpair
  rw [show (readAt) dep.sender t - (readAt) h t - ((readAt) dep.sender s - (readAt) h s) =
    -((readAt) h t - (readAt) dep.sender t - ((readAt) h s - (readAt) dep.sender s)) by ring,
    abs_neg, mul_assoc, mul_left_comm (stretch : ℝ)]
  exact hpair.trans (mul_le_mul_of_nonneg_left (comparison dep p h dep.sender ht)
    (hostPairClockRate_nonneg ..))

/-- Physical propagation on the directed link. This is used only by
the error analysis, never by the estimator. -/
def oneWay (i j : H) : ℝ :=
  PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j *
    PathSample.baseRtt (extractHyper p.1) i j

omit support in
theorem oneWay_add (i j : H) :
    oneWay p i j + oneWay p j i = PathSample.baseRtt (extractHyper p.1) i j := by
  unfold oneWay
  rw [baseRtt_symm_sc _ j i, ← add_mul, baseSplit_add_symm_sc, one_mul]

omit pop support in
theorem travel_eq (d : ℝ) : travel d = Real.exp (-maxClockLogRate) * d := by
  rw [travel, maxClockLogRateK_eq]
  rfl

omit support in
theorem min_travel (h : H) :
    travel (min (oneWay p dep.sender h) (oneWay p h dep.sender)) =
      propagationCredit dep p h := by
  rw [travel_eq, propagationCredit]
  dsimp only
  have he := oneWay_add p dep.sender h
  rw [show (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender h - 1 / 2) *
        PathSample.baseRtt (extractHyper p.1) dep.sender h =
      oneWay p dep.sender h - PathSample.baseRtt (extractHyper p.1) dep.sender h / 2 by
        unfold oneWay; ring]
  congr 1
  rcases le_total (oneWay p dep.sender h) (oneWay p h dep.sender) with ha | ha
  · rw [min_eq_left ha, abs_of_nonpos (by linarith only [he, ha])]
    linarith only [he, ha]
  rw [min_eq_right ha, abs_of_nonneg (by linarith only [he, ha])]
  linarith only [he, ha]

omit support in
theorem oneWay_nonneg (i j : H) : 0 ≤ oneWay p i j :=
  mul_nonneg (PathSample.baseSplit_pos ..).le (PathSample.baseRtt_nonneg ..)

private theorem flight (peer i j : H) {s t : Time} (ht : s + oneWay p i j ≤ t) :
    s ≤ t ∧ travel (oneWay p i j) ≤ (readAt) peer t - (readAt) peer s := by
  have h := (le_add_of_nonneg_right (oneWay_nonneg p i j)).trans ht
  rw [travel_eq]
  exact ⟨h, (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr ht) (Real.exp_pos _).le).trans
    (unifiedWorld_clock_sub_bounds dep p peer h).1⟩

/-- Intercepts must contain the true offset at the evaluation time,
after widening by the physical relative clock rate. -/
private def contains (rate localTime offset : ℝ) : Option (ℝ × ℝ) → Prop
  | none => True
  | some (l, u) => l ≤ offset + rate * localTime ∧ offset - rate * localTime ≤ u

private def encloses (rate : ℝ) (h peer : H) (t : Time) (band : Option (ℝ × ℝ)) :=
  contains rate ((readAt) h t) ((readAt) peer t - (readAt) h t)
    (tighten (oneWay p peer h) (oneWay p h peer) band)

private theorem weakens {rate : ℝ} {h peer : H} {t : Time} {band : Option (ℝ × ℝ)}
    (he : encloses dep p rate h peer t band) :
    contains rate ((readAt) h t) ((readAt) peer t - (readAt) h t) band := by
  cases band with
  | none => trivial
  | some x =>
    have hn (i j : H) : 0 ≤ travel (oneWay p i j) := by
      rw [travel_eq]
      exact mul_nonneg (Real.exp_pos _).le (oneWay_nonneg p i j)
    exact ⟨(le_add_of_nonneg_right (hn peer h)).trans he.1,
      he.2.trans (sub_le_self _ (hn h peer))⟩

section Stamps
omit support

omit pop in
private theorem send_time (params : DerivedParams ℝ) (st : AlgState H R ℝ)
    (dst : H) (now : ℝ) : (syncInfoFor params st dst now).refTime = now := by
  unfold syncInfoFor
  dsimp only
  split <;> rfl

private theorem timer_stamp (config : AlgConfig H R ℝ) (params : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) {dst : H} {msg : AlgMsg H R ℝ} {sent : ℝ}
    (hs : (dst,msg) ∈ (stepTimer config params h st now).ctrl)
    (ht : forwardTime msg = some sent) : now = sent := by
  unfold stepTimer at hs
  dsimp only at hs
  split at hs <;> simp only [List.mem_append] at hs
  all_goals
    rcases hs with (hp | hc) | hp
    · obtain ⟨_,_,he⟩ := List.mem_map.mp hp
      rw [← show AlgMsg.ping now = msg from congrArg Prod.snd he] at ht
      exact Option.some.inj ht
    · first
      | obtain ⟨_,_,he⟩ := List.mem_map.mp hc
        injection he with _ hm
        rw [← hm,forwardTime,send_time] at ht
        exact Option.some.inj ht
      | split at hc
        · cases hc
        · have he := List.mem_singleton.mp hc
          injection he with _ hm
          rw [hm] at ht
          cases ht
    · obtain ⟨_,_,he⟩ := List.mem_filterMap.mp hp
      obtain ⟨x,_,he⟩ := Option.map_eq_some_iff.mp he
      rw [← show AlgMsg.pong x.1 x.2 now = msg from congrArg Prod.snd he] at ht
      cases ht

private theorem receive_stamp (config : AlgConfig H R ℝ) (params : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (org : H) (cnt : AlgMsg H R ℝ) (br : List ℕ) (stamp : ℝ)
    {dst : H} {msg : AlgMsg H R ℝ} {sym : Option (ℕ × ℕ)} {sent : ℝ}
    (hs : (dst,msg,sym) ∈ (stepHost config params h st ⟨now,.received org cnt br stamp⟩).2.sends)
    (ht : forwardTime msg = some sent) : now = sent := by
  rcases stepHost_received_sends config params h st now org cnt br stamp hs with
    ⟨rfl,g,i,_,ha⟩ | ⟨_,hc⟩
  · cases cnt with
    | pong =>
      simp only [stepReceived, ↓reduceIte] at ha
      split at ha <;> cases ha
    | feedback ep miss stats =>
      simp only [stepReceived, ↓reduceIte] at ha
      obtain ⟨_,_,_,hm,_⟩ := (receiveFeedback_batch config params org
        { st with held := addHeldFrames config.capBlock params.cacheCap st.held br }
        now ep miss stats).2 _ ha
      dsimp only at hm
      rw [hm,forwardTime,send_time] at ht
      exact Option.some.inj ht
    | audio => simp only [stepReceived, decide_true, Bool.true_or, ↓reduceIte] at ha; cases ha
    | _ => cases ha
  · cases cnt with
    | pong =>
      simp only [stepReceived] at hc
      split at hc
      · split at hc
        · dsimp only at hc
          split at hc
          · obtain ⟨_,_,he⟩ := List.mem_map.mp hc
            injection he with _ hm
            rw [← hm,forwardTime,send_time] at ht
            exact Option.some.inj ht
          · have he := List.mem_singleton.mp hc
            injection he with _ hm
            rw [hm,forwardTime,send_time] at ht
            exact Option.some.inj ht
        · cases hc
      · cases hc
    | audio seq first cap tgt _ _ =>
      simp only [stepReceived] at hc
      split at hc
      · cases hc
      · obtain ⟨_,_,_,hm⟩ := receiveAudio_snd_mem config params h _ now seq first cap tgt br hc
        rw [hm] at ht
        cases ht
    | feedback =>
      simp only [stepReceived] at hc
      split at hc <;> cases hc
    | _ => cases hc

/-- The actual send time, even for out-of-order redundancy or a
repair requested long after capture. The bandwidth gate only drops sends. -/
theorem forwardTime_eq (config : AlgConfig H R ℝ) (params : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (obs : AlgObs H R ℝ)
    {dst : H} {msg : AlgMsg H R ℝ} {sym : Option (ℕ × ℕ)} {sent : ℝ}
    (hs : (dst,msg,sym) ∈ (stepHost config params h st ⟨now,obs⟩).2.sends)
    (ht : forwardTime msg = some sent) : now = sent := by
  cases obs with
  | timer => exact timer_stamp config params h st now (stepHost_timer_sends config params h st now hs).2 ht
  | asked r outs rep => exact (stepHost_asked_sends config params h st now r outs rep hs).elim
  | received org cnt br stamp => exact receive_stamp config params h st now org cnt br stamp hs ht
  | handed fs rep =>
    rcases stepHost_handed_sends config params h st now fs rep hs with ⟨_,_,_,_,ha⟩ | ⟨_,hc⟩
    · simp only [stepHanded,List.mem_flatMap] at ha
      obtain ⟨d,_,hd⟩ := ha
      split at hd
      · cases hd
      · obtain ⟨_,_,_,he⟩ := capturePacket hd
        have hm := congrArg (fun x => x.2.1) he
        dsimp only at hm
        rw [hm,forwardTime,send_time] at ht
        exact Option.some.inj ht
    · cases hc

/-- Only the sender issues standalone clock updates. Audio headers
are checked against their origin separately by the receiver. -/
private theorem sync_sender (config : AlgConfig H R ℝ) (params : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (obs : AlgObs H R ℝ)
    {dst : H} {info : AlgSyncInfo R ℝ} {sym : Option (ℕ × ℕ)}
    (hs : (dst,.sync info,sym) ∈ (stepHost config params h st ⟨now,obs⟩).2.sends) :
    h = config.sender := by
  by_contra hn
  cases obs with
  | timer =>
    have ht := (stepHost_timer_sends config params h st now hs).2
    simp only [stepTimer,hn,↓reduceIte,List.mem_append] at ht
    rcases ht with (hp | hc) | hp
    · obtain ⟨_,_,he⟩ := List.mem_map.mp hp
      cases he
    · split at hc <;> simp at hc
    · obtain ⟨_,_,he⟩ := List.mem_filterMap.mp hp
      obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp he
      cases he
  | asked r outs rep => exact stepHost_asked_sends config params h st now r outs rep hs
  | received org cnt br stamp =>
    rcases stepHost_received_sends config params h st now org cnt br stamp hs with
      ⟨he,_⟩ | ⟨_,hc⟩
    · exact hn he
    cases cnt with
    | audio seq first cap tgt _ _ =>
      simp only [stepReceived] at hc
      split at hc
      · cases hc
      · obtain ⟨_,_,_,hm⟩ := receiveAudio_snd_mem config params h _ now seq first cap tgt br hc
        cases hm
    | _ => simp only [stepReceived,hn,↓reduceIte] at hc; cases hc
  | handed fs rep =>
    rcases stepHost_handed_sends config params h st now fs rep hs with ⟨he,_⟩ | ⟨_,hc⟩
    · exact hn he
    · cases hc

end Stamps

/-- Every one-way timestamp used in the clock interval was issued by
the origin of this message, before traversal of this directed link. -/
theorem inFlight_forwardTime {n : ℕ} {m} (hm : m ∈ ((S).states (W) la n).inFlight)
    {sent : ℝ} (ht : forwardTime m.contents.1 = some sent) :
    ∃ s : Time, s + oneWay p m.origin m.destination ≤ m.reached ∧ m.reached ≤ m.arrival ∧
      (readAt) m.origin s = sent ∧ (∀ info, m.contents.1 = .sync info → m.origin = dep.sender) := by
  induction n with
  | zero => cases hm
  | succ n ih =>
    let st := (S).states (W) la n
    have handle (st' : CodedState H R (AlgMsg H R ℝ)) (h : H) (t : Time) (obs)
        (hv : st'.views = st.views) (sub : st'.inFlight ⊆ st.inFlight)
        (hm' : m ∈ (st'.handle (S) (W) la h t obs).inFlight) :
        ∃ s : Time, s + oneWay p m.origin m.destination ≤ m.reached ∧ m.reached ≤ m.arrival ∧
          (readAt) m.origin s = sent ∧ (∀ info, m.contents.1 = .sync info → m.origin = dep.sender) := by
      rcases tightHostStateAt_step_sends_reached_eq dep la c kn (W) la n h t obs st' hv hm' with
        hold | ⟨dst,msg,sym,q,hs,ho,hd,hc,hr,_,ha⟩
      · exact ih (sub hold)
      rw [hc] at ht
      rw [ho,hd]
      refine ⟨t,?_,ha,forwardTime_eq cfg tp h _ _ _ hs ht,?_⟩
      · rw [hr]
        exact s_add_baseSplit_mul_baseRtt_le_reaches _ _ dep h dst t q
      · intro info hi
        rw [hc] at hi
        change msg = .sync info at hi
        subst msg
        exact sync_sender cfg tp h _ _ _ hs
    rw [CodedSolution.states,CodedState.step] at hm
    cases he : earliest (st.toState.key (W)) st.toState.due <;> rw [he] at hm
    · exact ih hm
    rename_i e
    cases e with
    | handed | asked => exact handle st _ _ _ rfl (fun _ h => h) hm
    | timer i =>
      dsimp only at hm
      split at hm
      · exact handle { st with timers := st.timers.eraseIdx i } _ _ _ rfl (fun _ h => h) hm
      · exact ih hm
    | arrival i =>
      dsimp only at hm
      split at hm
      · exact handle { st with inFlight := st.inFlight.eraseIdx i } _ _ _ rfl List.eraseIdx_subset hm
      · exact ih hm

private theorem forward (h peer : H) {rate : ℝ} (hr : RateBound dep p h peer rate) {s y t : Time}
    (hs : s + oneWay p peer h ≤ y) (hy : y ≤ t) :
    lower rate ((readAt) peer s) ((readAt) h y) + travel (oneWay p peer h) ≤
      (readAt) peer t - (readAt) h t + rate * (readAt) h t := by
  have hf := (flight dep p peer _ _ hs).2
  have hd := (abs_le.mp (hr hy)).1
  change _ - _ + rate * _ + _ ≤ _
  linarith only [hf, hd]

private theorem pong (h peer : H) {rate : ℝ} (hr : RateBound dep p h peer rate) {s v z y t : Time}
    (h₁ : s + oneWay p h peer ≤ v) (h₂ : v ≤ z)
    (h₃ : z + oneWay p peer h ≤ y) (h₄ : y ≤ t) :
    let rh := (readAt) h
    let rs := (readAt) peer
    let off := rs t - rh t
    rs z - rh y + rate * rh y + travel (oneWay p peer h) ≤ off + rate * rh t ∧
      off - rate * rh t ≤ rs v - rh s - rate * rh s - travel (oneWay p h peer) := by
  obtain ⟨sv, hping⟩ := flight dep p peer _ _ h₁
  have zy := (flight dep p peer _ _ h₃).1
  have hi := (abs_le.mp (hr
    (sv.trans (h₂.trans (zy.trans h₄))))).2
  dsimp only
  exact ⟨forward dep p h peer hr h₃ h₄, by linarith only [hi, hping]⟩

variable (kn) in
/-- Two scalar accumulators for packets from one peer. Use only
the observations of host h strictly before event n. -/
def observed (h peer : H) (n : ℕ) (rate : ℝ) : Option (ℝ × ℝ) :=
  ((((S).states (W) la n).views h).map toAlgEvent).foldl (update rate peer) none

include hk in
private theorem receive (peer : H) {n : ℕ} {m} (hm : m ∈ ((S).states (W) la n).inFlight)
    {t : Time} (ht : m.arrival ≤ t)
    {rate : ℝ} (hr : RateBound dep p m.destination peer rate)
    {old : Option (ℝ × ℝ)}
    (hi : encloses dep p rate m.destination peer t old)
    (now : ℝ) (brought : List ℕ) :
    encloses dep p rate m.destination peer t
      (update rate peer old (R := R) ⟨now, .received m.origin m.contents.1 brought
        ((readAt) m.destination m.reached)⟩) := by
  have extra {sent : ℝ} (hs : m.origin = peer) (hf : forwardTime m.contents.1 = some sent)
      {l u : ℝ} (hb : old = some (l,u)) :
      encloses dep p rate m.destination peer t
        (some (max l (lower rate sent ((readAt) m.destination m.reached)),u)) := by
    obtain ⟨s,hsent,ha,he,_⟩ := inFlight_forwardTime dep la c p hm hf
    rw [hs] at hsent he
    rw [hb] at hi
    rw [← he]
    exact ⟨le_sub_iff_add_le.mp (max_le (le_sub_iff_add_le.mpr hi.1)
      (le_sub_iff_add_le.mpr (forward dep p _ _ hr hsent (ha.trans ht)))),hi.2⟩
  cases he : m.contents.1 with
  | pong a b d =>
    by_cases hs : m.origin = peer
    · obtain ⟨s, v, z, h₁, h₂, h₃, h₄, ha, hb, hd⟩ :=
        (tightSyncInv_run dep la c hk p la n).inFlight_pong_good m hm _ _ _ he
      rw [hs] at h₁ h₃ hb hd
      have hp := pong dep p m.destination peer hr h₁ h₂ h₃ (h₄.trans ht)
      simp only [update, ite_eq_left hs, ← ha, ← hb, ← hd]
      cases old with
      | none => exact hp
      | some q =>
        exact ⟨le_sub_iff_add_le.mp (max_le (le_sub_iff_add_le.mpr hi.1)
            (le_sub_iff_add_le.mpr hp.1)),
          le_sub_iff_add_le.mpr (le_min (le_sub_iff_add_le.mp hi.2) (le_sub_iff_add_le.mp hp.2))⟩
    · simpa only [update, ite_eq_right hs] using hi
  | ping | audio | sync =>
    by_cases hs : m.origin = peer
    · simp only [update, ite_eq_left hs, forwardTime]
      cases hb : old with
      | none => trivial
      | some q => exact extra hs (by rw [he]; rfl) hb
    · simpa only [update, ite_eq_right hs] using hi
  | feedback =>
    by_cases hs : m.origin = peer <;> simpa only [update, hs, ↓reduceIte, forwardTime] using hi

include hk in
private theorem history (h peer : H) (t : Time) (n : ℕ)
    {rate : ℝ} (hr : RateBound dep p h peer rate)
    (ht : (S).eventTime (W) la n ≤ t) :
    encloses dep p rate h peer t (observed dep la c kn p h peer n rate) := by
  unfold observed
  induction n with
  | zero => trivial
  | succ n ih =>
    have hn := ((S).eventTime_mono (W) la (Nat.le_succ n)).trans ht
    specialize ih hn
    let st := (S).states (W) la n
    rw [CodedSolution.states, CodedState.step]
    cases he : earliest (st.toState.key (W)) st.toState.due with
    | none => exact ih
    | some e =>
      cases e with
      | handed | asked =>
        simp only [handle_views_eq, Function.update_apply]
        split
        · subst h
          rw [List.map_append, List.foldl_append]
          exact ih
        · exact ih
      | timer i =>
        dsimp only
        split
        · simp only [handle_views_eq, Function.update_apply]
          split
          · subst h
            rw [List.map_append, List.foldl_append]
            exact ih
          · exact ih
        · exact ih
      | arrival i =>
        dsimp only
        cases hm : st.inFlight[i]? with
        | none => exact ih
        | some m =>
          have ha : (S).eventTime (W) la n = m.arrival := by
            unfold CodedSolution.eventTime
            rw [he]
            change (st.toState.key (W) (.arrival i)).1 = m.arrival
            simp only [State.key, hm, Option.map_some, Option.getD_some]
          simp only [handle_views_eq, Function.update_apply]
          split
          next heq =>
            subst h
            rw [List.map_append, List.foldl_append]
            exact receive dep la c hk p peer (n := n) (List.mem_of_getElem? hm)
              (ha ▸ hn) hr ih _ _
          · exact ih

omit pop support in
private theorem offset_le {x off l u pad : ℝ} (hl : l ≤ off + pad) (hu : off - pad ≤ u) :
    |x - off| ≤ max 0 (max (x - (l - pad)) (u + pad - x)) := by
  refine le_max_of_le_right (abs_le.mpr ?_)
  rw [neg_le]
  exact ⟨le_max_of_le_right (by linarith only [hu]), le_max_of_le_left (by linarith only [hl])⟩

include hk in
/-- The sender can audit the offset in a ready or rejected packet
using only its own clock and timestamped packets from that peer. The same
timestamp inequalities control the receiver's affine prediction. -/
theorem error_le_distance (h peer : H) (t : Time) (n : ℕ)
    (ht : (S).eventTime (W) la n ≤ t) {l u : ℝ}
    (hb : observed dep la c kn p h peer n drift = some (l, u)) (x : ℝ) :
    |x - ((readAt) peer t - (readAt) h t)| ≤ distance drift l u ((readAt) h t) x := by
  have hh := weakens dep p (history dep la c hk p h peer t n (global_rate dep p h peer) ht)
  rw [hb] at hh
  exact offset_le hh.1 hh.2

variable (r : Fin R)
local notation "Endpoint" => PlayedEndpoint (S) (W) la r
local notation "cap" => max 0 (startupClockError cfg tp r)

private theorem timely {n : ℕ} (a : Endpoint n) :
    ((W).speaker r).asked a.b < ((W).speaker r).out a.k :=
  ((S).toUncoded la).asked_lt_out_of_plays (W) la a.inBlock (by
    rw [CodedSolution.toUncoded_plays_eq]
    exact a.played)

include hk in
private theorem fallback {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤
      max 0 (startupClockError cfg tp r - propagationCredit dep p (dep.host r)) := by
  obtain ⟨b, m, he, hb, hn, hfresh, _, _, _, _, hfen, _⟩ :=
    unifiedTightSolution_plays_guard dep la c kn (w := W) rfl r a.played
  have hbeq : b = a.b := le_antisymm (block_le hb a.inBlock le_rfl) (block_le a.inBlock hb le_rfl)
  subst hbeq
  have hmeq : m = a.m := asked_step_eq (S) (W) la hn he a.next a.requested
  subst hmeq
  have ht := timely dep la c p r a
  have hc := fencedClockError_le dep la c r hk p a.inBlock a.next ht hfresh (by
    intro hr
    obtain ⟨t₁, t₃, t₄, info, hp, hs, ht₄, ha, _, hf⟩ := hfen hr
    exact ⟨t₁, t₃, t₄, info, hp, hs, ht₄, ha, hf⟩)
  have hd := unifiedTightSolution_outEst_err_det dep la c hk p r a.next a.inBlock ht
  obtain ⟨_, hr, he⟩ := clockTerms_nonneg dep la c r hk
  apply le_max_of_le_right
  rw [le_sub_iff_add_le]
  unfold endpointClockError
  dsimp only
  rw [← mul_one_div]
  refine (add_le_add hc le_rfl).trans ?_
  unfold startupClockError
  rw [startupDeviceError_real, show sSub (sExp (sMul (sQ 2 1) maxClockLogRateK)) (s1 : ℝ)
    = tightSkewSlope by
      rw [maxClockLogRateK_eq, show (sQ 2 1 : ℝ) = 2 by
        change ((2 : ℤ) : ℝ) / (↑(1 : ℕ)) = 2
        norm_num]
      rfl]
  have h₁ := mul_le_mul_of_nonneg_left (hostPairClockRate_le_tightSkewSlope dep p (dep.host r)) hr
  have h₂ := mul_le_mul (le_add_of_nonneg_right zero_le_one) hd (abs_nonneg _) (add_nonneg he zero_le_one)
  rw [add_right_comm, add_right_comm (_ - _), sub_add_cancel]
  exact add_le_add (add_le_add le_rfl h₁) h₂

omit [DecidableEq H] pop support in
/-- The uncertainty set is the intersection of the old symmetric bound
and the signed limits from the receiver. Moving the center by x changes
its worst absolute error by exactly the distance to the midpoint. -/
theorem recenter_max (width delta pad swing l u x : ℝ) :
    let lo := max (-width) (l - pad - delta - swing)
    let hi := min width (u + pad - delta + swing)
    let a := recenter width delta pad swing (some (l,u))
    lo ≤ hi → max |lo - x| |hi - x| = a.2 + |x - a.1| := by
  intro lo hi a h
  change max |lo - x| |hi - x| = (hi - lo) / (1+1) + |x - (lo + hi) / (1+1)|
  conv_rhs => rw [abs_eq_max_neg, add_max]
  have le : (hi - lo) / (1+1) + (x - (lo + hi) / (1+1)) = -(lo-x) := by ring
  have ge : (hi - lo) / (1+1) + -(x - (lo + hi) / (1+1)) = hi-x := by ring
  rw [le,ge]
  exact le_antisymm
    (max_le (abs_le.mpr ⟨neg_le.mp (le_max_left ..),
      (sub_le_sub_right h _).trans (le_max_right ..)⟩)
      (abs_le.mpr ⟨neg_le.mp ((neg_le_neg (sub_le_sub_right h _)).trans (le_max_left ..)),
        le_max_right ..⟩))
    (max_le_max (neg_le_abs _) (le_abs_self _))

omit [DecidableEq H] pop support in
private theorem recenter_le {width delta pad swing l u off applied : ℝ}
    (hw : |applied - off| ≤ width) (hs : |applied - delta| ≤ swing)
    (hl : l ≤ off + pad) (hu : off - pad ≤ u) :
    let a := recenter width delta pad swing (some (l,u))
    |applied - off + a.1| ≤ a.2 ∧ |a.1| + a.2 ≤ width := by
  let lo := max (-width) (l - pad - delta - swing)
  let hi := min width (u + pad - delta + swing)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  obtain ⟨h₃,h₄⟩ := abs_le.mp hs
  have lx : lo ≤ off - applied := max_le (by linarith only [h₂]) (by linarith only [hl,h₄])
  have ux : off - applied ≤ hi := le_min (by linarith only [h₁]) (by linarith only [hu,h₃])
  have h := recenter_max width delta pad swing l u 0 (lx.trans ux)
  simp only [sub_zero, zero_sub, abs_neg] at h
  constructor
  · change |applied - off + (lo + hi) / (1+1)| ≤ (hi - lo) / (1+1)
    exact abs_le.mpr ⟨by linarith only [ux], by linarith only [lx]⟩
  · rw [add_comm, ← h]
    exact max_le (abs_le.mpr ⟨le_max_left .., (lx.trans ux).trans (min_le_left ..)⟩)
      (abs_le.mpr ⟨(le_max_left ..).trans (lx.trans ux), min_le_left ..⟩)

omit pop support in
private theorem affine_error {δ slope start x length off l u pad : ℝ}
    (hx : start ≤ x) (hy : x - start ≤ length)
    (hl : l ≤ off + pad) (hu : off - pad ≤ u) :
    |δ + slope * x - off| ≤
      max 0 (max ((δ + slope * start) - (l - pad)) ((u + pad) - (δ + slope * start))) +
        |slope| * length := by
  rw [show δ + slope * x - off = δ + slope * start - off + slope * (x - start) by ring]
  refine (abs_add_le _ _).trans (add_le_add (offset_le hl hu) ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx)]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

private theorem block_span {n : ℕ} (a : Endpoint n) :
    let start := ((a.b * (cfg).outBlock r : ℕ) : ℝ) / dep.rate
    start ≤ (a.k : ℝ) / dep.rate ∧ (a.k : ℝ) / dep.rate - start ≤ (cfg).outBlockDur r := by
  let B := dep.devBlockSize (some (dep.device r))
  have h := a.inBlock
  simp only [PlaybackDevice.block, List.mem_range'] at h
  obtain ⟨m, hm, hmk⟩ := h
  change m < (a.b+1)*B - a.b*B at hm
  rw [Nat.succ_mul] at hm
  rw [one_mul] at hmk
  change a.k = a.b*B + m at hmk
  have hl : a.b*B ≤ a.k := by omega
  have hu : a.k ≤ a.b*B + B := by omega
  have heq : (cfg).outBlock r = B := Nat.max_eq_right (dep.devBlockSize_pos _)
  change _ ∧ _ ≤ ((cfg).outBlock r : ℝ) / dep.rate
  rw [heq, ← sub_div]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) dep.rate_pos.le,
    div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (by exact_mod_cast hu)) dep.rate_pos.le⟩

private theorem end_read {n : ℕ} (a : Endpoint n) :
    let rh := (readAt) (dep.host r)
    rh (((W).speaker r).out a.k) ≤ rh (((W).speaker r).asked a.b) +
      stretch * (dep.speakerLead r + (cfg).outBlockDur r) := by
  have hd : 0 ≤ dep.speakerLead r + (cfg).outBlockDur r :=
    add_nonneg (dep.speakerLead_pos r).le (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
  rw [stretch_eq, two_mul, Real.exp_add, mul_assoc]
  exact sub_le_iff_le_add'.mp (unifiedWorld_clock_sub_le_of_time_le dep p (dep.host r)
    (mul_nonneg (Real.exp_pos _).le hd) (unifiedWorld_out_sub_asked_le dep p r a.inBlock))

/-- Evaluate a bound on the actual inputs to the receiver's callback. -/
def atRequest {n : ℕ} (a : Endpoint n)
    (bound : ℕ → ℝ → ℝ → ℝ × ℝ → ℝ) : ℝ :=
  let h := dep.host r
  let st := tightHostStateAt dep la c kn (W) la h a.m
  let now := (readAt) h (((W).speaker r).asked a.b)
  let orig := stepAskedOrig1 cfg tp st now r (((W).speaker r).block a.b)
    (((W).speaker r).reported a.b)
  bound a.b now orig (stepAskedSyncPair cfg h st orig)

def endpoint {n : ℕ} (a : Endpoint n) : ℝ :=
  atRequest dep la c p r a fun b now orig sp =>
    radius drift cfg tp r b now orig sp (observed dep la c kn p (dep.host r) dep.sender a.m drift)

/-- A post-hoc bound on exactly the same request. -/
def directedEndpoint {n : ℕ} (a : Endpoint n) : ℝ :=
  atRequest dep la c p r a fun b now orig sp =>
    directed cfg tp r b now orig sp (observed dep la c kn p (dep.host r) dep.sender a.m drift)
      (oneWay p dep.sender (dep.host r)) (oneWay p (dep.host r) dep.sender)
      (receiverRate dep p (dep.host r))
      (observed dep la c kn p (dep.host r) dep.sender a.m (receiverRate dep p (dep.host r)))

include hk in
private theorem radius_bound {n : ℕ} (a : Endpoint n) {rate : ℝ} (hn : 0 ≤ rate)
    (band : Option (ℝ × ℝ))
    (hv : ∀ _ : dep.host r ≠ dep.sender,
      let x := ((W).speaker r).out a.k
      contains rate ((readAt) (dep.host r) x) ((readAt) dep.sender x - (readAt) (dep.host r) x) band) :
    endpointClockError dep la c kn r p n a ≤
      atRequest dep la c p r a (fun b now orig sp => radius rate cfg tp r b now orig sp band) := by
  have eq : (cfg).host r = (cfg).sender ↔ dep.host r = dep.sender := Iff.rfl
  unfold atRequest radius
  dsimp only
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left (eq.mpr hr)]
    unfold endpointClockError
    dsimp only
    rw [stepAskedSyncPair, ite_eq_left (show dep.host r = (cfg).sender from hr)]
    simp only [hr, sub_self]
    change |(_ + (1 : ℝ) * (↑a.k * (1 / dep.rate)) - (_ + ↑a.k / dep.rate)) - 0| ≤ 0
    rw [one_mul, mul_one_div, sub_self, sub_self, abs_zero]
  rw [ite_eq_right (mt eq.mp hr)]
  have hb : endpointClockError dep la c kn r p n a ≤ cap :=
    (fallback dep la c hk p r a).trans
      (max_le_max le_rfl (sub_le_self _ (propagationCredit_nonneg ..)))
  specialize hv hr
  cases band with
  | none => exact hb
  | some q =>
    obtain ⟨l,u⟩ := q
    refine le_min hb ?_
    have hp := mul_le_mul_of_nonneg_left (end_read dep la c p r a) hn
    have hl := hv.1.trans (add_le_add le_rfl hp)
    have hu := (sub_le_sub_left hp _).trans hv.2
    obtain ⟨hx,hy⟩ := block_span dep la c p r a
    unfold endpointClockError
    dsimp only
    refine le_trans ?_ (affine_error hx hy hl hu)
    apply le_of_eq
    congr 1
    change (_ + _ * (↑a.k * (1 / dep.rate)) - (_ + ↑a.k / dep.rate)) - _ =
      _ - _ + (_ - 1) * (↑a.k / dep.rate) - _
    ring

include hk in
private theorem encloses_at_play {n : ℕ} (a : Endpoint n) {rate : ℝ}
    (hr : RateBound dep p (dep.host r) dep.sender rate) :
    encloses dep p rate (dep.host r) dep.sender (((W).speaker r).out a.k)
      (observed dep la c kn p (dep.host r) dep.sender a.m rate) := by
  have hm : (S).eventTime (W) la a.m = ((W).speaker r).asked a.b := by
    unfold CodedSolution.eventTime
    rw [a.requested]
    rfl
  exact history dep la c hk p _ dep.sender _ a.m hr (hm.trans_le (timely dep la c p r a).le)

include hk in
/-- The affine prediction is the one already used in the receiver's
playback guard. All pongs can be delayed, reordered or absent. -/
theorem endpoint_le {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ endpoint dep la c p r a :=
  radius_bound dep la c hk p r a drift_nonneg _ fun _ =>
    weakens dep p (encloses_at_play dep la c hk p r a (global_rate dep p _ _))

include hk in
theorem directedEndpoint_le {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ directedEndpoint dep la c p r a := by
  unfold directedEndpoint atRequest directed
  dsimp only
  refine le_min (endpoint_le dep la c hk p r a) (le_min ?_ ?_)
  · have ht := fallback dep la c hk p r a
    rw [← min_travel] at ht
    exact ht
  exact radius_bound dep la c hk p r a (receiverRate_mem dep p _).1 _ fun _ =>
    encloses_at_play dep la c hk p r a (fun _ _ ht => receiver_drift dep p _ ht)

variable (kn) in
/-- Range over exactly the two endpoints of the first covering step.
Repeats do not count. The supremum of an empty set of reals is zero. -/
def width (n : ℕ) : ℝ := sSup (Set.range (endpoint dep la c (kn := kn) p r (n := n)))

private theorem endpoint_cap {n : ℕ} (a : Endpoint n) :
    endpoint dep la c p r a ≤ cap := by
  unfold endpoint atRequest radius
  dsimp only
  split
  · exact le_max_left ..
  split
  · exact le_rfl
  · exact min_le_left ..

theorem width_le (n : ℕ) : width dep la c kn p r n ≤ cap :=
  Real.sSup_le (by rintro x ⟨a,rfl⟩; exact endpoint_cap dep la c p r a) (le_max_left ..)

include hk in
theorem width_nonneg (n : ℕ) : 0 ≤ width dep la c kn p r n :=
  Real.sSup_nonneg (by
    rintro x ⟨a,rfl⟩
    exact (abs_nonneg _).trans (endpoint_le dep la c hk p r a))

include hk in
theorem error_le_width {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ width dep la c kn p r n := by
  refine (endpoint_le dep la c hk p r a).trans (le_csSup ⟨cap, ?_⟩ ⟨a, rfl⟩)
  rintro x ⟨b,rfl⟩
  exact endpoint_cap dep la c p r b

variable (kn) in
/-- Maximum error allowed by the receiver history on the two ends of
this frame's first cover. No cover means no clock charge. -/
def directedWidth (n : ℕ) : ℝ :=
  sSup (Set.range (directedEndpoint dep la c (kn := kn) p r (n := n)))

private theorem directedEndpoint_cap {n : ℕ} (a : Endpoint n) :
    directedEndpoint dep la c p r a ≤ cap :=
  le_trans (min_le_left _ _) (endpoint_cap dep la c p r a)

include hk in
theorem directedWidth_nonneg (n : ℕ) : 0 ≤ directedWidth dep la c kn p r n :=
  Real.sSup_nonneg (by
    rintro x ⟨a,rfl⟩
    exact (abs_nonneg _).trans (directedEndpoint_le dep la c hk p r a))

include hk in
theorem directedWidth_le (n : ℕ) : directedWidth dep la c kn p r n ≤ width dep la c kn p r n := by
  refine Real.sSup_le ?_ (width_nonneg dep la c hk p r n)
  rintro x ⟨a,rfl⟩
  have h : endpoint dep la c p r a ≤ width dep la c kn p r n :=
    le_csSup ⟨cap, by rintro x ⟨b,rfl⟩; exact endpoint_cap dep la c p r b⟩ (Set.mem_range_self a)
  exact le_trans (min_le_left _ _) h

include hk in
theorem error_le_directedWidth {n : ℕ} (a : Endpoint n) :
    endpointClockError dep la c kn r p n a ≤ directedWidth dep la c kn p r n := by
  refine (directedEndpoint_le dep la c hk p r a).trans (le_csSup ⟨cap, ?_⟩ ⟨a,rfl⟩)
  rintro x ⟨b,rfl⟩
  exact directedEndpoint_cap dep la c p r b

section Mean
omit pop support

/-- Normalize before taking the square root. This permits different
speakers to have different uncertainties and correlated errors. -/
def rms (x : Fin R → ℝ) : ℝ := Real.sqrt ((R : ℝ)⁻¹ * ∑ j, (x j)^2)

theorem rms_sq (x : Fin R → ℝ) : (rms x)^2 = (R : ℝ)⁻¹ * ∑ j, (x j)^2 :=
  Real.sq_sqrt (by positivity)

theorem rms_sq_eq (hR : 0 < R) (x : Fin R → ℝ) :
    ENNReal.ofReal ((rms x)^2) = (R : ℝ≥0∞)⁻¹ * ∑ j, ENNReal.ofReal ((x j)^2) := by
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  rw [rms_sq, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

theorem rms_add (x y : Fin R → ℝ) :
    rms (fun j => x j + y j) ^ 2 ≤ (rms x + rms y) ^ 2 := by
  have hc : (R : ℝ)⁻¹ * (∑ j, x j * y j) ≤ rms x * rms y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, rms_sq, rms_sq, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ x y) (sq_nonneg _)
  rw [rms_sq, add_sq, rms_sq, rms_sq]
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith only [hc]

end Mean

variable (kn) in
def risk (n : ℕ) : ℝ :=
  rms fun j => Real.exp maxClockLogRate * width dep la c kn p j n

/-- A shared duration-weighted second moment for any width with a
finite per-speaker cap. No measurability of the supremum is needed. -/
def widthMoment (w : UnifiedSpace H R → Fin R → ℕ → ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, (unifiedWorld dep ω).accruedFrames
    (fun n => ENNReal.ofReal ((rms fun j => Real.exp maxClockLogRate * w ω j n)^2)) T ∂unifiedMeasure

variable (kn) in
/-- Remaining prior quantity in the clock price. Duration and coverage
remain inside the same integral, including dependence on all actions.
The inequality below only needs the lower Lebesgue integral. -/
def moment : ℝ≥0∞ := widthMoment dep (width dep la c kn)

theorem widthMoment_le {w : UnifiedSpace H R → Fin R → ℕ → ℝ} {ceiling : Fin R → ℝ}
    (hw : ∀ ω j n, w ω j n ∈ Set.Icc 0 (ceiling j)) :
    widthMoment dep w ≤ ENNReal.ofReal ((rms fun j => Real.exp maxClockLogRate * ceiling j)^2) := by
  let peak (j : Fin R) := Real.exp maxClockLogRate * ceiling j
  have h : FrameBound dep (fun _ _ => rms peak) (rms peak) :=
    FrameBound.static (Real.sqrt_nonneg _) (by rw [lintegral_const, measure_univ, mul_one])
  refine le_trans ?_ h.2
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (fun n => ?_) T
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rms_sq, rms_sq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hw ω j n).1)
    (mul_le_mul_of_nonneg_left (hw ω j n).2 (Real.exp_pos _).le) 2

theorem rms_bound {w : UnifiedSpace H R → Fin R → ℕ → ℝ} {ceiling : Fin R → ℝ}
    (hw : ∀ ω j n, w ω j n ∈ Set.Icc 0 (ceiling j)) :
    FrameBound dep (fun ω n => rms fun j => Real.exp maxClockLogRate * w ω j n)
      (Real.sqrt (widthMoment dep w).toReal) := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (widthMoment_le dep hw)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht]
  exact le_rfl

include hk in
theorem risk_bound :
    FrameBound dep (risk dep la c kn) (Real.sqrt (moment dep la c kn).toReal) :=
  rms_bound dep (w := width dep la c kn) (ceiling := fun j => max 0 (startupClockError cfg tp j))
    fun ω j n => ⟨width_nonneg dep la c hk ω j n, width_le dep la c ω j n⟩

variable (kn) in
def directedMoment : ℝ≥0∞ := widthMoment dep (directedWidth dep la c kn)

include hk in
theorem directedRisk_bound :
    FrameBound dep (fun ω n => rms fun j => Real.exp maxClockLogRate * directedWidth dep la c kn ω j n)
      (Real.sqrt (directedMoment dep la c kn).toReal) :=
  rms_bound dep (w := directedWidth dep la c kn) (ceiling := fun j => max 0 (startupClockError cfg tp j))
    fun ω j n => ⟨directedWidth_nonneg dep la c hk ω j n,
      (directedWidth_le dep la c hk ω j n).trans (width_le dep la c ω j n)⟩

section Local

variable (kn) in
/-- A readout of local events only. The request itself supplies the
device report and local time. The preceding events supply both the
receiver state and the two probe intercepts. -/
def readView {α : Type} [Zero α]
    (bound : Fin R → ℕ → ℝ → ℝ → ℝ × ℝ → List (AlgEvent H R ℝ) → α)
    (v : List (Event H R (AlgMsg H R ℝ × CodedSend))) : α :=
  match v.getLast? with
  | some ⟨now, .asked j outputs rep⟩ =>
    let events := v.dropLast.map toAlgEvent
    let h := dep.host j
    let st := runTightHost cfg tp h events
    let orig := stepAskedOrig1 cfg tp st now j outputs rep
    bound j (assocGet st.outCount j 0) now orig (stepAskedSyncPair cfg h st orig)
      events
  | _ => 0

variable (kn) in
def fromView := readView dep la c kn fun j b now orig sp events =>
  radius drift cfg tp j b now orig sp (events.foldl (update drift dep.sender) none)

variable [Fintype H]

/-- The same events and correction with oscillator and path data supplied
only to the offline checker. -/
def directedSlot (k : ℕ) : ℝ :=
  readView dep la c kn (fun j b now orig sp events =>
    let rate := receiverRate dep p (dep.host j)
    directed cfg tp j b now orig sp (events.foldl (update drift dep.sender) none)
      (oneWay p dep.sender (dep.host j)) (oneWay p (dep.host j) dep.sender)
      rate (events.foldl (update rate dep.sender) none)) (requestView dep la c hk r k p)

/-- Evaluate the same readout at the request for a particular output.
There is no test for actual device success in the readout. -/
def atSlot (k : ℕ) : ℝ := fromView dep la c kn (requestView dep la c hk r k p)

/-- Keep the correction signed until the midpoint has been applied.
Its absolute value is exactly endpointClockError. -/
def signedError {n : ℕ} (a : Endpoint n) : ℝ :=
  let h := dep.host r
  let st := tightHostStateAt dep la c kn (W) la h a.m
  let now := (readAt) h (((W).speaker r).asked a.b)
  let orig := stepAskedOrig1 cfg tp st now r (((W).speaker r).block a.b)
    (((W).speaker r).reported a.b)
  let sp := stepAskedSyncPair cfg h st orig
  let est := sp.1 + sp.2 * ((a.k : ℝ) * (1 / dep.rate))
  let t := ((W).speaker r).out a.k
  (est - (orig + (a.k : ℝ) / dep.rate)) - ((readAt) dep.sender t - (readAt) h t)

/-- Both numbers depend only on the event history through this request.
The correction is constant over the entire block. -/
def slotAdjustment (k : ℕ) : ℝ × ℝ :=
  readView dep la c kn (fun j b now orig sp events =>
    adjustment cfg tp j b now orig sp (events.foldl (update drift dep.sender) none))
    (requestView dep la c hk r k p)

/-- Offline residual of the implemented affine correction. The estimator's
target is the relative offset when the block was requested. Only the
analysis can read the sender clock at that instant. -/
def offsetAtRequest (k : ℕ) : ℝ × ℝ :=
  let b := ((W).speaker r).blockOf k
  let ref := (readAt) dep.sender (((W).speaker r).asked b)
  readView dep la c kn (fun j _ now orig sp _ =>
    (Readout.requestShift dep.rate k sp orig (ref - now), Readout.requestDrift cfg j))
    (requestView dep la c hk r k p)

omit [Fintype H] in
private theorem request_block {n : ℕ} (a : Endpoint n) :
    ((W).speaker r).blockOf a.k = a.b :=
  le_antisymm (block_le (((W).speaker r).mem_blockOf a.k) a.inBlock le_rfl)
    (block_le a.inBlock (((W).speaker r).mem_blockOf a.k) le_rfl)

theorem requestView_eq {n : ℕ} (a : Endpoint n) :
    requestView dep la c hk r a.k p =
      ((S).states (W) la a.m).views (dep.host r) ++
        [⟨((W).clock (dep.host r)).read (((W).speaker r).asked a.b),
          .asked r (((W).speaker r).block a.b) (((W).speaker r).reported a.b)⟩] := by
  obtain ⟨hs,he⟩ := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r a.b)
  have hm : requestStep dep la c hk p r a.b = a.m :=
    asked_step_eq (S) (W) la hs he a.next a.requested
  unfold requestView
  dsimp only
  rw [request_block dep la c p r a, hm, asked_step_views (S) (W) la a.requested]
  exact Function.update_self ..

theorem atSlot_eq {n : ℕ} (a : Endpoint n) :
    atSlot dep la c hk p r a.k = endpoint dep la c p r a := by
  have hcnt := ((tightSyncInv_run dep la c hk p la a.m).outRing_good r).1.trans a.next
  unfold atSlot
  rw [requestView_eq dep la c hk p r a, fromView, readView, List.getLast?_concat, List.dropLast_concat]
  unfold endpoint atRequest
  rw [← hcnt]
  rfl

/-- After charging the signed estimation error at the actual request,
only the relative drift inside the callback remains. The estimate can
have arbitrary bias and can depend on the entire delivery history. -/
theorem offsetAtRequest_le {n : ℕ} (a : Endpoint n) :
    let q := offsetAtRequest dep la c hk p r a.k
    |signedError dep la c p r a + q.1| ≤ q.2 := by
  let h := dep.host r
  let t := ((W).speaker r).out a.k
  let s := ((W).speaker r).asked a.b
  let d := fun v => (readAt) dep.sender v - (readAt) h v
  have hd : |d t - d s| ≤ Readout.requestDrift cfg r := by
    rw [Readout.requestDrift]
    by_cases hr : dep.host r = dep.sender
    · rw [ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
      simp only [d,h,hr,sub_self,abs_zero]
      exact le_rfl
    rw [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr)]
    exact (offset_drift dep p h dep.sender (timely dep la c p r a).le).trans
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (end_read dep la c p r a)) drift_nonneg)
  let est := atRequest dep la c p r a fun _ _ orig sp =>
    sp.1 + sp.2 * ((a.k : ℝ) * (1 / dep.rate)) - (orig + (a.k : ℝ) / dep.rate)
  have eq : offsetAtRequest dep la c hk p r a.k = (d s - est, Readout.requestDrift cfg r) := by
    unfold offsetAtRequest
    rw [request_block dep la c p r a, requestView_eq dep la c hk p r a, readView,
      List.getLast?_concat, List.dropLast_concat]
    rfl
  rw [eq]
  change |est - d t + (d s - est)| ≤ _
  rw [show est - d t + (d s - est) = d s - d t by abel, abs_sub_comm]
  exact hd

/-- The receiver's signed interval contains the correction needed at
the selected endpoint, even across reordered probes. It also stays
inside the previous absolute error bound, including the fallback. -/
theorem adjustment_le {n : ℕ} (a : Endpoint n) :
    let q := slotAdjustment dep la c hk p r a.k
    |signedError dep la c p r a + q.1| ≤ q.2 ∧ |q.1| + q.2 ≤ atSlot dep la c hk p r a.k := by
  let h := dep.host r
  let st := tightHostStateAt dep la c kn (W) la h a.m
  let now := (readAt) h (((W).speaker r).asked a.b)
  let orig := stepAskedOrig1 cfg tp st now r (((W).speaker r).block a.b)
    (((W).speaker r).reported a.b)
  let sp := stepAskedSyncPair cfg h st orig
  let band := observed dep la c kn p h dep.sender a.m drift
  let est := sp.1 + sp.2 * ((a.k : ℝ) * (1 / dep.rate)) - (orig + (a.k : ℝ) / dep.rate)
  let t := ((W).speaker r).out a.k
  let off := (readAt) dep.sender t - (readAt) h t
  let w := atSlot dep la c hk p r a.k
  have hw : |est - off| ≤ w :=
    (endpoint_le dep la c hk p r a).trans_eq (atSlot_eq dep la c hk p r a).symm
  have eq : slotAdjustment dep la c hk p r a.k = adjustment cfg tp r a.b now orig sp band := by
    have hc := ((tightSyncInv_run dep la c hk p la a.m).outRing_good r).1.trans a.next
    dsimp only [sp, orig, now]
    rw [slotAdjustment, requestView_eq dep la c hk p r a, readView, List.getLast?_concat,
      List.dropLast_concat, ← hc]
    rfl
  let stop := now + stretch * (dep.speakerLead r + (cfg).outBlockDur r)
  let start := ((a.b * (cfg).outBlock r : ℕ) : ℝ) / dep.rate
  let slope := sp.2 - 1
  let delta := sp.1 - orig + slope * start
  have hz : |est - off + 0| ≤ w ∧ |(0 : ℝ)| + w ≤ w := by
    rw [add_zero, abs_zero, zero_add]
    exact ⟨hw,le_rfl⟩
  rw [eq, adjustment]
  dsimp only
  rw [show radius drift cfg tp r a.b now orig sp band = w from (atSlot_eq dep la c hk p r a).symm]
  split
  · exact hz
  have hv : contains drift ((readAt) h t) off band :=
    weakens dep p (encloses_at_play dep la c hk p r a (global_rate dep p _ _))
  cases he : band with
  | none => exact hz
  | some b =>
    rw [he] at hv
    obtain ⟨l,u⟩ := b
    have hp : drift * (readAt) h t ≤ drift * stop :=
      mul_le_mul_of_nonneg_left (end_read dep la c p r a) drift_nonneg
    have hd : |est - delta| ≤ |slope| * (cfg).outBlockDur r := by
      obtain ⟨hx,hy⟩ := block_span dep la c p r a
      rw [show est - delta = slope * ((a.k : ℝ) / dep.rate - start) by
        unfold est delta slope
        ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx)]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    exact recenter_le hw hd (hv.1.trans (add_le_add le_rfl hp)) ((sub_le_sub_left hp _).trans hv.2)

theorem directedSlot_eq {n : ℕ} (a : Endpoint n) :
    directedSlot dep la c hk p r a.k = directedEndpoint dep la c p r a := by
  have hcnt := ((tightSyncInv_run dep la c hk p la a.m).outRing_good r).1.trans a.next
  unfold directedSlot
  rw [requestView_eq dep la c hk p r a, readView, List.getLast?_concat, List.dropLast_concat]
  unfold directedEndpoint atRequest
  rw [← hcnt]
  rfl

omit [Fintype H] in
private theorem first_pair {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n)
    {f : Endpoint n → ℝ} {g : ℕ → ℝ} (heq : ∀ a, g a.k = f a) (hcap : ∀ a, f a ≤ cap) :
    sSup (Set.range f) = max (g k) (g (k+1)) := by
  obtain ⟨a,ha⟩ := playedEndpoint_exists dep la c kn r p hc hm (.inl rfl)
  obtain ⟨b,hb⟩ := playedEndpoint_exists dep la c kn r p hc hm (.inr rfl)
  have hx := heq a
  have hy := heq b
  rw [ha] at hx
  rw [hb] at hy
  have hu : BddAbove (Set.range f) := ⟨cap, by rintro x ⟨e,rfl⟩; exact hcap e⟩
  refine le_antisymm (csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨a⟩) ?_)
    (max_le (hx.trans_le (le_csSup hu ⟨a,rfl⟩)) (hy.trans_le (le_csSup hu ⟨b,rfl⟩)))
  rintro x ⟨e,rfl⟩
  have he : e.first = k := le_antisymm (le_of_not_gt fun h => e.minimal _ h hc)
    (le_of_not_gt fun h => hm _ h e.covers)
  rw [← heq e]
  rcases e.pair with h|h
  · rw [h,he]; exact le_max_left ..
  · rw [h,he]; exact le_max_right ..

theorem width_eq {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n) :
    width dep la c kn p r n = max (atSlot dep la c hk p r k) (atSlot dep la c hk p r (k+1)) :=
  first_pair dep la c p r hc hm (atSlot_eq dep la c hk p r) (endpoint_cap dep la c p r)

theorem directed_energy {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n) :
    (Real.exp maxClockLogRate * directedWidth dep la c kn p r n)^2 =
      energy (directedSlot dep la c hk p r k) (directedSlot dep la c hk p r (k+1)) := by
  rw [directedWidth, first_pair dep la c p r hc hm (directedSlot_eq dep la c hk p r)
    (directedEndpoint_cap dep la c p r), energy, maxClockLogRateK_eq, sq]
  rfl

/-- The evaluator charges exactly the two callbacks of this first
cover, even across a block boundary. -/
theorem covered_energy {n k : ℕ} (hc : Covers ((S).plays (W) la r) k n)
    (hm : ∀ j < k, ¬ Covers ((S).plays (W) la r) j n) :
    (Real.exp maxClockLogRate * width dep la c kn p r n)^2 =
      energy (atSlot dep la c hk p r k) (atSlot dep la c hk p r (k+1)) := by
  rw [width_eq dep la c hk p r hc hm, energy, maxClockLogRateK_eq, sq]
  rfl

omit [Fintype H] in
theorem uncovered_width {n : ℕ} (hm : ¬ PlaysFrame ((S).plays (W) la r) n) :
    width dep la c kn p r n = 0 := by
  have h : Set.range (endpoint dep la c (kn := kn) p r (n := n)) = ∅ := by
    exact Set.eq_empty_of_forall_notMem (by rintro x ⟨a,_⟩; exact hm ⟨a.first,a.covers⟩)
  rw [width, h, Real.sSup_empty]

omit [Fintype H] in
theorem uncovered_directedWidth {n : ℕ} (hm : ¬ PlaysFrame ((S).plays (W) la r) n) :
    directedWidth dep la c kn p r n = 0 := by
  have h : Set.range (directedEndpoint dep la c (kn := kn) p r (n := n)) = ∅ := by
    exact Set.eq_empty_of_forall_notMem (by rintro x ⟨a,_⟩; exact hm ⟨a.first,a.covers⟩)
  rw [directedWidth, h, Real.sSup_empty]

end Local
end Unisono.Solutions.Tight.Bellman.ProbeBand
