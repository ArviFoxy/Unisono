-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeDelivery
import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Unisono.Solutions.Adaptive.ExponentialTail
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Fresh packet draws in the synchronization window

The timer, message and send index are determined before that packet's
private draws can affect the run. A reply can depend on the ping. Bound
each possible reply time separately, and multiply only across disjoint
intervals on the sender clock. No shared field is resampled.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive (sendsAt handle_views_eq coded_step isTimerEvent)

set_option linter.concreteInstances false
local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)

private theorem macCut_nonneg (z : MarkBudget ℝ) : 0 ≤ macCut z :=
  (Real.exp_pos (-z.limit)).le.trans (le_max_left _ (min 1 z.macFloor))

theorem trial_nonneg (J : ℕ) (z : MarkBudget ℝ) : 0 ≤ trialRisk J z := by
  change 0 ≤ min (1 : ℝ) ((J : ℝ) * (macCut z + 3 * Real.exp (-z.limit)))
  exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (macCut_nonneg z) (by positivity)))

section Marks
variable {i j : H} {q : ℕ}

/-- Either a small uniform draw or a large exponential draw. -/
def extreme (src dst : H) (idx : ℕ) (z : MarkBudget ℝ) (p : U) : Prop :=
  p.2 (.pktMacU src dst idx) < macCut z ∨
  p.2 (.pktDropU src dst idx) < Real.exp (-z.limit) ∨
  z.limit < p.2 (.pktJitExp src dst idx) ∨ z.limit < p.2 (.pktMacExp src dst idx)

private def agrees (i j : H) (q : ℕ) (p p' : U) : Prop :=
  p.1 = p'.1 ∧ ∀ v, ¬isLinkPktCoordGe i j q v → p.2 v = p'.2 v

private theorem measurable_extreme (src dst : H) (idx : ℕ) (z : MarkBudget ℝ) :
    MeasurableSet {p : U | extreme src dst idx z p} := by
  have h (v : DynCoord H R) := (measurable_pi_apply v).comp
    (measurable_snd : Measurable fun p : U => p.2)
  exact (measurableSet_lt (h (.pktMacU src dst idx)) measurable_const).union
    ((measurableSet_lt (h (.pktDropU src dst idx)) measurable_const).union
      ((measurableSet_lt measurable_const (h (.pktJitExp src dst idx))).union
        (measurableSet_lt measurable_const (h (.pktMacExp src dst idx)))))

private theorem intersect_mark {B : Set U} (hb : MeasurableSet B)
    (hi : ∀ p p', agrees i j q p p' → p ∈ B → p' ∈ B)
    (v : DynCoord H R) (hv : isLinkPktCoordGe i j q v) {T : Set v.Val} (ht : MeasurableSet T) :
    μ (B ∩ {p | p.2 v ∈ T}) ≤ μ B * dynCoordLaw v T := by
  have hm : MeasurableSet (B ∩ {p | p.2 v ∈ T}) := hb.inter (ht.preimage ((measurable_pi_apply v).comp measurable_snd))
  rw [← setLIntegral_one, ← lintegral_indicator hm, ← lintegral_avg v (measurable_const.indicator hm),
    mul_comm, ← setLIntegral_const, ← lintegral_indicator hb]
  refine lintegral_mono fun p => ?_
  unfold averageCoordinate
  have h : ∀ a, redrawCoordinate v p a ∈ B → p ∈ B := by
    intro a
    refine hi _ _ ⟨rfl,fun u hu => ?_⟩
    exact Function.update_of_ne (show u ≠ v by rintro rfl; exact hu hv) _ _
  by_cases hp : p ∈ B
  · rw [Set.indicator_of_mem hp, ← setLIntegral_one, ← lintegral_indicator ht]
    refine lintegral_mono fun a => ?_
    by_cases ha : a ∈ T
    · rw [Set.indicator_of_mem ha]
      exact Set.indicator_le_self _ _ _
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem]
      exact fun h' => ha (by simpa only [Set.mem_ofPred_eq,redrawCoordinate,Function.update_self] using h'.2)
  · rw [Set.indicator_of_notMem hp, ← lintegral_zero_fun]
    refine lintegral_mono fun a => le_of_eq ?_
    rw [Set.indicator_of_notMem (show redrawCoordinate v p a ∉ B ∩ {p | p.2 v ∈ T} from fun h' => hp (h a h'.1))]
    rfl

private theorem intersect_extreme {B : Set U} (hb : MeasurableSet B)
    (hi : ∀ p p', agrees i j q p p' → p ∈ B → p' ∈ B)
    {z : MarkBudget ℝ} (hz : 0 ≤ z.limit) :
    μ (B ∩ {p | extreme i j q z p}) ≤ μ B * ENNReal.ofReal (markTail z) := by
  have hu := uniform_Iio (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  have hm := uniform_Iio (m := macCut z)
    (max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)) (min_le_left 1 z.macFloor))
  have he := unitExp_Ioi_eq hz
  have h₁ := intersect_mark hb hi (.pktMacU i j q) ⟨rfl,rfl,le_rfl⟩
    (measurableSet_Iio (a := macCut z))
  have h₂ := intersect_mark hb hi (.pktDropU i j q) ⟨rfl,rfl,le_rfl⟩
    (measurableSet_Iio (a := Real.exp (-z.limit)))
  have h₃ := intersect_mark hb hi (.pktJitExp i j q) ⟨rfl,rfl,le_rfl⟩ (measurableSet_Ioi (a := z.limit))
  have h₄ := intersect_mark hb hi (.pktMacExp i j q) ⟨rfl,rfl,le_rfl⟩ (measurableSet_Ioi (a := z.limit))
  unfold extreme
  simp only [Set.ofPred_or,Set.inter_union_distrib_left]
  refine le_trans (measure_union_le _ _) (le_trans (add_le_add h₁
    (le_trans (measure_union_le _ _) (add_le_add h₂
      (le_trans (measure_union_le _ _) (add_le_add h₃ h₄))))) ?_)
  change μ B * unitUniform (Set.Iio (macCut z)) +
    (μ B * unitUniform (Set.Iio (Real.exp (-z.limit))) +
      (μ B * unitExp (Set.Ioi z.limit) + μ B * unitExp (Set.Ioi z.limit))) ≤
        μ B * ENNReal.ofReal (macCut z + 3 * Real.exp (-z.limit))
  rw [hm,hu,he,ENNReal.ofReal_add (macCut_nonneg z) (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)
end Marks

variable [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "rs" => Clock.read (World.clock (W) dep.sender)

section Sends
variable (i j : H) (test : AlgMsg H R ℝ → Bool) (k q n : ℕ)

private def chosen : Prop :=
  let st := (S).states (W) la k
  (∃ idx, earliest (st.toState.key (W)) st.toState.due = some (.timer idx) ∧
    st.timers[idx]?.map Timer.host = some i) ∧
  (∃ d, firstSendOffset j test (sendsAt S W la k i) = some d ∧ st.sentCount i j + d = q) ∧
  q < ((S).states (W) la (k+1)).sentCount i j

private def shift : ℝ :=
  rs ((S).eventTime (W) la k) - rs ((W).source.capture n)

private theorem timer_at {idx : ℕ} {tm : Timer H}
    (he : earliest (((S).states (W) la k).toState.key (W))
      ((S).states (W) la k).toState.due = some (.timer idx))
    (hg : ((S).states (W) la k).timers[idx]? = some tm) (hi : tm.host = i) :
    (S).eventTime (W) la k = tm.time ∧
    ((S).states (W) la (k+1)).views i = ((S).states (W) la k).views i ++
      [⟨((W).clock i).read tm.time,.timer⟩] := by
  constructor
  · unfold CodedSolution.eventTime
    rw [he]
    dsimp only [State.key]
    rw [hg]
    rfl
  · rw [CodedSolution.states,CodedState.step,he]
    dsimp only
    rw [hg]
    dsimp only
    rw [handle_views_eq,hi]
    simp

private theorem chosen_iff :
    chosen dep la c kn p i j test k q ↔
    sent dep la c kn p i j test k ((S).eventTime (W) la k) q := by
  constructor
  · rintro ⟨⟨idx,he,hg⟩,⟨d,hd,hq⟩,hl⟩
    obtain ⟨tm,hg,hi⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨ht,hv⟩ := timer_at dep la c kn p i k he hg hi
    refine ⟨idx,tm,d,he,hg,hi,ht.symm,?_,hq,hl⟩
    rw [ht]
    simpa only [sendsAt,hv,List.length_append,List.length_cons,List.length_nil,
      Nat.add_one_ne_self,ite_false] using hd
  · rintro ⟨idx,tm,d,he,hg,hi,_,hd,hq,hl⟩
    obtain ⟨ht,hv⟩ := timer_at dep la c kn p i k he hg hi
    refine ⟨⟨idx,he,Option.map_eq_some_iff.mpr ⟨tm,hg,hi⟩⟩,⟨d,?_,hq⟩,hl⟩
    rw [ht] at hd
    simpa only [sendsAt,hv,List.length_append,List.length_cons,List.length_nil,
      Nat.add_one_ne_self,ite_false] using hd

private theorem views_grow {l : ℕ} (h : k ≤ l) :
    ∃ xs, ((S).states (W) la l).views i = ((S).states (W) la k).views i ++ xs := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm⟩
  | succ l _ ih =>
    obtain ⟨xs,hx⟩ := ih
    obtain ⟨u,e,st,hv,_,_,_,_,hv',_⟩ := coded_step S W la l
    rw [hv', handle_views_eq,hv]
    by_cases h : i = u
    · subst u
      simp [hx]
    · simp [h,hx]

omit pop support in
private theorem measurable_offset [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    (ht : Measurable test) : Measurable (firstSendOffset j test) := by
  let F := H × AlgMsg H R ℝ × CodedSend
  let step (x : F) (o : Option ℕ) :=
    if x.1 = j ∧ test x.2.1 = true then some 0 else o.map fun k => if x.1 = j then k+1 else k
  have e : firstSendOffset j test = fun l => l.reverse.foldl (fun a x => step x a) none := by
    funext l
    rw [← List.foldr_eq_foldl_reverse (f := step)]
    induction l with
    | nil => rfl
    | cons x xs ih => rw [firstSendOffset,List.foldr_cons,ih]
  have rev : Measurable fun l : List F => l.reverse := by
    have aux (xs acc : List F) : xs.foldl (fun a x => x :: a) acc = xs.reverse ++ acc := by
      induction xs generalizing acc with
      | nil => rfl
      | cons x xs ih => rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]; rfl
    rw [show (fun l : List F => l.reverse) = fun l => l.foldl (fun a x => x :: a) [] by
      funext l; rw [aux,List.append_nil]]
    exact measurable_list_foldl (measurable_list_cons measurable_snd (measurable_snd.comp measurable_fst))
      measurable_const measurable_id
  rw [e]
  refine measurable_list_foldl ?_ measurable_const rev
  let V := (List F × Option ℕ) × F
  have hj : MeasurableSet {v : V | v.2.1 = j} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  refine Measurable.ite (hj.inter (measurableSet_eq_fun
    (ht.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const))
    measurable_const ?_
  refine measurable_option_map ?_ (measurable_snd.comp measurable_fst)
  exact Measurable.ite (hj.preimage measurable_fst) (measurable_snd.add (measurable_const (a := (1 : ℕ)))) measurable_snd

omit [DecidableEq H] pop support in
private theorem ping_test : Measurable (isPingMsg (H := H) (R := R)) := by
  have h : Measurable (algMsgEmbed (H := H) (R := R)) := comap_measurable _
  convert ((measurable_const (a := true)).sumElim (measurable_const (a := false))).comp h using 1
  funext m
  cases m <;> rfl

omit [DecidableEq H] pop support in
private theorem pong_test : Measurable (isPongMsg (H := H) (R := R)) := by
  have h : Measurable (algMsgEmbed (H := H) (R := R)) := comap_measurable _
  convert ((measurable_const (a := false)).sumElim
    ((measurable_const (a := true)).sumElim (measurable_const (a := false)))).comp h using 1
  funext m
  cases m <;> rfl

private theorem measurable_chosen [Fintype H] (ht : Measurable test) :
    MeasurableSet {ω : U | chosen dep la c kn ω i j test k q} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := unifiedWorld_measurableWorld dep
  have hs := unifiedTightSolution_codedMeasurable dep la c kn
  have st := measurable_codedStates_of_world hw hs la
  have hv (l) := (measurable_pi_apply i).comp (measurable_cst_views.comp (st l))
  have hc (l) := (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_cst_sentCount.comp (st l)))
  have hm : Measurable fun ω => sendsAt S (unifiedWorld dep ω) la k i :=
    Measurable.ite (measurableSet_eq_fun (measurable_list_length (hv (k+1)))
      (measurable_list_length (hv k))) measurable_const
        (measurable_codedAction_sends.comp ((hs i).comp (hv (k+1))))
  unfold chosen
  simp only [Set.ofPred_and,Set.ofPred_exists]
  refine .inter (.iUnion fun idx => .inter ?_ ?_) (.inter (.iUnion fun d => .inter ?_ ?_) ?_)
  · exact measurableSet_eq_fun (measurable_codedSchedule hw (st k)).1 measurable_const
  · exact measurableSet_eq_fun (measurable_option_map (measurable_timer_host_gen.comp measurable_snd)
      (measurable_list_getElem?_const (measurable_cst_timers.comp (st k)) idx)) measurable_const
  · exact measurableSet_eq_fun ((measurable_offset j test ht).comp hm) measurable_const
  · exact measurableSet_eq_fun ((hc k).add measurable_const) measurable_const
  · exact measurableSet_lt measurable_const (hc (k+1))

omit pop support in
private theorem meas_diff [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    {world : U → World H R} (hw : MeasurableWorld dep world)
    {σ : CodedSolution H R (AlgMsg H R ℝ)} (hs : CodedMeasurableSolution σ) :
    Measurable fun ω => ((world ω).clock dep.sender).read (σ.eventTime (world ω) la k) -
      ((world ω).clock dep.sender).read ((world ω).source.capture n) := by
  have atTime {t : U → Time} (ht : Measurable t) :
      Measurable fun ω => ((world ω).clock dep.sender).read (t ω) :=
    (hw.clock_read dep.sender).comp (measurable_id.prodMk ht)
  exact (atTime (measurable_codedEventTime_of_world hw hs la k)).sub (atTime (hw.capture n))

private theorem measurable_shift [Fintype H] :
    Measurable fun ω => shift dep la c kn ω k n := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact meas_diff dep la k n (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn)

private theorem transfer {i' j' : H} {Q : ℕ} {p' : U} (ha : agrees i' j' Q p p')
    (hc : ((S).states (W) la k).sentCount i' j' ≤ Q) :
    shift dep la c kn p k n = shift dep la c kn p' k n ∧
    (chosen dep la c kn p i j test k q → chosen dep la c kn p' i j test k q) := by
  rcases p with ⟨θ,ω⟩
  rcases p' with ⟨θ',ω'⟩
  obtain ⟨he,ha⟩ := ha
  change θ = θ' at he
  subst θ'
  have h := states_eq_of_pktCoords_eq_lt S dep la θ i' j' Q ha k hc
  obtain ⟨hv,hd,hb,ht,_⟩ := unifiedWorld_eq_off_pktGe dep θ i' j' Q ha
  let w := unifiedWorld dep (θ,ω)
  let w' := unifiedWorld dep (θ,ω')
  obtain ⟨he,hs,_⟩ := same_decision S w la i w' hv hd hb ht rfl rfl k h
  have hk' (st : State H R (AlgMsg H R ℝ × CodedSend)) : st.key w = st.key w' := by
    funext d
    cases d with
    | handed _ => simp only [State.key,hd,w,w']
    | asked _ _ => simp only [State.key,hb,w,w']
    | arrival _ | timer _ => rfl
  constructor
  · unfold shift
    rw [he,hv,hd]
  · unfold chosen
    dsimp only
    rw [sent_step,sent_step S w' la i j k,h,hs,hk']
    exact id

private theorem chosen_view (h : chosen dep la c kn p i j test k q) :
    ((S).states (W) la (k+1)).views i = ((S).states (W) la k).views i ++
      [⟨((W).clock i).read ((S).eventTime (W) la k),.timer⟩] := by
  obtain ⟨idx,he,hg⟩ := h.1
  obtain ⟨tm,hg,hi⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨ht,hv⟩ := timer_at dep la c kn p i k he hg hi
  rw [ht,hv]

include hk in
private theorem timer_sep {k l q v : ℕ} (h : k < l)
    (hk' : chosen dep la c kn p i j test k q) (hl : chosen dep la c kn p i j test l v) :
    ((W).clock i).read ((S).eventTime (W) la k) + (tp).tick ≤
      ((W).clock i).read ((S).eventTime (W) la l) := by
  obtain ⟨xs,hxs⟩ := views_grow dep la c kn p i (k+1) h
  have hp := unifiedTightSolution_timerEvents_pairwise dep la c hk.syncUpdatePeriod_pos (W) la i (l+1)
  rw [chosen_view dep la c kn p i j test l v hl,hxs,chosen_view dep la c kn p i j test k q hk',
    List.filter_append,List.filter_append,List.filter_append] at hp
  exact (List.pairwise_append.mp hp).2.2
    ⟨((W).clock i).read ((S).eventTime (W) la k),.timer⟩ (by simp [isTimerEvent])
    ⟨((W).clock i).read ((S).eventTime (W) la l),.timer⟩ (by simp [isTimerEvent])
end Sends

section Intervals
variable (i j : H) (test : AlgMsg H R ℝ → Bool) (n : ℕ) (x y : ℝ) (z : MarkBudget ℝ)

private def selected (v : ℕ × ℕ) : Prop :=
  x < shift dep la c kn p v.1 n ∧ shift dep la c kn p v.1 n ≤ y ∧
    chosen dep la c kn p i j test v.1 v.2

/-- First message of the requested type sent to the destination at a
timer in the half-open interval relative to the capture of frame n. -/
def hit : Prop :=
  ∃ k t q, x < rs t - rs ((W).source.capture n) ∧ rs t - rs ((W).source.capture n) ≤ y ∧
    sent dep la c kn p i j test k t q ∧ extreme i j q z p

private theorem hit_iff :
    hit dep la c kn p i j test n x y z ↔
      ∃ v, selected dep la c kn p i j test n x y v ∧ extreme i j v.2 z p := by
  constructor
  · rintro ⟨k,t,q,hx,hy,hs,he⟩
    have ht : (S).eventTime (W) la k = t := by
      obtain ⟨idx,tm,d,h₁,h₂,h₃,h₄,_⟩ := hs
      exact (timer_at dep la c kn p i k h₁ h₂ h₃).1.trans h₄
    subst t
    exact ⟨(k,q),⟨hx,hy,(chosen_iff dep la c kn p i j test k q).mpr hs⟩,he⟩
  · rintro ⟨⟨k,q⟩,⟨hx,hy,hs⟩,he⟩
    exact ⟨k,_,q,hx,hy,(chosen_iff dep la c kn p i j test k q).mp hs,he⟩

private theorem measurable_selected [Fintype H] (ht : Measurable test) (v : ℕ × ℕ) :
    MeasurableSet {ω | selected dep la c kn ω i j test n x y v} := by
  have hm := measurable_shift dep la c kn v.1 n
  exact (measurableSet_lt measurable_const hm).inter ((measurableSet_le hm measurable_const).inter
    (measurable_chosen dep la c kn i j test v.1 v.2 ht))

private theorem measurable_hit [Fintype H] (ht : Measurable test) :
    MeasurableSet {ω | hit dep la c kn ω i j test n x y z} := by
  simp only [hit_iff,Set.ofPred_exists]
  exact .iUnion fun v => (measurable_selected dep la c kn i j test n x y ht v).inter
    (measurable_extreme i j v.2 z)

private theorem counts {v : ℕ × ℕ} (hv : selected dep la c kn p i j test n x y v) :
    ((S).states (W) la v.1).sentCount i j ≤ v.2 ∧
      v.2 < ((S).states (W) la (v.1+1)).sentCount i j := by
  obtain ⟨d,_,hd⟩ := hv.2.2.2.1
  exact ⟨hd ▸ Nat.le_add_right _ d,hv.2.2.2.2⟩

private theorem selected_transfer {v : ℕ × ℕ} {a b : H} {Q : ℕ} {p' : U}
    (ha : agrees a b Q p p') (hc : ((S).states (W) la v.1).sentCount a b ≤ Q)
    (hv : selected dep la c kn p i j test n x y v) :
    selected dep la c kn p' i j test n x y v := by
  obtain ⟨he,hs⟩ := transfer dep la c kn p i j test v.1 v.2 n ha hc
  exact ⟨he ▸ hv.1,he ▸ hv.2.1,hs hv.2.2⟩

include hk in
private theorem no_second (hw : (i = dep.sender ∧ y - x ≤ (tp).tick) ∨ y - x ≤ peerTick tp)
    {v u : ℕ × ℕ} (hv : selected dep la c kn p i j test n x y v)
    (hu : selected dep la c kn p i j test n x y u) (h : v.1 < u.1) : False := by
  have hs := timer_sep dep la c kn hk p i j test h hv.2.2 hu.2.2
  have hd : rs ((S).eventTime (W) la u.1) - rs ((S).eventTime (W) la v.1) < y - x := by
    have hx := hv.1
    have hy := hu.2.1
    unfold shift at hx hy
    linarith only [hx,hy]
  rcases hw with ⟨rfl,h⟩ | hw
  · linarith only [hd,h,hs]
  have ht := (S).eventTime_mono (W) la h.le
  have hlo := (unifiedWorld_clock_sub_bounds dep p dep.sender ht).1.trans_lt hd
  have hup := (unifiedWorld_clock_sub_bounds dep p i ht).2
  rw [peerTick,ProbeBand.stretch,maxClockLogRateK_eq] at hw
  change y - x ≤ (tp).tick / Real.exp (maxClockLogRate + maxClockLogRate) at hw
  rw [Real.exp_add,le_div_iff₀ (by positivity)] at hw
  have hh := mul_lt_mul_of_pos_right hlo (show 0 < E * E by positivity)
  rw [mul_assoc,mul_comm (_ - _) _,← mul_assoc,← mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul] at hh
  linarith only [hw,hh,hup,hs]

include hk in
private theorem unique_selected (hw : (i = dep.sender ∧ y - x ≤ (tp).tick) ∨ y - x ≤ peerTick tp)
    {v u : ℕ × ℕ} (hv : selected dep la c kn p i j test n x y v)
    (hu : selected dep la c kn p i j test n x y u) : v = u := by
  rcases lt_trichotomy v.1 u.1 with h|h|h
  · exact (no_second dep la c kn hk p i j test n x y hw hv hu h).elim
  · obtain ⟨d,hd,he⟩ := hv.2.2.2.1
    obtain ⟨e,he',hf⟩ := hu.2.2.2.1
    rw [h,he'] at hd
    rw [h,← Option.some.inj hd,hf] at he
    exact Prod.ext h he.symm
  · exact (no_second dep la c kn hk p i j test n x y hw hu hv h).elim
end Intervals

section History
variable (n : ℕ) (t : ℝ) (B : Set (UnifiedSpace H R))

/-- Membership of a history ending at t is determined before any
later send. The boundary moves with the capture time. -/
private def past : Prop :=
  ∀ (ω ω' : U) (a b : H) (Q k : ℕ), agrees a b Q ω ω' →
    ((S).states (unifiedWorld dep ω) la k).sentCount a b ≤ Q →
    t < shift dep la c kn ω k n → ω ∈ B → ω' ∈ B

private theorem past_hit (i j : H) (test : AlgMsg H R ℝ → Bool) (x y : ℝ) (z : MarkBudget ℝ) (hy : y ≤ t) :
    past dep la c kn n t {ω | hit dep la c kn ω i j test n x y z} := by
  intro ω ω' a b Q k ha hc ht hh
  obtain ⟨v,hv,he⟩ := (hit_iff dep la c kn ω i j test n x y z).mp hh
  have hm : Monotone fun l => shift dep la c kn ω l n := by
    intro l l' hl
    exact sub_le_sub (((unifiedWorld dep ω).clock dep.sender).strictMono.monotone
      ((S).eventTime_mono _ la hl)) le_rfl
  have hk' : v.1 < k := lt_of_not_ge fun h => (not_lt.mpr
    (((hm h).trans hv.2.1).trans hy)) ht
  have hcnt : Monotone fun l =>
      ((S).states (unifiedWorld dep ω) la l).sentCount a b := by
    refine monotone_nat_of_le_succ fun l => ?_
    rw [sent_step]
    exact Nat.le_add_right ..
  have hn : ¬ (i = a ∧ j = b ∧ Q ≤ v.2) := by
    rintro ⟨rfl,rfl,h⟩
    have hu := (counts dep la c kn ω i j test n x y hv).2
    exact (not_lt.mpr h) (hu.trans_le ((hcnt hk').trans hc))
  refine (hit_iff dep la c kn ω' i j test n x y z).mpr ⟨v,
    selected_transfer dep la c kn ω i j test n x y ha ((hcnt hk'.le).trans hc) hv,?_⟩
  unfold extreme at he ⊢
  rw [ha.2 (.pktMacU i j v.2) hn,ha.2 (.pktDropU i j v.2) hn,
    ha.2 (.pktJitExp i j v.2) hn,ha.2 (.pktMacExp i j v.2) hn] at he
  exact he

include hk in
private theorem hit_bound [Fintype H] (hb : MeasurableSet B) (hp : past dep la c kn n t B)
    (i j : H) (test : AlgMsg H R ℝ → Bool) (ht : Measurable test) {x y : ℝ} {z : MarkBudget ℝ}
    (hx : t ≤ x) (hw : (i = dep.sender ∧ y - x ≤ (tp).tick) ∨ y - x ≤ peerTick tp)
    (hz : 0 ≤ z.limit) :
    μ (B ∩ {ω | hit dep la c kn ω i j test n x y z}) ≤ μ B * ENNReal.ofReal (markTail z) := by
  let F (v : ℕ × ℕ) := B ∩ {ω | selected dep la c kn ω i j test n x y v}
  have hm (v) : MeasurableSet (F v) :=
    hb.inter (measurable_selected dep la c kn i j test n x y ht v)
  have hdis : Pairwise (Function.onFun Disjoint F) := by
    intro v u h
    exact Set.disjoint_left.mpr fun ω hv hu =>
      h (unique_selected dep la c kn hk ω i j test n x y hw hv.2 hu.2)
  have hsub : (⋃ v, F v) ⊆ B :=
    Set.iUnion_subset fun _ => Set.inter_subset_left
  have hi (v) : μ (F v ∩ {ω | extreme i j v.2 z ω}) ≤ μ (F v) * ENNReal.ofReal (markTail z) := by
    refine intersect_extreme (hm v) ?_ hz
    rintro ω ω' ha ⟨h,hv⟩
    have hc := (counts dep la c kn ω i j test n x y hv).1
    exact ⟨hp ω ω' i j v.2 v.1 ha hc (hx.trans_lt hv.1) h,
      selected_transfer dep la c kn ω i j test n x y ha hc hv⟩
  calc
    _ ≤ μ (⋃ v, F v ∩ {ω | extreme i j v.2 z ω}) := by
      apply measure_mono
      rintro ω ⟨h,he⟩
      obtain ⟨v,hv,he⟩ := (hit_iff dep la c kn ω i j test n x y z).mp he
      exact Set.mem_iUnion.mpr ⟨v,⟨h,hv⟩,he⟩
    _ ≤ ∑' v, μ (F v) * ENNReal.ofReal (markTail z) :=
      (measure_iUnion_le _).trans (tsum_le_tsum hi)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion hdis hm]
      exact mul_le_mul_of_nonneg_right (measure_mono hsub) zero_le

end History

variable (r : Fin R) (n : ℕ) (x L : ℝ) (z : MarkBudget ℝ)

/-- A private extreme in a possible ping or a possible reply. Counting
all replies allows both overwrites and selection after delivery. -/
def noisy : Prop :=
  hit dep la c kn p dep.sender (dep.host r) isPingMsg n x (x+(tp).tick) z ∨
  hit dep la c kn p (dep.host r) dep.sender isPongMsg n x (x+L) z

/-- Every disjoint attempt interval encounters a private extreme. -/
def streak (N : ℕ) : Prop :=
  ∀ m < N, noisy dep la c kn p r n (x+m*L) L z

theorem measurable_streak [Fintype H] (N : ℕ) :
    MeasurableSet {ω | streak dep la c kn ω r n x L z N} := by
  simp only [streak,Set.ofPred_forall]
  exact .iInter fun m => .iInter fun _ =>
    (measurable_hit dep la c kn dep.sender (dep.host r) isPingMsg n _ _ z ping_test).union
      (measurable_hit dep la c kn (dep.host r) dep.sender isPongMsg n _ _ z pong_test)

private theorem past_streak (N : ℕ) (hl : (tp).tick ≤ L) (hL : 0 < L) :
    past dep la c kn n (x+N*L) {ω | streak dep la c kn ω r n x L z N} := by
  intro ω ω' a b Q k ha hc ht hh m hm
  have h : x + (m : ℝ)*L + L ≤ x + N*L := by
    have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_right hm' hL.le]
  rcases hh m hm with hp|hp
  · exact Or.inl (past_hit dep la c kn n _ dep.sender (dep.host r) isPingMsg _ _ z
      ((add_le_add le_rfl hl).trans h) ω ω' a b Q k ha hc ht hp)
  · exact Or.inr (past_hit dep la c kn n _ (dep.host r) dep.sender isPongMsg _ _ z h
      ω ω' a b Q k ha hc ht hp)

omit pop support in
include hk in
theorem peerTick_pos : 0 < peerTick tp := by
  rw [peerTick,ProbeBand.stretch,maxClockLogRateK_eq]
  exact div_pos (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos) (Real.exp_pos _)

section Probability
variable [Fintype H] (B : Set (UnifiedSpace H R))
include hk

private theorem pong_bins (hb : MeasurableSet B) (hp : past dep la c kn n x B)
    (hz : 0 ≤ z.limit) (J : ℕ) :
    μ (B ∩ {ω | hit dep la c kn ω (dep.host r) dep.sender isPongMsg n x
      (x+J*peerTick tp) z}) ≤ J * (μ B * ENNReal.ofReal (markTail z)) := by
  induction J with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    have h : {ω | hit dep la c kn ω (dep.host r) dep.sender isPongMsg n x x z} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω h => ?_
      obtain ⟨_,_,_,h₁,h₂,_⟩ := h
      exact h₁.not_ge h₂
    rw [h,Set.inter_empty,measure_empty]
    exact zero_le
  | succ J ih =>
    have h₁ : x ≤ x + J * peerTick tp :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (peerTick_pos dep la c kn hk).le)
    have h₂ : x + ((J+1 : ℕ) : ℝ)*peerTick tp - (x+J*peerTick tp) ≤ peerTick tp := by
      rw [Nat.cast_succ]; linarith
    have h := hit_bound dep la c kn hk n x B hb hp (dep.host r) dep.sender isPongMsg
      pong_test h₁ (.inr h₂) hz
    rw [Nat.cast_succ (R := ℝ≥0∞),add_mul,one_mul]
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add ih h))
    rintro ω ⟨hw,k,t,q,hx,hy,hs,he⟩
    rcases le_or_gt (((unifiedWorld dep ω).clock dep.sender).read t -
        ((unifiedWorld dep ω).clock dep.sender).read ((unifiedWorld dep ω).source.capture n)) (x + J * peerTick tp) with h|h
    · exact .inl ⟨hw,k,t,q,hx,h,hs,he⟩
    · exact .inr ⟨hw,k,t,q,h,hy,hs,he⟩

private theorem trial_bound (hb : MeasurableSet B) (hp : past dep la c kn n x B)
    (hz : 0 ≤ z.limit) :
    μ (B ∩ {ω | noisy dep la c kn ω r n x L z}) ≤ μ B *
      ENNReal.ofReal (trialRisk (1 + (⌊L / peerTick tp⌋₊ + 1)) z) := by
  let J := ⌊L / peerTick tp⌋₊ + 1
  change _ ≤ μ B * ENNReal.ofReal (min 1 (((1 + J : ℕ) : ℝ) * markTail z))
  rw [ENNReal.ofReal_min,ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min (measure_mono Set.inter_subset_left) ?_
  have hping := hit_bound dep la c kn hk n x B hb hp dep.sender (dep.host r) isPingMsg ping_test
    le_rfl (.inl ⟨rfl,le_of_eq (add_sub_cancel_left x (tp).tick)⟩) hz
  have hpong := pong_bins dep la c kn hk r n x z B hb hp hz J
  have hu : L ≤ J * peerTick tp := by
    apply (div_le_iff₀ (peerTick_pos dep la c kn hk)).mp
    unfold J
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hping hpong).trans (le_of_eq ?_)))
  · rintro ω ⟨hw,h|h⟩
    · exact .inl ⟨hw,h⟩
    obtain ⟨k,t,q,hx,hy,hs⟩ := h
    exact .inr ⟨hw,k,t,q,hx,hy.trans (add_le_add le_rfl hu),hs⟩
  · push_cast
    ring

/-- The private draws alone can support a whole streak with probability
at most a power, even though every send may depend on previous draws. -/
theorem streak_bound (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit) (N : ℕ) :
    μ {ω | streak dep la c kn ω r n x L z N} ≤
      ENNReal.ofReal ((trialRisk (1 + (⌊L / peerTick tp⌋₊ + 1)) z)^N) := by
  rw [ENNReal.ofReal_pow (trial_nonneg _ _)]
  induction N with
  | zero => rw [pow_zero]; exact prob_le_one
  | succ N ih =>
    have hL := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le hl
    have h := trial_bound dep la c kn hk r n (x+N*L) L z _
      (measurable_streak dep la c kn r n x L z N) (past_streak dep la c kn r n x L z N hl hL) hz
    rw [pow_succ]
    refine le_trans (measure_mono ?_) (h.trans (mul_le_mul_of_nonneg_right ih zero_le))
    exact fun _ hh => ⟨fun m hm => hh m (Nat.lt_succ_of_lt hm),hh N (Nat.lt_succ_self N)⟩
end Probability

end Unisono.Solutions.Tight.Bellman.ProbeGrid
