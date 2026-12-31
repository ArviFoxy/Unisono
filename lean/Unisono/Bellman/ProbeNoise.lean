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
private draws can affect the run. A reply can depend on the ping. Charge
only the first response after its receipt, even if a later ping
has overwritten the timestamp. Multiply only across disjoint intervals
on the sender clock. No shared field is resampled.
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
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)

private theorem macCut_nonneg (z : MarkBudget ℝ) : 0 ≤ macCut z :=
  (Real.exp_pos (-z.limit)).le.trans (le_max_left _ (min 1 z.macFloor))

private theorem either_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    eitherRisk a b ∈ Set.Icc (0 : ℝ) 1 := by
  change 0 ≤ a + (1-a)*b ∧ a + (1-a)*b ≤ 1
  have h := sub_nonneg.mpr ha.2
  exact ⟨add_nonneg ha.1 (mul_nonneg h hb.1),
    (add_le_add le_rfl (mul_le_of_le_one_right h hb.2)).trans (by linarith)⟩

private theorem tail_mem (z : MarkBudget ℝ) : markTail z ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : min 1 (Real.exp (-z.limit)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (Real.exp_pos _).le,min_le_left ..⟩
  exact either_mem ⟨le_min zero_le_one (macCut_nonneg z),min_le_left ..⟩
    (either_mem hx (either_mem hx hx))

theorem trial_mem (z : MarkBudget ℝ) : trialRisk z ∈ Set.Icc (0 : ℝ) 1 := by
  have h : min 1 (markTail z) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (tail_mem z).1,min_le_left ..⟩
  exact either_mem h h

theorem trial_nonneg (z : MarkBudget ℝ) : 0 ≤ trialRisk z := (trial_mem z).1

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
    (v : DynCoord H R) (hi : ∀ p a, redrawCoordinate v p a ∈ B → p ∈ B)
    {T : Set v.Val} (ht : MeasurableSet T) :
    μ (B ∩ {p | p.2 v ∈ T}) ≤ μ B * dynCoordLaw v T := by
  have hm : MeasurableSet (B ∩ {p | p.2 v ∈ T}) := hb.inter (ht.preimage ((measurable_pi_apply v).comp measurable_snd))
  rw [← setLIntegral_one, ← lintegral_indicator hm, ← lintegral_avg v (measurable_const.indicator hm),
    mul_comm, ← setLIntegral_const, ← lintegral_indicator hb]
  refine lintegral_mono fun p => ?_
  unfold averageCoordinate
  have h := hi p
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

/-- A fresh coordinate can only add a new extreme if all the other
coordinates avoided theirs. The selected history is fixed under redraw. -/
private theorem add_mark {B : Set U} (hb : MeasurableSet B)
    (hi : ∀ p p', agrees i j q p p' → p ∈ B → p' ∈ B)
    (v : DynCoord H R) (hv : isLinkPktCoordGe i j q v)
    {T : Set v.Val} (ht : MeasurableSet T) {a b : ℝ}
    (hlaw : dynCoordLaw v T = ENNReal.ofReal a) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb' : 0 ≤ b) {C : Set U} (hc : MeasurableSet C)
    (hfix : ∀ p u, p ∈ C → redrawCoordinate v p u ∈ C)
    (h : μ (B ∩ C) ≤ μ B * ENNReal.ofReal b) :
    μ (B ∩ ({p | p.2 v ∈ T} ∪ C)) ≤ μ B * ENNReal.ofReal (eitherRisk a b) := by
  have hnew := intersect_mark (hb.diff hc) v (fun p u h => And.intro
    (hi (redrawCoordinate v p u) p ⟨rfl,fun w hw => Function.update_of_ne (show w ≠ v by rintro rfl; exact hw hv) _ _⟩ h.1)
    (fun hp => h.2 (hfix p u hp))) ht
  rw [hlaw] at hnew
  have hd := sub_nonneg.mpr ha.2
  have hs : B ∩ ({p | p.2 v ∈ T} ∪ C) ⊆ (B ∩ C) ∪ ((B \ C) ∩ {p | p.2 v ∈ T}) := by
    intro p hp
    by_cases h' : p ∈ C
    · exact .inl ⟨hp.1,h'⟩
    exact .inr ⟨⟨hp.1,h'⟩,hp.2.resolve_right h'⟩
  calc
    _ ≤ μ (B ∩ C) + μ (B \ C) * ENNReal.ofReal a :=
      (measure_mono hs).trans ((measure_union_le ..).trans (add_le_add le_rfl hnew))
    _ = μ (B ∩ C) * ENNReal.ofReal (1-a) + μ B * ENNReal.ofReal a := by
      rw [← measure_inter_add_sdiff B hc,add_mul,← add_assoc,← mul_add,
        ← ENNReal.ofReal_add hd ha.1,sub_add_cancel,ENNReal.ofReal_one,mul_one]
    _ ≤ μ B * ENNReal.ofReal b * ENNReal.ofReal (1-a) + μ B * ENNReal.ofReal a :=
      add_le_add (mul_le_mul_of_nonneg_right h zero_le) le_rfl
    _ = μ B * ENNReal.ofReal (a + (1-a)*b) := by
      rw [ENNReal.ofReal_add ha.1 (mul_nonneg hd hb'),ENNReal.ofReal_mul hd]
      ring

private theorem intersect_extreme {B : Set U} (hb : MeasurableSet B)
    (hi : ∀ p p', agrees i j q p p' → p ∈ B → p' ∈ B)
    {z : MarkBudget ℝ} (hz : 0 ≤ z.limit) :
    μ (B ∩ {p | extreme i j q z p}) ≤ μ B * ENNReal.ofReal (markTail z) := by
  let x := Real.exp (-z.limit)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)⟩
  have hm : macCut z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨macCut_nonneg z,max_le hx.2 (min_le_left 1 z.macFloor)⟩
  have h₂ := either_mem hx hx
  have h₃ := either_mem hx h₂
  let h (v : DynCoord H R) := (measurable_pi_apply v).comp
    (measurable_snd : Measurable fun p : U => p.2)
  have he (v : DynCoord H R) (hv : isLinkPktCoordGe i j q v) (p : U) (u : v.Val) :
      redrawCoordinate v p u ∈ B → p ∈ B := by
    apply hi
    exact ⟨rfl,fun w hw => Function.update_of_ne (show w ≠ v by rintro rfl; exact hw hv) _ _⟩
  have h₄ := intersect_mark hb (.pktMacExp i j q) (he _ ⟨rfl,rfl,le_rfl⟩)
    (measurableSet_Ioi (a := z.limit))
  unfold extreme
  simp only [Set.ofPred_or]
  change _ ≤ μ B * ENNReal.ofReal
    (eitherRisk (min 1 (macCut z)) (eitherRisk (min 1 x) (eitherRisk (min 1 x) (min 1 x))))
  rw [min_eq_right hm.2,min_eq_right hx.2]
  have hu := measurableSet_lt (h (.pktDropU i j q)) (measurable_const (a := x))
  have hj := measurableSet_lt (measurable_const (a := z.limit)) (h (.pktJitExp i j q))
  have hf := measurableSet_lt (measurable_const (a := z.limit)) (h (.pktMacExp i j q))
  refine add_mark hb hi (.pktMacU i j q) ⟨rfl,rfl,le_rfl⟩ (measurableSet_Iio (a := macCut z))
    (uniform_Iio hm.2) hm h₃.1 (hu.union (hj.union hf)) ?_ ?_
  · intro p u
    simp only [Set.mem_union,Set.mem_ofPred_eq,redrawCoordinate,Function.update_of_ne,
      ne_eq,reduceCtorEq,not_false_eq_true,imp_self]
  refine add_mark hb hi (.pktDropU i j q) ⟨rfl,rfl,le_rfl⟩ (measurableSet_Iio (a := x))
    (uniform_Iio hx.2) hx h₂.1 (hj.union hf) ?_ ?_
  · intro p u
    simp only [Set.mem_union,Set.mem_ofPred_eq,redrawCoordinate,Function.update_of_ne,
      ne_eq,reduceCtorEq,not_false_eq_true,imp_self]
  refine add_mark hb hi (.pktJitExp i j q) ⟨rfl,rfl,le_rfl⟩ (measurableSet_Ioi (a := z.limit))
    (unitExp_Ioi_eq hz) hx hx.1 hf ?_ ?_
  · intro p u
    simp only [Set.mem_ofPred_eq,redrawCoordinate,Function.update_of_ne,
      ne_eq,reduceCtorEq,not_false_eq_true,imp_self]
  change _ ≤ μ B * unitExp (Set.Ioi z.limit) at h₄
  rw [unitExp_Ioi_eq hz] at h₄
  exact h₄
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

/-- Timer event k sends the first matching message to j at link index q. -/
def chosen : Prop :=
  let st := (S).states (W) la k
  (∃ idx, earliest (st.toState.key (W)) st.toState.due = some (.timer idx) ∧
    st.timers[idx]?.map Timer.host = some i) ∧
  (∃ d, firstSendOffset j test (sendsAt S W la k i) = some d ∧ st.sentCount i j + d = q) ∧
  q < ((S).states (W) la (k+1)).sentCount i j

/-- Sender-clock time relative to the capture of source frame n. -/
def shift : ℝ :=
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
    (S).eventTime (W) la k = (S).eventTime (unifiedWorld dep p') la k ∧
    (chosen dep la c kn p i j test k q ↔ chosen dep la c kn p' i j test k q) := by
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
  · refine ⟨he,?_⟩
    unfold chosen
    dsimp only
    rw [sent_step,sent_step S w' la i j k,h,hs,hk']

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
variable (i j : H) (test : AlgMsg H R ℝ → Bool) (n : ℕ) (x y : ℝ)

/-- An event step and a packet index in the half-open interval (x, y]. -/
def selected (v : ℕ × ℕ) : Prop :=
  x < shift dep la c kn p v.1 n ∧ shift dep la c kn p v.1 n ≤ y ∧
    chosen dep la c kn p i j test v.1 v.2

private theorem measurable_selected [Fintype H] (ht : Measurable test) (v : ℕ × ℕ) :
    MeasurableSet {ω | selected dep la c kn ω i j test n x y v} := by
  have hm := measurable_shift dep la c kn v.1 n
  exact (measurableSet_lt measurable_const hm).inter ((measurableSet_le hm measurable_const).inter
    (measurable_chosen dep la c kn i j test v.1 v.2 ht))

private theorem counts {v : ℕ × ℕ} (hv : selected dep la c kn p i j test n x y v) :
    ((S).states (W) la v.1).sentCount i j ≤ v.2 ∧
      v.2 < ((S).states (W) la (v.1+1)).sentCount i j := by
  obtain ⟨d,_,hd⟩ := hv.2.2.2.1
  exact ⟨hd ▸ Nat.le_add_right _ d,hv.2.2.2.2⟩

private theorem selected_transfer {v : ℕ × ℕ} {a b : H} {Q : ℕ} {p' : U}
    (ha : agrees a b Q p p') (hc : ((S).states (W) la v.1).sentCount a b ≤ Q)
    (hv : selected dep la c kn p i j test n x y v) :
    selected dep la c kn p' i j test n x y v := by
  obtain ⟨he,_,hs⟩ := transfer dep la c kn p i j test v.1 v.2 n ha hc
  exact ⟨he ▸ hv.1,he ▸ hv.2.1,hs.mp hv.2.2⟩

private theorem same_slot {v u : ℕ × ℕ}
    (hv : selected dep la c kn p i j test n x y v)
    (hu : selected dep la c kn p i j test n x y u) (h : v.1 = u.1) : v = u := by
  obtain ⟨d,hd,he⟩ := hv.2.2.2.1
  obtain ⟨e,he',hf⟩ := hu.2.2.2.1
  rw [h,he'] at hd
  rw [h,← Option.some.inj hd,hf] at he
  exact Prod.ext h he.symm

private theorem selected_of_sent {k q : ℕ} {t : Time}
    (hx : x < rs t - rs ((W).source.capture n))
    (hy : rs t - rs ((W).source.capture n) ≤ y)
    (hs : sent dep la c kn p i j test k t q) :
    selected dep la c kn p i j test n x y (k,q) ∧ (S).eventTime (W) la k = t := by
  have ht : (S).eventTime (W) la k = t := by
    obtain ⟨idx,tm,d,h₁,h₂,h₃,h₄,_⟩ := hs
    exact (timer_at dep la c kn p i k h₁ h₂ h₃).1.trans h₄
  subst t
  exact ⟨⟨hx,hy,(chosen_iff dep la c kn p i j test k q).mpr hs⟩,rfl⟩

end Intervals

section Causality
variable (i j : H) (test : AlgMsg H R ℝ → Bool) (n : ℕ) (x y : ℝ)

private theorem sent_mono (a b : H) :
    Monotone fun k => ((S).states (W) la k).sentCount a b := by
  refine monotone_nat_of_le_succ fun l => ?_
  rw [sent_step]
  exact Nat.le_add_right ..

/-- The index is chosen before any draw for that packet. -/
private def predictable (pick : U → ℕ × ℕ → Prop) : Prop :=
  ∀ (ω ω' : U) (a b : H) (Q : ℕ) (v : ℕ × ℕ), agrees a b Q ω ω' →
    ((S).states (unifiedWorld dep ω) la v.1).sentCount a b ≤ Q → pick ω v → pick ω' v

private theorem before_cut {v : ℕ × ℕ} {a b : H} {Q k : ℕ}
    (hv : selected dep la c kn p i j test n x y v) (hl : v.1 < k)
    (hc : ((S).states (W) la k).sentCount a b ≤ Q) :
    ¬ (i = a ∧ j = b ∧ Q ≤ v.2) := by
  rintro ⟨rfl,rfl,h⟩
  have hu := (counts dep la c kn p i j test n x y hv).2
  exact (not_lt.mpr h) (hu.trans_le ((sent_mono dep la c kn p i j hl).trans hc))

omit [DecidableEq H] pop support in
private theorem extreme_iff {a b : H} {Q q : ℕ} {p' : U} (z : MarkBudget ℝ)
    (ha : agrees a b Q p p') (hn : ¬ (i = a ∧ j = b ∧ Q ≤ q)) :
    extreme i j q z p ↔ extreme i j q z p' := by
  unfold extreme
  rw [ha.2 (.pktMacU i j q) hn,ha.2 (.pktDropU i j q) hn,
    ha.2 (.pktJitExp i j q) hn,ha.2 (.pktMacExp i j q) hn]

end Causality

section History
variable (n : ℕ) (t : ℝ) (B : Set (UnifiedSpace H R))

/-- Membership of a history ending at t is determined before any
later send. The boundary moves with the capture time. -/
private def past : Prop :=
  ∀ (ω ω' : U) (a b : H) (Q k : ℕ), agrees a b Q ω ω' →
    ((S).states (unifiedWorld dep ω) la k).sentCount a b ≤ Q →
    t < shift dep la c kn ω k n → ω ∈ B → ω' ∈ B

variable (i j : H) (test : AlgMsg H R ℝ → Bool) (x y : ℝ) (z : MarkBudget ℝ)
  (pick : UnifiedSpace H R → ℕ × ℕ → Prop)
  (hs : ∀ ω v, pick ω v → selected dep la c kn ω i j test n x y v)

/-- A selected packet has a private draw outside the budget. -/
def marked (i j : H) (pick : U → ℕ × ℕ → Prop) (z : MarkBudget ℝ) (ω : U) : Prop :=
  ∃ v, pick ω v ∧ extreme i j v.2 z ω

omit [DecidableEq H] pop support in
private theorem measurable_marked (hm : ∀ v, MeasurableSet {ω | pick ω v}) :
    MeasurableSet {ω : U | marked i j pick z ω} := by
  simp only [marked,Set.ofPred_exists]
  exact .iUnion fun v => (hm v).inter (measurable_extreme _ _ _ _)

include hs in
private theorem past_marked (hpick : predictable dep la c kn pick)
    (hy : y ≤ t) :
    past dep la c kn n t {ω | marked i j pick z ω} := by
  intro ω ω' a b Q k ha hc ht hh
  obtain ⟨v,hv,he⟩ := hh
  have hsel := hs ω v hv
  have hm : Monotone fun l => shift dep la c kn ω l n := by
    intro l l' hl
    exact sub_le_sub (((unifiedWorld dep ω).clock dep.sender).strictMono.monotone
      ((S).eventTime_mono _ la hl)) le_rfl
  have hk' : v.1 < k := lt_of_not_ge fun h => (not_lt.mpr
    (((hm h).trans hsel.2.1).trans hy)) ht
  have hn := before_cut dep la c kn ω i j test n x y hsel hk' hc
  exact ⟨v,hpick ω ω' a b Q v ha ((sent_mono dep la c kn ω a b hk'.le).trans hc) hv,
    (extreme_iff ω i j z ha hn).mp he⟩

include hs in
/-- A predictable choice of at most one packet costs one tail probability,
weighted by the probability that a packet can be selected. -/
private theorem marked_bound (hpick : predictable dep la c kn pick)
    (hb : MeasurableSet B) (hp : past dep la c kn n t B)
    (hmeas : ∀ v, MeasurableSet {ω | pick ω v})
    (hu : ∀ ω {v w}, pick ω v → pick ω w → v = w) (hx : t ≤ x) (hz : 0 ≤ z.limit)
    (A : Set U) (hd : ∀ ω v, ω ∈ B → pick ω v → ω ∈ A) :
    μ (B ∩ {ω | marked i j pick z ω}) ≤ μ A * ENNReal.ofReal (min 1 (markTail z)) := by
  let F (v : ℕ × ℕ) := B ∩ {ω | pick ω v}
  have hm (v) : MeasurableSet (F v) := hb.inter (hmeas v)
  have hdis : Pairwise (Function.onFun Disjoint F) := by
    intro v u h
    exact Set.disjoint_left.mpr fun ω hv hw => h (hu ω hv.2 hw.2)
  have hsub : (⋃ v, F v) ⊆ A :=
    Set.iUnion_subset fun v ω h => hd ω v h.1 h.2
  have hi (v) : μ (F v ∩ {ω | extreme i j v.2 z ω}) ≤
      μ (F v) * ENNReal.ofReal (min 1 (markTail z)) := by
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one,mul_min_of_nonneg _ _ zero_le,mul_one]
    refine le_min (measure_mono Set.inter_subset_left)
      (intersect_extreme (i := i) (j := j) (q := v.2) (hm v) ?_ hz)
    rintro ω ω' ha ⟨h,hv⟩
    have hsel := hs ω v hv
    have hc := (counts dep la c kn ω i j test n x y hsel).1
    exact ⟨hp ω ω' i j v.2 v.1 ha hc (hx.trans_lt hsel.1) h,
      hpick ω ω' i j v.2 v ha hc hv⟩
  calc
    _ ≤ μ (⋃ v, F v ∩ {ω | extreme i j v.2 z ω}) := by
      apply measure_mono
      rintro ω ⟨h,v,hv,he⟩
      exact Set.mem_iUnion.mpr ⟨v,⟨h,hv⟩,he⟩
    _ ≤ ∑' v, μ (F v) * ENNReal.ofReal (min 1 (markTail z)) :=
      (measure_iUnion_le _).trans (tsum_le_tsum hi)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion hdis hm]
      exact mul_le_mul_of_nonneg_right (measure_mono hsub) zero_le

end History

variable (r : Fin R) (n : ℕ) (x L : ℝ) (z : MarkBudget ℝ)
local notation "peer" => dep.host r
local notation "ping" => fun ω =>
  selected dep la c kn ω dep.sender (peer) isPingMsg n x (x + DerivedParams.tick (tp))
local notation "pong" => fun ω => selected dep la c kn ω (peer) dep.sender isPongMsg n x (x+L)

include hk in
private theorem ping_unique {v u : ℕ × ℕ} (hv : (ping) p v) (hu : (ping) p u) : v = u := by
  have earlier {i j : ℕ × ℕ} (hi : (ping) p i) (hj : (ping) p j) (hl : i.1 < j.1) : False := by
    have hs := timer_sep dep la c kn hk p dep.sender (peer) isPingMsg hl hi.2.2 hj.2.2
    have hx := hi.1
    have hy := hj.2.1
    unfold shift at hx hy
    linarith only [hx,hy,hs]
  exact same_slot dep la c kn p _ _ _ _ _ _ hv hu
    (le_antisymm (le_of_not_gt (earlier hu hv)) (le_of_not_gt (earlier hv hu)))

/-- The ping has arrived at the peer by the current event. -/
def arrived (u : ℕ × ℕ) (l : ℕ) : Prop :=
  let a := (W).network.deliver dep.sender (peer) ((S).eventTime (W) la u.1) u.2
  a.isSome = true ∧ a.getD 0 ≤ (S).eventTime (W) la l

/-- Pick a response after a non-extreme ping. Exclude every later
response even if it falls inside the same delay allowance. -/
def reply (v : ℕ × ℕ) : Prop :=
  (pong) p v ∧ ∃ u, (ping) p u ∧ ¬ extreme dep.sender (peer) u.2 z p ∧ u.1 < v.1 ∧
    arrived dep la c kn p r u v.1 ∧
    ¬ ∃ l q, u.1 < l ∧ l < v.1 ∧ chosen dep la c kn p (peer) dep.sender isPongMsg l q ∧
      arrived dep la c kn p r u l

local notation "answer" => fun ω => reply dep la c kn ω r n x L z

private theorem measurable_arrived [Fintype H] (u : ℕ × ℕ) (l : ℕ) :
    MeasurableSet {ω | arrived dep la c kn ω r u l} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := unifiedWorld_measurableWorld dep
  have ht := measurable_codedEventTime_of_world hw
    (unifiedTightSolution_codedMeasurable dep la c kn) la
  have ha := (hw.deliver dep.sender (peer)).comp
    ((measurable_id.prodMk (ht u.1)).prodMk (measurable_const (a := u.2)))
  exact (measurableSet_eq_fun (measurable_option_isSome ha) (measurable_const (a := true))).inter
    (measurableSet_le (measurable_option_getD (g := fun _ => 0) measurable_const ha) (ht l))

private theorem measurable_reply [Fintype H] (v : ℕ × ℕ) :
    MeasurableSet {ω | (answer) ω v} := by
  have hi := measurable_selected dep la c kn dep.sender (peer) isPingMsg n x
    (x+(tp).tick) ping_test
  have ho := measurable_selected dep la c kn (peer) dep.sender isPongMsg n x (x+L) pong_test
  have compl (P : U → Prop) : {ω | ¬ P ω} = {ω | P ω}ᶜ := rfl
  simp only [reply,Set.ofPred_and,Set.ofPred_exists,compl]
  refine (ho v).inter (.iUnion fun u => (hi u).inter
    ((measurable_extreme _ _ _ _).compl.inter ((MeasurableSet.const _).inter
      ((measurable_arrived dep la c kn r u v.1).inter (MeasurableSet.compl ?_)))))
  exact .iUnion fun l => .iUnion fun q => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((measurable_chosen dep la c kn (peer) dep.sender
      isPongMsg l q pong_test).inter (measurable_arrived dep la c kn r u l)))

include hk in
private theorem reply_unique {v w : ℕ × ℕ} (hv : (answer) p v) (hw : (answer) p w) : v = w := by
  obtain ⟨hv,u,hu,_,huv,ha,hf⟩ := hv
  obtain ⟨hw,u',hu',_,huw,hb,hg⟩ := hw
  obtain rfl := ping_unique dep la c kn hk p r n x hu hu'
  rcases lt_trichotomy v.1 w.1 with hl|hl|hl
  · exact (hg ⟨v.1,v.2,huv,hl,hv.2.2,ha⟩).elim
  · exact same_slot dep la c kn p _ _ _ _ _ _ hv hw hl
  exact (hf ⟨w.1,w.2,huw,hl,hw.2.2,hb⟩).elim

private theorem delivery_eq {a b : H} {Q : ℕ} {p' : U} {u : ℕ × ℕ}
    (ha : agrees a b Q p p') (hne : ¬ (dep.sender = a ∧ (peer) = b ∧ Q ≤ u.2))
    (h : ((S).states (W) la u.1).sentCount a b ≤ Q) :
    (W).network.deliver dep.sender (peer) ((S).eventTime (W) la u.1) u.2 =
      (unifiedWorld dep p').network.deliver dep.sender (peer)
        ((S).eventTime (unifiedWorld dep p') la u.1) u.2 := by
  have hx : dep.sender ≠ a ∨ (peer) ≠ b ∨ u.2 < Q := by
    by_cases he : dep.sender = a
    · by_cases hf : (peer) = b
      · exact .inr (.inr (lt_of_not_ge fun hq => hne ⟨he,hf,hq⟩))
      exact .inr (.inl hf)
    exact .inl he
  rw [(transfer dep la c kn p dep.sender (peer) isPingMsg u.1 u.2 0 ha h).2.1]
  rcases p with ⟨θ,ω⟩
  rcases p' with ⟨θ',ω'⟩
  obtain ⟨he,ha⟩ := ha
  change θ = θ' at he
  subst θ'
  exact ((unifiedWorld_eq_off_pktGe dep θ a b Q ha).2.2.2.2 dep.sender (peer) _ u.2 hx).1

private theorem reply_predictable : predictable dep la c kn (answer) := by
  intro ω ω' a b Q v ha hc hv
  obtain ⟨hs,u,hu,hclean,hl,ha',hfirst⟩ := hv
  have hc' (i : ℕ) (hi : i ≤ v.1) :
      ((S).states (unifiedWorld dep ω) la i).sentCount a b ≤ Q :=
    (sent_mono dep la c kn ω a b hi).trans hc
  have hn := before_cut dep la c kn ω _ _ _ _ _ _ hu hl hc
  have he := delivery_eq dep la c kn ω r (u := u) ha hn (hc' _ hl.le)
  have same (l : ℕ) (hi : l ≤ v.1) :
      arrived dep la c kn ω r u l ↔ arrived dep la c kn ω' r u l := by
    unfold arrived
    rw [he,(transfer dep la c kn ω (peer) dep.sender isPongMsg l 0 n ha (hc' _ hi)).2.1]
  refine ⟨selected_transfer dep la c kn ω _ _ _ _ _ _ ha hc hs,u,
    selected_transfer dep la c kn ω _ _ _ _ _ _ ha (hc' _ hl.le) hu,
    fun h => hclean ((extreme_iff ω _ _ z ha hn).mpr h),hl,(same _ le_rfl).mp ha',?_⟩
  rintro ⟨l,q,h₁,h₂,h₃,h₄⟩
  exact hfirst ⟨l,q,h₁,h₂,(transfer dep la c kn ω (peer) dep.sender isPongMsg l q n
    ha (hc' _ h₂.le)).2.2.mpr h₃,(same _ h₂.le).mpr h₄⟩

/-- Either the ping has an extreme draw or, after a non-extreme
ping, the first eligible reply does. Other sends are irrelevant. -/
def noisy : Prop :=
  marked dep.sender (peer) (ping) z p ∨ marked (peer) dep.sender (answer) z p

theorem noisy_ping {k q : ℕ} {t : Time}
    (hx : x < rs t - rs ((W).source.capture n))
    (hy : rs t - rs ((W).source.capture n) ≤ x + (tp).tick)
    (hs : sent dep la c kn p dep.sender (peer) isPingMsg k t q)
    (he : extreme dep.sender (peer) q z p) :
    noisy dep la c kn p r n x L z :=
  .inl ⟨(k,q),(selected_of_sent dep la c kn p _ _ _ n x _ hx hy hs).1,he⟩

theorem noisy_reply {k q j v : ℕ} {t a b : Time}
    (hx : x < rs t - rs ((W).source.capture n))
    (hy : rs t - rs ((W).source.capture n) ≤ x + (tp).tick)
    (hs : sent dep la c kn p dep.sender (peer) isPingMsg k t q)
    (ha : (W).network.deliver dep.sender (peer) t q = some a)
    (hk' : k < j) (hab : a ≤ b)
    (hf : firstReplyTimer (S) (W) la (peer) k j a)
    (hx' : x < rs b - rs ((W).source.capture n))
    (hy' : rs b - rs ((W).source.capture n) ≤ x + L)
    (hs' : sent dep la c kn p (peer) dep.sender isPongMsg j b v)
    (he : extreme (peer) dep.sender v z p) :
    noisy dep la c kn p r n x L z := by
  by_cases hclean : extreme dep.sender (peer) q z p
  · exact noisy_ping dep la c kn p r n x L z hx hy hs hclean
  obtain ⟨hu,ht⟩ := selected_of_sent dep la c kn p _ _ _ n x _ hx hy hs
  obtain ⟨hv,hb⟩ := selected_of_sent dep la c kn p _ _ _ n x _ hx' hy' hs'
  refine .inr ⟨(j,v),⟨hv,(k,q),hu,hclean,hk',?_,?_⟩,he⟩
  · simp only [arrived,ht,hb,ha,Option.isSome_some,Option.getD_some,true_and]
    exact hab
  rintro ⟨l,s,hl,hj,hc,ha'⟩
  obtain ⟨i,he,hmap⟩ := hc.1
  obtain ⟨tm,hg,hi⟩ := Option.map_eq_some_iff.mp hmap
  have hlt := hf l hl hj i tm he hg hi
  simp only [arrived,ht,ha,Option.isSome_some,Option.getD_some,true_and] at ha'
  exact hlt.not_ge ha'


/-- Indices whose selected ping and first eligible reply avoid extreme
private draws. Failure of the exchange is tested separately. -/
def quiet (N : ℕ) : Finset ℕ :=
  (range N).filter fun m => ¬noisy dep la c kn p r n (x+m*L) L z

/-- The number of attempts left for the physical failure test is small.
With a zero allowance this is exactly a consecutive run of extremes. -/
def streak (N : ℕ) : Prop :=
  (quiet dep la c kn p r n x L z N).card ≤ z.maxQuiet

theorem streak_zero {N : ℕ} (hz : z.maxQuiet = 0) :
    streak dep la c kn p r n x L z N ↔ ∀ m < N, noisy dep la c kn p r n (x+m*L) L z := by
  simp only [streak, hz, Nat.le_zero, card_eq_zero, quiet, filter_eq_empty_iff,
    mem_range, not_not]

/-- Enumerate the cells outside the block [i,i+w) in chronological order. -/
def outsideSlot (i w m : ℕ) := if m < i then m else m+w

omit [DecidableEq H] pop support in
private theorem outsideSlot_mono (i w : ℕ) : StrictMono (outsideSlot i w) := by
  intro a b hab
  unfold outsideSlot
  split_ifs <;> omega

def allNoisy (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ m < N, noisy dep la c kn p r n (x+f m*L) L z

/-- Either too few quiet attempts remain or a single block covers all
of them. Disabling the block test preserves the count-only charge. -/
def windowBad (N : ℕ) : Prop :=
  streak dep la c kn p r n x L z N ∨
    (0 < z.cluster ∧ ∃ i ≤ N - z.cluster,
      allNoisy dep la c kn p r n x L z (outsideSlot i z.cluster) (N - z.cluster))

/-- Start the block at the first quiet attempt, shifting it left if it
would extend past the window. Any quiet attempt outside it is later. -/
theorem windowBad_separation {N : ℕ} (h : ¬ windowBad dep la c kn p r n x L z N) :
    let s := quiet dep la c kn p r n x L z N
    z.maxQuiet < s.card ∧ ∃ a ∈ s, ∃ b ∈ s, a + z.cluster ≤ b := by
  let s := quiet dep la c kn p r n x L z N
  have hc : z.maxQuiet < s.card := lt_of_not_ge fun he => h (.inl he)
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s id (card_pos.mp ((Nat.zero_le _).trans_lt hc))
  refine ⟨hc,a,ha,?_⟩
  by_cases hw : z.cluster = 0
  · exact ⟨a,ha,by rw [hw,add_zero]⟩
  by_contra hn
  apply h
  refine .inr ⟨Nat.pos_of_ne_zero hw,min a (N-z.cluster),min_le_right ..,?_⟩
  intro m hm
  unfold outsideSlot
  split
  · next hlt =>
    by_contra he
    have hmem : m ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
    exact (not_lt_of_ge (show a ≤ m from hmin m hmem)) (lt_min_iff.mp hlt).1
  · next hge =>
    by_contra he
    exact hn ⟨m+z.cluster,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,by omega⟩

/-- Asking for either more quiet attempts or greater separation can
only enlarge the event charged to private draws. -/
theorem windowBad_mono {t : ℝ} {k l w v N : ℕ} (hkl : k ≤ l) (hwv : w ≤ v)
    (h : windowBad dep la c kn p r n x L (.repeated t k w) N) :
    windowBad dep la c kn p r n x L (.repeated t l v) N := by
  by_contra hn
  obtain ⟨hc,a,ha,b,hb,hab⟩ := windowBad_separation dep la c kn p r n x L _ hn
  rcases h with h|⟨_,i,hi,hout⟩
  · exact (not_le_of_gt hc) (le_trans (show
      (quiet dep la c kn p r n x L (.repeated t k w) N).card ≤ k from h) hkl)
  change i ≤ N-w at hi
  change a + v ≤ b at hab
  have hai : i ≤ a := by
    by_contra! hlt
    have h := hout a (hlt.trans_le hi)
    rw [outsideSlot,ite_eq_left hlt] at h
    exact (mem_filter.mp ha).2 h
  have hbn : b < N := mem_range.mp (mem_filter.mp hb).1
  have h := hout (b-w) (show b-w < N-w by omega)
  have he : outsideSlot i w (b-w) = b := by unfold outsideSlot; split <;> omega
  change noisy dep la c kn p r n (x+outsideSlot i w (b-w)*L) L (.repeated t k w) at h
  rw [he] at h
  exact (mem_filter.mp hb).2 h

/-- Count probes without extreme private draws on a fixed finite
selection of slots. The selected indices need not be consecutive. -/
def quietIn (slots : Finset ℕ) : Finset ℕ :=
  slots.filter fun m => ¬noisy dep la c kn p r n (x+m*L) L z

private theorem quiet_insert (N : ℕ) (s : Finset ℕ) (hn : N ∉ s) :
    (quietIn dep la c kn p r n x L z (insert N s)).card =
      (quietIn dep la c kn p r n x L z s).card +
        if noisy dep la c kn p r n (x+N*L) L z then 0 else 1 := by
  have hn' : N ∉ quietIn dep la c kn p r n x L z s := fun h => hn (mem_filter.mp h).1
  unfold quietIn at *
  rw [filter_insert]
  split_ifs <;> first | exact card_insert_of_notMem hn' | rfl

private theorem measurable_noisy [Fintype H] :
    MeasurableSet {ω | noisy dep la c kn ω r n x L z} :=
  (measurable_marked dep.sender (peer) z _
    (measurable_selected dep la c kn _ _ isPingMsg n _ _ ping_test)).union
    (measurable_marked (peer) dep.sender z _ (measurable_reply dep la c kn r n x L z))

theorem measurable_quietIn [Fintype H] (s : Finset ℕ) :
    Measurable fun ω => (quietIn dep la c kn ω r n x L z s).card := by
  induction s using Finset.induction_on with
  | empty => simp only [quietIn,filter_empty,card_empty]; exact measurable_const
  | @insert N s hn ih =>
    have hm := measurable_noisy dep la c kn r n (x+N*L) L z
    simp only [quiet_insert dep la c kn _ r n x L z N s hn]
    exact ih.add (Measurable.ite hm measurable_const measurable_const)

theorem measurable_streak [Fintype H] (N : ℕ) :
    MeasurableSet {ω | streak dep la c kn ω r n x L z N} :=
  measurableSet_le (measurable_quietIn dep la c kn r n x L z (range N)) measurable_const

private theorem measurable_allNoisy [Fintype H] (f : ℕ → ℕ) (N : ℕ) :
    MeasurableSet {ω | allNoisy dep la c kn ω r n x L z f N} := by
  simp only [allNoisy,Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun _ => measurable_noisy dep la c kn r n _ L z

theorem measurable_windowBad [Fintype H] (N : ℕ) :
    MeasurableSet {ω | windowBad dep la c kn ω r n x L z N} := by
  simp only [windowBad,Set.ofPred_or]
  refine (measurable_streak dep la c kn r n x L z N).union ?_
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact (MeasurableSet.const _).inter (.iUnion fun i => (MeasurableSet.const _).inter
    (measurable_allNoisy dep la c kn r n x L z (outsideSlot i z.cluster) _))

private theorem ping_predictable : predictable dep la c kn (ping) :=
  fun ω _ _ _ _ _ ha hc hv => selected_transfer dep la c kn ω _ _ _ _ _ _ ha hc hv

private theorem past_noisy (N m : ℕ) (hm : m < N) (hl : (tp).tick ≤ L) (hL : 0 < L) :
    past dep la c kn n (x+N*L) {ω | noisy dep la c kn ω r n (x+m*L) L z} := by
  intro ω ω' a b Q k ha hc ht hh
  have h : x + (m : ℝ)*L + L ≤ x + N*L := by
    have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_right hm' hL.le]
  rcases hh with hp|hp
  · exact Or.inl (past_marked dep la c kn n _ dep.sender (peer) isPingMsg _ _ z _
      (fun _ _ h => h) (ping_predictable dep la c kn r n _)
      ((add_le_add le_rfl hl).trans h) ω ω' a b Q k ha hc ht hp)
  · exact Or.inr (past_marked dep la c kn n _ (peer) dep.sender isPongMsg _ _ z _
      (fun _ _ h => h.1) (reply_predictable dep la c kn r n _ L z) h
      ω ω' a b Q k ha hc ht hp)

/-- At the next packet selection the exact earlier count is fixed,
including attempts at which no packet was selected. -/
private theorem past_quiet (N i : ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, m < N)
    (hl : (tp).tick ≤ L) (hL : 0 < L) :
    past dep la c kn n (x+N*L) {ω | (quietIn dep la c kn ω r n x L z s).card = i} := by
  rintro ⟨θ,ω⟩ ⟨θ',ω'⟩ a b Q k ha hc ht hh
  obtain ⟨he,hv⟩ := ha
  change θ = θ' at he
  subst θ'
  have hstate := states_eq_of_pktCoords_eq_lt S dep la θ a b Q hv k hc
  have ht' := (transfer dep la c kn (θ,ω) a b isPingMsg k 0 n
    (p' := (θ,ω')) ⟨rfl,hv⟩ hc).1
  have heq : quietIn dep la c kn (θ,ω) r n x L z s = quietIn dep la c kn (θ,ω') r n x L z s := by
    refine filter_congr fun m hm => not_congr ?_
    have hp := past_noisy dep la c kn r n x L z N m (hs m hm) hl hL
    exact ⟨hp _ _ a b Q k ⟨rfl,hv⟩ hc ht,
      hp _ _ a b Q k ⟨rfl,fun u h => (hv u h).symm⟩ (hstate ▸ hc) (ht' ▸ ht)⟩
  exact (congrArg card heq).symm.trans hh

section Rows
omit [DecidableEq H] pop support

private theorem row_length (q : ℝ) (k N : ℕ) : (quietRow q k N).length = k+1 := by
  induction N with
  | zero => exact List.length_replicate
  | succ N ih =>
    unfold quietRow at *
    rw [Nat.repeat,List.length_zipWith,List.length_cons,ih,min_eq_left (Nat.le_succ _)]

private theorem row_initial (q : ℝ) {i k : ℕ} (hi : i ≤ k) :
    (quietRow q k 0).getD i 1 = 1 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [row_length]; omega)]
  exact List.getElem_replicate _

private theorem row_step (q : ℝ) {i k : ℕ} (hi : i ≤ k) (N : ℕ) :
    let row := quietRow q k N
    (quietRow q k (N+1)).getD i 1 = q * row.getD i 1 + (1-q) * (0 :: row).getD i 1 := by
  have h (n) : i < (quietRow q k n).length := by rw [row_length]; omega
  have h' : i < (0 :: quietRow q k N).length := by rw [List.length_cons,row_length]; omega
  dsimp only
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (h _),
    List.getElem?_eq_getElem h',Option.getD_some]
  exact List.getElem_zipWith (f := fun a b : ℝ => q*a+(1-q)*b)
    (l := quietRow q k N) (l' := 0 :: quietRow q k N) (h := h (N+1))

private theorem row_mem {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {i k : ℕ} (hi : i ≤ k)
    (N : ℕ) : 0 ≤ (quietRow q k N).getD i 1 := by
  induction N generalizing i with
  | zero => rw [row_initial _ hi]; exact zero_le_one
  | succ N ih =>
    rw [row_step _ hi]
    refine add_nonneg (mul_nonneg hq.1 (ih hi)) (mul_nonneg (sub_nonneg.mpr hq.2) ?_)
    cases i with
    | zero => rw [List.getD_cons_zero]
    | succ i => rw [List.getD_cons_succ]; exact ih (by omega)

theorem quietTail_nonneg (z : MarkBudget ℝ) (N : ℕ) :
    0 ≤ quietTail (trialRisk z) N z.maxQuiet := by
  unfold quietTail
  split
  · exact zero_le_one
  exact row_mem (trial_mem z) le_rfl N

private theorem row_decreases {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {i k : ℕ} (hi : i ≤ k)
    (N : ℕ) : (quietRow q k (N+1)).getD i 1 ≤ (quietRow q k N).getD i 1 := by
  induction N generalizing i with
  | zero =>
    rw [row_step _ hi,row_initial _ hi]
    cases i with
    | zero => rw [List.getD_cons_zero,mul_zero,add_zero,mul_one]; exact hq.2
    | succ i =>
      rw [List.getD_cons_succ,row_initial _ (Nat.le_of_succ_le hi),mul_one,mul_one,
        add_sub_cancel]
  | succ N ih =>
    conv_rhs => rw [row_step _ hi N]
    rw [row_step _ hi (N+1)]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih hi) hq.1)
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hq.2))
    cases i with
    | zero => rw [List.getD_cons_zero,List.getD_cons_zero]
    | succ i =>
      rw [List.getD_cons_succ,List.getD_cons_succ]
      exact ih (Nat.le_of_succ_le hi)

/-- Extra selected slots can only lower the private packet allowance.
This compares the joint charge with the fixed-size selection. -/
theorem quietTail_antitone (z : MarkBudget ℝ) (k : ℕ) :
    Antitone (fun n => quietTail (trialRisk z) n k) := by
  have h : Antitone (fun n => (quietRow (trialRisk z) k n).getD k 1) :=
    antitone_nat_of_succ_le (row_decreases (trial_mem z) le_rfl)
  intro a b hab
  dsimp only [quietTail]
  split
  · next hb => rw [ite_eq_left (hab.trans hb)]
  split
  · exact (h (Nat.zero_le b)).trans_eq (row_initial _ le_rfl)
  exact h hab

/-- With no allowance for bounded attempts, this recovers the
all-extreme probability used in the receiver's clock energy. -/
theorem quietTail_zero (q : ℝ) (N : ℕ) : quietTail q N 0 = q^N := by
  have h (m) : (quietRow q 0 m).getD 0 1 = q^m := by
    induction m with
    | zero => rw [row_initial _ le_rfl,pow_zero]
    | succ m ih => rw [row_step _ le_rfl,ih,List.getD_cons_zero,mul_zero,add_zero,pow_succ']
  unfold quietTail
  split
  · next hN => rw [Nat.eq_zero_of_le_zero hN,pow_zero]; rfl
  exact h N

theorem windowRisk_nonneg (z : MarkBudget ℝ) (N : ℕ) : 0 ≤ windowRisk z N := by
  unfold windowRisk
  dsimp only
  split
  · exact quietTail_nonneg z N
  rw [quietTail_zero]
  exact add_nonneg (quietTail_nonneg z N)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (trial_nonneg z) _))

end Rows

section Probability
variable [Fintype H] (B : Set (UnifiedSpace H R))
include hk

private theorem trial_bound (hb : MeasurableSet B) (hp : past dep la c kn n x B)
    (hz : 0 ≤ z.limit) :
    μ (B ∩ {ω | noisy dep la c kn ω r n x L z}) ≤ μ B * ENNReal.ofReal (trialRisk z) := by
  let A := {ω | marked dep.sender (peer) (ping) z ω}
  let C := {ω | marked (peer) dep.sender (answer) z ω}
  let a := min 1 (markTail z)
  have ha : 0 ≤ a := le_min zero_le_one (tail_mem z).1
  have hd : 0 ≤ 1 - a := sub_nonneg.mpr (min_le_left ..)
  have hm := measurable_selected dep la c kn dep.sender (peer) isPingMsg n x (x+(tp).tick) ping_test
  have he : μ (B ∩ A) + μ (B \ A) = μ B :=
    measure_inter_add_sdiff B (measurable_marked _ _ z _ hm)
  have hi : μ (B ∩ A) ≤ μ B * ENNReal.ofReal a :=
    marked_bound dep la c kn n x B dep.sender (peer) isPingMsg _ _ z (ping)
      (fun _ _ h => h) (ping_predictable dep la c kn r n x) hb hp hm
      (fun ω => ping_unique dep la c kn hk ω r n x) le_rfl hz B (fun _ _ h _ => h)
  have ho : μ (B ∩ C) ≤ μ (B \ A) * ENNReal.ofReal a := by
    refine marked_bound dep la c kn n x B (peer) dep.sender isPongMsg x (x+L) z (answer)
      (fun _ _ h => h.1) (reply_predictable dep la c kn r n x L z) hb hp
      (measurable_reply dep la c kn r n x L z) (fun ω => reply_unique dep la c kn hk ω r n x L z)
      le_rfl hz _ ?_
    rintro ω v hw ⟨_,u,hu,hclean,_⟩
    refine ⟨hw,?_⟩
    rintro ⟨w,hw,he⟩
    obtain rfl := ping_unique dep la c kn hk ω r n x hu hw
    exact hclean he
  change μ (B ∩ (A ∪ C)) ≤ μ B * ENNReal.ofReal (a + (1-a)*a)
  rw [Set.inter_union_distrib_left,ENNReal.ofReal_add ha (mul_nonneg hd ha),ENNReal.ofReal_mul hd]
  calc
    _ ≤ μ (B ∩ A) + μ (B \ A) * ENNReal.ofReal a :=
      (measure_union_le _ _).trans (add_le_add le_rfl ho)
    _ = μ (B ∩ A) * ENNReal.ofReal (1-a) + μ B * ENNReal.ofReal a := by
      rw [← he,add_mul,← add_assoc,← mul_add,← ENNReal.ofReal_add hd ha,
        sub_add_cancel,ENNReal.ofReal_one,mul_one]
    _ ≤ μ B * ENNReal.ofReal a * ENNReal.ofReal (1-a) + μ B * ENNReal.ofReal a :=
      add_le_add (mul_le_mul_of_nonneg_right hi zero_le) le_rfl
    _ = _ := by ring

omit [Fintype H] hk pop support [DecidableEq H] in
private theorem advance_tail {A D C : Set U} {mass : ℝ≥0∞} (hd : MeasurableSet D) (hsub : D ⊆ A)
    {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : μ A ≤ mass * ENNReal.ofReal a) (hD : μ D ≤ mass * ENNReal.ofReal b)
    (ht : μ ((A \ D) ∩ C) ≤ μ (A \ D) * ENNReal.ofReal q) :
    μ (D ∪ ((A \ D) ∩ C)) ≤ mass * ENNReal.ofReal (q*a + (1-q)*b) := by
  have he : μ D + μ (A \ D) = μ A := by
    have hs : μ (A ∩ D) + μ (A \ D) = μ A := measure_inter_add_sdiff A hd
    rwa [Set.inter_eq_self_of_subset_right hsub] at hs
  have hh := sub_nonneg.mpr hq.2
  calc
    _ ≤ μ D + μ (A \ D) * ENNReal.ofReal q := (measure_union_le ..).trans (add_le_add le_rfl ht)
    _ = μ D * ENNReal.ofReal (1-q) + μ A * ENNReal.ofReal q := by
      rw [← he,add_mul,← add_assoc,← mul_add,← ENNReal.ofReal_add hh hq.1,
        sub_add_cancel,ENNReal.ofReal_one,mul_one]
    _ ≤ mass * ENNReal.ofReal b * ENNReal.ofReal (1-q) +
        mass * ENNReal.ofReal a * ENNReal.ofReal q :=
      add_le_add (mul_le_mul_of_nonneg_right hD zero_le) (mul_le_mul_of_nonneg_right hA zero_le)
    _ = _ := by
      rw [ENNReal.ofReal_add (mul_nonneg hq.1 ha) (mul_nonneg hh hb),
        ENNReal.ofReal_mul hq.1,ENNReal.ofReal_mul hh,mul_add,add_comm,
        mul_assoc,mul_assoc,mul_comm (ENNReal.ofReal a),mul_comm (ENNReal.ofReal b)]

/-- A first-order stochastic bound, with no independence assumption
between exchanges. Given the earlier quiet count, a noisy exchange can
keep the count at the threshold, but can never decrease it. -/
private theorem quiet_bound (hb : MeasurableSet B)
    (hp : ∀ t, past dep la c kn n t B) (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit)
    {K i : ℕ} (hi : i ≤ K) (s : Finset ℕ) :
    μ (B ∩ {ω | (quietIn dep la c kn ω r n x L z s).card ≤ i}) ≤
      μ B * ENNReal.ofReal ((quietRow (trialRisk z) K s.card).getD i 1) := by
  induction s using Finset.induction_on_max generalizing i with
  | empty =>
    rw [card_empty,row_initial _ hi,ENNReal.ofReal_one,mul_one]
    exact measure_mono Set.inter_subset_left
  | insert N s hlt ih =>
    have hn : N ∉ s := fun h => (hlt N h).false
    rw [card_insert_of_notMem hn,row_step _ hi]
    let count (ω : U) := (quietIn dep la c kn ω r n x L z s).card
    let A := B ∩ {ω | count ω ≤ i}
    let D := B ∩ {ω | count ω < i}
    let C := {ω | noisy dep la c kn ω r n (x+N*L) L z}
    have hm := measurable_quietIn dep la c kn r n x L z s
    have hd : MeasurableSet D := hb.inter (measurableSet_lt hm measurable_const)
    have hL := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le hl
    have ht : μ ((A \ D) ∩ C) ≤ μ (A \ D) * ENNReal.ofReal (trialRisk z) := by
      have he : A \ D = B ∩ {ω | count ω = i} := by
        ext ω
        exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 (le_of_not_gt fun e => h.2 ⟨h.1.1,e⟩)⟩,
          fun h => ⟨⟨h.1,le_of_eq h.2⟩, fun e => not_lt_of_ge (ge_of_eq h.2) e.2⟩⟩
      rw [he]
      refine trial_bound dep la c kn hk r n (x+N*L) L z _
        (hb.inter (measurableSet_eq_fun hm measurable_const)) ?_ hz
      intro ω ω' a b Q k ha hc hs h
      exact ⟨hp _ ω ω' a b Q k ha hc hs h.1,
        past_quiet dep la c kn r n x L z N i s hlt hl hL ω ω' a b Q k ha hc hs h.2⟩
    have hs : B ∩ {ω | (quietIn dep la c kn ω r n x L z (insert N s)).card ≤ i} ⊆
        D ∪ ((A \ D) ∩ C) := by
      rintro ω ⟨hw,h⟩
      by_cases hd' : count ω < i
      · exact .inl ⟨hw,hd'⟩
      change (quietIn dep la c kn ω r n x L z (insert N s)).card ≤ i at h
      rw [quiet_insert _ _ _ _ _ _ _ _ _ _ _ _ hn] at h
      unfold count at hd'
      split at h
      · next hc =>
        exact .inr ⟨⟨⟨hw,Nat.le_trans (Nat.le_add_right _ _) h⟩,fun e => hd' e.2⟩,hc⟩
      exact (hd' h).elim
    have hq := trial_mem z
    refine (measure_mono hs).trans (advance_tail (A := A) (D := D) (C := C) hd
      (fun _ h => ⟨h.1,Nat.le_of_lt h.2⟩)
      (row_mem hq hi s.card) ?_ hq (ih hi) ?_ ht)
    · cases i with
      | zero => rw [List.getD_cons_zero]
      | succ i => rw [List.getD_cons_succ]; exact row_mem hq (by omega) s.card
    · cases i with
      | zero =>
        rw [show D = ∅ from Set.eq_empty_of_forall_notMem fun _ h => Nat.not_lt_zero _ h.2,
          measure_empty]
        exact zero_le
      | succ i =>
        rw [List.getD_cons_succ,show D = B ∩ {ω | count ω ≤ i} by
          exact Set.ext fun _ => and_congr_right' Nat.lt_succ_iff]
        exact ih (Nat.le_of_succ_le hi)

/-- The slot selection can use both outage paths. Freeze it by
intersecting with a measurable event invariant under replacing
unseen private packet draws. This also permits the frame weight. -/
theorem quietIn_bound (hb : MeasurableSet B)
    (hp : ∀ (ω ω' : U) (a b : H) (Q : ℕ), ω.1 = ω'.1 →
      (∀ v, ¬isLinkPktCoordGe a b Q v → ω.2 v = ω'.2 v) → ω ∈ B → ω' ∈ B)
    (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit) (s : Finset ℕ) (i : ℕ) :
    μ (B ∩ {ω | (quietIn dep la c kn ω r n x L z s).card ≤ i}) ≤
      μ B * ENNReal.ofReal (quietTail (trialRisk z) s.card i) := by
  unfold quietTail
  split
  · rw [show (s1 : ℝ) = 1 from rfl,ENNReal.ofReal_one,mul_one]
    exact measure_mono Set.inter_subset_left
  exact quiet_bound dep la c kn hk r n x L z B hb
    (fun _ ω ω' a b Q _ ha _ _ => hp ω ω' a b Q ha.1 ha.2) hl hz (le_refl i) s

/-- Advance one sliding test. D has already failed, and B also
includes the prefixes still at risk. Only B \ D needs a fresh draw.
Membership may use the entire earlier pattern of quiet counts. -/
theorem advance_quiet_history (N : ℕ) (D : Set U)
    (hb : MeasurableSet B) (hd : MeasurableSet D) (hsub : D ⊆ B)
    (hp : ∀ (ω ω' : U) (a b : H) (Q : ℕ), ω.1 = ω'.1 →
      (∀ v, ¬isLinkPktCoordGe a b Q v → ω.2 v = ω'.2 v) →
      (∀ s : Finset ℕ, (∀ m ∈ s, m < N) →
        (quietIn dep la c kn ω r n x L z s).card = (quietIn dep la c kn ω' r n x L z s).card) →
      ω ∈ B \ D → ω' ∈ B \ D)
    (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit) {mass : ℝ≥0∞} {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hB : μ B ≤ mass * ENNReal.ofReal v)
    (hD : μ D ≤ mass * ENNReal.ofReal w) :
    μ (D ∪ ((B \ D) ∩ {ω | noisy dep la c kn ω r n (x+N*L) L z})) ≤
      mass * ENNReal.ofReal (trialRisk z * v + (1-trialRisk z) * w) := by
  refine advance_tail hd hsub hv hw (trial_mem z) hB hD ?_
  refine trial_bound dep la c kn hk r n (x+N*L) L z _ (hb.diff hd) ?_ hz
  intro ω ω' a b Q k ha hc ht h
  refine hp ω ω' a b Q ha.1 ha.2 (fun s hs => ?_) h
  have hL := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le hl
  exact (past_quiet dep la c kn r n x L z N _ s hs hl hL ω ω' a b Q k ha hc ht rfl).symm

omit hk [Fintype H] in
private theorem past_source (hp : ∀ ω ω' : U, ω.1 = ω'.1 →
    (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B) :
    ∀ t, past dep la c kn n t B := by
  rintro t ⟨θ,ω⟩ ⟨θ',ω'⟩ a b Q k ⟨he,ha⟩ _ _
  change θ = θ' at he
  subst θ'
  exact hp _ _ rfl (unifiedWorld_eq_off_pktGe dep θ a b Q ha).2.1

/-- The packet selection can change during skipped cells. Only previously
tested cells need to be fixed at the next selected send. -/
private theorem allNoisy_bound (hb : MeasurableSet B)
    (hp : ∀ t, past dep la c kn n t B) (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit)
    {f : ℕ → ℕ} (hf : StrictMono f) (N : ℕ) :
    μ (B ∩ {ω | allNoisy dep la c kn ω r n x L z f N}) ≤
      μ B * ENNReal.ofReal (trialRisk z) ^ N := by
  induction N with
  | zero =>
    rw [pow_zero,mul_one]
    exact measure_mono Set.inter_subset_left
  | succ N ih =>
    let A := B ∩ {ω | allNoisy dep la c kn ω r n x L z f N}
    let C := {ω | noisy dep la c kn ω r n (x+f N*L) L z}
    have ha : past dep la c kn n (x+f N*L) A := by
      intro ω ω' a b Q k he hc ht h
      refine ⟨hp _ ω ω' a b Q k he hc ht h.1,fun m hm => ?_⟩
      exact past_noisy dep la c kn r n x L z _ _ (hf hm) hl
        ((tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le hl)
        ω ω' a b Q k he hc ht (h.2 m hm)
    rw [pow_succ,← mul_assoc]
    refine le_trans (b := μ (A ∩ C)) (measure_mono ?_)
      ((trial_bound dep la c kn hk r n _ L z A
        (hb.inter (measurable_allNoisy dep la c kn r n x L z f N)) ha hz).trans
        (mul_le_mul_of_nonneg_right ih zero_le))
    exact fun _ h => ⟨⟨h.1,fun m hm => h.2 m (Nat.lt_succ_of_lt hm)⟩,h.2 N (Nat.lt_succ_self _)⟩

/-- The same private tail bound holds inside any measurable event
determined by the hyperparameters and the source timeline. Its mass
can be zero. Packet ordinals can depend on the earlier replies. -/
theorem streak_bound (hb : MeasurableSet B)
    (hp : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B)
    (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit) (N : ℕ) :
    μ (B ∩ {ω | streak dep la c kn ω r n x L z N}) ≤
      μ B * ENNReal.ofReal (quietTail (trialRisk z) N z.maxQuiet) := by
  unfold quietTail
  split
  · rw [show (s1 : ℝ) = 1 from rfl,ENNReal.ofReal_one,mul_one]
    exact measure_mono Set.inter_subset_left
  have h := quiet_bound dep la c kn hk r n x L z B hb (past_source dep la c kn n B hp)
    hl hz (le_refl z.maxQuiet) (range N)
  rw [card_range] at h
  exact h

/-- Charge the count test and the possible positions of one short
cluster. The union bound allows arbitrary dependence across positions. -/
theorem windowBad_bound (hb : MeasurableSet B)
    (hp : ∀ ω ω' : U, ω.1 = ω'.1 →
      (unifiedWorld dep ω).source = (unifiedWorld dep ω').source → ω ∈ B → ω' ∈ B)
    (hl : (tp).tick ≤ L) (hz : 0 ≤ z.limit) (N : ℕ) :
    μ (B ∩ {ω | windowBad dep la c kn ω r n x L z N}) ≤
      μ B * ENNReal.ofReal (windowRisk z N) := by
  have hc := streak_bound dep la c kn hk r n x L z B hb hp hl hz N
  by_cases hw : z.cluster = 0
  · simpa only [windowRisk,windowBad,hw,ite_true,lt_self_iff_false,false_and,or_false] using hc
  let M := N - z.cluster
  let E (i : ℕ) := B ∩ {ω | allNoisy dep la c kn ω r n x L z (outsideSlot i z.cluster) M}
  let D := B ∩ {ω | streak dep la c kn ω r n x L z N}
  have h (i : ℕ) : μ (E i) ≤ μ B * ENNReal.ofReal (trialRisk z) ^ M :=
    allNoisy_bound dep la c kn hk r n x L z B hb (past_source dep la c kn n B hp)
      hl hz (outsideSlot_mono _ _) M
  have he : windowRisk z N =
      quietTail (trialRisk z) N z.maxQuiet + (↑(M+1) : ℝ) * trialRisk z ^ M := by
    simp only [windowRisk,ite_eq_right hw,quietTail_zero]
    rfl
  rw [he,ENNReal.ofReal_add (quietTail_nonneg z N)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (trial_nonneg z) _)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (trial_nonneg z),mul_add]
  refine le_trans (b := μ (D ∪ ⋃ i ∈ range (M+1), E i)) (measure_mono ?_)
    ((measure_union_le ..).trans (add_le_add hc ?_))
  · rintro ω ⟨hb',hc'|⟨_,i,hi,hh⟩⟩
    · exact .inl ⟨hb',hc'⟩
    exact .inr (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hb',hh⟩)
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_left_comm]

end Probability

end Unisono.Solutions.Tight.Bellman.ProbeGrid
