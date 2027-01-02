-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Admission

/-!
# The value of releasing one host when all clock offers decline

The sender prices its announced delays and current clock estimates.
The Bellman comparison includes every scheduled destination on the
joint decline event, even if all the quotes are negative. The error
includes the whole continuation, including any playback that persists
after a previous announcement.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.ClockRecovery

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Expected latency and tracking cost for an error with first and
second moments `m` and `v`. The same error affects both terms. -/
def momentCost (w : EvalWeights ℝ) (target delay m v : ℝ) : ℝ :=
  w.latency * (delay + m) + w.tracking *
    ((delay - target) ^ 2 + 2 * (delay - target) * m + v)

/-- At a fixed announced delay the joint price is exact for the
forecast moment set. A constant signed error attains it. This does
not assert that actual playback obeys the forecast budget. -/
theorem timing_greatest (w : EvalWeights ℝ) {risk : ℝ} (hr : 0 ≤ risk)
    (hw : 0 ≤ w.tracking) (x target delay : ℝ) :
    IsGreatest {z | ∃ m v : ℝ, m ^ 2 ≤ v ∧ v ≤ risk * x ^ 2 ∧
      z = momentCost w target delay m v} (recoveryTiming w risk x target delay) := by
  let a := w.latency + (w.tracking + w.tracking) * (delay - target)
  let base := w.latency * delay + w.tracking * ((delay - target) * (delay - target))
  let v := risk * (x * x)
  have hv : 0 ≤ v := mul_nonneg hr (mul_self_nonneg x)
  have eq (m e : ℝ) : momentCost w target delay m e = base + (a * m + w.tracking * e) := by
    unfold momentCost base a
    ring
  change IsGreatest _ (base + (|a| * Real.sqrt v + w.tracking * v))
  simp only [sq x] at *
  constructor
  · by_cases ha : 0 ≤ a
    · refine ⟨Real.sqrt v, v, (Real.sq_sqrt hv).le, le_rfl, ?_⟩
      rw [eq,abs_of_nonneg ha]
    refine ⟨-Real.sqrt v, v, by rw [neg_sq, Real.sq_sqrt hv], le_rfl, ?_⟩
    rw [eq,abs_of_neg (lt_of_not_ge ha),neg_mul,mul_neg]
  rintro z ⟨m,e,hm,he,rfl⟩
  have h : |m| ≤ Real.sqrt v := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hm.trans he)
  rw [eq]
  refine add_le_add le_rfl (add_le_add ?_ (mul_le_mul_of_nonneg_left he hw))
  exact (le_abs_self (a * m)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg a))

/-- Evaluate the same timing price at the positive endpoint and
retain the nonnegative quadratic and absolute-slope terms separately. -/
private theorem timing_lower (w : EvalWeights ℝ) {risk : ℝ} (hr : 0 ≤ risk)
    (hw : 0 ≤ w.tracking) (x target delay : ℝ) :
    w.latency * delay + max (w.latency * Real.sqrt (risk * (x*x)))
      (w.tracking * (risk * (x*x))) ≤ recoveryTiming w risk x target delay := by
  rw [add_max]
  refine max_le ?_ ?_
  · let v := risk * (x*x)
    have hv : 0 ≤ v := mul_nonneg hr (mul_self_nonneg _)
    have hv' : Real.sqrt v ^ 2 ≤ v := (Real.sq_sqrt hv).le
    have h := (timing_greatest w hr hw x target delay).2
      (show momentCost w target delay (Real.sqrt v) v ∈ _ from
        ⟨_,_,hv',by rw [sq],rfl⟩)
    refine le_trans ?_ h
    rw [momentCost,mul_add]
    exact le_add_of_nonneg_right (mul_nonneg hw (by
      nlinarith only [hv', sq_nonneg (delay - target + Real.sqrt v)]))
  change _ ≤ w.latency * delay + w.tracking * ((delay - target) * (delay - target)) +
    (|w.latency + (w.tracking + w.tracking) * (delay - target)| *
      Real.sqrt (risk * (x*x)) + w.tracking * (risk * (x*x)))
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg hw (mul_self_nonneg _)))
    (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))

omit [DecidableEq H] in
private theorem speaker_bounds (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hl : 0 ≤ p.weights.latency) (ht : 0 ≤ p.weights.tracking)
    (hr : 0 ≤ p.knobs.syncRisk) (hc : 0 ≤ p.syncBudget) (r : Fin R)
    {x delay : ℝ} (target : ℝ) (hx : p.syncBudget ≤ x)
    (hd : x + recoveryLead cfg p r ≤ delay) :
    let credit := forecastMissPrice cfg p - recoveryTiming p.weights p.knobs.syncRisk x target delay
    credit ≤ admissionSaving cfg.rate p.knobs.syncRisk x p.weights ∧
    credit ≤ recoveryCreditCap cfg p r := by
  let w := p.weights
  let e (t : ℝ) := p.knobs.syncRisk * (t*t)
  have he : e p.syncBudget ≤ e x :=
    mul_le_mul_of_nonneg_left (mul_self_le_mul_self hc hx) hr
  have hx' : x ≤ delay :=
    (le_add_of_nonneg_right (show 0 ≤ recoveryLead cfg p r from le_max_left ..)).trans hd
  have low := timing_lower w hr ht x target delay
  constructor
  · apply sub_le_sub_left
    refine le_trans ?_ low
    change x * (w.latency + p.knobs.syncRisk * w.tracking * x) ≤ _
    calc
      _ = w.latency * x + w.tracking * e x := by unfold e; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx' hl) (le_max_right ..)
  · refine le_trans ?_ (le_max_right ..)
    apply sub_le_sub_left
    refine le_trans ?_ low
    exact add_le_add (mul_le_mul_of_nonneg_left ((add_le_add_left hx _).trans hd) hl)
      (max_le_max (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hl)
        (mul_le_mul_of_nonneg_left he ht))

omit [DecidableEq H] in
private theorem quote_bounds (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hl : 0 ≤ p.weights.latency) (ht : 0 ≤ p.weights.tracking)
    (hr : 0 ≤ p.knobs.syncRisk) (hc : 0 ≤ p.syncBudget)
    (st : AlgState H R ℝ) {x : ℝ} (hx : p.syncBudget ≤ x) (rs : List (Fin R)) :
    recoveryQuote cfg p st x rs ≤ rs.length *
      max 0 (admissionSaving cfg.rate p.knobs.syncRisk x p.weights) ∧
    recoveryQuote cfg p st x rs ≤
      rs.foldr (fun j z => recoveryCreditCap cfg p j + z) 0 := by
  induction rs with
  | nil => simp only [List.length_nil, Nat.cast_zero, zero_mul]; exact ⟨le_rfl,le_rfl⟩
  | cons r rs ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simp only [recoveryQuote, List.foldr_cons] at ih ⊢
    split
    next hd =>
      have h := speaker_bounds cfg p hl ht hr hc r st.lastTarget hx (of_decide_eq_true hd)
      exact ⟨add_le_add (h.1.trans (le_max_right ..)) ih.1,add_le_add h.2 ih.2⟩
    exact ⟨ih.1.trans (le_add_of_nonneg_left (le_max_left ..)),
      ih.2.trans (le_add_of_nonneg_left (show 0 ≤ recoveryCreditCap cfg p r from le_max_left ..))⟩

private theorem best_spec (v : Fin R → ℝ) (xs : List (Fin R)) :
    let a := bestRecovery v xs
    0 ≤ a.2 ∧ (∀ r ∈ xs, v r ≤ a.2) ∧
      ((a.1 = none ∧ a.2 = 0) ∨ ∃ r, a.1 = some r ∧ 0 < a.2 ∧ a.2 = v r) := by
  induction xs with
  | nil => exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl ⟨rfl,rfl⟩⟩
  | cons r xs ih =>
    rw [bestRecovery]
    dsimp only
    split
    next h =>
      obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp h
      have h₁ : 0 < v r := of_decide_eq_true hp
      have h₂ : (bestRecovery v xs).2 ≤ v r := of_decide_eq_true hm
      refine ⟨h₁.le, ?_, Or.inr ⟨r,rfl,h₁,rfl⟩⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact le_rfl
      exact (ih.2.1 i hmem).trans h₂
    next h =>
      refine ⟨ih.1, ?_, ih.2.2⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · by_contra! hlt
        exact h (Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (ih.1.trans_lt hlt),decide_eq_true hlt.le⟩)
      exact ih.2.1 i hmem

/-- The executable rule maximizes predicted joint saving over holding
and all single destinations. A tie with holding never changes a header. -/
theorem choice_spec (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (st : AlgState H R ℝ)
    (t : ℝ) (act : AlgAction H R ℝ) :
    let a := recoveryChoice cfg tp st t act
    let v := recoveryValue cfg tp st t act
    0 ≤ a.2 ∧ (∀ r, (if allDeclined cfg tp st t then v r else 0) ≤ a.2) ∧
      ((a.1 = none ∧ a.2 = 0) ∨ allDeclined cfg tp st t = true ∧
        ∃ r, a.1 = some r ∧ 0 < a.2 ∧ a.2 = v r) := by
  unfold recoveryChoice
  split
  next h =>
    obtain ⟨hz,hm,ha⟩ := best_spec (recoveryValue cfg tp st t act) (List.finRange R)
    exact ⟨hz,fun r => hm r (List.mem_finRange r),
      ha.imp_right fun hs => ⟨h,hs⟩⟩
  next _ => exact ⟨le_rfl,fun _ => le_rfl,Or.inl ⟨rfl,rfl⟩⟩

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}

def speakers (r : Fin R) : ℕ :=
  ((List.finRange R).filter fun j => decide (dep.host j = dep.host r)).length

/-- Largest fraction of outputs affected directly by one destination. -/
def share : ℝ := ((univ.sup (speakers dep) : ℕ) : ℝ) / R

theorem share_bounds : 0 ≤ share dep ∧ share dep ≤ 1 := by
  have h : univ.sup (speakers dep) ≤ R := by
    refine Finset.sup_le fun i _ => ?_
    simpa only [speakers,List.length_finRange] using
      List.length_filter_le (fun j => decide (dep.host j = dep.host i)) (List.finRange R)
  unfold share
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos R with hR | hR
  · simp [hR]
  rw [div_le_iff₀ (by exact_mod_cast hR : 0 < (R : ℝ)), one_mul]
  exact_mod_cast h

variable [pop : WorldPrior ℝ]

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn

/-- Use the post-handover state and the sender's own reading,
exactly as in the paired replay. -/
def choose (kn : TightKnobs ℝ) (v : List (Event H R (AlgMsg H R ℝ × CodedSend))) :
    Option (Fin R) × ℝ :=
  let params := tightParamsOfDeployment dep la c kn
  let run := runHostStep (cfg) params dep.sender (v.map toAlgEvent)
  v.getLast?.elim (none,0) fun ev => recoveryChoice (cfg) params run.1 ev.reading run.2

omit pop in
private theorem declined {st : AlgState H R ℝ} {t : ℝ}
    (h : allDeclined (cfg) (tp) st t = true) (i : Fin R) :
    dep.host i ≠ dep.sender ∧
      ∃ x, admissionOffer (tp) st (dep.host i) t = some (false,x) := by
  have ha := List.all_eq_true.mp h i (List.mem_finRange i)
  obtain ⟨hd,ho⟩ := Bool.and_eq_true_iff.mp ha
  refine ⟨of_decide_eq_true hd, ?_⟩
  change (admissionOffer (tp) st (dep.host i) t).any (fun u => !u.1) = true at ho
  cases hv : admissionOffer (tp) st (dep.host i) t with
  | none => rw [hv] at ho; cases ho
  | some u =>
    obtain ⟨a,x⟩ := u
    rw [hv] at ho
    cases a
    · exact ⟨x,rfl⟩
    cases ho

variable [TimingSupport pop] [Fintype H] (hk : TightKnobsValid kn) (b : ℕ)
  (L : ℝ≥0) (n : ℕ)

local notation "vAt" => handoverView dep la c hk b
local notation "offer" => handoverOffer dep la c hk
local notation "pick" => choose dep la c kn

def eligible (p : UnifiedSpace H R) : Prop :=
  ∀ i, dep.host i ≠ dep.sender ∧ ∃ x, offer i b p = some (false,x)

theorem eligible_observable :
    MeasurableSet[information dep la c hk b] {p | eligible dep la c hk b p} := by
  let _ : MeasurableSpace (UnifiedSpace H R) := information dep la c hk b
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let f (a : Bool) (_ : ℝ) := if a then (0 : ℝ) else 1
  have hf (i : Fin R) : Measurable fun p => (offer i b p).elim 0 fun u => f u.1 u.2 :=
    ((measurable_handoverOffer dep la c kn i f (fun _ => measurable_const)).comp
      (comap_measurable vAt))
  have eq (o : Option (Bool × ℝ)) :
      (∃ x, o = some (false,x)) ↔ (o.elim 0 fun u => f u.1 u.2) = 1 := by
    rcases o with _ | ⟨(_ | _),x⟩ <;> simp [f]
  unfold eligible
  simp_rw [eq, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_and]
  exact (MeasurableSet.const _).inter ((measurableSet_singleton 1).preimage (hf i))

theorem eligible_measurable : MeasurableSet {p | eligible dep la c hk b p} :=
  information_le dep la c hk b _ (eligible_observable dep la c hk b)

private theorem regret_declined (p : UnifiedSpace H R) (i : Fin R) {x : ℝ}
    (ho : offer i b p = some (false,x)) :
    offerRegret dep la c hk i b p =
      max 0 (admissionSaving dep.rate kn.syncRisk x (EvalWeights.ofWeights c)) := by
  unfold offerRegret admissionAlternative
  dsimp only
  unfold handoverOffer runTightHost at ho
  rw [ho]
  rfl

def onWire (dst : H) (s : H × AlgMsg H R ℝ × Option (ℕ × ℕ)) : Bool :=
  decide (s.1 = dst) && (s.2.1 matches .audio ..)

def scheduled (i : Fin R) (p : UnifiedSpace H R) : Bool :=
  (runHostStep (cfg) (tp) dep.sender ((vAt p).map toAlgEvent)).2.sends.any
    (onWire (dep.host i))

/-- Every selected host has a scheduled packet, and the signed sum
of feasible speakers respects both the original clock envelope and
the joint hardware and timing cap. -/
theorem choose_spec (p : UnifiedSpace H R) :
    let a := pick (vAt p)
    (a.1 = none ∧ a.2 = 0) ∨
      eligible dep la c hk b p ∧ ∃ i, a.1 = some i ∧ 0 < a.2 ∧
        scheduled dep la c hk b i p = true ∧
        a.2 ≤ speakers dep i * offerRegret dep la c hk i b p ∧
        a.2 ≤ recoveryHostCap (cfg) (tp) i := by
  let run := runHostStep (cfg) (tp) dep.sender ((vAt p).map toAlgEvent)
  unfold choose
  cases hv : (vAt p).getLast? with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some e =>
    let a := recoveryChoice (cfg) (tp) run.1 e.reading run.2
    rcases (choice_spec (cfg) (tp) run.1 e.reading run.2).2.2 with ha | ⟨hd,i,hi,hp,he⟩
    · exact Or.inl ha
    have hall : eligible dep la c hk b p := by
      intro j
      unfold handoverOffer
      dsimp only
      rw [hv]
      exact declined dep la c hd j
    refine Or.inr ⟨hall,i,hi,hp,?_⟩
    obtain ⟨x,hx⟩ := (hall i).2
    rw [regret_declined dep la c hk b p i hx]
    unfold handoverOffer at hx
    dsimp only at hx
    rw [hv] at hx
    change admissionOffer (tp) run.1 (dep.host i) e.reading = some (false,x) at hx
    change a.2 = recoveryValue (cfg) (tp) run.1 e.reading run.2 i at he
    change 0 < a.2 at hp
    unfold recoveryValue at he
    dsimp only at he
    split at he
    next hs =>
      refine ⟨?_,?_⟩
      · unfold scheduled
        convert hs using 2
        funext s
        rcases s with ⟨h,msg,z⟩
        cases msg <;> rfl
      change a.2 = (admissionOffer (tp) run.1 (dep.host i) e.reading).elim _ _ at he
      rw [hx] at he
      have ht := (admissionOffer_eq _ _ _ _ hx).2.2.1
      have htx : (tp).syncBudget ≤ x := (lt_of_not_ge (mt ht.mpr Bool.false_ne_true)).le
      change a.2 ≤ _ ∧ a.2 ≤ _
      rw [he]
      exact quote_bounds (cfg) (tp) c.latency.coe_nonneg c.tracking.coe_nonneg
        hk.syncRisk_nonneg (tightParams_syncBudget_pos dep la c hk).le run.1 htx
        ((cfg).speakersOn (dep.host i))
    exact (hp.ne' he).elim

open Unisono.Spec.Streaming.RunMeasurable

omit pop [Fintype H] [TimingSupport pop] in
private theorem onWire_measurable [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    (dst : H) : Measurable (onWire (R := R) dst) := by
  have ha : Measurable fun m : AlgMsg H R ℝ => (m matches .audio ..) := by
    have emb : Measurable (algMsgEmbed (H := H) (R := R)) := comap_measurable _
    let tag := fun m : AlgMsg H R ℝ => Sum.elim (fun _ => false)
      (Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
        (Sum.elim (fun _ => true) (fun _ => false)))) (algMsgEmbed m)
    have hm : Measurable tag := by
      refine Measurable.comp ?_ emb
      exact Measurable.sumElim measurable_const (Measurable.sumElim measurable_const
        (Measurable.sumElim measurable_const (Measurable.sumElim measurable_const measurable_const)))
    convert hm using 1
    funext m
    cases m <;> rfl
  have hb : Measurable fun u : H × Bool => decide (u.1 = dst) && u.2 :=
    measurable_of_countable _
  exact hb.comp (measurable_fst.prodMk (ha.comp measurable_snd.fst))

private theorem scheduled_observable (i : Fin R) :
    Measurable[information dep la c hk b] (scheduled dep la c hk b i) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (UnifiedSpace H R) := information dep la c hk b
  let f := onWire (R := R) (dep.host i)
  have hb := (measurable_tightBatch (cfg) (tp) dep.sender).comp (comap_measurable vAt)
  have hor : Measurable fun q : Bool × Bool => q.1 || q.2 := measurable_of_countable _
  have hm := measurable_list_foldl (step := fun _ a y => a || f y)
    (hor.comp (measurable_fst.snd.prodMk
      ((onWire_measurable (R := R) (dep.host i)).comp measurable_snd)))
    (measurable_const (a := false)) hb
  have he (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) (a : Bool) :
      xs.foldl (fun z y => z || f y) a = (a || xs.any f) := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons, ih, Bool.or_assoc, List.any_cons]
  convert hm using 1
  funext p
  rw [he, Bool.false_or]
  rfl

private def quoteAt (i : Fin R) (p : UnifiedSpace H R) : ℝ :=
  if scheduled dep la c hk b i p then
    let st := runTightHost (cfg) (tp) dep.sender ((vAt p).map toAlgEvent)
    recoveryQuote (cfg) (tp) st ((offer i b p).elim 0 Prod.snd) ((cfg).speakersOn (dep.host i))
  else 0

omit pop [Fintype H] [TimingSupport pop] [DecidableEq H] in
private theorem measurable_quote [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] (config : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    {st : Ω → AlgState H R ℝ} (hs : Measurable st) {x : Ω → ℝ} (hx : Measurable x)
    (rs : List (Fin R)) : Measurable fun z => recoveryQuote config p (st z) (x z) rs := by
  have ht : Measurable fun z => (st z).lastTarget :=
    measurable_algState_g2.snd.snd.snd.snd.comp hs
  have he := (measurable_const (a := p.knobs.syncRisk)).mul (hx.mul hx)
  induction rs with
  | nil => exact measurable_const
  | cons i rs ih =>
    let d (z : Ω) := assocGet (st z).levels i (0 : ℝ)
    have hd : Measurable d := (measurable_delayCommand i).snd.comp hs
    have ha := hd.sub ht
    have hb : Measurable fun z => recoveryTiming p.weights p.knobs.syncRisk (x z)
        (st z).lastTarget (d z) :=
      (measurable_const.mul hd |>.add (measurable_const.mul (ha.mul ha))).add
        (((measurable_const.add (measurable_const.mul ha)).abs.mul
          (Real.continuous_sqrt.measurable.comp he)).add (measurable_const.mul he))
    change Measurable fun z => if AlgScalar.le (sAdd (x z) (recoveryLead config p i)) (d z)
      then forecastMissPrice config p - recoveryTiming p.weights p.knobs.syncRisk (x z)
        (st z).lastTarget (d z) + recoveryQuote config p (st z) (x z) rs
      else recoveryQuote config p (st z) (x z) rs
    have eq (a b : ℝ) : (AlgScalar.le a b = true) ↔ a ≤ b := decide_eq_true_iff
    simp only [eq]
    exact Measurable.ite (measurableSet_le (hx.add measurable_const) hd)
      ((measurable_const.sub hb).add ih) ih

private theorem quote_observable (i : Fin R) :
    Measurable[information dep la c hk b] (quoteAt dep la c hk b i) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (UnifiedSpace H R) := information dep la c hk b
  have hx : Measurable fun p => (offer i b p).elim 0 Prod.snd :=
    (measurable_handoverOffer dep la c kn i (fun _ x => x)
      (fun _ => measurable_id)).comp (comap_measurable vAt)
  have hs := (measurable_tightState (cfg) (tp) dep.sender).comp (comap_measurable vAt)
  exact Measurable.ite ((measurableSet_singleton true).preimage
    (scheduled_observable dep la c hk b i))
    (measurable_quote (cfg) (tp) hs hx ((cfg).speakersOn (dep.host i))) measurable_const

omit pop [Fintype H] [TimingSupport pop] [DecidableEq H] in
private theorem measurable_best {Ω : Type} [MeasurableSpace Ω] (v : Ω → Fin R → ℝ)
    (hv : ∀ i, Measurable fun x => v x i) (xs : List (Fin R)) :
    Measurable fun x => (bestRecovery (v x) xs).2 := by
  induction xs with
  | nil => exact measurable_const
  | cons i xs ih =>
    have h (a b : ℝ) : (AlgScalar.lt s0 a && AlgScalar.le b a) = true ↔
        0 < a ∧ b ≤ a := by
      rw [Bool.and_eq_true]
      exact and_congr decide_eq_true_iff decide_eq_true_iff
    simp only [bestRecovery,h,apply_ite Prod.snd]
    exact Measurable.ite ((measurableSet_lt measurable_const (hv i)).inter
      (measurableSet_le ih (hv i))) (hv i) ih

/-- Exact predicted release gain, normalized across all speakers.
Unscheduled destinations, unavailable probes and ties with holding
contribute zero. -/
def forecast (p : UnifiedSpace H R) : ℝ := (pick (vAt p)).2 / R

private theorem forecast_eq (p : UnifiedSpace H R) :
    forecast dep la c hk b p =
      if eligible dep la c hk b p then
        (bestRecovery (fun i => quoteAt dep la c hk b i p) (List.finRange R)).2 / R
      else 0 := by
  by_cases he : eligible dep la c hk b p
  · rw [ite_eq_left he]
    have hv : ∃ e, (vAt p).getLast? = some e := by
      unfold handoverView
      rw [handover_views dep la c hk p b]
      simp
    obtain ⟨e,hev⟩ := hv
    let run := runHostStep (cfg) (tp) dep.sender ((vAt p).map toAlgEvent)
    have ho (i : Fin R) : ∃ x, admissionOffer (tp) run.1 (dep.host i) e.reading =
        some (false,x) := by
      obtain ⟨x,hx⟩ := (he i).2
      unfold handoverOffer at hx
      dsimp only at hx
      rw [hev] at hx
      exact ⟨x,hx⟩
    have hd : allDeclined (cfg) (tp) run.1 e.reading = true := by
      refine List.all_eq_true.mpr fun i _ => Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (he i).1,?_⟩
      change (admissionOffer (tp) run.1 (dep.host i) e.reading).any (fun u => !u.1) = true
      rw [(ho i).choose_spec]
      rfl
    have hq : (fun i => quoteAt dep la c hk b i p) =
        recoveryValue (cfg) (tp) run.1 e.reading run.2 := by
      funext i
      unfold quoteAt handoverOffer
      dsimp only
      rw [hev]
      unfold recoveryValue
      dsimp only
      unfold runTightHost
      rw [Option.bind_some]
      have ha : admissionOffer (tp) run.1 ((cfg).host i) e.reading =
          some (false,(ho i).choose) := (ho i).choose_spec
      rw [(ho i).choose_spec,ha]
      congr 1
      unfold scheduled
      congr 2
      funext s
      rcases s with ⟨h,msg,z⟩
      cases msg <;> rfl
    rw [hq]
    unfold forecast choose
    rw [hev]
    change (recoveryChoice (cfg) (tp) run.1 e.reading run.2).2 / R = _
    rw [recoveryChoice,ite_eq_left hd]
  rw [ite_eq_right he]
  have h := (choose_spec dep la c hk b p).resolve_right (fun h => he h.1)
  rw [forecast,h.2,zero_div]

theorem forecast_observable :
    Measurable[information dep la c hk b] (forecast dep la c hk b) := by
  let _ : MeasurableSpace (UnifiedSpace H R) := information dep la c hk b
  rw [funext (forecast_eq dep la c hk b)]
  exact Measurable.ite (eligible_observable dep la c hk b)
    ((measurable_best (fun p i => quoteAt dep la c hk b i p)
      (quote_observable dep la c hk b) (List.finRange R)).div_const _) measurable_const

local notation "t0" => DerivedParams.syncBudget (tightParamsOfDeployment dep la c kn)
local notation "unitPrice" => peerPrice R (EvalWeights.ofWeights c) * TightKnobs.syncRisk kn

/-- Any fixed speaker witnesses the joint event. This avoids summing
over the speakers after choosing a destination from their estimates. -/
theorem radius_eq (p : UnifiedSpace H R) (h : eligible dep la c hk b p) (i : Fin R) :
    offerRadiusSq dep la c hk i b p = t0 ^ 2 := by
  obtain ⟨x,hx⟩ := (h i).2
  unfold offerRadiusSq
  rw [hx]
  obtain ⟨e,_,ho⟩ := Option.bind_eq_some_iff.mp hx
  have ht : t0 < x := lt_of_not_ge (mt (admissionOffer_eq _ _ _ _ ho).2.2.1.mpr Bool.false_ne_true)
  exact min_eq_right (pow_le_pow_left₀ (tightParams_syncBudget_pos dep la c hk).le ht.le _)

/-- Maximum host total after pricing each device at its own hardware
lead. The same host can appear several times without multiplying the
bound, since the sender can release only one destination. -/
def timingCeiling : ℝ :=
  (bestRecovery (recoveryHostCap (cfg) (tp)) (List.finRange R)).2 / R

/-- Joint opportunity per output-second. Keep both clock caps even
when the timing cap is the smaller one on a particular deployment. -/
def ceiling : ℝ :=
  min (share dep * min (admissionPeak dep la c kn) (unitPrice * t0 ^ 2))
    (timingCeiling dep la c (kn := kn))

omit pop [Fintype H] [TimingSupport pop] in
private theorem ceiling_nonneg (h : TightKnobsValid kn) :
    0 ≤ ceiling dep la c (kn := kn) := by
  have hp := mul_nonneg (peerPrice_nonneg R c) h.syncRisk_nonneg
  exact le_min (mul_nonneg (share_bounds dep).1 (le_min (le_max_left ..)
    (mul_nonneg hp (sq_nonneg _))))
    (div_nonneg (best_spec (recoveryHostCap (cfg) (tp)) (List.finRange R)).1 (Nat.cast_nonneg _))

def opportunity (p : UnifiedSpace H R) : ℝ :=
  if eligible dep la c hk b p then ceiling dep la c (kn := kn) else 0

theorem forecast_nonneg (p : UnifiedSpace H R) :
    0 ≤ forecast dep la c hk b p := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  rcases choose_spec dep la c hk b p with ⟨_,h⟩ | ⟨_,_,_,h,_⟩
  · exact h.ge
  exact h.le

/-- The proxy can pay only on the joint event. There is no
independence assumption between the paths to different hosts. -/
theorem forecast_le (hm : 0 < c.missed) (p : UnifiedSpace H R) :
    forecast dep la c hk b p ≤ opportunity dep la c hk b p := by
  have hs := (share_bounds dep).1
  unfold forecast opportunity
  rcases choose_spec dep la c hk b p with ⟨_,ha⟩ | ⟨he,i,_,_,ha⟩
  · rw [ha,zero_div]
    split
    · exact ceiling_nonneg dep la c hk
    exact le_rfl
  rw [ite_eq_left he]
  refine le_min ?_ (div_le_div_of_nonneg_right
    (ha.2.2.trans ((best_spec (recoveryHostCap (cfg) (tp)) (List.finRange R)).2.1
      i (List.mem_finRange i))) (Nat.cast_nonneg _))
  refine (div_le_div_of_nonneg_right ha.2.1 (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  have hb := (offerRegret_min dep la c hk i b hm p).2
  rw [radius_eq dep la c hk b p he i] at hb
  have hc : speakers dep i ≤ univ.sup (speakers dep) := Finset.le_sup (mem_univ i)
  exact mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _))
    (le_min hb.1 hb.2) (le_max_left ..) hs

/-- With no room in the forecast the sender never proposes a release.
The same destinations remain in the policy comparison. -/
theorem hold_of_zero (hm : 0 < c.missed) (hc : ceiling dep la c (kn := kn) = 0)
    (p : UnifiedSpace H R) : pick (vAt p) = (none,0) := by
  rcases choose_spec dep la c hk b p with ⟨ha,hz⟩ | ⟨he,i,_,hp,_⟩
  · exact Prod.ext ha hz
  have hf := forecast_le dep la c hk b hm p
  rw [opportunity,ite_eq_left he,hc] at hf
  exact ((div_pos hp (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))).not_ge hf).elim

/-- Integrate the executable forecast, including packet availability. -/
def allowance : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (forecast dep la c hk b p) ∂unifiedMeasure

theorem allowance_le_event (hm : 0 < c.missed) :
    allowance dep la c hk b ≤ ENNReal.ofReal (ceiling dep la c (kn := kn)) *
      unifiedMeasure {p | eligible dep la c hk b p} := by
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (forecast_le dep la c hk b hm p)).trans_eq ?_
  unfold opportunity
  simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  exact lintegral_indicator_const (eligible_measurable dep la c hk b) _

theorem allowance_le (hm : 0 < c.missed) :
    allowance dep la c hk b ≤ ENNReal.ofReal (ceiling dep la c (kn := kn)) :=
  (allowance_le_event dep la c hk b hm).trans (mul_le_of_le_one_right zero_le prob_le_one)

theorem allowance_le_propagation (hm : 0 < c.missed) (i : Fin R) (pairs : ℕ) :
    allowance dep la c hk b ≤ ENNReal.ofReal (share dep * unitPrice) *
      (propagationMoment dep la c kn pairs + radiusInflation dep la c hk i b) := by
  have hs := (share_bounds dep).1
  have hp := mul_nonneg (peerPrice_nonneg R c) hk.syncRisk_nonneg
  refine le_trans ?_ (mul_le_mul_right (radiusMoment_le dep la c hk i b pairs) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => (ENNReal.ofReal_le_ofReal
    (forecast_le dep la c hk b hm p)).trans ?_
  unfold opportunity
  split
  next he =>
    rw [radius_eq dep la c hk b p he i, ← ENNReal.ofReal_mul (mul_nonneg hs hp),mul_assoc]
    exact ENNReal.ofReal_le_ofReal ((min_le_left ..).trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) hs))
  rw [ENNReal.ofReal_zero]
  exact zero_le

local notation "current" => live dep la c hk

/-- The same ready-bit change as the replay, on the actual sender
view. A withheld release always uses the live prescription. -/
def proposal (p : UnifiedSpace H R) : CodedAction H (AlgMsg H R ℝ) :=
  let act := (runHostStep (cfg) (tp) dep.sender ((vAt p).map toAlgEvent)).2
  AlgAction.toCodedAction (DerivedParams.fecKPos (tp)) (cfg).capBlock
    ((pick (vAt p)).1.elim act fun i => setAdmission (dep.host i) true act)

theorem proposal_eq (p : UnifiedSpace H R) :
    proposal dep la c hk b p = (pick (vAt p)).1.elim
      ((current).val dep.sender (vAt p))
      (fun i => (admissionAlternative dep la c kn i (vAt p)).1) := by
  unfold proposal
  rcases choose_spec dep la c hk b p with ⟨ha,_⟩ | ⟨he,i,hi,_⟩
  · rw [ha]
    rfl
  obtain ⟨x,hx⟩ := (he i).2
  rw [hi]
  unfold admissionAlternative
  dsimp only [Option.elim_some]
  unfold handoverOffer runTightHost at hx
  dsimp only at hx
  rw [hx]
  rfl

/-- Compare holding against every single scheduled destination on
the joint decline event. The menu is independent of the forecast,
including when the forecast recommends holding. -/
def inMenu (p : UnifiedSpace H R) (a : CodedAction H (AlgMsg H R ℝ)) : Prop :=
  a = (current).val dep.sender (vAt p) ∨
    eligible dep la c hk b p ∧ ∃ i, scheduled dep la c hk b i p = true ∧
      a = (admissionAlternative dep la c kn i (vAt p)).1

theorem proposal_mem (p : UnifiedSpace H R) :
    inMenu dep la c hk b p (proposal dep la c hk b p) := by
  rw [proposal_eq]
  rcases choose_spec dep la c hk b p with ⟨ha,_⟩ | ⟨he,i,hi,_,hs,_⟩
  · rw [ha]
    exact Or.inl rfl
  rw [hi]
  exact Or.inr ⟨he,i,hs,rfl⟩

/-- Only feasible causal prescriptions may choose from the menu.
Both sides may reoptimize their future controls. -/
def allowed (τ : Policy dep la c kn) : Prop :=
  before dep la c hk b τ ∧ ∀ p, inMenu dep la c hk b p (τ.val dep.sender (vAt p))

def releaseValue : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : allowed dep la c hk b τ, price dep la c L n τ.val

def releaseLoss : ℝ≥0∞ :=
  chosenValue dep la c L n hk b - releaseValue dep la c hk b L n

def otherLoss : ℝ≥0∞ :=
  releaseValue dep la c hk b L n - value dep la c L n hk b

/-- Split the sender comparison once, even for shared destinations. -/
theorem sender_split :
    senderLoss dep la c L n hk b =
      releaseLoss dep la c hk b L n + otherLoss dep la c hk b L n := by
  have lo : value dep la c L n hk b ≤ releaseValue dep la c hk b L n :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h.1 le_rfl)
  have hi : releaseValue dep la c hk b L n ≤ chosenValue dep la c L n hk b := by
    refine le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le ?_ le_rfl)
    exact ⟨h.1,fun p => Or.inl (h.2 p)⟩
  exact (tsub_add_tsub_cancel hi lo).symm

/-- Estimate the best available improvement once for the entire class.
This depends on the current sender, independently of which feasible
continuation is used to test that estimate. -/
def prediction (e : ℝ≥0) (p : UnifiedSpace H R) : ℝ :=
  e * forecast dep la c hk b p

theorem prediction_nonneg (e : ℝ≥0) (p : UnifiedSpace H R) :
    0 ≤ prediction dep la c hk b e p :=
  mul_nonneg e.coe_nonneg (forecast_nonneg dep la c hk b p)

/-- Charge posterior improvements beyond the best forecast. Retain
harmful histories with their sign. The posterior accounts for all
five costs on both continuations, even after the next handover. -/
def errorCharge (e : ℝ≥0) (z : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (max 0 (z p) - prediction dep la c hk b e p) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

private theorem posterior_bounds (e : ℝ≥0)
    {z : UnifiedSpace H R → ℝ} (hi : Integrable z unifiedMeasure) :
    let x := ENNReal.ofReal (∫ p, z p ∂unifiedMeasure)
    errorCharge dep la c hk b e z ≤ x ∧
      x ≤ errorCharge dep la c hk b e z + e * allowance dep la c hk b := by
  dsimp only
  rw [signed_mean hi]
  constructor
  · exact tsub_le_tsub (lintegral_mono fun p => ENNReal.ofReal_le_ofReal
      (sub_le_self _ (prediction_nonneg dep la c hk b e p))) le_rfl
  have hq : Measurable (forecast dep la c hk b) :=
    (forecast_observable dep la c hk b).mono (information_le dep la c hk b) le_rfl
  refine charge_le_add _ _ hq fun p => ?_
  exact (sub_add_cancel (max 0 (z p)) (prediction dep la c hk b e p)).ge

def surprise (e : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : allowed dep la c hk b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (current) π,
      min (errorCharge dep la c hk b e (bayes dep la c L n hk b π τ).readout)
        (errorCharge dep la c hk b e (stateBayes dep la c L n hk b π τ).readout)

/-- The Bellman price lies between the unpredicted improvement and
that improvement plus the expected best available forecast. The inner
minimization still compares complete policies, even when neither
infimum is attained. -/
theorem release_bounds (e : ℝ≥0) :
    surprise dep la c hk b L n e ≤ releaseLoss dep la c hk b L n ∧
      releaseLoss dep la c hk b L n ≤
        surprise dep la c hk b L n e + e * allowance dep la c hk b := by
  let err (π τ : Policy dep la c kn) :=
    min (errorCharge dep la c hk b e (bayes dep la c L n hk b π τ).readout)
        (errorCharge dep la c hk b e (stateBayes dep la c L n hk b π τ).readout)
  have hed (π τ : Policy dep la c kn) :
      let x := price dep la c L n π.val - price dep la c L n τ.val
      err π τ ≤ x ∧ x ≤ err π τ + e * allowance dep la c hk b := by
    have hf := posterior_bounds dep la c hk b e
      ((bayes dep la c L n hk b π τ).square.integrable (by norm_num))
    have hs := posterior_bounds dep la c hk b e
      ((stateBayes dep la c L n hk b π τ).square.integrable (by norm_num))
    dsimp only [err]
    rw [price_sub]
    constructor
    · rw [← integral_condExp (information_le dep la c hk b)]
      exact (min_le_left ..).trans hf.1
    rw [← min_add_add_right]
    refine le_min ?_ ?_
    · rw [← integral_condExp (information_le dep la c hk b)]
      exact hf.2
    rw [← integral_condExp ((memory_le dep la c hk b).trans (information_le dep la c hk b))]
    exact hs.2
  unfold releaseLoss releaseValue surprise
  simp only [ENNReal.sub_iInf]
  constructor
  · refine iSup_mono fun τ => iSup_mono fun _ => ?_
    have ht : price dep la c L n τ.val ≠ ⊤ :=
      ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
    unfold chosenValue actionValue
    simp_rw [← iInf_sub_finite _ ht]
    exact iInf_mono fun π => iInf_mono fun _ => (hed π τ).1
  refine iSup_le fun τ => iSup_le fun ha => le_trans ?_
    (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  simp_rw [ENNReal.iInf_add]
  refine le_iInf fun π => le_iInf fun hπ => ?_
  have hc : chosenValue dep la c L n hk b ≤ price dep la c L n π.val :=
    iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
  exact (tsub_le_tsub hc le_rfl).trans (hed π τ).2

/-- The sender's executable estimate has finite variance, under the
full law and with arbitrary topology. -/
def predictor (hm : 0 < c.missed) (e : ℝ≥0) : Prediction dep la c hk b where
  readout := prediction dep la c hk b e
  observable := (measurable_const.mul (forecast_observable dep la c hk b)).stronglyMeasurable
  square := by
    have hq : Measurable (prediction dep la c hk b e) :=
      measurable_const.mul ((forecast_observable dep la c hk b).mono
        (information_le dep la c hk b) le_rfl)
    refine MemLp.of_bound hq.aestronglyMeasurable
      (e * ceiling dep la c (kn := kn)) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prediction_nonneg dep la c hk b e p)]
    refine mul_le_mul_of_nonneg_left ?_ e.coe_nonneg
    have h := forecast_le dep la c hk b hm p
    exact h.trans (by
      unfold opportunity
      split
      · exact le_rfl
      exact ceiling_nonneg dep la c hk)

/-- A zero forecast leaves the entire cost of declining in the
posterior error. The comparator does not collapse to holding. -/
theorem releaseLoss_of_zero (hm : 0 < c.missed) (hc : ceiling dep la c (kn := kn) = 0)
    (e : ℝ≥0) : releaseLoss dep la c hk b L n = surprise dep la c hk b L n e := by
  have ha := allowance_le dep la c hk b hm
  rw [hc,ENNReal.ofReal_zero] at ha
  obtain ⟨lo,hi⟩ := release_bounds dep la c hk b L n e
  rw [nonpos_iff_eq_zero.mp ha, mul_zero,add_zero] at hi
  exact le_antisymm hi lo

/-- Best prediction of a particular continuation's saving subject to
the amount already budgeted. This is a posterior benchmark only. -/
def cappedBayes (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn) :
    Prediction dep la c hk b where
  readout p := min ((bayes dep la c L n hk b π τ).readout p) (prediction dep la c hk b e p)
  observable := by
    let _ : MeasurableSpace (UnifiedSpace H R) := information dep la c hk b
    exact (bayes dep la c L n hk b π τ).observable.inf (predictor dep la c hk b hm e).observable
  square := (bayes dep la c L n hk b π τ).square.inf (predictor dep la c hk b hm e).square

/-- The cap constrains only the fitted value, not the paired rollout.
Excess squared risk is precisely the second moment of underprediction. -/
theorem cappedBayes_mse (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    mse d (cappedBayes dep la c hk b L n hm e π τ).readout - mse d z =
      ∫ p, (max (z p - prediction dep la c hk b e p) 0) ^ 2 ∂unifiedMeasure := by
  intro d z
  rw [bayes_mse dep la c L n hk b π τ,add_sub_cancel_left]
  unfold mse
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (z p - min (z p) (prediction dep la c hk b e p)) ^ 2 =
    (max (z p - prediction dep la c hk b e p) 0) ^ 2
  rcases le_total (z p) (prediction dep la c hk b e p) with h|h
  · rw [min_eq_left h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

theorem cappedBayes_best (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn)
    (f : Prediction dep la c hk b) (hf : ∀ p, f.readout p ≤ prediction dep la c hk b e p) :
    let d := difference dep la c L n π τ
    mse d (cappedBayes dep la c hk b L n hm e π τ).readout ≤ mse d f.readout := by
  intro d
  let z := bayes dep la c L n hk b π τ
  let m := predictor dep la c hk b hm e
  rw [← sub_le_sub_iff_right (mse d z.readout),cappedBayes_mse,
    bayes_mse dep la c L n hk b π τ f, add_sub_cancel_left]
  have hg := (z.square.sub m.square).pos_part
  refine integral_mono hg.integrable_sq (z.square.sub f.square).integrable_sq fun p => ?_
  rw [← sq_abs (z.readout p - f.readout p)]
  exact pow_le_pow_left₀ (le_max_right ..)
    (max_le ((sub_le_sub_left (hf p) _).trans (le_abs_self _)) (abs_nonneg _)) _

omit pop [Fintype H] [TimingSupport pop] [DecidableEq H] in
private theorem rare_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : MemLp g 2 μ) (hpos : ∀ p, 0 ≤ g p)
    {A : Set Ω} (ha : MeasurableSet A) (hz : ∀ p, p ∉ A → g p = 0) :
    (∫ p, g p ∂μ) ≤ Real.sqrt (μ.real A) * Real.sqrt (∫ p, g p ^ 2 ∂μ) := by
  let f := A.indicator (1 : Ω → ℝ)
  have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator ha.nullMeasurableSet
  have h₀ : ∀ p, 0 ≤ f p := fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hp : (fun p => f p * g p) = g := by
    funext p
    by_cases h : p ∈ A
    · rw [show f p = 1 from Set.indicator_of_mem h _,one_mul]
    rw [hz p h,mul_zero]
  have hq : (fun p => f p ^ 2) = f := by
    funext p
    by_cases h : p ∈ A
    · rw [show f p = 1 from Set.indicator_of_mem h _,one_pow]
    rw [show f p = 0 from Set.indicator_of_notMem h _,sq,zero_mul]
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall h₀) (Eventually.of_forall hpos)
    (by rw [ENNReal.ofReal_ofNat]; exact hf) (by rw [ENNReal.ofReal_ofNat]; exact hg)
  simp only [Real.rpow_two,hp,hq,← Real.sqrt_eq_rpow] at bound
  rw [show (∫ p, f p ∂μ) = μ.real A from integral_indicator_one ha] at bound
  exact bound

/-- Only histories where the posterior improvement exceeds the
budget contribute. Keep both their mass and the excess risk of the
best predictor below that budget. -/
def shortfall (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let d := difference dep la c L n π τ
  let z := (bayes dep la c L n hk b π τ).readout
  let a := {p | prediction dep la c hk b e p < z p}
  ENNReal.ofReal (Real.sqrt (unifiedMeasure.real a) *
    Real.sqrt (mse d (cappedBayes dep la c hk b L n hm e π τ).readout - mse d z))

theorem error_le_shortfall (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn) :
    errorCharge dep la c hk b e (bayes dep la c L n hk b π τ).readout ≤
      shortfall dep la c hk b L n hm e π τ := by
  let z := bayes dep la c L n hk b π τ
  let m := predictor dep la c hk b hm e
  let g (p) := max (z.readout p - m.readout p) 0
  have hg : MemLp g 2 unifiedMeasure := (z.square.sub m.square).pos_part
  have hp : ∀ p, 0 ≤ g p := fun _ => le_max_right ..
  let A := {p | m.readout p < z.readout p}
  have ha : MeasurableSet A := information_le dep la c hk b _
    (measurableSet_lt m.observable.measurable z.observable.measurable)
  have hr := rare_mean hg hp ha fun p h => max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
  unfold shortfall
  dsimp only
  rw [cappedBayes_mse]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hr)
  rw [ofReal_integral_eq_lintegral_ofReal (hg.integrable (by norm_num)) (Eventually.of_forall hp)]
  refine tsub_le_self.trans (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_)
  rw [← max_sub_sub_right]
  exact max_le ((sub_nonpos.mpr (prediction_nonneg dep la c hk b e p)).trans (hp p))
    (le_max_left ..)

/-- Dropping both discounts recovers the original two-sided RMS
estimate on the same continuations and the same local information. -/
theorem shortfall_le_rms (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    shortfall dep la c hk b L n hm e π τ ≤ ENNReal.ofReal
      (Real.sqrt (mse d (prediction dep la c hk b e) - mse d z)) := by
  intro d z
  have h := cappedBayes_best dep la c hk b L n hm e π τ
    (predictor dep la c hk b hm e) (fun _ => le_rfl)
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.sqrt_le_sqrt (sub_le_sub h le_rfl)))
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr measureReal_le_one)

theorem error_le_rms (hm : 0 < c.missed) (e : ℝ≥0) (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := (bayes dep la c L n hk b π τ).readout
    errorCharge dep la c hk b e z ≤ ENNReal.ofReal
      (Real.sqrt (mse d (prediction dep la c hk b e) - mse d z)) :=
  (error_le_shortfall dep la c hk b L n hm e π τ).trans
    (shortfall_le_rms dep la c hk b L n hm e π τ)

/-- Include rejected destinations and all feasible continuations.
No assumption on the frequency of underprediction is needed. -/
theorem surprise_le_shortfall (hm : 0 < c.missed) (e : ℝ≥0) :
    surprise dep la c hk b L n e ≤
      ⨆ τ, ⨆ _ : allowed dep la c hk b τ,
        ⨅ π, ⨅ _ : afterAction dep la c hk b (current) π,
          shortfall dep la c hk b L n hm e π τ :=
  iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ =>
    (min_le_left ..).trans (error_le_shortfall dep la c hk b L n hm e π τ)

/-- Apply the prediction comparison to the actual optimization over
feasible policies. Its other bound, releaseLoss, telescopes across
decisions, even when the squared errors are large. -/
theorem surprise_le_rms (hm : 0 < c.missed) (e : ℝ≥0) :
    surprise dep la c hk b L n e ≤
      ⨆ τ, ⨆ _ : allowed dep la c hk b τ,
        ⨅ π, ⨅ _ : afterAction dep la c hk b (current) π,
          let d := difference dep la c L n π τ
          let z := (bayes dep la c L n hk b π τ).readout
          ENNReal.ofReal (Real.sqrt (mse d (prediction dep la c hk b e) - mse d z)) :=
  iSup_mono fun τ => iSup_mono fun _ => iInf_mono fun π => iInf_mono fun _ =>
    (min_le_left ..).trans (error_le_rms dep la c hk b L n hm e π τ)

/-- Even when the posterior estimate is poor, its uncovered part
does not incur a separate clipping cap per decision. This holds for
arbitrary exposures and a growing number of handovers. -/
theorem surprise_sum_le (B : ℕ) (e : ℕ → ℝ≥0) :
    (∑ j ∈ range B, surprise dep la c hk j L n (e j)) ≤ cap dep c L := by
  refine le_trans ?_ ((value_order dep la c L n hk B).2.2.2.trans (price_le_cap ..))
  rw [← telescope dep la c L n hk B]
  refine le_add_left (sum_le_sum fun j _ => ?_)
  rw [sender_split dep la c hk j L n]
  exact le_add_right (le_add_right (release_bounds dep la c hk j L n (e j)).1)

/-- Unpriced part of the original comparison. Keep all other sender
decisions and all unsettled receiver terms. -/
def residual (α : ℝ≥0) : ℝ≥0∞ :=
  let B := handoversThrough (cfg) n
  initialLoss dep la c L n hk + ∑ j ∈ range B,
    (surprise dep la c hk j L n (admissionExposure B α j) +
      otherLoss dep la c hk j L n + residualBetween dep la c L n hk j)

def prefixCharge (α : ℝ≥0) : ℝ≥0∞ :=
  let B := handoversThrough (cfg) n
  ∑ j ∈ range B, (admissionExposure B α j : ℝ≥0∞) * allowance dep la c hk j

theorem residual_bounds (α : ℝ≥0) :
    residual dep la c hk L n α ≤ residualDecisions dep la c L n hk ∧
      residualDecisions dep la c L n hk ≤
        residual dep la c hk L n α + prefixCharge dep la c hk n α := by
  unfold residualDecisions residual prefixCharge
  dsimp only
  simp_rw [fun j => sender_split dep la c hk j L n]
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add
      (add_le_add (release_bounds dep la c hk j L n _).1 le_rfl) le_rfl)
  rw [add_assoc,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  conv_rhs => rw [add_right_comm _ (residualBetween ..), add_right_comm _ (otherLoss ..)]
  exact add_le_add (add_le_add (release_bounds dep la c hk j L n _).2 le_rfl) le_rfl

def rateCharge (α : ℝ≥0) : ℝ≥0∞ :=
  limsup (fun j => prefixCharge dep la c hk j α) atTop

/-- The forecast cost is uniform in the horizon and clipping level.
Zero opportunities contribute exactly zero. -/
theorem rate_le (hm : 0 < c.missed) (α : ℝ≥0) :
    rateCharge dep la c hk α ≤ α * ENNReal.ofReal (ceiling dep la c (kn := kn)) := by
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j => ?_)
  let B := handoversThrough (cfg) j
  refine le_trans ?_ (mul_le_mul_left (admissionExposure_sum B α) _)
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_right (allowance_le dep la c hk i hm) _

/-- Use any speaker's actual probe history for the inflation term.
The same speaker must witness every release within a handover. -/
theorem rate_le_propagation (hm : 0 < c.missed) (α : ℝ≥0) (i : Fin R) (pairs : ℕ) :
    let k := ENNReal.ofReal (share dep * unitPrice)
    rateCharge dep la c hk α ≤
      α * (k * propagationMoment dep la c kn pairs) +
        limsup (fun j : ℕ =>
          let B := handoversThrough (cfg) j
          ∑ a ∈ range B, (admissionExposure B α a : ℝ≥0∞) *
            (k * radiusInflation dep la c hk i a)) atTop := by
  intro k
  rw [← limsup_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  let B := handoversThrough (cfg) j
  unfold prefixCharge
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_right
    (allowance_le_propagation dep la c hk a hm i pairs) (admissionExposure B α a : ℝ≥0∞)) ?_
  simp only [mul_add, sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [← sum_mul]
  exact mul_le_mul_left (admissionExposure_sum B α) _

/-- The full-prior comparison for the deployed rule. The explicit
release charge leaves a posterior error, other sender choices and
receiver residuals. This does not certify repeated releases. -/
theorem excess_le {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => (limsup (fun j => residual dep la c hk l j α) atTop +
      rateCharge dep la c hk α) +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (commandServiceRate_eq dep la c hk).ge)))
  exact (limsup_le_limsup (Eventually.of_forall fun j =>
    (residual_bounds dep la c hk l j α).2)).trans (limsup_add_le_of_nat _ _)

end Unisono.Solutions.Tight.Bellman.ClockRecovery
