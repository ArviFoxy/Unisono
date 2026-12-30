-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
public import Unisono.Solutions.Adaptive.UnifiedTightWindowRun

/-!
# Opening the first buffer between handovers

Both cap choices face the same subsequent demand. Demand can absorb
part of a newly filled buffer and the rest can turn out to be wasted.
Compare the effective initial command to a different grid cap at the
same event. Price uncertainty about reuse once, then leave the error
of the forecast against the continuation values in the comparison.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Opening
open MeasureTheory Filter Finset Topology
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

/-- Unused part of a freshly filled buffer, in seconds. -/
def unused (x demand : ℝ) : ℝ := max 0 x - min (max 0 x) (max 0 demand)

theorem unused_bounds (x d : ℝ) : 0 ≤ unused x d ∧ unused x d ≤ max 0 x :=
  ⟨sub_nonneg.mpr (min_le_left ..),
    sub_le_self _ (le_min (le_max_left ..) (le_max_left ..))⟩

/-- Adding back the discount only on unused audio gives credit
exactly on the reusable part of the fill. The same demand is used
for both actions in the comparison. -/
theorem fill_eq (x d a : ℝ) :
    a * max 0 x + (1 - a) * unused x d =
      max 0 x - (1 - a) * min (max 0 x) (max 0 d) := by
  unfold unused
  ring

section Sender
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "St" => AlgState H R ℝ

def best (s t : St) : Fin R → ℝ :=
  chooseBayesErm (cfg) (params) t.edges t.lastTarget (decisionStats (params) s t)

def offer (s t : St) (j : ℕ) : Fin R → ℝ :=
  cappedLevels (params) [] (best dep la c (kn := kn) s t) j

def paid (s t : St) (x : Fin R → ℝ) : ℝ :=
  let rows := fun r => speakerMissFactor (cfg) (params) t.edges t.lastTarget r
    (decisionStats (params) s t r)
  evalBayesErmScore (cfg) (params) rows t.lastTarget x +
    initialPrice (cfg) (params) (probeRenewal (cfg) (params) t.edges) [] x

/-- Predicted one-time gain of an alternative over the issued
command, per speaker. Use the complete opening-round forecast.
Delivery, the actual duration of service, and later choices enter
the posterior error separately. -/
def gain (s t : St) (j : ℕ) (demand : Fin R → ℝ) : ℝ :=
  let x := fun r => assocGet t.levels r 0
  let y := offer dep la c (kn := kn) s t j
  let a := probeRenewal (cfg) (params) t.edges
  let rate := (1 - openingShare (cfg) (params) a) * ((c.missed : ℝ) * dep.rate)
  (kn.ermRoundDur * (paid dep la c (kn := kn) s t x - paid dep la c (kn := kn) s t y) +
    rate * ∑ r, (unused (x r) (demand r) - unused (y r) (demand r))) / R

def radius (k : TightKnobs ℝ) : ℝ :=
  openingBudget (cfg) (tightParamsOfDeployment dep la c k) 0 k.maxLat

omit [DecidableEq H] in
include hk in
theorem radius_nonneg : 0 ≤ radius dep la c kn :=
  mul_nonneg (sub_nonneg.mpr (openingShare_bounds (cfg) (params) 0).2)
    (mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.maxLat_pos.le)

include hk in
private theorem first_price_le (w : World H R) (i : ℕ)
    (he : (senderAt dep la c kn w i).levels = [])
    (hc : committed (senderAt dep la c kn w i) (senderAt dep la c kn w (i+1)))
    {j : ℕ} (hj : j ≤ max 1 kn.latGrid) :
    let s := senderAt dep la c kn w i
    let t := senderAt dep la c kn w (i+1)
    paid dep la c (kn := kn) s t (fun r => assocGet t.levels r 0) ≤
      paid dep la c (kn := kn) s t (offer dep la c (kn := kn) s t j) := by
  dsimp only [paid]
  rw [initialPrice_eq dep la c hk, initialPrice_eq dep la c hk]
  exact sender_first_cap_le dep la c hk w i he hc j hj

/-- The comparison can only lose the credit taken on the unused
part of the actual command. If demand absorbs that entire buffer,
there is no positive pricing loss against any alternative cap. -/
def exposure (t : St) (d : Fin R → ℝ) : ℝ :=
  openingBudget (cfg) (params) (probeRenewal (cfg) (params) t.edges)
    ((∑ r, unused (assocGet t.levels r 0) (d r)) / R)

include hk in
theorem gain_le_exposure (w : World H R) (i : ℕ)
    (he : (senderAt dep la c kn w i).levels = [])
    (hc : committed (senderAt dep la c kn w i) (senderAt dep la c kn w (i+1)))
    {j : ℕ} (hj : j ≤ max 1 kn.latGrid) (d : Fin R → ℝ) :
    gain dep la c (kn := kn) (senderAt dep la c kn w i) (senderAt dep la c kn w (i+1)) j d ≤
      exposure dep la c (kn := kn) (senderAt dep la c kn w (i+1)) d := by
  let s := senderAt dep la c kn w i
  let t := senderAt dep la c kn w (i+1)
  let a := probeRenewal (cfg) (params) t.edges
  let m := (c.missed : ℝ) * dep.rate
  let A := 1 - openingShare (cfg) (params) a
  let X := ∑ r, unused (assocGet t.levels r 0) (d r)
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have ha : 0 ≤ A := sub_nonneg.mpr (openingShare_bounds (cfg) (params) a).2
  have hp := first_price_le dep la c hk w i he hc hj
  have hx : exposure dep la c (kn := kn) t d = A * m * X / R := by
    change A * (m * (X / R)) = _
    rw [← mul_assoc,← mul_div_assoc]
  rw [hx]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hk.ermRoundDur_pos.le
    (sub_nonpos.mpr hp)) ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => sub_le_self _ (unused_bounds _ _).1) (mul_nonneg ha hm)

include hk in
/-- Uniform over all network paths, grid caps and demands. -/
theorem gain_le (hR : 0 < R) (w : World H R) (i : ℕ)
    (he : (senderAt dep la c kn w i).levels = [])
    (hc : committed (senderAt dep la c kn w i) (senderAt dep la c kn w (i+1)))
    {j : ℕ} (hj : j ≤ max 1 kn.latGrid) (d : Fin R → ℝ) :
    gain dep la c (kn := kn) (senderAt dep la c kn w i) (senderAt dep la c kn w (i+1)) j d ≤
      radius dep la c kn := by
  refine (gain_le_exposure dep la c hk w i he hc hj d).trans ?_
  let t := senderAt dep la c kn w (i+1)
  let a := probeRenewal (cfg) (params) t.edges
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hx : (∑ r, unused (assocGet t.levels r 0) (d r)) / (R : ℝ) ≤ kn.maxLat := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hR : (0 : ℝ) < R)).mpr
    calc
      _ ≤ ∑ _r : Fin R, kn.maxLat := by
        refine sum_le_sum fun r _ => (unused_bounds _ _).2.trans ?_
        exact max_le hk.maxLat_pos.le ((stored_levels dep la c hk w hR (i+1)).2 r).2
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  have hlo : openingShare (cfg) (params) 0 ≤ openingShare (cfg) (params) a := by
    change max (startupShare (cfg) (params)) (min 1 0) ≤ _
    rw [max_eq_left ((min_le_right ..).trans (startupShare_bounds (cfg) (params)).1)]
    exact le_max_left ..
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hm)
    (sub_nonneg.mpr (openingShare_bounds (cfg) (params) a).2)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hlo _) (mul_nonneg hm hk.maxLat_pos.le))

end Sender

section Handovers
open Unisono.Spec.Streaming.RunMeasurable
variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  [pop : WorldPrior ℝ] [TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "U" => UnifiedSpace H R
local notation "Handover" => handoverStep dep la c hk
local notation "state" => fun p => senderAt dep la c kn ((W) p)
local notation "hostView" => List (Event H R (AlgMsg H R ℝ × CodedSend))
local notation "Obs" => ((hostView) × (hostView))
local notation "Choice" => ((Obs) → Option (Fin (max 1 kn.latGrid + 1)))
local notation "livePolicy" => live dep la c hk

/-- Only openings strictly between the two captures enter betweenLoss.
An opening on a handover itself is already a sender decision. -/
def atCut (b : ℕ) (p : U) (i : ℕ) : Prop :=
  i = (Handover) p (b+1) ∨
    (Handover) p b < i ∧ i < (Handover) p (b+1) ∧
      ((state) p i).levels = [] ∧ ((state) p (i+1)).levels ≠ []

theorem exists_cut (b : ℕ) (p : U) : ∃ i, atCut dep la c hk b p i := ⟨_,Or.inl rfl⟩

def cut (b : ℕ) (p : U) := Nat.find (exists_cut dep la c hk b p)
local notation "J" => cut dep la c hk

def active (b : ℕ) (p : U) := (J) b p < (Handover) p (b+1)

private theorem cut_mem (b : ℕ) (p : U) :
    (Handover) p b < (J) b p ∧ (J) b p ≤ (Handover) p (b+1) := by
  rcases Nat.find_spec (exists_cut dep la c hk b p) with he | ⟨hi,hj,_⟩
  · exact ⟨(handover_strict dep la c hk p (Nat.lt_succ_self b)).trans_eq he.symm,he.le⟩
  exact ⟨hi,hj.le⟩

private theorem changes {b : ℕ} {p : U} (ha : active dep la c hk b p) :
    ((state) p ((J) b p)).levels = [] ∧ ((state) p ((J) b p + 1)).levels ≠ [] :=
  ((Nat.find_spec (exists_cut dep la c hk b p)).resolve_left (ne_of_lt ha)).2.2

/-- A persistent schedule prevents any subsequent opening, regardless
of later reports, packet losses or the forecast chosen initially. -/
theorem unique (hR : 0 < R) {p : U} {b k : ℕ}
    (hb : active dep la c hk b p) (hk' : active dep la c hk k p) : b = k := by
  have one {i j : ℕ} (hi : active dep la c hk i p) (hj : active dep la c hk j p)
      (hlt : i < j) : False := by
    have hle := (handover_strict dep la c hk p).monotone (Nat.succ_le_of_lt hlt)
    exact sender_levels_persist dep la c kn ((W) p) hR
      (Nat.succ_le_of_lt (lt_of_lt_of_le hi (hle.trans (cut_mem dep la c hk j p).1.le)))
      (changes dep la c hk hi).2 (changes dep la c hk hj).1
  exact le_antisymm (le_of_not_gt (one hk' hb)) (le_of_not_gt (one hb hk'))

theorem measurable_cut (b : ℕ) : Measurable ((J) b) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hf (j : ℕ) : Measurable fun p => ((state) p j).levels.length :=
    (measurable_roundFields.comp ((measurable_tightState (cfg) (params) dep.sender).comp
      (Timer.measurable_views dep la c (kn := kn) j))).snd.fst
  have he (j : ℕ) : MeasurableSet {p | ((state) p j).levels = []} := by
    simp_rw [← List.length_eq_zero_iff]
    exact measurableSet_eq_fun (hf j) measurable_const
  refine measurable_find (p := fun p i => atCut dep la c hk b p i) (exists_cut dep la c hk b) ?_
  intro i
  have h := measurable_handoverStep dep la c hk
  exact (measurableSet_eq_fun measurable_const (h (b+1))).union
    ((measurableSet_lt (h b) measurable_const).inter
      ((measurableSet_lt measurable_const (h (b+1))).inter ((he i).inter (he (i+1)).compl)))

theorem measurable_active (b : ℕ) : MeasurableSet {p | active dep la c hk b p} :=
  measurableSet_lt (measurable_cut dep la c hk b) (measurable_handoverStep dep la c hk (b+1))

/-- View after receipt of the event and before transmission of the
new schedule. Neither the simulator index nor the latent law is a feature. -/
def view (b : ℕ) (p : U) : Obs :=
  let v := Timer.senderViews dep la c (kn := kn) p
  if active dep la c hk b p then (v ((J) b p), v ((J) b p + 1)) else ([],[])

@[instance_reducible] def history (b : ℕ) : MeasurableSpace U :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (view dep la c hk b) inferInstance

theorem measurable_view [MeasurableSpace H] [DiscreteMeasurableSpace H] (b : ℕ) :
    Measurable (view dep la c hk b) := by
  exact Measurable.ite (measurable_active dep la c hk b)
    (Timer.measurable_sample (f := Timer.senderViews dep la c (kn := kn))
      (Timer.measurable_views dep la c (kn := kn)) (measurable_cut dep la c hk b))
    measurable_const

theorem history_le (b : ℕ) :
    history dep la c hk b ≤ inferInstanceAs (MeasurableSpace U) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_view dep la c hk b).comap_le

/-- A first schedule has identical previous and new levels. Only these
two fields of sync messages change. Keep clock estimates, admission
gates and transmission times from the real host step. -/
def alternative (v : Obs) (j : ℕ) : CodedAction H (AlgMsg H R ℝ) :=
  let s := runTightHost (cfg) (params) dep.sender (v.1.map toAlgEvent)
  let (t,a) := runHostStep (cfg) (params) dep.sender (v.2.map toAlgEvent)
  let levels := (List.finRange R).map fun r => (r, offer dep la c (kn := kn) s t j r)
  let sends := a.sends.map fun (dst,msg,sym) =>
    match msg with
    | .sync info => (dst, AlgMsg.sync {info with levels, prevLevels := levels}, sym)
    | _ => (dst,msg,sym)
  AlgAction.toCodedAction (DerivedParams.fecKPos (params)) (cfg).capBlock {a with sends}

def prior (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  afterAction dep la c hk b (livePolicy) τ ∧
    ∀ p j, j ≤ (J) b p → τ.val.states ((W) p) la j = (S).states ((W) p) la j

/-- The observation belongs to the sender itself. Between the
two histories one event was appended, and every permitted continuation
actually sees that same event before choosing its outgoing packets. -/
theorem common (b : ℕ) {τ : Policy dep la c kn} (h : prior dep la c hk b τ)
    {p : U} (ha : active dep la c hk b p) :
    let v := fun j => (τ.val.states ((W) p) la j).views dep.sender
    let i := (J) b p
    (v i, v (i+1)) = view dep la c hk b p ∧ ∃ e, v (i+1) = v i ++ [e] := by
  dsimp only [view,Timer.senderViews]
  have same : (τ.val.states ((W) p) la ((J) b p + 1)).views =
      ((S).states ((W) p) la ((J) b p + 1)).views := by
    rw [CodedSolution.states,h.2 p _ le_rfl,CodedSolution.states,Timer.views_step (la := la) _ (S)]
  rw [ite_eq_left ha, same, h.2 p _ le_rfl]
  refine ⟨rfl,?_⟩
  obtain ⟨host,obs,hv,_⟩ :=
    Unisono.Solutions.Adaptive.states_succ_cases (S) ((W) p) la ((J) b p)
  by_cases hh : dep.sender = host
  · subst host
    rw [hv, Function.update_self]
    exact ⟨_,rfl⟩
  obtain ⟨he,hne⟩ := changes dep la c hk ha
  exfalso
  apply hne
  dsimp only [senderAt, tightHostStateAt]
  rw [hv, Function.update_of_ne hh]
  exact he

def sameStep (b : ℕ) (τ : Policy dep la c kn) (p : U) : Prop :=
  τ.val.states ((W) p) la ((J) b p + 1) = (S).states ((W) p) la ((J) b p + 1)

def fixed (b : ℕ) (τ : Policy dep la c kn) : Prop :=
  prior dep la c hk b τ ∧ ∀ p, active dep la c hk b p → sameStep dep la c hk b τ p

/-- A policy is admissible on the entire network. Its choice of cap
can depend only on the local observation. No pasting on a hidden event. -/
def allows (b : ℕ) (τ : Policy dep la c kn) (k : Choice) : Prop :=
  prior dep la c hk b τ ∧ ∀ p, active dep la c hk b p →
    let v := view dep la c hk b p
    match k v with
    | none => sameStep dep la c hk b τ p
    | some j => τ.val dep.sender v.2 = alternative dep la c (kn := kn) v j.val

def menu (b : ℕ) (τ : Policy dep la c kn) : Prop := ∃ k, allows dep la c hk b τ k

theorem before_fixed (b : ℕ) {τ : Policy dep la c kn}
    (h : before dep la c hk (b+1) τ) : fixed dep la c hk b τ :=
  ⟨⟨next_after dep la c hk b h, fun p _ hj =>
    h.1 p _ (hj.trans (cut_mem dep la c hk b p).2)⟩, fun p ha => h.1 p _ ha⟩

theorem fixed_menu (b : ℕ) {τ : Policy dep la c kn}
    (h : fixed dep la c hk b τ) : menu dep la c hk b τ :=
  ⟨fun _ => none, h.1, fun p ha => h.2 p ha⟩

/-- The gain uses a common reuse estimate for each speaker. Its
argument is the sender's own observation. The proof works uniformly
over these estimates. -/
def pred (b n : ℕ) (k : Choice) (d : Obs → Fin R → ℝ) (p : U) : ℝ :=
  if active dep la c hk b p then
    let v := view dep la c hk b p
    match k v with
    | none => 0
    | some j =>
      let u := Timer.retained dep la c (kn := kn) v
      gain dep la c (kn := kn) u.1 u.2 j.val (d v) / (n : ℝ)
  else 0

def bound (b n : ℕ) : U → ℝ≥0∞ :=
  {p | active dep la c hk b p}.indicator (fun _ => ENNReal.ofReal (radius dep la c kn / (n : ℝ)))

theorem measurable_bound (b n : ℕ) : Measurable (bound dep la c hk b n) :=
  measurable_const.indicator (measurable_active dep la c hk b)

theorem pred_le (hR : 0 < R) (b n : ℕ) (k : Choice) (d : Obs → Fin R → ℝ) (p : U) :
    ENNReal.ofReal (pred dep la c hk b n k d p) ≤ bound dep la c hk b n p := by
  by_cases ha : active dep la c hk b p
  · rw [bound, Set.indicator_of_mem (show p ∈ {q | active dep la c hk b q} from ha)]
    simp only [pred,ite_eq_left ha]
    cases k (view dep la c hk b p) with
    | none => simp
    | some j =>
      obtain ⟨he,hne⟩ := changes dep la c hk ha
      have hc : committed ((state) p ((J) b p)) ((state) p ((J) b p + 1)) := by
        simp [committed, he, hne]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have hv : Timer.retained dep la c (kn := kn) (view dep la c hk b p) =
          ((state) p ((J) b p), (state) p ((J) b p + 1)) := by
        simp only [view, ite_eq_left ha]
        rfl
      simp only [hv]
      exact gain_le dep la c hk hR ((W) p) ((J) b p) he hc (Nat.le_of_lt_succ j.isLt) _
  simp [bound,pred,ha]


def debit (b n : ℕ) := ∫⁻ p, bound dep la c hk b n p ∂unifiedMeasure

/-- The same schedule persists across all later intervals, so the
total charge has no factor depending on the number of handovers. -/
theorem debit_sum (hR : 0 < R) (B n : ℕ) :
    ∑ b ∈ range B, debit dep la c hk b n ≤ ENNReal.ofReal (radius dep la c kn / (n : ℝ)) := by
  let a := ENNReal.ofReal (radius dep la c kn / (n : ℝ))
  unfold debit
  rw [← lintegral_finsetSum _ (fun b _ => measurable_bound dep la c hk b n)]
  have h (p : U) : ∑ b ∈ range B, bound dep la c hk b n p ≤ a := by
    by_cases he : ∃ i ∈ range B, active dep la c hk i p
    · obtain ⟨i,hi,ha⟩ := he
      rw [sum_eq_single_of_mem i hi]
      · exact le_of_eq (Set.indicator_of_mem ha _)
      exact fun j _ hji => Set.indicator_of_notMem
        (fun hj => hji (unique dep la c hk hR hj ha)) _
    have hz (i : ℕ) (hi : i ∈ range B) : bound dep la c hk i n p = 0 :=
      Set.indicator_of_notMem (fun ha => he ⟨i,hi,ha⟩) _
    rw [sum_eq_zero hz]
    exact zero_le
  refine (lintegral_mono (g := fun _ => a) h).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

omit [Fintype H] [DecidableEq H] [TimingSupport pop] in
theorem radius_vanishes (k : TightKnobs ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (radius dep la c k / (n : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => radius dep la c k / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [ENNReal.ofReal_zero] using! (ENNReal.continuous_ofReal.tendsto 0).comp ht


variable (b : ℕ) (L : ℝ≥0) (n : ℕ)

local notation "V" => Timer.fullValue dep la c (kn := kn) L n
local notation "F" => fixed dep la c hk b
local notation "M" => menu dep la c hk b

/-- Only the comparison within the cap menu. Other decisions and
more general schedules are priced separately. -/
def loss : ℝ≥0∞ := (V) (F) - (V) (M)

def rest : ℝ≥0∞ :=
  (value dep la c L n hk (b+1) - (V) (F)) + ((V) (M) - chosenValue dep la c L n hk b)

theorem between_eq :
    betweenLoss dep la c L n hk b = rest dep la c hk b L n + loss dep la c hk b L n := by
  have h₁ : chosenValue dep la c L n hk b ≤ (V) (M) := by
    refine le_iInf fun τ => le_iInf fun ⟨_,h⟩ => ?_
    exact iInf_le_of_le τ (iInf_le_of_le h.1.1 le_rfl)
  have h₂ : (V) (M) ≤ (V) (F) :=
    le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (fixed_menu dep la c hk b h) le_rfl)
  have h₃ : (V) (F) ≤ value dep la c L n hk (b+1) :=
    le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le (before_fixed dep la c hk b h) le_rfl)
  have hf : (V) (F) ≠ ⊤ := ne_top_of_le_ne_top (cap_ne_top dep c L)
    (h₃.trans ((value_order dep la c L n hk (b+1)).2.2.2.trans (price_le_cap ..)))
  have hm := ne_top_of_le_ne_top hf h₂
  apply (ENNReal.add_left_inj (ne_top_of_le_ne_top hm h₁)).mp
  unfold betweenLoss rest loss
  rw [tsub_add_cancel_of_le (h₁.trans (h₂.trans h₃)),
    add_right_comm (value dep la c L n hk (b+1) - (V) (F)),add_assoc,
    tsub_add_cancel_of_le h₁,add_assoc,tsub_add_cancel_of_le h₂,
    tsub_add_cancel_of_le h₃]

/-- Unexplained positive posterior gain, crediting harmful changes on
the same pair of policies before optimizing. Without this credit an
unrelated positive part could accrue at every inactive interval. -/
def error (k : Choice) (d : Obs → Fin R → ℝ) (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let q := unifiedMeasure[difference dep la c L n π τ | history dep la c hk b]
  (∫⁻ p, ENNReal.ofReal (max 0 (q p)) - ENNReal.ofReal (pred dep la c hk b n k d p)
    ∂unifiedMeasure) - ∫⁻ p, ENNReal.ofReal (max 0 (-q p)) ∂unifiedMeasure

theorem pair_bounds (hR : 0 < R) (k : Choice) (d : Obs → Fin R → ℝ) (π τ : Policy dep la c kn) :
    let e := error dep la c hk b L n k d π τ
    price dep la c L n π.val - price dep la c L n τ.val ∈
      Set.Icc e (e + debit dep la c hk b n) := by
  have hi := integrable_condExp (μ := unifiedMeasure) (m := history dep la c hk b)
    (f := difference dep la c L n π τ)
  rw [price_sub, ← integral_condExp (history_le dep la c hk b), signed_mean hi]
  dsimp only [error, debit, Set.mem_Icc]
  refine ⟨tsub_le_tsub (lintegral_mono fun _ => tsub_le_self) le_rfl, ?_⟩
  rw [tsub_le_iff_left, ← add_assoc]
  refine le_trans ?_ (add_le_add (le_add_tsub ..) le_rfl)
  rw [← lintegral_add_right _ (measurable_bound dep la c hk b n)]
  exact lintegral_mono fun p =>
    le_tsub_add.trans (add_le_add le_rfl (pred_le dep la c hk hR b n k d p))

/-- Optimize over whole admissible continuations after taking
the network expectation. -/
def residual (d : Obs → Fin R → ℝ) : ℝ≥0∞ :=
  ⨆ τ, ⨆ k, ⨆ _ : allows dep la c hk b τ k, ⨅ π, ⨅ _ : (F) π, error dep la c hk b L n k d π τ

/-- The residual cannot introduce a recurring charge even if the
number of intervals grows faster than the scoring horizon. -/
theorem residual_le (hR : 0 < R) (d : Obs → Fin R → ℝ) :
    residual dep la c hk b L n d ≤ loss dep la c hk b L n := by
  unfold loss Timer.fullValue residual
  simp only [ENNReal.sub_iInf]
  refine iSup_le fun τ => iSup_le fun k => iSup_le fun ha => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  have hm : (M) τ := ⟨k,ha⟩
  refine le_trans ?_ (le_iSup_of_le τ (le_iSup_of_le hm le_rfl))
  simp_rw [← iInf_sub_finite _ ht]
  exact iInf_mono fun π => iInf_mono fun _ => (pair_bounds dep la c hk b L n hR k d π τ).1

theorem loss_le (hR : 0 < R) (d : Obs → Fin R → ℝ) :
    loss dep la c hk b L n ≤ residual dep la c hk b L n d + debit dep la c hk b n := by
  unfold loss Timer.fullValue residual
  simp only [ENNReal.sub_iInf]
  refine iSup_le fun τ => iSup_le fun ⟨k,ha⟩ => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  refine le_trans ?_ (add_le_add
    (le_iSup_of_le τ (le_iSup_of_le k (le_iSup_of_le ha le_rfl))) le_rfl)
  simp_rw [← iInf_sub_finite _ ht,ENNReal.iInf_add]
  exact iInf_mono fun π => iInf_mono fun _ => (pair_bounds dep la c hk b L n hR k d π τ).2


theorem sum_between_le (hR : 0 < R) (B : ℕ) (d : Obs → Fin R → ℝ) :
    ∑ j ∈ range B, betweenLoss dep la c L n hk j ≤
      ∑ j ∈ range B, (rest dep la c hk j L n + residual dep la c hk j L n d) +
        ENNReal.ofReal (radius dep la c kn / (n : ℝ)) := by
  refine le_trans ?_ (add_le_add le_rfl (debit_sum dep la c hk hR B n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [between_eq,add_assoc]
  exact add_le_add le_rfl (loss_le dep la c hk j L n hR d)

/-- Remaining charges after removing the one-time pricing error.
The residual still includes forecast and continuation error at the
opening. In particular, later latency costs need not vanish. -/
def remaining (B : ℕ) (d : Obs → Fin R → ℝ) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ((∑ j ∈ range B, senderLoss dep la c L n hk j) +
      ∑ j ∈ range B, (rest dep la c hk j L n + residual dep la c hk j L n d)) +
    remainingLoss dep la c L n hk B + excess dep la c L n (S)

theorem losses_le (hR : 0 < R) (B : ℕ) (d : Obs → Fin R → ℝ) :
    losses dep la c L n hk B (senderLoss dep la c L n hk) ≤
      remaining dep la c hk L n B d + ENNReal.ofReal (radius dep la c kn / (n : ℝ)) := by
  unfold losses remaining
  rw [sum_add_distrib (s := range B) (f := senderLoss dep la c L n hk)]
  refine (add_le_add (add_le_add (add_le_add le_rfl
    (add_le_add le_rfl (sum_between_le dep la c hk L n hR B d))) le_rfl) le_rfl).trans ?_
  exact le_of_eq (by ac_rfl)

/-- Full-prior comparison with any admissible networked competitor.
The first-fill price uncertainty disappears for every choice of
handover cutoff. The surviving terms require independent estimates. -/
theorem excess_le {Msg : Type} (hR : 0 < R) (B : ℕ → ℕ) (d : Obs → Fin R → ℝ)
    {τ : CodedSolution H R Msg} (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    limsup (fun k => remaining dep la c hk L k (B k) d) atTop := by
  refine (excess_le_losses dep la c L hk B hτ).trans ?_
  refine (limsup_le_limsup (Eventually.of_forall fun k =>
    losses_le dep la c hk L k hR (B k) d)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans_eq (by rw [(radius_vanishes dep la c kn).limsup_eq,add_zero])

end Handovers
end Unisono.Solutions.Tight.Bellman.Opening
