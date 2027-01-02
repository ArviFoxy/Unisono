-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Timer
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Holding or refilling after a fractional descent

A hold leaves the switch frame unchanged. Locate the review by completion
of the report round so that either error enters the same Bellman term.
The delivery interval is a forecast. Charge any excess posterior saving
from a different action to the paired continuation, under the full prior.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Timer.Revision

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false

/-- If switching saves d, the two possible regrets are (-d)₊
and d₊. Each worst case is attained at a forecast endpoint. -/
def regret (take : Bool) (d : ℝ) : ℝ := if take then max 0 (-d) else max 0 d

def worst (take : Bool) (g : ℝ × ℝ) : ℝ :=
  regret take (if take then g.1 else g.2)

theorem endpoint (take : Bool) (g : ℝ × ℝ) (h : g.1 ≤ g.2) :
    IsGreatest (regret take '' Set.Icc g.1 g.2) (worst take g) := by
  refine ⟨⟨_, ?_, rfl⟩, ?_⟩
  · cases take <;> simp [h]
  · rintro _ ⟨x,hx,rfl⟩
    cases take
    · exact max_le_max le_rfl hx.2
    · exact max_le_max le_rfl (neg_le_neg hx.1)

/-- This is the Boolean used by updateSenderLevels. Only the part
of the interval straddling zero can cost anything under this rule. -/
theorem minimax (g : ℝ × ℝ) :
    worst (preferRevision g) g = min (max 0 (-g.1)) (max 0 g.2) := by
  change worst (decide (max 0 (-g.1) < max 0 g.2)) g = _
  by_cases h : max 0 (-g.1) < max 0 g.2
  · rw [decide_eq_true h, min_eq_left h.le]; rfl
  · rw [decide_eq_false h, min_eq_right (not_lt.mp h)]; rfl

theorem regret_le (g : ℝ × ℝ) (d : ℝ) :
    regret (preferRevision g) d ≤ min (max 0 (-g.1)) (max 0 g.2) +
      max 0 (max (g.1 - d) (d - g.2)) := by
  rw [← minimax]
  generalize preferRevision g = a
  have h := le_max_left (0:ℝ) (max (g.1 - d) (d - g.2))
  have l := (le_max_left (g.1 - d) (d - g.2)).trans (le_max_right 0 _)
  have u := (le_max_right (g.1 - d) (d - g.2)).trans (le_max_right 0 _)
  cases a
  · change max 0 d ≤ max 0 g.2 + _
    exact max_le (add_nonneg (le_max_left ..) h) (by linarith only [u, le_max_right 0 g.2])
  · change max 0 (-d) ≤ max 0 (-g.1) + _
    exact max_le (add_nonneg (le_max_left ..) h) (by linarith only [l, le_max_right 0 (-g.1)])

variable {H : Type} {R : ℕ}
local notation "St" => AlgState H R ℝ

section Local

variable [WorldPrior ℝ] [DecidableEq H] (g : AlgConfig H R ℝ) (p : DerivedParams ℝ)

def offer (u : St × St) :=
  computeLevelList g p u.1.edges u.1.lastTarget u.2.roundHist u.1.levels

def eligible (u : St × St) : Prop :=
  0 < u.1.levels.length ∧
    u.1.switchFrame + levelSwitchCooldown g p.knobs ≤ u.2.epochCap * g.capBlock ∧
    reviewNeeded p u.1.levels (offer g p u)

def band (u : St × St) :=
  reviewBand g p u.1.edges u.1.lastTarget u.2.roundHist u.1.levels (offer g p u)

omit [DecidableEq H] [WorldPrior ℝ] in
/-- Only the unresolved probability mass in this one cell widens
its price interval. Exactly sampled deadlines contribute zero. -/
theorem cell_width (row : List ℝ) (target x : ℝ) :
    let n := max 1 p.knobs.latGrid
    let j := gridFloorIdx n p.knobs.maxLat x
    let b := deadlineBand g p row target x
    b.2 - b.1 = if gridPoint n p.knobs.maxLat j < x then
      |forecastMissPrice g p * missPriceShare g p target x| *
        |row.getD j 1 - row.getD (min n (j+1)) 1| else 0 := by
  let n := max 1 p.knobs.latGrid
  let j := gridFloorIdx n p.knobs.maxLat x
  let a := row.getD j 1
  let d := row.getD (min n (j+1)) 1
  let c := forecastMissPrice g p * missPriceShare g p target x
  let i := gridPoint n p.knobs.maxLat j
  let y := if AlgScalar.lt i x then d else a
  change max (c*a) (c*y) - min (c*a) (c*y) = if i < x then |c| * |a-d| else 0
  rw [max_sub_min_eq_abs, ← mul_sub, abs_mul]
  have h : AlgScalar.lt i x = decide (i < x) := rfl
  simp only [y,h,decide_eq_true_eq]
  split <;> simp
  exact .inl (abs_sub_comm d a)

/-- A shared forecast cancels when the two commands agree. -/
def uncertainty (u : St × St) (r : Fin R) : ℝ :=
  let x := assocGet u.1.levels r s0
  let y := assocGet (offer g p u) r s0
  let stats := sumWindowStats p.knobs.latGrid
    (u.2.roundHist.map fun rnd => assocGet rnd r (AlgSpeakerStats.empty p.knobs.latGrid))
  let row := speakerMissRisk g p u.1.edges r stats
  let width (t : ℝ) :=
    let b := deadlineBand g p row u.1.lastTarget t
    b.2 - b.1
  if AlgScalar.lt x y || AlgScalar.lt y x then width x + width y else 0

omit [WorldPrior ℝ] in
private theorem accumulate (f : ℝ × ℝ → Fin R → ℝ × ℝ) (w : Fin R → ℝ)
    (hf : ∀ z r, (f z r).2 - (f z r).1 = (z.2 - z.1) + w r) (x : ℝ) :
    let q := (List.finRange R).foldl f (x,x)
    q.2 - q.1 = ∑ r, w r := by
  have h (l : List (Fin R)) (z : ℝ × ℝ) :
      (l.foldl f z).2 - (l.foldl f z).1 =
      l.foldl (fun a r => sAdd a (w r)) (z.2-z.1) := by
    induction l generalizing z with
    | nil => rfl
    | cons r l ih => simp only [List.foldl_cons,ih,hf]; rfl
  dsimp only
  rw [h,sub_self]
  exact foldl_sum_finRange

omit [WorldPrior ℝ] in
private theorem two_cells (z a b : ℝ × ℝ) (d : ℝ) :
    (z.2 + (a.2 - b.1 - d)) - (z.1 + (a.1 - b.2 - d)) =
      z.2 - z.1 + ((a.2 - a.1) + (b.2 - b.1)) := by ring

theorem width (u : St × St) :
    (band g p u).2 - (band g p u).1 = ∑ r, uncertainty g p u r := by
  unfold band reviewBand
  dsimp only
  apply accumulate
  intro z r
  unfold uncertainty
  dsimp only
  split
  · apply two_cells
  · exact (add_zero _).symm

omit [DecidableEq H] [WorldPrior ℝ] in
private theorem cell_nonneg (row : List ℝ) (t x : ℝ) :
    0 ≤ (deadlineBand g p row t x).2 - (deadlineBand g p row t x).1 := by
  rw [cell_width]
  split
  · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact le_rfl

theorem ordered (u : St × St) : (band g p u).1 ≤ (band g p u).2 := by
  rw [← sub_nonneg, width]
  refine sum_nonneg fun r _ => ?_
  unfold uncertainty
  dsimp only
  split
  · exact add_nonneg (cell_nonneg ..) (cell_nonneg ..)
  · exact le_rfl

theorem worst_le_half (u : St × St) :
    let a := band g p u
    worst (preferRevision a) a ≤ (∑ r, uncertainty g p u r) / 2 := by
  intro a
  rw [minimax,← width]
  have h := ordered g p u
  change a.1 ≤ a.2 at h
  change min (max 0 (-a.1)) (max 0 a.2) ≤ (a.2-a.1)/2
  rcases le_total (-a.1) a.2 with hl | hr
  · exact (min_le_left ..).trans (max_le (by linarith) (by linarith))
  · exact (min_le_right ..).trans (max_le (by linarith) (by linarith))

def schedule (u : St × St) (take : Bool) :=
  if take then (u.1.levels, offer g p u, u.2.epochCap * g.capBlock)
  else (u.1.prevLevels, u.1.levels, u.1.switchFrame)

/-- The complete transmitted schedule, including the boundary and
previous levels. Holding still rolls the evidence window forward. -/
theorem issued (s : St) (now : ℝ) :
    let t := (stepHost g p g.sender s ⟨now,.timer⟩).1
    s.epochCap < t.epochCap → eligible g p (s,t) →
      (t.prevLevels,t.levels,t.switchFrame) = schedule g p (s,t) (preferRevision (band g p (s,t))) ∧
      t.roundHist = pushBounded (max 1 p.knobs.ermWindow) s.curRoundStats s.roundHist := by
  dsimp only [stepHost,stepTimer]
  simp only [↓reduceIte]
  split
  · exact fun _ h => by
      obtain ⟨hn,hc,hr⟩ := h
      dsimp only [offer] at hn hc hr
      have he : s.levels.isEmpty = false := by
        cases hl : s.levels <;> simp [hl] at hn ⊢
      refine ⟨?_,rfl⟩
      simp only [schedule,band,offer,updateSenderLevels,he,Bool.false_eq_true,↓reduceIte,
        hc,acceptRevision,hr,Bool.not_true,Bool.false_or]
      rfl
  · exact fun h => (lt_irrefl _ h).elim

theorem signals [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    MeasurableSet {u | eligible g p u} ∧ Measurable (band g p) := by
  have hi := measurable_reviewInputs g p
  have h : Measurable fun u : St × St => (u.1.epochCap,u.1.levels.length,u.1.switchFrame) :=
    measurable_roundFields.comp measurable_fst
  have ht : Measurable fun u : St × St => u.2.epochCap :=
    measurable_roundFields.fst.comp measurable_snd
  exact ⟨(measurableSet_lt measurable_const h.snd.fst).inter
    ((measurableSet_le (h.snd.snd.add_const (levelSwitchCooldown g p.knobs))
      (ht.mul_const g.capBlock)).inter (measurableSet_eq_fun hi.fst measurable_const)),hi.snd⟩

end Local

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
local notation "U" => UnifiedSpace H R
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "W" => unifiedWorld dep
local notation "ho" => handoverStep dep la c hk
local notation "sender" => fun p => senderAt dep la c kn ((W) p)

variable (b : ℕ)

def reached (p : U) (i : ℕ) : Prop :=
  i = (ho) p (b+1) ∨ ((ho) p b < i ∧ i < (ho) p (b+1) ∧
    ((sender) p i).epochCap < ((sender) p (i+1)).epochCap)

theorem exists_step (p : U) : ∃ i, reached dep la c hk b p i := ⟨_,Or.inl rfl⟩

def step (p : U) := Nat.find (exists_step dep la c hk b p)
local notation "J" => step dep la c hk b

def here (p : U) : Prop := (J) p < (ho) p (b+1)

def states (p : U) : St × St := ((sender) p ((J) p), (sender) p ((J) p+1))

local notation "A" => states dep la c hk b

theorem selected {p : U} (h : here dep la c hk b p) :
    rolled dep la c hk b p ∧ ((A) p).1.epochCap < ((A) p).2.epochCap := by
  rcases Nat.find_spec (exists_step dep la c hk b p) with he | ⟨hl,hu,hc⟩
  · exact (ne_of_lt h he).elim
  exact ⟨⟨_,hl,hu,hc⟩,hc⟩

theorem unique {i : ℕ} {p : U} (hl : (ho) p b < i) (hu : i < (ho) p (b+1))
    (hc : ((sender) p i).epochCap < ((sender) p (i+1)).epochCap) : (J) p = i := by
  have hm : (J) p ≤ i := Nat.find_min' (exists_step dep la c hk b p) (.inr ⟨hl,hu,hc⟩)
  by_contra hn
  rcases Nat.find_spec (exists_step dep la c hk b p) with he | ⟨hj,_,hr⟩
  · exact hu.not_ge (he.ge.trans hm)
  exact round_separation dep la c hk hj hu hr hc (lt_of_le_of_ne hm hn)

def reviewed (p : U) : Prop := here dep la c hk b p ∧ eligible (cfg) (tp) ((A) p)

/-- Live sender state, before any new packet is observed. -/
theorem implemented {p : U} (h : reviewed dep la c hk b p) :
    let u := (A) p
    (u.2.prevLevels,u.2.levels,u.2.switchFrame) =
      schedule (cfg) (tp) u (preferRevision (band (cfg) (tp) u)) ∧
    u.2.roundHist = pushBounded (max 1 kn.ermWindow) u.1.curRoundStats u.1.roundHist := by
  have hc := (selected dep la c hk b h.1).2
  rcases epoch dep la c (kn := kn) p ((J) p) with ⟨he,_⟩ | ⟨⟨x,hx⟩,_⟩
  · exact (hc.ne he.symm).elim
  have hs : ((A) p).2 = (stepHost (cfg) (tp) dep.sender ((A) p).1 ⟨x,.timer⟩).1 := by
    unfold states senderAt tightHostStateAt
    simp only [hx,List.map_append,List.map_singleton,runTightHost_concat]
    rfl
  have hh := h.2
  generalize (A) p = u at hs hc hh ⊢
  rcases u with ⟨s,t⟩
  dsimp only at hs
  subst t
  exact issued (cfg) (tp) s x hc hh

/-- Compare the actual schedule with either decision on the same
sender information. The nominal interval and any error outside it
are priced separately. -/
theorem live_regret {p : U} (h : reviewed dep la c hk b p) :
    let u := (A) p
    let g := band (cfg) (tp) u
    ∃ take, (u.2.prevLevels,u.2.levels,u.2.switchFrame) = schedule (cfg) (tp) u take ∧
      (∀ alt, worst take g ≤ worst alt g) ∧
      ∀ d, regret take d ≤ (∑ r, uncertainty (cfg) (tp) u r) / 2 +
        max 0 (max (g.1 - d) (d - g.2)) := by
  intro u g
  refine ⟨preferRevision g,(implemented dep la c hk b h).1,?_,fun d => ?_⟩
  · intro alt
    rw [minimax]
    cases alt
    · exact min_le_right ..
    · exact min_le_left ..
  · have hm := regret_le g d
    rw [← minimax] at hm
    exact hm.trans (add_le_add (worst_le_half (cfg) (tp) u) le_rfl)

/-! ## Information and the price of bin uncertainty -/

def snapshot (p : U) : St × St :=
  if here dep la c hk b p then (A) p
  else (AlgState.init kn.latGrid, AlgState.init kn.latGrid)

theorem measurable_snapshot [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    Measurable (snapshot dep la c hk b) := by
  have hm (i : ℕ) : Measurable fun p => (sender) p i :=
    (measurable_tightState (cfg) (tp) dep.sender).comp (measurable_views dep la c (kn := kn) i)
  have he (i : ℕ) : Measurable fun p => ((sender) p i).epochCap :=
    measurable_roundFields.fst.comp (hm i)
  have hh := measurable_handoverStep dep la c hk
  have hj : Measurable (J) := by
    refine measurable_find (p := fun p i => reached dep la c hk b p i) (exists_step dep la c hk b) ?_
    intro i
    exact (measurableSet_eq_fun measurable_const (hh (b+1))).union
      ((measurableSet_lt (hh b) measurable_const).inter
        ((measurableSet_lt measurable_const (hh (b+1))).inter (measurableSet_lt (he i) (he (i+1)))))
  exact Measurable.ite (measurableSet_lt hj (hh (b+1)))
    (measurable_sample (f := sender) hm hj) measurable_const

@[instance_reducible] def information : MeasurableSpace U :=
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  MeasurableSpace.comap (snapshot dep la c hk b) inferInstance

theorem information_le :
    information dep la c hk b ≤ inferInstanceAs (MeasurableSpace U) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact (measurable_snapshot dep la c hk b).comap_le

local notation "M" => (c.missed : ℝ) * dep.rate
local notation "obs" => snapshot dep la c hk b

/-- Convert group prices to per-speaker costs. Clip only the budget
assigned to this term. Excess above the cap stays in the posterior bill. -/
def allowance (e : ℝ≥0) (p : U) : ℝ :=
  let u := (obs) p
  let a := band (cfg) (tp) u
  if eligible (cfg) (tp) u then
    e * min (M) (worst (preferRevision a) a / (max 1 R : ℕ)) else 0

theorem allowance_observable (e : ℝ≥0) :
    Measurable[information dep la c hk b] (allowance dep la c hk b e) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hm : Measurable[information dep la c hk b] (obs) := comap_measurable _
  have h := signals (cfg) (tp)
  have ha := h.2.comp hm
  unfold allowance
  simp only [minimax]
  exact Measurable.ite (hm h.1) (measurable_const.mul (measurable_const.min
    (((measurable_const.max ha.fst.neg).min (measurable_const.max ha.snd)).div_const _)))
    measurable_const

theorem allowance_bounds (e : ℝ≥0) (p : U) :
    allowance dep la c hk b e p ∈ Set.Icc 0
      (if rolled dep la c hk b p then e * (M) else 0) := by
  have h := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  simp only [allowance,minimax]
  by_cases he : eligible (cfg) (tp) ((obs) p)
  · rw [ite_eq_left he]
    have hh : here dep la c hk b p := by
      by_contra hn
      rw [snapshot,ite_eq_right hn] at he
      exact (Nat.lt_irrefl 0) he.1
    rw [ite_eq_left (selected dep la c hk b hh).1]
    exact ⟨mul_nonneg e.coe_nonneg (le_min h (div_nonneg
        (le_min (le_max_left ..) (le_max_left ..)) (Nat.cast_nonneg _))),
      mul_le_mul_of_nonneg_left (min_le_left ..) e.coe_nonneg⟩
  rw [ite_eq_right he]
  exact ⟨le_rfl,by split <;> first | exact mul_nonneg e.coe_nonneg h | exact le_rfl⟩

/-- The half-width comparison on the live decision without conditioning
the prior on any review. Off a review the ambiguity charge is zero. -/
theorem allowance_le_width (e : ℝ≥0) (p : U) :
    allowance dep la c hk b e p ≤ if reviewed dep la c hk b p then
      e * (((∑ r, uncertainty (cfg) (tp) ((A) p) r) / 2) / (max 1 R : ℕ)) else 0 := by
  by_cases hh : here dep la c hk b p
  · simp only [allowance,snapshot,hh,↓reduceIte,reviewed,true_and]
    split
    · exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans
        (div_le_div_of_nonneg_right (worst_le_half ..) (Nat.cast_nonneg _))) e.coe_nonneg
    · exact le_rfl
  · have he : ¬ eligible (cfg) (tp) ((obs) p) := by
      intro h
      rw [snapshot,ite_eq_right hh] at h
      exact (Nat.lt_irrefl 0) h.1
    simp only [allowance,he,↓reduceIte,reviewed,hh,false_and,le_refl]

def risk (e : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (allowance dep la c hk b e p) ∂unifiedMeasure

/-- The sum of the actual ambiguity charges is bounded independently
of the horizon. The cap is coarse for the full stream. -/
theorem risk_uniform (B : ℕ) (α : ℝ≥0) :
    ∑ j ∈ range B, risk dep la c hk j (exposure dep kn B α) ≤
      α * c.missed * ENNReal.ofReal dep.rate := by
  let e := exposure dep kn B α
  let f := fun j p => ENNReal.ofReal (allowance dep la c hk j e p)
  have hm (j) : Measurable (f j) := ENNReal.measurable_ofReal.comp
    ((allowance_observable dep la c hk j e).mono (information_le dep la c hk j) le_rfl)
  unfold risk
  rw [← lintegral_finsetSum (f := f) _ (fun j _ => hm j)]
  refine le_trans ?_ (normalizeExposure dep c hk B α)
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal
    (rounds dep kn B * (e * (M)))) ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  intro p
  dsimp only [f]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (allowance_bounds dep la c hk j e p).1)]
  exact ENNReal.ofReal_le_ofReal (sum_rolled dep la c hk p B e
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) _ (fun j => (allowance_bounds dep la c hk j e p).2))

/-! ## A choice in the networked Bellman comparison -/

local notation "livePolicy" => live dep la c hk
local notation "HostLog" => List (Event H R (AlgMsg H R ℝ × CodedSend))

/-- The other schedule on exactly the gated sync messages. Preserve
clock fields, feedback, send order, timers and the bandwidth budget.
Membership below also requires a complete admissible continuation. -/
def opposite (u : St × St) (v : HostLog) : CodedAction H (AlgMsg H R ℝ) :=
  let a := (runHostStep (cfg) (tp) dep.sender (v.map toAlgEvent)).2
  let change := schedule (cfg) (tp) u (!preferRevision (band (cfg) (tp) u))
  let sends := a.sends.map fun (dst,msg,sym) =>
    match msg with
    | .sync info =>
      let next := {info with
        prevLevels := change.1, levels := change.2.1, switchFrame := change.2.2}
      (dst, AlgMsg.sync next, sym)
    | _ => (dst,msg,sym)
  AlgAction.toCodedAction (DerivedParams.fecKPos (tp)) (cfg).capBlock {a with sends}

def through (τ : Policy dep la c kn) : Prop :=
  afterAction dep la c hk b (livePolicy) τ ∧
    ∀ p j, j ≤ (J) p → τ.val.states ((W) p) la j = (S).states ((W) p) la j

def unchanged (τ : Policy dep la c kn) (p : U) : Prop :=
  τ.val.states ((W) p) la ((J) p+1) = (S).states ((W) p) la ((J) p+1)

def keep (τ : Policy dep la c kn) : Prop :=
  through dep la c hk b τ ∧ ∀ p, here dep la c hk b p → unchanged dep la c hk b τ p

def menu (τ : Policy dep la c kn) : Prop :=
  through dep la c hk b τ ∧ ∀ p, here dep la c hk b p →
    unchanged dep la c hk b τ p ∨ (reviewed dep la c hk b p ∧
      let v := senderViews dep la c (kn := kn) p ((J) p+1)
      τ.val dep.sender v = opposite dep la c (kn := kn) ((A) p) v)

local notation "F" => keep dep la c hk b
local notation "G" => menu dep la c hk b

theorem before_keep {τ : Policy dep la c kn} (h : before dep la c hk (b+1) τ) : (F) τ := by
  refine ⟨⟨next_after dep la c hk b h,fun p j hj => h.1 p j (hj.trans ?_)⟩,
    fun p hh => h.1 p _ hh⟩
  exact Nat.find_min' (exists_step dep la c hk b p) (.inl rfl)

theorem keep_menu {τ : Policy dep la c kn} (h : (F) τ) : (G) τ :=
  ⟨h.1, fun p hh => .inl (h.2 p hh)⟩

variable (L : ℝ≥0) (n : ℕ)
local notation "V" => fullValue dep la c (kn := kn) L n

def loss := (V) (F) - (V) (G)

/-- Retain the exact prices of all decisions before and after this
choice. The middle term is the only one being estimated. -/
def parts (x : ℝ≥0∞) : ℝ≥0∞ :=
  (value dep la c L n hk (b+1) - (V) (F)) + x + ((V) (G) - chosenValue dep la c L n hk b)

theorem between_eq :
    parts dep la c hk b L n (loss dep la c hk b L n) = betweenLoss dep la c L n hk b := by
  have hf : (V) (F) ≤ value dep la c L n hk (b+1) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (before_keep dep la c hk b h) le_rfl)
  have hg : (V) (G) ≤ (V) (F) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ
      (iInf_le_of_le (keep_menu dep la c hk b h) le_rfl)
  have ha : chosenValue dep la c L n hk b ≤ (V) (G) :=
    le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h.1.1 le_rfl)
  unfold parts loss
  rw [tsub_add_tsub_cancel hf hg,tsub_add_tsub_cancel (hg.trans hf) ha]
  rfl

/-- Posterior advantage of the competing continuation in actual
clipped cost per second. This includes all five costs, all receivers
and every later action on the same world. -/
def posterior (π τ : Policy dep la c kn) : U → ℝ :=
  unifiedMeasure[difference dep la c L n π τ | information dep la c hk b]

/-- Charge only favorable savings above the ambiguity budget.
Credit harmful alternatives on the same pair before optimizing. -/
def bill (e : ℝ≥0) (π τ : Policy dep la c kn) : ℝ≥0∞ :=
  let z := posterior dep la c hk b L n π τ
  (∫⁻ p, ENNReal.ofReal (max 0 (z p - allowance dep la c hk b e p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

theorem pair_bounds (e : ℝ≥0) (π τ : Policy dep la c kn) :
    price dep la c L n π.val - price dep la c L n τ.val ∈
      Set.Icc (bill dep la c hk b L n e π τ)
        (bill dep la c hk b L n e π τ + risk dep la c hk b e) := by
  let z := posterior dep la c hk b L n π τ
  let a := allowance dep la c hk b e
  have hi : Integrable z unifiedMeasure := integrable_condExp
  have ha : Measurable a :=
    (allowance_observable dep la c hk b e).mono (information_le dep la c hk b) le_rfl
  have hn (p) : 0 ≤ a p := (allowance_bounds dep la c hk b e p).1
  rw [price_sub,← integral_condExp (information_le dep la c hk b)]
  change ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) ∈ _
  rw [signed_mean hi]
  unfold bill risk
  dsimp only
  refine ⟨tsub_le_tsub (lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (max_le_max le_rfl (sub_le_self _ (hn p)))) le_rfl, ?_⟩
  rw [tsub_le_iff_right,add_right_comm]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)
  have hma : Measurable fun p => ENNReal.ofReal (allowance dep la c hk b e p) :=
    ENNReal.measurable_ofReal.comp ha
  rw [← lintegral_add_right _ hma]
  refine lintegral_mono fun p => ?_
  change ENNReal.ofReal (max 0 (z p)) ≤ ENNReal.ofReal (max 0 (z p - a p)) + ENNReal.ofReal (a p)
  rw [← ENNReal.ofReal_add (le_max_left ..) (hn p)]
  exact ENNReal.ofReal_le_ofReal (max_le (add_nonneg (le_max_left ..) (hn p))
    (sub_le_iff_le_add.mp (le_max_right ..)))

def residual (e : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : (G) τ, ⨅ π, ⨅ _ : (F) π, bill dep la c hk b L n e π τ

theorem loss_bounds (e : ℝ≥0) :
    loss dep la c hk b L n ∈ Set.Icc (residual dep la c hk b L n e)
      (residual dep la c hk b L n e + risk dep la c hk b e) :=
  policy_envelope dep la c L n (F) (G) _ _ (pair_bounds dep la c hk b L n e)

theorem between_bounds (e : ℝ≥0) :
    betweenLoss dep la c L n hk b ∈ Set.Icc
      (parts dep la c hk b L n (residual dep la c hk b L n e))
      (parts dep la c hk b L n (residual dep la c hk b L n e) + risk dep la c hk b e) := by
  rw [← between_eq]
  have h := loss_bounds dep la c hk b L n e
  unfold parts
  refine ⟨add_le_add (add_le_add le_rfl h.1) le_rfl, ?_⟩
  rw [add_right_comm _ _ (risk dep la c hk b e),add_assoc _ _ (risk dep la c hk b e)]
  exact add_le_add (add_le_add le_rfl h.2) le_rfl

/-- Every other decision and the positive excess of the posterior
over the forecast remain explicit. No control of that excess is assumed. -/
def remaining (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  let e := exposure dep kn B α
  initialLoss dep la c L n hk +
    (∑ j ∈ range B, (senderLoss dep la c L n hk j +
      parts dep la c hk j L n (residual dep la c hk j L n e))) +
    remainingLoss dep la c L n hk B + excess dep la c L n (S)

theorem horizon (B : ℕ) (α : ℝ≥0) :
    losses dep la c L n hk B (senderLoss dep la c L n hk) ∈
      Set.Icc (remaining dep la c hk L n B α)
        (remaining dep la c hk L n B α + ∑ j ∈ range B,
          risk dep la c hk j (exposure dep kn B α)) := by
  let e := exposure dep kn B α
  unfold losses remaining
  dsimp only
  constructor
  · exact add_le_add (add_le_add (add_le_add le_rfl
      (sum_le_sum fun j _ => add_le_add le_rfl (between_bounds dep la c hk j L n e).1))
        le_rfl) le_rfl
  · conv_rhs =>
      rw [add_right_comm _ (excess ..),add_right_comm _ (remainingLoss ..),
        add_assoc (initialLoss ..), ← sum_add_distrib]
    refine add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum fun j _ => ?_)) le_rfl) le_rfl
    rw [add_assoc]
    exact add_le_add le_rfl (between_bounds dep la c hk j L n e).2

/-- Uniform across all horizon cutoffs and all admissible competitors.
The sum of risks can be used directly or bounded by risk_uniform.
The remaining term still includes the conditional forecast error. -/
theorem excess_le_revision (B : ℕ → ℕ) (α : ℝ≥0) {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    limsup (fun k => remaining dep la c hk L k (B k) α +
      ∑ j ∈ range (B k), risk dep la c hk j (exposure dep kn (B k) α)) atTop :=
  (excess_le_losses dep la c L hk B hτ).trans (limsup_le_limsup
    (Eventually.of_forall fun k => (horizon dep la c hk L k (B k) α).2))

end Unisono.Solutions.Tight.Bellman.Timer.Revision
