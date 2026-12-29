-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Refill

/-!
# Future demand and the cost of carrying an extra buffer

Compare the two feasible commands from the *same* timer state. A later
demand can absorb part of the cost of draining the extra delay. It must
be the same demand in both prices at each speaker. The endpoints below
refer to this one uncertainty in the decision price. Forecasting the
actual continuation, including the response of the receivers, still
has its own error against the conditional five-cost difference.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Timer.Retention
open MeasureTheory Filter Finset Selection
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

private def offset (a b d : ℝ) := max 0 (a-d) - max 0 (b-d) - (a-b)/2

private theorem offset_le (a b d : ℝ) : |offset a b d| ≤ |a-b| / 2 := by
  unfold offset
  rw [abs_le]
  have hl := neg_le_abs (a-b)
  have hu := le_abs_self (a-b)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

private def high (a b : ℝ) := if b ≤ a then 0 else b

private theorem high_spec {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ high a b ∧ offset a b (high a b) = |a-b|/2 := by
  unfold offset high
  split
  next h =>
    rw [sub_zero, sub_zero, max_eq_right ha, max_eq_right hb, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨le_rfl,by ring⟩
  next h =>
    have hn := sub_nonpos.mpr (le_of_not_ge h)
    rw [sub_self,max_self,max_eq_left hn,abs_of_nonpos hn]
    exact ⟨hb,by ring⟩

/-- Regret for the better of the two deterministic choices. The
excess for keeping a command with a positive alternative is accounted
for separately in the sender bound. -/
theorem binary (y e : ℝ) :
    min (max 0 (y+e)) (max 0 (e-y)) = timerDecisionRounding y e ∧
    max 0 (y+e) = timerDecisionRounding y e + max 0 (y + min y e) := by
  change _ = max 0 (e - |y|) ∧ _ = max 0 (e - |y|) + _
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h,min_eq_right (max_le_max le_rfl (by linarith : e-y ≤ y+e))]
    refine ⟨rfl,?_⟩
    rcases le_total y e with h₁|h₁
    · rw [min_eq_left h₁,max_eq_right (sub_nonneg.mpr h₁),
        max_eq_right (add_nonneg h h),max_eq_right (add_nonneg h (h.trans h₁))]
      ring
    rw [min_eq_right h₁,max_eq_left (sub_nonpos.mpr h₁),zero_add]
  rw [abs_of_nonpos h,sub_neg_eq_add,add_comm e y,
    min_eq_left (max_le_max le_rfl (by linarith : y+e ≤ e-y)),
    max_eq_left (add_nonpos h ((min_le_left y e).trans h)),add_zero]
  exact ⟨rfl,rfl⟩

section Price
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]
  (g : AlgConfig H R ℝ) (p : DerivedParams ℝ) (old st : AlgState H R ℝ)
  (alt : List (Fin R × ℝ))

def bill (lv : List (Fin R × ℝ)) (r : Fin R) :=
  if drainEnabled g p old.levels (fun i => assocGet lv i 0) then
    drainBill g p (assocGet lv r 0 - assocGet old.levels r 0) else 0

theorem bill_nonneg (r : Fin R) : 0 ≤ bill g p old alt r := by
  unfold bill
  split
  · exact drainBill_nonneg ..
  exact le_rfl

theorem posted :
    retentionPrice g p old.levels (fun i => assocGet alt i 0) =
      retentionShare p * ((∑ r, bill g p old alt r) / 2) := by
  rw [retentionPrice_eq,retentionReserve_eq]
  simp only [bill,drainEnabled_iff,ite_not]
  split
  · simp only [sum_const_zero,zero_div]
  · rfl

/-- The first window consists of consecutive revision prices. Store
the lump sum for the unresolved tail in the final position. -/
def layer (lv : List (Fin R × ℝ)) (r : Fin R) (i : ℕ) : ℝ :=
  let rise := assocGet lv r 0 - assocGet old.levels r 0
  if drainEnabled g p old.levels (fun k => assocGet lv k 0) then
    if i = max 1 p.knobs.ermWindow then beyondWindow g p rise else
      revisionCost (max 0 p.weights.latency) (max 0 p.weights.tracking)
        (retainedRise p rise (i+1))
  else 0

local notation "window" => range (max 1 p.knobs.ermWindow + 1)

private theorem layers_eq (r : Fin R) :
    ∑ i ∈ window, layer g p old alt r i = bill g p old alt r := by
  rw [sum_range_succ]
  unfold bill layer
  dsimp only
  split
  · rw [ite_eq_left rfl,drainBill_eq]
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [ite_eq_right (mem_range.mp hi).ne]
    rfl
  rw [sum_const_zero,zero_add]

private theorem layers_nonneg (r : Fin R) (i : ℕ) : 0 ≤ layer g p old alt r i := by
  unfold layer
  dsimp only
  split
  · split
    · exact beyondWindow_nonneg ..
    exact mul_nonneg (le_max_left ..)
      (add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (le_max_left ..)))
  exact le_rfl

private theorem layers_order (lv : List (Fin R × ℝ)) (r : Fin R)
    (h : assocGet alt r 0 ≤ assocGet lv r 0) :
    layer g p old alt r ≤ layer g p old lv r ∨ layer g p old lv r ≤ layer g p old alt r := by
  by_cases ha : drainEnabled g p old.levels (fun i => assocGet alt i 0) = true
  · by_cases hb : drainEnabled g p old.levels (fun i => assocGet lv i 0) = true
    · left
      intro i
      simp only [layer,ha,hb,↓reduceIte]
      split
      · exact beyondWindow_mono g p (sub_le_sub h le_rfl)
      exact revisionCost_mono (le_max_left ..) (le_max_left ..) (le_max_left ..)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub h le_rfl) le_rfl))
    right
    intro i
    exact le_trans (b := 0) (by simp only [layer,hb,Bool.false_eq_true,↓reduceIte,le_refl]) (layers_nonneg ..)
  left
  intro i
  exact le_trans (b := 0) (by simp only [layer,ha,Bool.false_eq_true,↓reduceIte,le_refl]) (layers_nonneg ..)

omit pop in
private theorem collapse (S : Finset ℕ) {f h : ℕ → ℝ} (d : ℕ → ℝ)
    (hh : ∀ i, 0 ≤ h i) (le : h ≤ f) :
    ∃ c : ℝ, 0 ≤ c ∧ (∑ i ∈ S, max 0 (f i - d i)) - (∑ i ∈ S, max 0 (h i - d i)) =
      max 0 ((∑ i ∈ S, f i) - c) - max 0 ((∑ i ∈ S, h i) - c) := by
  let u := (∑ i ∈ S, max 0 (f i - d i)) - (∑ i ∈ S, max 0 (h i - d i))
  have hu : 0 ≤ u := sub_nonneg.mpr (sum_le_sum fun i _ =>
    max_le_max le_rfl (sub_le_sub (le i) le_rfl))
  have hb : u ≤ (∑ i ∈ S, f i) - ∑ i ∈ S, h i := by
    unfold u
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := le i
    simp only [max_def]
    split_ifs <;> linarith
  have hc := le_sub_comm.mp hb
  refine ⟨(∑ i ∈ S, f i) - u, (sum_nonneg fun i _ => hh i).trans hc,?_⟩
  rw [max_eq_left (sub_nonpos.mpr hc),sub_sub_cancel,max_eq_right hu,sub_zero]

/-- Cost of carrying the increase above a changing common requirement.
In the explicit window each credit may be the price of a new required
delay. The last one applies only to the nominal tail reserve. -/
def afterDemand (lv : List (Fin R × ℝ)) (d : Fin R → ℕ → ℝ) (r : Fin R) :=
  ∑ i ∈ window, max 0 (layer g p old lv r i - d r i)

/-- A single equivalent credit per speaker suffices even if demand
changes at every revision. This uses the common ordering of the two
drain curves, not a stationary demand or independence assumption. -/
theorem equivalent_credit (lv : List (Fin R × ℝ)) (d : Fin R → ℕ → ℝ) :
    ∃ c : Fin R → ℝ, (∀ r, 0 ≤ c r) ∧ ∀ r,
      afterDemand g p old lv d r - afterDemand g p old alt d r =
        max 0 (bill g p old lv r - c r) - max 0 (bill g p old alt r - c r) := by
  suffices ∀ r, ∃ x : ℝ, 0 ≤ x ∧
      afterDemand g p old lv d r - afterDemand g p old alt d r =
        max 0 (bill g p old lv r - x) - max 0 (bill g p old alt r - x) by
    choose c h e using this
    exact ⟨c,h,e⟩
  intro r
  have ho : layer g p old alt r ≤ layer g p old lv r ∨
      layer g p old lv r ≤ layer g p old alt r :=
    (le_total (assocGet alt r 0) (assocGet lv r 0)).elim
      (layers_order g p old alt lv r) (fun h => (layers_order g p old lv alt r h).symm)
  rw [← layers_eq,← layers_eq]
  rcases ho with h|h
  · exact collapse window (d r) (layers_nonneg g p old alt r) h
  obtain ⟨c,hc,e⟩ := collapse window (d r) (layers_nonneg g p old lv r) h
  refine ⟨c,hc,?_⟩
  unfold afterDemand
  rw [← neg_sub, e, neg_sub]

local notation "a" => bill g p old st.levels
local notation "b" => bill g p old alt
local notation "q" => retentionShare p / ((max 1 R : ℕ) : ℝ)
local notation "E" => timerCarryRadius g p old st alt

omit pop in
private theorem denom_pos (n : ℕ) : (0:ℝ) < (max 1 n : ℕ) := by positivity

private theorem scale_nonneg : 0 ≤ retentionShare p / ((max 1 R : ℕ) : ℝ) :=
  div_nonneg (retentionShare_bounds p).1 (denom_pos R).le

theorem radius_eq : E = (q) * ∑ r, |(a) r - (b) r|/2 := by
  unfold timerCarryRadius
  dsimp only
  rw [foldl_sum_finRange]
  change retentionShare p * ((∑ r, |(a) r - (b) r|) / (1+1)) / (max 1 R : ℕ) = _
  rw [← sum_div]
  ring

theorem radius_nonneg : 0 ≤ E := by
  rw [radius_eq]
  exact mul_nonneg (scale_nonneg (R := R) p)
    (sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by norm_num))

variable [DecidableEq H]
local notation "Y" => timerGain g p old st alt

/-- Keep the delivery, timing, speed and refill prices fixed.
Replace just the carried part by its cost after the same credit at
each speaker on both sides. The sender does not observe this credit. -/
def repriced (d : Fin R → ℝ) : ℝ :=
  let fee := fun lv => retentionPrice g p old.levels (fun i => assocGet lv i 0)
  Y - (fee st.levels - fee alt) / (max 1 R : ℕ) +
    (q) * ∑ r, (max 0 ((a) r - d r) - max 0 ((b) r - d r))

private theorem repriced_eq (d : Fin R → ℝ) :
    repriced g p old st alt d - Y = (q) * ∑ r, offset ((a) r) ((b) r) (d r) := by
  unfold repriced
  dsimp only
  rw [posted,posted]
  simp only [offset,sum_sub_distrib,← sum_div]
  ring

/-- Only the difference of two descent bills is exposed to error.
The bound also holds if the credit depends on the entire future. -/
theorem error (d : Fin R → ℝ) : |repriced g p old st alt d - Y| ≤ E := by
  rw [repriced_eq,radius_eq,abs_mul,abs_of_nonneg (scale_nonneg (R := R) p)]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun _ _ => offset_le ..)) (scale_nonneg (R := R) p)

/-- Vary every credit independently over revisions. This is the
same interval used by the timer bound even for a demand path chosen
after observing both commands. -/
theorem path_error (d : Fin R → ℕ → ℝ) :
    let actual := fun lv => ∑ r, afterDemand g p old lv d r
    let fee := fun lv => retentionPrice g p old.levels (fun i => assocGet lv i 0)
    |(q) * (actual st.levels - actual alt) -
      (fee st.levels - fee alt) / (max 1 R : ℕ)| ≤ E := by
  intro actual fee
  obtain ⟨c,_,hc⟩ := equivalent_credit g p old alt st.levels d
  have he := error g p old st alt c
  unfold repriced at he
  dsimp only at he
  unfold actual
  rw [← sum_sub_distrib]
  simp_rw [hc]
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  unfold fee
  ring

theorem endpoints :
    (∃ d : Fin R → ℝ, (∀ r, 0 ≤ d r) ∧ repriced g p old st alt d = Y + E) ∧
    (∃ d : Fin R → ℝ, (∀ r, 0 ≤ d r) ∧ repriced g p old st alt d = Y - E) := by
  have ha := bill_nonneg g p old st.levels
  have hb := bill_nonneg g p old alt
  constructor
  · refine ⟨fun r => high ((a) r) ((b) r), fun r => (high_spec (ha r) (hb r)).1,?_⟩
    rw [add_comm,← sub_eq_iff_eq_add,repriced_eq,radius_eq]
    exact congrArg ((q) * ·) (sum_congr rfl fun r _ => (high_spec (ha r) (hb r)).2)
  refine ⟨fun r => high ((b) r) ((a) r), fun r => (high_spec (hb r) (ha r)).1,?_⟩
  rw [sub_eq_neg_add,← sub_eq_iff_eq_add,repriced_eq,radius_eq,← mul_neg,← sum_neg_distrib]
  refine congrArg ((q) * ·) (sum_congr rfl fun r _ => ?_)
  rw [abs_sub_comm,← (high_spec (hb r) (ha r)).2]
  unfold offset
  ring

/-- No fixed prediction has smaller worst absolute error for this
comparison. This is an assertion about pricing, before policy selection. -/
theorem minimax {y ε : ℝ}
    (h : ∀ d, (∀ r, 0 ≤ d r) → |repriced g p old st alt d - y| ≤ ε) :
    E + |Y - y| ≤ ε := by
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := endpoints g p old st alt
  have h₁ := (abs_le.mp (h u hu)).2
  have h₂ := (abs_le.mp (h v hv)).1
  rw [eu] at h₁
  rw [ev] at h₂
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [h₁,h₂]

/-- Worst regret of keeping the issued command versus taking the
alternative, with only the carry prices changed. Both suprema are
attained by nonnegative credits on this fixed pair. -/
theorem decision_endpoints :
    IsGreatest {z | ∃ d, (∀ r, 0 ≤ d r) ∧ z = max 0 (repriced g p old st alt d)}
      (max 0 (Y + E)) ∧
    IsGreatest {z | ∃ d, (∀ r, 0 ≤ d r) ∧ z = max 0 (-repriced g p old st alt d)}
      (max 0 (E - Y)) := by
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := endpoints g p old st alt
  constructor
  · refine ⟨⟨u,hu,by rw [eu]⟩, ?_⟩
    rintro _ ⟨d,_,rfl⟩
    exact max_le_max le_rfl (sub_le_iff_le_add'.mp (abs_le.mp (error g p old st alt d)).2)
  refine ⟨⟨v,hv,by rw [ev,neg_sub]⟩,?_⟩
  rintro _ ⟨d,_,rfl⟩
  refine max_le_max le_rfl ?_
  linarith only [(abs_le.mp (error g p old st alt d)).1]

omit [DecidableEq H] in
theorem radius_le (x : ℝ) (h : ∀ r, 0 ≤ assocGet old.levels r 0)
    (hi : ∀ r, assocGet st.levels r 0 ≤ x) (ha : ∀ r, assocGet alt r 0 ≤ x) :
    E ≤ retentionShare p * (drainBill g p x / 2) := by
  have bound (lv : List (Fin R × ℝ)) (hl : ∀ r, assocGet lv r 0 ≤ x) (r : Fin R) :
      bill g p old lv r ≤ drainBill g p x := by
    unfold bill
    split
    · exact drainBill_mono g p ((sub_le_self _ (h r)).trans (hl r))
    exact drainBill_nonneg ..
  have hh (r : Fin R) : |(a) r - (b) r|/2 ≤ drainBill g p x/2 := by
    refine div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨?_,?_⟩) (by norm_num)
    · exact (sub_le_self _ (bill_nonneg ..)).trans (bound _ hi r)
    exact (sub_le_self _ (bill_nonneg ..)).trans (bound _ ha r)
  rw [radius_eq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hh r)
    (scale_nonneg (R := R) p)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (drainBill_nonneg ..) (by norm_num))
  rw [div_mul_eq_mul_div,div_le_iff₀ (denom_pos R)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) (retentionShare_bounds p).1

end Price

section Network
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (j : ℕ)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn

omit [Fintype H] [TimingSupport pop] in
include hk in
private theorem proposal_le (old st : AlgState H R ℝ) (r : Fin R) :
    assocGet (timerProposal (cfg) (params) old st) r 0 ≤ kn.maxLat := by
  let stats := decisionStats (params) old st
  obtain ⟨_,i,hi,_⟩ := chooseBayesErm_total_le (cfg) (params) st.edges st.lastTarget stats
    (j₀ := 0) (Nat.zero_le _) c.sync.coe_nonneg
  have hb : chooseBayesErm (cfg) (params) st.edges st.lastTarget stats r ≤ kn.maxLat :=
    (hi r).1.le.trans (drain_grid_bounds (params) hk.maxLat_pos.le (hi r).2).2
  simp only [timerProposal,timerRows,chooseBayesErmList_eq,finRange_map_getD,assocGet_map_finRange]
  split
  · exact hb
  exact max_le hb (max_le hk.maxLat_pos.le (min_le_left ..))

def cap (kn : TightKnobs ℝ) : ℝ :=
  let p := tightParamsOfDeployment dep la c kn
  if allowDownwardJump (cfg) p then 0
  else retentionShare p * (drainBill (cfg) p kn.maxLat / 2)

omit [Fintype H] [TimingSupport pop] [DecidableEq H] in
theorem cap_nonneg (kn : TightKnobs ℝ) : 0 ≤ cap dep la c kn := by
  unfold cap
  dsimp only
  split
  · exact le_rfl
  exact mul_nonneg (retentionShare_bounds (tightParamsOfDeployment dep la c kn)).1
    (div_nonneg (drainBill_nonneg ..) (by norm_num))

/-- Evaluate the uncertainty only for a committed timer. -/
def radius (u : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j u then
    let v := retained dep la c (kn := kn) (view dep la c hk j u)
    timerCarryRadius (cfg) (params) v.1 v.2 (timerProposal (cfg) (params) v.1 v.2)
  else 0

/-- A price credit may be chosen separately for every speaker and
decision for analysis. It never enters the algorithm. -/
abbrev Demand (A : Type) (N : ℕ) := ℕ → UnifiedSpace A N → Fin N → ℝ

def forecast (d : Demand H R) (u : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j u then
    let v := retained dep la c (kn := kn) (view dep la c hk j u)
    repriced (cfg) (params) v.1 v.2 (timerProposal (cfg) (params) v.1 v.2) (d j u)
  else 0

theorem forecast_error (d : Demand H R) (u : UnifiedSpace H R) :
    |forecast dep la c hk j d u - readout dep la c hk j u| ≤ radius dep la c hk j u := by
  unfold forecast readout radius
  split
  · exact error ..
  rw [sub_zero,abs_zero]

theorem radius_bounds (u : UnifiedSpace H R) :
    radius dep la c hk j u ∈ Set.Icc (0:ℝ)
      (if active dep la c hk j u then cap dep la c kn else 0) := by
  unfold radius
  split
  next ha =>
    refine ⟨radius_nonneg ..,?_⟩
    unfold cap
    dsimp only
    split
    next hd =>
      rw [radius_eq]
      simp only [bill,drainEnabled,hd,Bool.true_or,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,sub_self,abs_zero,zero_div,sum_const_zero,mul_zero,le_refl]
    rw [retained_eq dep la c hk j ha]
    have h (r : Fin R) : 0 < R := Nat.zero_lt_of_lt r.isLt
    refine radius_le _ _ _ _ _ kn.maxLat ?_ ?_ (proposal_le dep la c hk _ _)
    · exact fun r => ((stored_levels dep la c hk (unifiedWorld dep u) (h r)
        (cut dep la c hk j u)).2 r).1
    exact fun r => ((stored_levels dep la c hk (unifiedWorld dep u) (h r)
      (cut dep la c hk j u + 1)).2 r).2
  exact ⟨le_rfl,le_rfl⟩

/-- No assumed rate of successes, arrivals or switches. The normalization
uses the number of actual commitments in the given horizon. -/
theorem radius_sum (B : ℕ) (α : ℝ≥0) (u : UnifiedSpace H R) :
    ∑ i ∈ range B, (exposure dep kn B α : ℝ) * radius dep la c hk i u ≤
      α * cap dep la c kn :=
  exposure_sum dep la c hk u B α (cap_nonneg ..) fun i =>
    (radius_bounds dep la c hk i u).2

open Unisono.Spec.Streaming.RunMeasurable

theorem radius_observable :
    Measurable[memory dep la c hk j] (radius dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let state := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] state := comap_measurable _
  exact Measurable.ite (active_observable dep la c hk j)
    ((measurable_timerCarryRadius (cfg) (params)).comp hm) measurable_const

/-- For the diagnostic that chooses by the sign of the price, an error
only hurts beyond the observed margin. The actual sender may keep the
command even if the proposal scores better. Its loss is priced below. -/
theorem selection (L : ℝ≥0) (n B : ℕ) (α : ℝ≥0) (d : Demand H R)
    (π τ : ℕ → Policy dep la c kn) :
    let f := fun i => difference dep la c L n (π i) (τ i)
    let z := fun i => unifiedMeasure[f i | memory dep la c hk i]
    let y := fun i => readout dep la c hk i
    ENNReal.ofReal (∑ i ∈ range B, (opportunity (z i) - ∫ u in prefer (y i), f i u ∂unifiedMeasure)) ≤
      ∫⁻ u, ENNReal.ofReal (∑ i ∈ range B, (|z i u -
        exposure dep kn B α * forecast dep la c hk i d u| +
          exposure dep kn B α * timerDecisionRounding (y i u)
            (radius dep la c hk i u))) ∂unifiedMeasure := by
  intro f z y
  rw [selection_cost dep la c hk L n B π τ]
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal (sum_le_sum fun i _ =>
    prediction_regret (z i) (y i) (exposure dep kn B α) u ?_)
  refine le_trans ?_ (forecast_error dep la c hk i d u)
  rw [abs_sub_comm]
  split
  · exact le_abs_self _
  exact neg_le_abs _

local notation "M" => (c.missed : ℝ) * dep.rate

/-- Upper endpoint of the proposed improvement, clipped at the miss
price for accounting. Excess beyond it stays in the posterior tail.
Unlike the sign diagnostic this charges a positive posted opportunity. -/
def estimate : Refill.Estimate dep la c hk where
  read i u := max 0 (min (M) (readout dep la c hk i u + radius dep la c hk i u))
  observable i := measurable_const.max (measurable_const.min
    ((readout_observable dep la c hk i).measurable.add (radius_observable dep la c hk i)))
  bounds i u := by
    refine ⟨le_max_left .., ?_⟩
    unfold readout radius
    split
    · exact max_le (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (min_le_left ..)
    rw [add_zero]
    exact max_le le_rfl (min_le_right ..)

local notation "Q" => estimate dep la c hk
local notation "Y" => readout dep la c hk j
local notation "E" => radius dep la c hk j

/-- The upper price of the alternative in the native timer trace. -/
theorem opportunity_eq (u : UnifiedSpace H R) : (Q).read j u =
    timerMargin (M) (-((Y) u + (E) u)) := by
  change max 0 (min (M) ((Y) u + (E) u)) = max 0 (min (M) (- -((Y) u + (E) u)))
  rw [neg_neg]

/-- Exact split of the price entering the between-handover bound.
The sign rule would have paid the first term alone. Charge any gain
missed by issuing a different command before applying the stream cap. -/
theorem estimate_split (u : UnifiedSpace H R) :
    (Q).read j u = min (M) (timerDecisionRounding ((Y) u) ((E) u) +
      max 0 ((Y) u + min ((Y) u) ((E) u))) := by
  rw [← (binary ((Y) u) ((E) u)).2]
  change max 0 (min (M) ((Y) u + (E) u)) = _
  rw [max_min_distrib_left, max_eq_right (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)]

theorem estimate_covers (d : Demand H R) (u : UnifiedSpace H R) :
    max 0 (min (M) (forecast dep la c hk j d u)) ≤ (Q).read j u :=
  max_le_max le_rfl (min_le_min le_rfl (sub_le_iff_le_add'.mp
    (abs_le.mp (forecast_error dep la c hk j d u)).2))

/-- Extra cost for uncertainty. A favorable margin can cover the
entire charge. Even with an unbounded price for draining, the charged
increment cannot exceed one stream of misses. -/
def uncertainty (u : UnifiedSpace H R) : ℝ :=
  (Q).read j u - max 0 (min (M) ((Y) u))

theorem uncertainty_bounds (u : UnifiedSpace H R) :
    uncertainty dep la c hk j u ∈ Set.Icc 0
      (if active dep la c hk j u then min (M) (cap dep la c kn) else 0) := by
  have h := radius_bounds dep la c hk j u
  have ht := (Q).bounds j u
  have he : uncertainty dep la c hk j u ≤ (E) u := by
    unfold uncertainty
    rw [sub_le_iff_le_add']
    refine max_le (add_nonneg (le_max_left ..) h.1) ?_
    rw [← sub_le_iff_le_add]
    exact le_max_of_le_right (le_min
      ((sub_le_self _ h.1).trans (min_le_left ..))
      (sub_le_iff_le_add.mpr (min_le_right ..)))
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl (le_add_of_nonneg_right h.1))),?_⟩
  by_cases ha : active dep la c hk j u <;> simp only [ha,↓reduceIte] at h ht ⊢
  · exact le_min ((sub_le_self _ (le_max_left ..)).trans ht.2) (he.trans h.2)
  exact he.trans h.2

open Refill (posteriorTail predicted remaining scaled)

section Prediction
variable (L : ℝ≥0) (n : ℕ) (e : ℝ≥0)

local notation "post" => scaled dep la c hk (Q) j e

private theorem post_mem : MemLp (post) 2 unifiedMeasure := by
  have hm := (Refill.scaled_integrable dep la c hk (Q) j e).aestronglyMeasurable
  refine MemLp.of_bound hm (e * (M)) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (Refill.scaled_nonneg dep la c hk (Q) j e u)]
  refine mul_le_mul_of_nonneg_left (((Q).bounds j u).2.trans ?_) e.coe_nonneg
  split
  · exact le_rfl
  exact mul_nonneg c.missed.coe_nonneg dep.rate_pos.le

/-- Measure the unexplained part of this exact between-handover
comparison. The error on paired replays includes both new information
after the decision and the information discarded by the sender state.
Only the remaining squared error can enter the RMS bound on the
posterior shortfall. Keep the credit for harmful switches. -/
theorem bayes_error (π τ : Policy dep la c kn) :
    let d := difference dep la c L n π τ
    let z := unifiedMeasure[d | history dep la c hk j]
    let r := unifiedMeasure[d | memory dep la c hk j]
    mse d (post) = mse d z + mse z r + mse r (post) ∧
      Refill.shortfall dep la c hk (Q) j L n e π τ ≤
        ENNReal.ofReal (Real.sqrt (mse r (post)) - opportunity (-r)) := by
  intro d z r
  have hm := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hp := post_mem dep la c hk j e
  have hd : MemLp d 2 unifiedMeasure := difference_memLp dep la c L n π τ
  have hr : MemLp r 2 unifiedMeasure := hd.condExp (by norm_num)
  constructor
  · have ho : Measurable[memory dep la c hk j] (post) :=
      measurable_const.mul ((Q).observable j)
    exact (projection_mse hm hd ho.stronglyMeasurable hp).trans
      (congrArg (· + mse r (post)) (posterior_error dep la c hk j L n π τ))
  refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ le_rfl)
  have h := mean_le_rms (fun u => |r u - (post) u|) (hr.sub hp).abs
  simp only [sq_abs] at h
  have hi := (hr.sub hp).integrable (by norm_num)
  exact (integral_mono (opportunity_integrable hi) hi.abs fun _ =>
    max_le (abs_nonneg _) (le_abs_self _)).trans h

end Prediction

theorem between_le_retention (L : ℝ≥0) (n : ℕ) (e : ℝ≥0) :
    let D := fun i => receiverDebit dep la c L n i (live dep la c hk)
    betweenLoss dep la c L n hk j ≤
      parts dep la c hk j L n (posteriorTail dep la c hk (Q) j L n e) +
      predicted dep la c hk (Q) j e + (D (j+1) - D j) :=
  (betweenLoss_le_receiver dep la c L n hk j).trans
    (add_le_add (Refill.parts_bounds dep la c hk (Q) j L n e).2 le_rfl)

/-- Payment beyond the nominal opportunity. The local cap is applied
before summing and no independence of timers is required. -/
theorem uncertainty_sum (B : ℕ) (α : ℝ≥0) (u : UnifiedSpace H R) :
    ∑ i ∈ range B, (exposure dep kn B α : ℝ) * uncertainty dep la c hk i u ≤
      α * min (M) (cap dep la c kn) :=
  exposure_sum dep la c hk u B α (le_min (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (cap_nonneg ..)) fun i => (uncertainty_bounds dep la c hk i u).2

/-- Nominal positive opportunity, even when the sender did not follow
the sign of the price. The posterior tail still uses the upper endpoint. -/
def nominal (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (∑ i ∈ range B, (exposure dep kn B α : ℝ) *
    max 0 (min (M) (readout dep la c hk i u))) ∂unifiedMeasure

theorem budget (B : ℕ) (α : ℝ≥0) :
    ∑ i ∈ range B, predicted dep la c hk (Q) i (exposure dep kn B α) ≤
      nominal dep la c hk B α + ENNReal.ofReal (α * min (M) (cap dep la c kn)) := by
  let e := exposure dep kn B α
  let fee := (α : ℝ) * min (M) (cap dep la c kn)
  let f := fun u => ENNReal.ofReal (∑ i ∈ range B, (e : ℝ) *
    max 0 (min (M) (readout dep la c hk i u)))
  have hi := integrable_finsetSum (range B)
    (fun i _ => Refill.scaled_integrable dep la c hk (Q) i e)
  rw [Refill.predicted_eq,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u =>
    sum_nonneg fun i _ => Refill.scaled_nonneg dep la c hk (Q) i e u)]
  refine le_trans (b := ∫⁻ u, f u + ENNReal.ofReal fee ∂unifiedMeasure) ?_ ?_
  · refine lintegral_mono fun u => le_trans ?_ ENNReal.ofReal_add_le
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sub_le_iff_le_add',← sum_sub_distrib]
    simp only [scaled,← mul_sub]
    exact uncertainty_sum dep la c hk B α u
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  exact le_rfl

/-- Only the possible price error from common future demand is taken
outside both limits. The signed conditional continuation error, including
all five objectives and any discrepancy in the drain model, stays inside. -/
theorem excess_le_retention {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : UnifiedCompared dep la c kn.speedBound Msg τ) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun n => remaining dep la c hk (Q) l n α +
        nominal dep la c hk (handoversThrough (cfg) n) α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop + ENNReal.ofReal (α * min (M) (cap dep la c kn)) := by
  refine Refill.excess_transfer dep la c hk hτ (fun l n => remaining dep la c hk (Q) l n α +
    nominal dep la c hk (handoversThrough (cfg) n) α) _ ?_
  intro l n
  rw [add_assoc]
  exact (Refill.residual_bounds dep la c hk (Q) l n α).2.trans
    (add_le_add le_rfl (budget dep la c hk _ α))

end Network
end Unisono.Solutions.Tight.Bellman.Timer.Retention
