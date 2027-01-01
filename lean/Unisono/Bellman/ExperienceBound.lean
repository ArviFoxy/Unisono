-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Experience
public import Unisono.Bellman.Review

/-!
# Price a sender timer using independent training worlds

Keep the reference continuations separate from the two optimizations in
the actual timer menu. The estimator pays for lost information, pooling
across timers and sampling. The price of changing the continuations,
including the part beyond the training cap, remains explicit.
Compare the result with the price of changing one command at the best
time in the same replay, including the transfer for that comparison.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Timer.Learning

open MeasureTheory Filter Finset Selection Experience
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

set_option linter.concreteInstances false

/-- Hindsight value of one change among the next count handovers.
Only replay prices enter this calculation. The live node never reads it. -/
def peakFrom (x : ℕ → ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => waitValue (x j) (peakFrom x (j+1) m)

theorem peakFrom_mem (x : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m) (hx : ∀ i, x i ≤ m)
    (j len : ℕ) : peakFrom x j len ∈ Set.Icc 0 m := by
  induction len generalizing j with
  | zero => exact ⟨le_rfl,hm⟩
  | succ len ih =>
    rw [peakFrom]
    change max (max 0 (x j)) (peakFrom x (j+1) len) ∈ Set.Icc 0 m
    exact ⟨le_max_of_le_left (le_max_left ..),max_le (max_le hm (hx j)) (ih (j+1)).2⟩

private theorem measurable_peakFrom {Ω : Type} [MeasurableSpace Ω] {x : ℕ → Ω → ℝ}
    (hx : ∀ i, Measurable (x i)) (j len : ℕ) :
    Measurable fun p => peakFrom (fun i => x i p) j len := by
  induction len generalizing j with
  | zero => exact measurable_const
  | succ len ih =>
    simp only [peakFrom]
    exact (measurable_const.max (hx j)).max (ih (j+1))

/-- Waiting removes at most the positive part. In particular a
negative mark is kept and zero marks cannot become informative. -/
theorem incremental_spec (x later : ℝ) :
    incremental x later ≤ x ∧ |incremental x later| ≤ |x| ∧
    x - incremental x later = max 0 x - max 0 (incremental x later) := by
  let z := min (max 0 x) (max 0 later)
  have hn : 0 ≤ z := le_min (le_max_left ..) (le_max_left ..)
  change x - z ≤ x ∧ |x - z| ≤ |x| ∧ x - (x-z) = max 0 x - max 0 (x-z)
  have hl := sub_le_self x hn
  refine ⟨hl,?_⟩
  rcases le_total x 0 with h|h
  · have he : z = 0 := le_antisymm ((min_le_left ..).trans (max_eq_left h).le) hn
    rw [he,sub_zero,sub_self,sub_self]
    exact ⟨le_rfl,rfl⟩
  have hz : z ≤ x := (min_le_left ..).trans (max_eq_right h).le
  rw [abs_of_nonneg (sub_nonneg.mpr hz),abs_of_nonneg h,max_eq_right h,
    max_eq_right (sub_nonneg.mpr hz)]
  exact ⟨hl,rfl⟩

/-- The positive part of each new mark is the increment of the
suffix maximum. A tie leaves the credit at the last such decision. -/
theorem incremental_pos (x later : ℝ) (hl : 0 ≤ later) :
    max 0 (incremental x later) = waitValue x later - later := by
  change max 0 (x - min (max 0 x) (max 0 later)) = max (max 0 x) later - later
  rw [max_eq_right hl]
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,min_eq_left hl,sub_zero,max_eq_left h,max_eq_right hl,sub_self]
  rw [max_eq_right h]
  rcases le_total x later with hxl|hxl
  · rw [min_eq_left hxl,sub_self,max_self,max_eq_right hxl,sub_self]
  rw [min_eq_right hxl,max_eq_left hxl,max_eq_right (sub_nonneg.mpr hxl)]

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  [Fintype H]

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "M" => (c.missed : ℝ) * dep.rate

section Sender
variable (j : ℕ)

/-- The two sign tests are evaluated before the label is available. -/
def key (p : UnifiedSpace H R) : Cell :=
  let flow := if active dep la c hk j p then (Review.reviewAt dep la c hk j p).flow else 0
  cell flow (Review.score dep la c hk j p)

omit [Fintype H] [DecidableEq H] pop in
private theorem sign_measurable {u : MeasurableSpace (UnifiedSpace H R)}
    {f : UnifiedSpace H R → ℝ} (hf : Measurable[u] f) :
    Measurable[u] fun p => decide (0 < f p) := by
  rw [show (fun p => decide (0 < f p)) = fun p => if 0 < f p then true else false by
    funext p; by_cases h : 0 < f p <;> simp [h]]
  exact Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

theorem key_observable : Measurable[memory dep la c hk j] (key dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let st := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] st := comap_measurable _
  have hf : Measurable[memory dep la c hk j] (fun p =>
      if active dep la c hk j p then (Review.reviewAt dep la c hk j p).flow else 0) :=
    Measurable.ite (active_observable dep la c hk j)
    ((measurable_bufferReview_prices (cfg) (params)).2.comp hm) (measurable_const (a := (0 : ℝ)))
  exact (sign_measurable hf).prodMk (sign_measurable (Review.score_observable dep la c hk j))

/-- A fitted table on a new world is still a function of the sender's retained state. -/
theorem choose_observable (t : Table ℝ) :
    MeasurableSet[memory dep la c hk j] {p | t.choose (key dep la c hk j p)} :=
  (measurableSet_singleton true).preimage ((measurable_of_countable t.choose).comp
    (key_observable dep la c hk j))

/-- Replay all epochs, or the numbered commitment requested in
`--price-epoch`. The reference consists of two admitted policies per
handover, with no assumption that either optimizes the continuation. -/
structure Replay (kn : TightKnobs ℝ) where
  issued : ℕ → Policy dep la c kn
  proposed : ℕ → Policy dep la c kn
  epoch : Option ℕ
  /-- Optional subset of timer numbers, such as the inclusive native range. -/
  selected : ℕ → Bool := fun _ => true
  /-- Reprice signed marks by the option to intervene later. -/
  waiting : Bool := false

def Replay.priced (ref : Replay dep la c kn) (waiting : Bool) : Replay dep la c kn :=
  {ref with waiting}

def number (p : UnifiedSpace H R) : ℕ :=
  (retained dep la c (kn := kn) (view dep la c hk j p)).2.epochId

theorem number_observable : Measurable[memory dep la c hk j] (number dep la c hk j) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let st := retained dep la c (kn := kn) ∘ view dep la c hk j
  have hm : Measurable[memory dep la c hk j] st := comap_measurable _
  exact measurable_epochId.comp hm.snd

theorem number_eq {p : UnifiedSpace H R} (ha : active dep la c hk j p) :
    number dep la c hk j p =
      (senderAt dep la c kn (unifiedWorld dep p) (cut dep la c hk j p + 1)).epochId := by
  rw [number,retained_eq dep la c hk j ha]

variable (L : ℝ≥0) (n : ℕ) (e : ℝ≥0) (ref : Replay dep la c kn)

/-- Use the signed difference of all five prices. Unrequested epochs
give zero on the same world and remain fully charged to transfer. -/
def rawLabel (p : UnifiedSpace H R) : ℝ :=
  if active dep la c hk j p then
    if (ref.epoch = none ∨ ref.epoch = some (number dep la c hk j p)) ∧
        ref.selected (number dep la c hk j p) then
      mark e (M) (difference dep la c L n (ref.issued j) (ref.proposed j) p)
    else 0
  else 0

theorem rawLabel_bound (p : UnifiedSpace H R) :
    |rawLabel dep la c hk j L n e ref p| ≤
      if active dep la c hk j p then (e : ℝ) * (M) else 0 := by
  have hn := mul_nonneg e.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  unfold rawLabel
  split
  · split
    · exact abs_le.mpr ⟨le_max_left .., max_le ((neg_nonpos.mpr hn).trans hn) (min_le_left ..)⟩
    exact abs_zero.le.trans hn
  exact abs_zero.le

theorem rawLabel_measurable : Measurable (rawLabel dep la c hk j L n e ref) := by
  have hd := (measurable_clipped dep la c _ L n (ref.issued j).property).ennreal_toReal.sub
    (measurable_clipped dep la c _ L n (ref.proposed j).property).ennreal_toReal
  have hu := (memory_le dep la c hk j).trans (history_le dep la c hk j)
  have hb := (Set.to_countable {k : ℕ |
    (ref.epoch = none ∨ ref.epoch = some k) ∧ ref.selected k}).measurableSet
  exact Measurable.ite (hu _ (active_observable dep la c hk j))
    (Measurable.ite (hu _ (hb.preimage (number_observable dep la c hk j)))
      (measurable_const.max (measurable_const.min hd)) measurable_const) measurable_const

/-- Price either the separate replay or only the advantage that
remains after all later single changes on the same world. -/
def label (p : UnifiedSpace H R) : ℝ :=
  let x := fun i => rawLabel dep la c hk i L n e ref p
  if ref.waiting then
    incremental (x j) (peakFrom x (j+1) (handoversThrough (cfg) n - (j+1)))
  else x j

private theorem label_abs (p : UnifiedSpace H R) :
    |label dep la c hk j L n e ref p| ≤ |rawLabel dep la c hk j L n e ref p| := by
  unfold label
  dsimp only
  split
  · exact (incremental_spec ..).2.1
  exact le_rfl

theorem label_bound (p : UnifiedSpace H R) :
    |label dep la c hk j L n e ref p| ≤
      if active dep la c hk j p then (e : ℝ) * (M) else 0 :=
  (label_abs dep la c hk j L n e ref p).trans (rawLabel_bound dep la c hk j L n e ref p)

theorem label_measurable : Measurable (label dep la c hk j L n e ref) := by
  have hx (i) := rawLabel_measurable dep la c hk i L n e ref
  have hs := measurable_peakFrom hx (j+1) (handoversThrough (cfg) n - (j+1))
  unfold label
  dsimp only
  split
  · exact (hx j).sub ((measurable_const.max (hx j)).min (measurable_const.max hs))
  exact hx j

theorem label_mem : MemLp (label dep la c hk j L n e ref) 2 unifiedMeasure := by
  have hm := label_measurable dep la c hk j L n e ref
  refine MemLp.of_bound hm.aestronglyMeasurable (e * (M)) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (label_bound dep la c hk j L n e ref p).trans ?_
  split
  · exact le_rfl
  exact mul_nonneg e.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)

end Sender

/-- A single epoch consumes at most one round's exposure, even when
there are many handovers in the window. -/
def budget (kn : TightKnobs ℝ) (n : ℕ) (α : ℝ≥0) (wanted : Option ℕ) : ℝ≥0 :=
  match wanted with
  | none => α
  | some _ => min α (exposure dep kn (handoversThrough (cfg) n) α)

section Training
variable (L : ℝ≥0) (n : ℕ) (α : ℝ≥0) (ref : Replay dep la c kn)
local notation "B" => handoversThrough (cfg) n
local notation "e" => exposure dep kn (B) α
local notation "E" => budget dep kn n α ref.epoch
local notation "Y" => fun j => label dep la c hk j L n (e) ref

def mass (k : Cell) (p : UnifiedSpace H R) : ℝ :=
  ∑ j ∈ range (B), if key dep la c hk j p = k then (Y) j p else 0

local notation "D" => mass dep la c hk L n α ref

private theorem label_unique {k : ℕ} (he : ref.epoch = some k) (p : UnifiedSpace H R)
    {i j : ℕ} (hi : (Y) i p ≠ 0) (hj : (Y) j p ≠ 0) : i = j := by
  have heq (b : ℕ) (hb : (Y) b p ≠ 0) :
      active dep la c hk b p ∧ number dep la c hk b p = k := by
    have hne : rawLabel dep la c hk b L n (e) ref p ≠ 0 := by
      intro hz
      have h := label_abs dep la c hk b L n (e) ref p
      rw [hz,abs_zero] at h
      exact hb (abs_nonpos_iff.mp h)
    simp only [rawLabel,he,Option.some.injEq,reduceCtorEq,false_or] at hne
    split at hne
    · next ha =>
      split at hne
      · next h => exact ⟨ha,h.1.symm⟩
      exact False.elim (hne rfl)
    exact False.elim (hne rfl)
  obtain ⟨ha,hx⟩ := heq i hi
  obtain ⟨hb,hy⟩ := heq j hj
  rw [number_eq dep la c hk i ha] at hx
  rw [number_eq dep la c hk j hb] at hy
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((epochId_strict dep la c hk p h hb).ne (hx.trans hy.symm))
  · exact h
  exact False.elim ((epochId_strict dep la c hk p h ha).ne (hy.trans hx.symm))

theorem total_bound (p : UnifiedSpace H R) : ∑ j ∈ range (B), |(Y) j p| ≤ (E) * (M) := by
  have hm := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have ht := exposed_sum dep la c hk p (B) α hm
    (err := fun j => |(Y) j p|) (fun j => label_bound dep la c hk j L n (e) ref p)
  unfold budget
  cases he : ref.epoch with
  | none => exact ht
  | some k =>
    rw [NNReal.coe_min, min_mul_of_nonneg _ _ hm]
    refine le_min ht ?_
    by_cases hx : ∃ j ∈ range (B), (Y) j p ≠ 0
    · obtain ⟨j,hj,h⟩ := hx
      rw [sum_eq_single_of_mem j hj]
      · refine (label_bound dep la c hk j L n (e) ref p).trans ?_
        split
        · exact le_rfl
        exact mul_nonneg (e).coe_nonneg hm
      intro i _ hne
      rw [show (Y) i p = 0 from Classical.byContradiction fun hi =>
        hne (label_unique dep la c hk L n α ref he p hi h), abs_zero]
    push Not at hx
    rw [sum_eq_zero fun j hj => abs_eq_zero.mpr (hx j hj)]
    exact mul_nonneg (e).coe_nonneg hm

/-- The pathwise exposure budget applies once for the whole table, not
once per cell. No independence among timers is needed. -/
theorem mass_bound (p : UnifiedSpace H R) : ∑ k, |(D) k p| ≤ (E) * (M) := by
  unfold mass
  refine (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simp only [abs_ite, abs_zero, sum_ite_eq, mem_univ, ite_true]
  exact total_bound dep la c hk L n α ref p

theorem mass_mem (k : Cell) : MemLp ((D) k) 2 unifiedMeasure := by
  unfold mass
  refine memLp_finsetSum _ fun j _ => ?_
  have ha := ((memory_le dep la c hk j).trans (history_le dep la c hk j)) _
    ((measurableSet_singleton k).preimage (key_observable dep la c hk j))
  have he : (fun p => if key dep la c hk j p = k then (Y) j p else 0) =
      (key dep la c hk j ⁻¹' {k}).indicator ((Y) j) := by
    funext p
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  rw [he]
  exact (label_mem dep la c hk j L n (e) ref).indicator ha.nullMeasurableSet

/-- Stream all the draws through the four registers of the executable. -/
def table {N : ℕ} (w : Fin N → UnifiedSpace H R) : Table ℝ :=
  fit (List.ofFn fun i : Fin N => List.ofFn fun j : Fin (B) =>
    (key dep la c hk j (w i), (Y) j (w i))).flatten

theorem table_read {N : ℕ} (w : Fin N → UnifiedSpace H R) (k : Cell) :
    (table dep la c hk L n α ref w).read k = total ((D) k) N w := by
  simp only [table,fit_read,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn,
    Function.comp_def,total,mass,sum_range]

theorem sampling_uniform (N : ℕ) (hN : 0 < N) :
    sampling unifiedMeasure N (D) ≤ Real.sqrt (Fintype.card Cell * (((E) * (M)) ^ 2 / N)) / 2 :=
  sampling_bound unifiedMeasure N (D) (mass_mem dep la c hk L n α ref) hN
    (mass_bound dep la c hk L n α ref)

local notation "μ" => (unifiedMeasure (H := H) (R := R))
local notation "mean" => fun k => ∫ p, (D) k p ∂(μ)
local notation "signal" => fun j => (μ)[(Y) j | history dep la c hk j]

/-- Sum of Bayes gains with the sender's entire local history and a
separate decision rule at each handover. -/
def historyValue : ℝ := ∑ j ∈ range (B), opportunity ((signal) j)

/-- Exactly the wrong decisions introduced by retaining only the signs
and pooling observations across handovers. -/
def compression : ℝ :=
  ∑ j ∈ range (B), ∫ p, wrongSign ((signal) j) ((mean) ∘ key dep la c hk j) p ∂(μ)

private theorem score_measurable (s : Cell → ℝ) (j : ℕ) :
    StronglyMeasurable[history dep la c hk j] (s ∘ key dep la c hk j) :=
  ((measurable_of_countable s).comp
    ((key_observable dep la c hk j).mono (memory_le dep la c hk j) le_rfl)).stronglyMeasurable

/-- Switching on a table's signs has the same expected value as
adding the signed masses of its selected cells. No conditioning on
visiting a cell, and no divisions by rare-event probabilities. -/
theorem table_value (s : Cell → ℝ) :
    (∑ j ∈ range (B), ∫ p in prefer (s ∘ key dep la c hk j), (Y) j p ∂(μ)) =
      ∑ k, selected (s k) ((mean) k) := by
  let f := fun j => (prefer (s ∘ key dep la c hk j)).indicator ((Y) j)
  let g := fun k p => if 0 < s k then (D) k p else 0
  have ha (j) := (history_le dep la c hk j) _
    (prefer_measurable (score_measurable dep la c hk s j))
  have hf (j) : Integrable (f j) (μ) :=
    ((label_mem dep la c hk j L n (e) ref).integrable (by norm_num)).indicator (ha j)
  have hg (k) : Integrable (g k) (μ) := by
    unfold g
    by_cases h : 0 < s k
    · simp only [h,ite_true]
      exact (mass_mem dep la c hk L n α ref k).integrable (by norm_num)
    simp only [h,ite_false]
    exact integrable_const _
  have he (k) : selected (s k) ((mean) k) = ∫ p, g k p ∂(μ) := by
    change (if decide (0 < s k) then (mean) k else 0) = _
    by_cases h : 0 < s k <;> simp [h,g]
  have hset (j) : (∫ p in prefer (s ∘ key dep la c hk j), (Y) j p ∂(μ)) = ∫ p, f j p ∂(μ) :=
    (integral_indicator (ha j)).symm
  simp_rw [hset,he]
  rw [← integral_finsetSum _ (fun j _ => hf j), ← integral_finsetSum _ (fun k _ => hg k)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hd (k) : g k p = ∑ j ∈ range (B), if 0 < s k then
      (if key dep la c hk j p = k then (Y) j p else 0) else 0 := by
    by_cases h : 0 < s k <;> simp [g,mass,h]
  simp_rw [hd]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (key dep la c hk j p)]
  · simp only [f,Set.indicator,prefer,Set.mem_ofPred_eq,Function.comp_apply,ite_true]
  · intro k _ h
    simp [Ne.symm h]
  exact fun hn => False.elim (hn (mem_univ _))

/-- Population Bayes decision on this table. -/
theorem table_best (s : Cell → ℝ) :
    (∑ j ∈ range (B), ∫ p in prefer (s ∘ key dep la c hk j), (Y) j p ∂(μ)) ≤
      Experience.value (μ) (D) := by
  rw [table_value dep la c hk L n α ref s]
  exact sum_le_sum fun k _ => sub_nonneg.mp (sign_regret _ _).1

theorem compression_eq :
    historyValue dep la c hk L n α ref - Experience.value (μ) (D) =
      compression dep la c hk L n α ref := by
  have he : (∑ j ∈ range (B), ∫ p in prefer ((mean) ∘ key dep la c hk j), (Y) j p ∂(μ)) =
      Experience.value (μ) (D) := by
    rw [table_value dep la c hk L n α ref (mean)]
    refine sum_congr rfl fun k _ => ?_
    have h := sign_regret ((mean) k) ((mean) k)
    rw [sub_self,abs_zero] at h
    exact (sub_eq_zero.mp (le_antisymm h.2 h.1)).symm
  rw [← he,historyValue,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => selection_error (history_le dep la c hk j)
    ((label_mem dep la c hk j L n (e) ref).integrable (by norm_num))
    (score_measurable dep la c hk (mean) j)

theorem trained_eq (N : ℕ) :
    trained (μ) N (D) = ∑ k, ∫ w, (if (table dep la c hk L n α ref w).choose k then
      (mean) k else 0) ∂draws (μ) N := by
  simp only [trained,Experience.earned,Table.choose,table_read,Experience.selected]

theorem history_bound (N : ℕ) (hN : 0 < N) :
    let h := historyValue dep la c hk L n α ref
    let r := compression dep la c hk L n α ref + trained (μ) N (D)
    h ∈ Set.Icc r (r + sampling (μ) N (D)) := by
  have ht := table_bound (μ) N (D) (mass_mem dep la c hk L n α ref) hN
  rw [← compression_eq]
  exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

/-- Total favorable price with hindsight. A missing timer contributes
zero. Wins are counted before averaging, unlike the fitted table. -/
def favorable (p : UnifiedSpace H R) : ℝ := ∑ j ∈ range (B), max 0 ((Y) j p)

local notation "win" => favorable dep la c hk L n α ref

theorem favorable_mem (p : UnifiedSpace H R) : (win) p ∈ Set.Icc (0 : ℝ) ((E) * (M)) := by
  refine ⟨sum_nonneg fun _ _ => le_max_left .., ?_⟩
  exact (sum_le_sum fun _ _ => max_le (abs_nonneg _) (le_abs_self _)).trans
    (total_bound dep la c hk L n α ref p)

theorem favorable_measurable : Measurable (win) := by
  unfold favorable
  exact measurable_fun_sum _ fun j _ => measurable_const.max
    (label_measurable dep la c hk j L n (e) ref)

private theorem favorable_integrable : Integrable (win) (μ) :=
  integrable_finsetSum _ fun j _ =>
    opportunity_integrable ((label_mem dep la c hk j L n (e) ref).integrable (by norm_num))

/-- Waiting leaves the best positive *single* replay on each world.
It does not make this hindsight choice available to the controller. -/
theorem favorable_wait (p : UnifiedSpace H R) :
    favorable dep la c hk L n α {ref with waiting := true} p =
      peakFrom (fun i => rawLabel dep la c hk i L n (e) ref p) 0 (B) := by
  let x := fun i => rawLabel dep la c hk i L n (e) ref p
  let m := ((e) : ℝ) * (M)
  have hm : 0 ≤ m := mul_nonneg (e).coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  have hx (i) : x i ≤ m := by
    refine (le_abs_self _).trans ((rawLabel_bound dep la c hk i L n (e) ref p).trans ?_)
    split
    · exact le_rfl
    exact hm
  let v := fun i => peakFrom x i ((B)-i)
  have h (i : ℕ) (hi : i ∈ range (B)) :
      max 0 (incremental (x i) (v (i+1))) = v i - v (i+1) := by
    rw [incremental_pos _ _ (peakFrom_mem x hm hx (i+1) _).1]
    have hb := mem_range.mp hi
    have hv : v i = waitValue (x i) (v (i+1)) := by
      unfold v
      rw [show (B)-i = ((B)-(i+1))+1 by omega, peakFrom]
    rw [hv]
  change (∑ i ∈ range (B), max 0 (incremental (x i) (v (i+1)))) = peakFrom x 0 (B)
  rw [sum_congr rfl h,sum_range_sub']
  unfold v
  rw [Nat.sub_zero,Nat.sub_self,peakFrom,sub_zero]

/-- The full-prior positive price is at most one exposure, even when
every epoch on every path receives a different proposal. -/
theorem favorable_wait_le :
    (∫ p, favorable dep la c hk L n α {ref with waiting := true} p ∂(μ)) ≤ (e) * (M) := by
  have hm := mul_nonneg (e).coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  refine (integral_mono (favorable_integrable dep la c hk L n α {ref with waiting := true})
    (integrable_const (((e) : ℝ) * (M))) (fun p => ?_)).trans ?_
  · rw [favorable_wait]
    refine (peakFrom_mem _ hm (fun i => ?_) _ _).2
    refine (le_abs_self _).trans ((rawLabel_bound dep la c hk i L n (e) ref p).trans ?_)
    split
    · exact le_rfl
    exact hm
  rw [integral_const,probReal_univ,one_smul]

theorem history_le_favorable :
    historyValue dep la c hk L n α ref ≤ ∫ p, (win) p ∂(μ) := by
  have hi (j) := (label_mem dep la c hk j L n (e) ref).integrable (by norm_num)
  unfold favorable
  rw [integral_finsetSum _ (fun j _ => opportunity_integrable (hi j))]
  exact sum_le_sum fun j _ => opportunity_le (history_le dep la c hk j) (hi j)

theorem favorable_ceiling : (∫ p, (win) p ∂(μ)) ≤ (E) * (M) := by
  refine (integral_mono (favorable_integrable dep la c hk L n α ref)
    (integrable_const (((E) : ℝ) * (M))) (fun p =>
      (favorable_mem dep la c hk L n α ref p).2)).trans ?_
  rw [integral_const,probReal_univ,one_smul]

theorem history_uniform :
    historyValue dep la c hk L n α ref ∈ Set.Icc (0 : ℝ) ((E) * (M)) :=
  ⟨sum_nonneg fun _ _ => integral_nonneg fun _ => le_max_left ..,
    (history_le_favorable dep la c hk L n α ref).trans
      (favorable_ceiling dep la c hk L n α ref)⟩

/-- Hindsight collects a positive price only on worlds where some
reference timer has a positive mark. This bound also covers pooling. -/
theorem history_le_frequency :
    let S := {p | (win) p = 0}
    historyValue dep la c hk L n α ref ≤ (1 - (μ).real S) * ((E) * (M)) := by
  intro S
  have hs : MeasurableSet S := (measurableSet_singleton (0 : ℝ)).preimage
    (favorable_measurable dep la c hk L n α ref)
  have hl : (win) ≤ Sᶜ.indicator (fun _ => ((E) : ℝ) * (M)) := by
    intro p
    by_cases h : p ∈ S
    · rw [Set.indicator_of_notMem (show p ∉ Sᶜ from fun hn => hn h)]
      exact le_of_eq h
    rw [Set.indicator_of_mem (show p ∈ Sᶜ from h)]
    exact (favorable_mem dep la c hk L n α ref p).2
  refine (history_le_favorable dep la c hk L n α ref).trans ?_
  refine (integral_mono (favorable_integrable dep la c hk L n α ref)
    ((integrable_const _).indicator hs.compl) hl).trans ?_
  rw [integral_indicator hs.compl,setIntegral_const,measureReal_compl hs,probReal_univ,
    smul_eq_mul]

end Training

section Transfer
variable (j : ℕ) (L : ℝ≥0) (n : ℕ) (e : ℝ≥0) (ref : Replay dep la c kn)

local notation "Y" => label dep la c hk j L n e ref
local notation "I" => history dep la c hk j
local notation "Hval" => opportunity (unifiedMeasure[(Y) | (I)])

/-- Transfer to another pair only where that pair's posterior favors
the alternative. Discard a negative net credit. In particular, the
remainder cannot exceed the original price difference. -/
def mismatch (a b : Policy dep la c kn) : ℝ≥0∞ :=
  let d := difference dep la c L n a b
  let A := prefer (unifiedMeasure[d | (I)])
  let x := ∫ p, d p ∂unifiedMeasure
  ENNReal.ofReal (min x (x - ∫ p in A, (Y) p ∂unifiedMeasure))

theorem mismatch_bounds (a b : Policy dep la c kn) :
    let m := mismatch dep la c hk j L n e ref a b
    price dep la c L n a.val - price dep la c L n b.val ∈
      Set.Icc m (m + ENNReal.ofReal (Hval)) := by
  let d := difference dep la c L n a b
  let A := prefer (unifiedMeasure[d | (I)])
  have hm : MeasurableSet[(I)] A := prefer_measurable stronglyMeasurable_condExp
  have hy := (label_mem dep la c hk j L n e ref).integrable (by norm_num)
  have h := (best_selection (history_le dep la c hk j) hy).2 A hm
  have hn : 0 ≤ (Hval) := integral_nonneg fun _ => le_max_left ..
  rw [price_sub]
  dsimp only [mismatch]
  refine ⟨ENNReal.ofReal_le_ofReal (min_le_left ..), ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← min_add_add_right]
  exact le_min (le_add_of_nonneg_right hn) (by linarith only [h])

/-- The remaining charge is at most the best history-based gain from
the difference *between* continuations. In particular, if their signed
gains agree with the reference mark, there is no transfer charge. -/
theorem mismatch_le (a b : Policy dep la c kn) :
    let d := difference dep la c L n a b
    mismatch dep la c hk j L n e ref a b ≤
      ENNReal.ofReal (opportunity (unifiedMeasure[d - (Y) | (I)])) := by
  intro d
  let A := prefer (unifiedMeasure[d | (I)])
  have hm : MeasurableSet[(I)] A := prefer_measurable stronglyMeasurable_condExp
  have hu := history_le dep la c hk j
  have hd : Integrable d unifiedMeasure := (difference_memLp dep la c L n a b).integrable (by norm_num)
  have hy := (label_mem dep la c hk j L n e ref).integrable (by norm_num)
  have h := best_selection hu hd
  have hf : (∫ p, d p ∂unifiedMeasure) ≤ ∫ p in A, d p ∂unifiedMeasure := by
    rw [show (∫ p in A, d p ∂unifiedMeasure) = _ from h.1]
    simpa only [setIntegral_univ] using h.2 Set.univ MeasurableSet.univ
  refine ENNReal.ofReal_le_ofReal ((min_le_right ..).trans ?_)
  refine (sub_le_sub hf le_rfl).trans ?_
  rw [← integral_sub hd.integrableOn hy.integrableOn]
  exact (best_selection hu (hd.sub hy)).2 A hm

def transfer : ℝ≥0∞ :=
  ⨆ b, ⨆ _ : menu dep la c hk j b, ⨅ a, ⨅ _ : fixed dep la c hk j a,
    mismatch dep la c hk j L n e ref a b

/-- Retain the actual menu and both optimizations of future behavior. -/
theorem loss_bounds :
    let t := transfer dep la c hk j L n e ref
    loss dep la c hk j L n ∈ Set.Icc t (t + ENNReal.ofReal (Hval)) :=
  menu_envelope dep la c hk j L n (mismatch dep la c hk j L n e ref)
    (ENNReal.ofReal (Hval)) (mismatch_bounds dep la c hk j L n e ref)

local notation "early" => Replay.priced dep la c ref false
local notation "later" => Replay.priced dep la c ref true
local notation "beforeMark" => label dep la c hk j L n e (early)
local notation "afterMark" => label dep la c hk j L n e (later)

private theorem wait_mark (p : UnifiedSpace H R) :
      (afterMark) p ≤ (beforeMark) p ∧
      (beforeMark) p - (afterMark) p = max 0 ((beforeMark) p) - max 0 ((afterMark) p) := by
    let z := peakFrom (fun i => rawLabel dep la c hk i L n e ref p)
      (j+1) (handoversThrough (cfg) n - (j+1))
    have h := incremental_spec ((beforeMark) p) z
    exact ⟨h.1,h.2.2⟩

private theorem wait_opportunity : opportunity (afterMark) ≤ opportunity (beforeMark) :=
  integral_mono (opportunity_integrable
    ((label_mem dep la c hk j L n e (later)).integrable (by norm_num)))
    (opportunity_integrable
      ((label_mem dep la c hk j L n e (early)).integrable (by norm_num))) fun p =>
    max_le_max le_rfl (wait_mark dep la c hk j L n e ref p).1

/-- A smaller credit can increase the transfer error, but only by
the amount actually withdrawn from the same pair of continuations. -/
theorem mismatch_wait (a b : Policy dep la c kn) :
    mismatch dep la c hk j L n e (later) a b + ENNReal.ofReal (opportunity (afterMark)) ≤
      mismatch dep la c hk j L n e (early) a b + ENNReal.ofReal (opportunity (beforeMark)) := by
  let d := difference dep la c L n a b
  let A := prefer (unifiedMeasure[d | (I)])
  let x := ∫ p, d p ∂unifiedMeasure
  have hi := (label_mem dep la c hk j L n e (early)).integrable (by norm_num)
  have hj := (label_mem dep la c hk j L n e (later)).integrable (by norm_num)
  have hm := wait_mark dep la c hk j L n e ref
  have hA : (∫ p in A, (beforeMark) p ∂unifiedMeasure) - (∫ p in A, (afterMark) p ∂unifiedMeasure) ≤
      opportunity (beforeMark) - opportunity (afterMark) := by
    unfold opportunity
    rw [← integral_sub hi.integrableOn hj.integrableOn,
      ← integral_sub (opportunity_integrable hi) (opportunity_integrable hj)]
    exact (setIntegral_le_integral (s := A) (hi.sub hj)
      (Eventually.of_forall fun p => sub_nonneg.mpr (hm p).1)).trans_eq
      (integral_congr_ae (Eventually.of_forall fun p => (hm p).2))
  have ho := wait_opportunity dep la c hk j L n e ref
  let z := opportunity (beforeMark) - opportunity (afterMark)
  have hp : min x (x - ∫ p in A, (afterMark) p ∂unifiedMeasure) ≤
      min x (x - ∫ p in A, (beforeMark) p ∂unifiedMeasure) + z := by
    rw [← min_add_add_right]
    refine le_min ((min_le_left ..).trans (le_add_of_nonneg_right (sub_nonneg.mpr ho)))
      ((min_le_right ..).trans ?_)
    unfold z
    linarith only [hA]
  refine (add_le_add ((ENNReal.ofReal_le_ofReal hp).trans ENNReal.ofReal_add_le) le_rfl).trans ?_
  rw [add_assoc,← ENNReal.ofReal_add (show 0 ≤ z from sub_nonneg.mpr ho)
    (show 0 ≤ opportunity (afterMark) from integral_nonneg fun _ => le_max_left ..),
    show z + opportunity (afterMark) = opportunity (beforeMark) from sub_add_cancel ..]
  exact le_rfl

/-- The comparison survives the nested policy optimizations. Neither
the alternative nor the waiting policy can be chosen by hindsight. -/
theorem transfer_wait :
    transfer dep la c hk j L n e (later) + ENNReal.ofReal (opportunity (afterMark)) ≤
      transfer dep la c hk j L n e (early) + ENNReal.ofReal (opportunity (beforeMark)) := by
  have ho := wait_opportunity dep la c hk j L n e ref
  refine add_le_of_le_tsub_right_of_le (le_add_left (ENNReal.ofReal_le_ofReal ho)) ?_
  refine iSup_le fun b => iSup_le fun hb => ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  refine le_trans ?_ (add_le_add (le_iSup_of_le b (le_iSup_of_le hb le_rfl)) le_rfl)
  simp_rw [ENNReal.iInf_add]
  exact iInf_mono fun a => iInf_mono fun _ => mismatch_wait dep la c hk j L n e ref a b

/-- Replace the actual timer menu inside betweenLoss. The other actions,
the continuation mismatch and the newly settled receiver debit remain. -/
theorem betweenLoss_le_wait :
    let D := fun i => settledDebit dep la c L n true i (live dep la c hk)
    betweenLoss dep la c L n hk j ≤
      settledParts dep la c hk j L n true (transfer dep la c hk j L n e (later)) +
      ENNReal.ofReal (opportunity (afterMark)) + (D (j+1) - D j) := by
  refine (betweenLoss_le_settled dep la c L n hk true j).trans (add_le_add ?_ le_rfl)
  rw [← settledParts_loss]
  exact (parts_ineq (loss_bounds dep la c hk j L n e (later)) _ _ _ _).2.trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (opportunity_le
      (history_le dep la c hk j) ((label_mem dep la c hk j L n e (later)).integrable (by norm_num)))))

end Transfer

section Horizon
variable (L : ℝ≥0) (n : ℕ) (α : ℝ≥0) (ref : Replay dep la c kn)
local notation "B" => handoversThrough (cfg) n
local notation "e" => exposure dep kn (B) α
local notation "E" => budget dep kn n α ref.epoch
local notation "D" => mass dep la c hk L n α ref
local notation "hval" => historyValue dep la c hk L n α ref
local notation "rest" => fun j => transfer dep la c hk j L n (e) ref
local notation "inc" => fun j => opportunity
  (unifiedMeasure[label dep la c hk j L n (e) ref | history dep la c hk j])

/-- The remaining mismatch cannot accumulate a separate cap at every
timer, even when the continuations are very different. -/
theorem transfer_sum :
    ∑ j ∈ range (B), (rest) j ≤ cap dep c L :=
  (sum_le_sum fun j _ => (loss_bounds dep la c hk j L n (e) ref).1).trans
    (loss_sum_le dep la c hk L n (B))

/-- Settle the receiver's own first-crossing timing and service charges
before adding up the remainders. -/
def other : ℝ≥0∞ :=
  initialLoss dep la c L n hk + ∑ j ∈ range (B),
    (senderLoss dep la c L n hk j + settledParts dep la c hk j L n true ((rest) j))

theorem decisions_mem :
    let x := other dep la c hk L n α ref
    remainingDecisions dep la c L n hk true ∈ Set.Icc x (x + ENNReal.ofReal (hval)) := by
  have h (j) :
      let p := settledParts dep la c hk j L n true ((rest) j)
      remainingBetween dep la c L n hk true j ∈ Set.Icc p (p + ENNReal.ofReal ((inc) j)) := by
    rw [← settledParts_loss]
    exact parts_ineq (loss_bounds dep la c hk j L n (e) ref) _ _ _ _
  dsimp only [remainingDecisions,other,historyValue]
  constructor
  · exact add_le_add le_rfl (sum_le_sum fun j _ => add_le_add le_rfl (h j).1)
  have hn (j) : 0 ≤ (inc) j := integral_nonneg fun _ => le_max_left ..
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j),add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (h j).2

/-- Total price using the observed positive parts instead of
the learned table. This includes the change of continuations and
the signed settlement with receiver costs. -/
def replayBound : ℝ≥0∞ :=
  other dep la c hk L n α ref + ENNReal.ofReal (∫ p, favorable dep la c hk L n α ref p ∂unifiedMeasure)

private theorem replayBound_eq :
    replayBound dep la c hk L n α ref = other dep la c hk L n α ref +
      ∑ j ∈ range (B), ENNReal.ofReal (opportunity (label dep la c hk j L n (e) ref)) := by
  have hi (j) := (label_mem dep la c hk j L n (e) ref).integrable (by norm_num)
  unfold replayBound favorable opportunity
  rw [integral_finsetSum _ (fun j _ => opportunity_integrable (hi j))]
  congr 1
  exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => le_max_left ..)

local notation "early" => Replay.priced dep la c ref false
local notation "later" => Replay.priced dep la c ref true

omit pop in
private theorem settled_le {x y u v : ℝ≥0∞} (h : x + u ≤ y + v) (hp : u ≤ v)
    (a d f g : ℝ≥0∞) :
    a + (x + d - f) + g + u ≤ a + (y + d - f) + g + v := by
  rw [add_right_comm _ g u,add_right_comm _ g v,add_assoc a _ u,add_assoc a _ v]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rcases lt_or_ge f (x+d) with hf|hf
  · rw [ENNReal.sub_add_eq_add_sub hf.le (ne_top_of_lt hf)]
    refine le_trans (tsub_le_tsub ?_ le_rfl) add_tsub_le_tsub_add
    rw [add_right_comm x,add_right_comm y]
    exact add_le_add h le_rfl
  rw [tsub_eq_zero_of_le hf,zero_add]
  exact le_add_left hp

/-- The reduced price survives charging for the changed continuation.
The comparison includes the transfer and the receiver settlement. -/
theorem replayBound_wait_le :
    replayBound dep la c hk L n α (later) ≤ replayBound dep la c hk L n α (early) := by
  rw [replayBound_eq,replayBound_eq]
  unfold other
  rw [add_assoc,add_assoc (initialLoss dep la c L n hk),← sum_add_distrib,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc,add_assoc (senderLoss dep la c L n hk j)]
  refine add_le_add le_rfl (settled_le (transfer_wait dep la c hk j L n (e) ref) ?_ _ _ _ _)
  exact ENNReal.ofReal_le_ofReal (wait_opportunity dep la c hk j L n (e) ref)

/-- At every horizon the price bounds the actual decisions, and its
entire overcharge is limited to one exposure. The transfer error
itself is retained inside the price. -/
theorem replayBound_wait_mem :
    let d := remainingDecisions dep la c L n hk true
    replayBound dep la c hk L n α (later) ∈ Set.Icc d
      (d + ENNReal.ofReal (((e) : ℝ) * (M))) := by
  have h := decisions_mem dep la c hk L n α (later)
  exact ⟨h.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (history_le_favorable dep la c hk L n α (later)))),
    add_le_add h.1 (ENNReal.ofReal_le_ofReal (favorable_wait_le dep la c hk L n α ref))⟩

/-- Exact finite-sample test for missed opportunities. If the remaining
decision loss exceeds the other terms by more than a fraction δ of
the exposure budget, the probability of seeing no favorable timer in
N independent whole worlds is at most (1-δ)^N. No inference about the
size of the other terms is made. -/
theorem no_wins (N : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    let d := remainingDecisions dep la c L n hk true
    let t := other dep la c hk L n α ref
    (draws unifiedMeasure N).real {w | t + ENNReal.ofReal (δ * ((E) * (M))) < d ∧
      ∀ i, favorable dep la c hk L n α ref (w i) = 0} ≤ (1-δ)^N := by
  intro d t
  let ν := unifiedMeasure (H := H) (R := R)
  let S := {p | favorable dep la c hk L n α ref p = 0}
  have hn : 0 ≤ 1-δ := sub_nonneg.mpr hδ
  by_cases he : t + ENNReal.ofReal (δ * ((E) * (M))) < d
  · have hp : ν.real S ≤ 1-δ := by
      by_contra! h
      have hw : 1 - ν.real S ≤ δ := by linarith only [h]
      have hm := (history_le_frequency dep la c hk L n α ref).trans
        (mul_le_mul_of_nonneg_right hw
          (mul_nonneg (E).coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)))
      exact he.not_ge ((decisions_mem dep la c hk L n α ref).2.trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hm)))
    have heq : {w : Fin N → UnifiedSpace H R | t + ENNReal.ofReal (δ * ((E) * (M))) < d ∧
        ∀ i, favorable dep la c hk L n α ref (w i) = 0} = Set.univ.pi (fun _ => S) := by
      ext w
      simp [he,S,Set.mem_pi]
    rw [heq,draws,Measure.real_def,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin,
      ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hp N
  simp only [he,false_and,Set.ofPred_false,measureReal_empty]
  exact pow_nonneg hn _

/-- A learned opportunity price for the *issued* algorithm. Clipping
at the full-prior favorable price can only reduce the sampling allowance. -/
def quote (N : ℕ) : ℝ :=
  min (∫ p, favorable dep la c hk L n α ref p ∂unifiedMeasure) (compression dep la c hk L n α ref +
    trained unifiedMeasure N (D) + sampling unifiedMeasure N (D))

theorem quote_bounds {N : ℕ} (hN : 0 < N) :
    quote dep la c hk L n α ref N ∈ Set.Icc (hval)
      ((hval) + Real.sqrt (Fintype.card Cell * (((E) * (M)) ^ 2 / N)) / 2) := by
  have h := history_bound dep la c hk L n α ref N hN
  exact ⟨le_min (history_le_favorable dep la c hk L n α ref) h.2,
    (min_le_right ..).trans (add_le_add h.1 (sampling_uniform dep la c hk L n α ref N hN))⟩

/-- Keep both estimates for the same controller. The replay comparison
includes its own transfer, so removing a repeated positive mark cannot
silently erase a cost that belonged to another decision. -/
def bound (N : ℕ) : ℝ≥0∞ :=
  min (other dep la c hk L n α ref + ENNReal.ofReal (quote dep la c hk L n α ref N))
    (replayBound dep la c hk L n α (later))

theorem bound_mem {N : ℕ} (hN : 0 < N) :
    let d := remainingDecisions dep la c L n hk true
    bound dep la c hk L n α ref N ∈ Set.Icc d (d + ENNReal.ofReal ((E) * (M))) := by
  have h := decisions_mem dep la c hk L n α ref
  refine ⟨le_min (h.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (quote_bounds dep la c hk L n α ref hN).1)))
    (replayBound_wait_mem dep la c hk L n α ref).1,(min_le_left ..).trans ?_⟩
  exact add_le_add h.1 (ENNReal.ofReal_le_ofReal ((min_le_left ..).trans
    (favorable_ceiling dep la c hk L n α ref)))

/-- The excess of the combined estimate over the remaining decisions
is limited by one exposure, independently of the number of timers. -/
theorem bound_le_one_exposure (N : ℕ) :
    bound dep la c hk L n α ref N ≤ remainingDecisions dep la c L n hk true +
      ENNReal.ofReal (((e) : ℝ) * (M)) :=
  (min_le_right ..).trans (replayBound_wait_mem dep la c hk L n α ref).2

omit [Fintype H] [DecidableEq H] pop in
include hk in
/-- The physical handover cutoff covers at least n seconds of nominal
blocks. This prices even a final partial round. -/
theorem exposure_le_time (hn : 0 < n) :
    ((e) : ℝ) ≤ (α : ℝ) * kn.ermRoundDur / n := by
  have hr := dep.rate_pos
  have hd := hk.ermRoundDur_pos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let q := ((cfg).capBlock : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left ..))
  have hg : (n : ℝ) ≤ ((B) : ℝ) * (cfg).blockDur := by
    unfold handoversThrough
    rw [ceilSlots_eq]
    change (n : ℝ) ≤ (⌈dep.rate * Real.exp maxClockLogRateK * n / q⌉₊ : ℝ) * (q / dep.rate)
    rw [maxClockLogRateK_eq]
    have h := Real.one_le_exp_iff.mpr maxClockLogRate_pos.le
    refine (show (n : ℝ) ≤ Real.exp maxClockLogRate * n from le_mul_of_one_le_left hn'.le h).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
      (div_pos hq hr).le)
    field_simp
  have h : (n : ℝ) / kn.ermRoundDur ≤ rounds dep kn (B) :=
    div_le_div_of_nonneg_right hg hd.le
  have hp := div_pos hn' hd
  unfold exposure
  rw [Real.coe_toNNReal _ (div_nonneg α.coe_nonneg (hp.le.trans h)),← div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left α.coe_nonneg hp h

/-- Only the price added by the approximation vanishes. All transfer
errors and all other decisions remain in the long-run comparison. -/
theorem limsup_bound_eq {N : ℕ} (hN : 0 < N) (refs : ℕ → Replay dep la c kn) :
    limsup (fun i => bound dep la c hk L i α (refs i) N) atTop =
      limsup (fun i => remainingDecisions dep la c L i hk true) atTop := by
  let z := ENNReal.ofReal ((α : ℝ) * kn.ermRoundDur * (M))
  have hz : Tendsto (fun i : ℕ => z / i) atTop (nhds 0) := by
    have hf : z ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa only [Function.comp_def,ENNReal.ofReal_natCast,ENNReal.div_top] using
      ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop)
        (Or.inr hf)
  refine le_antisymm ?_ (limsup_le_limsup (Eventually.of_forall fun i =>
    (bound_mem dep la c hk L i α (refs i) hN).1))
  refine le_trans ?_ ((limsup_add_le_of_nat (fun i => remainingDecisions dep la c L i hk true)
    (fun i => z / i)).trans_eq (by rw [hz.limsup_eq,add_zero]))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
  refine (bound_le_one_exposure dep la c hk L i α (refs i) N).trans (add_le_add le_rfl ?_)
  have h := mul_le_mul_of_nonneg_right (exposure_le_time dep hk i α hi)
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  rw [div_mul_eq_mul_div] at h
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hi : (0 : ℝ) < i), ENNReal.ofReal_natCast])

/-- Long-run comparison with any admissible coded solution. The
reference pairs may vary with horizon and clipping level. Their mismatch
is charged inside the bound, with no hypothesis on their performance. -/
theorem excess_le_learning {Msg : Type} {σ : CodedSolution H R Msg}
    (hσ : UnifiedCompared dep la c kn.speedBound Msg σ) (hR : 0 < R)
    (a : ℝ≥0) {N : ℕ} (hN : 0 < N)
    (replay : ℝ≥0 → ℕ → Replay dep la c kn) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      σ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun i =>
      bound dep la c hk l i a (replay l i) N) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          Reserved.rate dep la c hk))) atTop := by
  refine (excess_le_settled_readout dep la c hk hσ hR).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun l => add_le_add
    (limsup_le_limsup (Eventually.of_forall fun i =>
      (bound_mem dep la c hk l i a (replay l i) hN).1)) le_rfl)

end Horizon
end Unisono.Solutions.Tight.Bellman.Timer.Learning
