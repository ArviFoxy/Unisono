-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.WindowService
public import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# One deadline debit for each original block

The sender chooses the packet ordinal using previous traffic. Its four
fresh marks can nevertheless be integrated at a fixed ordinal. This
keeps the source clock, both host queues and all network paths coupled.
The equality applies to the expected charge, never to individual runs.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Supply.Deadline.Direct
open MeasureTheory Finset Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open CleanWindows

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R

section Packet
variable (i j : H) (q : ℕ)

private def replace (p : U) (u v x y : ℝ) : U :=
  redrawCoordinate (.pktMacExp i j q)
    (redrawCoordinate (.pktJitExp i j q) (redrawPacket p i j q u v) x) y

private def refresh (f : U → ℝ≥0∞) : U → ℝ≥0∞ :=
  averageCoordinate (.pktMacU i j q) (averageCoordinate (.pktDropU i j q)
    (averageCoordinate (.pktJitExp i j q) (averageCoordinate (.pktMacExp i j q) f)))

private theorem measurable_refresh {f : U → ℝ≥0∞} (hf : Measurable f) :
    Measurable (refresh i j q f) :=
  measurable_avg _ (measurable_avg _ (measurable_avg _ (measurable_avg _ hf)))

private theorem integral_refresh {f : U → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, refresh i j q f p ∂unifiedMeasure = ∫⁻ p, f p ∂unifiedMeasure := by
  rw [refresh, lintegral_avg _ (measurable_avg _ (measurable_avg _ (measurable_avg _ hf))),
    lintegral_avg _ (measurable_avg _ (measurable_avg _ hf)),
    lintegral_avg _ (measurable_avg _ hf), lintegral_avg _ hf]

private theorem refresh_congr (n : ℕ) (f g : U → ℝ≥0∞) (p : U)
    (h : ∀ u v x y, f (replace i j q p u v x y) = g (replace i j n p u v x y)) :
    refresh i j q f p = refresh i j n g p := by
  unfold refresh averageCoordinate
  exact lintegral_congr fun u => lintegral_congr fun v =>
    lintegral_congr fun x => lintegral_congr fun y => h u v x y

private theorem off (p : U) (u v x y : ℝ) {m : ℕ} (hm : m ≤ q) (d : DynCoord H R)
    (hd : ¬isLinkPktCoordGe i j m d) :
    p.2 d = (replace i j q p u v x y).2 d := by
  have hx : d ≠ .pktJitExp i j q := by rintro rfl; exact hd ⟨rfl,rfl,hm⟩
  have hy : d ≠ .pktMacExp i j q := by rintro rfl; exact hd ⟨rfl,rfl,hm⟩
  simp only [replace,redrawCoordinate,Function.update_of_ne hy,Function.update_of_ne hx]
  exact redraw_off p i j q u v hm d hd

private theorem marks (p : U) (u v x y : ℝ) :
    let ω := (replace i j q p u v x y).2
    extractDyn ω (.pktMacU i j q) = u ∧ extractDyn ω (.pktDropU i j q) = v ∧
    extractDyn ω (.pktJitExp i j q) = x ∧ extractDyn ω (.pktMacExp i j q) = y := by
  simp [replace, redrawPacket, redrawCoordinate, extractDyn, extractDynCoord]

private theorem partition (pick : U → ℕ) (hpick : Measurable pick)
    (f : ℕ → U → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ p, f (pick p) p ∂unifiedMeasure =
      ∑' k, ∫⁻ p, if pick p = k then f k p else 0 ∂unifiedMeasure := by
  rw [← lintegral_tsum (fun k => (Measurable.ite (measurableSet_eq_fun hpick measurable_const)
    (hf k) measurable_const).aemeasurable)]
  refine lintegral_congr fun p => ?_
  rw [tsum_eq_single (pick p) (fun k h => ite_eq_right (Ne.symm h)), ite_eq_left rfl]

/-- Integrate over the selected packet's marks *inside* each selection
event. Only after that integration can the events be summed away. -/
private theorem sample_at_index (n : ℕ) (pick : U → ℕ) (hpick : Measurable pick)
    (f : ℕ → U → ℝ≥0∞) (hf : ∀ k, Measurable (f k))
    (stable : ∀ k p u v x y, pick (replace i j k p u v x y) = k ↔ pick p = k)
    (same : ∀ k p u v x y,
      f k (replace i j k p u v x y) = f n (replace i j n p u v x y)) :
    ∫⁻ p, f (pick p) p ∂unifiedMeasure = ∫⁻ p, f n p ∂unifiedMeasure := by
  rw [partition pick hpick f hf, ← integral_refresh i j n (hf n),
    partition pick hpick (fun _ => refresh i j n (f n))
      (fun _ => measurable_refresh i j n (hf n))]
  refine tsum_congr fun k => ?_
  let piece (p : U) := if pick p = k then f k p else 0
  have hm : Measurable piece :=
    Measurable.ite (measurableSet_eq_fun hpick measurable_const) (hf k) measurable_const
  rw [← integral_refresh i j k hm]
  refine lintegral_congr fun p => ?_
  by_cases h : pick p = k
  · rw [ite_eq_left h]
    refine refresh_congr i j k n piece (f n) p fun u v x y => ?_
    unfold piece
    rw [ite_eq_left ((stable k p u v x y).mpr h), same]
  · rw [ite_eq_right h]
    have hz : refresh i j k (fun _ : U => 0) p = 0 := by simp [refresh, averageCoordinate]
    refine Eq.trans (refresh_congr i j k k piece (fun _ => 0) p ?_) hz
    intro u v x y
    exact ite_eq_right (mt (stable k p u v x y).mp h)

private theorem measurable_selected (pick : U → ℕ) (hpick : Measurable pick)
    (f : ℕ → U → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) : Measurable fun p => f (pick p) p := by
  have hm : Measurable fun z : U × ℕ => f z.2 z.1 := measurable_from_prod_countable_left hf
  exact hm.comp (measurable_id.prodMk hpick)

end Packet

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
  (r : Fin R) (τ : ℝ) (b : ℕ)
local notation "W" => unifiedWorld dep
local notation "M" => (c.missed : ℝ≥0∞)

def arrival (q : ℕ) (p : U) : Option Time :=
  let t := (W p).source.handed b
  if dep.host r = dep.sender then some t else (W p).network.deliver dep.sender (dep.host r) t q

/-- At a fixed packet ordinal the only inputs are the deployment, the
deadline allowance and the draw of the world. -/
def failure (q : ℕ) (p : U) : ℝ≥0∞ :=
  if directBy ((W p).source.kept b) ((W p).source.handed b) (cutoff dep τ p b)
    (arrival dep r b q p) then 0 else 1

/-- Charge one block for an actual deadline failure. An on-time
remote original can use the fraction already priced by the wire
estimate. Use the kernel arrival here, before the receiver pause. -/
def wireCharge (cut : ℝ) (q : ℕ) (p : U) : ℝ≥0∞ :=
  let j := dep.host r
  let elapsed := (W p).network.reach dep.sender j ((W p).source.handed b) q -
    (W p).source.handed b
  let f := forwardDelay dep p j
  max (failure dep r τ b q p) (if j = dep.sender then 0 else
    ENNReal.ofReal (Transit.wireFraction cut τ
      (PathSample.baseRtt (extractHyper p.1) dep.sender j) f (elapsed - f)))

omit [Fintype H] in
theorem wireCharge_le_one (cut : ℝ) (q : ℕ) (p : U) :
    wireCharge dep r τ b cut q p ≤ 1 := by
  refine max_le ?_ ?_
  · unfold failure
    split <;> first | exact zero_le | exact le_rfl
  split
  · exact zero_le
  exact ENNReal.ofReal_le_one.mpr (Transit.wireFraction_mem ..).2

omit [Fintype H] in
theorem wireCharge_full (cut : ℝ) (q : ℕ) (p : U) (hr : dep.host r ≠ dep.sender)
    (hl : cut < PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r)) :
    wireCharge dep r τ b cut q p = 1 := by
  refine le_antisymm (wireCharge_le_one ..) (le_max_of_le_right ?_)
  have he : AlgScalar.lt cut (PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r)) =
      true := decide_eq_true hl
  rw [ite_eq_right hr,Transit.wireFraction,ite_eq_left he]
  exact ENNReal.ofReal_one.ge

/-- For a local or overwritten block the packet ordinal has no effect.
The fresh budget ensures a retained remote original has an ordinal. -/
def pick (p : U) : ℕ :=
  if dep.host r ≠ dep.sender ∧ (W p).source.kept b then
    (originalIndex dep la c hk p r b).getD b
  else b

omit pop in
theorem direct_iff (kept : Bool) (t d : ℝ) (a : Option ℝ) :
    directBy kept t d a = true ↔ kept = true ∧ t ≤ d ∧ a.isSome ∧ a.getD 0 ≤ d := by
  have he (s u : ℝ) : AlgScalar.le s u = true ↔ s ≤ u := decide_eq_true_iff
  cases a <;> simp [directBy, he, and_assoc]

omit [Fintype H] in
theorem measurable_failure (q : ℕ) : Measurable (failure dep r τ b q) := by
  have hw := unifiedWorld_measurableWorld dep
  have ha : Measurable (arrival dep r b q) := by
    have hv := (hw.deliver dep.sender (dep.host r)).comp
      ((measurable_id.prodMk (hw.handed b)).prodMk (measurable_const (a := q)))
    exact Measurable.ite (MeasurableSet.const _) (measurable_some.comp (hw.handed b)) hv
  have hd := measurable_cutoff dep τ b
  unfold failure
  simp only [direct_iff]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_eq_fun (hw.source_kept b) measurable_const).inter
    ((measurableSet_le (hw.handed b) hd).inter ((measurableSet_option_isSome ha).inter
      (measurableSet_le (measurable_option_getD measurable_const ha) hd)))

omit [Fintype H] in
private theorem measurable_wireCharge (cut : ℝ) (q : ℕ) :
    Measurable (wireCharge dep r τ b cut q) := by
  have hw := unifiedWorld_measurableWorld dep
  have ha := (hw.reach dep.sender (dep.host r)).comp
    ((measurable_id.prodMk (hw.handed b)).prodMk (measurable_const (a := q)))
  have hf := forwardDelay_measurable dep (dep.host r)
  exact (measurable_failure dep r τ b q).max (Measurable.ite (MeasurableSet.const _)
    measurable_const (Transit.wireFraction_meas cut τ
      ((measurable_baseRtt_hyper dep.sender (dep.host r)).comp measurable_fst) hf
      ((ha.sub (hw.handed b)).sub hf)).ennreal_ofReal)

private theorem measurable_pick : Measurable (pick dep la c hk r b) := by
  have hw := unifiedWorld_measurableWorld dep
  exact Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_eq_fun (hw.source_kept b) measurable_const))
    (measurable_option_getD measurable_const (measurable_originalIndex dep la c hk r b))
    measurable_const

private theorem pick_eq (hb : tightFreshAudioBudgetOk dep la c kn) (q : ℕ) (p : U) :
    pick dep la c hk r b p = q ↔
      if dep.host r ≠ dep.sender ∧ (W p).source.kept b then
        originalIndex dep la c hk p r b = some q else b = q := by
  unfold pick
  split
  · next h =>
      obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp
        (originalIndex_of_budget dep la c hk p r b hb h.1 h.2)
      simp only [hn, Option.getD_some, Option.some.injEq]
  · exact Iff.rfl

private theorem stable (hb : tightFreshAudioBudgetOk dep la c kn)
    (q : ℕ) (p : U) (u v x y : ℝ) :
    pick dep la c hk r b (replace dep.sender (dep.host r) q p u v x y) = q ↔
      pick dep la c hk r b p = q := by
  let p' := replace dep.sender (dep.host r) q p u v x y
  have he := off dep.sender (dep.host r) q p u v x y le_rfl
  have hs : (W p).source = (W p').source :=
    (unifiedWorld_eq_off_pktGe dep p.1 _ _ q he).2.1
  rw [pick_eq dep la c hk r b hb, pick_eq dep la c hk r b hb, hs]
  split
  · exact ⟨fun h => (index_unaffected dep la c hk r b p.1 q
        (fun d hd => (he d hd).symm) h).1,
      fun h => (index_unaffected dep la c hk r b p.1 q he h).1⟩
  · exact Iff.rfl

omit [Fintype H] in
private theorem same (n q : ℕ) (p : U) (u v x y : ℝ) :
    let a := replace dep.sender (dep.host r) q p u v x y
    let d := replace dep.sender (dep.host r) n p u v x y
    failure dep r τ b q a = failure dep r τ b n d ∧
      ∀ cut, wireCharge dep r τ b cut q a = wireCharge dep r τ b cut n d := by
  let i := dep.sender
  let j := dep.host r
  let p₁ := replace i j q p u v x y
  let p₂ := replace i j n p u v x y
  have he : ∀ d : DynCoord H R, ¬isLinkPktCoordGe i j 0 d → p₁.2 d = p₂.2 d :=
    fun d hd => (off i j q p u v x y (Nat.zero_le q) d hd).symm.trans
      (off i j n p u v x y (Nat.zero_le n) d hd)
  have hw := unifiedWorld_match_packet dep p.1 i j 0 he
  have hs : (W p₁).source = (W p₂).source := hw.2.1
  obtain ⟨a₁,b₁,c₁,d₁⟩ := marks i j q p u v x y
  obtain ⟨a₂,b₂,c₂,d₂⟩ := marks i j n p u v x y
  have hp (s : Time) := hw.2.2.2.2 i j s q n (a₁.trans a₂.symm) (b₁.trans b₂.symm)
    (c₁.trans c₂.symm) (d₁.trans d₂.symm)
  have hd (s : Time) : (W p₁).network.deliver i j s q = (W p₂).network.deliver i j s n := (hp s).1
  have hr (s : Time) : (W p₁).network.reach i j s q = (W p₂).network.reach i j s n := (hp s).2
  have hf : failure dep r τ b q p₁ = failure dep r τ b n p₂ := by
    unfold failure arrival cutoff Exposure.Queue.stamp
    simp only [hs, hd, i, j]
  refine ⟨hf, fun cut => ?_⟩
  have hsplit : forwardDelay dep p₁ j = forwardDelay dep p₂ j := by
    have hg (a : HostPair H) :
        extractDyn p₁.2 (.pairSplitG a) = extractDyn p₂.2 (.pairSplitG a) :=
      congrArg (extractDynCoord _) (he _ (by nofun))
    unfold forwardDelay PathSample.baseSplit
    split
    · rfl
    · simp only [hg]
      rfl
  change wireCharge dep r τ b cut q p₁ = wireCharge dep r τ b cut n p₂
  simp only [wireCharge, hf, hs, hr, hsplit, i, j]
  rfl

/-- The actual fresh send and any fixed ordinal have the same probability
of missing this deadline, even when previous packets affected scheduling. -/
theorem integral_failure_eq (hb : tightFreshAudioBudgetOk dep la c kn) (n : ℕ) :
    ∫⁻ p, failure dep r τ b (pick dep la c hk r b p) p ∂unifiedMeasure =
      ∫⁻ p, failure dep r τ b n p ∂unifiedMeasure :=
  sample_at_index dep.sender (dep.host r) n _ (measurable_pick dep la c hk r b)
    _ (measurable_failure dep r τ b) (stable dep la c hk r b hb)
    (fun q p u v x y => (same dep r τ b n q p u v x y).1)

/-- Selection using past packet outcomes does not bias the fractional
charge. The bound uses both application delivery and kernel arrival. -/
theorem integral_wireCharge_eq (hb : tightFreshAudioBudgetOk dep la c kn) (cut : ℝ) (n : ℕ) :
    ∫⁻ p, wireCharge dep r τ b cut (pick dep la c hk r b p) p ∂unifiedMeasure =
      ∫⁻ p, wireCharge dep r τ b cut n p ∂unifiedMeasure :=
  sample_at_index dep.sender (dep.host r) n _ (measurable_pick dep la c hk r b)
    _ (measurable_wireCharge dep r τ b cut) (stable dep la c hk r b hb)
    (fun q p u v x y => (same dep r τ b n q p u v x y).2 cut)

private def actual (p : U) : ℝ≥0∞ :=
  failure dep r τ b (pick dep la c hk r b p) p

private theorem measurable_actual : Measurable (actual dep la c hk r τ b) := by
  exact measurable_selected _ (measurable_pick dep la c hk r b) _ (measurable_failure dep r τ b)

open PathSample in
private theorem arrival_iff (hb : tightFreshAudioBudgetOk dep la c kn) (p : U)
    (hc : (W p).source.kept b) (y : Time) :
    arrival dep r b (pick dep la c hk r b p) p = some y ↔
      ∃ x, originalPath dep la c hk p r b = .delivered x y := by
  by_cases hr : dep.host r = dep.sender
  · simp [arrival,originalPath,hr]
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp
    (originalIndex_of_budget dep la c hk p r b hb hr hc)
  have hi : pick dep la c hk r b p = q :=
    (pick_eq dep la c hk r b hb q p).mpr (by rw [ite_eq_left ⟨hr,hc⟩, hq])
  let i := dep.sender
  let j := dep.host r
  let u := (W p).source.handed b
  simp only [arrival,originalPath,hr,↓reduceIte,hq,hi]
  change delivery (extractHyper p.1) (extractDyn p.2) dep i j u q = some y ↔
    ∃ x, channelPacket dep p i j u q = .delivered x y
  have he := lossAtSend_none dep p i j u q
  cases hl : lossAtSend dep p i j u q with
  | none => simp [channelPacket, hl, delivery, he.mp hl]
  | some why =>
    have h : lost (extractHyper p.1) (extractDyn p.2) dep i j u q := by
      by_contra hn
      rw [he.mpr hn] at hl
      contradiction
    simp [channelPacket, hl, delivery, h]

/-- The fixed-index kernel at the selected packet counts exactly the
original-path failure, even if an earlier repair has already arrived. -/
private theorem actual_eq (hb : tightFreshAudioBudgetOk dep la c kn) (p : U) :
    actual dep la c hk r τ b p = if originalBy dep la c hk r τ p b then 0 else 1 := by
  unfold actual failure
  have h (a : Option ℝ) (d : ℝ) :
      a.isSome ∧ a.getD 0 ≤ d ↔ ∃ y, a = some y ∧ y ≤ d := by cases a <;> simp
  simp only [direct_iff, originalBy, h]
  by_cases hc : (W p).source.kept b
  · simp only [hc, true_and, arrival_iff dep la c hk r b hb p hc]
    simp only [← exists_and_right]
    rw [exists_comm]
  · simp only [hc, Bool.false_eq_true, false_and, ↓reduceIte]

theorem originalBy_measurable (hb : tightFreshAudioBudgetOk dep la c kn) :
    MeasurableSet {p | originalBy dep la c hk r τ p b} := by
  have h := measurableSet_eq_fun (measurable_actual dep la c hk r τ b)
    (measurable_const (a := 0))
  refine Eq.mp (congrArg MeasurableSet ?_) h
  ext p
  simp only [Set.mem_ofPred_eq,actual_eq dep la c hk r τ b hb]
  split
  · next h => exact iff_of_true rfl h
  · next h => exact iff_of_false one_ne_zero h

section Rate
variable (τs : Fin R → ℝ)

/-- Missed block capacity per second under a deterministic sequence of
packet indices. This is independent of the controller and its prices. -/
def fixedDebit : ℝ≥0∞ :=
  longRun (price dep (fun j k => failure dep j (τs j) k k))

private def sent (j : Fin R) (k : ℕ) := actual dep la c hk j (τs j) k

omit pop [DecidableEq H] [Fintype H] in
private theorem rate_eq {f g : Fin R → ℕ → U → ℝ≥0∞}
    (hf : ∀ j k, Measurable (f j k)) (hg : ∀ j k, Measurable (g j k))
    (h : ∀ j k, ∫⁻ p, f j k p ∂unifiedMeasure = ∫⁻ p, g j k p ∂unifiedMeasure) :
    price dep f = price dep g := by
  funext t
  rw [price, price, lintegral_mean (measurable_prefix dep hf t),
    lintegral_mean (measurable_prefix dep hg t)]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  unfold blockPrice
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_finsetSum _ (fun k _ => hf j k), lintegral_finsetSum _ (fun k _ => hg j k)]
  exact congrArg (_ * ·) (sum_congr rfl fun k _ => h j k)

variable (hb : tightFreshAudioBudgetOk dep la c kn) (hR : 0 < R)
include hb

private theorem sent_rate :
    longRun (price dep (sent dep la c hk τs)) = fixedDebit dep τs :=
  congrArg longRun (rate_eq dep (fun j k => measurable_actual dep la c hk j (τs j) k)
    (fun j k => measurable_failure dep j (τs j) k k)
    (fun j k => integral_failure_eq dep la c hk j (τs j) k hb k))

private theorem timely_of_sent (j : Fin R) (p : U) (k : ℕ)
    (h : sent dep la c hk τs j k p < 1) :
    timely dep la c j (τs j) kn p k := by
  apply timely_of_originalBy dep la c hk j (τs j)
  by_contra hn
  rw [sent,actual_eq dep la c hk j (τs j) k hb,ite_eq_right hn] at h
  exact lt_irrefl _ h

theorem prediction :
    Restart.predictionRate dep la c hk ∈
      Set.Icc (WindowService.residualRate dep la c hk τs)
        (fixedDebit dep τs + WindowService.residualRate dep la c hk τs) :=
  WindowService.prediction dep la c hk τs (fun _ => sent dep la c hk τs) _
    (fun _ j k => measurable_actual dep la c hk j (τs j) k)
    (sent_rate dep la c hk τs hb).le (fun _ j p k _ => timely_of_sent dep la c hk τs hb j p k)

/-- Frames on original packets missing the deadline, with the actual
packet ordinal on this run. Repairs never enlarge this count. -/
def lateFrames (t : Time) (j : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (blocks dep t),
    if originalBy dep la c hk j (τs j) p k then 0 else dep.devBlockSize none

private theorem late_price (t : Time) (j : Fin R) (p : U) :
    (lateFrames dep la c hk τs t j p : ℝ≥0∞) = blockPrice dep (sent dep la c hk τs) t j p := by
  rw [lateFrames,blockPrice,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sent,actual_eq dep la c hk j (τs j) k hb]
  split <;> simp

theorem late_measurable (t : Time) :
    Measurable (roomMean fun j p => (lateFrames dep la c hk τs t j p : ℝ≥0∞)) := by
  simp_rw [late_price dep la c hk τs hb]
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_prefix dep (fun j k => measurable_actual dep la c hk j (τs j) k) t j)

theorem late_rate :
    longRun (fun t => Erasure.expectedCount (lateFrames dep la c hk τs t)) = fixedDebit dep τs := by
  simp only [Erasure.expectedCount,late_price dep la c hk τs hb]
  exact sent_rate dep la c hk τs hb

section Wire
variable (cuts : Fin R → Transit.Gates ℝ)

/-- The wire price is evaluated on the packet ordinal chosen by the
sender. Its expectation can use a fixed ordinal, even on shared links. -/
def chosen (j : Fin R) (k : ℕ) (p : U) :=
  wireCharge dep j (τs j) k (cuts j).longest (pick dep la c hk j k p) p

def wireDebit :=
  longRun (price dep fun j k => wireCharge dep j (τs j) k (cuts j).longest k)

omit hb in
private theorem measurable_chosen (j : Fin R) (k : ℕ) :
    Measurable (chosen dep la c hk τs cuts j k) :=
  measurable_selected _ (measurable_pick dep la c hk j k) _
    (measurable_wireCharge dep j (τs j) k (cuts j).longest)

omit hb in
theorem measurable_wireBill (t : Time) :
    Measurable (roomMean (blockPrice dep (chosen dep la c hk τs cuts) t)) :=
  measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_prefix dep (measurable_chosen dep la c hk τs cuts) t j)

theorem wire_rate :
    longRun (price dep (chosen dep la c hk τs cuts)) = wireDebit dep τs cuts :=
  congrArg longRun (rate_eq dep (measurable_chosen dep la c hk τs cuts)
    (fun j k => measurable_wireCharge dep j (τs j) k (cuts j).longest k)
    (fun j k => integral_wireCharge_eq dep la c hk j (τs j) k hb (cuts j).longest k))

theorem late_le_wire (t : Time) (j : Fin R) (p : U) :
    (lateFrames dep la c hk τs t j p : ℝ≥0∞) ≤
      blockPrice dep (chosen dep la c hk τs cuts) t j p := by
  rw [late_price dep la c hk τs hb]
  exact mul_le_mul_right (sum_le_sum fun _ _ => le_max_left ..) _

omit hb [Fintype H] in
theorem fixedDebit_le_wire :
    fixedDebit dep τs ≤ wireDebit dep τs cuts :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (price_mono dep (fun _ _ _ => le_max_left ..) t) _)

end Wire

omit hb in
theorem charged_le_late (t : Time) (j : Fin R) (p : U) (I : Finset ℕ) :
    WindowService.chargedIn dep la c hk τs t j p I ≤ lateFrames dep la c hk τs t j p := by
  refine sum_le_sum fun k _ => ?_
  split
  · rename_i ho
    refine (min_le_right ..).trans (Nat.le_zero.mpr (card_eq_zero.mpr ?_))
    exact filter_eq_empty_iff.mpr fun _ _ hc =>
      (WindowService.missed_deadline dep la c hk τs t j p hc).2
        (timely_of_originalBy dep la c hk j (τs j) p k ho)
  · exact min_le_left ..

include hR

/-- On-time originals authorize their blocks. A failure can remove
at most one block of credit across all overlapping receiver windows. -/
theorem service :
    ENNReal.ofReal (dep.rate / Real.exp maxClockLogRate) - fixedDebit dep τs ≤
      frameRate (authorized dep la c τs kn) ∧
    frameRate (WindowService.offers dep la c hk τs) ≤
      frameRate (commands dep la c hk) + fixedDebit dep τs :=
  WindowService.service dep la c hk τs hR (fun _ => sent dep la c hk τs) _
    (fun _ j k => measurable_actual dep la c hk j (τs j) k)
    (sent_rate dep la c hk τs hb).le
    (fun _ j p k _ => timely_of_sent dep la c hk τs hb j p k)

/-- One failure per block never costs more than the sum of the earlier
queue, wire, propagation and residual lateness charges. -/
theorem fixedDebit_le_joint (hc : 1 < dep.captureBuffer) (hτ : ∀ j, 0 < τs j)
    {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    fixedDebit dep τs ≤ jointDebit dep la c hk τs z pairs := by
  rw [← sent_rate dep la c hk τs hb]
  refine debit_le_joint dep la c hk τs hc hb hR hτ hz pairs _ ?_
    (fun j k p h => by rw [sent, actual_eq dep la c hk j (τs j) k hb, ite_eq_left h])
  intro j k p
  unfold sent actual failure
  split <;> first | exact le_rfl | exact zero_le

/-- Charge only the part of the open delay rate with a free MAC at
release. Its complement is covered by the physical stall law. -/
theorem fixedDebit_le_unblocked (hc : 1 < dep.captureBuffer) (hτ : ∀ j, 0 < τs j)
    {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    fixedDebit dep τs ≤ requestDebit dep τs z pairs +
      (stallAllowance dep + longRun (price dep (unblockedLag dep la c hk τs))) :=
  (fixedDebit_le_joint dep la c hk τs hb hR hc hτ hz pairs).trans
    (add_le_add le_rfl (quietLag_le_stall_add_unblocked dep la c hk τs hR))

def earned :=
  M * (frameRate (WindowService.offers dep la c hk τs) - fixedDebit dep τs)

omit hb hR in
/-- The same fixed debit buys at least the single-block credit for
every deployment and every choice of the five prices. -/
theorem single_le_earned :
    M * (frameRate (deadlineOffers dep la c hk τs) - fixedDebit dep τs) ≤
      earned dep la c hk τs :=
  mul_le_mul_right (tsub_le_tsub (WindowService.rate_mono dep la c hk τs) le_rfl) _

theorem earned_le :
    earned dep la c hk τs ≤ issuedCreditRate dep la c hk := by
  rw [← command_credit]
  exact mul_le_mul_right (tsub_le_iff_right.mpr (service dep la c hk τs hb hR).2) _

theorem joint_le_earned (hc : 1 < dep.captureBuffer) (hτ : ∀ j, 0 < τs j)
    {z : ℝ} (hz : 0 ≤ z) (pairs : ℕ) :
    M * (frameRate (offersAfter dep la c hk τs) - jointDebit dep la c hk τs z pairs) ≤
      earned dep la c hk τs :=
  (mul_le_mul_right (tsub_le_tsub (offersAfter_le_deadlineOffers dep la c hk τs)
    (fixedDebit_le_joint dep la c hk τs hb hR hc hτ hz pairs)) _).trans
      (single_le_earned dep la c hk τs)

open Filter Unisono.Solutions.Adaptive.UnifiedBoundKernel
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "S" => unifiedTightSolution dep la c kn

/-- Between Bellman decisions, substitute the receiver's service
lower bound for the issued-audio term. -/
theorem settledBetween_le (pairs : ℕ) (clip : ℝ≥0) (n : ℕ → ℕ) :
    limsup (fun j => settledBetween dep la c clip j hk true (n j)) atTop +
        earned dep la c hk τs ≤
      settledTiming dep la c hk pairs +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
          ((Z).avgExpectedCost unifiedMeasure (W) la c + Pace.jumpRate dep la c kn)) :=
  (add_le_add le_rfl (earned_le dep la c hk τs hb hR)).trans
    (Service.settledBetween_le dep la c hk pairs clip hR n)

variable {a : Fin R → ℝ}
  (hp : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j))
include hp

/-- Applied to all five costs of the implemented streaming policy. -/
theorem controller_le (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (W) la c + earned dep la c hk τs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + networkAllowance dep la c hk pairs a :=
  (add_le_add le_rfl (earned_le dep la c hk τs hb hR)).trans
    (Service.controller_add_issued_with dep la c hk hp hR (settledTiming_bounds dep la c hk pairs hR))

theorem allLosses_le (pairs : ℕ) (clip : ℝ≥0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound (EvalWeights.ofWeights c))) :
    deviceFloor dep la c kn.speedBound x pairs +
        limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop +
        earned dep la c hk τs ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + networkAllowance dep la c hk pairs a :=
  (add_le_add (deviceFloor_add_allLosses_le dep la c hk clip hR hx pairs) le_rfl).trans
    (controller_le dep la c hk τs hb hR hp pairs)

/-- Sufficient condition only. Window demand and timing remain open
even with a proved upper bound for the packet debit. -/
theorem below_silence (pairs : ℕ)
    (h : networkAllowance dep la c hk pairs a < earned dep la c hk τs) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  rw [silence_least_eq_avg]
  by_contra! hle
  exact (ENNReal.add_lt_add_of_le_of_lt (unified_silence_avgExpectedCost_lt_top dep la c).ne
    hle h).not_ge (controller_le dep la c hk τs hb hR hp pairs)

end Rate
end Unisono.Solutions.Tight.Bellman.Supply.Deadline.Direct
