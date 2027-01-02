-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Receiver
public import Unisono.Bellman.Commands
import Unisono.Solutions.Adaptive.UnifiedTightSyncInv

/-!
# Clock admission at one sender handover

Keep every other field of the sender's prescription fixed. Compare
complete continuations, so an admission can affect later observations,
missed samples and restarts as well as the timing of a played sample.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified (longRun_const_mul_le lintegral_unified_fst)

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}

/-- The comparator retains the actual sender bit. Missing estimates,
expired probes and empty schedules have no second action. -/
theorem admissionOffer_eq (tp : DerivedParams ℝ) (st : AlgState H R ℝ)
    (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (h : admissionOffer tp st dst now = some (a,x)) :
    (syncInfoFor tp st dst now).ready = a ∧ x ≤ tp.knobs.maxLat ∧
      (a = true ↔ x ≤ tp.syncBudget) ∧
      ∃ e, lookupEdge st.edges dst = some e ∧ x = edgeRadius tp e now := by
  unfold admissionOffer at h
  cases he : lookupEdge st.edges dst with
  | none => simp [he] at h
  | some e =>
    have hh : (!st.levels.isEmpty && AlgScalar.le (sSub now e.refTime) tp.fenceAge &&
        AlgScalar.le (edgeRadius tp e now) tp.knobs.maxLat) = true := by
      by_contra hbad
      simp only [he, Option.bind_eq_bind, Option.bind_some, guard, hbad] at h
      cases h
    simp only [he, Option.bind_eq_bind, Option.bind_some, guard, hh, ↓reduceIte] at h
    have heq : (AlgScalar.le (edgeRadius tp e now)
        tp.syncBudget, edgeRadius tp e now) = (a,x) :=
      Option.some.inj h
    cases heq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
    refine ⟨?_,of_decide_eq_true hh.2, decide_eq_true_iff, e, rfl, rfl⟩
    unfold syncInfoFor
    rw [he]
    dsimp only
    rw [show AlgScalar.le (sSub now e.refTime) tp.fenceAge = true from hh.1.2,
      hh.1.1, Bool.not_false, Bool.and_true, Bool.true_and]

omit [DecidableEq H] in
private theorem overlapPrice_eq (risk t x : ℝ) (w : EvalWeights ℝ) :
    overlapPrice R risk t x w = peerPrice R w * (risk * (x^2 + t^2)) := by
  rw [sq,sq]
  rfl

omit [DecidableEq H] in
private theorem dependentOverlapPrice_eq (risk t x : ℝ) (w : EvalWeights ℝ) :
    dependentOverlapPrice R risk t x w = peerPrice R w * (risk * (x + t)^2) := by
  rw [sq]
  rfl

omit [DecidableEq H] in
/-- Among all joint forecasts with the given endpoint mean-square
budgets, the largest pair charge is attained by errors of opposite
sign. This does not assert either budget for the real clock process. -/
theorem dependentOverlapPrice_isGreatest {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {risk t x : ℝ} (hr : 0 ≤ risk) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    let w := EvalWeights.ofWeights c
    let price := ENNReal.ofReal (peerPrice R w)
    IsGreatest {z : ℝ≥0∞ | ∃ f g : Ω → ℝ, Measurable f ∧ Measurable g ∧
      (∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ) ≤ ENNReal.ofReal (risk * x^2) ∧
      (∫⁻ a, ENNReal.ofReal (g a ^ 2) ∂μ) ≤ ENNReal.ofReal (risk * t^2) ∧
      z = price * ∫⁻ a, ENNReal.ofReal ((f a - g a)^2) ∂μ}
      (ENNReal.ofReal (dependentOverlapPrice R risk t x w)) := by
  intro w price
  rw [dependentOverlapPrice_eq, ENNReal.ofReal_mul (peerPrice_nonneg R c)]
  have he : (Real.sqrt risk * (x + t))^2 = risk * (x + t)^2 := by
    rw [mul_pow, Real.sq_sqrt hr]
  constructor
  · refine ⟨fun _ => Real.sqrt risk * x, fun _ => -(Real.sqrt risk * t),
      measurable_const, measurable_const, ?_, ?_, ?_⟩
    · rw [lintegral_const, measure_univ, mul_one, mul_pow, Real.sq_sqrt hr]
    · rw [lintegral_const, measure_univ, mul_one, neg_sq, mul_pow, Real.sq_sqrt hr]
    · rw [lintegral_const, measure_univ, mul_one, sub_neg_eq_add, ← mul_add, he]
  · rintro _ ⟨f,g,hf,_,h₁,h₂,rfl⟩
    have hg : (∫⁻ a, ENNReal.ofReal ((-g a)^2) ∂μ) ≤ ENNReal.ofReal (risk * t^2) := by
      simpa only [neg_sq] using h₂
    have h := Unisono.Solutions.Adaptive.Unified.lintegral_sq_add_le_sqrt_add
      (g := fun a => -g a) hf (mul_nonneg hr (sq_nonneg _)) (mul_nonneg hr (sq_nonneg _)) h₁ hg
    rw [Real.sqrt_mul hr, Real.sqrt_mul hr, Real.sqrt_sq hx, Real.sqrt_sq ht, ← mul_add, he] at h
    exact mul_le_mul_right (by simpa only [sub_eq_add_neg] using h) price

omit [DecidableEq H] in
private theorem admissionMargin_self (rate risk x : ℝ) (w : EvalWeights ℝ) :
    admissionMargin R rate risk x x w =
      w.missed * rate - x * (w.latency + admissionPrice R risk w * x) := by
  change w.missed * rate - x * (w.latency + risk * w.tracking * x) -
    overlapPrice R risk x x w / (1 + 1) = w.missed * rate - x *
      (w.latency + risk * (w.tracking + peerPrice R w) * x)
  rw [overlapPrice_eq]
  ring

omit [DecidableEq H] in
/-- Largest common radius whose own boundary offer favors playback.
For an actual offer the peer keeps the common cutoff, even at x = 0. -/
theorem admissionMargin_iff (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ kn.maxLat) :
    x ≤ (tightParamsOfDeployment dep la c kn).syncBudget ↔
      0 ≤ admissionMargin R dep.rate kn.syncRisk x x (EvalWeights.ofWeights c) := by
  rw [tightParams_syncBudget_iff dep la c hk hm hx, and_iff_right hu, admissionMargin_self]
  exact sub_nonneg.symm

omit [DecidableEq H] in
private theorem saving_anti (hk : TightKnobsValid kn) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    admissionSaving dep.rate kn.syncRisk y (EvalWeights.ofWeights c) ≤
      admissionSaving dep.rate kn.syncRisk x (EvalWeights.ofWeights c) := by
  have hq := mul_nonneg hk.syncRisk_nonneg c.tracking.coe_nonneg
  exact sub_le_sub_left (mul_le_mul hxy
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hq))
    (add_nonneg c.latency.coe_nonneg (mul_nonneg hq hx)) (hx.trans hxy)) _

omit [DecidableEq H] in
private theorem overlap_mono {t u x y risk : ℝ} (hr : 0 ≤ risk) (ht : 0 ≤ t) (htu : t ≤ u)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    overlapPrice R risk t x (EvalWeights.ofWeights c) ≤
      overlapPrice R risk u y (EvalWeights.ofWeights c) := by
  rw [overlapPrice_eq,overlapPrice_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ hx hxy _) (pow_le_pow_left₀ ht htu _)) hr)
      (peerPrice_nonneg R c)

omit [DecidableEq H] in
private theorem margin_anti (hk : TightKnobsValid kn) {t u x y : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (hx : 0 ≤ x) (hxy : x ≤ y) :
    admissionMargin R dep.rate kn.syncRisk u y (EvalWeights.ofWeights c) ≤
      admissionMargin R dep.rate kn.syncRisk t x (EvalWeights.ofWeights c) :=
  sub_le_sub (saving_anti dep c hk hx hxy)
    (div_le_div_of_nonneg_right (overlap_mono c hk.syncRisk_nonneg ht htu hx hxy) (add_nonneg zero_le_one zero_le_one))

omit [DecidableEq H] in
/-- If any candidate is declined within the latency horizon, the
two regrets tie at the common boundary. This includes the flat case
where the own clock and latency both have zero price. -/
private theorem boundary_tie (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    {x : ℝ} (hu : x ≤ kn.maxLat)
    (h : (tightParamsOfDeployment dep la c kn).syncBudget < x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    admissionMargin R dep.rate kn.syncRisk t t (EvalWeights.ofWeights c) = 0 := by
  intro t
  let w := EvalWeights.ofWeights c
  let m := fun z => admissionMargin R dep.rate kn.syncRisk z z w
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  have hm₀ : 0 ≤ m t := (admissionMargin_iff dep la c hk hm ht (h.le.trans hu)).mp le_rfl
  have hm₁ : m x < 0 :=
    lt_of_not_ge (mt (admissionMargin_iff dep la c hk hm (ht.trans h.le) hu).mpr h.not_ge)
  have hc : Continuous m := by
    simp only [m, admissionMargin_self]
    fun_prop
  obtain ⟨y,⟨hty,hyx⟩,he⟩ :=
    intermediate_value_Icc' h.le hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (m x) (m t) from ⟨hm₁.le,hm₀⟩)
  have hyt : y ≤ t :=
    (admissionMargin_iff dep la c hk hm (ht.trans hty) (hyx.trans hu)).mpr he.ge
  exact (congrArg m (le_antisymm hty hyt)).trans he

/-- For the fixed peer cutoff the actual bit takes a maximizer of
the midpoint saving. Above the cutoff a flat price can still tie. -/
theorem admissionOffer_margin (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    let m := admissionMargin R dep.rate kn.syncRisk t x (EvalWeights.ofWeights c)
    (if a then m else -m) = |m| := by
  intro t m
  obtain ⟨_,hu,he,_⟩ := admissionOffer_eq _ _ _ _ ho
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  cases a
  · have h : t < x := lt_of_not_ge (mt he.mpr Bool.false_ne_true)
    have hneg : m ≤ 0 := (margin_anti dep c hk ht le_rfl ht h.le).trans_eq
      (boundary_tie dep la c hk hm hu h)
    exact (abs_of_nonpos hneg).symm
  · have htu := ((tightParams_syncBudget_iff dep la c hk hm ht).mp le_rfl).1
    have hpos : 0 ≤ m := ((admissionMargin_iff dep la c hk hm ht htu).mp le_rfl).trans
      (margin_anti dep c hk ht le_rfl hx (he.mp rfl))
    exact (abs_of_nonneg hpos).symm

/-- Worst signed gain from reversing the bit, including the uncertainty
in earlier admissions. A negative value favors keeping the action. -/
theorem admissionSwitchUpper_eq (count : ℕ) (ready : Bool) (rate risk t x : ℝ)
    (w : EvalWeights ℝ) :
    let m := admissionMargin count rate risk t x w
    admissionSwitchUpper count ready rate risk t x w =
      overlapPrice count risk t x w / 2 - (if ready then m else -m) := by
  let hi := admissionSaving rate risk x w
  let width := overlapPrice count risk t x w
  change (if ready then width - hi else hi) =
    width / 2 - (if ready then hi - width / (1+1) else -(hi - width / (1+1)))
  cases ready <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Minimum worst regret among the two pure actions for the clock
proxy. The correction for the true continuation is charged separately
in admissionPrediction_error. -/
theorem admissionOffer_regret (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    let w := EvalWeights.ofWeights c
    let loss := fun bit => max 0 (admissionSwitchUpper R bit dep.rate kn.syncRisk t x w)
    let m := admissionMargin R dep.rate kn.syncRisk t x w
    loss a = max 0 (overlapPrice R kn.syncRisk t x w / 2 - |m|) ∧
      ∀ bit, loss a ≤ loss bit := by
  intro t w loss m
  have eq : loss a = max 0 (overlapPrice R kn.syncRisk t x w / 2 - |m|) := by
    unfold loss
    rw [admissionSwitchUpper_eq, admissionOffer_margin dep la c hk hm st dst now ho hx]
  refine ⟨eq, fun bit => ?_⟩
  rw [eq]
  unfold loss
  rw [admissionSwitchUpper_eq]
  exact max_le_max le_rfl (sub_le_sub_left
    (by cases bit; exact neg_le_abs m; exact le_abs_self m) _)

omit [DecidableEq H] in
/-- Only the upper endpoint of the pair price changes. It costs at
most the cross term, and only when the sender admits the clock. -/
private theorem dependentRegret_bounds (a : Bool) (rate : ℝ)
    {risk t x : ℝ} (hk : 0 ≤ risk) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    let w := EvalWeights.ofWeights c
    let old := max 0 (admissionSwitchUpper R a rate risk t x w)
    let joint := dependentRegret R a rate risk t x w
    old ≤ joint ∧ joint - old ≤ if a then 2 * peerPrice R w * risk * x * t else 0 := by
  intro w old joint
  cases a
  · exact ⟨le_rfl, sub_self _ |>.le⟩
  let g := overlapPrice R risk t x w - admissionSaving rate risk x w
  let d := 2 * peerPrice R w * risk * x * t
  have hd : 0 ≤ d :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (peerPrice_nonneg R c)) hk) hx) ht
  have he : joint = max 0 (g + d) := by
    change max 0 (dependentOverlapPrice R risk t x w - admissionSaving rate risk x w) = _
    unfold g d
    rw [dependentOverlapPrice_eq, overlapPrice_eq]
    congr 1
    ring
  rw [he]
  change max 0 g ≤ max 0 (g + d) ∧ max 0 (g + d) - max 0 g ≤ d
  exact ⟨max_le_max le_rfl (le_add_of_nonneg_right hd), sub_le_iff_le_add'.mpr
    (max_le (add_nonneg (le_max_left ..) hd) (add_le_add (le_max_right ..) le_rfl))⟩

/-- The implemented decision minimizes regret under the additive forecast.
At the same peer limit, its excess over the better bit under arbitrary
dependence is bounded by the increase in its own projected loss. -/
theorem admissionOffer_decisionGap (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    let w := EvalWeights.ofWeights c
    let old := max 0 (admissionSwitchUpper R a dep.rate kn.syncRisk t x w)
    let joint := fun bit => dependentRegret R bit dep.rate kn.syncRisk t x w
    max 0 (joint a - joint (!a)) ≤ joint a - old ∧
      joint a - old ≤ (if a then 2 * peerPrice R w * kn.syncRisk * x * t else 0) := by
  intro t w old joint
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  have h (bit : Bool) := dependentRegret_bounds (R := R) c bit dep.rate hk.syncRisk_nonneg ht hx
  have hmin := (admissionOffer_regret dep la c hk hm st dst now ho hx).2 (!a)
  exact ⟨max_le (sub_nonneg.mpr (h a).1)
    (sub_le_sub_left (hmin.trans (h (!a)).1) _), (h a).2⟩

section Frame
variable (w : World H R) (f : Fin R → ℕ → Option ℝ) (r : Fin R) (i : ℕ)

omit [DecidableEq H] in
private theorem incident_pairs :
    (∑ j ∈ univ.erase r, w.pairCost f r j i) =
      ∑ p ∈ (univ.filter (fun p : Fin R × Fin R => p.1 < p.2)).filter
        (fun p => p.1 = r ∨ p.2 = r), w.pairCost f p.1 p.2 i := by
  refine sum_bij (fun j _ => if r < j then (r,j) else (j,r)) ?_ ?_ ?_ ?_
  · intro j hj
    have hn := (mem_erase.mp hj).1
    split
    · next h => simp [h]
    · next h => simp [lt_of_le_of_ne (not_lt.mp h) hn]
  · intro j _ k _ h
    split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind
  · rintro ⟨a,b⟩ hab
    simp only [mem_filter,mem_univ,true_and] at hab
    obtain ⟨hlt, rfl | rfl⟩ := hab
    · exact ⟨b, mem_erase.mpr ⟨hlt.ne',mem_univ _⟩, ite_eq_left hlt⟩
    · exact ⟨a, mem_erase.mpr ⟨hlt.ne,mem_univ _⟩, ite_eq_right hlt.not_gt⟩
  · intro j _
    split
    · rfl
    · dsimp only
      unfold World.pairCost
      cases w.playTime f r i <;> cases w.playTime f j i <;> try rfl
      exact congrArg ENNReal.ofReal (by ring)

omit [DecidableEq H] in
/-- Exact marginal synchronization cost of adding a speaker while
holding all other crossings fixed. This deletion is accounting only.
It need not be a feasible sender action. -/
theorem syncCost_without_speaker :
    w.syncCost f i = w.syncCost (Function.update f r (fun _ => none)) i +
      ((R : ℝ≥0∞)^2)⁻¹ * ∑ j ∈ univ.erase r, w.pairCost f r j i := by
  let g := Function.update f r (fun _ => none)
  have hr : w.playTime g r i = none := playTime_eq_none_of_not_covers w g r i
    (fun k => by simp [Covers, g])
  have he (j : Fin R) (hj : j ≠ r) : w.playTime g j i = w.playTime f j i := by
    simp only [World.playTime, g, Function.update_of_ne hj]
  rw [World.syncCost,World.syncCost,incident_pairs,← mul_add]
  conv_rhs => rhs; rhs; rw [sum_filter]
  rw [← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun p _ => ?_)
  change w.pairCost f p.1 p.2 i = w.pairCost g p.1 p.2 i + _
  split
  · next h =>
      rcases h with h|h
      · simp [World.pairCost, h, hr]
      · simp [World.pairCost, h, hr]
  · next h =>
      rw [add_zero, World.pairCost, World.pairCost, he p.1 (fun e => h (.inl e)),
        he p.2 (fun e => h (.inr e))]

/-- Charge per offered speaker, before the outer average over R.
An absent crossing contributes zero, exactly as in World.syncCost. -/
def marginalSync : ℝ :=
  (c.sync : ℝ) / R * ∑ j ∈ univ.erase r, (w.pairCost f r j i).toReal

/-- Excess over the squared separation in the clock proxy. In particular,
timing revisions, host drift and device errors can make it positive.
No assertion about their magnitude is needed. -/
def separationExcess (risk t x : ℝ) : ℝ :=
  (c.sync : ℝ) / R * ∑ j ∈ univ.erase r,
    max 0 ((w.pairCost f r j i).toReal - risk * (x^2 + t^2))

omit [DecidableEq H] in
theorem marginalSync_le (risk t x : ℝ) :
    marginalSync c w f r i ≤ overlapPrice R risk t x (EvalWeights.ofWeights c) +
      separationExcess c w f r i risk t x := by
  let a := risk * (x^2 + t^2)
  have hR : 1 ≤ R := Nat.succ_le_of_lt (Nat.zero_le r.val |>.trans_lt r.isLt)
  have hc : (c.sync : ℝ) / R * ∑ _j ∈ univ.erase r, a =
      overlapPrice R risk t x (EvalWeights.ofWeights c) := by
    rw [overlapPrice_eq, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ r),
      card_univ, Fintype.card_fin]
    change (c.sync : ℝ) / R * (↑(R-1 : ℕ) * a) =
      c.sync * (↑(R-1 : ℕ) / ↑(max 1 R)) * a
    rw [max_eq_right hR]
    ring
  rw [← hc, marginalSync, separationExcess, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_)
    (div_nonneg c.sync.coe_nonneg (Nat.cast_nonneg _))
  exact sub_le_iff_le_add'.mp (le_max_right ..)

omit [DecidableEq H] in
/-- Replacing the proxy pair cost by the actual fixed-frame marginal
charges the excess only for an admitted offer. The gain from reversing
a rejection can only decrease when a peer is heard. Other changes to
the continuation still enter admissionPrediction_error. -/
theorem admissionSwitch_frame_le (ready : Bool) (rate risk t x : ℝ) :
    let hi := admissionSaving rate risk x (EvalWeights.ofWeights c)
    let cost := marginalSync c w f r i
    (if ready then cost - hi else hi - cost) ≤
      admissionSwitchUpper R ready rate risk t x (EvalWeights.ofWeights c) +
        (if ready then separationExcess c w f r i risk t x else 0) := by
  intro hi cost
  cases ready
  · change hi - cost ≤ hi + 0
    rw [add_zero]
    exact sub_le_self _ (mul_nonneg (div_nonneg c.sync.coe_nonneg (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
  · change cost - hi ≤ overlapPrice R risk t x (EvalWeights.ofWeights c) - hi + _
    rw [sub_add_eq_add_sub]
    exact sub_le_sub (marginalSync_le c w f r i risk t x) le_rfl

omit [DecidableEq H] in
/-- Restore the group normalization. Even if the offered speaker
and radius are chosen after seeing the frame, the excess consumes
at most the realized sync charge. -/
theorem separationExcess_le (risk t x : ℝ) (hrisk : 0 ≤ risk) :
    ENNReal.ofReal (separationExcess c w f r i risk t x) / R ≤
      c.sync * w.syncCost f i := by
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  have h : ENNReal.ofReal (separationExcess c w f r i risk t x) ≤
      c.sync / (R : ℝ≥0∞) * ∑ j ∈ univ.erase r, w.pairCost f r j i := by
    rw [separationExcess, ENNReal.ofReal_mul (div_nonneg c.sync.coe_nonneg hr.le),
      ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left ..)]
    refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
    exact (ENNReal.ofReal_le_ofReal (max_le ENNReal.toReal_nonneg
      (sub_le_self _ (mul_nonneg hrisk (add_nonneg (sq_nonneg _) (sq_nonneg _)))))).trans
        ENNReal.ofReal_toReal_le
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [syncCost_without_speaker w f r i]
  refine le_trans ?_ (mul_le_mul_right (le_add_left le_rfl) _)
  simp only [div_eq_mul_inv, ENNReal.inv_pow]
  exact le_of_eq (by ring)


end Frame


/-- Worst local regret at the common cutoff, including rejected offers. -/
def admissionPeak (kn : TightKnobs ℝ) : ℝ :=
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  max 0 (admissionSwitchUpper R true dep.rate kn.syncRisk t t (EvalWeights.ofWeights c))

omit [DecidableEq H] in
theorem admissionPeak_le (hk : TightKnobsValid kn) (hm : 0 < c.missed) :
    admissionPeak dep la c kn ≤ (c.missed : ℝ) * dep.rate := by
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  let w := EvalWeights.ofWeights c
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  have hu := ((tightParams_syncBudget_iff dep la c hk hm ht).mp le_rfl).1
  have hz := (admissionMargin_iff dep la c hk hm ht hu).mp le_rfl
  refine max_le (mul_nonneg hm.le dep.rate_pos.le) ?_
  refine le_trans (b := admissionSwitchUpper R false dep.rate kn.syncRisk t t w) ?_ ?_
  · rw [admissionSwitchUpper_eq, admissionSwitchUpper_eq]
    exact sub_le_sub_left (neg_le_self hz) _
  · exact sub_le_self _ (mul_nonneg ht (add_nonneg c.latency.coe_nonneg
      (mul_nonneg (mul_nonneg hk.syncRisk_nonneg c.tracking.coe_nonneg) ht)))

theorem admissionOffer_le_peak (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    admissionSwitchUpper R a dep.rate kn.syncRisk t x (EvalWeights.ofWeights c) ≤
      admissionPeak dep la c kn := by
  intro t
  obtain ⟨_,hu,hbit,_⟩ := admissionOffer_eq _ _ _ _ ho
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  refine le_trans ?_ (le_max_right ..)
  cases a
  · have h : t < x := lt_of_not_ge (mt hbit.mpr Bool.false_ne_true)
    have tie : admissionSwitchUpper R false dep.rate kn.syncRisk t t (EvalWeights.ofWeights c) =
        admissionSwitchUpper R true dep.rate kn.syncRisk t t (EvalWeights.ofWeights c) := by
      rw [admissionSwitchUpper_eq,admissionSwitchUpper_eq,boundary_tie dep la c hk hm hu h]
      simp
    exact (saving_anti dep c hk ht h.le).trans_eq tie
  · have h := hbit.mp rfl
    exact sub_le_sub (overlap_mono c hk.syncRisk_nonneg ht le_rfl hx h) (saving_anti dep c hk hx h)

/-- On acceptance, reversing the bit pays the no-overlap savings.
Doubling the original pair price covers the wider price, with slack
equal to the price of the squared difference of the two radii. A
decline remains a minimizer when only acceptance becomes dearer. -/
theorem admissionOffer_decisionBound (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    let w := EvalWeights.ofWeights c
    let joint := fun bit => dependentRegret R bit dep.rate kn.syncRisk t x w
    let regret := max 0 (admissionSwitchUpper R a dep.rate kn.syncRisk t x w)
    max 0 (joint a - joint (!a)) ≤ if a then 2 * regret else 0 := by
  intro t w joint regret
  cases a
  · have h := admissionOffer_decisionGap dep la c hk hm st dst now ho hx
    exact h.1.trans h.2
  let hi := admissionSaving dep.rate kn.syncRisk x w
  let pair := overlapPrice R kn.syncRisk t x w
  have hprice : dependentOverlapPrice R kn.syncRisk t x w ≤ 2 * pair := by
    have hp := mul_nonneg (peerPrice_nonneg R c) hk.syncRisk_nonneg
    unfold pair
    rw [dependentOverlapPrice_eq, overlapPrice_eq]
    have h : 0 ≤ peerPrice R w * kn.syncRisk * (t - x)^2 := mul_nonneg hp (sq_nonneg _)
    linarith only [h]
  change max 0 (max 0 (dependentOverlapPrice R kn.syncRisk t x w - hi) - max 0 hi) ≤
    2 * max 0 (pair - hi)
  have hz : 0 ≤ 2 * max 0 (pair - hi) := mul_nonneg (by norm_num) (le_max_left ..)
  refine max_le hz (sub_le_iff_le_add.mpr (max_le (add_nonneg hz (le_max_left ..)) ?_))
  linarith only [hprice, le_max_right (0 : ℝ) hi, le_max_right (0 : ℝ) (pair - hi)]

/-- The proxy regret is at most the offered clock's own variance price.
On an acceptance, the savings already cover the peer's share at the
cutoff. Above the cutoff the regret cannot exceed its value there. -/
theorem admissionOffer_le_radius (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    let w := EvalWeights.ofWeights c
    max 0 (admissionSwitchUpper R a dep.rate kn.syncRisk t x w) ≤
      peerPrice R w * kn.syncRisk * min (x^2) (t^2) := by
  intro t w
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  have hu := ((tightParams_syncBudget_iff dep la c hk hm ht).mp le_rfl).1
  have hsave : peerPrice R w * kn.syncRisk * t^2 ≤
      admissionSaving dep.rate kn.syncRisk t w := by
    have h := (admissionMargin_iff dep la c hk hm ht hu).mp le_rfl
    change 0 ≤ admissionSaving dep.rate kn.syncRisk t w -
      overlapPrice R kn.syncRisk t t w / (1 + 1) at h
    rw [overlapPrice_eq] at h
    refine le_trans ?_ (sub_nonneg.mp h)
    exact le_of_eq (by ring)
  have hsmall (y : ℝ) (hy : 0 ≤ y) (hyt : y ≤ t) :
      max 0 (admissionSwitchUpper R true dep.rate kn.syncRisk t y w) ≤
        peerPrice R w * kn.syncRisk * y^2 := by
    refine max_le (mul_nonneg (mul_nonneg (peerPrice_nonneg R c)
      hk.syncRisk_nonneg) (sq_nonneg _)) ?_
    change overlapPrice R kn.syncRisk t y w - admissionSaving dep.rate kn.syncRisk y w ≤ _
    rw [overlapPrice_eq, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
    exact sub_le_iff_le_add.mpr (add_le_add le_rfl
      (hsave.trans (saving_anti dep c hk hy hyt)))
  by_cases h : x ≤ t
  · have ha : a = true := (admissionOffer_eq _ _ _ _ ho).2.2.1.mpr h
    rw [ha, min_eq_left (pow_le_pow_left₀ hx h 2)]
    exact hsmall x hx h
  rw [min_eq_right (pow_le_pow_left₀ ht (le_of_not_ge h) 2)]
  exact (max_le (le_max_left ..)
    (admissionOffer_le_peak dep la c hk hm st dst now ho hx)).trans (hsmall t ht le_rfl)

variable [pop : WorldPrior ℝ]

/-- The same admission controls every transmitted copy and repair
after bandwidth gating. The state used by the evaluator includes the
new deadline and send log. Neither changes the bit on those packets. -/
theorem admission_packet (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (report : ℝ)
    {dst : H} {a fresh : Bool} {x cap target : ℝ} {b first : ℕ}
    {info : AlgSyncInfo R ℝ} {code : Option (ℕ × ℕ)}
    (ho : admissionOffer tp
      (stepHost cfg tp cfg.sender st ⟨now,.handed frames report⟩).1 dst now = some (a,x))
    (hs : (dst,.audio b first cap target fresh info,code) ∈
      (stepHost cfg tp cfg.sender st ⟨now,.handed frames report⟩).2.sends) :
    info.ready = a := by
  have ha := (admissionOffer_eq _ _ _ _ ho).1
  unfold stepHost at hs
  dsimp only at hs
  have h := gateOutbound_mem' hs
  rcases List.mem_append.mp h with hm | hc
  · obtain ⟨packet,hp,he⟩ := List.mem_map.mp hm
    rw [ite_eq_left rfl] at hp
    unfold stepHanded at hp
    dsimp only at hp
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hp
    split at hd
    · cases hd
    obtain ⟨_,_,_,rfl⟩ := capturePacket hd
    simp only [Prod.mk.injEq, AlgMsg.audio.injEq] at he
    obtain ⟨rfl,⟨_,_,_,_,_,rfl⟩,_⟩ := he
    simp only [stepHost, stepHanded] at ha
    exact ha
  · cases hc

/-- The local alternative and the largest signed gain from switching
in the proxy, per exposed speaker-second. The action depends only on the sender's local history.
If there is no eligible estimate or no packet to change, the two actions
are identical. With zero miss price the gate is a horizon check, so
a negative predicted disadvantage earns no credit in the proof. -/
def admissionAlternative (kn : TightKnobs ℝ) (r : Fin R)
    (v : List (Event H R (AlgMsg H R ℝ × CodedSend))) :
    CodedAction H (AlgMsg H R ℝ) × ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let (st,act) := runHostStep cfg tp dep.sender (v.map toAlgEvent)
  let encode := AlgAction.toCodedAction (DerivedParams.fecKPos tp) cfg.capBlock
  match v.getLast?.bind (fun e => admissionOffer tp st (dep.host r) e.reading) with
  | none => (encode act,0)
  | some (ready,x) =>
    let gain := admissionSwitchUpper R ready dep.rate kn.syncRisk tp.syncBudget x (EvalWeights.ofWeights c)
    (encode (setAdmission (dep.host r) (!ready) act), gain)

variable [TimingSupport pop] [Fintype H] (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ)
  (L : ℝ≥0) (n : ℕ)

include hk in
/-- Accumulate the part of the separation price outside the proxy,
selecting one speaker per capture frame. The uniform bound allows
arbitrary correlations with the active receiver and its estimates.
It is already included in the timing bill and must not be added again. -/
theorem separationExcess_rate (pairs : ℕ) (hR : 0 < R)
    (pick : UnifiedSpace H R → ℕ → Fin R) (radius : UnifiedSpace H R → ℕ → ℝ) :
    let tp := tightParamsOfDeployment dep la c kn
    let sync := syncMeanSq (AlgConfig.ofDeployment dep) tp (EvalWeights.ofWeights c) Real.pi pairs
    longRun (fun T => ∫⁻ p,
      let w := unifiedWorld dep p
      let f := (unifiedTightSolution dep la c kn).plays w la
      w.accruedFrames (fun i => ENNReal.ofReal (separationExcess c w f (pick p i) i
        kn.syncRisk tp.syncBudget (radius p i)) / R) T ∂unifiedMeasure) ≤
      c.sync * ENNReal.ofReal (min (sync false) (sync true)) := by
  intro tp sync
  have h := (admittedSync_charge dep la c hk pairs hR).bound
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.coe_ne_top _).trans
    (mul_le_mul_right h (c.sync : ℝ≥0∞)))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun p => ?_
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  have he := w.accruedFrames_weighted c.sync 0 (w.syncCost f) (w.syncCost f) T
  simp only [zero_mul,add_zero] at he
  exact (w.accruedFrames_mono (fun i => separationExcess_le c w f (pick p i) i
    kn.syncRisk tp.syncBudget (radius p i) hk.syncRisk_nonneg) T).trans_eq he.symm


local notation "livePolicy" => live dep la c hk
local notation "viewAt" => handoverView dep la c hk b

/-- All feasible prescriptions which may change only this host's
admission at this handover. Membership in Policy still requires
measurability, the bandwidth and playback contracts and causality.
There is no splicing on a set of hidden world states. -/
def admissionOnly (τ : Policy dep la c kn) : Prop :=
  before dep la c hk b τ ∧ ∀ p, τ.val dep.sender (viewAt p) =
      (livePolicy).val dep.sender (viewAt p) ∨
    τ.val dep.sender (viewAt p) =
      (admissionAlternative dep la c kn r (viewAt p)).1

def admissionValue : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : admissionOnly dep la c hk r b τ, price dep la c L n τ.val

def admissionLoss : ℝ≥0∞ :=
  chosenValue dep la c L n hk b - admissionValue dep la c hk r b L n

def otherSenderLoss : ℝ≥0∞ :=
  admissionValue dep la c hk r b L n - value dep la c L n hk b

theorem admission_order :
    value dep la c L n hk b ≤ admissionValue dep la c hk r b L n ∧
    admissionValue dep la c hk r b L n ≤ chosenValue dep la c L n hk b := by
  constructor
  · exact le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h.1 le_rfl)
  · refine le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le ?_ le_rfl)
    exact ⟨h.1,fun p => Or.inl (h.2 p)⟩

/-- Only one host at a time. Summing this split independently over
speakers could double count feedback or shared-host decisions. -/
theorem senderLoss_eq_admission :
    senderLoss dep la c L n hk b =
      admissionLoss dep la c hk r b L n + otherSenderLoss dep la c hk r b L n := by
  obtain ⟨h₁,h₂⟩ := admission_order dep la c hk r b L n
  exact (tsub_add_tsub_cancel h₂ h₁).symm

/-- Even if the number of handovers grows arbitrarily fast, the sum
of the exact admission losses pays at most one normalized horizon cap.
The host selection here is fixed before observing a draw. -/
theorem admission_sum_le (pick : ℕ → Fin R) (B : ℕ) :
    (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) ≤ cap dep c L := by
  refine le_trans ?_ ((value_order dep la c L n hk B).2.2.2.trans (price_le_cap ..))
  rw [← telescope dep la c L n hk B]
  refine le_add_left (sum_le_sum fun j _ => ?_)
  rw [senderLoss_eq_admission dep la c hk (pick j)]
  exact le_add_right (le_add_right le_rfl)

/-- Let z be the posterior saving from changing the action and m the
predicted cost of that change. Only an underestimate of z can hide an
improvement. With a strictly positive margin, the one-sided error
enters quadratically. At a tie use the linear price. A nonpositive
posterior saving incurs no loss, including an ineffective switch. -/
def switchError (m z : ℝ) : ℝ :=
  let err := max 0 (z + m)
  if z ≤ 0 then 0 else if 0 < m then min err (err^2 / (4*m)) else err

omit pop in
theorem switchError_bounds {m : ℝ} (hm : 0 ≤ m) (z : ℝ) :
    max 0 z ≤ switchError m z ∧ switchError m z ≤ max 0 (z+m) := by
  have h : max 0 z ≤ max 0 (z+m) := max_le_max le_rfl (le_add_of_nonneg_right hm)
  unfold switchError
  dsimp only
  split
  next hz => exact ⟨max_le le_rfl hz,le_max_left ..⟩
  split
  next hp =>
    refine ⟨le_min h (max_le (by positivity) ?_), min_le_left ..⟩
    rw [le_div_iff₀ (by positivity : 0 < 4*m)]
    have he : z + m ≤ max 0 (z+m) := le_max_right ..
    nlinarith only [sq_nonneg (max 0 (z+m) - 2*m),mul_le_mul_of_nonneg_right he hm]
  exact ⟨h,le_rfl⟩

/-- Credit a harmful switch on the very same pair of policies before
taking the positive part. Each candidate can still choose the events
on which it changes the bit from its own local information. -/
def switchCharge (m z : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (switchError (m p) (z p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

omit [Fintype H] [DecidableEq H] pop in
theorem signed_mean {z : UnifiedSpace H R → ℝ} (hi : Integrable z unifiedMeasure) :
    ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) =
      (∫⁻ p, ENNReal.ofReal (max 0 (z p)) ∂unifiedMeasure) -
        ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure := by
  have hp : Integrable (fun p => max 0 (z p)) unifiedMeasure :=
    (integrable_const (0 : ℝ)).sup hi
  have hn : Integrable (fun p => max 0 (-z p)) unifiedMeasure :=
    (integrable_const (0 : ℝ)).sup hi.neg
  have he : (∫ p, z p ∂unifiedMeasure) = (∫ p, max 0 (z p) ∂unifiedMeasure) -
      ∫ p, max 0 (-z p) ∂unifiedMeasure := by
    rw [← integral_sub hp hn]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      change z p = max 0 (z p) - max 0 (-z p)
      rcases le_total 0 (z p) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg])
  have hn0 : 0 ≤ ∫ p, max 0 (-z p) ∂unifiedMeasure := integral_nonneg fun p => le_max_left ..
  rw [he, ENNReal.ofReal_sub _ hn0,
    ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun _ => le_max_left ..),
    ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall fun _ => le_max_left ..)]

omit [Fintype H] [DecidableEq H] pop in
/-- At zero predicted margin the correction is exact. At positive
margins it adds no more than the original one-sided allowance. -/
theorem switchCharge_bounds (m z : UnifiedSpace H R → ℝ)
    (hm : ∀ p, 0 ≤ m p) (hi : Integrable z unifiedMeasure) :
    ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) ≤ switchCharge m z ∧
    switchCharge m z ≤ ∫⁻ p, ENNReal.ofReal (switchError (m p) (z p)) ∂unifiedMeasure := by
  rw [signed_mean hi]
  exact ⟨tsub_le_tsub (lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (switchError_bounds (hm p) (z p)).1) le_rfl, tsub_le_self⟩

omit [Fintype H] [DecidableEq H] pop in
/-- A decision that occurs only on some histories need only pay for
its confidence on those histories. Keep both signs of the posterior. -/
theorem switchCharge_le_expected (m z : UnifiedSpace H R → ℝ)
    (hm : ∀ p, 0 ≤ m p) (hi : Integrable z unifiedMeasure)
    {budget : UnifiedSpace H R → ℝ} (hb : ∀ p, 0 ≤ budget p) (h : ∀ p, m p ≤ budget p) :
    switchCharge m z ≤ ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) +
      ∫⁻ p, ENNReal.ofReal (budget p) ∂unifiedMeasure := by
  rw [signed_mean hi, switchCharge, tsub_le_iff_right, add_right_comm]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)
  have hpos : AEMeasurable (fun p => ENNReal.ofReal (max 0 (z p))) unifiedMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((integrable_const (0 : ℝ)).sup hi).aemeasurable
  rw [← lintegral_add_left' hpos]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_add (le_max_left ..) (hb p)]
  exact ENNReal.ofReal_le_ofReal ((switchError_bounds (hm p) (z p)).2.trans
    (max_le (add_nonneg (le_max_left ..) (hb p)) (add_le_add (le_max_right ..) (h p))))

omit [Fintype H] [DecidableEq H] pop in
theorem switchCharge_le (m z : UnifiedSpace H R → ℝ)
    (hm : ∀ p, 0 ≤ m p) (hi : Integrable z unifiedMeasure)
    {budget : ℝ} (hb : 0 ≤ budget) (h : ∀ p, m p ≤ budget) :
    switchCharge m z ≤ ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) + ENNReal.ofReal budget := by
  simpa only [lintegral_const, measure_univ, mul_one] using
    switchCharge_le_expected m z hm hi (budget := fun _ => budget) (fun _ => hb) h

omit [Fintype H] [DecidableEq H] pop in
theorem switchCharge_zero (z : UnifiedSpace H R → ℝ) (hi : Integrable z unifiedMeasure) :
    switchCharge (fun _ => 0) z = ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) := by
  rw [signed_mean hi]
  have hz (x : ℝ) : switchError 0 x = max 0 x := by
    obtain ⟨h₁,h₂⟩ := switchError_bounds (le_refl 0) x
    exact le_antisymm (by simpa only [add_zero] using h₂) h₁
  simp only [switchCharge,hz]

/-- Full-history and bounded-state posteriors have the same mean.
Use either to price a fixed pair of complete continuations. -/
theorem price_sub_le_switchError (π τ : Policy dep la c kn)
    (m : UnifiedSpace H R → ℝ) (hm : ∀ p, 0 ≤ m p) :
    price dep la c L n π.val - price dep la c L n τ.val ≤
      min (switchCharge m (bayes dep la c L n hk b π τ).readout)
        (switchCharge m (stateBayes dep la c L n hk b π τ).readout) := by
  rw [price_sub]
  refine le_min ?_ ?_
  · rw [← integral_condExp (information_le dep la c hk b)]
    exact (switchCharge_bounds m _ hm
      ((bayes dep la c L n hk b π τ).square.integrable (by norm_num))).1
  · rw [← integral_condExp ((memory_le dep la c hk b).trans (information_le dep la c hk b))]
    exact (switchCharge_bounds m _ hm
      ((stateBayes dep la c L n hk b π τ).square.integrable (by norm_num))).1

/-- Exposure converts a per-speaker-second price into a contribution
to the horizon average. Limit forecast confidence to the missed-output
price over that exposure. This only limits the approximation in the proof.
The decision and the five realized costs retain their original prices. -/
def admissionPrediction (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : ℝ :=
  if τ.val dep.sender (viewAt p) = (livePolicy).val dep.sender (viewAt p) then 0
  else exposure * min (max 0 (-(admissionAlternative dep la c kn r (viewAt p)).2)) (c.missed * dep.rate)

theorem admissionPrediction_nonneg (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : 0 ≤ admissionPrediction dep la c hk r b exposure τ p := by
  unfold admissionPrediction
  split
  · exact le_rfl
  exact mul_nonneg exposure.coe_nonneg (le_min (le_max_left ..)
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))

theorem admissionPrediction_le (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : admissionPrediction dep la c hk r b exposure τ p ≤
      exposure * ((c.missed : ℝ) * dep.rate) := by
  unfold admissionPrediction
  split
  · exact mul_nonneg exposure.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  exact mul_le_mul_of_nonneg_left (min_le_right ..) exposure.coe_nonneg

/-- The largest signed gain from changing this particular decision
inside the local timing model. No exposure if the actions coincide. -/
def admissionProxyGain (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : ℝ :=
  if τ.val dep.sender (viewAt p) = (livePolicy).val dep.sender (viewAt p) then 0
  else exposure * (admissionAlternative dep la c kn r (viewAt p)).2

open Unisono.Spec.Streaming.RunMeasurable

omit pop [Fintype H] [DecidableEq H] in
private theorem measurable_switchUpper (k t : ℝ) (bit : Bool) :
    Measurable fun x : ℝ =>
      admissionSwitchUpper R bit dep.rate k t x (EvalWeights.ofWeights c) := by
  have hs : Measurable fun x : ℝ => admissionSaving dep.rate k x (EvalWeights.ofWeights c) :=
    measurable_const.sub (measurable_id.mul (measurable_const.add (measurable_const.mul measurable_id)))
  cases bit
  · exact hs
  have hp : Measurable fun x : ℝ => overlapPrice R k t x (EvalWeights.ofWeights c) := by
    simp_rw [overlapPrice_eq]
    exact measurable_const.mul (measurable_const.mul
      ((measurable_id.pow_const 2).add_const (t^2)))
  exact hp.sub hs

omit pop [Fintype H] in
private theorem measurable_offerValue [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] (tp : DerivedParams ℝ) (dst : H)
    (gain : Bool → ℝ → ℝ) (hg : ∀ bit, Measurable (gain bit))
    {st : Ω → AlgState H R ℝ} {now : Ω → ℝ} (hs : Measurable st) (hn : Measurable now) :
    Measurable fun x => (admissionOffer tp (st x) dst (now x)).elim 0 fun u =>
      gain u.1 u.2 := by
  let value (z : Bool × ℝ) := if z.1 = true ∧ z.2 ≤ tp.knobs.maxLat then
      if z.2 ≤ tp.syncBudget then gain true z.2 else gain false z.2
    else 0
  have hv : Measurable value := Measurable.ite
    (((measurableSet_singleton true).preimage measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
    (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      ((hg true).comp measurable_snd) ((hg false).comp measurable_snd)) measurable_const
  have hm := measurable_option_elim (g := fun _ => (0 : ℝ)) (h := fun _ => value)
    measurable_const (hv.comp measurable_snd) (measurable_clockEstimate tp dst hs hn)
  convert hm using 1
  funext x
  unfold admissionOffer
  cases he : lookupEdge (st x).edges dst with
  | none => rfl
  | some e =>
    have hle (a b : ℝ) : AlgScalar.le a b = decide (a ≤ b) := rfl
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.elim_some, guard,
      value, hle, Bool.and_eq_true, decide_eq_true_eq]
    split
    · by_cases h : edgeRadius tp e (now x) ≤ tp.syncBudget <;> simp only [h, ↓reduceIte] <;> rfl
    rfl

omit [TimingSupport pop] [Fintype H] in
private theorem measurable_handoverOffer [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    (kn : TightKnobs ℝ) (r : Fin R) (f : Bool → ℝ → ℝ) (hf : ∀ bit, Measurable (f bit)) :
    Measurable fun v : List (Event H R (AlgMsg H R ℝ × CodedSend)) =>
      let tp := tightParamsOfDeployment dep la c kn
      let st := runTightHost (AlgConfig.ofDeployment dep) tp dep.sender (v.map toAlgEvent)
      let offer := v.getLast?.bind fun e => admissionOffer tp st (dep.host r) e.reading
      offer.elim 0 fun u => f u.1 u.2 := by
  let E := Event H R (AlgMsg H R ℝ × CodedSend)
  let tp := tightParamsOfDeployment dep la c kn
  let cfg := AlgConfig.ofDeployment dep
  let st (v : List E) := runTightHost cfg tp dep.sender (v.map toAlgEvent)
  have hs : Measurable st := measurable_tightState cfg tp dep.sender
  have hr : Measurable fun e : E => e.reading := (comap_measurable _).fst
  have hl : Measurable fun v : List E => v.getLast? := by
    simp_rw [List.getLast?_eq_getElem?]
    exact measurable_list_getElem? measurable_id
      ((measurable_list_length measurable_id).sub_const 1)
  let gain (v : List E) (e : E) :=
    (admissionOffer tp (st v) (dep.host r) e.reading).elim 0 fun u => f u.1 u.2
  have hg : Measurable (Function.uncurry gain) := measurable_offerValue tp (dep.host r) f hf
    (hs.comp measurable_fst) (hr.comp measurable_snd)
  convert measurable_option_elim (g := fun _ => (0 : ℝ)) measurable_const hg hl using 1
  funext v
  cases v.getLast? <;> rfl

omit [TimingSupport pop] [Fintype H] in
private theorem measurable_alternative [MeasurableSpace H] [DiscreteMeasurableSpace H] [Countable H]
    (kn : TightKnobs ℝ) (r : Fin R) :
    Measurable fun v => (admissionAlternative dep la c kn r v).2 := by
  let tp := tightParamsOfDeployment dep la c kn
  let gain := fun bit x => admissionSwitchUpper R bit dep.rate kn.syncRisk tp.syncBudget x
    (EvalWeights.ofWeights c)
  convert measurable_handoverOffer dep la c kn r gain
    (fun _ => measurable_switchUpper dep c _ _ _) using 1
  funext v
  unfold admissionAlternative
  dsimp only [runTightHost]
  cases v.getLast?.bind (fun e => admissionOffer (tightParamsOfDeployment dep la c kn)
    (runHostStep (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
      dep.sender (v.map toAlgEvent)).1 (dep.host r) e.reading) <;> rfl

/-- Worst loss from this particular clock offer inside the timing model.
The value is zero when the estimate is absent or changing the bit
cannot help at any price in the interval. -/
def offerRegret (p : UnifiedSpace H R) : ℝ :=
  max 0 (admissionAlternative dep la c kn r (viewAt p)).2

/-- Only events already available to the sender enter this allowance. -/
theorem offerRegret_observable :
    Measurable[information dep la c hk b] (offerRegret dep la c hk r b) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_const.max ((measurable_alternative dep la c kn r).comp
    (comap_measurable (viewAt)))

private theorem offerRegret_measurable : Measurable (offerRegret dep la c hk r b) :=
  (offerRegret_observable dep la c hk r b).mono (information_le dep la c hk b) le_rfl

/-- The local regret averaged over the full prior. An eligible
estimate can be counted even if no packet needs changing. -/
def admissionAllowance : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (offerRegret dep la c hk r b p) ∂unifiedMeasure

/-- Replay the actual sender up to this handover, using just its local view. -/
def handoverOffer (p : UnifiedSpace H R) : Option (Bool × ℝ) :=
  let tp := tightParamsOfDeployment dep la c kn
  let v := viewAt p
  let st := runTightHost (AlgConfig.ofDeployment dep) tp dep.sender (v.map toAlgEvent)
  v.getLast?.bind fun e => admissionOffer tp st (dep.host r) e.reading

private theorem handoverOffer_nonneg (p : UnifiedSpace H R) {a : Bool} {x : ℝ}
    (ho : handoverOffer dep la c hk r b p = some (a,x)) :
    0 ≤ x := by
  obtain ⟨ev,_,he⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨e,hl,hr⟩ := (admissionOffer_eq _ _ _ _ he).2.2.2
  have hinv := tightSyncInv_run dep la c hk p la (handoverStep dep la c hk p b + 1)
  have hn : 0 ≤ e.minRtt := (hinv.edges_good _ e hl).1.2.1
  rw [hr]
  exact add_nonneg (mul_nonneg (by
    change 0 ≤ ((1:ℤ):ℝ) / ((2:ℕ):ℝ)
    norm_num) hn) (abs_nonneg _)

/-- Extra forecast loss on this same offer. There is no increase on a
decline, an expired estimate, or an acceptance profitable at both endpoints. -/
def dependenceIncrement (p : UnifiedSpace H R) : ℝ :=
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  let w := EvalWeights.ofWeights c
  (handoverOffer dep la c hk r b p).elim 0 fun u =>
    dependentRegret R u.1 dep.rate kn.syncRisk t u.2 w -
      max 0 (admissionSwitchUpper R u.1 dep.rate kn.syncRisk t u.2 w)

/-- On every history the increase is bounded by the cross term at
the cutoff. The actual estimate must be inside the cutoff to incur it. -/
theorem dependenceIncrement_bounds (p : UnifiedSpace H R) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    0 ≤ dependenceIncrement dep la c hk r b p ∧
      dependenceIncrement dep la c hk r b p ≤
        2 * peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk * t^2 := by
  intro t
  have hp := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (peerPrice_nonneg R c)) hk.syncRisk_nonneg
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  unfold dependenceIncrement
  dsimp only
  cases ho : handoverOffer dep la c hk r b p with
  | none => exact ⟨le_rfl,mul_nonneg hp (sq_nonneg _)⟩
  | some u =>
    obtain ⟨a,x⟩ := u
    have hx := handoverOffer_nonneg dep la c hk r b p ho
    have h := dependentRegret_bounds (R := R) c a dep.rate hk.syncRisk_nonneg ht hx
    refine ⟨sub_nonneg.mpr h.1,h.2.trans ?_⟩
    split
    next ha =>
      obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp ho
      rw [mul_assoc _ x t, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((admissionOffer_eq _ _ _ _ he).2.2.1.mp ha) ht) hp
    exact mul_nonneg hp (sq_nonneg _)

/-- Squared observed radius for the live handover, clipped at the common
cutoff. Ineligible offers contribute zero, including expired probes. -/
def offerRadiusSq (p : UnifiedSpace H R) : ℝ :=
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  (handoverOffer dep la c hk r b p).elim 0 fun u => min (u.2^2) (t^2)

/-- The second moment uses only the sender's available observations.
The physical propagation floor enters later, when bounding the mean. -/
theorem offerRadiusSq_observable :
    Measurable[information dep la c hk b] (offerRadiusSq dep la c hk r b) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  exact (measurable_handoverOffer dep la c kn r (fun _ x => min (x^2) (t^2))
    (fun _ => (measurable_id.pow_const 2).min measurable_const)).comp (comap_measurable viewAt)

/-- At every actual handover the implemented bit minimizes the larger
possible loss in the local clock comparison. This is precisely the
quantity integrated by admissionAllowance. Nonnegative radii follow
from the live sender's invariants, with no condition on the network. -/
theorem offerRegret_min (hm : 0 < c.missed) (p : UnifiedSpace H R) :
    let tp := tightParamsOfDeployment dep la c kn
    let v := viewAt p
    let st := runTightHost (AlgConfig.ofDeployment dep) tp dep.sender (v.map toAlgEvent)
    let offer := v.getLast?.bind fun e => admissionOffer tp st (dep.host r) e.reading
    let loss := fun bit => offer.elim 0 fun u => max 0 (admissionSwitchUpper R bit
      dep.rate kn.syncRisk tp.syncBudget u.2 (EvalWeights.ofWeights c))
    offerRegret dep la c hk r b p = min (loss false) (loss true) ∧
      offerRegret dep la c hk r b p ≤ admissionPeak dep la c kn ∧
      offerRegret dep la c hk r b p ≤
        peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk * offerRadiusSq dep la c hk r b p := by
  intro tp v st offer loss
  have hpeak : 0 ≤ admissionPeak dep la c kn := le_max_left ..
  unfold offerRegret admissionAlternative loss offerRadiusSq handoverOffer runTightHost
  dsimp only
  rw [show ((viewAt p).getLast?.bind fun e =>
      admissionOffer (tightParamsOfDeployment dep la c kn)
        (runHostStep (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
          dep.sender ((viewAt p).map toAlgEvent)).1 (dep.host r) e.reading) = offer from rfl]
  cases ho : offer with
  | none =>
    simp only [Option.elim_none, max_self, min_self, true_and, mul_zero, le_refl, and_true]
    exact hpeak
  | some u =>
    obtain ⟨a,x⟩ := u
    obtain ⟨ev,_,he⟩ := Option.bind_eq_some_iff.mp ho
    have hx := handoverOffer_nonneg dep la c hk r b p ho
    have h := (admissionOffer_regret dep la c hk hm st (dep.host r) ev.reading he hx).2
    refine ⟨le_antisymm (le_min (h false) (h true)) ?_, max_le hpeak
      (admissionOffer_le_peak dep la c hk hm st (dep.host r) ev.reading he hx),
      admissionOffer_le_radius dep la c hk hm st (dep.host r) ev.reading he hx⟩
    cases a
    · exact min_le_left ..
    exact min_le_right ..

/-- The live handover's second moment converts directly to a price.
The inequality holds under the joint law, including selection by the
actual sender, receiver traffic and stale observations. -/
theorem admissionAllowance_le_moment (hm : 0 < c.missed) :
    admissionAllowance dep la c hk r b ≤
      ENNReal.ofReal (peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk) *
        ∫⁻ p, ENNReal.ofReal (offerRadiusSq dep la c hk r b p) ∂unifiedMeasure := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (peerPrice_nonneg R c) hk.syncRisk_nonneg)]
  exact ENNReal.ofReal_le_ofReal (offerRegret_min dep la c hk r b hm p).2.2

/-- At a positive price of missed audio this costs at most the cutoff
regret times the probability that switching could have a positive gain. -/
theorem admissionAllowance_le_probability (hm : 0 < c.missed) :
    admissionAllowance dep la c hk r b ≤ ENNReal.ofReal (admissionPeak dep la c kn) *
      unifiedMeasure {p | 0 < offerRegret dep la c hk r b p} := by
  let D := {p | 0 < offerRegret dep la c hk r b p}
  have hd : MeasurableSet D :=
    measurableSet_lt measurable_const (offerRegret_measurable dep la c hk r b)
  unfold admissionAllowance
  refine (lintegral_mono (g := D.indicator (fun _ => ENNReal.ofReal (admissionPeak dep la c kn)))
    fun p => ?_).trans_eq ?_
  · by_cases h : p ∈ D
    · rw [Set.indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal (offerRegret_min dep la c hk r b hm p).2.1
    rw [ENNReal.ofReal_of_nonpos (le_of_not_gt h)]
    exact zero_le
  rw [lintegral_indicator hd, setLIntegral_const]

theorem admissionAllowance_le (hm : 0 < c.missed) :
    admissionAllowance dep la c hk r b ≤ ENNReal.ofReal (admissionPeak dep la c kn) :=
  (admissionAllowance_le_probability dep la c hk r b hm).trans
    (mul_le_of_le_one_right zero_le prob_le_one)

/-- Split the sender's second moment at the propagation ceiling. On
shorter paths use half the true round trip. On the remaining paths the
observed radius is already capped by t. The same expression works for
a local host, whose propagation time is zero. -/
def propagationMoment (kn : TightKnobs ℝ) (pairs : ℕ) : ℝ≥0∞ :=
  let g := syncBaseRttGate dep la c kn
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  ENNReal.ofReal (1 / 4) * ENNReal.ofReal (truncatedRttSqUpper Real.pi g pairs) +
    ENNReal.ofReal (t^2) * ENNReal.ofReal (forcedMuteProbUpper Real.pi g pairs)

/-- The excess squared radius is evaluated on exactly the sender's
offers. The latent propagation time is used only for the analysis. -/
def radiusInflation : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (offerRadiusSq dep la c hk r b p) -
    ENNReal.ofReal (1 / 4) * ENNReal.ofReal
      ((PathSample.baseRtt (extractHyper p.1) dep.sender (dep.host r))^2) ∂unifiedMeasure

private theorem offerRadiusSq_le (p : UnifiedSpace H R) :
    offerRadiusSq dep la c hk r b p ≤ (tightParamsOfDeployment dep la c kn).syncBudget^2 := by
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  suffices ∀ o : Option (Bool × ℝ), o.elim 0 (fun u => min (u.2^2) (t^2)) ≤ t^2 from this _
  rintro (_ | u)
  · exact sq_nonneg _
  exact min_le_right ..

private theorem radiusMoment_le (pairs : ℕ) :
    (∫⁻ p, ENNReal.ofReal (offerRadiusSq dep la c hk r b p) ∂unifiedMeasure) ≤
      propagationMoment dep la c kn pairs + radiusInflation dep la c hk r b := by
  by_cases hj : dep.sender = dep.host r
  · unfold radiusInflation
    simp [PathSample.baseRtt, hj]
  let T := fun θ : HyperSpace H R => PathSample.baseRtt (extractHyper θ) dep.sender (dep.host r)
  let g := syncBaseRttGate dep la c kn
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  let D := {θ | T θ ≤ g}
  let E := {θ | g < T θ}
  let Y := fun θ => ENNReal.ofReal (T θ ^ 2)
  let A := fun θ => ENNReal.ofReal (1 / 4) * D.indicator Y θ
  let B := E.indicator (fun _ => ENNReal.ofReal (t^2))
  have hg := syncBaseRttGate_pos dep la c hk
  have hT : Measurable T := measurable_baseRtt_hyper _ _
  have hD : MeasurableSet D := measurableSet_le hT measurable_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const hT
  have hA : Measurable A := measurable_const.mul (((hT.pow_const 2).ennreal_ofReal).indicator hD)
  have hB : Measurable B := measurable_const.indicator hE
  have hs : (∫⁻ p : UnifiedSpace H R, (A + B) p.1 ∂unifiedMeasure) ≤
      propagationMoment dep la c kn pairs := by
    rw [lintegral_unified_fst (hA.add hB)]
    simp only [Pi.add_apply]
    rw [lintegral_add_right _ hB]
    refine add_le_add ?_ ?_
    · unfold A
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((unified_baseRtt_sq_trunc_lintegral_le (R := R) hj g).trans
        (ENNReal.ofReal_le_ofReal (truncatedRttSqUpper_real g hg pairs))) _
    · unfold B
      rw [lintegral_indicator hE, setLIntegral_const]
      exact mul_le_mul_right (baseRtt_gt_prob_le (R := R) hj hg pairs) _
  refine le_trans ?_ (add_le_add hs le_rfl)
  unfold radiusInflation
  have hAB : Measurable (fun p : UnifiedSpace H R => (A + B) p.1) :=
    (hA.add hB).comp measurable_fst
  rw [← lintegral_add_left hAB]
  refine lintegral_mono fun p => ?_
  simp only [Pi.add_apply, A, B]
  by_cases h : T p.1 ≤ g
  · rw [Set.indicator_of_mem (show p.1 ∈ D from h),
      Set.indicator_of_notMem (show p.1 ∉ E from not_lt.mpr h), add_zero]
    exact le_add_tsub ..
  rw [Set.indicator_of_mem (show p.1 ∈ E from lt_of_not_ge h)]
  exact (ENNReal.ofReal_le_ofReal (offerRadiusSq_le dep la c hk r b p)).trans
    ((le_add_self).trans (le_self_add))

theorem admissionAllowance_le_propagation (hm : 0 < c.missed) (pairs : ℕ) :
    admissionAllowance dep la c hk r b ≤
      ENNReal.ofReal (peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk) *
        (propagationMoment dep la c kn pairs + radiusInflation dep la c hk r b) :=
  (admissionAllowance_le_moment dep la c hk r b hm).trans
    (mul_le_mul_right (radiusMoment_le dep la c hk r b pairs) _)

/-- Additional forecast regret of the implemented action relative to
the better of the two bits at the same peer limit. -/
def offerDecisionGap (p : UnifiedSpace H R) : ℝ :=
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  (handoverOffer dep la c hk r b p).elim 0 fun u =>
    let J := fun bit => dependentRegret R bit dep.rate kn.syncRisk t u.2 (EvalWeights.ofWeights c)
    max 0 (J u.1 - J (!u.1))

theorem offerDecisionGap_observable :
    Measurable[information dep la c hk b] (offerDecisionGap dep la c hk r b) := by
  let _ : MeasurableSpace H := ⊤
  let _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  let w := EvalWeights.ofWeights c
  let J := fun a x => dependentRegret R a dep.rate kn.syncRisk t x w
  have hm (a : Bool) : Measurable (J a) := by
    have hs : Measurable fun x : ℝ => admissionSaving dep.rate kn.syncRisk x w :=
      measurable_const.sub (measurable_id.mul (measurable_const.add (measurable_const.mul measurable_id)))
    cases a
    · exact measurable_const.max hs
    have hp : Measurable fun x : ℝ => dependentOverlapPrice R kn.syncRisk t x w := by
      simp_rw [dependentOverlapPrice_eq]
      exact measurable_const.mul (measurable_const.mul ((measurable_id.add_const t).pow_const 2))
    exact measurable_const.max (hp.sub hs)
  exact (measurable_handoverOffer dep la c kn r (fun a x => max 0 (J a x - J (!a) x))
    (fun a => measurable_const.max ((hm a).sub (hm (!a))))).comp (comap_measurable viewAt)

/-- The gap can vanish even when widening the forecast costs more.
The original sender regret bounds the avoidable part on the same offer. -/
theorem offerDecisionGap_bounds (hm : 0 < c.missed) (p : UnifiedSpace H R) :
    let gap := offerDecisionGap dep la c hk r b p
    0 ≤ gap ∧ gap ≤ dependenceIncrement dep la c hk r b p ∧
      gap ≤ 2 * offerRegret dep la c hk r b p := by
  unfold offerDecisionGap dependenceIncrement offerRegret admissionAlternative
  dsimp only
  rw [show ((viewAt p).getLast?.bind fun e =>
      admissionOffer (tightParamsOfDeployment dep la c kn)
        (runHostStep (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
          dep.sender ((viewAt p).map toAlgEvent)).1 (dep.host r) e.reading) =
          handoverOffer dep la c hk r b p from rfl]
  cases ho : handoverOffer dep la c hk r b p with
  | none => simp
  | some u =>
    obtain ⟨a,x⟩ := u
    obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp ho
    have hx := handoverOffer_nonneg dep la c hk r b p ho
    refine ⟨le_max_left .., (admissionOffer_decisionGap dep la c hk hm _ _ _ he hx).1,
      (admissionOffer_decisionBound dep la c hk hm _ _ _ he hx).trans ?_⟩
    split
    · exact le_rfl
    exact mul_nonneg (by norm_num) (le_max_left ..)

/-- One opportunity at one handover, averaged under the joint law. -/
def decisionAllowance : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (offerDecisionGap dep la c hk r b p) ∂unifiedMeasure

theorem decisionAllowance_le (hm : 0 < c.missed) :
    decisionAllowance dep la c hk r b ≤ 2 * admissionAllowance dep la c hk r b := by
  unfold admissionAllowance
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  refine lintegral_mono fun p => (ENNReal.ofReal_le_ofReal
    (offerDecisionGap_bounds dep la c hk r b hm p).2.2).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Uniform over competing policies while retaining the actual radius. -/
theorem admissionProxyGain_le (exposure : ℝ≥0)
    (τ : Policy dep la c kn) (p : UnifiedSpace H R) :
    max 0 (admissionProxyGain dep la c hk r b exposure τ p) ≤
      exposure * offerRegret dep la c hk r b p := by
  unfold offerRegret
  rw [mul_max_of_nonneg _ _ exposure.coe_nonneg, mul_zero]
  unfold admissionProxyGain
  split
  · exact max_le (le_max_left ..) (le_max_left ..)
  exact le_rfl

/-- Only a disadvantage common to both endpoints earns credit. -/
private theorem prediction_common (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) :
    admissionPrediction dep la c hk r b exposure τ p ≤
      max 0 (-admissionProxyGain dep la c hk r b exposure τ p) := by
  unfold admissionPrediction admissionProxyGain
  split
  · exact le_max_left ..
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_left ..) exposure.coe_nonneg) ?_
  rw [mul_max_of_nonneg _ _ exposure.coe_nonneg, mul_zero, mul_neg]

/-- Once the local regret has been paid, retain only the positive
shortfall in the posterior switch charge. This preserves the quadratic
discount in switchError even when the forecast favors the live bit. -/
def admissionRemainder (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) : ℝ :=
  max 0 (switchError (admissionPrediction dep la c hk r b exposure τ p) z -
    max 0 (admissionProxyGain dep la c hk r b exposure τ p))

/-- The older linear allowance charged the entire excess over the
signed forecast for a helpful switch. The remainder can only be smaller. -/
theorem admissionRemainder_le (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) :
    let g := admissionProxyGain dep la c hk r b exposure τ p
    admissionRemainder dep la c hk r b exposure τ p z ≤
      if z ≤ 0 then 0 else max 0 (z - g) := by
  intro g
  unfold admissionRemainder
  split
  next hz =>
    rw [switchError]
    dsimp only
    rw [ite_eq_left hz]
    exact max_le le_rfl (sub_nonpos.mpr (le_max_left ..))
  refine max_le (le_max_left ..) (sub_le_iff_le_add'.mpr ?_)
  have hm := prediction_common dep la c hk r b exposure τ p
  refine (switchError_bounds (admissionPrediction_nonneg dep la c hk r b exposure τ p) z).2.trans
    (max_le (add_nonneg (le_max_left ..) (le_max_left ..)) ?_)
  have hh : max 0 (-g) ≤ max 0 g - g :=
    max_le (sub_nonneg.mpr (le_max_right ..)) (by linarith only [le_max_left (0:ℝ) g])
  linarith only [hm.trans hh,le_max_right (0:ℝ) (z - g)]

/-- Widen the pair forecast on the very same handover, and only
when the alternative changes the sender's action. -/
def dependenceBudget (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : ℝ :=
  if τ.val dep.sender (viewAt p) = (livePolicy).val dep.sender (viewAt p) then 0
  else exposure * dependenceIncrement dep la c hk r b p

/-- The part of the actual remainder covered by allowing the endpoint
errors to be dependent. This is an allocation, not a causal attribution. -/
def dependenceUsed (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) : ℝ :=
  min (dependenceBudget dep la c hk r b exposure τ p)
    (admissionRemainder dep la c hk r b exposure τ p z)

/-- The posterior cost outside both forecasts stays explicit. The
same error is never charged once for each possible dependence model. -/
theorem admissionRemainder_split (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) :
    let g := admissionProxyGain dep la c hk r b exposure τ p
    let m := admissionPrediction dep la c hk r b exposure τ p
    let d := dependenceBudget dep la c hk r b exposure τ p
    admissionRemainder dep la c hk r b exposure τ p z =
      dependenceUsed dep la c hk r b exposure τ p z + max 0 (switchError m z - (max 0 g + d)) := by
  intro g m d
  have hd : 0 ≤ d := by
    unfold d dependenceBudget
    split
    · exact le_rfl
    exact mul_nonneg exposure.coe_nonneg (dependenceIncrement_bounds dep la c hk r b p).1
  let y := switchError m z - max 0 g
  rw [← sub_sub]
  change max 0 y = min d (max 0 y) + max 0 (y - d)
  rcases le_total y d with h | h
  · rw [min_eq_right (max_le hd h), max_eq_left (sub_nonpos.mpr h), add_zero]
  rw [min_eq_left (h.trans (le_max_right ..)), max_eq_right (sub_nonneg.mpr h),
    max_eq_right (hd.trans h)]
  ring

/-- First spend the part of the widening that even the better bit
would incur. Keep any posterior charge beyond both forecasts. This
leaves only the part attributable to the choice between the bits. -/
def retainedRemainder (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) : ℝ :=
  let g := admissionProxyGain dep la c hk r b exposure τ p
  let m := admissionPrediction dep la c hk r b exposure τ p
  let d := dependenceBudget dep la c hk r b exposure τ p
  let base := max 0 (d - exposure * offerDecisionGap dep la c hk r b p)
  min base (dependenceUsed dep la c hk r b exposure τ p z) +
    max 0 (switchError m z - (max 0 g + d))

/-- Only spend the decision allowance on a switch where the wider
forecast covers a positive part of the posterior remainder. -/
theorem admissionRemainder_decision (hm : 0 < c.missed) (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) :
    let retained := retainedRemainder dep la c hk r b exposure τ p z
    admissionRemainder dep la c hk r b exposure τ p z ∈
      Set.Icc retained (retained + exposure * offerDecisionGap dep la c hk r b p) := by
  intro retained
  let a := (exposure : ℝ) * offerDecisionGap dep la c hk r b p
  have ha : 0 ≤ a :=
    mul_nonneg exposure.coe_nonneg (offerDecisionGap_bounds dep la c hk r b hm p).1
  let u := dependenceUsed dep la c hk r b exposure τ p z
  let d := dependenceBudget dep la c hk r b exposure τ p
  have hu : u ≤ min (max 0 (d - a)) u + a := by
    rw [← min_add_add_right]
    exact le_min ((show u ≤ d from min_le_left ..).trans
      (sub_le_iff_le_add.mp (le_max_right ..))) (le_add_of_nonneg_right ha)
  rw [admissionRemainder_split, Set.mem_Icc]
  unfold retained retainedRemainder
  dsimp only
  refine ⟨add_le_add (min_le_right ..) le_rfl, ?_⟩
  rw [add_right_comm]
  exact add_le_add hu le_rfl

/-- Pay the proxy's worst regret and only the uncovered posterior
charge. The posterior includes all subsequent actions and costs. -/
theorem admissionPrediction_error (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) :
    let g := admissionProxyGain dep la c hk r b exposure τ p
    switchError (admissionPrediction dep la c hk r b exposure τ p) z ≤
      max 0 g + admissionRemainder dep la c hk r b exposure τ p z :=
  sub_le_iff_le_add'.mp (le_max_right ..)

/-- Use the same full-prior integral as the admission term of the
Bellman comparison. Keep the credit for switches that are harmful
under the posterior, even when the two proxy prices disagree. -/
theorem admissionSwitch_le (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (z : UnifiedSpace H R → ℝ) :
    let g := admissionProxyGain dep la c hk r b exposure τ
    switchCharge (admissionPrediction dep la c hk r b exposure τ) z ≤
      (∫⁻ p, ENNReal.ofReal (max 0 (g p) +
        admissionRemainder dep la c hk r b exposure τ p (z p)) ∂unifiedMeasure) -
        ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure := by
  exact tsub_le_tsub (lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (admissionPrediction_error dep la c hk r b exposure τ p (z p))) le_rfl

/-- The estimation error left after allowing for every overlap price.
As in `switchCharge`, harmful switches offset gains before optimizing. -/
def outsideCharge (exposure : ℝ≥0) (τ : Policy dep la c kn) (z : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (admissionRemainder dep la c hk r b exposure τ p (z p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

def retainedCharge (exposure : ℝ≥0) (τ : Policy dep la c kn) (z : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (retainedRemainder dep la c hk r b exposure τ p (z p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

omit pop [Fintype H] [DecidableEq H] in
private theorem charge_le_add {f g q : UnifiedSpace H R → ℝ} (d : ℝ≥0∞) (e : ℝ≥0)
    (hq : Measurable q) (h : ∀ p, f p ≤ g p + e * q p) :
    (∫⁻ p, ENNReal.ofReal (f p) ∂unifiedMeasure) - d ≤
      ((∫⁻ p, ENNReal.ofReal (g p) ∂unifiedMeasure) - d) +
        e * (∫⁻ p, ENNReal.ofReal (q p) ∂unifiedMeasure) := by
  have hme : Measurable fun p => (e : ℝ≥0∞) * ENNReal.ofReal (q p) :=
    measurable_const.mul hq.ennreal_ofReal
  refine tsub_le_iff_right.mpr ((lintegral_mono (g := fun p =>
    ENNReal.ofReal (g p) + (e : ℝ≥0∞) * ENNReal.ofReal (q p)) fun p => ?_).trans ?_)
  · refine (ENNReal.ofReal_le_ofReal (h p)).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_mul e.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [lintegral_add_right _ hme,lintegral_const_mul _ hq.ennreal_ofReal,add_right_comm _ _ d]
  exact add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl

theorem outsideCharge_le_decision (hm : 0 < c.missed) (exposure : ℝ≥0)
    (τ : Policy dep la c kn) (z : UnifiedSpace H R → ℝ) :
    outsideCharge dep la c hk r b exposure τ z ≤
      retainedCharge dep la c hk r b exposure τ z + exposure * decisionAllowance dep la c hk r b :=
  charge_le_add _ exposure ((offerDecisionGap_observable dep la c hk r b).mono
    (information_le dep la c hk b) le_rfl)
    (fun p => (admissionRemainder_decision dep la c hk r b hm exposure τ p (z p)).2)

private theorem switch_le_allowance (exposure : ℝ≥0)
    (τ : Policy dep la c kn) (z : UnifiedSpace H R → ℝ) :
    switchCharge (admissionPrediction dep la c hk r b exposure τ) z ≤
      outsideCharge dep la c hk r b exposure τ z +
        exposure * admissionAllowance dep la c hk r b := by
  refine (admissionSwitch_le dep la c hk r b exposure τ z).trans
    (charge_le_add _ exposure (offerRegret_measurable dep la c hk r b) fun p => ?_)
  rw [add_comm]
  exact add_le_add le_rfl (admissionProxyGain_le dep la c hk r b exposure τ p)

/-- Optimize over whole policies in the same order as senderCharge.
A replay with the ordinary future policy is one sample of a fixed
comparison. It cannot replace either optimization. -/
def optimizeAdmission (cost : Policy dep la c kn → (UnifiedSpace H R → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : admissionOnly dep la c hk r b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (livePolicy) π,
      min (cost τ (bayes dep la c L n hk b π τ).readout)
        (cost τ (stateBayes dep la c L n hk b π τ).readout)

private theorem optimizeAdmission_le_add
    (f g : Policy dep la c kn → (UnifiedSpace H R → ℝ) → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ τ z, f τ z ≤ g τ z + a) :
    optimizeAdmission dep la c hk r b L n f ≤ optimizeAdmission dep la c hk r b L n g + a := by
  unfold optimizeAdmission
  refine iSup_le fun τ => iSup_le fun ha => le_trans ?_
    (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  simp_rw [ENNReal.iInf_add]
  refine iInf_mono fun π => iInf_mono fun _ => ?_
  rw [← min_add_add_right]
  exact min_le_min (h τ _) (h τ _)

def admissionCharge (exposure : ℝ≥0) : ℝ≥0∞ :=
  optimizeAdmission dep la c hk r b L n fun τ =>
    switchCharge (admissionPrediction dep la c hk r b exposure τ)

theorem admissionLoss_le_charge (exposure : ℝ≥0) :
    admissionLoss dep la c hk r b L n ≤ admissionCharge dep la c hk r b L n exposure := by
  unfold admissionLoss admissionValue admissionCharge optimizeAdmission
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
  have hc : chosenValue dep la c L n hk b ≤ price dep la c L n π.val :=
    iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
  exact (tsub_le_tsub hc le_rfl).trans (price_sub_le_switchError dep la c hk b L n π τ _
    (admissionPrediction_nonneg dep la c hk r b exposure τ))

/-- Preserve the full-history and retained-state information sets and
the original order of optimization over complete continuations. -/
def admissionOutside (exposure : ℝ≥0) : ℝ≥0∞ :=
  optimizeAdmission dep la c hk r b L n (outsideCharge dep la c hk r b exposure)

def admissionRetained (exposure : ℝ≥0) : ℝ≥0∞ :=
  optimizeAdmission dep la c hk r b L n (retainedCharge dep la c hk r b exposure)

theorem admissionCharge_le_allowance (exposure : ℝ≥0) :
    admissionCharge dep la c hk r b L n exposure ≤
      admissionOutside dep la c hk r b L n exposure +
        exposure * admissionAllowance dep la c hk r b :=
  optimizeAdmission_le_add dep la c hk r b L n _ _ _
    (switch_le_allowance dep la c hk r b exposure)

theorem admissionOutside_le_decision (hm : 0 < c.missed) (exposure : ℝ≥0) :
    admissionOutside dep la c hk r b L n exposure ≤
      admissionRetained dep la c hk r b L n exposure +
        exposure * decisionAllowance dep la c hk r b :=
  optimizeAdmission_le_add dep la c hk r b L n _ _ _
    (outsideCharge_le_decision dep la c hk r b hm exposure)

/-- For an arbitrary pair, even a wrong confidence forecast introduces
at most one missed-stream charge times the forecast exposure. The
advantage itself may include much larger synchronization costs. -/
theorem admissionCharge_le (exposure : ℝ≥0) :
    admissionCharge dep la c hk r b L n exposure ≤
      admissionLoss dep la c hk r b L n + exposure * c.missed * ENNReal.ofReal dep.rate := by
  let extra := (exposure : ℝ≥0∞) * c.missed * ENNReal.ofReal dep.rate
  unfold admissionLoss admissionValue
  simp only [ENNReal.sub_iInf]
  refine iSup_le fun τ => iSup_le fun ha => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  refine le_trans (b := chosenValue dep la c L n hk b - price dep la c L n τ.val + extra) ?_
    (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  unfold chosenValue actionValue
  simp_rw [← iInf_sub_finite _ ht, ENNReal.iInf_add]
  refine le_iInf fun π => le_iInf fun hπ => iInf_le_of_le π (iInf_le_of_le hπ
    ((min_le_left ..).trans ?_))
  let z := bayes dep la c L n hk b π τ
  have hz : (∫ p, z.readout p ∂unifiedMeasure) =
      ∫ p, difference dep la c L n π τ p ∂unifiedMeasure :=
    integral_condExp (information_le dep la c hk b)
  have h := switchCharge_le _ z.readout (admissionPrediction_nonneg dep la c hk r b exposure τ)
    (z.square.integrable (by norm_num))
    (mul_nonneg exposure.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))
    (admissionPrediction_le dep la c hk r b exposure τ)
  rw [hz, ← price_sub dep la c L n π τ, ENNReal.ofReal_mul exposure.coe_nonneg,
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ← mul_assoc] at h
  exact h

/-- Pricing with zero predicted exposure adds no relaxation, even
when a posterior has both signs and neither infimum is attained.
This identity still requires evaluating the posterior continuations. -/
theorem admissionCharge_zero :
    admissionCharge dep la c hk r b L n 0 = admissionLoss dep la c hk r b L n := by
  have hz (π τ : Policy dep la c kn) :
      let m := admissionPrediction dep la c hk r b 0 τ
      min (switchCharge m (bayes dep la c L n hk b π τ).readout)
        (switchCharge m (stateBayes dep la c L n hk b π τ).readout) =
        price dep la c L n π.val - price dep la c L n τ.val := by
    intro m
    refine le_antisymm ((min_le_left ..).trans ?_) (price_sub_le_switchError dep la c hk b L n π τ m
      (admissionPrediction_nonneg dep la c hk r b 0 τ))
    have he : m = fun _ => 0 := by funext p; simp [m,admissionPrediction]
    rw [he, switchCharge_zero _ ((bayes dep la c L n hk b π τ).square.integrable (by norm_num)),
      price_sub]
    exact (congrArg ENNReal.ofReal (integral_condExp (information_le dep la c hk b))).le
  unfold admissionCharge optimizeAdmission admissionLoss admissionValue
  simp only [ENNReal.sub_iInf]
  refine iSup_congr fun τ => iSup_congr fun _ => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  simp_rw [hz, iInf_sub_finite _ ht]
  rfl

/-- Cap the whole sum, not each estimation error in isolation. -/
def admissionBudget (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) : ℝ≥0∞ :=
  min (cap dep c L) (∑ j ∈ range B, admissionCharge dep la c hk (pick j) j L n (exposure j))

theorem admission_sum_le_budget (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) :
    (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) ≤
      admissionBudget dep la c hk L n pick B exposure :=
  le_min (admission_sum_le dep la c hk L n pick B)
    (sum_le_sum fun j _ => admissionLoss_le_charge dep la c hk (pick j) j L n (exposure j))

/-- The price of estimating all handovers grows with the *total*
normalized exposure. The inequality holds uniformly in the clipping
level and horizon, without a term proportional to the handover count. -/
theorem admissionBudget_le (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) :
    admissionBudget dep la c hk L n pick B exposure ≤
      (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) +
        (∑ j ∈ range B, (exposure j : ℝ≥0∞)) * c.missed * ENNReal.ofReal dep.rate := by
  refine (min_le_right ..).trans ?_
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun j _ => admissionCharge_le dep la c hk (pick j) j L n (exposure j)

/-- No accumulation of positive parts at zero exposure. -/
theorem admissionBudget_zero (pick : ℕ → Fin R) (B : ℕ) :
    admissionBudget dep la c hk L n pick B (fun _ => 0) =
      ∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n := by
  simp only [admissionBudget, admissionCharge_zero,
    min_eq_right (admission_sum_le dep la c hk L n pick B)]

/-- Price the sender's admission separately and leave the other
prescriptions to the existing receiver decomposition. -/
def admissionResidual (pick : ℕ → Fin R) (exposure : ℕ → ℝ≥0) : ℝ≥0∞ :=
  let B := handoversThrough (AlgConfig.ofDeployment dep) n
  admissionBudget dep la c hk L n pick B exposure +
    (initialLoss dep la c L n hk +
      ∑ j ∈ range B, (otherSenderLoss dep la c hk (pick j) j L n +
        residualBetween dep la c L n hk j))

theorem residual_le_admission (pick : ℕ → Fin R) (exposure : ℕ → ℝ≥0) :
    residualDecisions dep la c L n hk ≤ admissionResidual dep la c hk L n pick exposure := by
  unfold residualDecisions admissionResidual
  dsimp only
  simp_rw [fun j => senderLoss_eq_admission dep la c hk (pick j) j L n,
    add_assoc (admissionLoss ..)]
  rw [sum_add_distrib, add_left_comm]
  exact add_le_add (admission_sum_le_budget dep la c hk L n pick _ exposure) le_rfl

/-- Uniform cost of the admission approximation inside the receiver
decomposition. The other decisions and all past and future playback
retain their original prices. -/
theorem admissionResidual_le (pick : ℕ → Fin R) (exposure : ℕ → ℝ≥0) :
    let B := handoversThrough (AlgConfig.ofDeployment dep) n
    admissionResidual dep la c hk L n pick exposure ≤ residualDecisions dep la c L n hk +
      (∑ j ∈ range B, (exposure j : ℝ≥0∞)) * c.missed * ENNReal.ofReal dep.rate := by
  unfold residualDecisions admissionResidual
  dsimp only
  simp_rw [fun j => senderLoss_eq_admission dep la c hk (pick j) j L n,
    add_assoc (admissionLoss ..)]
  conv_rhs => rw [sum_add_distrib, add_left_comm, add_right_comm]
  exact add_le_add (admissionBudget_le dep la c hk L n pick _ exposure) le_rfl

/-- Distribute an arbitrary total exposure over this horizon's
possible handovers. This does not give the controller the horizon. -/
def admissionExposure (count : ℕ) (α : ℝ≥0) (_ : ℕ) : ℝ≥0 := α / count

omit pop [Fintype H] [DecidableEq H] in
private theorem admissionExposure_sum (count : ℕ) (α : ℝ≥0) :
    (∑ j ∈ range count, (admissionExposure count α j : ℝ≥0∞)) ≤ α := by
  simp only [admissionExposure, sum_const, card_range, nsmul_eq_mul]
  norm_cast
  by_cases h : count = 0
  · simp [h]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

/-- Uniform over all full-history and retained-state posteriors, all
continuations, and all clipping levels. With total exposure α the
dependence part of the remainder costs at most α times the cross term
at the cutoff. The rest of the posterior is still in outsideCharge. -/
theorem dependenceUsed_rate (pick : ℕ → ℕ → Fin R) (α : ℝ≥0)
    (τ : ℕ → ℕ → Policy dep la c kn) (z : ℕ → ℕ → UnifiedSpace H R → ℝ) :
    let t := (tightParamsOfDeployment dep la c kn).syncBudget
    limsup (fun j : ℕ =>
      let B := handoversThrough (AlgConfig.ofDeployment dep) j
      ∑ i ∈ range B, ∫⁻ p, ENNReal.ofReal (dependenceUsed dep la c hk (pick j i) i
        (admissionExposure B α i) (τ j i) p (z j i p)) ∂unifiedMeasure) atTop ≤
      α * ENNReal.ofReal (2 * peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk * t^2) := by
  intro t
  let K := 2 * peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk * t^2
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j => ?_)
  let B := handoversThrough (AlgConfig.ofDeployment dep) j
  refine le_trans ?_ (mul_le_mul_left (admissionExposure_sum B α) (ENNReal.ofReal K))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  let e := admissionExposure B α i
  have he : (∫⁻ _ : UnifiedSpace H R, ENNReal.ofReal (e * K) ∂unifiedMeasure) =
      (e : ℝ≥0∞) * ENNReal.ofReal K := by
    rw [lintegral_const,measure_univ,mul_one,ENNReal.ofReal_mul e.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ he.le
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ((min_le_left ..).trans ?_)
  have h := dependenceIncrement_bounds dep la c hk (pick j i) i p
  unfold dependenceBudget
  split
  · exact mul_nonneg e.coe_nonneg (h.1.trans h.2)
  exact mul_le_mul_of_nonneg_left h.2 e.coe_nonneg

/-- Price each handover for the chosen destination at its observed radius. -/
def admissionPrefix (pick : ℕ → Fin R) (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ j ∈ range B, (admissionExposure B α j : ℝ≥0∞) * admissionAllowance dep la c hk (pick j) j

theorem admissionBudget_le_prefix (pick : ℕ → Fin R) (B : ℕ) (α : ℝ≥0) :
    admissionBudget dep la c hk L n pick B (admissionExposure B α) ≤
      (∑ j ∈ range B, admissionOutside dep la c hk (pick j) j L n (admissionExposure B α j)) +
        admissionPrefix dep la c hk pick B α := by
  refine (min_le_right ..).trans ?_
  unfold admissionPrefix
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => admissionCharge_le_allowance dep la c hk (pick j) j L n _

theorem admissionPrefix_le_peak (hm : 0 < c.missed) (pick : ℕ → Fin R) (B : ℕ) (α : ℝ≥0) :
    admissionPrefix dep la c hk pick B α ≤ α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  unfold admissionPrefix
  refine (sum_le_sum fun j _ => mul_le_mul_right
    (admissionAllowance_le dep la c hk (pick j) j hm) (admissionExposure B α j : ℝ≥0∞)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_left (admissionExposure_sum B α) _

/-- A single allowance across the infinite horizon. Only the cost of
departures from the timing proxy is left inside the posterior sum. -/
def overlapCharge (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) : ℝ≥0∞ :=
  limsup (fun j => admissionPrefix dep la c hk (pick j)
    (handoversThrough (AlgConfig.ofDeployment dep) j) α) atTop

/-- Total avoidable part of the dependence forecast, with the same
single exposure budget as the original admission comparison. -/
def decisionPrefix (pick : ℕ → Fin R) (B : ℕ) (α : ℝ≥0) : ℝ≥0∞ :=
  ∑ j ∈ range B, (admissionExposure B α j : ℝ≥0∞) * decisionAllowance dep la c hk (pick j) j

def decisionRate (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) : ℝ≥0∞ :=
  limsup (fun j => decisionPrefix dep la c hk (pick j)
    (handoversThrough (AlgConfig.ofDeployment dep) j) α) atTop

/-- Use the same propagation, observed inflation, and cutoff bounds
as the original allowance. There is no additional factor for the
number of handovers, possible readouts, or continuation policies. -/
theorem decisionRate_le_overlap (hm : 0 < c.missed) (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    decisionRate dep la c hk pick α ≤ 2 * overlapCharge dep la c hk pick α := by
  refine le_trans (b := limsup (fun j => 2 * admissionPrefix dep la c hk (pick j)
    (handoversThrough (AlgConfig.ofDeployment dep) j) α) atTop) ?_ ?_
  · refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
    unfold decisionPrefix admissionPrefix
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (decisionAllowance_le dep la c hk (pick j i) i hm) _
  simp_rw [two_mul]
  exact limsup_add_le_of_nat _ _

/-- At any horizon, the propagation contribution is paid only once.
The remaining sum depends on excess squared radii from actual probes. -/
theorem overlapCharge_le_propagation (hm : 0 < c.missed) (pairs : ℕ)
    (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    let price := ENNReal.ofReal (peerPrice R (EvalWeights.ofWeights c) * kn.syncRisk)
    overlapCharge dep la c hk pick α ≤
      α * (price * propagationMoment dep la c kn pairs) +
        limsup (fun j : ℕ =>
          let B := handoversThrough (AlgConfig.ofDeployment dep) j
          ∑ i ∈ range B, (admissionExposure B α i : ℝ≥0∞) *
            (price * radiusInflation dep la c hk (pick j i) i)) atTop := by
  intro price
  rw [← limsup_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  let B := handoversThrough (AlgConfig.ofDeployment dep) j
  unfold admissionPrefix
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_right
    (admissionAllowance_le_propagation dep la c hk (pick j i) i hm pairs)
    (admissionExposure B α i : ℝ≥0∞)) ?_
  simp only [mul_add, sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [← sum_mul]
  exact mul_le_mul_left (admissionExposure_sum B α) _

theorem overlapCharge_le_peak (hm : 0 < c.missed) (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    overlapCharge dep la c hk pick α ≤ α * ENNReal.ofReal (admissionPeak dep la c kn) :=
  limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun j => admissionPrefix_le_peak dep la c hk hm (pick j) _ α)

theorem overlapCharge_le (hm : 0 < c.missed) (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    overlapCharge dep la c hk pick α ≤ α * c.missed * ENNReal.ofReal dep.rate := by
  have hp := ENNReal.ofReal_le_ofReal (admissionPeak_le dep la c hk hm)
  rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hp
  rw [mul_assoc]
  exact (overlapCharge_le_peak dep la c hk hm pick α).trans (mul_le_mul_right hp _)

/-- The approximation to the sender's admission loss has bounded
overhead even as the number of handovers tends to infinity. This
does not control the actual decision loss or the posterior residual. -/
theorem admissionResidual_rate (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    let count (j : ℕ) := handoversThrough (AlgConfig.ofDeployment dep) j
    let raw := limsup (fun j => residualDecisions dep la c L j hk) atTop
    limsup (fun j => admissionResidual dep la c hk L j (pick j)
      (admissionExposure (count j) α)) atTop ∈
        Set.Icc raw (raw + α * c.missed * ENNReal.ofReal dep.rate) := by
  intro count raw
  refine ⟨limsup_le_limsup (Eventually.of_forall fun _ =>
    residual_le_admission dep la c hk L _ _ _), ?_⟩
  let extra := (α : ℝ≥0∞) * c.missed * ENNReal.ofReal dep.rate
  refine le_trans (b := limsup (fun j => residualDecisions dep la c L j hk + extra) atTop)
    (limsup_le_limsup (Eventually.of_forall fun j => ?_)) ?_
  · exact (admissionResidual_le dep la c hk L j _ _).trans
      (add_le_add le_rfl (mul_le_mul_left
        (mul_le_mul_left (admissionExposure_sum (count j) α) _) _))
  · exact (limsup_add_le_of_nat _ _).trans_eq (by rw [limsup_const])

/-- All five prices accrue on complete networked continuations. The
receiver's missed samples and measured speed changes enter once. The
command forecast accounts for the receiver's service cost.
The remaining optimizations and posterior errors still need bounds. -/
theorem excess_le_admission {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (exposure : ℝ≥0 → ℕ → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j =>
      admissionResidual dep la c hk l j (pick j) (exposure l j)) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (commandServiceRate_eq dep la c hk).ge)))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le_admission dep la c hk l j (pick j) (exposure l j))

/-- Keep the posterior error outside the timing proxy, the remaining
sender choices and all unsettled receiver costs. The cap is applied
once after summing, as in `admissionBudget`. -/
def residualWith (pick : ℕ → Fin R) (α : ℝ≥0) (between : ℕ → ℝ≥0∞)
    (charge : Fin R → ℕ → ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  let B := handoversThrough (AlgConfig.ofDeployment dep) n
  min (cap dep c L) (∑ j ∈ range B, charge (pick j) j (admissionExposure B α j)) +
    (initialLoss dep la c L n hk +
      ∑ j ∈ range B, (otherSenderLoss dep la c hk (pick j) j L n + between j))

def outsideWith (pick : ℕ → Fin R) (α : ℝ≥0) (between : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  residualWith dep la c hk L n pick α between (fun s i => admissionOutside dep la c hk s i L n)

def retainedWith (pick : ℕ → Fin R) (α : ℝ≥0) (between : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  residualWith dep la c hk L n pick α between (fun s i => admissionRetained dep la c hk s i L n)

/-- Leave every other decision intact, including the chosen receiver
comparison. The cap still applies to the entire sum just once. -/
theorem outsideWith_le_decision (hm : 0 < c.missed) (pick : ℕ → Fin R) (α : ℝ≥0)
    (between : ℕ → ℝ≥0∞) :
    let B := handoversThrough (AlgConfig.ofDeployment dep) n
    outsideWith dep la c hk L n pick α between ≤
      retainedWith dep la c hk L n pick α between + decisionPrefix dep la c hk pick B α := by
  intro B
  unfold outsideWith retainedWith residualWith
  dsimp only
  rw [add_right_comm _ _ (decisionPrefix dep la c hk pick B α)]
  refine add_le_add ?_ le_rfl
  rw [← min_add_add_right]
  refine le_min ((min_le_left ..).trans (le_add_of_nonneg_right zero_le))
    ((min_le_right ..).trans ?_)
  unfold decisionPrefix
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => admissionOutside_le_decision dep la c hk (pick i) i L n hm _

def outsideResidual (pick : ℕ → Fin R) (α : ℝ≥0) : ℝ≥0∞ :=
  outsideWith dep la c hk L n pick α (residualBetween dep la c L n hk)

private theorem residual_le_outside (pick : ℕ → Fin R) (α : ℝ≥0) :
    let B := handoversThrough (AlgConfig.ofDeployment dep) n
    admissionResidual dep la c hk L n pick (admissionExposure B α) ≤
      outsideResidual dep la c hk L n pick α + admissionPrefix dep la c hk pick B α := by
  intro B
  unfold admissionResidual outsideResidual outsideWith residualWith
  dsimp only
  rw [add_right_comm _ _ (admissionPrefix dep la c hk pick B α)]
  refine add_le_add ?_ le_rfl
  rw [← min_add_add_right]
  exact le_min ((min_le_left ..).trans (le_add_of_nonneg_right zero_le))
    (admissionBudget_le_prefix dep la c hk L n pick B α)

/-- Charge the admission decision without changing the receiver
term. This lets both the posterior and the physical device comparison
use the same horizon and the same overlap allowance. -/
theorem residual_rate_le_outside (pick : ℕ → ℕ → Fin R)
    (α : ℝ≥0) (receiver : ℝ≥0∞) :
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop + receiver) atTop ≤
      liminf (fun l => limsup (fun j => outsideResidual dep la c hk l j (pick j) α) atTop +
        receiver) atTop + overlapCharge dep la c hk pick α := by
  rw [← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf (Eventually.of_forall fun l => ?_)
  rw [add_right_comm _ _ (overlapCharge dep la c hk pick α)]
  refine add_le_add ?_ le_rfl
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    (residual_le_admission dep la c hk l j (pick j) _).trans
      (residual_le_outside dep la c hk l j (pick j) α))).trans ?_
  exact limsup_add_le_of_nat _ _

/-- One explicit overlap term in the full-prior comparison, uniform in
the horizon and clipping level. The remaining posterior and service
terms need independent control before the gap is numerically useful. -/
theorem excess_le_overlap {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => outsideResidual dep la c hk l j (pick j) α) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Playback.posteriorExcessRate dep la c kn)) atTop +
        overlapCharge dep la c hk pick α := by
  rw [← Playback.serviceExcessRate_eq_posterior dep la c hk]
  exact (excess_le_receiver dep la c hk hτ).trans
    (residual_rate_le_outside dep la c hk pick α _)

/-- The fixed-limit comparison inside the actual full-prior cost
difference. The original overlap allowance is unchanged. Only the
avoidable increase is priced by decisionRate. The retained part
still contains future and non-clock effects of changing the bit. -/
theorem excess_le_decision {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hm : 0 < c.missed)
    (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => retainedWith dep la c hk l j (pick j) α
      (residualBetween dep la c l j hk)) atTop +
      (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
        Playback.posteriorExcessRate dep la c kn)) atTop +
        decisionRate dep la c hk pick α + overlapCharge dep la c hk pick α := by
  refine (excess_le_overlap dep la c hk hτ pick α).trans (add_le_add ?_ le_rfl)
  rw [← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf (Eventually.of_forall fun l => ?_)
  rw [add_right_comm _ _ (decisionRate dep la c hk pick α)]
  refine add_le_add ?_ le_rfl
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    outsideWith_le_decision dep la c hk l j hm (pick j) α (residualBetween dep la c l j hk))).trans ?_
  exact limsup_add_le_of_nat _ _

end Unisono.Solutions.Tight.Bellman
