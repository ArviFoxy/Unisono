-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightErasure


/-!
# Failure after adaptive repair opportunities

A lost original begins with a budget e in [0,1]. For each subsequent
packet, m is its chance to finish recovery given the prefix, the shared
link path and the packet's jitter. Only the fresh MAC and drop draws
are integrated out. The running product s of the factors (1-m) is a
score, since the decisions to keep sending depend on past outcomes.

On a surviving path the weight min(1,e/s) increases. One step of this
increase costs no more in expectation than the weight of the repairs
at that step. Consequently the expected number of failures on paths
that reach s ≤ e is at most e times the original loss exposure. A
continuous correction covers paths with insufficient opportunities.

Capping each packet's credit at 1 minus the current weight improves
this bound. The expected cost of all omitted credit, including after
the crossing, is at most e times the expected number of repairs.

Keeping the full mass of the crossing packet uses the same stopping
rule. The remaining error is the previous omission less the expected
crossing gain. This subtraction takes place before taking rates.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Protection
open MeasureTheory Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

section Algebra

variable {e s m : ℝ}

private theorem weight_eq (e s : ℝ) :
    protection e s = if e < s then e/s else 1 := by
  unfold protection
  exact if_congr (iff_of_eq (decide_eq_true_eq (p := e < s))) rfl rfl

private theorem weight_nonneg (he : 0 ≤ e) (s : ℝ) : 0 ≤ protection e s := by
  rw [weight_eq]
  split
  next h => exact div_nonneg he (he.trans h.le)
  · exact zero_le_one

private theorem weight_le (he : 0 ≤ e) (s : ℝ) : protection e s ≤ 1 := by
  rw [weight_eq]
  split
  next h => exact (div_le_one (he.trans_lt h)).mpr h.le
  · exact le_rfl

private theorem weight_mul (he : 0 ≤ e) (s : ℝ) :
    protection e s * s = min e s := by
  rw [weight_eq]
  split
  next h => rw [div_mul_cancel₀ _ (he.trans_lt h).ne',min_eq_left h.le]
  next h => rw [one_mul,min_eq_right (le_of_not_gt h)]

private theorem weight_mono (he : 0 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    protection e s ≤ protection e (remainingProduct s m) := by
  have hle : s * (1-m) ≤ s := by nlinarith only [mul_nonneg hs hm]
  rw [weight_eq,weight_eq]
  change (if e < s then e / s else 1) ≤ if e < s * (1-m) then e / (s * (1-m)) else 1
  split
  next h =>
    split
    next h' => exact div_le_div_of_nonneg_left he (he.trans_lt h') hle
    · exact (div_le_one (he.trans_lt h)).mpr h.le
  next h => rw [ite_eq_right (not_lt.mpr (hle.trans (le_of_not_gt h)))]

/-- Pay for increasing the weight by charging it only on a completion.
This inequality also covers m=1 and a zero remaining product. -/
private theorem weight_step (he : 0 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    protection e (remainingProduct s m) ≤ protection e s + protection e (remainingProduct s m)*m := by
  change protection e (s*(1-m)) ≤ protection e s + protection e (s*(1-m))*m
  by_cases hz : s = 0
  · subst s
    rw [zero_mul]
    exact le_add_of_nonneg_right (mul_nonneg (weight_nonneg he _) hm)
  have hle : s * (1-m) ≤ s := by nlinarith only [mul_nonneg hs hm]
  apply (mul_le_mul_iff_left₀ (hs.lt_of_ne (Ne.symm hz))).mp
  have h := min_le_min (le_refl e) hle
  rw [← weight_mul he,← weight_mul he] at h
  linarith only [h]

end Algebra

set_option linter.concreteInstances false
variable [pop : WorldPrior ℝ] [support : TimingSupport pop]
variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ) (T : Time) (j : ℕ)

section Stability

omit pop support [DecidableEq H] [Fintype H] in
private theorem overwrite (p : UnifiedSpace H R) (i d : H) (q : ℕ) (u v x y : ℝ) :
    redrawPacket (redrawPacket p i d q u v) i d q x y = redrawPacket p i d q x y := by
  have h : (DynCoord.pktDropU i d q : DynCoord H R) ≠ .pktMacU i d q := by intro he; cases he
  unfold redrawPacket redrawCoordinate
  dsimp only
  rw [Function.update_comm h,Function.update_idem,Function.update_idem]

omit pop support [DecidableEq H] [Fintype H] in
private theorem commute (p : UnifiedSpace H R) (i d : H) {k q : ℕ} (hkq : k < q) (u v x y : ℝ) :
    redrawPacket (redrawPacket p i d q u v) i d k x y =
      redrawPacket (redrawPacket p i d k x y) i d q u v := by
  have h₁ : (DynCoord.pktDropU i d q : DynCoord H R) ≠ .pktMacU i d k := by simp
  have h₂ : (DynCoord.pktMacU i d q : DynCoord H R) ≠ .pktMacU i d k := by simp [hkq.ne']
  have h₃ : (DynCoord.pktDropU i d q : DynCoord H R) ≠ .pktDropU i d k := by simp [hkq.ne']
  have h₄ : (DynCoord.pktMacU i d q : DynCoord H R) ≠ .pktDropU i d k := by simp
  unfold redrawPacket redrawCoordinate
  dsimp only
  rw [Function.update_comm h₁,Function.update_comm h₂,Function.update_comm h₃,Function.update_comm h₄]

private theorem earlier_event {q k : ℕ} (hj : j < q) (h : k < q) (p : UnifiedSpace H R)
    (u v : ℝ) :
    recoveryEvent dep la c hk r b T j k (redrawPacket p dep.sender (dep.host r) q u v) =
      recoveryEvent dep la c hk r b T j k p := by
  let z := redrawPacket p dep.sender (dep.host r) q u v
  obtain ⟨hl,hp⟩ := earlier_loss dep la c hk r b T j q p hj u v
  rw [recoveryEvent,recoveryEvent,hl]
  rcases slotLoss_cases dep la c hk r b T j p with he | he
  · simp [he]
  have hr (l) (hlq : l < q) :
      recoveredThrough dep la c hk r b z l ↔ recoveredThrough dep la c hk r b p l := by
    have hfix := redraw_off p dep.sender (dep.host r) q u v (show l + 1 ≤ q from hlq)
    have ht (i) : timelyThrough dep la c hk r b z l i ↔ timelyThrough dep la c hk r b p l i :=
      ⟨transfer_earlier dep la c hk r b (l+1) p.1 (fun d hd => (hfix d hd).symm)
        (by omega) (hp he).symm i,
       transfer_earlier dep la c hk r b (l+1) p.1 hfix (by omega) (hp he) i⟩
    simp only [recoveredThrough,ht]
  refine if_congr ?_ rfl rfl
  unfold firstRepair
  refine and_congr (hr k h) (not_congr (exists_congr fun l => and_congr_right fun hl =>
    hr l (hl.trans h)))

private theorem mass_fixed {q k : ℕ} (hj : j < q) (h : k ≤ q) (p : UnifiedSpace H R)
    (u v : ℝ) :
    recoveryMass dep la c hk r b T j k (redrawPacket p dep.sender (dep.host r) q u v) =
      recoveryMass dep la c hk r b T j k p := by
  unfold recoveryMass
  split
  · let i := dep.sender
    let d := dep.host r
    let f := recoveryEvent dep la c hk r b T j k
    change (∫⁻ x, ∫⁻ y, f (redrawPacket (redrawPacket p i d q u v) i d k x y)
      ∂unitUniform ∂unitUniform) =
      (∫⁻ x, ∫⁻ y, f (redrawPacket p i d k x y) ∂unitUniform ∂unitUniform)
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rcases h.eq_or_lt with he | ht
    · subst k
      rw [overwrite]
    rw [commute p i d ht]
    exact earlier_event dep la c hk r b T j hj ht _ u v
  next hkj => exact earlier_event dep la c hk r b T j hj (lt_of_le_of_lt (le_of_not_gt hkj) hj) p u v

end Stability

section Score

private theorem slot_le (p : UnifiedSpace H R) : slotLoss dep la c hk r b j T p ≤ 1 := by
  rcases slotLoss_cases dep la c hk r b T j p with h | h
  · rw [h]; exact zero_le
  · exact h.le

private theorem event_le (q : ℕ) (p : UnifiedSpace H R) :
    recoveryEvent dep la c hk r b T j q p ≤ 1 := by
  rw [recoveryEvent]
  split
  · exact slot_le dep la c hk r b T j p
  · exact zero_le

private theorem mass_le (q : ℕ) (p : UnifiedSpace H R) :
    recoveryMass dep la c hk r b T j q p ≤ 1 := by
  unfold recoveryMass
  split
  · let f := recoveryEvent dep la c hk r b T j q
    change (∫⁻ x, ∫⁻ y, f (redrawPacket p dep.sender (dep.host r) q x y)
      ∂unitUniform ∂unitUniform) ≤ 1
    refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun x => ?_) (by simp)
    refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun y => ?_) (by simp)
    exact event_le dep la c hk r b T j q _
  · exact event_le dep la c hk r b T j q _

/-- Product over packet ordinals strictly below n. Unrelated packets,
unsent slots and attempts after a completed repair have zero mass. -/
def product : ℕ → UnifiedSpace H R → ℝ
  | 0, _ => 1
  | q+1, p => remainingProduct (product q p) (recoveryMass dep la c hk r b T j q p).toReal

private theorem product_nonneg (n : ℕ) (p : UnifiedSpace H R) :
    0 ≤ product dep la c hk r b T j n p := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    have hm := ENNReal.toReal_mono ENNReal.one_ne_top (mass_le dep la c hk r b T j n p)
    rw [ENNReal.toReal_one] at hm
    rw [product]
    exact mul_nonneg ih (sub_nonneg.mpr hm)

theorem product_meas (n : ℕ) : Measurable (product dep la c hk r b T j n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.mul (measurable_const.sub
      (measurable_recoveryMass dep la c hk r b T j n).ennreal_toReal)

theorem product_fixed {q n : ℕ} (hj : j < q) (hn : n ≤ q+1)
    (p : UnifiedSpace H R) (u v : ℝ) :
    product dep la c hk r b T j n (redrawPacket p dep.sender (dep.host r) q u v) =
      product dep la c hk r b T j n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product,product,ih (by omega),mass_fixed dep la c hk r b T j hj (Nat.le_of_succ_le_succ hn)]

variable (e : ℝ)

def weight (n : ℕ) (p : UnifiedSpace H R) :=
  ENNReal.ofReal (protection e (product dep la c hk r b T j n p))

private theorem weight_meas (q : ℕ) : Measurable (weight dep la c hk r b T j e q) := by
  have hm := product_meas dep la c hk r b T j q
  unfold weight
  simp_rw [weight_eq]
  exact (Measurable.ite (measurableSet_lt measurable_const hm)
    (measurable_const.div hm) measurable_const).ennreal_ofReal

variable {e} (he : e ∈ Set.Icc (0 : ℝ) 1)

include he in
private theorem weight_zero (p : UnifiedSpace H R) :
    weight dep la c hk r b T j e 0 p = ENNReal.ofReal e := by
  rw [weight,product,weight_eq]
  split
  · rw [div_one]
  next h => rw [le_antisymm he.2 (le_of_not_gt h)]

include he in
private theorem weight_unit (n : ℕ) (p : UnifiedSpace H R) :
    weight dep la c hk r b T j e n p ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (weight_le he.1 _)

include he in
private theorem weight_increases (p : UnifiedSpace H R) :
    Monotone (fun n => weight dep la c hk r b T j e n p) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [weight,product]
  exact ENNReal.ofReal_le_ofReal (weight_mono he.1
    (product_nonneg dep la c hk r b T j n p) ENNReal.toReal_nonneg)

include he in
private theorem weight_increment (q : ℕ) (p : UnifiedSpace H R) :
    weight dep la c hk r b T j e (q+1) p ≤ weight dep la c hk r b T j e q p +
      weight dep la c hk r b T j e (q+1) p * recoveryMass dep la c hk r b T j q p := by
  have hm := ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le dep la c hk r b T j q p)
  have h := ENNReal.ofReal_le_ofReal (weight_step he.1
    (product_nonneg dep la c hk r b T j q p) (ENNReal.toReal_nonneg
      (a := recoveryMass dep la c hk r b T j q p)))
  rw [ENNReal.ofReal_add (weight_nonneg he.1 _)
    (mul_nonneg (weight_nonneg he.1 _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (weight_nonneg he.1 _),ENNReal.ofReal_toReal hm] at h
  exact h

/-- Weight at q+1 includes the opportunity at q. Its physical mass
is unchanged by refreshing that packet, even though service can change. -/
private theorem weighted_completion (e : ℝ) (q : ℕ) :
    (∫⁻ p, weight dep la c hk r b T j e (q+1) p *
      recoveryEvent dep la c hk r b T j q p ∂unifiedMeasure) =
    ∫⁻ p, weight dep la c hk r b T j e (q+1) p *
      recoveryMass dep la c hk r b T j q p ∂unifiedMeasure := by
  by_cases hj : j < q
  · let A := DynCoord.pktMacU (R := R) dep.sender (dep.host r) q
    let B := DynCoord.pktDropU (R := R) dep.sender (dep.host r) q
    let w := weight dep la c hk r b T j e (q+1)
    let f := recoveryEvent dep la c hk r b T j q
    have hm : Measurable (fun p => w p * f p) :=
      (weight_meas dep la c hk r b T j e _).mul (measurable_recoveryEvent dep la c hk r b T j q)
    rw [← lintegral_avg B hm,← lintegral_avg A (measurable_avg B hm)]
    refine lintegral_congr fun p => ?_
    let z := redrawPacket p dep.sender (dep.host r) q
    simp only [recoveryMass,hj,↓reduceIte]
    change (∫⁻ u, ∫⁻ v, w (z u v) * f (z u v) ∂unitUniform ∂unitUniform) =
      w p * (∫⁻ u, ∫⁻ v, f (z u v) ∂unitUniform ∂unitUniform)
    have hf : w p ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ hf]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_const_mul' _ _ hf]
    refine lintegral_congr fun v => ?_
    simp only [w,weight,z,product_fixed dep la c hk r b T j hj le_rfl]
  simp only [recoveryMass,hj,↓reduceIte]

end Score

section Survival

/-- Slot loss still outstanding just before packet q. -/
def outstanding (q : ℕ) (p : UnifiedSpace H R) :=
  if ∃ k, k < q ∧ recoveredThrough dep la c hk r b p k then (0 : ℝ≥0∞)
  else slotLoss dep la c hk r b j T p

private theorem outstanding_meas (q : ℕ) : Measurable (outstanding dep la c hk r b T j q) := by
  refine Measurable.ite ?_ measurable_const (measurable_slotLoss ..)
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (measurable_recoveredThrough dep la c hk r b k)

private theorem outstanding_le (q : ℕ) (p : UnifiedSpace H R) :
    outstanding dep la c hk r b T j q p ≤ 1 := by
  unfold outstanding
  split
  · exact zero_le
  · exact slot_le dep la c hk r b T j p

private theorem outstanding_step (q : ℕ) (p : UnifiedSpace H R) :
    outstanding dep la c hk r b T j (q+1) p + recoveryEvent dep la c hk r b T j q p =
      outstanding dep la c hk r b T j q p := by
  have he : (∃ k, k < q+1 ∧ recoveredThrough dep la c hk r b p k) ↔
      (∃ k, k < q ∧ recoveredThrough dep la c hk r b p k) ∨ recoveredThrough dep la c hk r b p q := by
    constructor
    · rintro ⟨k,hk',hr⟩
      rcases (Nat.le_of_lt_succ hk').eq_or_lt with h | h
      · exact Or.inr (h ▸ hr)
      · exact Or.inl ⟨k,h,hr⟩
    · rintro (⟨k,hk',hr⟩ | h)
      · exact ⟨k,Nat.lt_succ_of_lt hk',hr⟩
      · exact ⟨q,Nat.lt_succ_self q,h⟩
  simp only [outstanding,recoveryEvent,firstRepair,he]
  by_cases h : ∃ k, k < q ∧ recoveredThrough dep la c hk r b p k
  · simp [h]
  by_cases hr : recoveredThrough dep la c hk r b p q <;> simp [h,hr]

variable {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)

/-- Only the credit available before reaching the budget is needed.
This is the same scalar operation as in the native evaluator. -/
def credit (e : ℝ) (q : ℕ) (p : UnifiedSpace H R) :=
  ENNReal.ofReal (cappedCredit e (product dep la c hk r b T j q p)
    (recoveryMass dep la c hk r b T j q p).toReal)

include he in
theorem credit_eq (q : ℕ) (p : UnifiedSpace H R) :
    credit dep la c hk r b T j e q p = min (recoveryMass dep la c hk r b T j q p)
      (1 - weight dep la c hk r b T j e q p) := by
  change ENNReal.ofReal (min _ (1 - protection e _)) = _
  rw [ENNReal.ofReal_min,ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mass_le dep la c hk r b T j q p)),ENNReal.ofReal_sub _ (weight_nonneg he.1 _),
    ENNReal.ofReal_one,weight]

include he in
private theorem credit_meas (q : ℕ) : Measurable (credit dep la c hk r b T j e q) := by
  simp_rw [funext (credit_eq dep la c hk r b T j he q)]
  exact (measurable_recoveryMass ..).min (measurable_const.sub (weight_meas ..))

include he in
theorem credit_stops {q k : ℕ} (p : UnifiedSpace H R) (hq : q ≤ k)
    (h : product dep la c hk r b T j q p ≤ e) :
    credit dep la c hk r b T j e k p = 0 := by
  have hw : 1 ≤ weight dep la c hk r b T j e q p := by
    rw [weight,weight_eq,ite_eq_right (not_lt.mpr h),ENNReal.ofReal_one]
  rw [credit_eq dep la c hk r b T j he,tsub_eq_zero_of_le
    (hw.trans (weight_increases dep la c hk r b T j he p hq)),min_eq_right zero_le]

private theorem mass_support (q : ℕ) (p : UnifiedSpace H R) :
    outstanding dep la c hk r b T j q p = 1 ∨ recoveryMass dep la c hk r b T j q p = 0 := by
  rcases slotLoss_cases dep la c hk r b T j p with hl | hl
  · right
    simp [recoveryMass_eq,recoveryEvent,hl]
  by_cases h : ∃ k, k < q ∧ recoveredThrough dep la c hk r b p k
  · right
    have hr := (recoveredBefore_iff dep la c hk r b q p).mp h
    simp [recoveryMass_eq,pivotal,hr,recoveryEvent,firstRepair,h]
  left
  rw [outstanding,ite_eq_right h,hl]

omit pop support in
private theorem cap_algebra {a w m : ℝ≥0∞} (ha : a ≤ 1) (hw : w ≤ 1) (hm : m ≤ 1)
    (hi : a ≤ w + a * m) : a + m ≤ w + a * m + min m (1 - w) := by
  rcases le_total m (1 - w) with h | h
  · rw [min_eq_left h]
    exact add_le_add hi le_rfl
  rw [min_eq_right h,add_right_comm,add_tsub_cancel_of_le hw]
  have hd : (1 - m) * a + a * m = a := by
    rw [mul_comm a,← add_mul,tsub_add_cancel_of_le hm,one_mul]
  calc
    _ = (1 - m) * a + a * m + m := congrArg (· + m) hd.symm
    _ = (1 - m) * a + m + a * m := add_right_comm ..
    _ ≤ (1 - m) * 1 + m + a * m := add_le_add (add_le_add (mul_le_mul_right ha _) le_rfl) le_rfl
    _ = _ := by rw [mul_one,tsub_add_cancel_of_le hm]

include he in
private theorem account (q : ℕ) (p : UnifiedSpace H R) :
    let w := weight dep la c hk r b T j e
    let f := outstanding dep la c hk r b T j
    w (q+1) p * f (q+1) p + recoveryMass dep la c hk r b T j q p +
      w (q+1) p * recoveryEvent dep la c hk r b T j q p ≤
    w q p * f q p + credit dep la c hk r b T j e q p +
      w (q+1) p * recoveryMass dep la c hk r b T j q p := by
  dsimp only
  rw [add_right_comm,← mul_add,outstanding_step,add_right_comm (_ * _) (credit ..),
    credit_eq dep la c hk r b T j he]
  have hi := weight_increment dep la c hk r b T j he q p
  rcases mass_support dep la c hk r b T j q p with h | h
  · rw [h,mul_one,mul_one]
    exact cap_algebra (weight_unit dep la c hk r b T j he _ _)
      (weight_unit dep la c hk r b T j he _ _) (mass_le ..) hi
  simp only [h,mul_zero,add_zero,min_eq_left zero_le] at hi ⊢
  exact mul_le_mul_left hi _

include he in
private theorem expected_step (q : ℕ) :
    let w := weight dep la c hk r b T j e
    let f := outstanding dep la c hk r b T j
    (∫⁻ p, w (q+1) p * f (q+1) p ∂unifiedMeasure) +
      (∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure) ≤
    (∫⁻ p, w q p * f q p ∂unifiedMeasure) +
      (∫⁻ p, credit dep la c hk r b T j e q p ∂unifiedMeasure) := by
  intro w f
  let paid := fun p => w (q+1) p * recoveryEvent dep la c hk r b T j q p
  have hf : (∫⁻ p, paid p ∂unifiedMeasure) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun p =>
      mul_le_one' (weight_unit dep la c hk r b T j he _ p) (event_le dep la c hk r b T j q p))
    simp
  have hm (n) : Measurable fun p => w n p * f n p :=
    (weight_meas dep la c hk r b T j e _).mul (outstanding_meas dep la c hk r b T j _)
  apply (ENNReal.add_le_add_iff_right hf).mp
  have h := lintegral_mono (μ := unifiedMeasure) (account dep la c hk r b T j he q)
  have hp : Measurable paid := (weight_meas ..).mul (measurable_recoveryEvent ..)
  have hd : Measurable (fun p => w (q+1) p * recoveryMass dep la c hk r b T j q p) :=
    (weight_meas ..).mul (measurable_recoveryMass ..)
  rw [lintegral_add_right _ hp,lintegral_add_right _ hd,
    lintegral_add_left (hm (q+1)),lintegral_add_left (hm q),
    ← weighted_completion dep la c hk r b T j e q] at h
  exact h

include he in
private theorem credit_le (q : ℕ) :
    (∫⁻ p, credit dep la c hk r b T j e q p ∂unifiedMeasure) ≤
    ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure := by
  refine lintegral_mono fun p => ?_
  rw [credit_eq dep la c hk r b T j he]
  exact min_le_left ..

include he in
private theorem accounted_prefix (n : ℕ) :
    (∫⁻ p, weight dep la c hk r b T j e n p *
      outstanding dep la c hk r b T j n p ∂unifiedMeasure) +
      ∑ q ∈ range n, ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure ≤
    ENNReal.ofReal e * (∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) +
      ∑ q ∈ range n, ∫⁻ p, credit dep la c hk r b T j e q p ∂unifiedMeasure := by
  induction n with
  | zero =>
    simp only [weight_zero dep la c hk r b T j he,outstanding,Nat.not_lt_zero,
      false_and,exists_false,↓reduceIte,range_zero,sum_empty,add_zero]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,← add_assoc,add_right_comm,← add_assoc]
    refine (add_le_add (expected_step dep la c hk r b T j he n) le_rfl).trans ?_
    rw [add_right_comm]
    exact add_le_add ih le_rfl

include he in
private theorem expected_prefix (n : ℕ) :
    (∫⁻ p, weight dep la c hk r b T j e n p *
      outstanding dep la c hk r b T j n p ∂unifiedMeasure) ≤
    ENNReal.ofReal e * ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure := by
  have hf : (∑ q ∈ range n, ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun q _ => ne_top_of_le_ne_top ?_
      (lintegral_mono (g := fun _ => 1) (mass_le dep la c hk r b T j q))
    simp
  exact (ENNReal.add_le_add_iff_right hf).mp ((accounted_prefix dep la c hk r b T j he n).trans
    (add_le_add le_rfl (sum_le_sum fun q _ => credit_le dep la c hk r b T j he q)))

end Survival

section Limit

/-- A block that never receives enough distinct timely symbols. -/
def unpaid (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if Erasure.repaired dep la c hk r b p then 0 else slotLoss dep la c hk r b j T p

private theorem unpaid_meas : Measurable (unpaid dep la c hk r b T j) := by
  refine Measurable.ite ?_ measurable_const (measurable_slotLoss ..)
  simp only [Erasure.repaired,← exists_recoveredThrough dep la c hk r b,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q => measurable_recoveredThrough dep la c hk r b q

private theorem unpaid_le (q : ℕ) (p : UnifiedSpace H R) :
    unpaid dep la c hk r b T j p ≤ outstanding dep la c hk r b T j q p := by
  unfold unpaid outstanding
  split
  · exact zero_le
  next h =>
    refine le_of_eq (ite_eq_right ?_).symm
    rintro ⟨k,_,hr⟩
    exact h ((exists_recoveredThrough dep la c hk r b p).mp ⟨k,hr⟩)

variable (e : ℝ)

/-- Use every opportunity, even without a deterministic last packet. -/
def finalWeight (p : UnifiedSpace H R) := ⨆ q, weight dep la c hk r b T j e q p

private theorem final_meas : Measurable (finalWeight dep la c hk r b T j e) :=
  .iSup (weight_meas dep la c hk r b T j e)

/-- Unrepaired losses for which some finite prefix already gave an
opportunity product at most e. -/
def protectedLoss (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if ∃ q, product dep la c hk r b T j q p ≤ e then unpaid dep la c hk r b T j p else 0

private theorem protected_meas : Measurable (protectedLoss dep la c hk r b T j e) := by
  refine Measurable.ite ?_ (unpaid_meas ..) measurable_const
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q => measurableSet_le (product_meas dep la c hk r b T j q)
    measurable_const

/-- Charge every original loss for the unfunded portion of protection.
There is no final success or failure test in this term. -/
def shortfall (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (1 - finalWeight dep la c hk r b T j e p) * slotLoss dep la c hk r b j T p

private theorem shortfall_meas : Measurable (shortfall dep la c hk r b T j e) :=
  (measurable_const.sub (final_meas dep la c hk r b T j e)).mul (measurable_slotLoss ..)

variable {e} (he : e ∈ Set.Icc (0 : ℝ) 1)

include he in
private theorem final_le (p : UnifiedSpace H R) : finalWeight dep la c hk r b T j e p ≤ 1 :=
  iSup_le fun q => weight_unit dep la c hk r b T j he q p

include he in
private theorem weighted_survival :
    (∫⁻ p, finalWeight dep la c hk r b T j e p * unpaid dep la c hk r b T j p ∂unifiedMeasure) ≤
    ENNReal.ofReal e * ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure := by
  let f := fun q p => weight dep la c hk r b T j e q p * unpaid dep la c hk r b T j p
  have hf (q) : Measurable (f q) := (weight_meas dep la c hk r b T j e q).mul (unpaid_meas ..)
  have hm : Monotone f := fun i k h p =>
    mul_le_mul_left (weight_increases dep la c hk r b T j he p h) _
  simp_rw [finalWeight,ENNReal.iSup_mul]
  rw [lintegral_iSup hf hm]
  exact iSup_le fun n => le_trans
    (lintegral_mono fun p => mul_le_mul_right (unpaid_le dep la c hk r b T j n p) _)
    (expected_prefix dep la c hk r b T j he n)

include he in
theorem protectedLoss_le :
    (∫⁻ p, protectedLoss dep la c hk r b T j e p ∂unifiedMeasure) ≤
    ENNReal.ofReal e * ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure := by
  refine le_trans (lintegral_mono fun p => ?_)
    (weighted_survival dep la c hk r b T j he)
  rw [protectedLoss]
  split
  next h =>
    obtain ⟨n,hn⟩ := h
    have hw : 1 ≤ finalWeight dep la c hk r b T j e p := by
      refine le_iSup_of_le n ?_
      rw [weight,weight_eq,ite_eq_right (not_lt.mpr hn),ENNReal.ofReal_one]
    exact le_trans (one_mul _).symm.le (mul_le_mul_left hw _)
  · exact zero_le

include he in
theorem unpaid_le_budget :
    (∫⁻ p, unpaid dep la c hk r b T j p ∂unifiedMeasure) ≤
    ENNReal.ofReal e * (∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) +
      ∫⁻ p, shortfall dep la c hk r b T j e p ∂unifiedMeasure := by
  refine le_trans ?_ (add_le_add (weighted_survival dep la c hk r b T j he) le_rfl)
  rw [← lintegral_add_right _ (shortfall_meas dep la c hk r b T j e)]
  refine lintegral_mono fun p => ?_
  have h : unpaid dep la c hk r b T j p ≤ slotLoss dep la c hk r b j T p := by
    rw [unpaid]; split; exact zero_le; exact le_rfl
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right h _))
  rw [← add_mul,add_tsub_cancel_of_le (final_le dep la c hk r b T j he p),one_mul]

include he in
theorem budget_le_loss :
    ENNReal.ofReal e * (∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) +
      (∫⁻ p, shortfall dep la c hk r b T j e p ∂unifiedMeasure) ≤
    ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ (shortfall_meas dep la c hk r b T j e)]
  refine lintegral_mono fun p => ?_
  have he' : ENNReal.ofReal e ≤ finalWeight dep la c hk r b T j e p :=
    le_iSup_of_le 0 (weight_zero dep la c hk r b T j he p).symm.le
  rw [shortfall,← add_mul]
  have hw := add_le_add he' (le_refl (1 - finalWeight dep la c hk r b T j e p))
  rw [add_tsub_cancel_of_le (final_le dep la c hk r b T j he p)] at hw
  exact (mul_le_mul_left hw _).trans_eq (one_mul _)

end Limit

section Totals

/-- Sum expected block counts by the actual directed packet numbers.
Only the selected original of each lost block can contribute. -/
def bill (f : Fin R → ℕ → ℕ → ℝ≥0∞) :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, f r b j

omit pop support [DecidableEq H] [Fintype H] in
private theorem bill_mono {f g : Fin R → ℕ → ℕ → ℝ≥0∞} (h : ∀ r b j, f r b j ≤ g r b j) :
    bill dep f ≤ bill dep g :=
  mul_le_mul_right (sum_le_sum fun r _ => mul_le_mul_right (tsum_le_tsum fun b =>
    tsum_le_tsum fun j => h r b j) _) _

omit pop support [DecidableEq H] [Fintype H] in
private theorem bill_split (a : ℝ≥0∞) (f g : Fin R → ℕ → ℕ → ℝ≥0∞) :
    bill dep (fun r b j => a * f r b j + g r b j) = a * bill dep f + bill dep g := by
  have h (r) :
      (AlgConfig.ofDeployment dep).capBlock * (∑' b, ∑' j, (a * f r b j + g r b j)) =
      a * ((AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, f r b j) +
      (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, g r b j := by
    simp only [tsum_add,ENNReal.tsum_mul_left,mul_add]
    rw [mul_left_comm]
  simp only [bill,h,sum_add_distrib,← mul_sum,mul_add]
  rw [mul_left_comm]

omit pop support [DecidableEq H] [Fintype H] in
theorem bill_eq_integral (f : Fin R → ℕ → ℕ → UnifiedSpace H R → ℝ≥0∞)
    (hf : ∀ r b j, Measurable (f r b j)) :
    bill dep (fun r b j => ∫⁻ p, f r b j p ∂unifiedMeasure) =
      ∫⁻ p, roomMean (fun r p => (AlgConfig.ofDeployment dep).capBlock *
        ∑' b, ∑' j, f r b j p) p ∂unifiedMeasure := by
  have hb (r b) : Measurable fun p => ∑' j, f r b j p := .tsum (hf r b)
  have hr (r) : Measurable fun p => (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, f r b j p := measurable_const.mul (.tsum (hb r))
  rw [bill,lintegral_mean hr]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_tsum fun b => (hb r b).aemeasurable]
  exact congrArg (_ * ·) (tsum_congr fun b =>
    (lintegral_tsum fun j => (hf r b j).aemeasurable).symm)

private theorem exposure_bill :
    bill dep (fun r b j => ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) =
      Erasure.exposure dep la c hk T := by
  rw [bill_eq_integral dep _ (fun r b j => measurable_slotLoss dep la c hk r b j T),
    Erasure.exposure_eq,Erasure.expectedCount]
  refine lintegral_congr fun p => congrArg (· p) (congrArg roomMean ?_)
  funext r z
  simp only [lostFrames,Nat.cast_mul,Nat.cast_sum,sum_slotLoss]
  rw [sum_handed dep T (fun b p => ((originalLost dep la c hk r b p).toNat : ℝ≥0∞))]

def unpaidFrames :=
  bill dep fun r b j => ∫⁻ p, unpaid dep la c hk r b T j p ∂unifiedMeasure

private theorem unpaid_add_repaired (p : UnifiedSpace H R) :
    (AlgConfig.ofDeployment dep).capBlock * (∑' b, ∑' j, unpaid dep la c hk r b T j p) +
      (repairedLossFrames dep la c hk r T p : ℝ≥0∞) = lostFrames dep la c hk r T p := by
  simp only [repairedLossFrames,lostFrames,Nat.cast_mul,Nat.cast_sum,← mul_add]
  rw [sum_handed dep T (fun b p => ((originalLost dep la c hk r b p &&
    (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat : ℝ≥0∞)),
    sum_handed dep T (fun b p => ((originalLost dep la c hk r b p).toNat : ℝ≥0∞)),
    ← tsum_add]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  cases h : (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;>
    simp [unpaid,Erasure.repaired,h,sum_slotLoss]

theorem unpaid_balance :
    unpaidFrames dep la c hk T + Erasure.expectedCount (fun r p => repairedLossFrames dep la c hk r T p) =
      Erasure.exposure dep la c hk T := by
  let g := fun r p => (repairedLossFrames dep la c hk r T p : ℝ≥0∞)
  have hg : Measurable (roomMean g) :=
    measurable_const.mul (Finset.measurable_sum _ fun r _ => measurable_repairedLossFrames dep la c hk r T)
  rw [unpaidFrames,bill_eq_integral dep _ (fun r b j => unpaid_meas dep la c hk r b T j),
    Erasure.exposure_eq,Erasure.expectedCount,Erasure.expectedCount,
    ← lintegral_add_right _ hg]
  refine lintegral_congr fun p => ?_
  rw [roomMean,roomMean,roomMean,← mul_add,← sum_add_distrib]
  exact congrArg (_ * ·) (sum_congr rfl fun r _ => unpaid_add_repaired dep la c hk r T p)

variable (e : ℝ)

def protectedFrames :=
  bill dep fun r b j => ∫⁻ p, protectedLoss dep la c hk r b T j e p ∂unifiedMeasure

def deficit :=
  bill dep fun r b j => ∫⁻ p, shortfall dep la c hk r b T j e p ∂unifiedMeasure

def wireBound :=
  ENNReal.ofReal e * Erasure.exposure dep la c hk T + deficit dep la c hk T e

variable {e} (he : e ∈ Set.Icc (0 : ℝ) 1)

include he in
/-- Full-prior failures on paths with enough chances cost at most a
fraction e of the original loss exposure, for every e and every T. -/
theorem protectedFrames_le :
    protectedFrames dep la c hk T e ≤ ENNReal.ofReal e * Erasure.exposure dep la c hk T := by
  rw [← exposure_bill,protectedFrames]
  let f := fun r b j => ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure
  refine le_trans (bill_mono dep (g := fun r b j => ENNReal.ofReal e * f r b j + 0)
    (fun r b j => (protectedLoss_le dep la c hk r b T j he).trans (le_self_add))) ?_
  rw [bill_split]
  simp only [f,bill,tsum_zero,mul_zero,sum_const_zero,add_zero,le_refl]

include he in
/-- No delivery or rank hypothesis. Every failure is counted, including
blocks with no copy, no feedback and no parity opportunity. -/
theorem wire_bounds :
    unpaidFrames dep la c hk T ≤ wireBound dep la c hk T e ∧
      wireBound dep la c hk T e ≤ Erasure.exposure dep la c hk T := by
  unfold wireBound unpaidFrames deficit
  rw [← exposure_bill,← bill_split]
  exact ⟨bill_mono dep (fun r b j => unpaid_le_budget dep la c hk r b T j he),
    bill_mono dep (fun r b j => budget_le_loss dep la c hk r b T j he)⟩

end Totals

section Capped

variable (e : ℝ)

/-- Expected credit per original slot. Every term uses only the history
needed to price that packet, with no test for eventual repair. -/
def slotCredit :=
  ∑' q, ∫⁻ p, credit dep la c hk r b T j e q p ∂unifiedMeasure

def creditFrames :=
  bill dep fun r b j => slotCredit dep la c hk r b T j e

def cappedWire := Erasure.exposure dep la c hk T - creditFrames dep la c hk T e

variable {e} (he : e ∈ Set.Icc (0 : ℝ) 1)

include he in
theorem creditFrames_eq :
    creditFrames dep la c hk T e =
      ∫⁻ p, roomMean (fun r z => (AlgConfig.ofDeployment dep).capBlock *
        ∑' b, ∑' j, ∑' q, credit dep la c hk r b T j e q z) p ∂unifiedMeasure := by
  have hs (r b j) : slotCredit dep la c hk r b T j e =
      ∫⁻ p, ∑' q, credit dep la c hk r b T j e q p ∂unifiedMeasure :=
    (lintegral_tsum fun q => (credit_meas dep la c hk r b T j he q).aemeasurable).symm
  simp_rw [creditFrames,hs]
  exact bill_eq_integral dep _ (fun r b j => .tsum (credit_meas dep la c hk r b T j he))

private theorem slot_balance :
    (∫⁻ p, unpaid dep la c hk r b T j p ∂unifiedMeasure) +
      (∑' q, ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure) =
    ∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure := by
  simp_rw [← lintegral_recoveryEvent]
  rw [← lintegral_tsum fun q => (measurable_recoveryEvent dep la c hk r b T j q).aemeasurable,
    ← lintegral_add_left (unpaid_meas dep la c hk r b T j)]
  refine lintegral_congr fun p => ?_
  cases h : (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;>
    simp [recoveryEvent,first_sum,unpaid,Erasure.repaired,h]

omit pop support [DecidableEq H] [Fintype H] in
private theorem bill_add (f g : Fin R → ℕ → ℕ → ℝ≥0∞) :
    bill dep (fun r b j => f r b j + g r b j) = bill dep f + bill dep g := by
  simpa only [one_mul] using bill_split dep 1 f g

/-- Expected mass of the actual successful repairs. -/
def recoveredFrames := Erasure.expectedCount (fun r p => repairedLossFrames dep la c hk r T p)

/-- Paired, nonnegative difference recorded by the evaluator. Unlike
subtracting two Monte Carlo means, this uses the same mass at each step. -/
def omittedFrames (e : ℝ) := bill dep fun r b j =>
  ∑' q, ∫⁻ p, recoveryMass dep la c hk r b T j q p - credit dep la c hk r b T j e q p ∂unifiedMeasure

private theorem recovered_bill :
    bill dep (fun r b j => ∑' q, ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure) =
      recoveredFrames dep la c hk T := by
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T)
    (le_self_add.trans_eq (unpaid_balance dep la c hk T))
  apply (ENNReal.add_right_inj hf).mp
  rw [recoveredFrames,unpaid_balance,unpaidFrames,← bill_add,← exposure_bill]
  simp_rw [slot_balance]

include he in
theorem credit_balance :
    omittedFrames dep la c hk T e + creditFrames dep la c hk T e = recoveredFrames dep la c hk T := by
  rw [omittedFrames,creditFrames,← bill_add,← recovered_bill]
  refine congrArg (bill dep) ?_
  funext r b j
  rw [slotCredit,← tsum_add]
  refine tsum_congr fun q => ?_
  rw [← lintegral_add_right _ (credit_meas dep la c hk r b T j he q)]
  refine lintegral_congr fun p => tsub_add_cancel_of_le ?_
  rw [credit_eq dep la c hk r b T j he]
  exact min_le_left ..

include he in
private theorem slot_budget :
    ENNReal.ofReal e * (∫⁻ p, unpaid dep la c hk r b T j p ∂unifiedMeasure) +
      (∑' q, ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure) ≤
    ENNReal.ofReal e * (∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) +
      slotCredit dep la c hk r b T j e := by
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup]
  refine iSup_le fun n => ?_
  refine le_trans ?_ ((accounted_prefix dep la c hk r b T j he n).trans
    (add_le_add le_rfl (sum_le_tsum _)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (lintegral_mono fun p => ?_) le_rfl
  have hw := weight_increases dep la c hk r b T j he p (Nat.zero_le n)
  simp only [weight_zero dep la c hk r b T j he] at hw
  exact (mul_le_mul_left hw _).trans (mul_le_mul_right (unpaid_le dep la c hk r b T j n p) _)

theorem recovered_le : recoveredFrames dep la c hk T ≤ Erasure.exposure dep la c hk T :=
  le_add_self.trans_eq (unpaid_balance dep la c hk T)

include he in
/-- Only actual repairs finance the truncation error. A path with no
repair opportunities contributes nothing to the paired estimate. -/
theorem omitted_le :
    omittedFrames dep la c hk T e ≤ ENNReal.ofReal e * recoveredFrames dep la c hk T := by
  have h : ENNReal.ofReal e * unpaidFrames dep la c hk T + recoveredFrames dep la c hk T ≤
      ENNReal.ofReal e * Erasure.exposure dep la c hk T + creditFrames dep la c hk T e := by
    rw [unpaidFrames,← recovered_bill,← exposure_bill,creditFrames,← bill_split,← bill_split]
    exact bill_mono dep (fun r b j => slot_budget dep la c hk r b T j he)
  have hf := Erasure.exposure_finite dep la c hk T
  have hb : unpaidFrames dep la c hk T + recoveredFrames dep la c hk T = Erasure.exposure dep la c hk T :=
    unpaid_balance dep la c hk T
  have hu := ne_top_of_le_ne_top hf (le_self_add.trans_eq hb)
  have hc := ne_top_of_le_ne_top hf
    ((le_add_self.trans_eq (credit_balance dep la c hk T he)).trans (recovered_le dep la c hk T))
  rw [← hb,mul_add,add_assoc] at h
  have hs := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu)).mp h
  exact (ENNReal.add_le_add_iff_right hc).mp ((credit_balance dep la c hk T he).le.trans hs)

include he in
theorem capped_eq :
    cappedWire dep la c hk T e = unpaidFrames dep la c hk T + omittedFrames dep la c hk T e := by
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T)
    ((le_add_self.trans_eq (credit_balance dep la c hk T he)).trans (recovered_le dep la c hk T))
  refine (ENNReal.eq_sub_of_add_eq hf ?_).symm
  rw [add_assoc,credit_balance dep la c hk T he,recoveredFrames,unpaid_balance]

include he in
theorem capped_bounds :
    unpaidFrames dep la c hk T ≤ cappedWire dep la c hk T e ∧
    cappedWire dep la c hk T e ≤ unpaidFrames dep la c hk T +
      ENNReal.ofReal e * recoveredFrames dep la c hk T := by
  rw [capped_eq dep la c hk T he]
  exact ⟨le_self_add,add_le_add le_rfl (omitted_le dep la c hk T he)⟩

include he in
private theorem growth (q : ℕ) (p : UnifiedSpace H R) :
    weight dep la c hk r b T j e (q+1) p ≤ weight dep la c hk r b T j e q p +
      credit dep la c hk r b T j e q p := by
  have ha := weight_unit dep la c hk r b T j he (q+1) p
  rw [credit_eq dep la c hk r b T j he,← min_add_add_left,
    add_tsub_cancel_of_le (weight_unit dep la c hk r b T j he q p)]
  refine le_min ((weight_increment dep la c hk r b T j he q p).trans ?_) ha
  exact add_le_add le_rfl ((mul_le_mul_left ha _).trans_eq (one_mul _))

include he in
private theorem slot_improvement :
    (∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) ≤
      ENNReal.ofReal e * (∫⁻ p, slotLoss dep la c hk r b j T p ∂unifiedMeasure) +
      (∫⁻ p, shortfall dep la c hk r b T j e p ∂unifiedMeasure) + slotCredit dep la c hk r b T j e := by
  have ha : Measurable fun p => ∑' q, credit dep la c hk r b T j e q p :=
    .tsum (credit_meas dep la c hk r b T j he)
  rw [slotCredit,← lintegral_tsum fun q => (credit_meas dep la c hk r b T j he q).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ (shortfall_meas ..),
    ← lintegral_add_right _ ha]
  refine lintegral_mono fun p => ?_
  have hi (n : ℕ) : weight dep la c hk r b T j e n p ≤ ENNReal.ofReal e +
      ∑ q ∈ range n, credit dep la c hk r b T j e q p := by
    induction n with
    | zero => rw [weight_zero dep la c hk r b T j he,range_zero,sum_empty,add_zero]
    | succ n ih =>
      rw [sum_range_succ,← add_assoc]
      exact (growth dep la c hk r b T j he n p).trans (add_le_add ih le_rfl)
  have hu : finalWeight dep la c hk r b T j e p ≤
      ENNReal.ofReal e + ∑' q, credit dep la c hk r b T j e q p :=
    iSup_le fun n => (hi n).trans (add_le_add le_rfl (sum_le_tsum _))
  rcases slotLoss_cases dep la c hk r b T j p with h | h
  · rw [h]; exact zero_le
  rw [shortfall,h,mul_one,mul_one,add_right_comm]
  exact le_tsub_add.trans (by rw [add_comm]; exact add_le_add hu le_rfl)

include he in
theorem capped_le_wireBound : cappedWire dep la c hk T e ≤ wireBound dep la c hk T e := by
  apply tsub_le_iff_right.mpr
  rw [creditFrames,wireBound,deficit,← exposure_bill,← bill_split,← bill_add]
  exact bill_mono dep (fun r b j => slot_improvement dep la c hk r b T j he)

end Capped

section Crossing

/-- Use the full mass of every opportunity reached before stopping.
The threshold is tested before drawing the packet's MAC and drop variables. -/
def stoppedCredit (e : ℝ) (q : ℕ) (p : UnifiedSpace H R) :=
  ENNReal.ofReal (throughCredit e (product dep la c hk r b T j q p)
    (recoveryMass dep la c hk r b T j q p).toReal)

variable (e : ℝ)

theorem stoppedCredit_eq (q : ℕ) (p : UnifiedSpace H R) :
    stoppedCredit dep la c hk r b T j e q p =
      if e < product dep la c hk r b T j q p then recoveryMass dep la c hk r b T j q p else 0 := by
  change ENNReal.ofReal (if decide (e < product dep la c hk r b T j q p) then
    (recoveryMass dep la c hk r b T j q p).toReal else 0) = _
  simp only [decide_eq_true_eq]
  split
  · exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (mass_le dep la c hk r b T j q p))
  · exact ENNReal.ofReal_zero

private theorem stoppedCredit_meas (q : ℕ) :
    Measurable (stoppedCredit dep la c hk r b T j e q) := by
  rw [funext (stoppedCredit_eq dep la c hk r b T j e q)]
  exact Measurable.ite (measurableSet_lt measurable_const (product_meas ..))
    (measurable_recoveryMass ..) measurable_const

private theorem product_decreases (p : UnifiedSpace H R) :
    Antitone fun q => product dep la c hk r b T j q p := by
  refine antitone_nat_of_succ_le fun q => ?_
  rw [product]
  exact mul_le_of_le_one_right (product_nonneg ..) (sub_le_self _ ENNReal.toReal_nonneg)

/-- No later mass is needed after the first crossing, including equality. -/
theorem stoppedCredit_stops {q k : ℕ} (p : UnifiedSpace H R) (hq : q ≤ k)
    (h : product dep la c hk r b T j q p ≤ e) :
    stoppedCredit dep la c hk r b T j e k p = 0 := by
  rw [stoppedCredit_eq,ite_eq_right
    (not_lt.mpr ((product_decreases dep la c hk r b T j p hq).trans h))]

variable {e} (he : e ∈ Set.Icc (0 : ℝ) 1)

include he in
theorem stoppedCredit_bounds (q : ℕ) (p : UnifiedSpace H R) :
    credit dep la c hk r b T j e q p ≤ stoppedCredit dep la c hk r b T j e q p ∧
    stoppedCredit dep la c hk r b T j e q p ≤ recoveryMass dep la c hk r b T j q p := by
  rw [stoppedCredit_eq]
  split
  · rw [credit_eq dep la c hk r b T j he]
    exact ⟨min_le_left ..,le_rfl⟩
  next h =>
    rw [credit_stops dep la c hk r b T j he p le_rfl (le_of_not_gt h)]
    exact ⟨le_rfl,zero_le⟩

include he in
/-- The excess can occur only at a strict crossing. If s is the
incoming product, the extra mass is the positive part of
(e - s * (1 - m)) / s. In particular this handles a certain repair. -/
theorem crossing_formula (q : ℕ) (p : UnifiedSpace H R) :
    let s := product dep la c hk r b T j q p
    stoppedCredit dep la c hk r b T j e q p - credit dep la c hk r b T j e q p =
      if e < s then ENNReal.ofReal ((e - product dep la c hk r b T j (q+1) p) / s) else 0 := by
  intro s
  rw [stoppedCredit_eq]
  by_cases h : e < s
  · rw [ite_eq_left h,ite_eq_left h]
    let m := recoveryMass dep la c hk r b T j q p
    have hm : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le ..)
    have hs := he.1.trans_lt h
    have hw : 0 ≤ 1 - e / s := sub_nonneg.mpr ((div_le_one hs).mpr h.le)
    have hc : credit dep la c hk r b T j e q p = ENNReal.ofReal (min m.toReal (1 - e/s)) := by
      change ENNReal.ofReal (min m.toReal (1 - protection e s)) = _
      rw [weight_eq,ite_eq_left h]
    have hx : (e - product dep la c hk r b T j (q+1) p) / s = m.toReal - (1 - e/s) := by
      change (e - s * (1 - m.toReal)) / s = _
      rw [sub_div,mul_div_cancel_left₀ _ hs.ne']
      ring
    rw [hc,hx]
    rcases le_total m.toReal (1 - e/s) with hl | hl
    · rw [min_eq_left hl,ENNReal.ofReal_toReal hm,tsub_self,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hl)]
    · rw [min_eq_right hl,ENNReal.ofReal_sub _ hw,ENNReal.ofReal_toReal hm]
  · rw [ite_eq_right h,ite_eq_right h,zero_tsub]

/-- Expected credit using the packet that first reaches the cutoff. -/
def throughFrames (e : ℝ) := bill dep fun r b j =>
  ∑' q, ∫⁻ p, stoppedCredit dep la c hk r b T j e q p ∂unifiedMeasure

/-- Part of the clipped error that was already priced by the crossing packet. -/
def crossingFrames (e : ℝ) := bill dep fun r b j =>
  ∑' q, ∫⁻ p, stoppedCredit dep la c hk r b T j e q p - credit dep la c hk r b T j e q p
    ∂unifiedMeasure

/-- Only later opportunities contribute to this residual. -/
def laterFrames (e : ℝ) := bill dep fun r b j =>
  ∑' q, ∫⁻ p, recoveryMass dep la c hk r b T j q p - stoppedCredit dep la c hk r b T j e q p
    ∂unifiedMeasure

theorem throughFrames_eq (e : ℝ) :
    throughFrames dep la c hk T e =
      ∫⁻ p, roomMean (fun r z => (AlgConfig.ofDeployment dep).capBlock *
        ∑' b, ∑' j, ∑' q, stoppedCredit dep la c hk r b T j e q z) p ∂unifiedMeasure := by
  have hs (r b j) : (∑' q, ∫⁻ p, stoppedCredit dep la c hk r b T j e q p ∂unifiedMeasure) =
      ∫⁻ p, ∑' q, stoppedCredit dep la c hk r b T j e q p ∂unifiedMeasure :=
    (lintegral_tsum fun q => (stoppedCredit_meas dep la c hk r b T j e q).aemeasurable).symm
  simp_rw [throughFrames,hs]
  exact bill_eq_integral dep _ (fun r b j => .tsum (stoppedCredit_meas dep la c hk r b T j e))

theorem laterFrames_mono : Monotone (laterFrames dep la c hk T) := by
  intro a b hab
  refine bill_mono dep fun r k j => tsum_le_tsum fun q => lintegral_mono fun p => ?_
  refine tsub_le_tsub le_rfl ?_
  rw [stoppedCredit_eq,stoppedCredit_eq]
  split
  next h => rw [ite_eq_left (hab.trans_lt h)]
  · exact zero_le

include he in
theorem through_balance :
    laterFrames dep la c hk T e + throughFrames dep la c hk T e = recoveredFrames dep la c hk T := by
  rw [laterFrames,throughFrames,← bill_add,← recovered_bill]
  refine congrArg (bill dep) ?_
  funext r b j
  rw [← tsum_add]
  refine tsum_congr fun q => ?_
  rw [← lintegral_add_right _ (stoppedCredit_meas dep la c hk r b T j e q)]
  exact lintegral_congr fun p =>
    tsub_add_cancel_of_le (stoppedCredit_bounds dep la c hk r b T j he q p).2

include he in
theorem crossing_balance :
    laterFrames dep la c hk T e + crossingFrames dep la c hk T e = omittedFrames dep la c hk T e := by
  rw [laterFrames,crossingFrames,← bill_add,omittedFrames]
  refine congrArg (bill dep) ?_
  funext r b j
  rw [← tsum_add]
  refine tsum_congr fun q => ?_
  have hm : Measurable fun p => stoppedCredit dep la c hk r b T j e q p -
      credit dep la c hk r b T j e q p :=
    (stoppedCredit_meas dep la c hk r b T j e q).sub (credit_meas dep la c hk r b T j he q)
  rw [← lintegral_add_right _ hm]
  refine lintegral_congr fun p => ?_
  obtain ⟨ha,hb⟩ := stoppedCredit_bounds dep la c hk r b T j he q p
  exact tsub_add_tsub_cancel hb ha

include he in
theorem laterFrames_le :
    laterFrames dep la c hk T e ≤ ENNReal.ofReal e * recoveredFrames dep la c hk T -
      crossingFrames dep la c hk T e := by
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T)
    (recovered_le dep la c hk T)
  have h := (crossing_balance dep la c hk T he).le.trans (omitted_le dep la c hk T he)
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) (le_add_self.trans h)) h

include he in
theorem through_wire_eq :
    Erasure.exposure dep la c hk T - throughFrames dep la c hk T e =
      unpaidFrames dep la c hk T + laterFrames dep la c hk T e := by
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T)
    ((le_add_self.trans_eq (through_balance dep la c hk T he)).trans (recovered_le dep la c hk T))
  refine (ENNReal.eq_sub_of_add_eq hf ?_).symm
  rw [add_assoc,through_balance dep la c hk T he,recoveredFrames,unpaid_balance]

/-- For e < 1 this allowance uses only the mass retained through
the cutoff and the gain at the crossing. Average before clipping.
At unit budget the controller need not be followed past the loss. -/
def stoppedBudget (e : ℝ) : ℝ :=
  stoppedAllowance e (throughFrames dep la c hk T e).toReal (crossingFrames dep la c hk T e).toReal
    (Erasure.exposure dep la c hk T).toReal

private theorem recovered_finite :
    recoveredFrames dep la c hk T ≠ ⊤ :=
  ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T) (recovered_le dep la c hk T)

/-- The difference between the stopped allowance and the later credit
is exactly the original budget slack divided by 1 - e. No independence
between successive opportunities is used. -/
theorem stoppedBudget_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    stoppedBudget dep la c hk T a = (laterFrames dep la c hk T a).toReal +
      (a * (recoveredFrames dep la c hk T).toReal - (omittedFrames dep la c hk T a).toReal) /
        (1 - a) := by
  have h : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1,ha.2.le⟩
  have hf := recovered_finite dep la c hk T
  have ho := ne_top_of_le_ne_top hf (le_self_add.trans_eq (credit_balance dep la c hk T h))
  have hr := through_balance dep la c hk T h
  have hg := crossing_balance dep la c hk T h
  obtain ⟨hl,ht⟩ := ENNReal.add_ne_top.mp (hr.trans_ne hf)
  have hc := ne_top_of_le_ne_top ho (le_add_self.trans_eq hg)
  change (if decide (a < 1) then
    (a * (throughFrames dep la c hk T a).toReal - (crossingFrames dep la c hk T a).toReal) /
      (1 - a) else (Erasure.exposure dep la c hk T).toReal) = _
  rw [ite_eq_left (decide_eq_true ha.2),← hr,← hg,ENNReal.toReal_add hl ht,ENNReal.toReal_add hl hc]
  apply (div_eq_iff (sub_pos.mpr ha.2).ne').mpr
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr ha.2).ne']
  ring

include he in
theorem laterFrames_le_stoppedBudget :
    laterFrames dep la c hk T e ≤ ENNReal.ofReal (stoppedBudget dep la c hk T e) := by
  rcases he.2.eq_or_lt with h | h
  · subst e
    have hu : stoppedBudget dep la c hk T 1 = (Erasure.exposure dep la c hk T).toReal :=
      ite_eq_right (show ¬ decide ((1 : ℝ) < 1) = true by simp)
    rw [hu,ENNReal.ofReal_toReal (Erasure.exposure_finite dep la c hk T)]
    exact (le_self_add.trans_eq (through_balance dep la c hk T he)).trans (recovered_le dep la c hk T)
  · have hf := recovered_finite dep la c hk T
    have hl := ne_top_of_le_ne_top hf (le_self_add.trans_eq (through_balance dep la c hk T he))
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
      (omitted_le dep la c hk T he)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal he.1] at hb
    rw [stoppedBudget_eq dep la c hk T (show e ∈ Set.Ico (0 : ℝ) 1 from ⟨he.1,h⟩)]
    exact (ENNReal.ofReal_toReal hl).ge.trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.le))))

end Crossing

section Charge

theorem unpaid_eq (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    unpaidFrames dep la c hk T = Erasure.residual dep la c hk T n := by
  have h := unpaid_balance dep la c hk T
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T) (le_add_self.trans_eq h)
  exact (ENNReal.add_left_inj hf).mp (h.trans (Erasure.residual_add_repaired dep la c hk T n hn).symm)

/-- The two signed corrections convert wire losses to playback. -/
def charge (e : ℝ) :=
  cappedWire dep la c hk T e + Erasure.expectedCount (fun r p => playbackDebit dep la c hk r T p) -
    Erasure.expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)

/-- Convert the wire charge into a playback charge. Keep both sides of
the adjustment separate until after averaging over the same prior. -/
def throughChargeFor (e : ℝ) (count : Fin R → UnifiedSpace H R → ℕ) :=
  Erasure.exposure dep la c hk T - throughFrames dep la c hk T e +
    Erasure.expectedCount (fun r p => otherLateFrames dep la c hk r T p +
      (count r p - lateFrames dep la c hk r T p)) -
    Erasure.expectedCount (fun r p => lateFrames dep la c hk r T p - count r p)

/-- Use the full crossing packet, then apply the same playback debit and refund. -/
def throughCharge (e : ℝ) :=
  throughChargeFor dep la c hk T e (fun r p => playbackMaximum dep la c hk r T p)

/-- Removing excess playback counts can only decrease the debit and
increase the credit. No independence of these two terms is needed. -/
theorem throughChargeFor_mono (e : ℝ) : Monotone (throughChargeFor dep la c hk T e) := by
  intro f g h
  refine tsub_le_tsub (add_le_add le_rfl (lintegral_mono fun p => ?_))
    (lintegral_mono fun p => ?_)
  · exact mul_le_mul_right (sum_le_sum fun r _ => Nat.cast_le.mpr
      (Nat.add_le_add_left (Nat.sub_le_sub_right (h r p) _) _)) _
  · exact mul_le_mul_right (sum_le_sum fun r _ => Nat.cast_le.mpr
      (Nat.sub_le_sub_left (h r p) _)) _

private theorem refund_le :
    Erasure.expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p) ≤
    unpaidFrames dep la c hk T + Erasure.expectedCount (fun r p => playbackDebit dep la c hk r T p) := by
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T) (recovered_le dep la c hk T)
  apply (ENNReal.add_le_add_iff_left hf).mp
  rw [← add_assoc,add_comm (recoveredFrames ..) (unpaidFrames ..),recoveredFrames,
    unpaid_balance,Erasure.exposure_eq]
  unfold Erasure.expectedCount
  have hm {f : Fin R → UnifiedSpace H R → ℕ} (h : ∀ r, Measurable fun p => (f r p : ℝ≥0∞)) :
      Measurable (roomMean fun r p => (f r p : ℝ≥0∞)) :=
    measurable_const.mul (Finset.measurable_sum _ fun r _ => h r)
  rw [← lintegral_add_left (hm (fun r => measurable_repairedLossFrames dep la c hk r T)),
    ← lintegral_add_left (hm (fun r => measurable_lostFrames dep la c hk r T))]
  refine lintegral_mono fun p => ?_
  simp only [roomMean,← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  rw [← Nat.cast_add,← Nat.cast_add]
  exact Nat.cast_le.mpr (le_add_self.trans_eq (playback_balance dep la c hk r T p))

private theorem with_refund (extra : ℝ≥0∞) (n : ℕ)
    (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    unpaidFrames dep la c hk T + extra +
      Erasure.expectedCount (fun r p => playbackDebit dep la c hk r T p) -
      Erasure.expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p) =
    Erasure.charge dep la c hk T n + extra := by
  let refund := fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p
  have hf : Erasure.expectedCount refund ≠ ⊤ := by
    refine roomMean_finite (N := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊) fun r p => ?_
    refine le_trans (Nat.sub_le _ _) (le_trans (Nat.mul_le_mul_left _ ?_) (handoverFrames_le dep T p))
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (sum_le_sum fun b (_ : b ∈ handoversBefore dep p T) =>
        Bool.toNat_le (physicalLate dep la c hk p r b (physicalPrice dep la c hk p r b)))
  have hc : AddLECancellable (Erasure.expectedCount refund) :=
    fun _ _ => (ENNReal.add_le_add_iff_left hf).mp
  rw [Erasure.charge,← unpaid_eq dep la c hk T n hn,
    add_right_comm,hc.tsub_add_eq_add_tsub (refund_le dep la c hk T)]

/-- The signed playback correction does not clip away any excess.
The difference equals the expected sum of nonnegative omitted masses. -/
theorem charge_eq {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    charge dep la c hk T e = Erasure.charge dep la c hk T n + omittedFrames dep la c hk T e := by
  rw [charge,capped_eq dep la c hk T he,with_refund dep la c hk T _ n hn]

theorem throughCharge_eq {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    throughCharge dep la c hk T e = Erasure.charge dep la c hk T n + laterFrames dep la c hk T e := by
  change Erasure.exposure dep la c hk T - throughFrames dep la c hk T e +
    Erasure.expectedCount (fun r p => playbackDebit dep la c hk r T p) -
    Erasure.expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)
      = _
  rw [through_wire_eq dep la c hk T he,with_refund dep la c hk T _ n hn]

theorem charge_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    Erasure.charge dep la c hk T n ≤ charge dep la c hk T e ∧
    charge dep la c hk T e ≤ Erasure.charge dep la c hk T n +
      ENNReal.ofReal e * recoveredFrames dep la c hk T := by
  rw [charge_eq dep la c hk T he n hn]
  exact ⟨le_self_add,add_le_add le_rfl (omitted_le dep la c hk T he)⟩

end Charge
end Unisono.Solutions.Tight.Protection
