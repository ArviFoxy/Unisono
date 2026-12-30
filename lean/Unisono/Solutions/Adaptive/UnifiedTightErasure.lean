-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightRisk

/-!
# Joint loss of data and reserved packets of a coding group

Integrate the fresh packet uniforms in reverse handover order. Earlier
losses, the capture mask and all shared disturbances stay fixed at
each step. The resulting finite recursion is evaluated before averaging
over the full prior. It does not multiply marginal loss probabilities.
-/
@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight.Erasure
open MeasureTheory Finset
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive
  (countTo_le countTo_succ codedSendOf)

variable [pop : WorldPrior ℝ] [support : TimingSupport pop]
variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (T : Time)

section Ordinal
variable (p : UnifiedSpace H R)

/-- Original packet numbers increase strictly along each link. Control
traffic, retries and extra parity in either batch can only add to the count. -/
theorem index_lt {a b j q : ℕ} (hab : a < b)
    (ha : originalIndex dep la c hk p r a = some j)
    (hb : originalIndex dep la c hk p r b = some q) : j < q := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let n := handoverStep dep la c hk p
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let dst := dep.host r
  have hn : n a < n b := by
    have hm : Monotone (fun m => (σ.states w la m).handedNext) := by
      refine monotone_nat_of_le_succ fun m => ?_
      rcases handedNext_succ σ w la m with he | ⟨_,he⟩
      · exact he.ge
      · exact (Nat.le_succ _).trans he.ge
    have he (k) : (σ.states w la (n k)).handedNext = k :=
      (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la k)).1
    exact lt_of_not_ge fun h => (not_le.mpr hab) ((he b).ge.trans ((hm h).trans (he a).le))
  have hm : Monotone (fun m => (σ.states w la m).sentCount dep.sender dst) :=
    monotone_nat_of_le_succ fun m => (Nat.le_add_right _ _).trans (sent_step σ w la _ _ m).ge
  refine lt_of_lt_of_le ?_ ((hm (show n a+1 ≤ n b from hn)).trans (systematicIndex_ge _ _ hb))
  have hs := (handover_facts dep la c hk p a).2.2
  dsimp only
  rw [sent_step,hs]
  let f := codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock
  obtain ⟨l,msg,hget,hnum⟩ := systematicIndex_spec _ _ _ _ f ha
  let batch := (handoverBatch dep la c hk p a).map fun x => (x.1,x.2.1,f x.2.2)
  have hle := countTo_le batch (l+1) dst
  unfold batch dst at hle
  rw [countTo_succ (j := dep.host r) hget rfl] at hle
  rw [← hnum]
  exact Nat.add_lt_add_left hle _

end Ordinal

-- One packet per handover. Increasing its offset preserves packet order
-- even when the sender chooses its original ordinals adaptively.
variable (shift : ℕ → ℕ)

/-- Actual loss and its pre-transmission mass. Both vanish outside the
horizon and for unsent blocks. Only one ordinal can contribute. -/
def hit (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ∑' q, offsetLoss dep la c hk r b q T (shift b) p

def price (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ∑' q, slotRisk dep la c hk r b q T p

private theorem hit_meas (b : ℕ) : Measurable (hit dep la c hk r T shift b) :=
  .tsum fun q => measurable_offsetLoss dep la c hk r b q T (shift b)

private theorem price_meas (b : ℕ) : Measurable (price dep la c hk r T b) :=
  .tsum fun q => measurable_slotRisk dep la c hk r b q T

private theorem hit_le (b : ℕ) (p : UnifiedSpace H R) : hit dep la c hk r T shift b p ≤ 1 := by
  rw [hit,sum_offsetLoss]
  split
  · exact_mod_cast Bool.toNat_le _
  · exact zero_le

omit pop support [DecidableEq H] [Fintype H] in
private theorem risk_unit (x : LossInputs ℝ) (hm : x.mac ∈ Set.Icc (0 : ℝ) 1)
    (hd : x.drop ∈ Set.Icc (0 : ℝ) 1) : x.risk ∈ Set.Icc (0 : ℝ) 1 := by
  rw [LossInputs.risk]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  change 0 ≤ x.mac + (1-x.mac)*x.drop ∧ x.mac + (1-x.mac)*x.drop ≤ 1
  have hx := sub_nonneg.mpr hm.2
  exact ⟨add_nonneg hm.1 (mul_nonneg hx hd.1),
    by linarith only [mul_le_mul_of_nonneg_left hd.2 hx]⟩

private theorem price_le (b : ℕ) (p : UnifiedSpace H R) : price dep la c hk r T b p ≤ 1 := by
  rw [price,sum_slotRisk]
  unfold originalRisk
  split_ifs <;> try exact zero_le
  obtain ⟨hm,hd⟩ := inputs_valid dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b)
  exact ENNReal.ofReal_le_one.mpr (risk_unit _ hm hd).2

/-- An earlier outcome is unchanged when the fresh MAC and drop draws
at the selected packet q are refreshed. -/
private theorem earlier_hit (hm : Monotone shift) {a b q : ℕ} (h : a < b) (p : UnifiedSpace H R)
    (hs : originalSelected dep la c hk r b q T p) (u v : ℝ) :
    hit dep la c hk r T shift a (redrawPacket p dep.sender (dep.host r) (q + shift b) u v) =
      hit dep la c hk r T shift a p := by
  have hs' := (refreshed_selection dep la c hk r b T q (q + shift b) p (Nat.le_add_right ..) u v).1.mp hs
  refine tsum_congr fun j => ?_
  by_cases hj : j < q
  · exact (earlier_offset dep la c hk r a T j (q + shift b) p (shift a)
      (Nat.add_lt_add_of_lt_of_le hj (hm h.le)) u v).1
  have hn (z : UnifiedSpace H R) (hz : originalSelected dep la c hk r b q T z) :
      ¬originalSelected dep la c hk r a j T z :=
    fun ha => hj (index_lt dep la c hk r z h ha.2.2 hz.2.2)
  simp only [offsetLoss,hn _ hs,hn _ hs',↓reduceIte]

def Fixed (f : UnifiedSpace H R → ℝ≥0∞) : Prop :=
  ∀ p q u v, f (redrawPacket p dep.sender (dep.host r) q u v) = f p

private theorem price_fixed (hb : tightFreshAudioBudgetOk dep la c kn) (b : ℕ) :
    Fixed dep r (price dep la c hk r T b) := by
  intro p q u v
  have he := redraw_off p dep.sender (dep.host r) q u v le_rfl
  let z := redrawPacket p dep.sender (dep.host r) q u v
  have hs : (unifiedWorld dep p).source = (unifiedWorld dep z).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 dep.sender (dep.host r) q he).2.1
  have hi (s) : lossInputsAt dep p dep.sender (dep.host r) s =
      lossInputsAt dep z dep.sender (dep.host r) s :=
    inputs_unaffected dep dep.sender (dep.host r) q p.1 he s
  unfold z at hs hi
  simp only [price,sum_slotRisk,originalRisk_of_budget dep la c hk r b hb,
    handoverRisk,mem_handoversBefore]
  simp only [← hs,← hi]
  refine if_congr ?_ rfl rfl
  exact iff_of_eq (congrArg (fun s => s.handed b < T) hs.symm)

section Weighted
variable {w : UnifiedSpace H R → ℝ≥0∞} (hw : Measurable w)
  (hbound : ∀ p, w p ≤ 1) (b : ℕ)
  (hbefore : ∀ q p, originalSelected dep la c hk r b q T p → ∀ u v,
    w (redrawPacket p dep.sender (dep.host r) (q + shift b) u v) = w p)

include hw hbound hbefore in
private theorem slot_integral (q : ℕ) :
    (∫⁻ p, w p * offsetLoss dep la c hk r b q T (shift b) p ∂unifiedMeasure) =
    ∫⁻ p, w p * slotRisk dep la c hk r b q T p ∂unifiedMeasure := by
  let A := DynCoord.pktMacU (R := R) dep.sender (dep.host r) (q + shift b)
  let B := DynCoord.pktDropU (R := R) dep.sender (dep.host r) (q + shift b)
  have hm : Measurable (fun p => w p * offsetLoss dep la c hk r b q T (shift b) p) := hw.mul (measurable_offsetLoss dep la c hk r b q T (shift b))
  rw [← lintegral_avg B hm, ← lintegral_avg A (measurable_avg B hm),slotRisk_offset dep la c hk r b q T (shift b)]
  refine lintegral_congr fun p => ?_
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (hbound p)
  let z := redrawPacket p dep.sender (dep.host r) (q + shift b)
  let f := offsetLoss dep la c hk r b q T (shift b)
  change (∫⁻ u, ∫⁻ v, w (z u v) * f (z u v) ∂unitUniform ∂unitUniform) =
    w p * (∫⁻ u, ∫⁻ v, f (z u v) ∂unitUniform ∂unitUniform)
  rw [← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun v => ?_
  by_cases h : originalSelected dep la c hk r b q T p
  · exact congrArg (· * f (z u v)) (hbefore q p h u v)
  have hn : ¬originalSelected dep la c hk r b q T (z u v) :=
    mt (refreshed_selection dep la c hk r b T q (q + shift b) p (Nat.le_add_right ..) u v).1.mpr h
  simp only [f, offsetLoss,hn,↓reduceIte,mul_zero]

include hw hbound hbefore in
/-- Average a selected packet's loss under a bounded measurable weight
that stays fixed when its own MAC and drop uniforms are refreshed. -/
theorem weighted_hit :
    (∫⁻ p, w p * hit dep la c hk r T shift b p ∂unifiedMeasure) =
    ∫⁻ p, w p * price dep la c hk r T b p ∂unifiedMeasure := by
  simp only [hit,price,← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun q p => w p * offsetLoss dep la c hk r b q T (shift b) p) (fun q => (hw.mul (measurable_offsetLoss dep la c hk r b q T (shift b))).aemeasurable),
    lintegral_tsum (f := fun q p => w p * slotRisk dep la c hk r b q T p) (fun q => (hw.mul (measurable_slotRisk dep la c hk r b q T)).aemeasurable)]
  exact tsum_congr fun q => slot_integral dep la c hk r T shift hw hbound b hbefore q

omit pop support [DecidableEq H] [Fintype H] in
include hw hbound in
private theorem integral_survival {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ p, f p ≤ 1) :
    (∫⁻ p, w p * (1 - f p) ∂unifiedMeasure) =
      (∫⁻ p, w p ∂unifiedMeasure) - ∫⁻ p, w p * f p ∂unifiedMeasure := by
  have he (p) : w p * (1-f p) = w p - w p * f p := by
    rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hbound p)),mul_one]
  have hle (p) : w p * f p ≤ w p := (mul_le_mul_right (h p) _).trans_eq (mul_one _)
  simp_rw [he]
  refine lintegral_sub (hw.mul hf) ?_ (ae_of_all _ hle)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono
    (g := fun _ => (1 : ℝ≥0∞)) (fun p => (hle p).trans (hbound p)))
  simp

include hw hbound hbefore in
private theorem weighted_survival :
    (∫⁻ p, w p * (1 - hit dep la c hk r T shift b p) ∂unifiedMeasure) =
    ∫⁻ p, w p * (1 - price dep la c hk r T b p) ∂unifiedMeasure := by
  rw [integral_survival hw hbound (hit_meas dep la c hk r T shift b) (hit_le dep la c hk r T shift b),
    integral_survival hw hbound (price_meas dep la c hk r T b) (price_le dep la c hk r T b),
    weighted_hit dep la c hk r T shift hw hbound b hbefore]

end Weighted

section Mass

/-- Entry n gives the mass of at most n erasures. If a occurs in the
list, it must be one of those erasures. -/
def mass (a : ℕ) (f : ℕ → ℝ≥0∞) : List ℕ → ℕ → ℝ≥0∞
  | [], _ => 1
  | b :: bs, n =>
    (if b = a then 0 else (1 - f b) * mass a f bs n) +
    (if n = 0 then 0 else f b * mass a f bs (n-1))

omit pop support in
private theorem mass_congr (a : ℕ) {f g : ℕ → ℝ≥0∞} (xs : List ℕ) (n : ℕ)
    (h : ∀ b ∈ xs, f b = g b) : mass a f xs n = mass a g xs n := by
  induction xs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [mass,h.1,ih _ h.2]

omit pop support in
private theorem mass_meas {Ω : Type} [MeasurableSpace Ω] (a : ℕ)
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ b, Measurable (f b)) (xs : List ℕ) (n : ℕ) :
    Measurable (fun p => mass a (fun b => f b p) xs n) := by
  induction xs generalizing n with
  | nil => exact measurable_const
  | cons b bs ih =>
    simp only [mass]
    exact (Measurable.ite (MeasurableSet.const _) measurable_const
      ((measurable_const.sub (hf b)).mul (ih n))).add
      (.ite (MeasurableSet.const _) measurable_const ((hf b).mul (ih (n-1))))

omit pop support in
private theorem mass_le (a : ℕ) {f : ℕ → ℝ≥0∞} (hf : ∀ b, f b ≤ 1)
    (xs : List ℕ) (n : ℕ) : mass a f xs n ≤ 1 := by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [mass]
    refine le_trans (b := 1 - f b + f b) (add_le_add ?_ ?_) (tsub_add_cancel_of_le (hf b)).le
    · split
      · exact zero_le
      · exact (mul_le_mul_right (ih n) _).trans_eq (mul_one _)
    · split
      · exact zero_le
      · exact (mul_le_mul_right (ih (n-1)) _).trans_eq (mul_one _)

omit pop support in
private theorem mass_bit (a : ℕ) (f : ℕ → Bool) (xs : List ℕ) (n : ℕ) :
    mass a (fun j => (f j).toNat) xs n =
      if (a ∈ xs → f a = true) ∧ xs.countP f ≤ n then 1 else 0 := by
  induction xs generalizing n with
  | nil => simp [mass]
  | cons b bs ih =>
    by_cases he : b = a
    · subst b
      cases h : f a <;> cases n <;> simp [mass,ih,h]
    · cases h : f b <;> cases n <;> simp [mass,ih,h,he,Ne.symm he]

end Mass

section Integrate

private theorem integrate (hm : Monotone shift) (hb : tightFreshAudioBudgetOk dep la c kn) (a : ℕ)
    (xs : List ℕ) (hs : xs.Pairwise (· > ·)) (n : ℕ)
    (w : UnifiedSpace H R → ℝ≥0∞) (hw : Measurable w) (hle : ∀ p, w p ≤ 1)
    (hfix : Fixed dep r w) :
    (∫⁻ p, w p * mass a (fun j => hit dep la c hk r T shift j p) xs n ∂unifiedMeasure) =
    ∫⁻ p, w p * mass a (fun j => price dep la c hk r T j p) xs n ∂unifiedMeasure := by
  induction xs generalizing n w with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hlt,hbs⟩ := List.pairwise_cons.mp hs
    let x m p := mass a (fun j => hit dep la c hk r T shift j p) bs m
    let y m p := mass a (fun j => price dep la c hk r T j p) bs m
    have hx (m) : Measurable (x m) := mass_meas a (hit_meas dep la c hk r T shift) bs m
    have hy (m) : Measurable (y m) := mass_meas a (price_meas dep la c hk r T) bs m
    have hxl (m p) : w p * x m p ≤ 1 :=
      mul_le_one' (hle p) (mass_le a (fun j => hit_le dep la c hk r T shift j p) bs m)
    have hprev (m q p) (h : originalSelected dep la c hk r b q T p) (u v) :
        (w * x m) (redrawPacket p dep.sender (dep.host r) (q + shift b) u v) = (w * x m) p := by
      simp only [Pi.mul_apply,hfix p (q + shift b) u v]
      exact congrArg (w p * ·) (mass_congr a bs m fun j hj =>
        earlier_hit dep la c hk r T shift hm (hlt j hj) p h u v)
    have step (m) (f g : UnifiedSpace H R → ℝ≥0∞) (hg : Measurable g)
        (hg1 : ∀ p, g p ≤ 1) (hgf : Fixed dep r g)
        (he : (∫⁻ p, (w * x m) p * f p ∂unifiedMeasure) =
            ∫⁻ p, (w * x m) p * g p ∂unifiedMeasure) :
        (∫⁻ p, w p * (f p * x m p) ∂unifiedMeasure) =
          ∫⁻ p, w p * (g p * y m p) ∂unifiedMeasure := by
      have h := ih hbs m (w * g) (hw.mul hg) (fun p => mul_le_one' (hle p) (hg1 p))
        (by intro p q u v; simp only [Pi.mul_apply,hfix p q u v,hgf p q u v])
      refine Eq.trans ?_ (Eq.trans he (Eq.trans ?_ (Eq.trans h ?_))) <;>
        refine lintegral_congr fun p => ?_ <;> simp only [Pi.mul_apply,x,y] <;> ac_rfl
    have yes (m) := step m _ _ (price_meas dep la c hk r T b) (price_le dep la c hk r T b)
      (price_fixed dep la c hk r T hb b)
      (weighted_hit dep la c hk r T shift (hw.mul (hx m)) (hxl m) b (hprev m))
    have noLoss := step n (fun p => 1 - hit dep la c hk r T shift b p)
      (fun p => 1 - price dep la c hk r T b p)
      (measurable_const.sub (price_meas dep la c hk r T b)) (fun _ => tsub_le_self)
      (by intro p q u v; simp only [price_fixed dep la c hk r T hb b p q u v])
      (weighted_survival dep la c hk r T shift (hw.mul (hx n)) (hxl n) b (hprev n))
    by_cases he : b = a
    · simp only [mass,ite_eq_left he,zero_add]
      split
      · rfl
      · exact yes _
    by_cases hn : n = 0
    · simp only [mass,ite_eq_right he,ite_eq_left hn,add_zero]
      exact noLoss
    simp only [mass,ite_eq_right he,ite_eq_right hn,mul_add]
    rw [lintegral_add_left,lintegral_add_left (μ := unifiedMeasure)
      (f := fun p => w p * ((1 - price dep la c hk r T b p) * y n p))]
    · exact congrArg₂ (· + ·) noLoss (yes _)
    · exact hw.mul ((measurable_const.sub (price_meas dep la c hk r T b)).mul (hy n))
    · exact hw.mul ((measurable_const.sub (hit_meas dep la c hk r T shift b)).mul (hx n))

end Integrate

omit pop support in
/-- The real instantiation of the native kernel computes the same mass,
including the zero row and limits larger than the group size. -/
theorem curve_entry (a limit : ℕ) (f : ℕ → ℝ) (hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1)
    (xs : List ℕ) (n : ℕ) (hn : n ≤ limit) :
    ∃ y : ℝ, (erasureCurve a limit f xs)[n]? = some y ∧ 0 ≤ y ∧
      ENNReal.ofReal y = mass a (fun b => ENNReal.ofReal (f b)) xs n := by
  induction xs generalizing n with
  | nil =>
    exact ⟨1,by rw [erasureCurve,List.getElem?_replicate,ite_eq_left (Nat.lt_succ_of_le hn)]; rfl,
      zero_le_one,ENNReal.ofReal_one⟩
  | cons b bs ih =>
    obtain ⟨y,hy,hy0,hym⟩ := ih n hn
    have hz : ∃ z : ℝ, ((0 : ℝ) :: erasureCurve a limit f bs)[n]? = some z ∧
        0 ≤ z ∧ ENNReal.ofReal z =
          if n = 0 then 0 else mass a (fun j => ENNReal.ofReal (f j)) bs (n-1) := by
      cases n with
      | zero => exact ⟨0,rfl,le_rfl,ENNReal.ofReal_zero⟩
      | succ n => simpa only [List.getElem?_cons_succ,Nat.succ_ne_zero,↓reduceIte,
          Nat.succ_sub_one] using ih n (Nat.le_of_succ_le hn)
    obtain ⟨z,hz,hz0,hzm⟩ := hz
    let s := if b = a then (0 : ℝ) else 1 - f b
    have hs : 0 ≤ s := by unfold s; split; exact le_rfl; exact sub_nonneg.mpr (hf b).2
    refine ⟨s * y + f b * z,?_,add_nonneg (mul_nonneg hs hy0) (mul_nonneg (hf b).1 hz0),?_⟩
    · rw [erasureCurve]
      dsimp only
      rw [List.getElem?_zipWith,hy,show (s0 : ℝ) = 0 from rfl,hz]
      rfl
    rw [ENNReal.ofReal_add (mul_nonneg hs hy0) (mul_nonneg (hf b).1 hz0),
      ENNReal.ofReal_mul hs,ENNReal.ofReal_mul (hf b).1,hym,hzm,mass]
    unfold s
    split_ifs <;> simp only [ENNReal.ofReal_zero,zero_mul,mul_zero,ENNReal.ofReal_sub _ (hf b).1,
      ENNReal.ofReal_one]

omit pop support in
theorem group_desc (k extra a : ℕ) : (protectedGroup k extra a).Pairwise (· > ·) :=
  List.pairwise_reverse.mpr (List.pairwise_lt_range' 1)

omit pop support in
theorem group_mem {k : ℕ} (hk : 0 < k) (extra a : ℕ) : a ∈ protectedGroup k extra a := by
  rw [protectedGroup,List.mem_reverse,List.mem_range'_1]
  have h := Nat.mod_lt a hk
  have he := Nat.div_add_mod a k
  rw [Nat.mul_comm] at he
  omega

section Groups

/-- The physical mask used in the native audit. A partial group, a local
destination or a budget without a guaranteed original receives zero mass. -/
def complete (kn : TightKnobs ℝ) (xs : List ℕ) (p : UnifiedSpace H R) : Prop :=
  tightFreshAudioBudgetOk dep la c kn ∧ dep.host r ≠ dep.sender ∧
    ∀ j ∈ xs, (unifiedWorld dep p).source.handed j < T ∧ (unifiedWorld dep p).source.kept j

include hk in
private theorem complete_meas (xs : List ℕ) :
    MeasurableSet {p | complete dep la c r T kn xs p} := by
  by_cases h : tightFreshAudioBudgetOk dep la c kn ∧ dep.host r ≠ dep.sender
  · have hm (b) : MeasurableSet {p : UnifiedSpace H R |
        (unifiedWorld dep p).source.handed b < T ∧ (unifiedWorld dep p).source.kept b} := by
      refine (MeasurableSet.iUnion (fun q => measurable_originalSelected dep la c hk r b q T)).congr ?_
      ext p
      simp only [Set.mem_iUnion,Set.mem_ofPred_eq,originalSelected,and_iff_right h.2]
      constructor
      · rintro ⟨q,ht,hq⟩
        refine ⟨ht,?_⟩
        cases he : (unifiedWorld dep p).source.kept b
        · rw [originalIndex_none dep la c hk r b p he] at hq
          contradiction
        · rfl
      · rintro ⟨ht,hkpt⟩
        obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (originalIndex_of_budget dep la c hk p r b
          h.1 h.2 hkpt)
        exact ⟨q,ht,hq⟩
    simp only [complete,and_iff_right h.1,and_iff_right h.2]
    induction xs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.forall_mem_cons]
      exact (hm b).inter ih
  · simp only [complete,← and_assoc,h,false_and]
    exact MeasurableSet.const _

def mask (kn : TightKnobs ℝ) (xs : List ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if complete dep la c r T kn xs p then 1 else 0

omit [Fintype H] in
private theorem mask_fixed (kn : TightKnobs ℝ) (xs : List ℕ) :
    Fixed dep r (mask dep la c r T kn xs) := by
  intro p q u v
  have he := redraw_off p dep.sender (dep.host r) q u v le_rfl
  have hs : (unifiedWorld dep p).source =
      (unifiedWorld dep (redrawPacket p dep.sender (dep.host r) q u v)).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 dep.sender (dep.host r) q he).2.1
  unfold mask
  apply if_congr _ rfl rfl
  exact iff_of_eq (congrArg (fun s : CaptureDevice => tightFreshAudioBudgetOk dep la c kn ∧ dep.host r ≠ dep.sender ∧
    ∀ j ∈ xs, s.handed j < T ∧ s.kept j) hs.symm)

omit pop support in
theorem rowOffset_mono (k a : ℕ) : Monotone (rowOffset k a) := by
  intro i j h
  unfold rowOffset
  split_ifs <;> omega

omit pop support in
theorem target_offset {k : ℕ} (hk : 0 < k) (a : ℕ) : rowOffset k a a = 0 := by
  unfold rowOffset
  rw [Nat.succ_mul,ite_eq_left]
  have he := Nat.div_add_mod' a k
  have hm := Nat.mod_lt a hk
  omega

-- Zero extra handovers recovers the original data-only curve. For the
-- reserved curve, each extra handover contributes one potential repair ordinal.
variable (extra : ℕ)

def members (kn : TightKnobs ℝ) (extra a : ℕ) :=
  protectedGroup (tightParamsOfDeployment dep la c kn).fecK extra a

omit pop support [DecidableEq H] [Fintype H] in
theorem mem_members (kn : TightKnobs ℝ) (extra a : ℕ) : a ∈ members dep la c kn extra a :=
  group_mem (k := (tightParamsOfDeployment dep la c kn).fecK) (le_max_left 1 _) extra a

def losses (a : ℕ) (p : UnifiedSpace H R) : ℕ :=
  (members dep la c kn extra a).countP (fun j =>
    offsetLost dep la c hk r j (rowOffset (tightParamsOfDeployment dep la c kn).fecK a j) p)

def eligible (a n : ℕ) (p : UnifiedSpace H R) : Prop :=
  complete dep la c r T kn (members dep la c kn extra a) p ∧
    originalLost dep la c hk r a p ∧ losses dep la c hk r extra a p ≤ n

def riskAt (p : UnifiedSpace H R) (j : ℕ) : ℝ :=
  (lossInputsAt dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed j)).risk

/-- One entry of the shared cumulative erasure curve, masked before integration. -/
def prediction (kn : TightKnobs ℝ) (extra a limit n : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let xs := members dep la c kn extra a
  if complete dep la c r T kn xs p then
    ENNReal.ofReal (((erasureCurve a limit (riskAt dep r p) xs)[n]?).getD 0)
  else 0

private theorem observed_eq (a n : ℕ) (p : UnifiedSpace H R) :
    (if eligible dep la c hk r T extra a n p then (1 : ℝ≥0∞) else 0) =
    mask dep la c r T kn (members dep la c kn extra a) p *
      mass a (fun j => hit dep la c hk r T (rowOffset (tightParamsOfDeployment dep la c kn).fecK a) j p) (members dep la c kn extra a) n := by
  unfold mask eligible
  by_cases h : complete dep la c r T kn (members dep la c kn extra a) p
  · have he (j) (hj : j ∈ members dep la c kn extra a) : hit dep la c hk r T (rowOffset (tightParamsOfDeployment dep la c kn).fecK a) j p =
        ((offsetLost dep la c hk r j (rowOffset (tightParamsOfDeployment dep la c kn).fecK a j) p).toNat : ℝ≥0∞) := by
      rw [hit,sum_offsetLoss,ite_eq_left ((mem_handoversBefore dep p T j).mpr (h.2.2 j hj).1)]
    rw [ite_eq_left h,one_mul,mass_congr _ _ _ he,mass_bit]
    have ht : 0 < (tightParamsOfDeployment dep la c kn).fecK := le_max_left 1 _
    simp only [h,mem_members,true_implies,true_and,losses,target_offset ht,originalLost]
  · simp only [h,false_and,↓reduceIte,zero_mul]

private theorem prediction_eq (a limit n : ℕ) (hn : n ≤ limit) (p : UnifiedSpace H R) :
    prediction dep la c r T kn extra a limit n p =
    mask dep la c r T kn (members dep la c kn extra a) p *
      mass a (fun j => price dep la c hk r T j p) (members dep la c kn extra a) n := by
  simp only [mask,prediction]
  split
  next h =>
    have he (j) (hj : j ∈ members dep la c kn extra a) : price dep la c hk r T j p =
        ENNReal.ofReal (riskAt dep r p j) := by
      obtain ⟨ht,hkpt⟩ := h.2.2 j hj
      rw [price,sum_slotRisk,ite_eq_left ((mem_handoversBefore dep p T j).mpr ht),
        originalRisk_of_budget dep la c hk r j h.1,handoverRisk,ite_eq_right h.2.1,ite_eq_left hkpt]
      rfl
    have hf (j) : riskAt dep r p j ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨hm,hd⟩ := inputs_valid dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed j)
      exact risk_unit _ hm hd
    obtain ⟨y,hy,_,hm⟩ := curve_entry a limit _ hf (members dep la c kn extra a) n hn
    rw [hy,one_mul,mass_congr _ _ _ he]
    exact hm
  · exact (zero_mul _).symm

include hk in
private theorem mask_meas (xs : List ℕ) : Measurable (mask dep la c r T kn xs) :=
  .ite (complete_meas dep la c hk r T xs) measurable_const measurable_const

/-- Under the full prior the group event can be integrated without
simulating any of the fresh packet uniforms. The rest of the link process
remains random, shared by every member of the group. -/
theorem lintegral_eligible (a limit n : ℕ) (hn : n ≤ limit) :
    (∫⁻ p, if eligible dep la c hk r T extra a n p then (1 : ℝ≥0∞) else 0 ∂unifiedMeasure) =
    ∫⁻ p, prediction dep la c r T kn extra a limit n p ∂unifiedMeasure := by
  by_cases hb : tightFreshAudioBudgetOk dep la c kn
  · simp_rw [observed_eq dep la c hk r T extra a n,prediction_eq dep la c hk r T extra a limit n hn]
    exact integrate dep la c hk r T _ (rowOffset_mono _ _) hb a _ (group_desc _ _ _) n _
      (mask_meas dep la c hk r T _) (by intro p; unfold mask; split; exact le_rfl; exact zero_le)
      (mask_fixed dep la c r T kn _)
  · simp only [eligible,prediction,complete,hb,false_and,↓reduceIte]

end Groups

section Frames
variable (extra : ℕ)

def observedFrames (n : ℕ) (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ a ∈ handoversBefore dep p T,
    if eligible dep la c hk r T extra a n p then 1 else 0

def predictedFrames (kn : TightKnobs ℝ) (extra limit n : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑' a, prediction dep la c r T kn extra a limit n p

private theorem observedFrames_eq (n : ℕ) (p : UnifiedSpace H R) :
    (observedFrames dep la c hk r T extra n p : ℝ≥0∞) =
    (AlgConfig.ofDeployment dep).capBlock * ∑' a,
      if eligible dep la c hk r T extra a n p then (1 : ℝ≥0∞) else 0 := by
  simp only [observedFrames,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_handed dep T (fun a p => if eligible dep la c hk r T extra a n p then 1 else 0)]
  refine congrArg (_ * ·) (tsum_congr fun a => ?_)
  split
  · rfl
  next h =>
    have hn : ¬eligible dep la c hk r T extra a n p := fun he =>
      h ((mem_handoversBefore dep p T a).mpr (he.1.2.2 a (mem_members dep la c kn extra a)).1)
    exact (ite_eq_right hn).symm

private theorem observed_meas (n a : ℕ) :
    Measurable fun p => if eligible dep la c hk r T extra a n p then (1 : ℝ≥0∞) else 0 := by
  simp_rw [observed_eq dep la c hk r T extra a n]
  exact (mask_meas dep la c hk r T _).mul (mass_meas a (hit_meas dep la c hk r T (rowOffset _ a)) _ n)

include hk in
private theorem prediction_meas (limit n : ℕ) (hn : n ≤ limit) (a : ℕ) :
    Measurable (prediction dep la c r T kn extra a limit n) := by
  rw [funext (prediction_eq dep la c hk r T extra a limit n hn)]
  exact (mask_meas dep la c hk r T _).mul (mass_meas a (price_meas dep la c hk r T) _ n)

theorem measurable_observedFrames (n : ℕ) :
    Measurable fun p => (observedFrames dep la c hk r T extra n p : ℝ≥0∞) := by
  simp_rw [observedFrames_eq]
  exact measurable_const.mul (.tsum (observed_meas dep la c hk r T extra n))

include hk in
theorem measurable_predictedFrames (limit n : ℕ) (hn : n ≤ limit) :
    Measurable (predictedFrames dep la c r T kn extra limit n) :=
  measurable_const.mul (.tsum (prediction_meas dep la c hk r T extra limit n hn))

theorem lintegral_observedFrames (limit n : ℕ) (hn : n ≤ limit) :
    (∫⁻ p, (observedFrames dep la c hk r T extra n p : ℝ≥0∞) ∂unifiedMeasure) =
      ∫⁻ p, predictedFrames dep la c r T kn extra limit n p ∂unifiedMeasure := by
  have hx := observed_meas dep la c hk r T extra n
  have hy := prediction_meas dep la c hk r T extra limit n hn
  simp_rw [observedFrames_eq,predictedFrames]
  rw [lintegral_const_mul _ (Measurable.tsum (L := .unconditional ℕ) hx),
    lintegral_const_mul _ (Measurable.tsum (L := .unconditional ℕ) hy),
    lintegral_tsum (fun a => (hx a).aemeasurable),lintegral_tsum (fun a => (hy a).aemeasurable)]
  exact congrArg (_ * ·) (tsum_congr fun a => lintegral_eligible dep la c hk r T extra a limit n hn)

end Frames

section Rank

def arrived (a : ℕ) (p : UnifiedSpace H R) (i : ℕ) : Bool :=
  decide (timelySymbol dep la c kn p r a (physicalPrice dep la c hk p r a) i)

/-- Count distinct timely rows, including follow-up sends and reordering.
The deadline is always the target's, even for symbols sent earlier. -/
def rows (a : ℕ) (p : UnifiedSpace H R) :=
  let tp := tightParamsOfDeployment dep la c kn
  ∑ i ∈ range tp.fecParities, (arrived dep la c hk r a p (tp.fecK+i)).toNat

def missing (a : ℕ) (p : UnifiedSpace H R) :=
  ∑ i ∈ range (tightParamsOfDeployment dep la c kn).fecK, (!(arrived dep la c hk r a p i)).toNat

def repaired (a : ℕ) (p : UnifiedSpace H R) : Bool :=
  (wireRepair dep la c kn p r a (physicalPrice dep la c hk p r a)).isSome

theorem rank_deficit (a : ℕ) (p : UnifiedSpace H R) :
    ¬repaired dep la c hk r a p ↔
      ¬arrived dep la c hk r a p (a % (tightParamsOfDeployment dep la c kn).fecK) ∧
        rows dep la c hk r a p < missing dep la c hk r a p := by
  let tp := tightParamsOfDeployment dep la c kn
  have he : (DerivedParams.fecKPos tp : ℕ) = tp.fecK :=
    max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  rw [Bool.not_eq_true,repaired,wireRepair]
  dsimp only
  unfold tp at he
  rw [he,repair_shortfall]
  rfl

/-- Two disjoint reasons that a potential repair cannot be credited.
The second requires additional missing data even after counting every
erased original against the receiver. -/
def parityShort (n a : ℕ) (p : UnifiedSpace H R) : Prop :=
  eligible dep la c hk r T 0 a n p ∧ ¬repaired dep la c hk r a p ∧
    rows dep la c hk r a p < losses dep la c hk r 0 a p

def lateData (n a : ℕ) (p : UnifiedSpace H R) : Prop :=
  eligible dep la c hk r T 0 a n p ∧ ¬repaired dep la c hk r a p ∧
    losses dep la c hk r 0 a p ≤ rows dep la c hk r a p

theorem lateData_missing {n a : ℕ} {p : UnifiedSpace H R}
    (h : lateData dep la c hk r T n a p) :
    losses dep la c hk r 0 a p < missing dep la c hk r a p :=
  h.2.2.trans_lt ((rank_deficit dep la c hk r a p).mp h.2.1).2

def outside (extra n a : ℕ) (p : UnifiedSpace H R) : Prop :=
  originalLost dep la c hk r a p ∧ ¬eligible dep la c hk r T extra a n p ∧ repaired dep la c hk r a p

def frames (event : ℕ → UnifiedSpace H R → Prop) (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ a ∈ handoversBefore dep p T, if event a p then 1 else 0

private theorem block_balance (n a : ℕ) (p : UnifiedSpace H R) :
    (if eligible dep la c hk r T 0 a n p then 1 else 0) +
      (if outside dep la c hk r T 0 n a p then 1 else 0) =
    (originalLost dep la c hk r a p && repaired dep la c hk r a p).toNat +
      ((if parityShort dep la c hk r T n a p then 1 else 0) +
       (if lateData dep la c hk r T n a p then 1 else 0)) := by
  unfold outside parityShort lateData
  by_cases h : eligible dep la c hk r T 0 a n p
  · cases hr : repaired dep la c hk r a p <;>
      by_cases hl : rows dep la c hk r a p < losses dep la c hk r 0 a p <;>
      simp [h,h.2.1,← not_lt,hl]
  · cases hr : repaired dep la c hk r a p <;> simp [h]
    cases originalLost dep la c hk r a p <;> rfl

theorem frame_balance (n : ℕ) (p : UnifiedSpace H R) :
    observedFrames dep la c hk r T 0 n p + frames dep T (outside dep la c hk r T 0 n) p =
    repairedLossFrames dep la c hk r T p + (frames dep T (parityShort dep la c hk r T n) p +
      frames dep T (lateData dep la c hk r T n) p) := by
  simp only [observedFrames,frames,repairedLossFrames,← Nat.mul_add,← sum_add_distrib]
  exact congrArg (_ * ·) (sum_congr rfl fun a _ => block_balance dep la c hk r T n a p)

end Rank

section Correction

private theorem rows_meas (a : ℕ) : Measurable (rows dep la c hk r a) := by
  have ha (i) : Measurable (fun p => arrived dep la c hk r a p i) := by
    have hm : MeasurableSet {p | timelySymbol dep la c kn p r a
        (physicalPrice dep la c hk p r a) i} := by
      simp only [← through_iff dep la c hk r a,Set.ofPred_exists]
      exact MeasurableSet.iUnion fun q => measurable_timelyThrough dep la c hk r a q i
    have he : (fun p => arrived dep la c hk r a p i) = (fun p =>
        if timelySymbol dep la c kn p r a (physicalPrice dep la c hk p r a) i then true else false) := by
      funext p
      by_cases h : timelySymbol dep la c kn p r a (physicalPrice dep la c hk p r a) i <;>
        simp [arrived,h]
    rw [he]
    exact .ite hm measurable_const measurable_const
  exact Finset.measurable_sum _ fun i _ => (Measurable.of_discrete (f := Bool.toNat)).comp (ha _)

theorem eligible_meas (extra a m : ℕ) :
    MeasurableSet {p | eligible dep la c hk r T extra a m p} := by
  refine (measurableSet_eq_fun (observed_meas dep la c hk r T extra m a)
    (measurable_const (a := 1))).congr ?_
  ext p
  simp only [Set.mem_ofPred_eq]
  split <;> simp_all

private theorem parityShort_meas (n a : ℕ) :
    MeasurableSet {p | parityShort dep la c hk r T n a p} := by
  have he := eligible_meas dep la c hk r T 0 a
  have hr : MeasurableSet {p | repaired dep la c hk r a p} := by
    simp only [repaired,← exists_recoveredThrough dep la c hk r a,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun q => measurable_recoveredThrough dep la c hk r a q
  have hm : MeasurableSet {p | eligible dep la c hk r T 0 a (rows dep la c hk r a p) p} := by
    refine (MeasurableSet.iUnion fun m => (he m).inter
      (measurableSet_eq_fun (rows_meas dep la c hk r a) (measurable_const (a := m)))).congr ?_
    ext p
    simp
  refine ((he n).inter (hr.compl.inter hm.compl)).congr ?_
  ext p
  change (_ ∧ ¬repaired dep la c hk r a p ∧ ¬eligible dep la c hk r T 0 a _ p) ↔ _
  by_cases h : eligible dep la c hk r T 0 a n p
  · have e : eligible dep la c hk r T 0 a (rows dep la c hk r a p) p ↔
        losses dep la c hk r 0 a p ≤ rows dep la c hk r a p :=
      ⟨fun he => he.2.2, fun hl => ⟨h.1,h.2.1,hl⟩⟩
    rw [e,not_le]
    rfl
  · simp only [Set.mem_ofPred_eq,parityShort,h,false_and]

omit [Fintype H] in
theorem frames_meas (event : ℕ → UnifiedSpace H R → Prop)
    (hm : ∀ a, MeasurableSet {p | event a p}) :
    Measurable fun p => (frames dep T event p : ℝ≥0∞) := by
  simp only [frames,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [sum_handed dep T (fun a p => if event a p then 1 else 0)]
  refine measurable_const.mul (.tsum fun a => .ite ?_
    (.ite (hm a) measurable_const measurable_const) measurable_const)
  simp only [mem_handoversBefore]
  exact measurableSet_lt ((Adaptive.Unified.unifiedWorld_measurableWorld dep).handed a) measurable_const

private theorem parityFrames_meas (n : ℕ) :
    Measurable fun p => (frames dep T (parityShort dep la c hk r T n) p : ℝ≥0∞) :=
  frames_meas dep T _ (parityShort_meas dep la c hk r T n)

omit [Fintype H] in
theorem frames_le (event : ℕ → UnifiedSpace H R → Prop) (p : UnifiedSpace H R) :
    frames dep T event p ≤
      (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  refine Nat.mul_le_mul_left _ (le_trans ?_ (handovers_card_le dep T p))
  have h (a : ℕ) : (if event a p then 1 else 0) ≤ (1 : ℕ) := by split <;> decide
  simpa only [sum_const,smul_eq_mul,mul_one] using
    (sum_le_sum fun a (_ : a ∈ handoversBefore dep p T) => h a)

/-- Full-prior frame counts per speaker through T. -/
def expectedCount (f : Fin R → UnifiedSpace H R → ℕ) :=
  ∫⁻ p, roomMean (fun r p => (f r p : ℝ≥0∞)) p ∂unifiedMeasure

omit pop support [DecidableEq H] [Fintype H] in
theorem expected_add {f : Fin R → UnifiedSpace H R → ℕ}
    (hf : ∀ r, Measurable fun p => (f r p : ℝ≥0∞)) (g : Fin R → UnifiedSpace H R → ℕ) :
    expectedCount (fun r p => f r p + g r p) = expectedCount f + expectedCount g := by
  simp only [expectedCount,roomMean,Nat.cast_add,sum_add_distrib,mul_add]
  exact lintegral_add_left (measurable_const.mul (Finset.measurable_sum _ fun r _ => hf r)) _

def potential (kn : TightKnobs ℝ) (extra n : ℕ) :=
  ∫⁻ p, roomMean (fun r => predictedFrames dep la c r T kn extra
    (tightParamsOfDeployment dep la c kn).fecParities n) p ∂unifiedMeasure

def correction (event : Fin R → ℕ → UnifiedSpace H R → Prop) :=
  expectedCount (fun r => frames dep T (event r))

/-- Separate the probability of a recoverable erasure count from both
deadline penalties. The add-back covers partial groups, copies and
successes beyond n. None of these terms assumes a delivery rate. -/
def repairCredit (n : ℕ) : ℝ≥0∞ :=
  potential dep la c T kn 0 n + correction dep T (fun r => outside dep la c hk r T 0 n) -
    (correction dep T (fun r => parityShort dep la c hk r T n) +
     correction dep T (fun r => lateData dep la c hk r T n))

theorem expected_observed_eq (extra n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    expectedCount (fun r => observedFrames dep la c hk r T extra n) = potential dep la c T kn extra n := by
  unfold expectedCount potential
  rw [lintegral_mean (fun r => measurable_observedFrames dep la c hk r T extra n),
    lintegral_mean (fun r => measurable_predictedFrames dep la c hk r T extra _ n hn)]
  simp_rw [lintegral_observedFrames dep la c hk _ T extra _ n hn]

omit [Fintype H] in
theorem correction_finite (event : Fin R → ℕ → UnifiedSpace H R → Prop) :
    correction dep T event ≠ ⊤ :=
  roomMean_finite (fun r p => frames_le dep T (event r) p)

private theorem expected_balance (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    expectedCount (fun r p => repairedLossFrames dep la c hk r T p) +
      (correction dep T (fun r => parityShort dep la c hk r T n) +
        correction dep T (fun r => lateData dep la c hk r T n)) =
    potential dep la c T kn 0 n + correction dep T (fun r => outside dep la c hk r T 0 n) := by
  rw [← expected_observed_eq dep la c hk T 0 n hn]
  unfold correction
  rw [← expected_add (fun r => parityFrames_meas dep la c hk r T n),
    ← expected_add (fun r => measurable_repairedLossFrames dep la c hk r T),
    ← expected_add (fun r => measurable_observedFrames dep la c hk r T 0 n)]
  simp_rw [frame_balance]

end Correction

section Tail

theorem expected_repaired_eq (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    expectedCount (fun r p => repairedLossFrames dep la c hk r T p) = repairCredit dep la c hk T n :=
  ENNReal.eq_sub_of_add_eq (ENNReal.add_ne_top.mpr
    ⟨correction_finite dep T _,correction_finite dep T _⟩)
    (expected_balance dep la c hk T n hn)

def exposure :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ∫⁻ p, riskFrames dep la c hk r T p ∂unifiedMeasure

theorem exposure_eq :
    exposure dep la c hk T = expectedCount (fun r => lostFrames dep la c hk r T) := by
  unfold exposure expectedCount
  rw [lintegral_mean (fun r => measurable_lostFrames dep la c hk r T)]
  simp_rw [lintegral_lostFrames]

/-- The price of partial groups or more than n erasures, before giving
any credit for their repairs. -/
def tailRisk (n : ℕ) := exposure dep la c hk T - potential dep la c T kn 0 n

/-- The rank penalties are evaluated only on the eligible part. This
bound drops all recovery outside it. -/
def wireCeiling (n : ℕ) := tailRisk dep la c hk T n +
  (correction dep T (fun r => parityShort dep la c hk r T n) +
   correction dep T (fun r => lateData dep la c hk r T n))

def residual (n : ℕ) := exposure dep la c hk T - repairCredit dep la c hk T n

omit pop support [DecidableEq H] [Fintype H] in
theorem count_mono {f g : Fin R → UnifiedSpace H R → ℕ} (h : ∀ r p, f r p ≤ g r p) :
    expectedCount f ≤ expectedCount g :=
  lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ => Nat.cast_le.mpr (h r p)) _

theorem repair_le :
    expectedCount (fun r p => repairedLossFrames dep la c hk r T p) ≤ exposure dep la c hk T := by
  rw [exposure_eq]
  apply count_mono
  intro r p
  refine Nat.mul_le_mul_left _ (sum_le_sum fun a _ => ?_)
  cases originalLost dep la c hk r a p
  · exact le_rfl
  · exact Bool.toNat_le _

/-- Uniform source envelope in frames, including arbitrary block sizes. -/
theorem exposure_le_capture :
    exposure dep la c hk T ≤ (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℕ) := by
  rw [exposure_eq]
  refine roomMean_le fun r p => ?_
  refine le_trans (Nat.mul_le_mul_left _ ?_) (handoverFrames_le dep T p)
  simpa only [sum_const,smul_eq_mul,mul_one] using
    (sum_le_sum fun a (_ : a ∈ handoversBefore dep p T) =>
      Bool.toNat_le (originalLost dep la c hk r a p))

theorem exposure_finite : exposure dep la c hk T ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (exposure_le_capture dep la c hk T)

theorem potential_le (extra n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    potential dep la c T kn extra n ≤ exposure dep la c hk T := by
  rw [← expected_observed_eq dep la c hk T extra n hn,exposure_eq]
  apply count_mono
  intro r p
  refine Nat.mul_le_mul_left _ (sum_le_sum fun a _ => ?_)
  split
  next h => rw [h.2.1]; exact le_rfl
  · exact Nat.zero_le _

/-- Increasing n can only shrink the unpriced tail, with the exact
compensating deadline terms given by wireCeiling_eq. -/
theorem tailRisk_antitone {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    tailRisk dep la c hk T n ≤ tailRisk dep la c hk T m := by
  unfold tailRisk
  apply tsub_le_tsub le_rfl
  rw [← expected_observed_eq dep la c hk T 0 n hn,← expected_observed_eq dep la c hk T 0 m (hmn.trans hn)]
  apply count_mono
  intro r p
  refine Nat.mul_le_mul_left _ (sum_le_sum fun a _ => ?_)
  split
  next h =>
    have he : eligible dep la c hk r T 0 a n p := ⟨h.1,h.2.1,h.2.2.trans hmn⟩
    exact (ite_eq_left he).symm.le
  · exact Nat.zero_le _

omit pop support in
theorem ceiling_algebra {l e r s o : ℝ≥0∞} (hl : l ≠ ⊤) (he : e ≤ l)
    (hr : r ≤ l) (h : r + s = e + o) : l - e + s = l - r + o := by
  apply (ENNReal.add_left_inj (ne_top_of_le_ne_top hl he)).mp
  rw [add_right_comm,tsub_add_cancel_of_le he,add_assoc,add_comm o e,← h,← add_assoc,
    tsub_add_cancel_of_le hr]

/-- Exact slack of the ceiling for each topology, budget and threshold.
Even in an outage, only lost originals without a timely repair remain. -/
theorem wireCeiling_eq (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    wireCeiling dep la c hk T n = residual dep la c hk T n +
      correction dep T (fun r => outside dep la c hk r T 0 n) := by
  unfold residual
  rw [← expected_repaired_eq dep la c hk T n hn]
  exact ceiling_algebra (exposure_finite dep la c hk T) (potential_le dep la c hk T 0 n hn)
    (repair_le dep la c hk T) (expected_balance dep la c hk T n hn)

/-- A bound on the entire discarded recovery credit, even if every
unpriced original is recovered. No timely-service hypothesis is used. -/
theorem outside_le_tail (extra n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    correction dep T (fun r => outside dep la c hk r T extra n) ≤ exposure dep la c hk T - potential dep la c T kn extra n := by
  have hp := potential_le dep la c hk T extra n hn
  have hf := ne_top_of_le_ne_top (exposure_finite dep la c hk T) hp
  rw [← ENNReal.add_le_add_iff_right hf,tsub_add_cancel_of_le hp,add_comm,
    ← expected_observed_eq dep la c hk T extra n hn,exposure_eq,correction,
    ← expected_add (fun r => measurable_observedFrames dep la c hk r T extra n)]
  apply count_mono
  intro r p
  rw [observedFrames,frames,← Nat.mul_add,← sum_add_distrib]
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun a _ => ?_
  by_cases h : eligible dep la c hk r T extra a n p
  · simp [outside,h,h.2.1]
  · cases hl : originalLost dep la c hk r a p <;> simp [outside,h,hl]
    split <;> decide

/-- Width of a two-sided bound on residual wire loss. The adaptive part
uses only the two rank deficits inside the chosen threshold. -/
theorem residual_bounds (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    correction dep T (fun r => parityShort dep la c hk r T n) +
      correction dep T (fun r => lateData dep la c hk r T n) ≤ residual dep la c hk T n ∧
    residual dep la c hk T n ≤ wireCeiling dep la c hk T n := by
  have he := wireCeiling_eq dep la c hk T n hn
  constructor
  · apply (ENNReal.add_le_add_iff_right (correction_finite dep T
      (fun r => outside dep la c hk r T 0 n))).mp
    rw [← he,wireCeiling,add_comm]
    exact add_le_add (outside_le_tail dep la c hk T 0 n hn) le_rfl
  · rw [he]
    exact le_self_add

/-- This upper bound on interval width uses only capture, link history
and the hardware budget. It never looks at a repair or playback outcome. -/
def physicalTail (kn : TightKnobs ℝ) (extra n : ℕ) :=
  (R : ℝ≥0∞)⁻¹ * (∑ r, ∫⁻ p, (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, handoverRisk dep r b p ∂unifiedMeasure) -
  potential dep la c T kn extra n

theorem tailRisk_le_physical (extra n : ℕ) :
    exposure dep la c hk T - potential dep la c T kn extra n ≤ physicalTail dep la c T kn extra n := by
  rw [exposure_eq,expectedCount,lintegral_mean (fun r => measurable_lostFrames dep la c hk r T)]
  exact tsub_le_tsub (mul_le_mul_right
    (sum_le_sum fun r _ => lintegral_lostFrames_le_handoverRisk dep la c hk r T) _) le_rfl

theorem tailRisk_eq_physical (extra n : ℕ) (hb : tightFreshAudioBudgetOk dep la c kn) :
    exposure dep la c hk T - potential dep la c T kn extra n = physicalTail dep la c T kn extra n := by
  rw [exposure_eq,expectedCount,lintegral_mean (fun r => measurable_lostFrames dep la c hk r T)]
  simp_rw [lintegral_lostFrames_of_budget dep la c hk _ T hb]
  rfl

end Tail

section Charge

/-- Signed conversion from one block per late handover to actual
requests, including partial blocks, late non-loss events and repeats. -/
def charge (n : ℕ) :=
  residual dep la c hk T n + expectedCount (fun r p => playbackDebit dep la c hk r T p) -
    expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)

theorem charge_eq (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    charge dep la c hk T n = averagedPacketCharge dep la c hk T := by
  have hc : expectedCount (fun r p => playbackCredit dep la c hk r T p) =
      expectedCount (fun r p => repairedLossFrames dep la c hk r T p) +
      expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p) :=
    expected_add (fun r => measurable_repairedLossFrames dep la c hk r T) _
  have hr := repair_le dep la c hk T
  have hf := ne_top_of_le_ne_top (exposure_finite dep la c hk T) hr
  change _ = exposure dep la c hk T + expectedCount (fun r p => playbackDebit dep la c hk r T p) -
    expectedCount (fun r p => playbackCredit dep la c hk r T p)
  rw [charge,residual,← expected_repaired_eq dep la c hk T n hn,hc,← tsub_tsub]
  refine congrArg (· - _) (ENNReal.eq_sub_of_add_eq hf ?_)
  rw [add_right_comm,tsub_add_cancel_of_le hr]

/-- Exact equality for the group accounting, independent of n. Only the
partition and the size of the discarded recovery in wireCeiling depend on n. -/
theorem residual_add_repaired (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    residual dep la c hk T n + expectedCount (fun r p => repairedLossFrames dep la c hk r T p) =
      exposure dep la c hk T := by
  rw [residual,← expected_repaired_eq dep la c hk T n hn,tsub_add_cancel_of_le (repair_le dep la c hk T)]

/-- Remove the outside-repair term entirely. The only adaptive wire
penalties are now on groups inside the threshold. The signed conversion
to requests is identical to the one in charge. -/
def ceilingCharge (n : ℕ) :=
  wireCeiling dep la c hk T n + expectedCount (fun r p => playbackDebit dep la c hk r T p) -
    expectedCount (fun r p => lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)

theorem charge_bounds (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    charge dep la c hk T n ≤ ceilingCharge dep la c hk T n ∧
    ceilingCharge dep la c hk T n ≤ charge dep la c hk T n + physicalTail dep la c T kn 0 n := by
  unfold charge ceilingCharge
  constructor
  · exact tsub_le_tsub (add_le_add (residual_bounds dep la c hk T n hn).2 le_rfl) le_rfl
  rw [wireCeiling_eq dep la c hk T n hn,add_right_comm]
  apply tsub_le_iff_right.mpr
  rw [add_right_comm _ (physicalTail dep la c T kn 0 n)]
  exact add_le_add le_tsub_add
    ((outside_le_tail dep la c hk T 0 n hn).trans (tailRisk_le_physical dep la c hk T 0 n))

end Charge

end Unisono.Solutions.Tight.Erasure
