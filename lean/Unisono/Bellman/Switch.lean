-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Receiver
public import Unisono.Bellman.Timer
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
public import Unisono.Solutions.Adaptive.UnifiedTightRevisions

/-!
# Lost service during changes of playout delay

Removing an interval of closures from the binary service problem saves
at most its slots and one interruption. Use the *actual* signed change
in each speaker's command as a potential increment. This pays a bounded
startup cost once, then a recurring fee only at revisions. Neither the
command times nor the outages need to be independent of the clocks.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Switch
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}

private theorem charge_eq (a m D h x : ℝ) :
    riseCharge a m D h x = if h < x then m + D + a * (x-h) else 0 := by
  change (if decide (h < x) then _ else _) = _
  simp only [decide_eq_true_eq]
  rfl

private theorem price_eq (a m D h L d : ℝ) :
    risePrices a m D h L d =
      if h < L then
        let p := if 0 < h + d then
            max ((m+D)/(h+d)) (riseCharge a m D h L/(L+d))
          else a
        (p,max (p*d) (m+D-p*h))
      else (0,0) := by
  unfold risePrices
  simp only [show ∀ x y : ℝ, (AlgScalar.lt x y = true) = (x < y) from
    fun x y => decide_eq_true_eq]
  rfl

/-- The reusable credit is proportional to *signed* buffer movement.
The fee also has to cover a rise arbitrarily close to the cutoff. -/
theorem prices_spec {a m D h L d : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hh : 0 ≤ h) (hd : 0 ≤ d) :
    let p := risePrices a m D h L d
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∀ x, -d ≤ x → x ≤ L → riseCharge a m D h x ≤ p.1*x + p.2 := by
  rw [price_eq]
  split
  case isFalse hn =>
    refine ⟨le_rfl,le_rfl,fun x _ hx => ?_⟩
    rw [charge_eq,ite_eq_right (not_lt.mpr (hx.trans (le_of_not_gt hn)))]
    simp
  case isTrue hl =>
    let p := if 0 < h+d then max ((m+D)/(h+d)) (riseCharge a m D h L/(L+d)) else a
    let f := max (p*d) (m+D-p*h)
    have hp : 0 ≤ p := by
      unfold p
      split
      · exact le_max_of_le_left (div_nonneg (add_nonneg hm hD) (by assumption : 0 < h+d).le)
      · exact ha
    have hf : p*d ≤ f := le_max_left ..
    have hj : m+D-p*h ≤ f := le_max_right ..
    refine ⟨hp,(mul_nonneg hp hd).trans hf,fun x hx hu => ?_⟩
    change riseCharge a m D h x ≤ p*x + f
    rw [charge_eq]
    split
    case isFalse =>
      linarith only [hf,mul_le_mul_of_nonneg_left hx hp]
    case isTrue hxl =>
      rcases le_or_gt a p with hap|hap
      · linarith only [hj,mul_nonneg (sub_nonneg.mpr hap) (sub_nonneg.mpr hxl.le)]
      have ht : 0 < h + d := by
        by_contra hn
        exact (ne_of_lt hap) (ite_eq_right hn)
      have he : riseCharge a m D h L / (L+d) ≤ p := by
        unfold p
        rw [ite_eq_left ht]
        exact le_max_right ..
      rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (hh.trans_lt hl) hd),
        charge_eq,ite_eq_left hl] at he
      linarith only [hf,he,mul_nonneg (sub_nonneg.mpr hap.le) (sub_nonneg.mpr hu)]

/-- The recurring fee is the least one possible for an affine bound
using only this signed change and its range. This comparison is about
the interval charge, not about the optimal streaming policy. -/
theorem least_fee {a m D h L d : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hd : 0 ≤ d)
    {q f : ℝ} (cover : ∀ x, -d ≤ x → x ≤ L → riseCharge a m D h x ≤ q*x+f) :
    (risePrices a m D h L d).2 ≤ f := by
  have hz := cover 0 (neg_nonpos.mpr hd) hL
  rw [charge_eq,ite_eq_right (not_lt.mpr hh),mul_zero,zero_add] at hz
  rw [price_eq]
  split
  case isFalse => exact hz
  case isTrue hl =>
    have he := cover (-d) le_rfl ((neg_nonpos.mpr hd).trans hL)
    rw [charge_eq,ite_eq_right (not_lt.mpr ((neg_nonpos.mpr hd).trans hh))] at he
    have hf : q*d ≤ f := by linarith only [he]
    have hj : m+D ≤ q*h + f := by
      have hs : Set.Ioc h L ⊆ {x | m+D + a*(x-h) ≤ q*x + f} := by
        intro x hx
        have hc := cover x (((neg_nonpos.mpr hd).trans hh).trans hx.1.le) hx.2
        rwa [charge_eq,ite_eq_left hx.1] at hc
      have hc := closure_minimal hs (isClosed_le (by fun_prop) (by fun_prop))
      rw [closure_Ioc hl.ne] at hc
      have ht : m+D+a*(h-h) ≤ q*h+f := hc ⟨le_rfl,hl.le⟩
      simpa only [sub_self,mul_zero,add_zero] using ht
    by_cases ht : 0 < h+d
    · rw [ite_eq_left ht]
      have aux (x y : ℝ) (hx : 0 ≤ x) (hp : 0 < x+d) (hy : y ≤ q*x+f) :
          y / (x+d) * d ≤ f := by
        rw [div_mul_eq_mul_div,div_le_iff₀ hp]
        linarith only [mul_le_mul_of_nonneg_right hy hd,mul_le_mul_of_nonneg_right hf hx]
      let p := max ((m+D)/(h+d)) (riseCharge a m D h L/(L+d))
      have hs : p*d ≤ f := by
        unfold p
        rw [max_mul_of_nonneg _ _ hd]
        exact max_le (aux h _ hh ht hj) (aux L _ hL
          (lt_of_lt_of_le ht (add_le_add hl.le le_rfl)) (cover L ((neg_nonpos.mpr hd).trans hL) le_rfl))
      have hu : (m+D)/(h+d) ≤ p := le_max_left ..
      rw [div_le_iff₀ ht] at hu
      exact max_le hs (show m+D-p*h ≤ f by linarith only [hs,hu])
    · rw [ite_eq_right ht]
      have hh₀ : h = 0 := by linarith only [ht,hh,hd]
      have hd₀ : d = 0 := by linarith only [ht,hh,hd]
      simp only [hh₀,hd₀,mul_zero,zero_add,sub_zero] at hj ⊢
      exact max_le hz hj

def band (out : ℕ → ℝ) (lo hi : ℝ) (k : ℕ) : Bool :=
  decide (lo ≤ out k ∧ out k < hi)

private theorem occ (N : ℕ) (f : ℕ → Bool) :
    Gap.occurrences N f = ((range N).filter fun k => f k).card := by
  rw [Gap.occurrences,← sum_filter]
  simp

private theorem slots_le {out : ℕ → ℝ} {v lo hi : ℝ}
    (hv : 0 < v) (hlo : lo ≤ hi)
    (hs : ∀ i j : ℕ, i ≤ j → (j : ℝ)-i ≤ (out j-out i)*v) (N : ℕ) :
    Gap.occurrences N (band out lo hi) ≤ 1 + (hi-lo)*v := by
  rw [occ]
  let s := (range N).filter fun k => band out lo hi k
  by_cases he : s.Nonempty
  · let i := s.min' he
    let j := s.max' he
    have sub : s ⊆ Icc i j := fun _ hk =>
      mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
    have hi' := of_decide_eq_true (mem_filter.mp (min'_mem s he)).2
    have hj' := of_decide_eq_true (mem_filter.mp (max'_mem s he)).2
    have hij : i ≤ j := min'_le _ _ (max'_mem s he)
    have hl : out j - out i ≤ hi-lo := sub_le_sub hj'.2.le hi'.1
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega : i ≤ j+1),Nat.cast_add,Nat.cast_one]
    linarith only [hs i j hij,mul_le_mul_of_nonneg_right hl hv.le]
  · change (s.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hlo) hv.le)

private theorem entries_le {out : ℕ → ℝ} (ho : Monotone out) (lo hi : ℝ)
    (z : ℕ → Bool) (N : ℕ) :
    Gap.occurrences N (fun k =>
      Gap.previous (fun i => !(z i || band out lo hi i)) k && band out lo hi k) ≤ 1 := by
  rw [occ,Nat.cast_le_one]
  apply card_le_one.mpr
  intro i hi' j hj'
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this j hj' i hi' (Ne.symm hne) (by omega)
  cases j with
  | zero => omega
  | succ j =>
    have hx := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (mem_filter.mp hi').2).2
    have hy := (Bool.and_eq_true _ _).mp (mem_filter.mp hj').2
    have hb : band out lo hi j = true := decide_eq_true
      ⟨hx.1.trans (ho (by omega : i ≤ j)),
        (ho (Nat.le_succ j)).trans_lt (of_decide_eq_true hy.2).2⟩
    simpa [Gap.previous,hb] using hy.1

/-- The old closures can be an arbitrary subset of the physical
interval. Close the entire interval temporarily to avoid charging an
interruption for every fragment. Outside it, no closure may be removed. -/
private theorem interval_le {out : ℕ → ℝ} {v m D h x t : ℝ} {z y : ℕ → Bool}
    (hv : 0 < v) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (hs : ∀ i j : ℕ, i ≤ j → (j : ℝ)-i ≤ (out j-out i)*v)
    (keep : ∀ k, z k → band out t (t + (x-h)) k = false → y k) (N : ℕ) :
    Gap.optimum m D z N - Gap.optimum m D y N ≤ riseCharge (m*v) m D h x := by
  rw [charge_eq]
  let b := band out t (t+(x-h))
  let w := fun k => z k || b k
  have ho : Monotone out := by
    intro i j hij
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      ((sub_nonneg.mpr (Nat.cast_le.mpr hij)).trans (hs i j hij)) hv)
  split
  case isFalse hn =>
    apply sub_nonpos.mpr (Gap.optimum_mono N hm hD ?_)
    intro k hk
    apply keep k hk
    exact decide_eq_false fun hh => hn (by linarith only [hh.1,hh.2])
  case isTrue hx =>
    have h₁ := Gap.optimum_mono N hm hD (a := z) (b := w)
      (fun k hk => by simp only [w,hk,Bool.true_or])
    have h₂ := Gap.optimum_mono N hm hD (a := Gap.withoutDelivery w b) (b := y)
      (fun k hk => by
        cases he : b k
        · exact keep k (by simpa [Gap.withoutDelivery,w,he] using hk) he
        · simp [Gap.withoutDelivery,he] at hk)
    refine (sub_le_sub h₁ h₂).trans ((Gap.delivery_le w b N hm hD).trans ?_)
    change m * Gap.occurrences N b +
      D * (Gap.occurrences N (fun k => Gap.previous (fun i => !w i) k && b k) - 0) ≤ _
    rw [sub_zero]
    refine (add_le_add (mul_le_mul_of_nonneg_left (slots_le hv
      (le_add_of_nonneg_right (sub_nonneg.mpr hx.le)) hs N) hm)
      (mul_le_mul_of_nonneg_left (entries_le ho _ _ z N) hD)).trans_eq ?_
    ring

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "params" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "clock" => Real.exp maxClockLogRate

omit [DecidableEq H] [TimingSupport pop] in
private theorem price_spec (h : ℝ) (hh : 0 ≤ h) (hk : TightKnobsValid kn) :
    let p := switchPrices cfg params h
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ x, -descentBudget cfg params ≤ x → x ≤ kn.maxLat →
      riseCharge (c.missed * (clock * dep.rate)) c.missed c.discontinuities h x ≤ p.1*x+p.2 :=
  prices_spec (mul_nonneg c.missed.coe_nonneg
    (mul_pos (Real.exp_pos _) dep.rate_pos).le) c.missed.coe_nonneg
    c.discontinuities.coe_nonneg hh ((fillStep_bounds dep la c hk).1.trans
      (fillStep_bounds dep la c hk).2)

private theorem density (ω : UnifiedSpace H R) (r : Fin R) (i j : ℕ) (hij : i ≤ j) :
    (j : ℝ) - i ≤ (((W ω).speaker r).out j - ((W ω).speaker r).out i) * (clock * dep.rate) := by
  have hx := (unifiedWorld_out_sub_bounds dep ω r hij).1
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),div_le_iff₀ dep.rate_pos,
    mul_assoc] at hx
  exact hx

variable [Fintype H]

/-- Relax actual closures only inside post-opening physical intervals.
Keep compulsory callback silence. The argument F is a source-frame
cutoff and N is a prefix of events, both allowed to depend on the path. -/
def relaxed (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F : ℕ) : ℕ → ℕ → Bool
  | 0 => receiverClosed dep la c hk ω r
  | n+1 =>
    let z := relaxed ω r h F n
    let s := senderAt dep la c kn (W ω) n
    let u := senderAt dep la c kn (W ω) (n+1)
    let x := assocGet s.levels r 0
    let y := assocGet u.levels r 0
    let t := (W ω).source.capture u.switchFrame + x + h/2
    let d := (W ω).speaker r
    if u.switchFrame ≤ F ∧ revised s.levels u.levels then
      fun k => z k && (callbackClosed d k || !band d.out t (t + (y-x-h)) k)
    else z

def released (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F N K : ℕ) : ℝ :=
  Gap.optimum c.missed c.discontinuities (receiverClosed dep la c hk ω r) K -
    Gap.optimum c.missed c.discontinuities (relaxed dep la c hk ω r h F N) K

/-- One sender-side upper price, before observing the physical
interval or any speaker outcomes. The frame cutoff is public. -/
def quote (kn : TightKnobs ℝ) (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F n : ℕ) : ℝ :=
  let s := senderAt dep la c kn (W ω) n
  let u := senderAt dep la c kn (W ω) (n+1)
  if u.switchFrame ≤ F ∧ revised s.levels u.levels then
    riseCharge (c.missed * (clock * dep.rate)) c.missed c.discontinuities h
      (assocGet u.levels r 0 - assocGet s.levels r 0)
  else 0

/-- A retrospective label for estimating the service value of an
issued rise. Overlapping slots are credited only at their first release. -/
def increment (r : Fin R) (h : ℝ) (F n K : ℕ) (ω : UnifiedSpace H R) : ℝ :=
  released dep la c hk ω r h F (n+1) K - released dep la c hk ω r h F n K

theorem increment_mem (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F n K : ℕ) :
    increment dep la c hk r h F n K ω ∈ Set.Icc 0 (quote dep la c kn ω r h F n) := by
  let s := senderAt dep la c kn (W ω) n
  let u := senderAt dep la c kn (W ω) (n+1)
  let x := assocGet s.levels r 0
  let y := assocGet u.levels r 0
  unfold increment released quote
  rw [sub_sub_sub_cancel_left,relaxed]
  dsimp only
  split
  · refine ⟨sub_nonneg.mpr (Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg
      fun _ hz => ((Bool.and_eq_true _ _).mp hz).1),?_⟩
    apply interval_le (t := (W ω).source.capture u.switchFrame + x + h/2)
      (x := y-x) (mul_pos (Real.exp_pos _) dep.rate_pos) c.missed.coe_nonneg
      c.discontinuities.coe_nonneg (density dep ω r)
    intro k hz he
    exact Bool.and_eq_true _ _ |>.mpr ⟨hz,by rw [he]; simp⟩
  · rw [sub_self]
    exact ⟨le_rfl,le_rfl⟩

include hk in
omit [Fintype H] in
private theorem quote_step (ω : UnifiedSpace H R) (r : Fin R)
    {h : ℝ} (hh : 0 ≤ h) (F n : ℕ) :
    let s := senderAt dep la c kn (W ω) n
    let u := senderAt dep la c kn (W ω) (n+1)
    let x := assocGet s.levels r 0
    let y := assocGet u.levels r 0
    let p := switchPrices cfg params h
    quote dep la c kn ω r h F n ≤
      if u.switchFrame ≤ F then
        (p.1*y - p.1*x) + p.2 * ((revised s.levels u.levels).toNat : ℝ)
      else 0 := by
  intro s u x y p
  have hR := Nat.zero_lt_of_lt r.isLt
  have hb : x ≤ y + ((revised s.levels u.levels).toNat : ℝ) * descentBudget cfg params :=
    sender_revision_drop_le dep la c hk (W ω) n r
  have hp := price_spec dep la c h hh hk
  unfold quote
  dsimp only
  by_cases ht : u.switchFrame ≤ F
  · rw [ite_eq_left ht]
    by_cases hr : revised s.levels u.levels
    · rw [ite_eq_left ⟨ht,hr⟩]
      rw [hr,Bool.toNat_true,Nat.cast_one,one_mul] at hb
      rw [hr,Bool.toNat_true,Nat.cast_one,mul_one,← mul_sub]
      have hl : -descentBudget cfg params ≤ y-x := by linarith only [hb]
      have hu : y-x ≤ kn.maxLat :=
        (sub_le_self _ ((stored_levels dep la c hk (W ω) hR n).2 r).1).trans
          ((stored_levels dep la c hk (W ω) hR (n+1)).2 r).2
      exact hp.2.2 (y-x) hl hu
    · have hn := Bool.eq_false_iff.mpr hr
      rw [ite_eq_right (fun hv => hr hv.2),hn,Bool.toNat_false,Nat.cast_zero,
        mul_zero,add_zero]
      rw [hn,Bool.toNat_false,Nat.cast_zero,zero_mul,add_zero] at hb
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hb hp.1)
  · rw [ite_eq_right ht,ite_eq_right (fun hv => ht hv.1)]

include hk in
omit [Fintype H] in
/-- Pathwise, per speaker, for every output horizon. Opening pays no
recurring fee. Repeated down/up cycles must finance every new rise. -/
theorem quote_sum_le (ω : UnifiedSpace H R) (r : Fin R) {h : ℝ} (hh : 0 ≤ h) (F N : ℕ) :
    let p := switchPrices cfg params h
    ∑ n ∈ range N, quote dep la c kn ω r h F n ≤
      p.1 * kn.maxLat + p.2 * revisionCount dep la c (W ω) kn N F := by
  intro p
  let s := senderAt dep la c kn (W ω)
  let b n := p.1 * assocGet (s n).levels r 0
  let count n := (revised (s n).levels (s (n+1)).levels).toNat
  have hR := Nat.zero_lt_of_lt r.isLt
  have hp := (price_spec dep la c h hh hk).1
  have hbal := sum_through_frame (fun n => (s n).switchFrame)
    (fun n => b (n+1) - b n) b (p.1*kn.maxLat) N F
    ⟨by rw [show s 0 = _ from sender_initial dep la c (W ω) kn]; rfl,
      mul_nonneg hp ((stored_levels dep la c hk (W ω) hR 0).2 r).1⟩
    (fun n _ => mul_le_mul_of_nonneg_left ((stored_levels dep la c hk (W ω) hR n).2 r).2 hp)
    (fun n => ⟨(sender_addedDelay_le dep la c hk (W ω) hR n).1,le_rfl⟩)
  have ha : ∑ n ∈ range N, quote dep la c kn ω r h F n ≤
      ∑ n ∈ range N, if (s (n+1)).switchFrame ≤ F then
        (b (n+1) - b n) + p.2 * count n else 0 :=
    sum_le_sum fun n _ => quote_step dep la c hk ω r hh F n
  refine ha.trans (le_trans ?_ (add_le_add hbal le_rfl))
  rw [revisionCount,Nat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  change (if (s (n+1)).switchFrame ≤ F then _ else _) ≤
    (if (s (n+1)).switchFrame ≤ F then _ else _) +
      p.2 * ((if (s (n+1)).switchFrame ≤ F then count n else 0 : ℕ) : ℝ)
  split
  · exact le_rfl
  · simp

/-- The summed absolute error of the half-price forecast, on one
speaker and at any output horizon. This includes prefixes in which
the speaker heard none of the issued commands. -/
theorem error_le_sum (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F N K : ℕ) :
    2 * ∑ n ∈ range N, |increment dep la c hk r h F n K ω - quote dep la c kn ω r h F n / 2| ≤
      ∑ n ∈ range N, quote dep la c kn ω r h F n := by
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  obtain ⟨hl,hu⟩ := increment_mem dep la c hk ω r h F n K
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

theorem released_le_sum (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F N K : ℕ) :
    released dep la c hk ω r h F N K ≤ ∑ n ∈ range N, quote dep la c kn ω r h F n := by
  have hh' := sum_le_sum (s := range N) fun n _ =>
    (increment_mem dep la c hk ω r h F n K).2
  unfold increment at hh'
  rw [sum_range_sub (fun i => released dep la c hk ω r h F i K),
    show released dep la c hk ω r h F 0 K = 0 by
    simp only [released,relaxed,sub_self],sub_zero] at hh'
  exact hh'

theorem released_le (ω : UnifiedSpace H R) (r : Fin R) {h : ℝ} (hh : 0 ≤ h) (F N K : ℕ) :
    let p := switchPrices cfg params h
    released dep la c hk ω r h F N K ≤
      p.1 * kn.maxLat + p.2 * revisionCount dep la c (W ω) kn N F := by
  exact (released_le_sum dep la c hk ω r h F N K).trans (quote_sum_le dep la c hk ω r hh F N)

/-- Credit can never include compulsory silence, short-run penalties,
restart skips, or costs on played samples. -/
theorem released_mem (ω : UnifiedSpace H R) (r : Fin R) (h : ℝ) (F N K : ℕ) :
    released dep la c hk ω r h F N K ∈ Set.Icc 0 (opportunityLoss dep la c hk ω r K) := by
  have hz (k) :
      (callbackClosed ((W ω).speaker r) k → relaxed dep la c hk ω r h F N k) ∧
      (relaxed dep la c hk ω r h F N k → receiverClosed dep la c hk ω r k) := by
    induction N with
    | zero =>
      exact ⟨fun he => (receiverClosed_iff dep la c hk ω r k).mpr
        (callbackClosed_none la (S) (W ω) r k he),id⟩
    | succ n ih =>
      rw [relaxed]
      dsimp only
      split
      · exact ⟨fun he => Bool.and_eq_true _ _ |>.mpr
          ⟨ih.1 he,by rw [he]; rfl⟩,fun he => ih.2 ((Bool.and_eq_true _ _).mp he).1⟩
      · exact ih
  exact ⟨sub_nonneg.mpr (Gap.optimum_mono K c.missed.coe_nonneg c.discontinuities.coe_nonneg
      fun k => (hz k).2), sub_le_sub_left (Gap.optimum_mono K c.missed.coe_nonneg
        c.discontinuities.coe_nonneg fun k => (hz k).1) _⟩

/-- All event prefixes at once, up to the fastest possible source
horizon. This is a retrospective decomposition, never a receiver input. -/
def credit (h T : ℝ) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  ⨆ N : ℕ, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (released dep la c hk ω r h
    ⌊clock * T * dep.rate⌋₊ N (speakerSampleCount dep ω r T))

theorem credit_le (h T : ℝ) (ω : UnifiedSpace H R) :
    credit dep la c hk h T ω ≤ receiverLossPrefix dep la c hk T ω := by
  refine iSup_le fun N => mul_le_mul_right (sum_le_sum fun r _ => ENNReal.ofReal_le_ofReal ?_) _
  refine (released_mem dep la c hk ω r h _ N _).2.trans ?_
  unfold receiverLossAt
  refine (le_add_of_nonneg_right (sum_nonneg fun _ _ => ?_)).trans
    (le_add_of_nonneg_right (mul_nonneg c.missed.coe_nonneg (sum_nonneg fun _ _ => ?_)))
  · split
    · exact le_rfl
    · exact le_max_left ..
  · split <;> positivity

/-- Total posted exposure. It depends only on the sender commands.
This can be less than the affine bound when little delay is added. -/
def exposure (kn : TightKnobs ℝ) (h T : ℝ) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  ⨆ N : ℕ, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (∑ n ∈ range N, quote dep la c kn ω r h ⌊clock * T * dep.rate⌋₊ n)

theorem credit_le_exposure (h T : ℝ) (ω : UnifiedSpace H R) :
    credit dep la c hk h T ω ≤ exposure dep la c kn h T ω := by
  refine iSup_mono fun N => mul_le_mul_right (sum_le_sum fun r _ =>
    ENNReal.ofReal_le_ofReal (released_le_sum dep la c hk ω r h _ N _)) _

include hk in
omit [Fintype H] in
private theorem exposure_envelope (hR : 0 < R) {h T : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ T) :
    let p := switchPrices cfg params h
    ∃ b : UnifiedSpace H R → ℝ≥0∞, Measurable b ∧ (∀ ω, exposure dep la c kn h T ω ≤ b ω) ∧
      (∫⁻ ω, b ω ∂unifiedMeasure) ≤ ENNReal.ofReal (switchRate cfg params h) * ENNReal.ofReal T +
        (ENNReal.ofReal (p.1*kn.maxLat) + ENNReal.ofReal (p.2 * prefixRevisionLimit cfg params 0)) := by
  intro p
  have hT := mul_nonneg (Real.exp_pos maxClockLogRate).le ht
  obtain ⟨b,hb,hn,he⟩ := revision_envelope dep la c hk hR hT
  let a := ENNReal.ofReal (p.1*kn.maxLat)
  let f := ENNReal.ofReal p.2
  refine ⟨fun ω => a + f * b ω,measurable_const.add (measurable_const.mul hb),?_,?_⟩
  · intro ω
    refine iSup_le fun N => ?_
    have h₁ (r : Fin R) :
        ENNReal.ofReal (∑ n ∈ range N, quote dep la c kn ω r h ⌊clock * T * dep.rate⌋₊ n) ≤ a + f*b ω := by
      refine (ENNReal.ofReal_le_ofReal (quote_sum_le dep la c hk ω r hh _ N)).trans
        (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
      rw [ENNReal.ofReal_mul (price_spec dep la c h hh hk).2.1]
      exact mul_le_mul_right (hn ω N) _
    refine (mul_le_mul_right (sum_le_sum fun r _ => h₁ r) _).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _)
  · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,add_left_comm]
    refine add_le_add le_rfl ((mul_le_mul_right
      (he.trans (ENNReal.ofReal_le_ofReal (revisionLimit_linear dep la c hk hT))) _).trans ?_)
    rw [← ENNReal.ofReal_mul (price_spec dep la c h hh hk).2.1,← ENNReal.ofReal_mul' ht]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    change p.2 * (_ + _) ≤ p.2 * (clock * min (dep.rate / levelSwitchCooldown cfg kn)
      (triggerRate params)) * T + _
    exact le_of_eq (by ring)

/-- The expected rate of the sender's full quote under the joint
prior, evaluated on the actual commands. -/
def exposureRate (kn : TightKnobs ℝ) (h : ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, exposure dep la c kn h T ω ∂unifiedMeasure

include hk in
omit [Fintype H] in
theorem exposureRate_le (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    exposureRate dep la c kn h ≤ ENNReal.ofReal (switchRate cfg params h) := by
  let p := switchPrices cfg params h
  let C := ENNReal.ofReal (p.1*kn.maxLat) + ENNReal.ofReal (p.2 * prefixRevisionLimit cfg params 0)
  refine Unisono.Spec.longRun_le (C := C)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) 0 fun T ht => ?_
  obtain ⟨_,_,hb,he⟩ := exposure_envelope dep la c hk hR hh ht
  exact (lintegral_mono hb).trans he

/-- Twice the absolute error of posting the midpoint for each
individual increment, summed before averaging. Cancellation between
overestimates and underestimates gives no credit. -/
def twiceError (h T : ℝ) (ω : UnifiedSpace H R) : ℝ≥0∞ :=
  let F := ⌊clock * T * dep.rate⌋₊
  ⨆ N : ℕ, (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (2 * ∑ n ∈ range N, |increment dep la c hk r h F n (speakerSampleCount dep ω r T) ω -
      quote dep la c kn ω r h F n / 2|)

theorem error_rate (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    longRun (fun T => ∫⁻ ω, twiceError dep la c hk h T ω ∂unifiedMeasure) ≤
      ENNReal.ofReal (switchRate cfg params h) := by
  refine le_trans ?_ (exposureRate_le dep la c hk hR hh)
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right
    (lintegral_mono fun ω => iSup_mono fun N => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (error_le_sum dep la c hk ω r h _ N _)) _) _)

/-- A bound uniform over all prior draws after integration. Only the
envelope is required to be measurable. All other charges can remain
coupled to the actual controller on the same path and horizon. -/
theorem rate_le (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h)
    (X : Time → UnifiedSpace H R → ℝ≥0∞) :
    longRun (fun T => ∫⁻ ω, X T ω ∂unifiedMeasure) ≤
      longRun (fun T => ∫⁻ ω, X T ω - credit dep la c hk h T ω ∂unifiedMeasure) +
      ENNReal.ofReal (switchRate cfg params h) := by
  let p := switchPrices cfg params h
  let C := ENNReal.ofReal (p.1*kn.maxLat) + ENNReal.ofReal (p.2 * prefixRevisionLimit cfg params 0)
  let B := ENNReal.ofReal (switchRate cfg params h)
  let A := fun T => ∫⁻ ω, X T ω - credit dep la c hk h T ω ∂unifiedMeasure
  let D := fun T => B * ENNReal.ofReal T + C
  have hl : longRun D ≤ B := Unisono.Spec.longRun_le (C := C)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) 0 (fun _ _ => le_rfl)
  refine le_trans ?_ ((longRun_add_le A D).trans (add_le_add le_rfl hl))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
  obtain ⟨b,hb,hb₁,hb₂⟩ := exposure_envelope dep la c hk hR hh ht
  refine ENNReal.div_le_div_right (le_trans ?_ (add_le_add (le_refl (A T)) hb₂)) _
  unfold A
  rw [← lintegral_add_right _ hb]
  exact lintegral_mono fun ω => le_tsub_add.trans (add_le_add le_rfl ((credit_le_exposure dep la c hk h T ω).trans (hb₁ ω)))

/-- The exact value removed by relaxing the binary closures. The
remaining cost still includes all penalties for actual short runs and
restart jumps. -/
def residualRate (h : ℝ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, receiverLossPrefix dep la c hk T ω -
    credit dep la c hk h T ω ∂unifiedMeasure

/-- One term of the settled debit in the Bellman comparison. -/
theorem service_mem (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    serviceExcessRate dep la c (kn := kn) ∈ Set.Icc (residualRate dep la c hk h)
      (residualRate dep la c hk h + ENNReal.ofReal (switchRate cfg params h)) := by
  rw [serviceExcessRate_eq dep la c hk]
  exact ⟨limsup_le_limsup (Eventually.of_forall fun _ => ENNReal.div_le_div_right
    (lintegral_mono fun _ => tsub_le_self ..) _),
    rate_le dep la c hk hR hh (receiverLossPrefix dep la c hk)⟩

/-- Replace this part of betweenLoss without losing the previous
reservation and run bounds. No postulate about closed-loop delivery. -/
theorem excess_le {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    (S).avgExpectedCost unifiedMeasure (W) la c -
      τ.leastExpectedCost unifiedMeasure (W) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          min (min (Reserved.rate dep la c hk)
            (servicePriceRate dep (Position.runService dep la c hk)))
            (residualRate dep la c hk h + ENNReal.ofReal (switchRate cfg params h))))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (le_min (le_min (Reserved.serviceExcessRate_le dep la c hk)
      (runServiceRate_bounds dep la c hk).1) (service_mem dep la c hk hR hh).2)

def gain (h T : ℝ) : ℝ≥0∞ := ∫⁻ ω, credit dep la c hk h T ω ∂unifiedMeasure

theorem gain_le (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    longRun (gain dep la c hk h) ≤ ENNReal.ofReal (switchRate cfg params h) := by
  have hb := rate_le dep la c hk hR hh (credit dep la c hk h)
  simpa only [gain,tsub_self,lintegral_zero,longRun,ENNReal.zero_div,limsup_const,zero_add] using hb

/-- Net credit after refunding only the binary service increment.
Keep the five non-miss costs and the skip debit at the same horizon.
The refund is a value difference, not a count of accepted samples. -/
def relaxedMargin (h : ℝ) : ℝ≥0∞ :=
  liminf (fun T => (earned dep la c hk T + gain dep la c hk h T - charged dep la c kn T) /
    ENNReal.ofReal T) atTop

/-- No prior conditioning or exchange of the time limit and expectation.
Proving a positive lower endpoint is still required to exclude silence. -/
theorem savings_mem (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h) :
    savingsMargin dep la c hk ∈ Set.Icc
      (relaxedMargin dep la c hk h - ENNReal.ofReal (switchRate cfg params h))
      (relaxedMargin dep la c hk h) := by
  refine ⟨tsub_le_iff_left.mpr ?_,
    liminf_le_liminf (Eventually.of_forall fun _ => ENNReal.div_le_div_right
      (tsub_le_tsub_right (le_add_right le_rfl) _) _)⟩
  rw [add_comm]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let δ := ENNReal.ofReal (switchRate cfg params h)
  have he : ∀ᶠ t in atTop, gain dep la c hk h t / ENNReal.ofReal t < δ + ε :=
    eventually_lt_of_limsup_lt ((gain_le dep la c hk hR hh).trans_lt
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_ne_zero.mpr hε.ne')))
  unfold relaxedMargin savingsMargin
  rw [add_assoc,← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [he] with t ht
  refine le_trans ?_ (add_le_add le_rfl ht.le)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right (tsub_le_iff_right.mpr ?_) _
  rw [add_right_comm]
  exact add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl

section Estimation
open Unisono.Spec.Streaming.RunMeasurable
local notation "state" => fun (ω : UnifiedSpace H R) i => senderAt dep la c kn (W ω) i

omit [Fintype H] in
private theorem interval_endpoints (ω : UnifiedSpace H R) (n : ℕ) (r : Fin R)
    (F : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    let s := (state) ω n
    let u := (state) ω (n+1)
    let x := assocGet s.levels r 0
    let y := assocGet u.levels r 0
    (u.switchFrame ≤ F ∧ revised s.levels u.levels) ∧ h < y-x ↔
      (u.switchFrame ≤ F ∧ s.levels.length ≠ 0) ∧ h < y-x := by
  intro s u x y
  by_cases he : s.levels = u.levels
  · have hy : x = y := congrArg (fun l => assocGet l r 0) he
    simp [hy,not_lt.mpr hh]
  simp [revised,he]

private theorem fields (r : Fin R) (n : ℕ) :
    Measurable fun ω : UnifiedSpace H R =>
      let s := (state) ω n
      (s.switchFrame,s.levels.length,assocGet s.levels r 0) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hs := (measurable_tightState cfg params dep.sender).comp
    (Timer.measurable_views dep la c (kn := kn) n)
  have hf := measurable_roundFields.comp hs
  exact hf.snd.snd.prodMk (hf.snd.fst.prodMk ((measurable_delayCommand r).comp hs).snd)

private theorem seen (r : Fin R) (F n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    MeasurableSet {ω : UnifiedSpace H R |
      let s := (state) ω n
      let u := (state) ω (n+1)
      (u.switchFrame ≤ F ∧ revised s.levels u.levels) ∧
        h < assocGet u.levels r 0 - assocGet s.levels r 0} := by
  simp_rw [interval_endpoints dep la c (kn := kn) _ n r F h hh]
  have ha := fields dep la c (kn := kn) r n
  have hb := fields dep la c (kn := kn) r (n+1)
  exact ((measurableSet_le hb.fst measurable_const).inter
    ((measurableSet_eq_fun ha.snd.fst measurable_const).compl)).inter
      (measurableSet_lt measurable_const (hb.snd.snd.sub ha.snd.snd))

private theorem quote_measurable (r : Fin R) (F n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Measurable fun ω => quote dep la c kn ω r h F n := by
  have ha := fields dep la c (kn := kn) r n
  have hb := fields dep la c (kn := kn) r (n+1)
  simp only [quote,charge_eq,← ite_and]
  exact Measurable.ite (seen dep la c (kn := kn) r F n hh)
    (measurable_const.add (measurable_const.mul
      ((hb.snd.snd.sub ha.snd.snd).sub measurable_const))) measurable_const

private theorem closed_set (r : Fin R) (k : ℕ) :
    MeasurableSet {ω | receiverClosed dep la c hk ω r k} := by
  convert (state_true dep la c (kn := kn) r (k+1)).compl using 1
  ext ω
  simp [receiverClosed_iff,Gap.state,Option.isSome_iff_ne_none]

omit pop [DecidableEq H] [Fintype H] in
private theorem capture_at {Ω : Type} [MeasurableSpace Ω] {index : Ω → ℕ}
    (cap : Ω → ℕ → ℝ) (hc : ∀ n, Measurable fun ω => cap ω n) (hi : Measurable index) :
    Measurable fun ω => cap ω (index ω) := by
  have hu : Measurable (fun q : Ω × ℕ => cap q.1 q.2) :=
    measurable_from_prod_countable_left hc
  exact hu.comp (measurable_id.prodMk hi)

omit pop [DecidableEq H] [Fintype H] in
private theorem band_test (A : Prop) [Decidable A] (z c : ℕ → Bool) (out : ℕ → ℝ)
    (t y h : ℝ) (k : ℕ) :
    (if A then fun i => z i && (c i || !band out t (t+(y-h)) i) else z) k = true ↔
      z k ∧ (c k ∨ ¬((A ∧ h < y) ∧ t ≤ out k ∧ out k < t+(y-h))) := by
  split
  · rename_i ht
    have hw : t ≤ out k ∧ out k < t+(y-h) → h < y :=
      fun hh => by linarith only [hh.1,hh.2]
    simp only [band,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,ht,true_and]
    tauto
  · simp [*]

private theorem relaxed_set (r : Fin R) (F N k : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    MeasurableSet {ω | relaxed dep la c hk ω r h F N k} := by
  induction N with
  | zero => exact closed_set dep la c hk r k
  | succ n ih =>
    let x (ω) := assocGet ((state) ω n).levels r 0
    let y (ω) := assocGet ((state) ω (n+1)).levels r 0
    let t (ω) := (W ω).source.capture ((state) ω (n+1)).switchFrame + x ω + h/2
    let out (ω) := ((W ω).speaker r).out k
    have ha := fields dep la c (kn := kn) r n
    have hb := fields dep la c (kn := kn) r (n+1)
    have hw := unifiedWorld_measurableWorld dep
    have hc := capture_at (index := fun ω => ((state) ω (n+1)).switchFrame)
      (fun ω => (W ω).source.capture) hw.capture hb.fst
    have ht : Measurable t := (hc.add ha.snd.snd).add measurable_const
    have he : MeasurableSet {ω | t ω ≤ out ω ∧ out ω < t ω + (y ω - x ω - h)} :=
      (measurableSet_le ht (hw.out r k)).inter
        (measurableSet_lt (hw.out r k) (ht.add ((hb.snd.snd.sub ha.snd.snd).sub measurable_const)))
    convert ih.inter ((callbackClosed_set dep r k).union
      (((seen dep la c (kn := kn) r F n hh).inter he).compl)) using 1
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,relaxed]
    exact band_test _ _ _ _ _ _ _ _

private theorem increment_measurable (r : Fin R) (F n K : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (increment dep la c hk r h F n K) := by
  have hz (m) : Measurable fun ω =>
      Gap.optimum c.missed c.discontinuities (relaxed dep la c hk ω r h F m) K :=
    (Gap.scan_measurable c (z := fun ω => relaxed dep la c hk ω r h F m)
      (fun i => relaxed_set dep la c hk r F m i hh) 0 K).fst
  unfold increment released
  simp_rw [sub_sub_sub_cancel_left]
  exact (hz n).sub (hz (n+1))

variable (r : Fin R) (F n : ℕ) {h : ℝ}

/-- Condition on the scalar interval price alone. Event and output
horizons index the statistical experiment. The price reads only the
issued command, its predecessor and the public frame cutoff. -/
@[instance_reducible] def information (kn : TightKnobs ℝ) (h : ℝ) : MeasurableSpace (UnifiedSpace H R) :=
  MeasurableSpace.comap (fun ω => quote dep la c kn ω r h F n) inferInstance

local notation "obs" => information dep la c r F n kn h
/-- The service increment for the physical horizon T. The realized
speaker sample count belongs only to the label. -/
def outcome (h T : ℝ) (ω : UnifiedSpace H R) : ℝ :=
  increment dep la c hk r h F n (speakerSampleCount dep ω r T) ω

private theorem measurable_outcome (hh : 0 ≤ h) (T : Time) :
    Measurable (outcome dep la c hk r F n h T) := by
  have hw := unifiedWorld_measurableWorld dep
  exact Measurable.find (f := fun K => increment dep la c hk r h F n K)
    (p := fun K ω => T ≤ ((W ω).speaker r).out K)
    (fun K => increment_measurable dep la c hk r F n K hh)
    (fun K => measurableSet_le measurable_const (hw.out r K)) (fun ω => exists_out_ge dep ω r T)

local notation "label" => outcome dep la c hk r F n h
local notation "bill" => fun ω => quote dep la c kn ω r h F n

/-- Forecast the *increment* of service loss from the issued command.
This is the population target, not a counterfactual rollout. -/
def posterior (h : ℝ) (T : Time) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[outcome dep la c hk r F n h T | information dep la c r F n kn h]

private theorem bounded (hh : 0 ≤ h) (T : Time) :
    MemLp ((label) T) 2 unifiedMeasure ∧
      MemLp (fun ω => (bill) ω / 2) 2 unifiedMeasure := by
  let a := (c.missed : ℝ) * (clock * dep.rate)
  let b := (c.missed : ℝ) + c.discontinuities
  have hm : 0 ≤ a := mul_nonneg c.missed.coe_nonneg (mul_pos (Real.exp_pos _) dep.rate_pos).le
  have hl : 0 ≤ b := add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg
  have hu (ω : UnifiedSpace H R) : (bill) ω ≤ b + a*kn.maxLat := by
    unfold quote
    dsimp only
    split
    · rw [charge_eq]
      split
      · have hs := stored_levels dep la c hk (W ω) (Nat.zero_lt_of_lt r.isLt)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((sub_le_self _ hh).trans ((sub_le_self _ ((hs n).2 r).1).trans
            ((hs (n+1)).2 r).2)) hm)
      · exact add_nonneg hl (mul_nonneg hm hk.maxLat_pos.le)
    · exact add_nonneg hl (mul_nonneg hm hk.maxLat_pos.le)
  refine ⟨MemLp.of_bound (measurable_outcome dep la c hk r F n hh T).aestronglyMeasurable
      (b+a*kn.maxLat) (Eventually.of_forall fun ω => ?_),
    MemLp.of_bound ((quote_measurable dep la c (kn := kn) r F n hh).div_const (2:ℝ)).aestronglyMeasurable
      (b+a*kn.maxLat) (Eventually.of_forall fun ω => ?_)⟩
  · obtain ⟨h₁,h₂⟩ := increment_mem dep la c hk ω r h F n (speakerSampleCount dep ω r T)
    rw [Real.norm_eq_abs,outcome,abs_of_nonneg h₁]
    exact h₂.trans (hu ω)
  · have hn := (increment_mem dep la c hk ω r h F n (speakerSampleCount dep ω r T)).1.trans
      (increment_mem dep la c hk ω r h F n (speakerSampleCount dep ω r T)).2
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2))]
    exact (half_le_self hn).trans (hu ω)

/-- The mean squared error of the midpoint splits into unavoidable
variation given the command price and error relative to its posterior.
The same label telescopes in the settled Bellman service term. -/
theorem prediction_mse (hh : 0 ≤ h) (T : Time) :
    let y := (label) T
    let q := posterior dep la c hk r F n h T
    let x := fun ω => (bill) ω / 2
    mse y x = mse y q + mse q x := by
  have ho : Measurable[(obs)] (bill) := comap_measurable _
  obtain ⟨hy,hx⟩ := bounded dep la c hk r F n hh T
  exact projection_mse (quote_measurable dep la c (kn := kn) r F n hh).comap_le hy
    (ho.div_const _).stronglyMeasurable hx

/-- Integrating posterior predictions, then adding the increments,
recovers the full expected credit for any event prefix and physical horizon.
Overlapping command intervals require no independence assumption. -/
theorem expected_credit (hh : 0 ≤ h) (N : ℕ) (T : Time) :
    ∑ i ∈ range N, (∫ ω, posterior dep la c hk r F i h T ω ∂unifiedMeasure) =
    ∫ ω, released dep la c hk ω r h F N (speakerSampleCount dep ω r T) ∂unifiedMeasure := by
  have hmean (i : ℕ) :
      (∫ ω, posterior dep la c hk r F i h T ω ∂unifiedMeasure) =
      ∫ ω, outcome dep la c hk r F i h T ω ∂unifiedMeasure :=
    integral_condExp (μ := unifiedMeasure) (f := outcome dep la c hk r F i h T)
      (show information dep la c r F i kn h ≤ Prod.instMeasurableSpace from
        (quote_measurable dep la c (kn := kn) r F i hh).comap_le)
  simp_rw [hmean]
  rw [← integral_finsetSum _ fun i _ =>
    (bounded dep la c hk r F i hh T).1.integrable (by norm_num)]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only [outcome,increment]
  rw [sum_range_sub (fun i => released dep la c hk ω r h F i (speakerSampleCount dep ω r T)),
    show released dep la c hk ω r h F 0 (speakerSampleCount dep ω r T) = 0 by
      simp only [released,relaxed,sub_self],sub_zero]

end Estimation

end Unisono.Solutions.Tight.Bellman.Switch
