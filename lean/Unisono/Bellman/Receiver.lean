-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
public import Unisono.Bellman.Timing
public import Unisono.Bellman.Reserved
import Unisono.Solutions.Adaptive.UnifiedTightStartup
public import Unisono.Solutions.Adaptive.UnifiedTightProbCore
public import Unisono.Model.Regulation

/-!
# Receiver decisions in the network Bellman comparison

One nominal step uses a quadratic continuation. Actual incurred roughness
uses the two device clocks. The comparison with all causal policies needs
a joint charge for settled crossings, speed changes, missed samples and
interruptions above the common play/mute floor. The comparison keeps a
separate continuation loss after removing that charge.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}

section Regulation
open Unisono.Model.Regulation

private theorem frac (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = n / (d : ℝ) := rfl

/-- The cancellation-free expression in the shared kernel implements
the gain from the infinite-horizon scalar regulation problem. -/
theorem regulationGain_eq {a : ℝ} (ha : 0 < a) :
    regulationGain (a^2) = gainFor a := by
  let y := modulusSum a
  let r := Real.sqrt (a^2 * y)
  have hy : 0 < y := by unfold y modulusSum; positivity
  have hquad : y^2 - 4 = a^2 * y := by
    unfold y modulusSum
    have hs := Real.sq_sqrt (show 0 ≤ a^4 + 16 by positivity)
    linear_combination hs / 4
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = y^2 - 4 := hquad.symm ▸ Real.sq_sqrt (by positivity : 0 ≤ a^2 * y)
  have hmod : modulus a = (y-r)/2 := by
    change (y - Real.sqrt (y^2 - 4)) / 2 = _
    rw [hquad]
  have he : (1 / 2 : ℝ) * (a^2 + Real.sqrt (a^2 * a^2 + 16)) = y := by
    unfold y modulusSum
    rw [show a^2 * a^2 = a^4 by ring]
    ring
  change (let y' := (sQ 1 2 : ℝ) * (a^2 + Real.sqrt (a^2 * a^2 + sQ 16 1))
          let r' := Real.sqrt (a^2 * y')
          (r'+r')/(y'+r')) = 1 - modulus a ^ 2
  norm_num only [frac, Int.cast_ofNat, Int.cast_one, Nat.cast_ofNat, Nat.cast_one, div_one]
  rw [he,hmod]
  change (r + r) / (y + r) = 1 - ((y - r) / 2)^2
  rw [div_eq_iff (by positivity : y + r ≠ 0)]
  linear_combination ((r-y)/4) * hr2

/-- The actual gain prices position in frames and change of advance
in frames per slot. Both prices remain symbolic. -/
theorem receiver_weight (cfg : AlgConfig H R ℝ) (w : EvalWeights ℝ)
    (hr : 0 < cfg.rate) (hp : 0 < staticPrice R w) (hq : 0 < w.roughness) :
    let g := playoutGain cfg (staticPrice R w) w.roughness
    0 < g ∧ g < 1 ∧ weight g = (staticPrice R w / w.roughness) / cfg.rate^4 := by
  let z := Real.sqrt (staticPrice R w / w.roughness) / (cfg.rate * cfg.rate)
  have hz : 0 < z := by unfold z; positivity
  have ha := Real.sqrt_pos.mpr hz
  have he : playoutGain cfg (staticPrice R w) w.roughness = gainFor (Real.sqrt z) := by
    rw [playoutGain_real,ite_eq_left hp,ite_eq_left hq,← regulationGain_eq ha,Real.sq_sqrt hz.le]
  dsimp only
  rw [he,weight_gainFor ha]
  refine ⟨gainFor_pos ha,gainFor_lt_one ha,?_⟩
  rw [show Real.sqrt z ^ 4 = (Real.sqrt z ^ 2)^2 by ring,Real.sq_sqrt hz.le]
  unfold z
  rw [div_pow,Real.sq_sqrt (div_pos hp hq).le]
  ring

private theorem regulatedPace_eq (u g v e : ℝ) :
    regulatedPace u g v e =
      max (-u) (min u (v + max (-(g*(u+u))) (min (g*(u+u)) (law g (e,v))))) := by
  have h2 : (sQ 2 1 : ℝ) = 2 := by norm_num [frac]
  change max (-u) (min u (v + max (-(g*(u+u))) (min (g*(u+u))
    (g*g/(sQ 2 1-g)*e-g*v)))) = _
  rw [h2, ← sq]
  rfl

private theorem accepted_change {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target : ℝ} {k first : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,first)) (k+1)).2 = some y) :
    y-(x+1)-v = regulatedPace u ctrl.gain v (target-(x+1)) - v := by
  simp only [playSampleStep, beq_self_eq_true, ↓reduceIte] at hstep
  split at hstep
  · cases hstep
    exact congrArg (· - v) (add_sub_cancel_left _ _)
  · cases hstep

/-- Both limits act on a single scalar. The larger violation suffices
even if the nominal regulator would exceed both limits at once. -/
def limitError (u g v a : ℝ) : ℝ :=
  max 0 (max (|a| - g*(u+u)) (|v+a| - u))

private theorem projection_error_le (u g v e : ℝ) :
    let a := law g (e,v)
    |regulatedPace u g v e - v - a| ≤ limitError u g v a := by
  intro a
  let r := g*(u+u)
  let d := max (-r) (min r a)
  let E := limitError u g v a
  have h0 : 0 ≤ E := le_max_left ..
  have h1 : |a| - r ≤ E := le_max_of_le_right (le_max_left ..)
  have h2 : |v+a| - u ≤ E := le_max_of_le_right (le_max_right ..)
  obtain ⟨ha,hb⟩ := abs_le.mp (sub_le_iff_le_add.mp h1)
  obtain ⟨hc,hd⟩ := abs_le.mp (sub_le_iff_le_add.mp h2)
  have hl : a-E ≤ d := le_max_of_le_right (le_min (by linarith) (by linarith))
  have hr : d ≤ a+E := max_le (by linarith) ((min_le_right ..).trans (by linarith))
  rw [regulatedPace_eq]
  change |max (-u) (min u (v+d)) - v - a| ≤ E
  have hp : v+a-E ≤ max (-u) (min u (v+d)) :=
    le_max_of_le_right (le_min (by linarith) (by linarith))
  have hq : max (-u) (min u (v+d)) ≤ v+a+E :=
    max_le (by linarith) ((min_le_right ..).trans (by linarith))
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hq]⟩

/-- The previous pace is v. Both projections are onto intervals
containing v in pace coordinates. The variational inequality holds for
any alternative change w satisfying both constraints. -/
private theorem projection_sign {u g v w : ℝ} (e : ℝ) (hw : |v+w| ≤ u)
    (hd : |w| ≤ g*(u+u)) :
    let a := regulatedPace u g v e - v
    (a-w) * (a-law g (e,v)) ≤ 0 := by
  let l := law g (e,v)
  let r := g * (u+u)
  let d := max (-r) (min r l)
  let p := max (-u) (min u (v+d))
  have eq : regulatedPace u g v e = p := regulatedPace_eq ..
  dsimp only
  rw [eq]
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  rcases lt_trichotomy (p-v) w with h | h | h
  · have hlt : v+d < v+w := by
      by_contra! hn
      have hle : v+w ≤ p := le_max_of_le_right (le_min hw₂ hn)
      linarith
    have hd' : d < w := by linarith
    have hl : l ≤ d := by
      have hr : d < r := hd'.trans_le hd₂
      exact le_max_of_le_right (le_min (le_of_not_gt fun h' =>
        hr.not_ge (le_max_of_le_right (le_min le_rfl h'.le))) le_rfl)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr
      (le_sub_iff_add_le'.mpr (le_max_of_le_right (le_min
        ((add_le_add_right hl v).trans (hlt.le.trans hw₂)) (add_le_add_right hl v)))))
  · rw [h,sub_self,zero_mul]
  · have hlt : v+w < v+d := by
      by_contra! hn
      have hle : p ≤ v+w := max_le hw₁ ((min_le_right ..).trans hn)
      linarith
    have hd' : w < d := by linarith
    have hl : d ≤ l := by
      have hr : -r < d := hd₁.trans_lt hd'
      exact max_le (le_of_not_gt fun h' =>
        hr.not_ge (max_le le_rfl ((min_le_right ..).trans h'.le))) (min_le_right ..)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr
      (sub_le_iff_le_add'.mpr (max_le (hw₁.trans (hlt.le.trans (add_le_add_right hl v)))
        ((min_le_right ..).trans (add_le_add_right hl v)))))

/-- At an accepted continuous step, using the local estimate instead
of the desired position costs at most a squared estimation error in the
nominal one-step Bellman comparison. The alternative may use the true
position. It must obey the same speed and change limits. This statement
does not price a rejection, a restart or a revision to the continuation. -/
theorem receiver_step_le {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target : ℝ} {k first : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,first)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (desired w : ℝ)
    (hw : |v+w| ≤ u) (hd : |w| ≤ ctrl.gain * (u+u)) :
    let g := ctrl.gain
    let state := (desired-(x+1),v)
    let a := y-(x+1)-v
    cost g state a + Unisono.Model.Regulation.value g (next state a 0) ≤
      cost g state w + Unisono.Model.Regulation.value g (next state w 0) +
        (gainE g * (target-desired))^2 / (1-g) := by
  intro g state a
  rw [cost_add_value hg hg', cost_add_value hg hg', add_assoc, ← add_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hg').le)
  have he : a = regulatedPace u g v (target-(x+1)) - v := accepted_change hstep
  have hv := projection_sign (target-(x+1)) hw hd
  dsimp only at hv
  rw [← he] at hv
  have hdiff : law g (target-(x+1),v) = law g state + gainE g * (target-desired) := by
    dsimp only [law,state]
    ring
  rw [hdiff] at hv
  nlinarith only [hv, sq_nonneg (a-w-gainE g*(target-desired))]

/-- Compare an accepted step directly to the *unconstrained* quadratic
optimum. The price separates error in the decentralized target from
violations of the pace and change limits. A rejected step is covered
by the playback accounting instead. -/
theorem receiver_step_limit_le {u : ℝ} {ctrl : Playout ℝ} {guard : ℝ → Bool}
    {x y v target : ℝ} {k first : ℕ}
    (hstep : (playSampleStep u ctrl guard target (some (k,x,v,first)) (k+1)).2 = some y)
    (hg : 0 < ctrl.gain) (hg' : ctrl.gain < 1) (desired : ℝ) :
    let g := ctrl.gain
    let state := (desired-(x+1),v)
    let a := y-(x+1)-v
    let requested := law g (target-(x+1),v)
    cost g state a + Unisono.Model.Regulation.value g (next state a 0) ≤
      Unisono.Model.Regulation.value g state +
        (limitError u g v requested + |gainE g * (target-desired)|)^2 / (1-g) := by
  intro g state a requested
  rw [cost_add_value hg hg']
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hg').le)
  have he : requested - law g state = gainE g * (target-desired) := by
    dsimp only [requested,state,law]
    ring
  have hp : |a - requested| ≤ limitError u g v requested := by
    unfold a
    rw [accepted_change hstep]
    exact projection_error_le ..
  have h := abs_sub_le a requested (law g state)
  rw [he] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (add_le_add hp le_rfl)) 2

/-- Apply to the two conclusions of Readout.offset_action. The nominal
quadratic command, speed and change limits, and the fallback after a gap
all affect the same disagreement term in controlSq. A failed entry earns
no timing charge and is still priced by the service account. -/
theorem receiver_offset {u rate target y offset : ℝ} {ctrl : Playout ℝ} {gate : ℝ → Bool}
    {prev : Option (PlayMemory ℝ)} {k : ℕ} (hr : 0 < rate) (delta : ℝ)
    (step : (playSampleStep u ctrl gate target prev k).2 = some y)
    (price : offset = |delta + (target-y)/rate|) :
    match prev with
    | none => offset = |delta|
    | some (i,x,v,_) =>
      if k = i+1 then
        let e := target-(x+1)
        let a := law ctrl.gain (e,v)
        let ideal := delta + (e-v-a)/rate
        abs (offset - |ideal|) ≤ limitError u ctrl.gain v a / rate
      else
        let lo := x+(1+u)
        let hi := x+((k-i : ℕ):ℝ)*(1+u)
        let lock := max lo (min hi target)
        let retry := resumeFallback ctrl.lagFrames lo hi target
        (gate lock = true ∧ offset = |delta+(target-lock)/rate|) ∨
          (gate lock = false ∧ gate retry = true ∧ offset = |delta+(target-retry)/rate| ∧
            lock-retry ≤ ctrl.lagFrames) := by
  cases prev with
  | none =>
    simp only [playSampleStep] at step
    split_ifs at step
    simp only [Option.some.injEq] at step
    subst y
    simpa only [sub_self,zero_div,add_zero] using price
  | some q =>
    obtain ⟨i,x,v,l⟩ := q
    dsimp only
    split
    next h =>
      subst k
      have hp := projection_error_le u ctrl.gain v (target-(x+1))
      dsimp only at hp
      rw [← accepted_change step] at hp
      rw [price]
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [add_sub_add_left_eq_sub, ← sub_div,abs_div,abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ hr.le
      rw [← abs_neg]
      convert hp using 2
      ring
    next h =>
      have hl := playSampleStep_retry_lag u ctrl target gate i k x (v,l) h
      dsimp only at hl
      rw [step,Option.getD_some] at hl
      simp only [playSampleStep,beq_iff_eq,h,↓reduceIte] at step
      split at step
      next hg =>
        cases step
        exact Or.inl ⟨hg,price⟩
      next hg =>
        split at step
        next ht =>
          cases step
          exact Or.inr ⟨Bool.eq_false_iff.mpr hg,ht,price,(le_max_right ..).trans hl⟩
        · cases step

end Regulation

namespace Gap

/-- Unsettled credit immediately before a slot. This state uses only
the ordered past of the supplied mask, including across handovers. -/
def credit (m d : ℝ) (closed : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | k+1 => (gapAdvance m d (closed k) (credit m d closed k)).2

def settlement (m d : ℝ) (closed : ℕ → Bool) (k : ℕ) : ℝ :=
  (gapAdvance m d (closed k) (credit m d closed k)).1

def orderedCost (m d : ℝ) (closed : ℕ → Bool) (N : ℕ) :=
  ∑ k ∈ range N, settlement m d closed k

variable {m d : ℝ}

private theorem advance_eq (z : Bool) (u : ℝ) :
    gapAdvance m d z u = if z then (m+u,0) else (0,min d (u+m)) := rfl

theorem credit_mem (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (k : ℕ) :
    credit m d a k ∈ Set.Icc 0 d := by
  induction k with
  | zero => exact ⟨le_rfl,hd⟩
  | succ k h =>
    rw [credit,advance_eq]
    split
    · exact ⟨le_rfl,hd⟩
    · exact ⟨le_min hd (add_nonneg h.1 hm),min_le_left ..⟩

/-- At a cut, the interaction between the two sides is the smaller
of the accumulated credit and the premium for entering in play. -/
theorem advance_balance (z : Bool) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 d) (hv : v ∈ Set.Icc 0 d) :
    let a := gapAdvance m d z u
    let b := gapStep m d z v
    a.1 + min a.2 v = b.1 + min u b.2 := by
  have hb : gapStep m d z v = if z then (m,d) else (min m v,max 0 (v-m)) := rfl
  simp only [advance_eq,hb]
  split
  · rw [min_eq_left hv.1,min_eq_left hu.2,add_zero]
  · rw [zero_add,min_assoc,min_eq_right ((min_le_right _ _).trans hv.2)]
    rcases le_total v m with h | h
    · rw [min_eq_right (show v ≤ u+m by linarith only [h,hu.1]),min_eq_right h,
        max_eq_left (sub_nonpos.mpr h),min_eq_right hu.1,add_zero]
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
      rcases le_total u (v-m) with h' | h'
      · rw [min_eq_left (show u+m ≤ v by linarith only [h']),min_eq_left h',add_comm]
      · rw [min_eq_right (show v ≤ u+m by linarith only [h']),min_eq_right h']
        ring

private theorem advance_split (z : Bool) (u : ℝ) {v : ℝ} (hv : v ∈ Set.Icc 0 d) :
    let a := gapAdvance m d z u
    a.1 + min a.2 v = min (m+u) v + if z then closurePrice m u v else 0 := by
  cases z with
  | false =>
    change 0 + min (min d (u+m)) v = min (m+u) v + 0
    rw [zero_add,add_zero,min_assoc,min_eq_right ((min_le_right _ _).trans hv.2),add_comm u]
  | true =>
    change m+u + min 0 v = min (m+u) v + max 0 (m+u-v)
    rw [min_eq_left hv.1,add_zero]
    rcases le_total (m+u) v with h | h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),add_comm v,sub_add_cancel]

/-- Change one mask into another from left to right. Each changed slot
uses the already revised past and the original future. This also prices
simultaneous additions and removals, with opposite signs. -/
theorem orderedCost_change (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (N : ℕ) :
    orderedCost m d a N = optimum m d b N + ∑ k ∈ range N,
      let price := closurePrice m (credit m d a k) (premium m d b N (k+1))
      (if a k then price else 0) - (if b k then price else 0) := by
  let V (k : ℕ) := (scan m d b k (N-k)).1 + min (credit m d a k) (premium m d b N k)
  have h0 : V 0 = optimum m d b N := by
    simp only [V,credit,min_eq_left (premium_mem b N hm hd 0).1,add_zero,Nat.sub_zero,optimum]
  have hn : V N = 0 := by
    simp only [V,premium,tsub_self,scan,min_eq_right (credit_mem hm hd a N).1,add_zero]
  have step : ∀ k ∈ range N, settlement m d a k = -(V (k+1) - V k) +
      (let price := closurePrice m (credit m d a k) (premium m d b N (k+1))
       (if a k then price else 0) - (if b k then price else 0)) := by
    intro k hk
    have h : N-k = N-(k+1)+1 := by have := mem_range.mp hk; omega
    have hv := premium_mem b N hm hd (k+1)
    have e := advance_balance (m := m) (b k) (credit_mem hm hd a k) hv
    have h₁ := advance_split (m := m) (a k) (credit m d a k) hv
    have h₂ := advance_split (m := m) (b k) (credit m d a k) hv
    simp only [V,premium,h,scan,credit,settlement] at e h₁ h₂ ⊢
    linarith only [e,h₁,h₂]
  rw [orderedCost,sum_congr rfl step,sum_add_distrib,sum_neg_distrib,sum_range_sub,h0,hn,
    zero_sub,neg_neg]

/-- No terminal fee for an open run, even at a command change. -/
theorem orderedCost_eq (hm : 0 ≤ m) (hd : 0 ≤ d) (a : ℕ → Bool) (N : ℕ) :
    orderedCost m d a N = optimum m d a N := by
  simpa only [sub_self,sum_const_zero,add_zero] using orderedCost_change hm hd a a N

/-- Finite-feedback cost of the marked closures. All other rejections
stay fixed. The premium uses only the next n slots, even if the scored
prefix extends further. -/
def increments (m d : ℝ) (a mark : ℕ → Bool) (N n : ℕ) : ℝ :=
  ∑ k ∈ range N, if mark k then closurePrice m (credit m d a k)
    (premium m d (withoutDelivery a mark) (min N (k+1+n)) (k+1)) else 0

/-- The error is zero on unmarked slots. On other slots even a large
unseen break price cannot refund more than the immediate charge. -/
def incrementError (m d : ℝ) (a mark : ℕ → Bool) (N n : ℕ) : ℝ :=
  ∑ k ∈ range N, if mark k then min (m + credit m d a k) (max 0 (d - n*m)) else 0

private theorem closure_error (hm : 0 ≤ m) (hd : 0 ≤ d) {u : ℝ} (hu : 0 ≤ u)
    (b : ℕ → Bool) (N k n : ℕ) :
    closurePrice m u (premium m d b (min N (k+n)) k) -
      closurePrice m u (premium m d b N k) ∈ Set.Icc 0 (min (m+u) (max 0 (d - n*m))) := by
  have hv := (premium_mem b N hm hd k).1
  have h := add_nonneg hm hu
  rcases Position.premium_cut hm hd b N k n with he | ⟨hz,hb⟩
  · rw [he,sub_self]
    exact ⟨le_rfl,le_min h (le_max_left ..)⟩
  rw [hz]
  change max 0 (m+u-0) - max 0 (m+u-premium m d b N k) ∈ _
  rw [sub_zero,max_eq_right h]
  exact ⟨sub_nonneg.mpr (max_le h (sub_le_self _ hv)),le_min (sub_le_self _ (le_max_left ..))
    ((sub_le_comm.mp (le_max_right ..)).trans (hb.trans (le_max_right ..)))⟩

/-- Reopening a set of forced slots reduces the binary Bellman cost
by the sum of the marginal prices, up to the displayed refund. At
n*m ≥ d even the last slot of a prefix is priced exactly. -/
theorem increments_bounds (hm : 0 ≤ m) (hd : 0 ≤ d) (a mark : ℕ → Bool)
    (ha : ∀ k, mark k → a k) (N n : ℕ) :
    increments m d a mark N n -
      (optimum m d a N - optimum m d (withoutDelivery a mark) N) ∈
      Set.Icc 0 (incrementError m d a mark N n) := by
  let b := withoutDelivery a mark
  have he := orderedCost_change hm hd a b N
  rw [orderedCost_eq hm hd] at he
  rw [he,add_sub_cancel_left,increments,incrementError,← sum_sub_distrib]
  have step (k : ℕ) :
      let u := credit m d a k
      let price := closurePrice m u (premium m d b N (k+1))
      (if mark k then closurePrice m u (premium m d b (min N (k+1+n)) (k+1)) else 0) -
        ((if a k then price else 0) - (if b k then price else 0)) ∈
      Set.Icc 0 (if mark k then min (m+u) (max 0 (d - n*m)) else 0) := by
    by_cases h : mark k
    · have hb : b k = false := by simp only [b,withoutDelivery,h,Bool.not_true,Bool.and_false]
      simp only [h,ha k h,hb,Bool.false_eq_true,↓reduceIte,sub_zero]
      exact closure_error hm hd (credit_mem hm hd a k).1 b N (k+1) n
    · have hb : b k = a k := by simp only [b,withoutDelivery,Bool.eq_false_iff.mpr h,
        Bool.not_false,Bool.and_true]
      simp only [h,hb,Bool.false_eq_true,↓reduceIte,sub_self,Set.mem_Icc,le_refl,and_self]
  exact ⟨sum_nonneg (fun k _ => (step k).1),sum_le_sum (fun k _ => (step k).2)⟩

private theorem credit_antitone (hm : 0 ≤ m) (hd : 0 ≤ d) {a b : ℕ → Bool}
    (hab : ∀ i, a i → b i) (k : ℕ) : credit m d b k ≤ credit m d a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases h : b k
    · simpa only [credit,advance_eq,h,↓reduceIte] using (credit_mem hm hd a (k+1)).1
    · have h' : ¬ a k := fun x => h (hab k x)
      simp only [credit,advance_eq,h,h']
      exact min_le_min le_rfl (add_le_add ih le_rfl)

/-- Price only closures present in a and absent in b. A closure in
either history exhausts the common credit. Consecutive differences
therefore cost at most one interruption between them. -/
def changeCost (m d : ℝ) (a b : ℕ → Bool) (N : ℕ) :=
  ∑ k ∈ range N, if a k && !b k then settlement m d (fun i => a i || b i) k else 0

theorem orderedCost_le (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (N : ℕ) :
    orderedCost m d a N ≤ orderedCost m d b N + changeCost m d a b N := by
  let z := fun i => a i || b i
  have hb : ∀ i, b i → z i := fun i h => by simp only [z,h,Bool.or_true]
  refine le_trans (b := orderedCost m d z N) ?_ ?_
  · rw [orderedCost_eq hm hd,orderedCost_eq hm hd]
    exact optimum_mono N hm hd fun k h => by simp only [z,h,Bool.true_or]
  unfold orderedCost changeCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h := credit_antitone hm hd hb k
  change settlement m d z k ≤ settlement m d b k +
    if a k && !b k then settlement m d z k else 0
  cases ha : a k <;> cases hb' : b k <;>
    simp only [settlement,advance_eq,z,ha,hb',Bool.not_true,Bool.not_false,Bool.and_true,
      Bool.and_false,Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte,zero_add,
      add_zero,add_le_add_iff_left,le_refl] at h ⊢
  all_goals exact h

/-- Both directions spend disjoint parts of a single play/mute
budget. A new interruption can only be charged on leaving a slot
which was open under both tests. The first slot is free of breaks. -/
theorem changeCost_add_le (hm : 0 ≤ m) (hd : 0 ≤ d) (a b : ℕ → Bool) (N : ℕ) :
    let diff := fun k => a k != b k
    let entry := fun k => previous (fun i => !(a i || b i)) k && diff k
    changeCost m d a b N + changeCost m d b a N ≤
      min (m*N) (m*occurrences N diff + d*occurrences N entry) := by
  intro diff entry
  let z := fun i => a i || b i
  have hz : (fun i => b i || a i) = z := funext fun i => Bool.or_comm ..
  have eq : changeCost m d a b N + changeCost m d b a N =
      ∑ k ∈ range N, if diff k then settlement m d z k else 0 := by
    rw [changeCost,changeCost,hz,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    change (if a k && !b k then settlement m d z k else 0) + _ = _
    dsimp only [diff]
    by_cases ha : a k <;> by_cases hb : b k <;> simp [ha,hb]
  rw [eq]
  refine le_min ?_ ?_
  · refine le_trans (b := orderedCost m d z N) (sum_le_sum fun k _ => ?_) ?_
    · split
      · exact le_rfl
      · rw [settlement,advance_eq]
        split
        · exact add_nonneg hm (credit_mem hm hd z k).1
        · exact le_rfl
    rw [orderedCost_eq hm hd]
    have h := optimum_le z N hm hd (x := fun _ => false) ⟨rfl,fun _ _ _ => rfl⟩
    simpa [paid,charge,mul_comm] using h
  rw [occurrences,occurrences,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hk : credit m d z k ≤ if previous (fun i => !z i) k then d else 0 := by
    cases k with
    | zero => exact le_rfl
    | succ i =>
      rw [previous]
      cases h : z i with
      | true => rw [credit,advance_eq,h]; exact le_rfl
      | false => exact (credit_mem hm hd z _).2
  change (if diff k then settlement m d z k else 0) ≤
    m*(if diff k then 1 else 0) + d*(if previous (fun i => !z i) k && diff k then 1 else 0)
  cases h : diff k with
  | false => simp
  | true =>
    have hclosed : z k := by
      dsimp only [diff] at h
      dsimp only [z]
      cases h₁ : a k <;> cases h₂ : b k <;> simp [h₁,h₂] at h ⊢
    simp only [settlement,advance_eq,hclosed,Bool.and_true,↓reduceIte,mul_one]
    cases hs : previous (fun i => !z i) k <;>
      simp only [hs,Bool.false_eq_true,↓reduceIte,mul_one,mul_zero,add_le_add_iff_left] at hk ⊢
    all_goals exact hk

/-- The delayed price is already below both the cost of muting the
whole prefix and the old charge of one break per entry. -/
theorem increments_le (hm : 0 ≤ m) (hd : 0 ≤ d) (a mark : ℕ → Bool)
    (ha : ∀ k, mark k → a k) (N n : ℕ) :
    increments m d a mark N n ≤ min (m*N) (deliveryUpper m d a mark N) := by
  let b := withoutDelivery a mark
  have hor : (fun k => a k || b k) = a := by
    funext k
    simp only [b,withoutDelivery]
    cases a k <;> rfl
  have hne : (fun k => a k != b k) = mark := by
    funext k
    by_cases h : mark k
    · simp [b,withoutDelivery,h,ha k h]
    · simp [b,withoutDelivery,h]
  have hz : changeCost m d b a N = 0 := by
    refine sum_eq_zero fun k _ => ?_
    simp only [b,withoutDelivery]
    cases a k <;> simp
  have he := changeCost_add_le hm hd a b N
  have hor' (k : ℕ) : (a k || b k) = a k := congrFun hor k
  have hne' (k : ℕ) : (a k != b k) = mark k := congrFun hne k
  simp only [hor',hne',hz,add_zero] at he
  unfold deliveryUpper
  change _ ≤ min (m*N) (m*occurrences N mark + d*(_ - (0 : ℝ)))
  rw [sub_zero]
  refine le_trans ?_ he
  rw [changeCost,hor]
  refine sum_le_sum fun k _ => ?_
  by_cases h : mark k
  · have hb : b k = false := by simp [b,withoutDelivery,h]
    simp only [h,ha k h,hb,Bool.not_false,Bool.and_true,↓reduceIte,settlement,advance_eq]
    exact max_le (add_nonneg hm (credit_mem hm hd a k).1)
      (sub_le_self _ (premium_mem b _ hm hd _).1)
  · simp [b,withoutDelivery,h]

theorem incrementError_le (hm : 0 ≤ m) (hd : 0 ≤ d) (a mark : ℕ → Bool)
    (ha : ∀ k, mark k → a k) (N n : ℕ) :
    incrementError m d a mark N n ≤ min m (max 0 (d - n*m)) * N := by
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg N)]
  refine le_min (le_trans ?_ ((increments_le hm hd a mark ha N 0).trans (min_le_left ..))) ?_
  · unfold incrementError increments
    refine sum_le_sum fun k _ => ?_
    have he : premium m d (withoutDelivery a mark) (min N (k+1+0)) (k+1) = 0 := by
      rw [premium,show min N (k+1+0)-(k+1) = 0 by omega,scan]
    rw [he]
    split
    · exact (min_le_left ..).trans (le_trans (sub_zero _).symm.le (le_max_right ..))
    · exact le_rfl
  · refine le_trans (b := ∑ _ ∈ range N, max 0 (d - n*m)) (sum_le_sum fun k _ => ?_) ?_
    · split
      · exact min_le_right ..
      · exact le_max_left ..
    · simp [mul_comm]

end Gap

section Handover

variable [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (L : ℝ≥0) (n : ℕ)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "S" => unifiedTightSolution dep la c kn

/-- The next continuous step already ends by this handover. Every
endpoint needed to evaluate this part of the six-term score is fixed.
The last step before a gap remains in the continuation account. -/
def settledSmooth (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ)
    (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
  if (w.speaker r).out (k+2) ≤ w.source.handed b ∧ PlaysContinuously (f r) (k+1)
  then smoothRoughness w f r k else 0

omit [DecidableEq H] pop in
private theorem settledSmooth_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ)
    (r : Fin R) (k : ℕ) : settledSmooth w f b r k ≤ smoothRoughness w f r k := by
  unfold settledSmooth
  split
  · exact le_rfl
  · exact zero_le

omit [DecidableEq H] pop in
private theorem output_mono (w : World H R) {x y : Fin R → ℕ → ℝ≥0∞}
    (h : ∀ r k, x r k ≤ y r k) (T : Time) :
    w.accruedOutputs x T ≤ w.accruedOutputs y T := by
  refine mul_le_mul_right (sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · exact h _ _
  · exact le_rfl

/-- A miss is known at k. A break is booked at k but only known at
k+1. Hold back the latter until both endpoints are fixed. -/
def settledService (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) : ℝ≥0∞ :=
  c.missed * w.accruedOutputs (fun r k =>
    if (w.speaker r).out k ≤ w.source.handed b then (missedAt (f r) k : ℝ≥0∞) else 0) T +
  c.discontinuities * w.accruedOutputs (fun r k =>
    if (w.speaker r).out (k+1) ≤ w.source.handed b then (discontinuityAt (f r) k : ℝ≥0∞) else 0) T

omit [DecidableEq H] pop in
private theorem settledService_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) :
    settledService c w f b T ≤ serviceCost c w f T := by
  refine add_le_add (mul_le_mul_right (output_mono w (fun r k => ?_) _) _)
    (mul_le_mul_right (output_mono w (fun r k => ?_) _) _) <;>
    split <;> first | exact le_rfl | exact zero_le

omit [DecidableEq H] pop in
private theorem settledService_mono (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) :
    Monotone fun b => settledService c w f b T := by
  intro b b' hb
  refine add_le_add (mul_le_mul_right (output_mono w (fun r k => ?_) _) _)
    (mul_le_mul_right (output_mono w (fun r k => ?_) _) _)
  all_goals
    split
    · rename_i h
      rw [ite_eq_left (h.trans (w.source.handed_mono hb))]
    · exact zero_le

/-- Time prices accrue at capture, but only a first crossing irrevocably
sets a speaker's latency and tracking. A pair enters once both speakers
have crossed. Further crossings can only add new terms. -/
def frameBill (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time) : ℝ≥0∞ :=
  c.sync * w.accruedFrames (w.syncCost f) T +
    c.latency * w.accruedFrames (w.latencyCost f) T +
    c.tracking * w.accruedFrames (w.trackingCost f) T

omit [DecidableEq H] pop in
private theorem frameBill_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (t T : Time) :
    frameBill c w (observedPlays w f t) T ≤ frameBill c w f T := by
  have h := fun i => frameCosts_le_of_partial w f i (observedPlays w f t)
    (fun r => observed_partial w f t r i)
  exact add_le_add (add_le_add
    (mul_le_mul_right (w.accruedFrames_mono (fun i => (h i).1) T) _)
    (mul_le_mul_right (w.accruedFrames_mono (fun i => (h i).2.1) T) _))
    (mul_le_mul_right (w.accruedFrames_mono (fun i => (h i).2.2) T) _)

omit [DecidableEq H] pop in
private theorem frameBill_mono (w : World H R) (f : Fin R → ℕ → Option ℝ) (T : Time)
    {s t : Time} (hst : s ≤ t) :
    frameBill c w (observedPlays w f s) T ≤ frameBill c w (observedPlays w f t) T := by
  have h : observedPlays w (observedPlays w f t) s = observedPlays w f s := by
    funext r k
    unfold observedPlays
    split
    · rename_i h
      rw [ite_eq_left (h.trans_le hst)]
    · rfl
  exact h ▸ frameBill_le c w (observedPlays w f t) s T

/-- The two comparisons differ only in which settled prices are
withdrawn before reoptimizing. Clip their sum once per path. -/
def settledDebit (timing : Bool) (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  ∫⁻ p, let w := unifiedWorld dep p
        let f := τ.val.plays w la
        let rough := c.roughness * w.accruedOutputs (settledSmooth w f b) n
        let prefixCost := if timing then frameBill c w (observedPlays w f (w.source.handed b)) n +
          rough else rough
        min (cap dep c L) ((prefixCost + (settledService c w f b n - callbackValue dep c n p)) /
          ENNReal.ofReal (n : ℝ)) ∂unifiedMeasure

/-- Reserve the entire prefix's unavoidable callback bill before
charging any excess. The same reserve is used at every handover.
It is computed only by the proof, with no lookahead in the policy. -/
def receiverDebit (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  settledDebit dep la c L n false b τ

omit [DecidableEq H] pop in
private theorem settled_rough_le (w : World H R) (f : Fin R → ℕ → Option ℝ) (b : ℕ) (T : Time) :
    w.accruedOutputs (settledSmooth w f b) T ≤ w.accruedOutputs (w.roughnessCost f) T := by
  refine output_mono w (fun r k => (settledSmooth_le w f b r k).trans ?_) _
  unfold smoothRoughness
  split
  · exact le_rfl
  · exact zero_le

theorem settledDebit_le_price (timing : Bool) (b : ℕ) (τ : Policy dep la c kn) :
    settledDebit dep la c L n timing b τ ≤ price dep la c L n τ.val := by
  refine lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
  let w := unifiedWorld dep p
  let f := τ.val.plays w la
  have h := settled_rough_le w f b n
  change _ ≤ w.accruedCost f c n
  rw [World.accruedCost,add_assoc (_ + _ + _ + _)]
  refine add_le_add ?_ ((tsub_le_self ..).trans (settledService_le c w f b n))
  cases timing
  · exact le_add_left (mul_le_mul_right h _)
  · exact add_le_add (frameBill_le c w f _ _) (mul_le_mul_right h _)

theorem receiverDebit_le_price (b : ℕ) (τ : Policy dep la c kn) :
    receiverDebit dep la c L n b τ ≤ price dep la c L n τ.val :=
  settledDebit_le_price dep la c L n false b τ

theorem settledDebit_mono (timing : Bool) (τ : Policy dep la c kn) :
    Monotone fun b => settledDebit dep la c L n timing b τ := by
  intro b b' hb
  refine lintegral_mono fun p => min_le_min le_rfl (ENNReal.div_le_div_right (add_le_add
    ?_ (tsub_le_tsub_right (settledService_mono c _ _ _ hb) _)) _)
  let w := unifiedWorld dep p
  let f := τ.val.plays w la
  have hr : w.accruedOutputs (settledSmooth w f b) n ≤ w.accruedOutputs (settledSmooth w f b') n := by
    refine output_mono w (fun r k => ?_) _
    unfold settledSmooth
    split
    · rename_i h
      rw [ite_eq_left ⟨h.1.trans ((unifiedWorld dep p).source.handed_mono hb), h.2⟩]
    · exact zero_le
  cases timing
  · exact mul_le_mul_right hr _
  · exact add_le_add (frameBill_mono c w f n (w.source.handed_mono hb)) (mul_le_mul_right hr _)

theorem receiverDebit_mono (τ : Policy dep la c kn) :
    Monotone fun b => receiverDebit dep la c L n b τ :=
  settledDebit_mono dep la c L n false τ

variable [Fintype H]

/-- Although the continuation can change the next speed across a
break, it cannot change any settled charge. -/
theorem settledDebit_eq_of_before (timing : Bool) {b B : ℕ} (hb : b ≤ B) {τ : Policy dep la c kn}
    (hτ : before dep la c hk B τ) :
    settledDebit dep la c L n timing b τ = settledDebit dep la c L n timing b (live dep la c hk) := by
  refine lintegral_congr fun p => ?_
  let w := unifiedWorld dep p
  let x := (S).plays w la
  let y := τ.val.plays w la
  have he : settledSmooth w y b = settledSmooth w x b := by
    funext r k
    unfold settledSmooth
    by_cases ht : (w.speaker r).out (k+2) ≤ w.source.handed b
    · have hs (i) (hi : i ≤ k+2) : y r i = x r i :=
        CodedSolution.plays_eq_of_states (hτ.1 p) r i
          (((w.speaker r).out_strictMono.monotone hi).trans (ht.trans
            ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge)))
      have hc : PlaysContinuously (y r) (k+1) ↔ PlaysContinuously (x r) (k+1) := by
        unfold PlaysContinuously
        rw [hs _ (by omega), hs _ le_rfl]
      simp only [ht, true_and, hc]
      split
      · rename_i hj
        unfold smoothRoughness
        rw [hs k (by omega), hs (k+1) (by omega), hs (k+2) le_rfl,
          w.roughnessCost_eq_of_prefix hs (Nat.lt_succ_self k) hj]
      · rfl
    · simp only [ht,false_and,↓reduceIte]
  have hf : settledService c w y b n = settledService c w x b n := by
    have hs (r : Fin R) (k : ℕ) (ht : (w.speaker r).out k ≤ w.source.handed b)
        (i : ℕ) (hi : i ≤ k) : y r i = x r i :=
      CodedSolution.plays_eq_of_states (hτ.1 p) r i
        (((w.speaker r).out_strictMono.monotone hi).trans (ht.trans
          ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge)))
    unfold settledService
    congr 2 <;> congr 1 <;> funext r k <;> split
    · rename_i ht
      rw [missedAt_congr k (hs r k ht)]
    · rfl
    · rename_i ht
      unfold discontinuityAt PlaysContinuously
      rw [hs r (k+1) ht k k.le_succ, hs r (k+1) ht (k+1) le_rfl]
    · rfl
  have ht : observedPlays w y (w.source.handed b) = observedPlays w x (w.source.handed b) := by
    funext r k
    unfold observedPlays
    split
    · rename_i h
      exact CodedSolution.plays_eq_of_states (hτ.1 p) r k
        (h.le.trans ((w.source.handed_mono hb).trans (handover_facts dep la c hk p B).1.ge))
    · rfl
  dsimp only
  rw [he,hf,ht]
  rfl

theorem receiverDebit_eq_of_before {b B : ℕ} (hb : b ≤ B) {τ : Policy dep la c kn}
    (hτ : before dep la c hk B τ) :
    receiverDebit dep la c L n b τ = receiverDebit dep la c L n b (live dep la c hk) :=
  settledDebit_eq_of_before dep la c L n hk false hb hτ

/-- Remove exactly this interval's new debit before reoptimizing both
continuations. With timing enabled this includes all first crossings
fixed before handover. Future crossings remain in the continuation. -/
def remainingPrice (timing : Bool) (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  price dep la c L n τ.val -
    (settledDebit dep la c L n timing (b+1) τ - settledDebit dep la c L n timing b τ)

def remainingBetween (timing : Bool) (b : ℕ) : ℝ≥0∞ :=
  (⨅ τ, ⨅ _ : before dep la c hk (b+1) τ, remainingPrice dep la c L n timing b τ) -
  (⨅ τ, ⨅ _ : afterAction dep la c hk b (live dep la c hk) τ, remainingPrice dep la c L n timing b τ)

section Settlement
variable (timing : Bool)
local notation "D" => fun j => settledDebit dep la c L n timing j (live dep la c hk)

/-- Re-optimizing may change the minimizing policy. This inequality
does not assume the existence of a minimizer or splice on hidden data. -/
theorem betweenLoss_le_settled (b : ℕ) :
    betweenLoss dep la c L n hk b ≤ remainingBetween dep la c L n hk timing b + ((D) (b+1) - (D) b) := by
  let next := ⨅ τ, ⨅ _ : before dep la c hk (b+1) τ, remainingPrice dep la c L n timing b τ
  let now := ⨅ τ, ⨅ _ : afterAction dep la c hk b (live dep la c hk) τ, remainingPrice dep la c L n timing b τ
  have hv : value dep la c L n hk (b+1) ≤ next + ((D) (b+1) - (D) b) := by
    unfold next
    simp only [ENNReal.iInf_add]
    refine le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le h ?_)
    unfold remainingPrice
    rw [← settledDebit_eq_of_before dep la c L n hk timing le_rfl h,
      ← settledDebit_eq_of_before dep la c L n hk timing (Nat.le_succ b) h]
    exact (tsub_add_cancel_of_le ((tsub_le_self ..).trans
      (settledDebit_le_price dep la c L n timing _ τ))).ge
  have hq : now ≤ chosenValue dep la c L n hk b :=
    le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h (tsub_le_self ..))
  refine tsub_le_iff_right.mpr (hv.trans ?_)
  rw [add_right_comm]
  exact add_le_add (tsub_le_iff_right.mp (tsub_le_tsub_left hq next)) le_rfl

/-- Only the continuation comparisons remaining after the receiver
charge has been removed. The initial and sender terms are unchanged. -/
def remainingDecisions : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderLoss dep la c L n hk b + remainingBetween dep la c L n hk timing b)

/-- Each handover removes only the positive difference made by
settling the receiver's debit. The continuation is reoptimized for both
prices. This cannot charge a saving at one handover against a loss at
another. -/
def settledBetween (B : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ range B, (betweenLoss dep la c L n hk j -
    remainingBetween dep la c L n hk timing j)

theorem settledBetween_le (B : ℕ) :
    settledBetween dep la c L n hk timing B ≤ (D) B := by
  induction B with
  | zero => simp [settledBetween]
  | succ B ih =>
    rw [settledBetween, sum_range_succ]
    have h := tsub_le_iff_left.mpr (betweenLoss_le_settled dep la c L n hk timing B)
    exact (add_le_add ih h).trans_eq (add_tsub_cancel_of_le
      (settledDebit_mono dep la c L n timing (live dep la c hk) B.le_succ))

/-- Keep the part withdrawn from the original Bellman comparison
visible before applying the single prefix bound. -/
theorem decisionLosses_le_remaining :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      remainingDecisions dep la c L n hk timing +
        settledBetween dep la c L n hk timing (handoversThrough (AlgConfig.ofDeployment dep) n) := by
  unfold decisionLosses remainingDecisions settledBetween
  rw [add_assoc, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (le_add_tsub ..)

/-- The increments telescope to at most one prefix charge for the
whole sequence of handovers. -/
theorem decisionLosses_le_settled :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      remainingDecisions dep la c L n hk timing + (D) (handoversThrough (AlgConfig.ofDeployment dep) n) :=
  (decisionLosses_le_remaining dep la c L n hk timing).trans
    (add_le_add le_rfl (settledBetween_le dep la c L n hk timing _))

end Settlement

/-- Remove only this interval's new receiver charge from each
candidate's own price. Both continuation searches optimize the new price.
The callback reserve, clipping, speeds across gaps, clock alignment,
tracking, latency and the effect on future decisions remain in the comparison. -/
def residualPrice (b : ℕ) (τ : Policy dep la c kn) : ℝ≥0∞ :=
  remainingPrice dep la c L n false b τ

def residualBetween (b : ℕ) : ℝ≥0∞ :=
  remainingBetween dep la c L n hk false b

local notation "D" => fun j => receiverDebit dep la c L n j (live dep la c hk)

/-- Re-optimizing may change the minimizing policy. This inequality
does not assume the existence of a minimizer or splice on hidden data. -/
theorem betweenLoss_le_receiver (b : ℕ) :
    betweenLoss dep la c L n hk b ≤ residualBetween dep la c L n hk b + ((D) (b+1) - (D) b) :=
  betweenLoss_le_settled dep la c L n hk false b

/-- Only the continuation comparisons remaining after the receiver
charge has been removed. The initial and sender terms are unchanged. -/
def residualDecisions : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderLoss dep la c L n hk b + residualBetween dep la c L n hk b)

/-- The increments telescope to at most one prefix charge for the
whole sequence of handovers. -/
theorem decisionLosses_le_receiver :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      residualDecisions dep la c L n hk + (D) (handoversThrough (AlgConfig.ofDeployment dep) n) :=
  decisionLosses_le_settled dep la c L n hk false

/-- Charge the whole prefix once. The service rate is the expectation of
the actual play/mute excess, including skips. Its split into opportunity
loss and short runs is pathwise. A small analytic bound on the former
is still needed. -/
theorem receiverDebit_limsup_le (B : ℕ → ℕ) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn) := by
  let a (p : UnifiedSpace H R) (T : Time) :=
    let w := unifiedWorld dep p
    w.accruedOutputs (smoothRoughness w ((S).plays w la)) T
  let e := serviceExcess dep la c (kn := kn)
  have h := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => (c.roughness : ℝ≥0∞) * a p t + e t p) tendsto_natCast_atTop_atTop
    (obs := fun j p => let w := unifiedWorld dep p
                       let f := (S).plays w la
                       min (cap dep c L) ((c.roughness * w.accruedOutputs
                         (settledSmooth w f (B j)) j +
                         (settledService c w f (B j) j - callbackValue dep c j p)) /
                           ENNReal.ofReal (j : ℝ)))
    (e := fun _ => 0) (Eventually.of_forall fun p j => by
      rw [add_zero]
      exact (min_le_right ..).trans (ENNReal.div_le_div_right (add_le_add
        (mul_le_mul_right (output_mono _ (settledSmooth_le _ _ _) _) _)
        (tsub_le_tsub_right (settledService_le c _ _ _ _) _)) _))
  have he (T : Time) : Measurable (e T) := serviceExcess_measurable dep la c T
  simp only [limsup_const,add_zero,lintegral_add_right _ (he _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] at h
  exact h.trans ((longRun_add_le _ _).trans (add_le_add
    ((longRun_const_mul_le ENNReal.coe_ne_top _).trans
      (mul_le_mul_right (unifiedTightSolution_longRun_smooth_le dep la c hk) _)) le_rfl))

/-- A clip on the joint debit cannot cost more than the original
clipped output debit plus the timing price. No independence is used. -/
private theorem settledDebit_joint (B : ℕ → ℕ) {budget : ℝ≥0∞}
    (hx : TimingBound dep la c kn budget) :
    limsup (fun j => settledDebit dep la c L j true (B j) (live dep la c hk)) atTop ≤
      budget + limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop := by
  obtain ⟨f, hm, hf, hr⟩ := hx
  let rate (j : ℕ) (p : UnifiedSpace H R) := f j p / ENNReal.ofReal (j : ℝ)
  have he := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => f t p) tendsto_natCast_atTop_atTop (obs := rate) (e := fun _ => 0)
    (Eventually.of_forall fun _ _ => le_add_right le_rfl)
  simp only [limsup_const, add_zero] at he
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans
    (add_le_add (he.trans hr) le_rfl))
  refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
  change settledDebit dep la c L j true (B j) _ ≤
    (∫⁻ p, rate j p ∂unifiedMeasure) + settledDebit dep la c L j false (B j) _
  unfold settledDebit
  rw [← lintegral_add_left (show Measurable (rate j) from (hm j).div_const _)]
  refine lintegral_mono fun p => ?_
  let w := unifiedWorld dep p
  let x := (S).plays w la
  have hb : frameBill c w (observedPlays w x (w.source.handed (B j))) j ≤ f j p :=
    (frameBill_le c w x _ _).trans (hf p j)
  simp only [rate, Bool.false_eq_true, ↓reduceIte]
  rw [add_assoc, ENNReal.add_div, ← min_add_add_left]
  exact le_min ((min_le_left ..).trans (le_add_left le_rfl)) ((min_le_right ..).trans
    (add_le_add (ENNReal.div_le_div_right hb _) le_rfl))

private theorem settledDebit_of_timing (B : ℕ → ℕ) {budget : ℝ≥0∞}
    (hx : TimingBound dep la c kn budget) :
    limsup (fun j => settledDebit dep la c L j true (B j) (live dep la c hk)) atTop ≤
      budget +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          serviceExcessRate dep la c (kn := kn)) :=
  (settledDebit_joint dep la c L hk B hx).trans
    (add_le_add le_rfl (receiverDebit_limsup_le dep la c L hk B))

theorem settledDebit_limsup_le (B : ℕ → ℕ) (hR : 0 < R) (pairs : ℕ) :
    limsup (fun j => settledDebit dep la c L j true (B j) (live dep la c hk)) atTop ≤
      probeTimingRate dep la c kn pairs +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          serviceExcessRate dep la c (kn := kn)) :=
  settledDebit_of_timing dep la c L hk B (probeTiming_bounds dep la c hk pairs hR)

/-- Remove the actual settled part of all three frame costs together
with smooth roughness and excess service. The continuation can still
change future crossings, the next speed across a gap, and the callback
reserve. The cost of those choices remains in the reoptimized residual. -/
theorem excess_of_settled_rates {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    {timing service : ℝ≥0∞} (ht : TimingBound dep la c kn timing)
    (hs : serviceExcessRate dep la c (kn := kn) ≤ service) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (timing +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          service))) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_settled dep la c l j hk true)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    ((settledDebit_of_timing dep la c l hk _ ht).trans
      (add_le_add le_rfl (add_le_add le_rfl hs))))

theorem excess_le_settled_prediction {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (depth : Fin R → ℕ) (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (probeTimingRate dep la c kn pairs +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          Starts.forecastBudget dep la c hk a depth))) atTop :=
  excess_of_settled_rates dep la c hk hτ (probeTiming_bounds dep la c hk pairs hR)
    (Starts.service_prediction_bounds dep la c hk hR ha depth).2

/-- Price settled crossings at their first covering receiver estimates.
The increments in betweenLoss telescope once per prefix. The remaining
decisions retain sender actions and the reoptimized continuation. -/
theorem excess_le_settled_readout {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          Reserved.rate dep la c hk))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (Reserved.serviceExcessRate_le dep la c hk)

section Callback

local notation "prices" => EvalWeights.ofWeights c
local notation "basePrice" => max (c.missed : ℝ) (stepPrice dep.rate kn.speedBound prices)
local notation "excessPrice" => max (0 : ℝ) ((c.discontinuities : ℝ) - basePrice)
local notation "refreshPrice" => refreshSlot (AlgConfig.ofDeployment dep) kn.speedBound prices
local notation "vmax" => dep.rate * Real.exp maxClockLogRate
local notation "callbackDebit" => (ENNReal.ofReal vmax *
  (ENNReal.ofReal refreshPrice + (c.missed : ℝ≥0∞)))

/-- Pay the output comparison once for all handovers. The last summand
may retain the actual receiver events until after integration. -/
private theorem receiverDebit_outputs (B : ℕ → ℕ) (startup : Weights) (fixed slot : ℝ)
    (events : Time → UnifiedSpace H R → ℝ≥0∞)
    (hpay : ∀ (p : UnifiedSpace H R) (T : Time),
      (∀ i, (unifiedWorld dep p).source.capture i < T → i < sampleBudget dep T) →
      let w := unifiedWorld dep p
      let f := (S).plays w la
      c.roughness * w.accruedOutputs (billedRoughness false w f) T +
        c.missed * w.accruedOutputs (fun i k => (missedAt (f i) k : ℝ≥0∞)) T +
        c.discontinuities * w.accruedOutputs (fun i k => (discontinuityAt (f i) k : ℝ≥0∞)) T ≤
      preCaptureCost dep startup p +
        (ENNReal.ofReal fixed + ENNReal.ofReal slot * sampleBudget dep T) +
        (R : ℝ≥0∞)⁻¹ * ∑ j, (c.missed : ℝ≥0∞) * (neverPlayed (f j) (sampleBudget dep T) : ℝ≥0∞) +
        events T p) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      ENNReal.ofReal vmax * (ENNReal.ofReal slot + (c.missed : ℝ≥0∞)) +
        longRun (fun t => ∫⁻ q, events t q ∂unifiedMeasure) := by
  let unitPrice := ENNReal.ofReal slot + (c.missed : ℝ≥0∞)
  let base (p : UnifiedSpace H R) (t : Time) :=
    (preCaptureCost dep startup p + ENNReal.ofReal fixed) + unitPrice * sampleBudget dep t
  have h := limsup_lintegral_le_longRun_lintegral (P := unifiedMeasure)
    (fun p t => base p t + events t p) tendsto_natCast_atTop_atTop
    (obs := fun j p => let w := unifiedWorld dep p
                       let f := (S).plays w la
                       min (cap dep c L) ((c.roughness * w.accruedOutputs
                         (settledSmooth w f (B j)) j +
                         (settledService c w f (B j) j - callbackValue dep c j p)) /
                           ENNReal.ofReal (j : ℝ)))
    (e := fun _ => 0) (Eventually.of_forall fun p j => by
      rw [add_zero]
      refine (min_le_right ..).trans (ENNReal.div_le_div_right ?_ _)
      let w := unifiedWorld dep p
      let f := (S).plays w la
      refine le_trans (add_le_add (mul_le_mul_right (settled_rough_le w f (B j) j) _)
        ((tsub_le_self ..).trans (settledService_le c w f (B j) j))) ?_
      rw [serviceCost, ← add_assoc]
      refine (hpay p j (fun _ hi => Nat.cast_lt.mp
        ((unifiedWorld_capture_lt_bound dep p hi).trans_le (Nat.le_ceil _)))).trans ?_
      refine add_le_add ?_ le_rfl
      have hs := sum_le_sum (s := univ) (fun r _ => mul_le_mul_right
        (Nat.cast_le (α := ℝ≥0∞) |>.mpr (neverPlayed_le (f r) (sampleBudget dep j))) (c.missed : ℝ≥0∞))
      refine (add_le_add le_rfl (mul_le_mul_right hs _)).trans ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc (R : ℝ≥0∞)⁻¹]
      refine (add_le_add le_rfl (mul_le_mul_left (ENNReal.inv_mul_le_one _) _)).trans_eq ?_
      dsimp only [base,unitPrice]
      rw [one_mul,add_mul]
      ac_rfl)
  have hm (t : Time) : Measurable (fun p => base p t) :=
    ((measurable_preCaptureCost dep _).add measurable_const).add measurable_const
  simp only [limsup_const,add_zero,lintegral_add_left (hm _)] at h
  refine h.trans ((longRun_add_le _ _).trans (add_le_add ?_ le_rfl))
  simp only [base,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  exact budget_rate dep (ENNReal.add_ne_top.mpr ⟨preCaptureMean_ne_top dep _,ENNReal.ofReal_ne_top⟩)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.coe_ne_top⟩)

/-- Charge each callback separately and the partial callback once. -/
theorem receiverDebit_limsup_refresh_le (B : ℕ → ℕ) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      callbackDebit := by
  have h := receiverDebit_outputs dep la c L hk B (refreshStartup dep c kn.speedBound)
    (2*excessPrice) refreshPrice (fun _ _ => 0) (fun p T hn => by
      simpa only [add_zero, ENNReal.ofReal_coe_nnreal] using
        refresh_outputs_le dep la c hk p T hn (q := 0) le_rfl)
  simpa [longRun] using h

variable (kn) in
/-- The same output rate used by the full timing comparison, plus a
source-skip allowance. Take the smaller of both callback comparisons. -/
def receiverRunDebit (reserve : Fin R → ℝ) : ℝ≥0∞ :=
  min callbackDebit (ENNReal.ofReal
    (startOutputRate (AlgConfig.ofDeployment dep) kn.speedBound prices reserve) +
    ENNReal.ofReal (playbackRateCap (c.missed : ℝ) dep.rate))

/-- Sum the actual receiver increments removed from `betweenLoss`.
The endpoint term for the command run and the startup cost both vanish. -/
theorem receiverDebit_limsup_starts_le (B : ℕ → ℕ) (hR : 0 < R) {reserve : Fin R → ℝ}
    (hp : ∀ i, reserve i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    limsup (fun j => receiverDebit dep la c L j (B j) (live dep la c hk)) atTop ≤
      receiverRunDebit dep c kn reserve := by
  refine le_min (receiverDebit_limsup_refresh_le dep la c L hk B) ?_
  have h := receiverDebit_outputs dep la c L hk B {c with missed := (basePrice).toNNReal}
    0 basePrice (fun t p => ENNReal.ofReal excessPrice * Callback.interruptionCount dep la c kn t p)
    (fun p T hn => by
      simpa only [add_zero, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero, zero_add,
        Callback.interruptionCount] using start_outputs_le dep la c hk p T hn (q := 0) le_rfl)
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hd := (longRun_const_mul_le (a := ENNReal.ofReal excessPrice) ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_right (Callback.interruption_rate dep la c hk hp hR) _)
  refine (h.trans (add_le_add le_rfl hd)).trans_eq ?_
  have hv := (mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)).le
  have hb : 0 ≤ basePrice := c.missed.coe_nonneg.trans (le_max_left ..)
  have hx : 0 ≤ excessPrice := le_max_left ..
  have hs := Callback.meanInterruptions_nonneg dep c hp
  change _ = ENNReal.ofReal (dep.rate * Real.exp maxClockLogRateK * basePrice +
      excessPrice * Callback.meanInterruptions dep c reserve) +
    ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRateK)
  rw [maxClockLogRateK_eq, mul_assoc (c.missed : ℝ), mul_comm (c.missed : ℝ),
    ENNReal.ofReal_add (mul_nonneg hv hb) (mul_nonneg hx hs),
    ENNReal.ofReal_mul hv, ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hv,
    ENNReal.ofReal_coe_nnreal, mul_add, add_right_comm]

/-- Joint price of the settled part of betweenLoss. Both estimates of
timing include the actual first covering steps. Both service accounts
include restarts, interruptions and the change of speed. -/
def settledRate (pairs : ℕ) (reserve : Fin R → ℝ) : ℝ≥0∞ :=
  min (probeTimingRate dep la c kn pairs) (Readout.timingRate dep la c hk) +
    min (receiverRunDebit dep c kn reserve)
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))

/-- The analytic fallback contains no unestimated trajectory moments.
It is a coarse finiteness bound. -/
theorem settledRate_le (pairs : ℕ) (reserve : Fin R → ℝ) :
    settledRate dep la c hk pairs reserve ≤
      admittedTimingRate dep la c kn pairs + receiverRunDebit dep c kn reserve :=
  add_le_add ((min_le_left ..).trans (probeTimingRate_le dep la c kn pairs)) (min_le_left ..)

/-- Unconditional uniform rate for the actual reductions in betweenLoss.
The prefix may contain arbitrarily many handovers. We pay for each
newly settled receiver cost at most once. -/
theorem settledBetween_rate (B : ℕ → ℕ) (hR : 0 < R) {reserve : Fin R → ℝ}
    (hp : ∀ i, reserve i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (pairs : ℕ) :
    limsup (fun j => settledBetween dep la c L j hk true (B j)) atTop ≤
      settledRate dep la c hk pairs reserve := by
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    settledBetween_le dep la c L j hk true (B j))).trans ?_
  have hx : TimingBound dep la c kn
      (min (probeTimingRate dep la c kn pairs) (Readout.timingRate dep la c hk)) := by
    rcases min_choice (probeTimingRate dep la c kn pairs) (Readout.timingRate dep la c hk) with h | h
    · rw [h]
      exact probeTiming_bounds dep la c hk pairs hR
    · rw [h]
      exact Readout.timing_bounds dep la c hk hR
  exact (settledDebit_joint dep la c L hk B hx).trans (add_le_add le_rfl
    (le_min (receiverDebit_limsup_starts_le dep la c L hk B hR hp)
      (receiverDebit_limsup_le dep la c L hk B)))

/-- Apply the same rate before removing the clipping level. Future
observations and actions still belong to remainingDecisions. -/
theorem excess_le_settledRate {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) {reserve : Fin R → ℝ}
    (hp : ∀ i, reserve i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      settledRate dep la c hk pairs reserve) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_remaining dep la c l j hk true)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (settledBetween_rate dep la c l hk _ hR hp pairs))


private theorem excess_le_receiver_limit {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (limit : ℝ≥0∞)
    (h : ∀ l (B : ℕ → ℕ), limsup (fun j => receiverDebit dep la c l j (B j) (live dep la c hk)) atTop ≤ limit) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn)) limit) atTop := by
  refine (excess_le_decisions dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => ?_))
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    decisionLosses_le_receiver dep la c l j hk)).trans ?_
  exact (limsup_add_le_of_nat _ _).trans (add_le_add le_rfl
    (le_min (receiverDebit_limsup_le dep la c l hk _) (h l _)))

/-- A finite price for the receiver component of the policy comparison.
The optimization over residual decisions is still present. -/
theorem excess_le_receiver_refresh {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn)) callbackDebit) atTop :=
  excess_le_receiver_limit dep la c hk hτ _ (fun l => receiverDebit_limsup_refresh_le dep la c l hk)

/-- Replace the receiver's actual mute, skip and break counts by tests
at callback boundaries. Subtract forced device losses on the same
trajectory. Later decisions still have to be optimized. -/
theorem excess_le_receiver_callbacks {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Callback.excessRate dep la c hk) callbackDebit) atTop := by
  exact (excess_le_receiver_refresh dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (min_le_min
      (add_le_add le_rfl (Callback.serviceExcessRate_le dep la c hk)) le_rfl)))

/-- Replace the late first command by a physical rate in the receiver
term of the comparison. The remaining decisions, command forecast,
coverage and internal interruption events still need bounds. -/
theorem excess_le_receiver_devices {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) {reserve : Fin R → ℝ}
    (hp : ∀ i, reserve i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      min (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        (Callback.remainingExcess dep la c hk + Callback.latePrice dep c reserve))
        (receiverRunDebit dep c kn reserve))
      atTop := by
  have h := excess_le_receiver_limit dep la c hk hτ (receiverRunDebit dep c kn reserve)
    (fun l B => receiverDebit_limsup_starts_le dep la c l hk B hR hp)
  exact h.trans (liminf_le_liminf (Eventually.of_forall fun _ => add_le_add le_rfl
    (min_le_min (add_le_add le_rfl ((Callback.serviceExcessRate_le dep la c hk).trans
      (Callback.excessRate_le_device dep la c hk hp))) le_rfl)))

end Callback

/-- An unconditional comparison with every admissible network policy.
The missed and interruption term deducts the common callback value
before integration. The residual optimizations remain open. -/
theorem excess_le_receiver {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))) atTop := by
  exact (excess_le_receiver_refresh dep la c hk hτ).trans
    (liminf_le_liminf (Eventually.of_forall fun _ => add_le_add le_rfl (min_le_left ..)))

/-- Use the sender's reserved rows for the service component of
betweenLoss. Common disruptions stay inside the prior integral. The
price of ignoring further recoveries within the mask is bounded
by Reserved.rate_le. Timing and continuation remain in residualDecisions. -/
theorem excess_le_receiver_reserved {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Reserved.rate dep la c hk)) atTop :=
  (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add le_rfl
      (Reserved.serviceExcessRate_le dep la c hk))))

/-- Replace the receiver's service term by the irreducible price of
hidden outcomes, the issued command's errors under the receiver
posterior, and source skips. The remaining decisions still cover
changes in timing and in the continuation after a different action. -/
theorem excess_le_receiver_decisions {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Decision.rate dep la c hk)) atTop := by
  rw [← Decision.serviceExcessRate_eq dep la c hk]
  exact excess_le_receiver dep la c hk hτ

/-- Price the issued-play branch using the better of the device law
and the receiver's buffer. The remaining rate still charges unissued
plays and source skips. -/
theorem excess_le_receiver_starts {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        (Starts.remainingRate dep la c hk + min (ENNReal.ofReal (Starts.meanLimit dep c a n))
          (servicePriceRate dep (Position.startWidth dep la c hk))))) atTop := by
  have he := le_min (Starts.service_bounds dep la c hk hR ha n).2
    (Starts.service_le_runs dep la c hk)
  rw [min_add_add_left] at he
  exact (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add le_rfl he)))

/-- The service part removed from betweenLoss is now priced using
only the command predictor and analytic allowances. No posterior,
device outcomes or realized skip counts enter this service budget.
The continuation and the predictor's mean price remain open. -/
theorem excess_le_receiver_prediction {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Starts.forecastBudget dep la c hk a n)) atTop :=
  (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add le_rfl
      (Starts.service_prediction_bounds dep la c hk hR ha n).2)))

/-- Retain a single residual continuation loss per handover. Replace
only its companion sender decision with the paired price estimate. -/
def forecastResidual
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (senderCharge dep la c L n hk b (f b) + residualBetween dep la c L n hk b)

theorem residual_le_forecastResidual
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    residualDecisions dep la c L n hk ≤ forecastResidual dep la c L n hk f :=
  add_le_add le_rfl (sum_le_sum fun b _ => add_le_add
    (senderLoss_le_charge dep la c L n hk b (f b)) le_rfl)

/-- The approximation budget is in units of cost per second. If each
of the B normalized comparisons consumes at most ε/B, the total extra
charge is at most ε at *every* horizon. This is an accuracy requirement
on a predictor, not a claim about the current delivery forecast. -/
theorem forecastResidual_le
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {ε : ℝ≥0∞} (hf : let B := handoversThrough (AlgConfig.ofDeployment dep) n
      ∀ j < B, pricedWithin dep la c L n hk j (f j) (ε / B)) :
    forecastResidual dep la c L n hk f ≤ residualDecisions dep la c L n hk + ε := by
  let B := handoversThrough (AlgConfig.ofDeployment dep) n
  have h : (∑ _ ∈ range B, ε / (B : ℝ≥0∞)) ≤ ε := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm,div_eq_mul_inv,mul_assoc]
    exact (mul_le_mul_right (ENNReal.inv_mul_le_one _) _).trans_eq (mul_one _)
  unfold forecastResidual residualDecisions
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (add_le_add le_rfl h))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [add_right_comm]
  exact add_le_add (senderCharge_le_loss dep la c L n hk j _ (hf j (mem_range.mp hj))) le_rfl

/-- Full-prior bound for the implemented policy with arbitrary observable
forecasts, including readouts of the sender's retained state. Continuous
roughness has an analytic bound. Service excess is still an expectation. -/
theorem excess_le_receiver_forecasts {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (f : ℝ≥0 → ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => forecastResidual dep la c l j hk (f l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        serviceExcessRate dep la c (kn := kn))) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_ le_rfl))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le_forecastResidual dep la c l j hk (f l j))

/-! ## Predicting the actual price of lost output opportunities -/

variable (T : Time) (r : Fin R) (k b : ℕ)

/-- An estimation target for the retained sender state at handover b.
The conditional expectation is a benchmark, not a computable filter. -/
def slotPosterior : Prediction dep la c hk b where
  readout := unifiedMeasure[slotLoss dep la c (kn := kn) T r k | memory dep la c hk b]
  observable := (show StronglyMeasurable[memory dep la c hk b] _ from
    stronglyMeasurable_condExp).mono (memory_le dep la c hk b)
  square := (slotLoss_memLp dep la c (kn := kn) T r k).condExp (by norm_num)

theorem slotReadout_mse (f : Prediction dep la c hk b)
    (hf : StronglyMeasurable[memory dep la c hk b] f.readout) :
    let x := slotLoss dep la c (kn := kn) T r k
    let h := unifiedMeasure[x | information dep la c hk b]
    let z := (slotPosterior dep la c hk T r k b).readout
    mse x f.readout = mse x h + mse h z + mse z f.readout := by
  intro x h z
  have he := readout_mse dep la c hk b (slotLoss_memLp dep la c (kn := kn) T r k) f hf
  change mse x f.readout - mse x h = mse h z + mse z f.readout at he
  linarith only [he]

/-- A fixed output slot can contribute at most a miss and a break, and
nothing when it is outside the horizon. Cap even a poor predictor by
that unconditional allowance so a constant forecast on an infinite
tail of unscored slots cannot produce infinite error. -/
def slotAllowance : ℝ≥0∞ :=
  ∫⁻ p, if ((unifiedWorld dep p).speaker r).out k < T then
    (c.missed : ℝ≥0∞) + c.discontinuities else 0 ∂unifiedMeasure

def slotEstimate (f : Prediction dep la c hk b) : ℝ≥0∞ :=
  min (slotAllowance dep c T r k) (ENNReal.ofReal
    ((∫ p, f.readout p ∂unifiedMeasure) +
      Real.sqrt (mse (slotPosterior dep la c hk T r k b).readout f.readout)))

private theorem slotPosterior_mean :
    (∫ p, (slotPosterior dep la c hk T r k b).readout p ∂unifiedMeasure) =
      ∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure :=
  integral_condExp ((memory_le dep la c hk b).trans (information_le dep la c hk b))

theorem slotEstimate_ge (f : Prediction dep la c hk b) :
    ENNReal.ofReal (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) ≤
      slotEstimate dep la c hk T r k b f := by
  refine le_min ?_ ?_
  · rw [ofReal_integral_eq_lintegral_ofReal
      ((slotLoss_memLp dep la c (kn := kn) T r k).integrable (by norm_num))
      (Eventually.of_forall fun p => (slotLoss_mem dep la c (kn := kn) T r k p).1)]
    refine lintegral_mono fun p => ?_
    split
    · have h := (slotLoss_mem dep la c (kn := kn) T r k p).2
      simpa only [ENNReal.ofReal_add c.missed.coe_nonneg c.discontinuities.coe_nonneg,
        ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h
    · rename_i h
      have hn : speakerSampleCount dep p r T ≤ k :=
        Nat.find_min' (exists_out_ge dep p r T) (le_of_not_gt h)
      simp only [slotLoss,ite_eq_right (not_lt.mpr hn),ENNReal.ofReal_zero,le_refl]
  · apply ENNReal.ofReal_le_ofReal
    have h := (abs_le.mp (prediction_mean_error dep la c hk b _ f
      (slotPosterior dep la c hk T r k b) (slotPosterior_mean dep la c hk T r k b))).2
    exact sub_le_iff_le_add'.mp h

theorem slotEstimate_posterior :
    slotEstimate dep la c hk T r k b (slotPosterior dep la c hk T r k b) =
      ENNReal.ofReal (∫ p, slotLoss dep la c (kn := kn) T r k p ∂unifiedMeasure) := by
  refine le_antisymm ((min_le_right ..).trans ?_) (slotEstimate_ge dep la c hk T r k b _)
  simp [mse,slotPosterior_mean]

/-- The index of the information used to predict each slot is chosen
in advance. The assessment includes unplayed slots and the whole prior.
Restart skips stay at their own price. -/
def estimatedServiceRate (handover : Fin R → ℕ → ℕ)
    (f : Time → (i : Fin R) → (j : ℕ) → Prediction dep la c hk (handover i j)) : ℝ≥0∞ :=
  longRun fun t =>
    (R : ℝ≥0∞)⁻¹ * (∑ i, ∑' j, slotEstimate dep la c hk t i j (handover i j) (f t i j)) +
    ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure

theorem serviceExcessRate_le_estimate (handover : Fin R → ℕ → ℕ)
    (f : Time → (i : Fin R) → (j : ℕ) → Prediction dep la c hk (handover i j)) :
    serviceExcessRate dep la c (kn := kn) ≤ estimatedServiceRate dep la c hk handover f := by
  rw [serviceExcessRate_eq dep la c hk]
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [receiverLossPrefix_integral]
  exact add_le_add (mul_le_mul_right (sum_le_sum fun i _ =>
    tsum_le_tsum fun j => slotEstimate_ge dep la c hk t i j _ _) _) le_rfl

theorem estimatedServiceRate_posterior (handover : Fin R → ℕ → ℕ) :
    estimatedServiceRate dep la c hk handover
      (fun t i j => slotPosterior dep la c hk t i j (handover i j)) =
    serviceExcessRate dep la c (kn := kn) := by
  rw [serviceExcessRate_eq dep la c hk]
  simp only [estimatedServiceRate,slotEstimate_posterior,receiverLossPrefix_integral]

/-- Only the delivery test is exchanged. Keep late callbacks, stale
clocks, failed admission, timing, buffer and restart rejections in
their original slots. The grid receipt test may require a later
arrival. It is a price of a recorded action, never an observation. -/
def gridClosed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  (receiverClosed dep la c hk p r k && !missingWindow dep la c hk p r k) ||
    !(outputService dep la c hk p r k).grid

/-- For a remote speaker the differences are precisely early requests
and the slack that would turn a grid miss into an actual play. A
timing rejection cannot collect that slack. -/
theorem gridClosed_remote (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (hr : dep.host r ≠ dep.sender) :
    let a := receiverClosed dep la c hk p r k
    let b := gridClosed dep la c hk p r k
    let s := outputService dep la c hk p r k
    (a && !b).toNat = s.early ∧ (b && !a).toNat = (if a then 0 else s.slack) := by
  have h : missingWindow dep la c hk p r k → receiverClosed dep la c hk p r k := by
    intro h
    rw [receiverClosed,(missingWindow_iff dep la c hk p r k).mp h]
    rfl
  simp only [gridClosed,missingWindow,ite_eq_right hr] at h ⊢
  generalize outputService dep la c hk p r k = s at *
  generalize receiverClosed dep la c hk p r k = a at *
  rcases s with ⟨g,t,i⟩
  cases a <;> cases g <;> cases t <;> first | exact ⟨rfl,rfl⟩ | exact absurd (h rfl) Bool.false_ne_true

/-- Check the same grid-priced requests by the earliest callback
permitted by the hardware contract and the physical clock envelope. -/
def floorClosed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Bool :=
  (receiverClosed dep la c hk p r k && !missingWindow dep la c hk p r k) ||
    decide (0 < (scheduledService dep la c hk p r k).upper)

theorem floorClosed_of_closed (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (h : receiverClosed dep la c hk p r k) : floorClosed dep la c hk p r k := by
  rw [floorClosed,h,Bool.true_and]
  by_cases h' : missingWindow dep la c hk p r k
  · have ht : (outputCheck dep la c hk p r k).delivery = 1 := by
      rw [(missingWindow_iff dep la c hk p r k).mp h']
      rfl
    have he : 0 < (scheduledService dep la c hk p r k).upper :=
      lt_of_lt_of_le (show 0 < (outputCheck dep la c hk p r k).delivery by rw [ht]; exact Nat.zero_lt_one)
        ((outputService_delivery_bounds dep la c hk p r k).2.trans
          (outputService_le_scheduled dep la c hk p r k))
    rw [decide_eq_true he,Bool.or_true]
  · rw [Bool.eq_false_iff.mpr h',Bool.not_false,Bool.true_or]

omit [Fintype H] [DecidableEq H] pop in
/-- Use the better upper price on each complete prefix. The hardware
test is one-sided. Its error is confined to additional closures.
The grid test can err both ways but needs a surcharge only for
closures that it failed to predict. -/
private theorem ordered_interval {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (a b u : ℕ → Bool) (N : ℕ) (hu : ∀ k, a k → u k) :
    min (Gap.orderedCost m d b N + Gap.changeCost m d a b N)
      (Gap.orderedCost m d u N) - Gap.optimum m d a N ∈
      Set.Icc 0 (min (Gap.changeCost m d a b N + Gap.changeCost m d b a N)
        (Gap.changeCost m d u a N)) := by
  rw [← Gap.orderedCost_eq hm hd]
  have hlu : Gap.orderedCost m d a N ≤ Gap.orderedCost m d u N := by
    rw [Gap.orderedCost_eq hm hd,Gap.orderedCost_eq hm hd]
    exact Gap.optimum_mono N hm hd hu
  refine ⟨sub_nonneg.mpr (le_min (Gap.orderedCost_le hm hd a b N) hlu),le_min ?_ ?_⟩
  · refine (sub_le_sub (min_le_left ..) le_rfl).trans ?_
    linarith only [Gap.orderedCost_le hm hd b a N]
  · exact (sub_le_sub (min_le_right ..) le_rfl).trans
      (sub_le_iff_le_add'.mpr (Gap.orderedCost_le hm hd u a N))

/-- Value the selected deadlines at the actual source positions and
speed-limited fallback requests. Keep short starts and integer skips
on the implemented trajectory. The two deadline prices share them. -/
def deadlineService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let a := receiverClosed dep la c hk p r
  let b := gridClosed dep la c hk p r
  let w := unifiedWorld dep p
  let f := (S).plays w la r
  let m : ℝ := c.missed
  let d : ℝ := c.discontinuities
  let grid := Gap.orderedCost m d b K + Gap.changeCost m d a b K
  let scheduled := Gap.orderedCost m d (floorClosed dep la c hk p r) K
  min grid scheduled - Gap.optimum m d (callbackClosed (w.speaker r)) K +
    Gap.shortRuns a K m d (Gap.state f) + m * Gap.skips K f

def deadlineWidth (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let a := receiverClosed dep la c hk p r
  let b := gridClosed dep la c hk p r
  let m : ℝ := c.missed
  let d : ℝ := c.discontinuities
  min (Gap.changeCost m d a b K + Gap.changeCost m d b a K)
    (Gap.changeCost m d (floorClosed dep la c hk p r) a K)

/-- An exact controller-dependent error interval for the service
component removed by betweenLoss_le_receiver. No payment per window.
Agreement kills both directions of the transfer. -/
theorem deadlineService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    deadlineService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc 0 (deadlineWidth dep la c hk p r K) := by
  have h := ordered_interval c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (receiverClosed dep la c hk p r) (gridClosed dep la c hk p r) (floorClosed dep la c hk p r) K
    (floorClosed_of_closed dep la c hk p r)
  simpa only [deadlineService,receiverLossAt,opportunityLoss,deadlineWidth,
    add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] using h

omit [Fintype H] in
private theorem servicePriceRate_mono {f g : UnifiedSpace H R → Fin R → ℕ → ℝ}
    (h : ∀ p r k, f p r k ≤ g p r k) : servicePriceRate dep f ≤ servicePriceRate dep g :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (h p r _)) _) _)

/-- Remove only the startup part of the decision error. Its random
prefix has finite mean under the entire world prior. The remaining
account includes the physical deadlines, timing, motion, cache,
breaks and skipped frames on the same sequence of requests. -/
theorem serviceExcessRate_positions :
    serviceExcessRate dep la c (kn := kn) =
      servicePriceRate dep (Position.recurring dep la c hk) := by
  rw [serviceExcessRate_eq dep la c hk]
  apply le_antisymm
  · let fee := c.missed + c.discontinuities
    let e (p : UnifiedSpace H R) := (fee : ℝ≥0∞) * startupAllowance dep la c kn p
    have he : (∫⁻ p, e p ∂unifiedMeasure) ≠ ⊤ := by
      unfold e
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (startupAllowance_finite dep la c kn)
    unfold servicePriceRate
    conv_rhs => rw [← one_mul (longRun _),← ENNReal.coe_one]
    apply longRun_le_mul_add he
    intro t
    rw [ENNReal.coe_one,one_mul,← lintegral_add_left
      (show Measurable e from measurable_const.mul (measurable_startupAllowance dep la c kn))]
    refine lintegral_mono fun p => ?_
    refine le_trans ?_ (add_le_add (mul_le_mul_right (startupOutputs_le dep la c hk t p)
      (fee : ℝ≥0∞)) le_rfl)
    rw [startupOutputs,World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
      mul_left_comm (fee : ℝ≥0∞),mul_sum _ _ (fee : ℝ≥0∞),← mul_add,← sum_add_distrib]
    refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
    have h := (Position.recurring_bounds dep la c hk p r (speakerSampleCount dep p r t)).2
    refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp h)).trans
      ((ENNReal.ofReal_add_le ..).trans_eq ?_)
    rw [ENNReal.ofReal_mul (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg),
      ← NNReal.coe_add,ENNReal.ofReal_coe_nnreal,← Nat.cast_sum,ENNReal.ofReal_natCast,Nat.cast_sum]
    rfl
  · exact servicePriceRate_mono dep (g := receiverLossAt dep la c hk)
      (fun p r k => sub_nonneg.mp (Position.recurring_bounds dep la c hk p r k).1)

/-- The coefficient of each receiver decision comes from the actual
position set, with no renewal assumption. The residual includes any
effect of changing today's action on tomorrow's state. -/
theorem excess_le_receiver_positions {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        servicePriceRate dep (Position.recurring dep la c hk))) atTop := by
  rw [← serviceExcessRate_positions dep la c hk]
  exact excess_le_receiver dep la c hk hτ

/-- Uniform truncation error per second of playback. This is a bound
on how much *later* feedback can change the receiver price. Forecasting
the next n slots from the local observations is a separate problem. -/
def positionTail (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (positionTailRate dep.rate (c.missed : ℝ) c.discontinuities n)

theorem positionWindow_bounds (n : ℕ) :
    let price := servicePriceRate dep (Position.window dep la c hk n)
    let full := serviceExcessRate dep la c (kn := kn)
    full ≤ price + positionTail dep c n ∧ price ≤ full + positionTail dep c n := by
  let unit : ℝ≥0 := ⟨max 0 ((c.discontinuities : ℝ) - n * (c.missed : ℝ)),le_max_left ..⟩
  dsimp only
  rw [serviceExcessRate_positions dep la c hk]
  rw [positionTail]
  change _ ≤ _ + ENNReal.ofReal ((unit : ℝ) * dep.rate * Real.exp maxClockLogRateK) ∧
    _ ≤ _ + ENNReal.ofReal ((unit : ℝ) * dep.rate * Real.exp maxClockLogRateK)
  rw [maxClockLogRateK_eq]
  constructor
  · exact servicePriceRate_add_le dep la c kn.speedBound unit
      (fun p r k => (abs_le.mp (Position.window_error dep la c hk n p r k)).2)
  · exact servicePriceRate_add_le dep la c kn.speedBound unit (fun p r k => by
      rw [← neg_sub]
      exact neg_le.mp (abs_le.mp (Position.window_error dep la c hk n p r k)).1)

/-- Retain the actual residual decisions in the Bellman comparison.
At n*M ≥ D the displayed tail is zero on every deployment. This
horizon is in output samples, independent of the hardware block size. -/
theorem excess_le_positionWindow {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (n : ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        (servicePriceRate dep (Position.window dep la c hk n) + positionTail dep c n))) atTop :=
  (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf (Eventually.of_forall fun _ =>
    add_le_add le_rfl (add_le_add le_rfl (positionWindow_bounds dep la c hk n).1)))

private theorem servicePriceRate_bounds (f e : UnifiedSpace H R → Fin R → ℕ → ℝ)
    (h : ∀ p r K, f p r K - receiverLossAt dep la c hk p r K ∈ Set.Icc 0 (e p r K)) :
    servicePriceRate dep f ∈ Set.Icc (serviceExcessRate dep la c (kn := kn))
      (serviceExcessRate dep la c (kn := kn) + servicePriceRate dep e) := by
  constructor
  · rw [serviceExcessRate_eq dep la c hk]
    exact servicePriceRate_mono dep (f := receiverLossAt dep la c hk)
      (fun p r k => sub_nonneg.mp (h p r k).1)
  unfold servicePriceRate serviceExcessRate
  refine le_trans ?_ (longRun_add_le _ _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_left (serviceExcess_measurable dep la c (kn := kn) t)]
  refine lintegral_mono fun p => ?_
  refine le_trans ?_ (add_le_add (serviceExcess_bounds dep la c hk t p).1 le_rfl)
  unfold receiverLossPrefix
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have he := (h p r (speakerSampleCount dep p r t)).2
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp he)).trans (ENNReal.ofReal_add_le ..)

/-- Price the play branch from the buffer at the implementing request.
The interval width retains only unrepaid starts. The other branches
still include actual missed opportunities and restart skips. -/
theorem runServiceRate_bounds :
    servicePriceRate dep (Position.runService dep la c hk) ∈
      Set.Icc (serviceExcessRate dep la c (kn := kn))
        (serviceExcessRate dep la c (kn := kn) +
          servicePriceRate dep (Position.startWidth dep la c hk)) :=
  servicePriceRate_bounds dep la c hk _ _ (Position.runService_bounds dep la c hk)

omit [Fintype H] in
private theorem interruption_prefix (t : Time) (p : UnifiedSpace H R)
    {d : ℝ} (hd : 0 ≤ d) (z : Fin R → ℕ → ℝ)
    (hz : ∀ i K, z i K ≤ d * ((∑ k ∈ range K,
      (discontinuityAt ((S).plays (unifiedWorld dep p) la i) k : ℝ)) + 1)) :
    let fee := ENNReal.ofReal d
    (R : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (z i (speakerSampleCount dep p i t)) ≤
        fee * Callback.interruptionCount dep la c kn t p + fee := by
  intro fee
  let f := (S).plays (unifiedWorld dep p) la
  let count (i : Fin R) := ∑ k ∈ range (speakerSampleCount dep p i t),
    (discontinuityAt (f i) k : ℝ≥0∞)
  have h (i : Fin R) :
      ENNReal.ofReal (z i (speakerSampleCount dep p i t)) ≤ fee * count i + fee := by
    refine (ENNReal.ofReal_le_ofReal (hz i _)).trans_eq ?_
    rw [ENNReal.ofReal_mul hd,ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),mul_add,mul_one]
    simp only [ENNReal.ofReal_natCast]
    rfl
  refine (mul_le_mul_right (sum_le_sum (fun i _ => h i)) _).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,
    mul_left_comm _ fee,← mul_assoc _ (R : ℝ≥0∞),Callback.interruptionCount,
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t)]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)

include hk in
private theorem price_per_interrupt (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    {d : ℝ} (hd : 0 ≤ d) (f g : UnifiedSpace H R → Fin R → ℕ → ℝ)
    (h : ∀ p i K, f p i K - g p i K ≤ d * ((∑ k ∈ range K,
      (discontinuityAt ((S).plays (unifiedWorld dep p) la i) k : ℝ)) + 1)) :
    servicePriceRate dep f ≤ servicePriceRate dep g + ENNReal.ofReal d *
        ENNReal.ofReal (Callback.meanInterruptions dep c a) := by
  let fee := ENNReal.ofReal d
  let price (t : Time) (p : UnifiedSpace H R) := (R : ℝ≥0∞)⁻¹ *
    ∑ i, ENNReal.ofReal (g p i (speakerSampleCount dep p i t))
  let extra (t : Time) (p : UnifiedSpace H R) := fee * Callback.interruptionCount dep la c kn t p
  refine le_trans (b := longRun fun t => ∫⁻ p, price t p + extra t p ∂unifiedMeasure)
    (rate_le_of_prefix (e := fee) ENNReal.ofReal_ne_top ?_) ?_
  · intro t p
    rw [add_assoc]
    refine le_trans ?_ (add_le_add le_rfl (interruption_prefix dep la c (kn := kn) t p hd
      (fun i K => f p i K - g p i K) (h p)))
    unfold price
    rw [← mul_add,← sum_add_distrib]
    refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
    exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp le_rfl)).trans (ENNReal.ofReal_add_le ..)
  · have hm (t : Time) : Measurable (extra t) :=
      measurable_const.mul (Reserved.measurable_interruptions dep la c kn t)
    simp_rw [lintegral_add_right _ (hm _)]
    refine (longRun_add_le _ _).trans (add_le_add le_rfl ?_)
    simp only [extra,fee,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
      (mul_le_mul_right (Callback.interruption_rate dep la c hk ha hR) _)

/-- Full-prior ceiling when no distributional information about cache
occupancy is used. The initial play disappears in the time average.
The preceding interval can use much less of this allowance. -/
theorem startWidth_rate (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    servicePriceRate dep (Position.startWidth dep la c hk) ≤
      ENNReal.ofReal (runShortfall (c.missed : ℝ) c.discontinuities 1) *
        ENNReal.ofReal (Callback.meanInterruptions dep c a) := by
  have hz : servicePriceRate dep (fun _ _ _ => 0) = 0 := by
    simp [servicePriceRate,longRun]
  rw [← zero_add (ENNReal.ofReal _ * _),← hz]
  refine price_per_interrupt dep la c hk hR ha (le_max_left ..) _ _ fun p i K => ?_
  rw [sub_zero]
  exact Position.startWidth_le dep la c hk p i K

/-- The correction for an upper bound counts starts instead of slots.
The window score itself may still overestimate the cost of waiting. -/
theorem window_service_le (n : ℕ) (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    serviceExcessRate dep la c (kn := kn) ≤ servicePriceRate dep (Position.window dep la c hk n) +
      ENNReal.ofReal (runShortfall (c.missed : ℝ) c.discontinuities (n+1)) *
        ENNReal.ofReal (Callback.meanInterruptions dep c a) := by
  rw [serviceExcessRate_positions dep la c hk]
  exact price_per_interrupt dep la c hk hR ha (le_max_left ..) _ _
    (Position.window_under dep la c hk n)

/-- Truncate only the settled service term. Once the current slot and
n further slots can pay for a break, no upward correction is needed.
The continuation still prices changes to later receiver states. -/
theorem excess_le_settled_window {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (n : ℕ) (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          (servicePriceRate dep (Position.window dep la c hk n) +
            ENNReal.ofReal (runShortfall (c.missed : ℝ) c.discontinuities (n+1)) *
              ENNReal.ofReal (Callback.meanInterruptions dep c a))))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (window_service_le dep la c hk n hR ha)

/-- The new price and the packet reservation bound the same service
increment in betweenLoss. Use the smaller one, with the same remaining
decisions, first-cover timing and smooth roughness as before. -/
theorem excess_le_settled_runs {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => remainingDecisions dep la c l j hk true) atTop +
      (Readout.timingRate dep la c hk +
        (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
          min (Reserved.rate dep la c hk)
            (servicePriceRate dep (Position.runService dep la c hk))))) atTop :=
  excess_of_settled_rates dep la c hk hτ (Readout.timing_bounds dep la c hk hR)
    (le_min (Reserved.serviceExcessRate_le dep la c hk) (runServiceRate_bounds dep la c hk).1)

section Feedback
variable (withSwitch : Bool) (depth : Fin R → ℕ)

/-- Price missing inputs and, optionally, switch rejections on the
observed sequence of receiver requests. Keep the cost of all other
rejections, short runs and extra source skips on that same prefix.
The future observations are for delayed scoring only. -/
def feedbackService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let closed := receiverClosed dep la c hk p r
  let mark := serviceWindow dep la c hk withSwitch p r
  let f := (S).plays (unifiedWorld dep p) la r
  otherOpportunity dep la c hk withSwitch p r K +
    Gap.increments c.missed c.discontinuities closed mark K (depth r) +
    Gap.shortRuns closed K c.missed c.discontinuities (Gap.state f) +
    c.missed * Gap.skips K f

def feedbackError (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  Gap.incrementError c.missed c.discontinuities (receiverClosed dep la c hk p r)
    (serviceWindow dep la c hk withSwitch p r) K (depth r)

theorem feedbackService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    feedbackService dep la c hk withSwitch depth p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc 0 (feedbackError dep la c hk withSwitch depth p r K) := by
  have h := Gap.increments_bounds c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _
    (serviceWindow_closed dep la c hk withSwitch p r) K (depth r)
  have balance (a b t x : ℝ) : b-t+x-(a-t) = x-(a-b) := by ring
  simp only [feedbackService,receiverLossAt,otherOpportunity,opportunityLoss,feedbackError,
    add_sub_add_right_eq_sub,balance]
  exact h

/-- An improvement over the boundary count on every trace, including
zero feedback and a horizon ending inside the gap. -/
theorem feedbackService_le_delivery (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    feedbackService dep la c hk withSwitch depth p r K ≤
      deliveryService dep la c hk withSwitch true p r K :=
  add_le_add (add_le_add (add_le_add le_rfl
    ((Gap.increments_le c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _
      (serviceWindow_closed dep la c hk withSwitch p r) K (depth r)).trans
        (min_le_right ..))) le_rfl) le_rfl

/-- Use the actual refund limit on each speaker. The bound holds over
the full prior even when marks occur in every callback. -/
theorem feedbackRate_bounds :
    let full := serviceExcessRate dep la c (kn := kn)
    servicePriceRate dep (feedbackService dep la c hk withSwitch depth) ∈ Set.Icc full
      (min (deliveryServiceRate dep la c hk withSwitch true)
        (full + servicePriceRate dep (feedbackError dep la c hk withSwitch depth))) := by
  have h := servicePriceRate_bounds dep la c hk _ _
    (feedbackService_bounds dep la c hk withSwitch depth)
  exact ⟨h.1,le_min (servicePriceRate_mono dep
    (feedbackService_le_delivery dep la c hk withSwitch depth)) h.2⟩

/-- A uniform limit in cost per second. The truncation term is at
most the smaller of one miss and the unearned break fee per sample.
No mixing, renewal or successful-delivery hypothesis is needed. -/
theorem feedbackRate_le (n : ℕ) (hn : ∀ r, n ≤ depth r) :
    servicePriceRate dep (feedbackService dep la c hk withSwitch depth) ≤
      serviceExcessRate dep la c (kn := kn) + ENNReal.ofReal
        (min (c.missed : ℝ) (max 0 ((c.discontinuities : ℝ) - n * (c.missed : ℝ))) *
          dep.rate * Real.exp maxClockLogRate) := by
  let unit : ℝ≥0 := ⟨min (c.missed : ℝ) (max 0 ((c.discontinuities : ℝ) - n * (c.missed : ℝ))),
    le_min c.missed.coe_nonneg (le_max_left ..)⟩
  rw [serviceExcessRate_eq dep la c hk]
  refine servicePriceRate_add_le dep la c kn.speedBound unit (g := receiverLossAt dep la c hk)
    (fun p r K => ?_)
  refine (feedbackService_bounds dep la c hk withSwitch depth p r K).2.trans ?_
  refine (Gap.incrementError_le c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _
    (serviceWindow_closed dep la c hk withSwitch p r) K (depth r)).trans ?_
  exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn r)) c.missed.coe_nonneg) _)))
      (Nat.cast_nonneg _)

/-- Exact at each speaker's own break-even horizon. If misses are
free, no run earns any credit and zero feedback is enough. -/
theorem feedbackRate_eq (h : ∀ r, c.missed = 0 ∨
    (c.discontinuities : ℝ) ≤ depth r * (c.missed : ℝ)) :
    servicePriceRate dep (feedbackService dep la c hk withSwitch depth) =
      serviceExcessRate dep la c (kn := kn) := by
  have he : feedbackService dep la c hk withSwitch depth = receiverLossAt dep la c hk := by
    funext p r K
    obtain ⟨hl,hu⟩ := feedbackService_bounds dep la c hk withSwitch depth p r K
    have hb := Gap.incrementError_le c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _
      (serviceWindow_closed dep la c hk withSwitch p r) K (depth r)
    apply sub_eq_zero.mp
    refine le_antisymm (hu.trans (hb.trans ?_)) hl
    rcases h r with hz | hd
    · rw [hz,NNReal.coe_zero,min_eq_left (le_max_left ..),zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr hd),min_eq_right c.missed.coe_nonneg,zero_mul]
  rw [he,serviceExcessRate_eq dep la c hk]
  rfl

/-- Either price the marked receiver closures or split the cost into
hidden information and disagreement with the local posterior. Both
account for the same receiver component. A change in future requests
under a different action stays in the residual decisions. -/
theorem excess_le_feedbackService {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (n : ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        min (servicePriceRate dep (feedbackService dep la c hk withSwitch depth))
          (Decision.feedbackRate dep la c hk n))) atTop :=
  (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf (Eventually.of_forall fun _ =>
    add_le_add le_rfl (add_le_add le_rfl (le_min
      (feedbackRate_bounds dep la c hk withSwitch depth).1
      (Decision.feedbackRate_bounds dep la c hk n).1))))

end Feedback

def deadlineRate : ℝ≥0∞ := servicePriceRate dep (deadlineService dep la c hk)

def deadlineErrorRate : ℝ≥0∞ := servicePriceRate dep (deadlineWidth dep la c hk)

/-- Full-prior comparison on the same prefix and sample counts.
A positive density of deadline errors remains a rate term. -/
theorem deadlineRate_bounds :
    deadlineRate dep la c hk ∈ Set.Icc (serviceExcessRate dep la c (kn := kn))
      (serviceExcessRate dep la c (kn := kn) + deadlineErrorRate dep la c hk) :=
  servicePriceRate_bounds dep la c hk _ _ (deadlineService_bounds dep la c hk)

/-- Both service prices pay for the same rejections and skips. Take
the cheaper one separately for each speaker in each prefix. -/
def issuedService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  min (forecastService dep la c hk p r K) (deadlineService dep la c hk p r K)

/-- The first term is exactly the unused backed interruption charge
by forecastService_error. Either comparison can be exact. -/
def issuedWidth (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  min (forecastService dep la c hk p r K - receiverLossAt dep la c hk p r K)
    (deadlineWidth dep la c hk p r K)

theorem issuedService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    issuedService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc 0 (issuedWidth dep la c hk p r K) := by
  have h := deadlineService_bounds dep la c hk p r K
  rw [issuedService,issuedWidth,← min_sub_sub_right,forecastService_error]
  exact ⟨le_min (le_max_left ..) h.1,min_le_min le_rfl h.2⟩

def issuedServiceRate : ℝ≥0∞ := servicePriceRate dep (issuedService dep la c hk)

def issuedErrorRate : ℝ≥0∞ := servicePriceRate dep (issuedWidth dep la c hk)

/-- No selection cost accrues. Only the analysis compares prices after
observing the history. The actual policy sees its ordinary observations. -/
theorem issuedServiceRate_bounds :
    issuedServiceRate dep la c hk ∈ Set.Icc (serviceExcessRate dep la c (kn := kn))
      (serviceExcessRate dep la c (kn := kn) + issuedErrorRate dep la c hk) :=
  servicePriceRate_bounds dep la c hk _ _ (issuedService_bounds dep la c hk)

theorem issuedServiceRate_le :
    issuedServiceRate dep la c hk ≤
      min (forecastServiceRate dep la c hk) (deadlineRate dep la c hk) :=
  le_min (servicePriceRate_mono dep (f := issuedService dep la c hk)
    (g := forecastService dep la c hk) (fun _ _ _ => min_le_left ..))
    (servicePriceRate_mono dep (f := issuedService dep la c hk)
      (g := deadlineService dep la c hk) (fun _ _ _ => min_le_right ..))

/-- The service term in the comparator bound uses the queue correction.
Even after taking the minimum with the receiver's deadline price,
the full-prior rate is no larger than pricing only reported pairs at
the very same requests. This does not compare two different policies. -/
theorem issuedServiceRate_queue_credit :
    issuedServiceRate dep la c hk ≤ servicePriceRate dep (fun p r K =>
      min (reportedService dep la c hk p r K) (deadlineService dep la c hk p r K)) :=
  servicePriceRate_mono dep (f := issuedService dep la c hk) fun p r K =>
    min_le_min (forecastService_queue_credit dep la c hk p r K).1 le_rfl

theorem issuedErrorRate_le :
    issuedErrorRate dep la c hk ≤
      min (issuedBreakRate dep la c hk) (deadlineErrorRate dep la c hk) :=
  le_min (servicePriceRate_mono dep (f := issuedWidth dep la c hk)
    (g := fun p r K => (issuedTotals dep la c hk p r K).breaks)
    (fun p r K => (min_le_left ..).trans (forecastService_error_le dep la c hk p r K)))
    (servicePriceRate_mono dep (f := issuedWidth dep la c hk)
      (g := deadlineWidth dep la c hk) (fun _ _ _ => min_le_right ..))

/-- Even perfectly alternating deadline errors cannot cost more
than muting the whole prefix. No assumption on the clock phase,
feedback latency, connectivity or availability of receiver data. -/
theorem deadlineErrorRate_le :
    deadlineErrorRate dep la c hk ≤
      ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate) := by
  let z : CodedSolution H R Unit := CodedSolution.silence
  refine le_trans (b := z.avgExpectedCost unifiedMeasure (unifiedWorld dep) la c)
    ?_ (unified_silence_avgExpectedCost_le dep la c)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun p => ?_
  let w := unifiedWorld dep p
  have hsil : z.plays w la = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  rw [hsil,world_accruedCost_none_eq]
  unfold World.accruedOutputs
  simp_rw [← speakerSampleCount_eq_tsum]
  rw [mul_left_comm (c.missed : ℝ≥0∞),mul_sum _ _ (c.missed : ℝ≥0∞)]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have h := (Gap.changeCost_add_le c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (receiverClosed dep la c hk p r) (gridClosed dep la c hk p r)
    (speakerSampleCount dep p r t)).trans (min_le_left ..)
  refine (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans h)).trans_eq ?_
  rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]

/-- The part of the schedule charge in excess of actual delivery
failures. A local receipt tied with a request can count here. -/
def deadlineExtra (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : ℕ :=
  (scheduledService dep la c hk p r k).upper - (outputCheck dep la c hk p r k).delivery

private theorem extra_pos (p : UnifiedSpace H R) (r : Fin R) (k : ℕ)
    (hu : floorClosed dep la c hk p r k) (ha : receiverClosed dep la c hk p r k = false) :
    0 < deadlineExtra dep la c hk p r k := by
  rw [floorClosed,ha,Bool.false_and,Bool.false_or,decide_eq_true_eq] at hu
  have hz : (outputCheck dep la c hk p r k).delivery = 0 := by
    rw [receiverClosed] at ha
    cases hv : outputCheck dep la c hk p r k with
    | fresh q =>
      cases q with
      | none => rfl
      | some y => rw [hv] at ha; contradiction
    | _ => rfl
  rw [deadlineExtra,hz,Nat.sub_zero]
  exact hu

/-- A conservative count-only bound. The ordered comparison additionally
refunds the credit already spent by neighboring closures. -/
theorem deadlineWidth_le_extra (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    deadlineWidth dep la c hk p r K ≤
      ((c.missed : ℝ) + c.discontinuities) *
        ∑ k ∈ range K, (deadlineExtra dep la c hk p r k : ℝ) := by
  unfold deadlineWidth
  refine (min_le_right ..).trans ?_
  rw [Gap.changeCost,mul_sum]
  refine sum_le_sum fun k _ => ?_
  split
  · rename_i h
    obtain ⟨hu,ha⟩ := Bool.and_eq_true_iff.mp h
    have hx := extra_pos dep la c hk p r k hu (by simpa only [Bool.not_eq_true'] using ha)
    have h1 : (1 : ℝ) ≤ deadlineExtra dep la c hk p r k := by exact_mod_cast (Nat.succ_le_of_lt hx)
    refine le_trans ?_ (le_mul_of_one_le_right (add_nonneg c.missed.coe_nonneg
      c.discontinuities.coe_nonneg) h1)
    simp only [Gap.settlement,Gap.advance_eq,hu,Bool.true_or,↓reduceIte]
    exact add_le_add le_rfl (Gap.credit_mem c.missed.coe_nonneg c.discontinuities.coe_nonneg _ _).2
  · exact mul_nonneg (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg)
      (Nat.cast_nonneg _)

/-- No repeated fee for rolling the command history. In particular
sublinear expected extra closures give zero transfer error. The full
prior rate of those extra closures is still a quantity to bound. -/
theorem deadlineErrorRate_le_extra :
    deadlineErrorRate dep la c hk ≤
      ((c.missed + c.discontinuities : ℝ≥0) : ℝ≥0∞) * inputRate dep (deadlineExtra dep la c hk) := by
  let fee := c.missed + c.discontinuities
  unfold inputRate
  refine le_trans ?_ (longRun_const_mul_le (a := (fee : ℝ≥0∞)) ENNReal.coe_ne_top _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun p => ?_
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p t),
    mul_left_comm (fee : ℝ≥0∞),mul_sum _ _ (fee : ℝ≥0∞)]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  have h := deadlineWidth_le_extra dep la c hk p r (speakerSampleCount dep p r t)
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg),
    ← NNReal.coe_add,ENNReal.ofReal_coe_nnreal,← Nat.cast_sum,ENNReal.ofReal_natCast, Nat.cast_sum]
  rfl

/-! ## Separating predictable service error from counting noise

Use the receiver's play/mute history as a statistical benchmark.
The receiver does not feed hidden clock data back to the controller.
No independence or stationarity of successive events is needed. -/

namespace Playback

inductive Event where
  | mute
  | interruption

def Event.weight (kind : Event) (c : Weights) : ℝ≥0 :=
  match kind with
  | .mute => c.missed
  | .interruption => c.discontinuities

def outcome (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (kind : Event) (k : ℕ) :
    UnifiedSpace H R → ℝ :=
  match kind with
  | .mute => scoredMute dep la c (kn := kn) T r k
  | .interruption => breakEvent dep la c (kn := kn) T r k

variable (kind : Event)
local notation "Y" => outcome dep la c kn T r kind

local notation "played" => playedBefore dep la c (kn := kn) r
local notation "muted" => scoredMute dep la c (kn := kn) T r

/-- Only past outcomes. At k the receiver knows whether the previous
output played. The random number of outputs before T is not given. -/
@[instance_reducible] def history (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (k : ℕ) :
    MeasurableSpace (UnifiedSpace H R) :=
  (⨆ i ≤ k, MeasurableSpace.comap (playedBefore dep la c (kn := kn) r i) inferInstance) ⊔
    ⨆ i < k, MeasurableSpace.comap (scoredMute dep la c (kn := kn) T r i) inferInstance

local notation "F" => history dep la c kn T r

theorem history_le : (F) k ≤ Prod.instMeasurableSpace :=
  sup_le
    (iSup_le fun i => iSup_le fun _ => (measurable_playedBefore dep la c (kn := kn) r i).comap_le)
    (iSup_le fun i => iSup_le fun _ => (measurable_scoredMute dep la c (kn := kn) T r i).comap_le)

omit [Fintype H] in
private theorem history_mono : Monotone (F) :=
  fun _ _ h => sup_le_sup
    (iSup_le fun i => iSup_le fun hi => le_iSup_of_le i (le_iSup_of_le (hi.trans h) le_rfl))
    (iSup_le fun i => iSup_le fun hi =>
      le_iSup_of_le i (le_iSup_of_le (lt_of_lt_of_le hi h) le_rfl))

omit [Fintype H] in
private theorem played_known : MeasurableSet[(F) k] {p | (played) k p = 1} := by
  have h : MeasurableSpace.comap ((played) k) inferInstance ≤ (F) k := by
    refine le_trans ?_ le_sup_left
    exact le_iSup_of_le k (le_iSup_of_le (le_refl k) le_rfl)
  exact measurableSet_eq_fun ((comap_measurable ((played) k)).mono h le_rfl) measurable_const

/-- Conditional probability of a mute or interruption at a particular output.
This conditional expectation is used only for the comparison. -/
def posterior (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (kind : Event) (k : ℕ) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[outcome dep la c kn T r kind k | history dep la c kn T r k]

local notation "P" => posterior dep la c kn T r kind

/-- A single conditional mute probability prices both missed slots
and interruptions. A continuing mute has zero interruption price. -/
theorem posterior_eq :
    posterior dep la c kn T r .interruption k =ᵐ[unifiedMeasure]
      {p | (played) k p = 1}.indicator (posterior dep la c kn T r .mute k) := by
  have hm : MemLp ((muted) k) 2 unifiedMeasure := by
    refine MemLp.of_bound (measurable_scoredMute dep la c (kn := kn) T r k).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    unfold scoredMute
    dsimp only
    split <;> norm_num
  simp only [posterior,outcome,breakEvent_eq]
  exact condExp_indicator (hm.integrable (by norm_num)) (played_known dep la c (kn := kn) T r k)

private theorem event_sq : MemLp ((Y) k) 2 unifiedMeasure := by
  have hm : Measurable ((Y) k) := by
    cases kind
    · exact measurable_scoredMute dep la c (kn := kn) T r k
    · exact measurable_breakEvent dep la c (kn := kn) T r k
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  cases kind <;> simp only [outcome,scoredMute,breakEvent] <;> split <;> norm_num

/-- Signed cumulative count error. -/
def noise (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (kind : Event) (N : ℕ) (p : UnifiedSpace H R) : ℝ :=
  ∑ i ∈ range N, (outcome dep la c kn T r kind i p - posterior dep la c kn T r kind i p)

local notation "errSum" => noise dep la c kn T r kind

private theorem noise_sq (N : ℕ) : MemLp ((errSum) N) 2 unifiedMeasure :=
  memLp_finsetSum (range N) (f := fun i => (Y) i - (P) i) fun i _ =>
    let h := event_sq dep la c (kind := kind) (kn := kn) T r i
    h.sub (h.condExp (by norm_num))

omit [Fintype H] in
private theorem noise_known (N : ℕ) : StronglyMeasurable[(F) N] ((errSum) N) := by
  refine Finset.stronglyMeasurable_fun_sum (range N) (f := fun i => (Y) i - (P) i) ?_
  intro i hi
  have h := mem_range.mp hi
  have hm : MeasurableSpace.comap ((muted) i) inferInstance ≤ (F) N := by
    refine le_trans ?_ le_sup_right
    exact le_iSup_of_le i (le_iSup_of_le h le_rfl)
  have hs : MeasurableSet[(F) N] {p | (played) i p = 1} :=
    history_mono dep la c (kn := kn) T r h.le _ (played_known dep la c (kn := kn) T r i)
  have hy : Measurable[(F) N] ((Y) i) := by
    have hmu := (comap_measurable ((muted) i)).mono hm le_rfl
    cases kind
    · exact hmu
    · rw [outcome,breakEvent_eq]
      exact hmu.indicator hs
  exact hy.stronglyMeasurable.sub
    ((show StronglyMeasurable[(F) i] ((P) i) from stronglyMeasurable_condExp).mono
      (history_mono dep la c (kn := kn) T r h.le))

/-- Cross terms vanish because each earlier innovation is known at
the next prediction. The variance accumulates once per event. -/
theorem noise_mse (N : ℕ) :
    (∫ p, ((errSum) N p)^2 ∂unifiedMeasure) = ∑ i ∈ range N, mse ((Y) i) ((P) i) := by
  induction N with
  | zero => simp [noise]
  | succ n ih =>
    have hn := noise_sq dep la c (kind := kind) (kn := kn) T r n
    have hy := event_sq dep la c (kind := kind) (kn := kn) T r n
    have hp : MemLp ((P) n) 2 unifiedMeasure := hy.condExp (by norm_num)
    have hm : StronglyMeasurable[(F) n] ((P) n) := stronglyMeasurable_condExp
    have he := projection_mse (history_le dep la c (kn := kn) T r n) hy
      (hm.sub (noise_known dep la c (kind := kind) (kn := kn) T r n)) (hp.sub hn)
    change mse ((Y) n) ((P) n - (errSum) n) = mse ((Y) n) ((P) n) + mse ((P) n) ((P) n - (errSum) n) at he
    rw [sum_range_succ,← ih,add_comm _ (mse _ _)]
    have h1 : mse ((P) n) ((P) n - (errSum) n) = ∫ p, ((errSum) n p)^2 ∂unifiedMeasure := by
      simp only [mse,Pi.sub_apply,sub_sub_cancel]
    rw [← h1,← he]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [noise,sum_range_succ,Pi.sub_apply]
    ring

/-- For these binary targets the expected count controls the entire
variance. This can be much smaller than the number of output slots. -/
theorem noise_variance_le (N : ℕ) :
    (∫ p, ((errSum) N p)^2 ∂unifiedMeasure) ≤ ∑ i ∈ range N, ∫ p, (Y) i p ∂unifiedMeasure := by
  rw [noise_mse]
  refine sum_le_sum fun i _ => ?_
  have hy := event_sq dep la c (kind := kind) (kn := kn) T r i
  have he := projection_mse (history_le dep la c (kn := kn) T r i) hy
    (y := fun _ => 0) stronglyMeasurable_const (memLp_const _)
  have hz : 0 ≤ mse ((P) i) (fun _ => 0) := integral_nonneg fun _ => sq_nonneg _
  refine (le_add_of_nonneg_right hz).trans_eq (he.symm.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  cases kind <;> simp only [outcome,scoredMute,breakEvent,sub_zero] <;> split <;> norm_num

/-- Expected absolute error in the posted units for one speaker.
The expected count controls the noise even under regime changes. -/
theorem noise_price (N : ℕ) :
    (∫⁻ p, ENNReal.ofReal ((kind.weight c : ℝ) * ‖(errSum) N p‖) ∂unifiedMeasure) ≤
      ENNReal.ofReal ((kind.weight c : ℝ) *
        Real.sqrt (∑ i ∈ range N, ∫ p, (Y) i p ∂unifiedMeasure)) := by
  have hn := (noise_sq dep la c (kind := kind) (kn := kn) T r N).norm
  have hi := (hn.integrable (by norm_num)).const_mul (kind.weight c : ℝ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => mul_nonneg (kind.weight c).coe_nonneg (norm_nonneg _)),
    integral_const_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((mean_le_rms _ hn).trans (Real.sqrt_le_sqrt ?_)) (kind.weight c).coe_nonneg)
  simp only [Real.norm_eq_abs,sq_abs]
  exact noise_variance_le dep la c (kind := kind) (kn := kn) T r N

private theorem noise_price_le (N : ℕ) :
    (∫⁻ p, ENNReal.ofReal ((kind.weight c : ℝ) * ‖(errSum) N p‖) ∂unifiedMeasure) ≤
      ENNReal.ofReal ((kind.weight c : ℝ) * Real.sqrt N) := by
  refine (noise_price dep la c (kind := kind) (kn := kn) T r N).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (kind.weight c).coe_nonneg))
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp)
  refine (integral_mono ((event_sq dep la c (kind := kind) (kn := kn) T r i).integrable (by norm_num))
    (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
  intro p
  cases kind <;> simp only [outcome,scoredMute,breakEvent] <;> split <;> norm_num

private theorem noise_measurable (N : ℕ) :
    Measurable fun p => ENNReal.ofReal ((kind.weight c : ℝ) * ‖(errSum) N p‖) :=
  (measurable_const.mul ((noise_known dep la c (kind := kind) (kn := kn) T r N).mono
    (history_le dep la c (kn := kn) T r N)).measurable.norm).ennreal_ofReal

/-- Outputs predating capture are silent at the device. They start no
interruption. Neither term needs a bound on the initial clock offset. -/
def initial (T : Time) (r : Fin R) (kind : Event) (p : UnifiedSpace H R) : ℝ :=
  match kind with
  | .mute => (min (speakerSampleCount dep p r 0) (speakerSampleCount dep p r T) : ℕ)
  | .interruption => 0

def realized (T : Time) (r : Fin R) (kind : Event) (p : UnifiedSpace H R) : ℝ :=
  let closed := receiverClosed dep la c hk p r
  let K := speakerSampleCount dep p r T
  match kind with
  | .mute => (c.missed : ℝ) * Gap.occurrences K closed
  | .interruption => (c.discontinuities : ℝ) * internalBreaks closed K

/-- The sum of conditional prices on the same output indices. This is
a statistical target. The sender sees neither this sum nor the future. -/
def predicted (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (kind : Event) (p : UnifiedSpace H R) : ℝ :=
  (kind.weight c : ℝ) * (initial dep T r kind p +
    ∑ i ∈ range (sampleBudget dep T), posterior dep la c kn T r kind i p)

theorem price_difference (p : UnifiedSpace H R) :
    |realized dep la c hk T r kind p - predicted dep la c kn T r kind p| =
      (kind.weight c : ℝ) * ‖(errSum) (sampleBudget dep T) p‖ := by
  have hs : realized dep la c hk T r kind p = (kind.weight c : ℝ) * (initial dep T r kind p +
      ∑ i ∈ range (sampleBudget dep T), (Y) i p) := by
    have h := speaker_count_le_budget dep p r T
    cases kind
    · exact congrArg (fun v => (c.missed : ℝ) * v) (scoredMute_sum dep la c hk T p r h).symm
    · simp only [realized,Event.weight,initial,zero_add,outcome,breakEvent_sum dep la c hk T p r h]
  rw [hs,predicted,noise,sum_sub_distrib,← mul_sub,add_sub_add_left_eq_sub,abs_mul,
    abs_of_nonneg (kind.weight c).coe_nonneg,Real.norm_eq_abs]

/-- Same order as the receiver rate, with the decision and the
realization on the same path before taking the prior integral. -/
def pricePrefix (f : Time → Fin R → UnifiedSpace H R → ℝ) (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (f T i p) ∂unifiedMeasure

private theorem price_prefix_le {f g : Time → Fin R → UnifiedSpace H R → ℝ}
    (h : ∀ t i p, f t i p - g t i p ≤ |realized dep la c hk t i kind p - predicted dep la c kn t i kind p|) :
    pricePrefix f T ≤ pricePrefix g T +
      ENNReal.ofReal ((kind.weight c : ℝ) * Real.sqrt (sampleBudget dep T)) := by
  let N := sampleBudget dep T
  let e (i : Fin R) (p : UnifiedSpace H R) :=
    ENNReal.ofReal ((kind.weight c : ℝ) * ‖noise dep la c kn T i kind N p‖)
  have hm (i : Fin R) : Measurable (e i) := noise_measurable dep la c (kind := kind) (kn := kn) T i N
  have hs : Measurable fun p => ∑ i, e i p := Finset.measurable_sum _ fun i _ => hm i
  have hi : (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ i, e i p ∂unifiedMeasure) ≤
      ENNReal.ofReal ((kind.weight c : ℝ) * Real.sqrt N) := by
    rw [lintegral_const_mul _ hs,lintegral_finsetSum _ (fun i _ => hm i)]
    refine (mul_le_mul_right (sum_le_sum fun i _ =>
      noise_price_le dep la c (kind := kind) (kn := kn) T i N) _).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _)
  refine le_trans ?_ (add_le_add le_rfl hi)
  have hsum : Measurable fun p => (R : ℝ≥0∞)⁻¹ * ∑ i, e i p := measurable_const.mul hs
  unfold pricePrefix
  rw [← lintegral_add_right _ hsum]
  refine lintegral_mono fun p => ?_
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  have hu := (h T i p).trans_eq (price_difference dep la c (kind := kind) hk T i p)
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp hu)).trans (ENNReal.ofReal_add_le ..)

omit [Fintype H] [DecidableEq H] pop in
private theorem noise_vanishes :
    longRun (fun t => ENNReal.ofReal
      ((kind.weight c : ℝ) * Real.sqrt (sampleBudget dep t))) = 0 := by
  let a := dep.rate * Real.exp maxClockLogRate
  let d := (kind.weight c : ℝ)
  have ha : 0 ≤ a := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hd : 0 ≤ d := (kind.weight c).coe_nonneg
  have ht : Tendsto (fun t : ℝ => d * Real.sqrt (a+1) / Real.sqrt t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hu : Tendsto (fun t : ℝ => ENNReal.ofReal (d * Real.sqrt (a+1) / Real.sqrt t))
      atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using! (ENNReal.continuous_ofReal.tendsto 0).comp ht
  refine le_antisymm ((limsup_le_limsup ?_).trans_eq hu.limsup_eq) zero_le
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have hp : 0 < t := zero_lt_one.trans_le ht1
  have hN : (sampleBudget dep t : ℝ) ≤ (a+1)*t := by
    rw [add_mul,one_mul]
    exact (Nat.ceil_lt_add_one (mul_nonneg ha hp.le)).le.trans (add_le_add le_rfl ht1)
  rw [← ENNReal.ofReal_div_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hN) hd) hp.le).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),← mul_assoc]
  exact (div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne').mpr
    (by rw [mul_assoc,Real.mul_self_sqrt hp.le])

private theorem rate_le {f g : Time → Fin R → UnifiedSpace H R → ℝ}
    (h : ∀ t i p, f t i p - g t i p ≤ |realized dep la c hk t i kind p - predicted dep la c kn t i kind p|) :
    longRun (pricePrefix f) ≤ longRun (pricePrefix g) := by
  refine le_trans ?_ ((longRun_add_le (pricePrefix g)
    (fun t => ENNReal.ofReal ((kind.weight c : ℝ) * Real.sqrt (sampleBudget dep t)))).trans_eq
    (by rw [noise_vanishes,add_zero]))
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (price_prefix_le dep la c (kind := kind) hk t h) _)

/-- Other charges can depend on the entire trajectory. This permits
replacing the two correlated prices in succession. -/
private theorem swap (price : Time → Fin R → UnifiedSpace H R → ℝ → ℝ)
    (h : ∀ t i p x y, |price t i p x - price t i p y| ≤ |x-y|) :
    longRun (pricePrefix fun t i p => price t i p (realized dep la c hk t i kind p)) =
      longRun (pricePrefix fun t i p => price t i p (predicted dep la c kn t i kind p)) := by
  have hs t i p := abs_sub_le_iff.mp (h t i p (realized dep la c hk t i kind p)
    (predicted dep la c kn t i kind p))
  exact le_antisymm (rate_le dep la c hk kind fun t i p => (hs t i p).1)
    (rate_le dep la c hk kind fun t i p => (hs t i p).2)

/-- A one-Lipschitz prefix price can use the posterior sum in place
of the realized cost of interruptions. Coverage, deadlines and debit
caps may be correlated with the entire sequence of innovations. -/
theorem rate_eq (price : UnifiedSpace H R → Fin R → ℕ → ℝ → ℝ)
    (h : ∀ p i K x y, |price p i K x - price p i K y| ≤ |x-y|) :
    servicePriceRate dep (fun p i K => price p i K ((c.discontinuities : ℝ) *
      internalBreaks (receiverClosed dep la c hk p i) K)) =
      longRun (pricePrefix fun t i p =>
        price p i (speakerSampleCount dep p i t) (predicted dep la c kn t i .interruption p)) := by
  exact swap dep la c hk .interruption
    (fun t i p => price p i (speakerSampleCount dep p i t)) (fun _ i p => h p i _)

/-- Both prices are in units of loss. Retain the compulsory callback
floor and the integer charge for skipped source frames at restarts. -/
def excess (kn : TightKnobs ℝ) (T : Time) (r : Fin R) (p : UnifiedSpace H R)
    (mutes interruptions : ℝ) : ℝ :=
  let w := unifiedWorld dep p
  let K := speakerSampleCount dep p r T
  mutes + interruptions -
    Gap.optimum c.missed c.discontinuities (callbackClosed (w.speaker r)) K +
    c.missed * Gap.skips K ((unifiedTightSolution dep la c kn).plays w la r)

def posteriorExcessRate (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  longRun (pricePrefix fun t i p =>
    excess dep la c kn t i p (predicted dep la c kn t i .mute p)
      (predicted dep la c kn t i .interruption p))

include hk in
/-- Exact receiver contribution removed from betweenLoss. Counting
noise costs zero in the long-run comparison for both terms together.
This leaves the conditional probabilities themselves to be bounded. -/
theorem serviceExcessRate_eq_posterior :
    serviceExcessRate dep la c (kn := kn) = posteriorExcessRate dep la c kn := by
  let f := excess dep la c kn
  let m := fun t i => realized dep la c hk t i .mute
  let d := fun t i => realized dep la c hk t i .interruption
  let q := fun t i => predicted dep la c kn t i .mute
  have h (t : Time) (i : Fin R) (p : UnifiedSpace H R) :
      receiverLossAt dep la c hk p i (speakerSampleCount dep p i t) =
        f t i p (m t i p) (d t i p) := by
    rw [receiverLossAt_price]
    change ((c.missed : ℝ) * _ + c.discontinuities * (_ - 0) - _ + _) = _
    rw [sub_zero]
    rfl
  rw [serviceExcessRate_eq dep la c hk]
  simp only [receiverLossPrefix,h]
  change longRun (pricePrefix fun t i p => f t i p (m t i p) (d t i p)) = _
  refine (swap dep la c hk .mute (fun t i p x => f t i p x (d t i p)) ?_).trans
    (swap dep la c hk .interruption (fun t i p => f t i p (q t i p)) ?_)
  · intro t i p x y
    simp only [f,excess,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,le_refl]
  · intro t i p x y
    simp only [f,excess,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,
      add_sub_add_left_eq_sub,le_refl]

/-- Post only the portion of the queue estimate backed by actual
coverage. The remaining price is a shortfall relative to this amount. -/
def backed (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  backedBreaks (c.missed : ℝ) c.discontinuities
    (AlgConfig.ofDeployment dep).capBlock K (Gap.occurrences K (receiverClosed dep la c hk p r))
    (issuedTotals dep la c hk p r K).breaks

/-- The shortfall survives at full price. The callback relaxation
and the cost of restarting are the same as in the receiver theorem. -/
def service (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) (z : ℝ) : ℝ :=
  let m := (c.missed : ℝ)
  let w := unifiedWorld dep p
  let b := backed dep la c hk p r K
  let missed := Gap.occurrences K (receiverClosed dep la c hk p r)
  min (m * missed + (b + max 0 (z-b)) -
    Gap.optimum m c.discontinuities (callbackClosed (w.speaker r)) K +
    m * Gap.skips K ((S).plays w la r)) (deadlineService dep la c hk p r K)

private theorem service_eq (p : UnifiedSpace H R) (i : Fin R) (K : ℕ) :
    issuedService dep la c hk p i K = service dep la c hk p i K
      ((c.discontinuities : ℝ) * internalBreaks (receiverClosed dep la c hk p i) K) := by
  let e := (c.discontinuities : ℝ) * internalBreaks (receiverClosed dep la c hk p i) K
  let b := backed dep la c hk p i K
  have eq : forecastService dep la c hk p i K =
      receiverLossAt dep la c hk p i K + max 0 (b-e) :=
    sub_eq_iff_eq_add'.mp (forecastService_error dep la c hk p i K)
  have hs (z y : ℝ) : z + max 0 (y-z) = max z y := by
    rw [add_max,add_zero,add_sub_cancel]
  unfold issuedService service
  dsimp only
  rw [eq,receiverLossAt_price]
  congr 1
  change ((c.missed : ℝ) * _ + c.discontinuities * (_ - 0) - _ + _) + max 0 (b-e) =
    _ + (b + max 0 (e-b)) - _ + _
  rw [sub_zero,hs, max_comm b e, ← hs e b]
  unfold e
  ring

/-- The interruption term used by the end-to-end Bellman comparison,
with the posterior shortfall evaluated once per speaker and prefix. -/
def posteriorIssuedRate : ℝ≥0∞ :=
  longRun (pricePrefix fun t i p => service dep la c hk p i (speakerSampleCount dep p i t)
    (predicted dep la c kn t i .interruption p))

theorem issuedServiceRate_eq_posterior :
    issuedServiceRate dep la c hk = posteriorIssuedRate dep la c hk := by
  unfold issuedServiceRate
  rw [show issuedService dep la c hk = _ from funext fun p => funext fun i =>
    funext (service_eq dep la c hk p i)]
  refine rate_eq dep la c hk (service dep la c hk) ?_
  intro p i K x y
  unfold service
  dsimp only
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ (by rw [sub_self,abs_zero]; exact abs_nonneg _))
  rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  · rw [sub_sub_sub_cancel_right]

/-- Remaining overcharge in the same units as the service comparison.
Only positive excess of the backed price over the posterior count matters. -/
def width (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) (z : ℝ) : ℝ :=
  min (max 0 (backed dep la c hk p r K - z)) (deadlineWidth dep la c hk p r K)

def posteriorErrorRate : ℝ≥0∞ :=
  longRun (pricePrefix fun t i p => width dep la c hk p i (speakerSampleCount dep p i t)
    (predicted dep la c kn t i .interruption p))

theorem issuedErrorRate_eq_posterior :
    issuedErrorRate dep la c hk = posteriorErrorRate dep la c hk := by
  have he (p : UnifiedSpace H R) (i : Fin R) (K : ℕ) :
      issuedWidth dep la c hk p i K = width dep la c hk p i K
        ((c.discontinuities : ℝ) * internalBreaks (receiverClosed dep la c hk p i) K) := by
    rw [issuedWidth,forecastService_error]
    rfl
  unfold issuedErrorRate
  rw [show issuedWidth dep la c hk = _ from funext fun p => funext fun i => funext (he p i)]
  refine rate_eq dep la c hk (width dep la c hk) ?_
  intro p i K x y
  unfold width
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ (by rw [sub_self,abs_zero]; exact abs_nonneg _))
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem posteriorIssuedRate_bounds :
    posteriorIssuedRate dep la c hk ∈ Set.Icc (posteriorExcessRate dep la c kn)
      (posteriorExcessRate dep la c kn + posteriorErrorRate dep la c hk) := by
  rw [← serviceExcessRate_eq_posterior dep la c hk]
  rw [← issuedServiceRate_eq_posterior,← issuedErrorRate_eq_posterior]
  exact issuedServiceRate_bounds dep la c hk

end Playback

end Handover
end Unisono.Solutions.Tight.Bellman
