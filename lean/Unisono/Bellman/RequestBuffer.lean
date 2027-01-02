-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.DeadlineBalance
public import Unisono.Bellman.RequestClock
public import Unisono.Bellman.Recovery
public import Unisono.Bellman.RetryWindow
import Unisono.Solutions.Adaptive.UnifiedTightMutes
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# From delivered blocks to windows at the implemented receiver

Shift consecutive capture boundaries by a common lag for each speaker.
Every timely original supplies a complete interpolation interval to each
open request in its interval, including requests near an eviction. Charge
startup and the unfinished tail once. Only unused opportunities enter
the remaining service term alongside the receiver's clock error.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.RequestBuffer
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified
open Supply Supply.Deadline CleanWindows

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "B" => dep.devBlockSize none
local notation "U" => UnifiedSpace H R
local notation "W" => unifiedWorld dep
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "S" => unifiedTightSolution dep la c kn
local notation "E" => Real.exp maxClockLogRate
local notation "gap" => (Real.exp (-maxClockLogRate) * ((B : ℝ) / dep.rate))
local notation "m" => quota dep.rate B
local notation "γ" => fraction dep.rate B

section Retention
variable (p : UnifiedSpace H R) (r : Fin R) (τ : ℝ)
local notation "shift" => lag cfg r τ
local notation "req" => request dep la c hk p r
local notation "held" k:max => AlgState.held (tightHostStateAt dep la c kn (W p) la (dep.host r) (req k))

local notation "atB" => boundary dep p r τ

/-- A complete source block in the receiver's actual cache, with a
known age at this output. No gate, pace or timing assumption. -/
def stored (k : ℕ) : Prop :=
  ∃ b, atB b ≤ ((W p).speaker r).out k ∧ ((W p).speaker r).out k < atB (b+1) ∧ frameHeld (held k) (b*B)

omit pop [DecidableEq H] [Fintype H] in
private theorem gap_pos : 0 < gap :=
  mul_pos (Real.exp_pos _) (div_pos (Nat.cast_pos.mpr (dep.devBlockSize_pos _)) dep.rate_pos)

omit pop [DecidableEq H] [Fintype H] in
private theorem lag_pos (hτ : 0 ≤ τ) : 0 < shift := by
  rw [lag_eq]
  have ht : 0 ≤ (cfg).outBlockDur r :=
    div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  exact add_pos (add_pos_of_pos_of_nonneg (gap_pos dep) hτ)
    (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (dep.speakerLead_pos _) ht))

omit [Fintype H] in
private theorem span (i n : ℕ) :
    (W p).source.capture i + n * gap ≤ (W p).source.capture (i+n*B) := by
  have h := (Tight.unifiedWorld_capture_sub_bounds dep p (Nat.le_add_right i (n*B))).1
  rw [Nat.cast_add,Nat.cast_mul,add_sub_cancel_left] at h
  rw [show (n : ℝ) * gap = Real.exp (-maxClockLogRate) * (n * (B : ℝ) / dep.rate) by ring]
  exact add_le_of_le_sub_left h

omit pop [Fintype H] in
private theorem handed_before {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (n b : ℕ) (hb : b < (σ.states w la n).handedNext) :
    w.source.handed b ≤ σ.eventTime w la n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero b hb)
  | succ n ih =>
    have he := σ.eventTime_mono w la (Nat.le_succ n)
    by_cases h : b < (σ.states w la n).handedNext
    · exact (ih h).trans he
    rcases handedNext_succ σ w la n with h' | ⟨ht,h'⟩
    · rw [h'] at hb
      exact (h hb).elim
    have heq : b = (σ.states w la n).handedNext := by omega
    refine le_trans (le_of_eq ?_) he
    unfold CodedSolution.eventTime
    rw [ht,heq]
    rfl

private theorem retained {b k : ℕ} (hτ : 0 ≤ τ) (hf : fits cfg tp r τ)
    (hu : ((W p).speaker r).out k < atB (b+1)) (ho : ((W p).speaker r).asked (((W p).speaker r).blockOf k) < ((W p).speaker r).out k) :
    ((S).states (W p) la (req k)).handedNext ≤ b + 2*(tp).cacheCap := by
  let n := 2*(tp).cacheCap - 2
  have hs : shift ≤ (n : ℝ) * gap := by
    have h := (Bool.and_eq_true _ _ |>.mp hf).2
    unfold retention supplyDeadline at h
    rw [capBlock_eq,maxClockLogRateK_eq] at h
    change decide (shift ≤ (n : ℝ) * (0 + gap + 0)) = true at h
    exact (by simpa only [zero_add,add_zero,decide_eq_true_eq] using h)
  have hn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp
    (pos_of_mul_pos_left ((lag_pos dep r τ hτ).trans_le hs) (gap_pos dep).le)
  let u := b + 2*(tp).cacheCap
  have hi : (b+1+1)*B + n*B ≤ (u+1)*B-1 := by
    rw [← add_mul,show b+1+1+n = u by unfold u; omega,Nat.add_mul u 1,one_mul]
    have := dep.devBlockSize_pos none
    omega
  have hb : atB (b+1) ≤ (W p).source.handed u :=
    (add_le_add le_rfl hs).trans ((span dep p _ n).trans
      (((W p).source.capture_strictMono.monotone hi).trans ((W p).source.handed_after u)))
  by_contra! h
  have ha := handed_before la (S) (W p) (req k) u h
  have hq := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r (((W p).speaker r).blockOf k))
  have he : (S).eventTime (W p) la (req k) = ((W p).speaker r).asked (((W p).speaker r).blockOf k) := by
    unfold CodedSolution.eventTime
    rw [show earliest (((S).states (W p) la (req k)).toState.key (W p))
      ((S).states (W p) la (req k)).toState.due = some (.asked r (((W p).speaker r).blockOf k)) from hq.2]
    rfl
  exact (ho.trans hu).not_ge (hb.trans (ha.trans_eq he))

private theorem stored_of_timely {b k : ℕ} (hτ : 0 ≤ τ) (hf : fits cfg tp r τ)
    (ht : originalBy dep la c hk r τ p b) (hl : atB b ≤ ((W p).speaker r).out k)
    (hu : ((W p).speaker r).out k < atB (b+1)) (ho : ((W p).speaker r).asked (((W p).speaker r).blockOf k) < ((W p).speaker r).out k) :
    stored dep la c hk p r τ k := by
  have hB := dep.devBlockSize_pos none
  have hv := cutoff_before dep p r τ hl
  have hv' := visible_of_timely dep la c hk r τ p b k
    (timely_of_originalBy dep la c hk r τ p b ht) hv
  have inv := tightHeldInv_run dep la c hk p la (Nat.zero_lt_of_lt r.isLt) (req k)
  refine ⟨b,hl,hu,inv.held_nonEvict (dep.host r) (b*B) ?_ ?_⟩
  · unfold visible at hv'
    rwa [capBlock_eq] at hv'
  rw [capBlock_eq,Nat.mul_div_cancel _ hB]
  exact retained dep la c hk p r τ hτ hf hu ho

/-- All real positions in this nonempty interval pass the same cache
test as the receiver. The interval lies inside a single source block. -/
theorem resampling_window {k : ℕ} (hf : fits cfg tp r τ) (hs : stored dep la c hk p r τ k) :
    ∃ b, atB b ≤ ((W p).speaker r).out k ∧ ((W p).speaker r).out k < atB (b+1) ∧
      let lo := b*B+((tp).lookahead-1)
      let hi := (b+1)*B-(tp).lookahead
      lo ≤ hi ∧ ∀ x : ℝ, x ∈ Set.Icc (lo : ℝ) (hi : ℝ) → candPlayableK (tp).lookahead (held k) x := by
  obtain ⟨b,hl,hu,hh⟩ := hs
  have hB := dep.devBlockSize_pos none
  have hp : 0 < (tp).lookahead := Nat.le_max_left 1 la.val
  have hw := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hf).1
  rw [capBlock_eq] at hw
  have ha := (tightHeldInv_run dep la c hk p la (Nat.zero_lt_of_lt r.isLt) (req k)).held_aligned (dep.host r)
  rw [capBlock_eq] at ha
  obtain ⟨i,hi,hil,hiu⟩ := full_window hB ha (le_refl b) (fun j l u => Nat.le_antisymm u l ▸ hh)
  refine ⟨b,hl,hu,?_⟩
  dsimp only
  refine ⟨by rw [Nat.add_mul,one_mul]; omega,?_⟩
  intro x hx
  refine (Position.span_iff hB ha hp x).mpr ⟨i,hi,?_,?_⟩
  · change ((if i.1 == 0 then 0 else i.1+((tp).lookahead-1) : ℕ) : ℝ) ≤ x
    exact le_trans (Nat.cast_le.mpr (by split <;> omega)) hx.1
  change x ≤ (i.2 : ℝ) - (tp).lookahead
  refine hx.2.trans ?_
  rw [Nat.cast_sub (by rw [Nat.add_mul,one_mul]; omega : (tp).lookahead ≤ (b+1)*B)]
  exact sub_le_sub (Nat.cast_le.mpr hiu) le_rfl

end Retention

section Counts

local notation "period" => (E * ((B : ℝ) / dep.rate))
local notation "fast" => (dep.rate * E)
local notation "freq" => (dep.rate / E / (B : ℝ))

omit pop [DecidableEq H] [Fintype H] in
private theorem quota_le : m ≤ B := Nat.min_le_left ..

omit pop [DecidableEq H] [Fintype H] in
private theorem quota_span : E * ((m : ℝ) / dep.rate) ≤ gap := by
  have hd := dep.rate_pos
  have hg := gap_pos dep
  have hx : (m : ℝ) ≤ gap * dep.rate / E := by
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ gap * dep.rate / E))
    apply Nat.cast_le.mpr
    unfold quota supplyDeadline
    rw [maxClockLogRateK_eq]
    change min B ⌊(0 + gap + 0) * dep.rate / E⌋₊ ≤ _
    rw [zero_add,add_zero]
    exact Nat.min_le_right ..
  rw [← mul_div_assoc,div_le_iff₀ hd,mul_comm]
  exact (le_div_iff₀ (Real.exp_pos _)).mp hx

omit pop [DecidableEq H] [Fintype H] in
private theorem gap_rate : fast * gap = (B : ℝ) := by
  have hd := dep.rate_pos
  rw [Real.exp_neg]
  field_simp

variable (p : UnifiedSpace H R) (r : Fin R) (τ : ℝ)
local notation "dev" => World.speaker (W p) r
local notation "atB" => boundary dep p r τ
local notation "K" => speakerSampleCount dep p r
local notation "closed" => callbackClosed (dev)
local notation "seen" => stored dep la c hk p r τ

omit [Fintype H] in
private theorem boundary_step (b : ℕ) : atB b + gap ≤ atB (b+1) := by
  have h := span dep p ((b+1)*B) 1
  rw [Nat.cast_one,one_mul,← Nat.add_mul] at h
  unfold boundary
  rw [add_right_comm]
  exact add_le_add h le_rfl

omit [Fintype H] in
private theorem count_mono {x y : ℝ} (h : x ≤ y) : K x ≤ K y :=
  Nat.find_min' (exists_out_ge dep p r x) (h.trans (Nat.find_spec (exists_out_ge dep p r y)))

omit [Fintype H] in
private theorem quota_count {x y : ℝ} (hs : (dev).out 0 ≤ x) (hy : x + gap ≤ y) :
    K x + m ≤ K y := by
  have hn := count_mono dep p r ((le_add_of_nonneg_right (gap_pos dep).le).trans hy)
  have hd := dep.rate_pos
  have ho := Nat.find_spec (exists_out_ge dep p r y)
  change y ≤ (dev).out (K y) at ho
  by_contra! h
  have h₁ : (dev).out (K y) < x + E * ((m : ℝ) / dep.rate) := by
    by_cases hz : K x = 0
    · rw [hz,zero_add] at h
      have he := (Tight.unifiedWorld_out_sub_bounds dep p r (Nat.zero_le (K y))).2
      rw [Nat.cast_zero,sub_zero] at he
      have ht := mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right (Nat.cast_lt.mpr h : (K y : ℝ) < m) hd) (Real.exp_pos maxClockLogRate)
      linarith only [hs,he,ht]
    let j := K x - 1
    have hj : j < K x := by unfold j; omega
    have hj' : (dev).out j < x := lt_of_not_ge (Nat.find_min (exists_out_ge dep p r x) hj)
    have he := (Tight.unifiedWorld_out_sub_bounds dep p r (hj.le.trans hn)).2
    have hle : (K y : ℝ) - j ≤ m := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show K y ≤ m+j by unfold j; omega)
    have ht := he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hd.le)
      (Real.exp_pos _).le)
    linarith only [hj',ht]
  exact ho.not_gt (h₁.trans_le ((add_le_add le_rfl (quota_span dep)).trans hy))

/-- The selected block must itself have met the deadline. A repaired
or late original cannot incur another debit. Stop at the same quota
that supplies the long-run lower bound. -/
def selected (k : ℕ) : Prop :=
  ∃ b, atB b ≤ (dev).out k ∧ (dev).out k < atB (b+1) ∧
    inQuota dep.rate B (K (atB b)) k ∧ originalBy dep la c hk r τ p b

/-- No receiver state enters this test. A previous ready packet can
protect the entire interval even if newer headers are unready. -/
def confirmedAt (k : ℕ) : Prop :=
  ∃ b, atB b ≤ (dev).out k ∧ (dev).out k < atB (b+1) ∧ confirmed dep la c hk p r τ b

theorem confirmedAt_fresh {k : ℕ} (ho : ¬ closed k) (hc : confirmedAt dep la c hk p r τ k) :
    fresh dep la c hk p r k = true := by
  obtain ⟨_,hl,hu,hc⟩ := hc
  exact fresh_of_confirmed dep la c hk p r τ hl hu
    (lt_of_not_ge fun he => ho (decide_eq_true he)) hc

local notation "chosen" => selected dep la c hk p r τ

private def paid (n : ℕ) : ℕ :=
  ∑ k ∈ range n, if closed k ∨ seen k ∧ chosen k then 1 else 0
local notation "paidK" => paid dep la c hk p r τ

private theorem paid_mono : Monotone paidK :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

private theorem paid_step {b : ℕ} (hτ : 0 ≤ τ) (hf : fits cfg tp r τ)
    (hs : (dev).out 0 ≤ atB b) (ht : originalBy dep la c hk r τ p b) :
    paidK (K (atB b)) + m ≤ paidK (K (atB (b+1))) := by
  have hn := quota_count dep p r hs (boundary_step dep p r τ b)
  refine le_trans ?_ (paid_mono dep la c hk p r τ hn)
  rw [paid,paid,sum_range_add]
  apply add_le_add le_rfl
  refine le_trans (b := ∑ _ ∈ range m, (1 : ℕ)) (by simp) (sum_le_sum fun i hi => ?_)
  have hl : atB b ≤ (dev).out (K (atB b)+i) :=
    le_trans (Nat.find_spec (exists_out_ge dep p r _))
      ((dev).out_strictMono.monotone (Nat.le_add_right _ _))
  have hu : (dev).out (K (atB b)+i) < atB (b+1) :=
    lt_of_not_ge (Nat.find_min (exists_out_ge dep p r _)
      ((Nat.add_lt_add_left (mem_range.mp hi) _).trans_le hn))
  apply le_of_eq
  symm
  apply ite_eq_left
  apply or_iff_not_imp_left.mpr
  intro ho
  refine ⟨stored_of_timely dep la c hk p r τ hτ hf ht hl hu
    (lt_of_not_ge fun he => ho (decide_eq_true he)),b,hl,hu,?_,ht⟩
  exact decide_eq_true (Nat.add_lt_add_left (mem_range.mp hi) _)

private def lostBefore (n : ℕ) :=
  ∑ b ∈ range n, if originalBy dep la c hk r τ p b then 0 else B
local notation "late" => lostBefore dep la c hk p r τ

omit [Fintype H] in
private theorem start_loss {b : ℕ} (hτ : 0 ≤ τ) (hs : atB b < (dev).out 0) :
    ((b+1 : ℕ) : ℝ) * m ≤ fast * lateStart dep p := by
  have hi := span dep p 0 (b+1)
  rw [zero_add,unifiedWorld_capture_zero,zero_add] at hi
  have ht : ((b+1 : ℕ) : ℝ) * gap ≤ lateStart dep p := by
    refine (hi.trans (le_add_of_nonneg_right (lag_pos dep r τ hτ).le)).trans (hs.le.trans ?_)
    rw [unifiedWorld_out_zero]
    exact (le_max_right (0 : ℝ) _).trans (single_le_sum
      (f := fun j => max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device j)))
      (fun _ _ => le_max_left ..) (mem_univ r))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le))
  rw [mul_left_comm,gap_rate]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (quota_le dep)) (Nat.cast_nonneg _)

private theorem earned (hτ : 0 ≤ τ) (hf : fits cfg tp r τ) (n : ℕ) :
    (n : ℝ) * m ≤ (paidK (K (atB n)) : ℝ) + late n + fast * lateStart dep p := by
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  have hd := dep.rate_pos
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; positivity
  | succ b ih =>
    by_cases hs : (dev).out 0 ≤ atB b
    · have step : paidK (K (atB b)) + late b + m ≤ paidK (K (atB (b+1))) + late (b+1) := by
        have hn := paid_mono dep la c hk p r τ (count_mono dep p r
          ((le_add_of_nonneg_right (gap_pos dep).le).trans (boundary_step dep p r τ b)))
        unfold lostBefore
        rw [sum_range_succ]
        split
        · next ht => have := paid_step dep la c hk p r τ hτ hf hs ht; omega
        · have := quota_le dep
          omega
      have ht := Nat.cast_le (α := ℝ) |>.mpr step
      push_cast at ht ⊢
      linarith only [ih,ht]
    exact (start_loss dep p r τ hτ (lt_of_not_ge hs)).trans (le_add_of_nonneg_left (by positivity))

/-- Discard enough trailing blocks to fit the last shifted boundary,
including when the scoring horizon lands exactly on a capture. -/
private def pad := ⌈lag cfg r τ / period⌉₊ + 1

omit [Fintype H] in
private theorem before_horizon (t : Time) (h : pad dep r τ ≤ blocks dep t) :
    atB (blocks dep t - pad dep r τ) ≤ t := by
  let n := blocks dep t - pad dep r τ
  have hd := dep.rate_pos
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have he : 0 < period := by positivity
  have hp : ((n+1 : ℕ) : ℝ) * period + lag cfg r τ ≤ (blocks dep t : ℝ) * period := by
    let q := ⌈lag cfg r τ / period⌉₊
    have hq := (div_le_iff₀ he).mp (Nat.le_ceil (lag cfg r τ / period))
    have hsum : n+1+q = blocks dep t := by
      change q+1 ≤ blocks dep t at h
      change blocks dep t - (q+1) + 1 + q = _
      omega
    refine (add_le_add le_rfl hq).trans_eq ?_
    rw [← add_mul,← Nat.cast_add,hsum]
  have hb : (blocks dep t : ℝ) ≤ freq * t := by
    have eq : blocks dep t = ⌊freq * t⌋₊ - dep.captureBuffer := by
      unfold blocks supplyPrefix
      rw [maxClockLogRateK_eq]
      rfl
    rw [eq] at h ⊢
    have hx : 0 ≤ freq * t := by
      by_contra! hv
      rw [Nat.floor_of_nonpos hv.le,Nat.zero_sub,pad] at h
      omega
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le hx)
  have ht := (Tight.unifiedWorld_capture_sub_bounds dep p (Nat.zero_le ((n+1)*B))).2
  rw [unifiedWorld_capture_zero,sub_zero,Nat.cast_zero,sub_zero,Nat.cast_mul] at ht
  rw [show E * (((n+1 : ℕ) : ℝ) * (B : ℝ) / dep.rate) = ((n+1 : ℕ) : ℝ) * period by ring] at ht
  refine (add_le_add ht le_rfl).trans (hp.trans ((mul_le_mul_of_nonneg_right hb he.le).trans_eq ?_))
  field_simp

local notation "tail" => pad dep r τ

private theorem earned_prefix (hτ : 0 ≤ τ) (hf : fits cfg tp r τ) (t : Time) :
    (blocks dep t : ℝ) * m ≤ (paidK (K t) : ℝ) + late (blocks dep t) +
      (fast * lateStart dep p + (tail : ℝ) * m) := by
  let n := blocks dep t - tail
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  have hd := dep.rate_pos
  by_cases hp : tail ≤ blocks dep t
  · have hn : paidK (K (atB n)) ≤ paidK (K t) :=
      paid_mono dep la c hk p r τ (count_mono dep p r (before_horizon dep p r τ t hp))
    have hk' : late n ≤ late (blocks dep t) := sum_le_sum_of_subset (range_mono (Nat.sub_le ..))
    have he : blocks dep t = n + tail := (Nat.sub_add_cancel hp).symm
    conv_lhs => rw [he,Nat.cast_add,add_mul]
    rw [← add_assoc]
    exact add_le_add (le_trans (earned dep la c hk p r τ hτ hf n)
      (add_le_add (add_le_add (Nat.cast_le.mpr hn) (Nat.cast_le.mpr hk')) le_rfl)) le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hp))
    (Nat.cast_nonneg _)) ?_
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (by positivity))

end Counts

variable (τs : Fin R → ℝ)

local notation "K" p:max r:max t:max => speakerSampleCount dep p r t
local notation "A" => paid dep la c hk
local notation "L" => Balance.lost dep la c hk τs
local notation "F" => ENNReal.ofReal γ
local notation "fast" => (dep.rate * E)

private def edge (p : U) := ∑ j, (fast * lateStart dep p + (pad dep j (τs j) : ℝ) * m)

omit [DecidableEq H] [Fintype H] [TimingSupport pop] in
private theorem integrable_edge : Integrable (edge dep τs) unifiedMeasure := by
  have := lateStart_integrable dep
  unfold edge
  refine integrable_finsetSum _ fun j _ => ?_
  fun_prop

variable (ht : ∀ j, 0 ≤ τs j) (hf : ∀ j, fits (AlgConfig.ofDeployment dep)
  (tightParamsOfDeployment dep la c kn) j (τs j))

local notation "padCost" r:max p:max =>
  (fast * lateStart dep p + (pad dep r (τs r) : ℝ) * m)

omit [TimingSupport pop] [DecidableEq H] [Fintype H] in
private theorem padCost_nonneg (p : U) (r : Fin R) : 0 ≤ padCost r p := by
  have hd := dep.rate_pos
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  positivity

omit pop [DecidableEq H] [Fintype H] in
private theorem quota_fraction (t : Time) :
    F * ((blocks dep t * B : ℕ) : ℝ≥0∞) = ((blocks dep t * m : ℕ) : ℝ≥0∞) := by
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul
    (show 0 ≤ γ from div_nonneg (Nat.cast_nonneg _) hB.le),Nat.cast_mul,Nat.cast_mul]
  congr 1
  change (m : ℝ) / (B : ℝ) * _ = _
  field_simp

open Unisono.Spec.Streaming.RunMeasurable

/-- Number of open slots with the age-qualified block still in memory. -/
def available (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    stored dep la c hk p r (τs r) k then 1 else 0

local notation "avail" => available dep la c hk τs

private theorem inputs_measurable (r : Fin R) (k : ℕ) :
    Measurable (fun p => fresh dep la c hk p r k) ∧
    MeasurableSet {p | stored dep la c hk p r (τs r) k} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let host := dep.host r
  let st := fun p n => (S).states (W p) la n
  have hw := unifiedWorld_measurableWorld dep
  have hn : Measurable fun p => request dep la c hk p r k := by
    refine Measurable.find (f := fun b p => requestStep dep la c hk p r b)
      (p := fun b p => k ∈ ((W p).speaker r).block b)
      (measurable_requestStep dep la c hk r) ?_ (fun p => ((W p).speaker r).exists_block k)
    intro b
    let bs := dep.devBlockSize (some (dep.device r))
    exact MeasurableSet.const (k ∈ List.range' (b*bs) ((b+1)*bs-b*bs))
  have hs : Measurable (Function.uncurry st) := measurable_from_prod_countable_left fun i =>
    measurable_codedStates_of_world hw (unifiedTightSolution_codedMeasurable dep la c kn) la i
  have hv : Measurable fun p => (st p (request dep la c hk p r k)).views host :=
    (measurable_pi_apply _).comp ((comap_measurable _).fst.comp (measurable_codedState_toState.comp
      (hs.comp (measurable_id.prodMk hn))))
  have ha : Measurable fun p : U => ((W p).speaker r).asked (((W p).speaker r).blockOf k) := by
    refine Measurable.find (f := fun b p => ((W p).speaker r).asked b)
      (p := fun b p => k ∈ ((W p).speaker r).block b) (hw.asked r) ?_
      (fun p => ((W p).speaker r).exists_block k)
    intro b
    let bs := dep.devBlockSize (some (dep.device r))
    exact MeasurableSet.const (k ∈ List.range' (b*bs) ((b+1)*bs-b*bs))
  have hi := measurable_requestInputs cfg tp host ((measurable_tightState cfg tp host).comp hv)
    ((hw.clock_read host).comp (measurable_id.prodMk ha))
  refine ⟨hi.fst,?_⟩
  have hm (b : ℕ) : Measurable fun p => boundary dep p r (τs r) b :=
    (hw.capture _).add_const _
  simp only [stored,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun b => (measurableSet_le (hm b) (hw.out r k)).inter
    ((measurableSet_lt (hw.out r k) (hm (b+1))).inter ?_)
  simp only [frameHeld,List.any_eq_true,List.mem_iff_getElem?,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun iv => MeasurableSet.inter (MeasurableSet.iUnion fun i => ?_)
    (MeasurableSet.const _)
  exact measurableSet_eq_fun (measurable_list_getElem?_const hi.snd.snd.snd i) measurable_const

/-- Open slots with both the reference window and a fresh clock.
The remaining fence, timing and motion checks are separate. -/
def freshAvailable (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if (¬ callbackClosed ((W p).speaker r) k ∧
    stored dep la c hk p r (τs r) k) ∧ fresh dep la c hk p r k then 1 else 0

omit [Fintype H] in
private theorem count_measurable (t : Time) (r : Fin R) (test : ℕ → U → Prop)
    [∀ k p, Decidable (test k p)] (hp : ∀ k, MeasurableSet {p | test k p}) :
    Measurable fun p => ∑ k ∈ range (K p r t), if test k p then 1 else (0 : ℕ) := by
  let f (n : ℕ) (p : U) := ∑ k ∈ range n, if test k p then 1 else (0 : ℕ)
  refine Measurable.find (f := f) (p := fun n p => t ≤ ((W p).speaker r).out n)
    (fun n => Finset.measurable_sum _ fun k _ => ?_) (fun n =>
      measurableSet_le measurable_const ((unifiedWorld_measurableWorld dep).out r n))
    (fun p => exists_out_ge dep p r t)
  exact Measurable.ite (hp k) measurable_const measurable_const

theorem available_measurable (t : Time) (r : Fin R) : Measurable (avail t r) :=
  count_measurable dep t r (fun k p => ¬ callbackClosed ((W p).speaker r) k ∧
    stored dep la c hk p r (τs r) k) fun k =>
    (callbackClosed_set dep r k).compl.inter (inputs_measurable dep la c hk τs r k).2

local notation "usable" => freshAvailable dep la c hk τs

theorem freshAvailable_measurable (t : Time) (r : Fin R) : Measurable (usable t r) := by
  refine count_measurable dep t r (fun k p => (¬ callbackClosed ((W p).speaker r) k ∧
    stored dep la c hk p r (τs r) k) ∧ fresh dep la c hk p r k) ?_
  intro k
  obtain ⟨hf,hs⟩ := inputs_measurable dep la c hk τs r k
  exact ((callbackClosed_set dep r k).compl.inter hs).inter (measurableSet_eq_fun hf measurable_const)

def selectedSlots (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k then 1 else 0

/-- Upper bound on selected slots lost to stale synchronization,
from the sender's readiness and the direct channel alone. -/
def unconfirmed (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    selected dep la c hk p r (τs r) k ∧ ¬ confirmedAt dep la c hk p r (τs r) k then 1 else 0

def unconfirmedRate := longRun fun t => Erasure.expectedCount (unconfirmed dep la c hk τs t)

local notation "cohort" => selectedSlots dep la c hk τs

private abbrev unitMiss (w : Weights) : Weights := {w with missed := 1}
local notation "oneCost" => unitMiss c
local notation "avg" => (R : ℝ≥0∞)⁻¹
local notation "erased" => callbackValue dep oneCost

private theorem paid_split (t : Time) (j : Fin R) (p : U) :
    (A p j (τs j) (K p j t) : ℝ≥0∞) = (cohort t j p : ℝ≥0∞) +
      ENNReal.ofReal (Gap.optimum (oneCost).missed (callbackClosed ((W p).speaker j)) (K p j t)) := by
  rw [paid,selectedSlots,Gap.optimum,Gap.occurrences,show (oneCost).missed = 1 by rfl,NNReal.coe_one,one_mul,
    ENNReal.ofReal_sum_of_nonneg (by intro k _; split <;> norm_num),
    Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hc : callbackClosed ((W p).speaker j) k
  · simp [hc]
  simp [hc]

variable (hR : 0 < R) (hb : tightFreshAudioBudgetOk dep la c kn)
local notation "original" => Direct.lateFrames dep la c hk τs
local notation "wire" => Direct.fixedDebit dep τs
local notation "slow" => ENNReal.ofReal (dep.rate / E)

local notation "closedAt" t:max j:max p:max => ENNReal.ofReal
  (Gap.optimum (Weights.missed oneCost) (callbackClosed (World.speaker (W p) j)) (K p j t))
local notation "edgeAt" j:max p:max => ENNReal.ofReal (padCost j p)

include ht hf in
private theorem selected_quota (t : Time) (j : Fin R) (p : U) :
    ((blocks dep t * m : ℕ) : ℝ≥0∞) ≤
      (cohort t j p : ℝ≥0∞) + closedAt t j p + (original t j p : ℝ≥0∞) + edgeAt j p := by
  have he := earned_prefix dep la c hk p j (τs j) (ht j) (hf j) t
  change (blocks dep t : ℝ) * m ≤ (A p j (τs j) (K p j t) : ℝ) + original t j p +
    padCost j p at he
  have h := ENNReal.ofReal_le_ofReal he
  rw [← Nat.cast_mul,ENNReal.ofReal_add (add_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) (padCost_nonneg dep τs p j),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
  simpa only [ENNReal.ofReal_natCast,paid_split dep la c hk τs] using h

omit [Fintype H] in
include hR in
/-- Convert a per-speaker quota to a long-run room rate. The charge
may combine wire delays and stale slots before taking expectations. -/
private theorem rate_of_quota {a : Fin R → ℝ}
    (ha : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j))
    (o : Time → Fin R → U → ℕ) (q : Time → Fin R → U → ℝ≥0∞) {x : ℝ≥0∞}
    (hq : ∀ t, Measurable (roomMean (q t)))
    (hcost : longRun (fun t => ∫⁻ p, roomMean (q t) p ∂unifiedMeasure) ≤ x)
    (hpay : ∀ t j p, ((blocks dep t * m : ℕ) : ℝ≥0∞) ≤
      (o t j p : ℝ≥0∞) + closedAt t j p + q t j p + edgeAt j p) :
    F * slow ≤ frameRate o + (ENNReal.ofReal (Callback.erasureLimit dep a) + x) := by
  let e := fun p => avg * ENNReal.ofReal (edge dep τs p)
  have hi := integrable_edge dep τs
  have hm : AEMeasurable e unifiedMeasure := aemeasurable_const.mul
    (ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable)
  have hn : avg ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne')
  have he : (∫⁻ p, e p ∂unifiedMeasure) ≠ ⊤ := by
    unfold e
    rw [lintegral_const_mul' _ _ hn]
    exact ENNReal.mul_ne_top hn hi.lintegral_lt_top.ne
  let err := fun t => (∫⁻ p, erased t p ∂unifiedMeasure) +
    (∫⁻ p, roomMean (q t) p ∂unifiedMeasure) + ∫⁻ p, e p ∂unifiedMeasure
  let δ := ENNReal.ofReal (Callback.erasureLimit dep a) + x
  have hx : longRun err ≤ δ := by
    have h₁ := Callback.callbackValue_rate dep oneCost hR ha
    refine (Callback.drop_constant (b := fun t => (∫⁻ p, erased t p ∂unifiedMeasure) +
      (∫⁻ p, roomMean (q t) p ∂unifiedMeasure)) he (fun _ => le_rfl)).trans ?_
    simpa only [δ,Callback.erasureLimit,Callback.creditLimit,NNReal.coe_one] using
      (longRun_add_le _ _).trans (add_le_add h₁ hcost)
  by_cases hd : δ = ⊤
  · change _ ≤ frameRate o + δ
    rw [hd,add_top]
    exact le_top
  have hg := Balance.fraction_rate dep oneCost γ hR
  simp only [Balance.unitPrice,ENNReal.coe_one,one_mul] at hg
  refine hg.trans (transfer_margin hd hx fun t => ?_)
  unfold err Erasure.expectedCount
  rw [← add_assoc,← add_assoc,← lintegral_add_right _ (measurable_callbackValue dep oneCost t),
    ← lintegral_add_right _ (hq t),
    ← lintegral_add_right' _ hm]
  refine lintegral_mono fun p => ?_
  unfold roomMean callbackValue Balance.source e edge
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => padCost_nonneg dep τs p j),
    Nat.cast_sum, mul_left_comm, ← mul_add, ← mul_add, ← mul_add, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  rw [quota_fraction]
  exact hpay t j p

include ht hf hR hb in
/-- Unconditional lower bound on open slots with a full resampling
window, averaged over the room. No controller performance hypothesis. -/
theorem selected_rate {a : Fin R → ℝ}
    (ha : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j)) :
    F * slow ≤ frameRate cohort + (ENNReal.ofReal (Callback.erasureLimit dep a) + wire) := by
  exact rate_of_quota dep c τs hR ha cohort
    (fun t j p => (original t j p : ℝ≥0∞)) (Direct.late_measurable dep la c hk τs hb)
    (Direct.late_rate dep la c hk τs hb).le (selected_quota dep la c hk τs ht hf)

include ht hf hR hb in
theorem available_rate {a : Fin R → ℝ}
    (ha : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j)) :
    F * slow ≤ frameRate avail + (ENNReal.ofReal (Callback.erasureLimit dep a) + wire) := by
  refine (selected_rate dep la c hk τs ht hf hR hb ha).trans (add_le_add ?_ le_rfl)
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (Erasure.count_mono fun r p => ?_) _)
  unfold selectedSlots available
  refine sum_le_sum fun k _ => ?_
  split
  · next h => rw [ite_eq_left ⟨h.1,h.2.1⟩]
  · exact Nat.zero_le _

/-- A stale clock can remove only a slot with no recent timely
admission. The channel and the receiver can be arbitrarily dependent. -/
theorem selected_le_fresh_add_unconfirmed (t : Time) (r : Fin R) (p : U) :
    cohort t r p ≤ usable t r p + unconfirmed dep la c hk τs t r p := by
  rw [selectedSlots,freshAvailable,unconfirmed,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  split
  · next h =>
      by_cases hx : confirmedAt dep la c hk p r (τs r) k
      · rw [ite_eq_left ⟨⟨h.1,h.2.1⟩,confirmedAt_fresh dep la c hk p r (τs r) h.1 hx⟩]
        exact Nat.le_add_right _ _
      have hg := And.intro h.1 (And.intro h.2.2 hx)
      rw [ite_eq_left hg]
      exact Nat.le_add_left _ _
  exact Nat.zero_le _

theorem selected_rate_le_fresh :
    frameRate cohort ≤ frameRate usable + unconfirmedRate dep la c hk τs := by
  by_cases he : unconfirmedRate dep la c hk τs = ⊤
  · rw [he,add_top]
    exact le_top
  apply transfer_margin he (le_refl (unconfirmedRate dep la c hk τs))
  intro t
  exact (Erasure.count_mono (selected_le_fresh_add_unconfirmed dep la c hk τs t)).trans_eq
    (Erasure.expected_add (f := usable t)
      (fun r => (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
        (freshAvailable_measurable dep la c hk τs t r)) (unconfirmed dep la c hk τs t))

section Service

local notation "skips" => skipPrefix dep la c (kn := kn)
local notation "miss" => (c.missed : ℝ)
local notation "unitP" => Balance.unitPrice R c
local notation "service" => serviceExcess dep la c (kn := kn)
local notation "issued" => Balance.issued dep la c hk

/-- An open slot for which the reference block was in cache but no
audio played. An alternative position may violate a guard or speed limit.
This is a residual to bound, not a claim that playback was possible. -/
def unused (p : U) (r : Fin R) (n : ℕ) :=
  ∑ k ∈ range n, if ¬ callbackClosed ((W p).speaker r) k ∧
    (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
    (if fresh dep la c hk p r k then receiverClosed dep la c hk p r k = true
      else ¬ confirmedAt dep la c hk p r (τs r) k) then 1 else (0 : ℕ)

private theorem stale_closed (p : U) (r : Fin R) (k : ℕ)
    (hf : ¬ fresh dep la c hk p r k) : receiverClosed dep la c hk p r k = true := by
  rw [receiverClosed_iff]
  cases hx : (S).plays (W p) la r k with
  | none => rfl
  | some x =>
    obtain ⟨b,n,he,hb,hn,hfresh,_⟩ :=
      unifiedTightSolution_plays_guard dep la c kn (w := W p) rfl r hx
    have hm := ((W p).speaker r).mem_blockOf k
    have heq : b = ((W p).speaker r).blockOf k := le_antisymm
      (Adaptive.block_le hb hm le_rfl) (Adaptive.block_le hm hb le_rfl)
    subst heq
    have hq := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r
      (((W p).speaker r).blockOf k))
    have en : n = request dep la c hk p r k := Adaptive.asked_step_eq (S) (W p) la hn he hq.1 hq.2
    subst n
    exact (hf hfresh).elim

/-- Both branches together count exactly the silent selected slots.
Missing confirmation alone never charges a slot that still played. -/
theorem unused_eq (p : U) (r : Fin R) (n : ℕ) :
    unused dep la c hk τs p r n =
      ∑ k ∈ range n, if ¬ callbackClosed ((W p).speaker r) k ∧
        (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
        receiverClosed dep la c hk p r k then 1 else 0 := by
  unfold unused
  refine sum_congr rfl fun k _ => ?_
  by_cases hc : callbackClosed ((W p).speaker r) k
  · simp only [hc,not_true_eq_false,false_and]
  by_cases hf : fresh dep la c hk p r k
  · simp only [hf,↓reduceIte]
  have hu := mt (confirmedAt_fresh dep la c hk p r (τs r) hc) hf
  simp only [ite_eq_right hf,hu,not_false_eq_true,stale_closed dep la c hk p r k hf]

/-- Selected silent opportunities caused by an expired or missing
clock, using the receiver's state at the request event. -/
def staleSlots (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
      ¬ fresh dep la c hk p r k then 1 else 0

/-- Selected silent opportunities with a fresh clock. Timing fences,
motion constraints and restart decisions are still charged here. -/
def freshIdle (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
      fresh dep la c hk p r k ∧ receiverClosed dep la c hk p r k then 1 else 0

/-- Timely, fresh cache slots inside the disjoint delivery quotas.
These are exactly the slots tested by `freshIdle` before looking at playback. -/
def selectedFresh (t : Time) (r : Fin R) (p : U) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
      fresh dep la c hk p r k then 1 else 0

/-- Fresh opportunities left unused under a proposed set of issues.
A late callback cannot count as a fresh opportunity. -/
def idleFor (t : Time) (p : U) (x : Fin R → ℕ → Bool) (r : Fin R) : ℕ :=
  ∑ k ∈ range (K p r t), if ¬ callbackClosed ((W p).speaker r) k ∧
    (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
      fresh dep la c hk p r k ∧ ¬ x r k then 1 else 0

/-- Fresh selected slots where the input history alone has yet to
certify a command. This can overcount actual unused slots. -/
def unconfirmedFresh (t : Time) (r : Fin R) (p : U) : ℕ :=
  idleFor dep la c hk τs t p (Service.forcedAt dep la c hk p) r

theorem freshIdle_le (t : Time) (r : Fin R) (p : U) :
    freshIdle dep la c hk τs t r p ≤ unconfirmedFresh dep la c hk τs t r p := by
  unfold freshIdle unconfirmedFresh idleFor
  refine sum_le_sum fun k _ => ?_
  split
  next h =>
    have hn := (receiverClosed_iff dep la c hk p r k).mp h.2.2.2
    rw [commandPosition_played dep la c hk p r k,ite_eq_right h.1] at hn
    have hu : ¬ Service.forcedAt dep la c hk p r k := by
      intro hf
      have he := Service.forcedAt_command dep la c hk p r k hf
      rw [hn] at he
      contradiction
    exact le_of_eq (ite_eq_left ⟨h.1,h.2.1,h.2.2.1,hu⟩).symm
  · exact Nat.zero_le _

local notation "stale" => staleSlots dep la c hk τs
local notation "rest" => freshIdle dep la c hk τs

/-- Every fresh slot in the delivery quota is either rendered or
counted in the controller's unused opportunities. Closed callbacks
are excluded before applying this split. -/
theorem selectedFresh_le_played (t : Time) (r : Fin R) (p : U) :
    (selectedFresh dep la c hk τs t r p : ℝ) ≤
      covered (mask dep la c hk false p r) (K p r t) + (rest t r p : ℝ) := by
  simp only [selectedFresh,covered,mask,Bool.false_eq_true,↓reduceIte,Gap.occurrences,freshIdle,
    Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  split
  next h =>
    simp only [h.1,h.2.1,h.2.2,true_and]
    cases receiverClosed dep la c hk p r k <;> norm_num
  next =>
    rw [Nat.cast_zero]
    exact add_nonneg (by split <;> norm_num) (Nat.cast_nonneg _)

theorem unused_split (t : Time) (r : Fin R) (p : U) :
    unused dep la c hk τs p r (K p r t) = rest t r p + stale t r p := by
  rw [unused_eq,freshIdle,staleSlots,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : fresh dep la c hk p r k
  · simp only [h,true_and,not_true_eq_false,and_false,↓reduceIte,add_zero]
  simp only [h,Bool.false_eq_true,and_false,↓reduceIte,not_false_eq_true,and_true,zero_add,
    stale_closed dep la c hk p r k h]

include hb in
private theorem selected_measurable (r : Fin R) (k : ℕ) :
    MeasurableSet {p | selected dep la c hk p r (τs r) k} := by
  have hw := unifiedWorld_measurableWorld dep
  have hm (b : ℕ) : Measurable fun p => boundary dep p r (τs r) b :=
    (hw.capture _).add_const _
  simp only [selected,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun b => (measurableSet_le (hm b) (hw.out r k)).inter
    ((measurableSet_lt (hw.out r k) (hm (b+1))).inter (MeasurableSet.inter ?_
      (Direct.originalBy_measurable dep la c hk r (τs r) b hb)))
  have hc : Measurable fun p => K p r (boundary dep p r (τs r) b) :=
    Measurable.find (f := fun n (_ : U) => n)
      (p := fun n p => boundary dep p r (τs r) b ≤ ((W p).speaker r).out n)
      (fun _ => measurable_const) (fun n => measurableSet_le (hm b) (hw.out r n))
      (fun p => exists_out_ge dep p r _)
  exact measurableSet_eq_fun
    ((measurable_of_countable (fun n => inQuota dep.rate B n k)).comp hc) measurable_const

include hb in
private theorem stale_measurable (t : Time) (r : Fin R) : Measurable (stale t r) := by
  refine count_measurable dep t r (fun k p => ¬ callbackClosed ((W p).speaker r) k ∧
    (stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k) ∧
      ¬ fresh dep la c hk p r k) ?_
  intro k
  obtain ⟨hf',hs⟩ := inputs_measurable dep la c hk τs r k
  exact (callbackClosed_set dep r k).compl.inter
    ((hs.inter (selected_measurable dep la c hk τs hb r k)).inter
      (measurableSet_eq_fun hf' measurable_const).compl)

theorem stale_le_unconfirmed (t : Time) (r : Fin R) (p : U) :
    stale t r p ≤ unconfirmed dep la c hk τs t r p := by
  unfold staleSlots unconfirmed
  refine sum_le_sum fun k _ => ?_
  split
  · next h =>
    have hn := mt (confirmedAt_fresh dep la c hk p r (τs r) h.1) h.2.2
    exact le_of_eq (ite_eq_left ⟨h.1,h.2.1.2,hn⟩).symm
  exact Nat.zero_le _

/-- Total unused opportunities on this trajectory across all speakers. -/
def idle (t : Time) (p : U) := ∑ r, unused dep la c hk τs p r (K p r t)
local notation "idleK" => idle dep la c hk τs

private theorem count_loss (p : U) (r : Fin R) (n : ℕ) :
    opportunityLoss dep la c hk p r n + miss * (A p r (τs r) n : ℝ) ≤
      miss * n + miss * (unused dep la c hk τs p r n : ℝ) := by
  rw [opportunityLoss,Gap.optimum,Gap.optimum,← mul_sub,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg
  rw [Gap.occurrences,Gap.occurrences,paid,unused_eq,Nat.cast_sum,Nat.cast_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  have he : (n : ℝ) = ∑ _ ∈ range n, (1 : ℝ) := by simp
  conv_rhs => lhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases hc : callbackClosed ((W p).speaker r) k
  · cases receiverClosed dep la c hk p r k <;> norm_num [hc]
  by_cases hs : stored dep la c hk p r (τs r) k ∧ selected dep la c hk p r (τs r) k <;>
    cases receiverClosed dep la c hk p r k <;> norm_num [hc,hs]

/-- A command on an erased slot is still a command. The forced part
of a late callback has already been removed from opportunityLoss. -/
private theorem loss_commands (t : Time) (p : U) (r : Fin R) :
    opportunityLoss dep la c hk p r (K p r t) + miss * commands dep la c hk t r p ≤
      miss * K p r t := by
  refine (add_le_add (sub_nonneg.mp (issuedBill_bounds dep la c hk p r (K p r t)).1)
    le_rfl).trans_eq ?_
  rw [issuedBill_eq, Gap.optimum, ← mul_add, Gap.occurrences, commands, Nat.cast_sum,
    ← sum_add_distrib]
  refine congrArg (miss * ·) ?_
  refine Eq.trans (sum_congr rfl (g := fun _ => (1 : ℝ)) fun k _ => ?_) (by simp)
  cases hs : commandState dep la c hk p r (k+1) <;> norm_num [mask,hs]

/-- Each speaker finances at most its own quota on the common source
prefix, even if its output clock runs faster than the capture clock. -/
def demandAt (t : Time) (r : Fin R) (p : U) :=
  demand m (blocks dep t) (commands dep la c hk t r p) (original t r p)
    (unused dep la c hk τs p r (K p r t))

def target (t : Time) (p : U) := ∑ r, demandAt dep la c hk τs t r p
local notation "ref" => target dep la c hk τs
include ht hf in
private theorem demand_paid (t : Time) (p : U) (r : Fin R) :
    opportunityLoss dep la c hk p r (K p r t) + miss * commands dep la c hk t r p +
        miss * ((blocks dep t * m : ℕ) : ℝ) ≤
      miss * K p r t + miss * padCost r p + miss * demandAt dep la c hk τs t r p := by
  have hn := mul_nonneg c.missed.coe_nonneg (padCost_nonneg dep τs p r)
  rw [demandAt,demand]
  rcases le_total (blocks dep t*m)
      (commands dep la c hk t r p + original t r p + unused dep la c hk τs p r (K p r t)) with h|h
  · rw [min_eq_left h]
    exact add_le_add ((loss_commands dep la c hk t p r).trans (le_add_of_nonneg_right hn)) le_rfl
  rw [min_eq_right h,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  have he := earned_prefix dep la c hk p r (τs r) (ht r) (hf r) t
  change (blocks dep t : ℝ) * m ≤ (A p r (τs r) (K p r t) : ℝ) + original t r p +
    padCost r p at he
  linarith only [count_loss dep la c hk τs p r (K p r t),
    mul_le_mul_of_nonneg_left he c.missed.coe_nonneg]

include ht hf in
private theorem payment (t : Time) (p : U) :
    service t p + unitP * (issued t p : ℝ≥0∞) + F * (unitP * (Balance.source dep t p : ℝ≥0∞)) ≤
      unitP * (Balance.slots dep t p : ℝ≥0∞) + unitP * ENNReal.ofReal (edge dep τs p) +
        unitP * (ref t p : ℝ≥0∞) + skips t p := by
  have hq := quota_fraction dep t
  rw [mul_left_comm F,serviceExcess_eq dep la c hk,receiverLossPrefix,Balance.unitPrice,
    Balance.issued,Balance.source,Balance.slots,target,edge,skipPrefix,mul_comm (c.missed : ℝ≥0∞) avg,
    ENNReal.ofReal_sum_of_nonneg (fun r _ => padCost_nonneg dep τs p r)]
  simp only [Nat.cast_sum,mul_assoc,← mul_add,Finset.mul_sum _ _ (c.missed : ℝ≥0∞),
    Finset.mul_sum _ _ F,hq,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  let n := K p r t
  let s := miss * Gap.skips n ((S).plays (W p) la r)
  have hs : 0 ≤ s := mul_nonneg c.missed.coe_nonneg
    (sum_nonneg fun _ _ => by split <;> positivity)
  have hm (i : ℕ) : 0 ≤ miss * i := mul_nonneg c.missed.coe_nonneg (Nat.cast_nonneg _)
  have hd := mul_nonneg c.missed.coe_nonneg (padCost_nonneg dep τs p r)
  have he : receiverLossAt dep la c hk p r n + miss * commands dep la c hk t r p +
      miss * ((blocks dep t * m : ℕ) : ℝ) ≤
      miss * n + miss * padCost r p + miss * demandAt dep la c hk τs t r p + s := by
    rw [receiverLossAt,add_right_comm _ s,add_right_comm _ s]
    exact add_le_add (demand_paid dep la c hk τs ht hf t p r) le_rfl
  have hx := ENNReal.ofReal_le_ofReal he
  simp only [ENNReal.ofReal_add (receiverLossAt_nonneg dep la c hk p r n) (hm _),
    ENNReal.ofReal_add (add_nonneg (receiverLossAt_nonneg dep la c hk p r n) (hm _)) (hm _),
    ENNReal.ofReal_add (add_nonneg (add_nonneg (hm n) hd) (hm _)) hs,
    ENNReal.ofReal_add (add_nonneg (hm n) hd) (hm _), ENNReal.ofReal_add (hm n) hd,
    ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast] at hx
  rw [mul_add (c.missed : ℝ≥0∞) _ (demandAt dep la c hk τs t r p : ℝ≥0∞),mul_add]
  simpa only [mul_assoc] using hx

variable (cuts : Fin R → Transit.Gates ℝ)
local notation "bill" => Balance.wireBill dep la c hk τs cuts
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "rise" h:max => ENNReal.ofReal
  (Unisono.Solutions.Adaptive.UnifiedTightWindowKernel.switchRate cfg tp h)
local notation "joint" => Balance.jointRate dep la c hk τs cuts ref

/-- The path is fully paid above the last wire cutoff. Its capped
quota stays in the same room balance, with no additional probe bill. -/
def freshTarget (t : Time) (p : U) : ℕ :=
  ∑ j, afterProbes (decide (ProbeGrid.covered dep j (cuts j).longest p)) m (blocks dep t)
    (commands dep la c hk t j p) (original t j p) (rest t j p) (stale t j p)

def exposed (t : Time) (j : Fin R) (p : U) : ℕ :=
  if ProbeGrid.covered dep j (cuts j).longest p then 0 else stale t j p

include hb in
private theorem exposed_measurable (t : Time) (j : Fin R) :
    Measurable (exposed dep la c hk τs cuts t j) :=
  Measurable.ite (ProbeGrid.covered_measurable dep j _) measurable_const
    (stale_measurable dep la c hk τs hb t j)

local notation "wireAt" t:max => blockPrice dep (Direct.chosen dep la c hk τs cuts) t

private theorem full_quota (t : Time) (j : Fin R) (p : U)
    (hg : ProbeGrid.covered dep j (cuts j).longest p) :
    ((blocks dep t * m : ℕ) : ℝ≥0∞) ≤ (wireAt t) j p := by
  rw [blockPrice]
  have he (k : ℕ) : Direct.chosen dep la c hk τs cuts j k p = 1 :=
    Direct.wireCharge_full dep j (τs j) k _ _ p hg.1 hg.2
  simp only [he,sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_mul]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ (quota_le dep)).trans_eq (Nat.mul_comm ..))

theorem selected_split (t : Time) (j : Fin R) (p : U) :
    cohort t j p = selectedFresh dep la c hk τs t j p + stale t j p := by
  rw [selectedSlots,selectedFresh,staleSlots,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : fresh dep la c hk p j k
  · simp only [h,and_true,not_true_eq_false,and_false,↓reduceIte,add_zero]
  · simp only [h,Bool.false_eq_true,and_false,not_false_eq_true,and_true,↓reduceIte,zero_add]

theorem selectedFresh_rate_le :
    frameRate (selectedFresh dep la c hk τs) ≤ frameRate usable := by
  refine liminf_le_liminf (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (Erasure.count_mono fun j p => ?_) _)
  rw [selectedFresh,freshAvailable]
  refine sum_le_sum fun k _ => ?_
  split
  · next h => rw [ite_eq_left ⟨⟨h.1,h.2.1.1⟩,h.2.2⟩]
  · exact Nat.zero_le _

include ht hf hR hb in
/-- Count fresh cache opportunities and charge wire exposure
and stale slots together. A fully paid route has no further
stale charge. No playback or service hypothesis enters this rate. -/
theorem selectedFresh_rate {a : Fin R → ℝ}
    (ha : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j)) :
    F * slow ≤ frameRate (selectedFresh dep la c hk τs) + (ENNReal.ofReal (Callback.erasureLimit dep a) +
      (Direct.wireDebit dep τs cuts +
        longRun (fun t => Erasure.expectedCount (exposed dep la c hk τs cuts t)))) := by
  let q := fun t j p => (wireAt t) j p + (exposed dep la c hk τs cuts t j p : ℝ≥0∞)
  have split (t : Time) : roomMean (q t) = fun p => roomMean (wireAt t) p +
      roomMean (fun j v => (exposed dep la c hk τs cuts t j v : ℝ≥0∞)) p := by
    funext p
    rw [roomMean,roomMean,roomMean]
    simp only [q,sum_add_distrib,mul_add]
  refine rate_of_quota dep c τs hR ha (selectedFresh dep la c hk τs) q ?_ ?_ ?_
  · intro t
    rw [split]
    exact (Direct.measurable_wireBill dep la c hk τs cuts t).add
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
          (exposed_measurable dep la c hk τs hb cuts t j)))
  · simp_rw [split,lintegral_add_left (Direct.measurable_wireBill dep la c hk τs cuts _)]
    rw [← Direct.wire_rate dep la c hk τs hb cuts]
    exact longRun_add_le _ _
  intro t j p
  dsimp only [q]
  by_cases hg : ProbeGrid.covered dep j (cuts j).longest p
  · exact (full_quota dep la c hk τs cuts t j p hg).trans
      (le_add_right (le_add_left (le_add_right le_rfl)))
  rw [exposed,ite_eq_right hg]
  refine (selected_quota dep la c hk τs ht hf t j p).trans (add_le_add ?_ le_rfl)
  rw [← add_assoc,add_right_comm _ ((wireAt t) j p),add_right_comm _ (closedAt t j p) (stale t j p : ℝ≥0∞)]
  refine add_le_add (add_le_add ?_ le_rfl) (Direct.late_le_wire dep la c hk τs hb cuts t j p)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (selected_split dep la c hk τs t j p).le

include ht hf hR hb in
theorem fresh_exposed_rate {a : Fin R → ℝ}
    (ha : ∀ j, a j ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead j)) :
    F * slow ≤ frameRate usable + (ENNReal.ofReal (Callback.erasureLimit dep a) +
      (Direct.wireDebit dep τs cuts +
        longRun (fun t => Erasure.expectedCount (exposed dep la c hk τs cuts t)))) :=
  (selectedFresh_rate dep la c hk τs ht hf hR hb cuts ha).trans
    (add_le_add (selectedFresh_rate_le dep la c hk τs) le_rfl)

private theorem target_le_fresh (t : Time) (p : U) :
    ref t p ≤ freshTarget dep la c hk τs cuts t p + ∑ j, exposed dep la c hk τs cuts t j p := by
  rw [target,freshTarget,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [demandAt,unused_split,afterProbes,exposed,demand,demand]
  by_cases hg : ProbeGrid.covered dep j (cuts j).longest p
  · simp only [hg,decide_true,ite_true,add_zero,le_refl]
  simp only [hg,decide_false,Bool.false_eq_true,ite_false]
  omega

include hb in
theorem joint_le_fresh (clock : Time → U → ℝ≥0∞) (h : ℝ) :
    joint clock h ≤ Balance.jointRate dep la c hk τs cuts
      (freshTarget dep la c hk τs cuts) clock h +
        c.missed * longRun (fun t => Erasure.expectedCount (exposed dep la c hk τs cuts t)) :=
  Balance.jointRate_split dep la c hk τs cuts ref clock h _ _
    (exposed_measurable dep la c hk τs hb cuts) (target_le_fresh dep la c hk τs cuts)

include hb in
/-- Separate timing leaves only the stale slots on the unpaid routes
and the fresh service balance before any buffer adjustment. -/
theorem before_le_fresh :
    Balance.beforeRate dep la c hk τs cuts ref ≤ Balance.beforeRate dep la c hk τs cuts
      (freshTarget dep la c hk τs cuts) +
        c.missed * longRun (fun t => Erasure.expectedCount (exposed dep la c hk τs cuts t)) :=
  Balance.beforeRate_split dep la c hk τs cuts ref _ _
    (exposed_measurable dep la c hk τs hb cuts) (target_le_fresh dep la c hk τs cuts)

include hb in
private theorem quota_cost_le (t : Time) (p : U) (ns vs : Fin R → ℕ) (x : ℝ≥0∞) :
    unitP * ((∑ j, afterProbes (decide (ProbeGrid.covered dep j (cuts j).longest p)) m
      (blocks dep t) (ns j) (original t j p) (vs j) (stale t j p) : ℕ) : ℝ≥0∞) +
      x - unitP * ((∑ j, ns j : ℕ) : ℝ≥0∞) - bill t p ≤
      unitP * (∑ j, if ProbeGrid.covered dep j (cuts j).longest p then 0 else (vs j : ℝ≥0∞)) + x := by
  rw [tsub_le_iff_right,tsub_le_iff_right,
    add_right_comm _ x,add_right_comm _ x]
  refine add_le_add ?_ le_rfl
  rw [Balance.wireBill,roomMean,Balance.unitPrice,← mul_assoc,← mul_add,← mul_add]
  refine mul_le_mul_right ?_ _
  rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [afterProbes,demand]
  by_cases hg : ProbeGrid.covered dep j (cuts j).longest p
  · refine le_trans (Nat.cast_le.mpr (min_le_left ..)) (le_add_right (le_add_left ?_))
    exact full_quota dep la c hk τs cuts t j p hg
  simp only [hg,decide_false,Bool.false_eq_true,ite_false]
  refine le_trans (Nat.cast_le.mpr (min_le_right ..)) ?_
  rw [Nat.cast_add,Nat.cast_add,add_comm,add_comm (ns j : ℝ≥0∞),← add_assoc]
  exact add_le_add (add_le_add le_rfl (Direct.late_le_wire dep la c hk τs hb cuts t j p)) le_rfl

include hb in
/-- The price left in the joint term after the probe split is bounded
by timing and fresh idle on the unpaid paths alone. The actual balance
also retains all surplus credit, including from the fully paid paths. -/
theorem freshBefore_le (clock : Time → U → ℝ≥0∞) (t : ℝ) (p : U) :
    Balance.jointBefore dep la c hk τs cuts (freshTarget dep la c hk τs cuts) clock t p ≤
      unitP * (∑ j, if ProbeGrid.covered dep j (cuts j).longest p then 0
        else (rest t j p : ℝ≥0∞)) + clock t p := by
  exact quota_cost_le dep la c hk τs hb cuts t p
    (fun j => commands dep la c hk t j p) (fun j => rest t j p) (clock t p)

include hb in
/-- With timing priced separately, service can only cost an unused
fresh opportunity on a route that was not already paid in full. The
actual shortfall retains surplus delivery and delay-increase credits. -/
theorem freshRate_le (h : Time) :
    Balance.rate dep la c hk τs cuts (freshTarget dep la c hk τs cuts) h ≤
      longRun fun t => ∫⁻ p, unitP * (∑ j, if ProbeGrid.covered dep j (cuts j).longest p
        then 0 else (rest t j p : ℝ≥0∞)) ∂unifiedMeasure := by
  rw [← Balance.jointRate_zero dep la c hk τs cuts]
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun p => ?_
  have hu := freshBefore_le dep la c hk τs hb cuts (fun _ _ => 0) t p
  rw [add_zero] at hu
  exact iInf_le_of_le 0 ((tsub_le_self ..).trans hu)

include hb in
/-- On routes with outstanding delivery credit, only requests whose
guards fail the feedback test can still cost a fresh opportunity. -/
theorem freshRate_le_unconfirmed (h : Time) :
    Balance.rate dep la c hk τs cuts (freshTarget dep la c hk τs cuts) h ≤
      longRun fun t => ∫⁻ p, unitP * (∑ j, if ProbeGrid.covered dep j (cuts j).longest p
        then 0 else (unconfirmedFresh dep la c hk τs t j p : ℝ≥0∞)) ∂unifiedMeasure := by
  refine (freshRate_le dep la c hk τs hb cuts h).trans ?_
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  split
  · exact le_rfl
  · exact Nat.cast_le.mpr (freshIdle_le dep la c hk τs t j p)

section Offers

/-- The timing and cache bands admit a position if playback history is
forgotten. This relaxes all motion constraints, including jump credit. -/
def possibleAt (p : U) (r : Fin R) (k : ℕ) : Bool :=
  ((Position.offerAt dep la c hk p r k).firstIn kn.speedBound (tp).playout none k).isSome

def actualAt (p : U) (r : Fin R) (k : ℕ) : Bool :=
  (commandPosition dep la c hk p r k).isSome

local notation "actual" => actualAt dep la c hk
local notation "possible" => possibleAt dep la c hk
local notation "forced" => Service.forcedAt dep la c hk

private theorem possible_of_actual (p : U) (r : Fin R) (k : ℕ) (h : actual p r k) :
    possible p r k := by
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
  have ha := (SlotChoice.command_legal dep la c hk p r k y hy).1
  obtain ⟨x,hx,_⟩ := (SlotChoice.firstIn_correct (Position.offerAt dep la c hk p r k)
    kn.speedBound (tp).playout none k).2 y ⟨ha,fun _ he => by cases he⟩
  exact Option.isSome_iff_exists.mpr ⟨x,hx⟩

private theorem actual_idle (t : Time) (p : U) (r : Fin R) :
    idleFor dep la c hk τs t p (actual p) r = rest t r p := by
  unfold idleFor freshIdle
  refine sum_congr rfl fun k _ => ?_
  by_cases hc : callbackClosed ((W p).speaker r) k
  · simp only [hc,not_true_eq_false,false_and]
  simp only [receiverClosed_iff,commandPosition_played dep la c hk p r k,ite_eq_right hc,actualAt,
    Option.not_isSome_iff_eq_none]

section Recovery
variable (step : ℝ) (guide : UnifiedSpace H R → Fin R → ℕ → Option (ℝ × ℝ))
local notation "claim" => Service.recoveryAt dep la c hk step guide

/-- Unused fresh requests cannot exceed those left uncertified by
feedback. Within those slots, a recovery claim can fail only at
the expense of the movement allowance. -/
def recoveryIdle (t : Time) (p : U) (j : Fin R) : ℝ≥0∞ :=
  min (unconfirmedFresh dep la c hk τs t j p : ℝ≥0∞)
    (idleFor dep la c hk τs t p (fun r k => forced p r k || claim p r k) j +
      ENNReal.ofReal (Service.recoveryDebit dep la c hk step guide p j (K p j t)))

theorem freshIdle_le_recovery (hs : 0 < step) (t : Time) (p : U) (j : Fin R) :
    (rest t j p : ℝ≥0∞) ≤ recoveryIdle dep la c hk τs step guide t p j := by
  refine le_min (Nat.cast_le.mpr (freshIdle_le dep la c hk τs t j p)) ?_
  rw [← actual_idle dep la c hk τs t p j]
  let bad k := (claim p j k && !actual p j k).toNat
  have he : idleFor dep la c hk τs t p (actual p) j ≤
      idleFor dep la c hk τs t p (fun r k => forced p r k || claim p r k) j +
        ∑ k ∈ range (K p j t), bad k := by
    unfold idleFor
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    split
    next h =>
      by_cases ha : claim p j k
      · have hb : bad k = 1 := by simp [bad,ha,h.2.2.2]
        rw [hb]
        exact Nat.le_add_left ..
      have hn : ¬ (forced p j k || claim p j k) = true := by
        intro he
        exact h.2.2.2 (Service.forcedAt_command dep la c hk p j k
          ((Bool.or_eq_true_iff.mp he).resolve_right ha))
      rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.1,hn⟩]
      exact Nat.le_add_right ..
    exact Nat.zero_le _
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_add,← ENNReal.ofReal_natCast (∑ k ∈ range (K p j t), bad k)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (Service.withheld_claims_le dep la c hk step guide hs p j _))

/-- Only routes with outstanding delivery credit incur a charge. -/
def recoveryShortfall (t : Time) (p : U) :=
  unitP * (∑ j, if ProbeGrid.covered dep j (cuts j).longest p
    then 0 else recoveryIdle dep la c hk τs step guide t p j)

def recoveryPrice :=
  longRun fun t => ∫⁻ p, recoveryShortfall dep la c hk τs cuts step guide t p ∂unifiedMeasure

include hb in
private theorem before_le_recovery (hs : 0 < step) (t : Time) (p : U) :
    Balance.beforeRises dep la c hk τs cuts (freshTarget dep la c hk τs cuts) t p ≤
      recoveryShortfall dep la c hk τs cuts step guide t p := by
  have hu := freshBefore_le dep la c hk τs hb cuts (fun _ _ => 0) t p
  simp only [Balance.jointBefore,add_zero] at hu
  refine hu.trans (mul_le_mul_right (sum_le_sum fun j _ => ?_) _)
  split
  · exact le_rfl
  exact freshIdle_le_recovery dep la c hk τs step guide hs t p j

include hb in
/-- Bound the deficit before any deduction for buffer increases. -/
theorem beforeRate_le_recovery (hs : 0 < step) :
    Balance.beforeRate dep la c hk τs cuts (freshTarget dep la c hk τs cuts) ≤
      recoveryPrice dep la c hk τs cuts step guide :=
  limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono (before_le_recovery dep la c hk τs hb cuts step guide hs t)) _)

end Recovery

variable (t : Time) (p : UnifiedSpace H R)
local notation "Mask" => (Fin R → ℕ → Bool)
local notation "idleAt" => idleFor dep la c hk τs t p

def issueCount (x : Mask) (j : Fin R) : ℕ :=
  ∑ k ∈ range (K p j t), (x j k).toNat

local notation "n" => issueCount dep t p

def cappedFor (x : Mask) (j : Fin R) :=
  afterProbes (decide (ProbeGrid.covered dep j (cuts j).longest p)) m (blocks dep t)
    (n x j) (original t j p) (idleAt x j) (stale t j p)

local notation "cap" => cappedFor dep la c hk τs cuts t p

/-- Recompute the demand and the payment using *the same* set of
commands. Pool the room's surplus before taking the positive part. -/
def offerCost (x : Mask) :=
  unitP * (((∑ j, cap x j) - ∑ j, n x j : ℕ) : ℝ≥0∞) - bill t p

local notation "price" => offerCost dep la c hk τs cuts t p

include hR in
private theorem actual_cost :
    price (actual p) = Balance.beforeRises dep la c hk τs cuts
      (freshTarget dep la c hk τs cuts) t p := by
  rw [offerCost,ENNReal.natCast_sub,ENNReal.mul_sub (fun _ _ => Balance.unitPrice_ne_top c hR)]
  simp only [cappedFor,actual_idle]
  rfl

/-- Adding a command removes at most one fresh idle slot. Demand
therefore increases by between zero and the number of new commands. -/
private theorem cap_mono {x y : Mask} (h : ∀ j k, x j k → y j k) (j : Fin R) :
    cap x j ≤ cap y j ∧ cap y j + n x j ≤ cap x j + n y j := by
  have hn : n x j ≤ n y j := by
    refine sum_le_sum fun k _ => ?_
    by_cases hx : x j k
    · simp only [hx,h j k hx,le_refl]
    simp only [Bool.eq_false_iff.mpr hx,Bool.toNat_false,Nat.zero_le]
  have hv : idleAt y j ≤ idleAt x j := by
    unfold idleFor
    refine sum_le_sum fun k _ => ?_
    split
    next hs => exact le_of_eq (ite_eq_left
      ⟨hs.1,hs.2.1,hs.2.2.1,mt (h j k) hs.2.2.2⟩).symm
    · exact Nat.zero_le _
  have hd : n x j + idleAt x j ≤ n y j + idleAt y j := by
    unfold issueCount idleFor
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    by_cases hx : x j k
    · simp only [hx,h j k hx,le_refl]
    by_cases hy : y j k
    · simp only [Bool.eq_false_iff.mpr hx,hy,Bool.toNat_false,Bool.toNat_true]
      split_ifs <;> omega
    simp only [Bool.eq_false_iff.mpr hx,Bool.eq_false_iff.mpr hy,le_refl]
  unfold cappedFor afterProbes demand
  split_ifs <;> omega

private theorem room_bounds {x y : Mask} (h : ∀ j k, x j k → y j k) :
    (∑ j, cap x j) ≤ ∑ j, cap y j ∧
    (∑ j, cap y j) + ∑ j, n x j ≤ (∑ j, cap x j) + ∑ j, n y j := by
  have hcap := cap_mono dep la c hk τs cuts t p h
  have hl : ∑ j, cap x j ≤ ∑ j, cap y j := sum_le_sum fun j _ => (hcap j).1
  have hu : (∑ j, cap y j) + ∑ j, n x j ≤ (∑ j, cap x j) + ∑ j, n y j := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun j _ => (hcap j).2
  exact ⟨hl,hu⟩

private theorem price_bounds {x y : Mask} (h : ∀ j k, x j k → y j k) :
    price y ≤ price x ∧ price x ≤ price y +
      unitP * (((∑ j, n y j) - ∑ j, n x j : ℕ) : ℝ≥0∞) := by
  obtain ⟨hl,hu⟩ := room_bounds dep la c hk τs cuts t p h
  unfold offerCost
  constructor
  · exact tsub_le_tsub_right (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) _
  rw [tsub_le_iff_right,add_right_comm]
  refine le_trans ?_ (add_le_add le_tsub_add le_rfl)
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_right (Nat.cast_le.mpr (by omega)) _

include hR in
/-- The exact fresh service cost before rises lies between two
input-only prices, before any averaging and on the same network draw. -/
theorem offerCost_mem :
    Balance.beforeRises dep la c hk τs cuts (freshTarget dep la c hk τs cuts) t p ∈
      Set.Icc (price (possible p)) (price (forced p)) := by
  rw [← actual_cost dep la c hk τs hR cuts]
  exact ⟨(price_bounds dep la c hk τs cuts t p (x := actual p) (y := possible p)
    (possible_of_actual dep la c hk p)).1,
    (price_bounds dep la c hk τs cuts t p (x := forced p) (y := actual p)
      (Service.forcedAt_command dep la c hk p)).1⟩

/-- Only ambiguous offers can separate the prices. The actual width
can be zero even with ambiguity if spare credit covers the deficit. -/
theorem offerCost_width :
    price (forced p) ≤ price (possible p) +
      unitP * (((∑ j, n (possible p) j) - ∑ j, n (forced p) j : ℕ) : ℝ≥0∞) :=
  (price_bounds dep la c hk τs cuts t p (x := forced p) (y := possible p) fun j k hf =>
    possible_of_actual dep la c hk p j k (Service.forcedAt_command dep la c hk p j k hf)).2

/-- Both endpoints keep the room's delivery credit inside the positive
part. Neither endpoint needs the receiver's issued positions. -/
def offerRate (x : U → Mask) :=
  longRun fun t => ∫⁻ p, offerCost dep la c hk τs cuts t p (x p) ∂unifiedMeasure

local notation "costRate" => offerRate dep la c hk τs cuts

include hR in
/-- The pointwise bounds apply to the same limsup of prior integrals
as the receiver comparison, without sampling or independence. -/
theorem beforeRate_mem :
    Balance.beforeRate dep la c hk τs cuts (freshTarget dep la c hk τs cuts) ∈
      Set.Icc (costRate possible) (costRate forced) := by
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
      (lintegral_mono fun w => (offerCost_mem dep la c hk τs hR cuts s w).1) _)
  · exact limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
      (lintegral_mono fun w => (offerCost_mem dep la c hk τs hR cuts s w).2) _)

section JointService
variable (step : ℝ) (guide : UnifiedSpace H R → Fin R → ℕ → Option (ℝ × ℝ))

/-- Keep the smaller price on each prefix of each draw. The offer
price pools spare commands across speakers. The recovery price also
uses playable steps outside the guaranteed set. -/
def jointServiceRate :=
  longRun fun s => ∫⁻ w, min (offerCost dep la c hk τs cuts s w (forced w))
    (recoveryShortfall dep la c hk τs cuts step guide s w) ∂unifiedMeasure

include hR hb in
/-- Both prices bound the same deficit before integration. Taking the
minimum there preserves both separate long-run bounds. -/
theorem jointServiceRate_mem (hs : 0 < step) :
    jointServiceRate dep la c hk τs cuts step guide ∈
      Set.Icc (Balance.beforeRate dep la c hk τs cuts (freshTarget dep la c hk τs cuts))
        (min (costRate forced) (recoveryPrice dep la c hk τs cuts step guide)) := by
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
      (lintegral_mono fun w => le_min (offerCost_mem dep la c hk τs hR cuts s w).2
        (before_le_recovery dep la c hk τs hb cuts step guide hs s w)) _)
  refine le_min ?_ ?_ <;> refine limsup_le_limsup (Eventually.of_forall fun s =>
    ENNReal.div_le_div_right (lintegral_mono fun w => ?_) _)
  · exact min_le_left ..
  · exact min_le_right ..

end JointService

include hR hb in
/-- The pessimistic endpoint improves on pricing every uncertified
fresh slot separately. Fully paid routes cannot add to that bill. -/
theorem offerRate_le_unconfirmed :
    costRate forced ≤ longRun fun s => ∫⁻ w, unitP * (∑ j,
      if ProbeGrid.covered dep j (cuts j).longest w then 0
      else (unconfirmedFresh dep la c hk τs s j w : ℝ≥0∞)) ∂unifiedMeasure := by
  refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
    (lintegral_mono fun w => ?_) _)
  have hu := quota_cost_le dep la c hk τs hb cuts s w (issueCount dep s w (forced w))
    (idleFor dep la c hk τs s w (forced w)) 0
  rw [add_zero,add_zero] at hu
  rw [offerCost,ENNReal.natCast_sub,ENNReal.mul_sub (fun _ _ => Balance.unitPrice_ne_top c hR)]
  exact hu

/-- Only the whole-slot quota is backed by the interval proof. Include
the remaining frames of the deterministic source prefix in the demand,
where surplus delivery can pay them before any truncation. -/
def rounding (t : Time) : ℕ := ∑ _ : Fin R, blocks dep t * (B - m)

local notation "δ" => rounding dep t
local notation "request" x:max => unitP * (((∑ j, cap x j) + δ : ℕ) : ℝ≥0∞)
local notation "funds" x:max => unitP * ((∑ j, n x j : ℕ) : ℝ≥0∞) + bill t p

/-- Unpaid demand and unspent credit from exactly the same offers.
Either may be positive, never both on the same prefix. -/
def sourceBalance (x : Mask) : ℝ≥0∞ × ℝ≥0∞ :=
  (request x - (funds x), (funds x) - request x)

local notation "net" => sourceBalance dep la c hk τs cuts t p

theorem sourceBalance_eq (x : Mask) :
    request x + (net x).2 = (funds x) + (net x).1 := by
  simp only [sourceBalance, add_tsub_eq_max, max_comm]

include hR in
/-- At most the actual whole-slot rounding difference can be added to
the pessimistic price. If spare credit pays for it, that credit shrinks. -/
theorem sourceBalance_cost (x : Mask) :
    (net x).1 ∈ Set.Icc (price x) (price x + unitP * (δ : ℝ≥0∞)) := by
  simp only [sourceBalance,offerCost,ENNReal.natCast_sub,
    ENNReal.mul_sub (fun _ _ => Balance.unitPrice_ne_top c hR),
    ← tsub_add_eq_tsub_tsub,Nat.cast_add,mul_add]
  refine ⟨tsub_le_tsub_right le_self_add _,?_⟩
  rw [tsub_le_iff_right,add_right_comm]
  exact add_le_add le_tsub_add le_rfl

omit pop [DecidableEq H] [Fintype H] in
private theorem signed_mono {a b c' d : ℝ≥0∞} (hb' : b ≠ ⊤)
    (hc : c' ≠ ⊤) (h : c' + b ≤ a + d) :
    c' - d ≤ a - b ∧ b - a ≤ d - c' := by
  have sub {x y v w : ℝ≥0∞} (hw : w ≠ ⊤) (hh : x + w ≤ v + y) : x - y ≤ v - w := by
    rw [tsub_le_iff_right]
    apply (ENNReal.add_le_add_iff_right hw).mp
    rw [add_right_comm,tsub_add_eq_max]
    exact hh.trans (add_le_add (le_max_left ..) le_rfl)
  exact ⟨sub hb' h,sub hc (by rw [add_comm,add_comm d]; exact h)⟩

omit pop [DecidableEq H] [Fintype H] in
private theorem signed_deviation {a b c' d z : ℝ≥0∞} (hb' : b ≠ ⊤)
    (hc : c' ≠ ⊤) (he : a + d ≤ c' + b + z) :
    a - b + (d - c') ≤ c' - d + (b - a) + z := by
  apply (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨hb',hc⟩)).mp
  calc
    _ = (a + (b-a)) + (d + (c'-d)) := by
      rw [add_add_add_comm, tsub_add_eq_max, tsub_add_eq_max, add_tsub_eq_max, add_tsub_eq_max]
    _ = (a+d) + ((b-a) + (c'-d)) := add_add_add_comm ..
    _ ≤ (c'+b+z) + ((b-a) + (c'-d)) := add_le_add he le_rfl
    _ = _ := by ac_rfl

omit pop [DecidableEq H] [Fintype H] in
private theorem signed_order {a b c' d z : ℝ≥0∞} (hb' : b ≠ ⊤)
    (hc : c' ≠ ⊤) (h : c' + b ≤ a + d) (he : a + d ≤ c' + b + z) :
    c' - d ≤ a - b ∧ b - a ≤ d - c' ∧
    a - b + (d - c') ≤ c' - d + (b - a) + z :=
  let h' := signed_mono hb' hc h
  ⟨h'.1,h'.2,signed_deviation hb' hc he⟩

include hR in
private theorem funds_finite (x : Mask) : (funds x) ≠ ⊤ := by
  have hp := Balance.unitPrice_ne_top c hR
  rw [Balance.wireBill,roomMean,← mul_assoc]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hp (ENNReal.natCast_ne_top _),
    ENNReal.mul_ne_top hp (ENNReal.sum_ne_top.mpr fun j _ => ?_)⟩
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.sum_ne_top.mpr fun b _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (Direct.wireCharge_le_one ..))

include hR in
private theorem adjusted_bounds {x y : Mask} (h : ∀ j k, x j k → y j k) (a : ℝ≥0∞) :
    let owed := request x + a
    (net y).1 ≤ owed - (funds x) ∧ (funds x) - owed ≤ (net y).2 ∧
    owed - (funds x) + (net y).2 ≤ (net y).1 + ((funds x) - owed) +
      (unitP * (((∑ j, n y j) - ∑ j, n x j : ℕ) : ℝ≥0∞) + a) := by
  obtain ⟨hl,hu⟩ := room_bounds dep la c hk τs cuts t p h
  have hy : request y ≠ ⊤ :=
    ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)
  refine signed_order (funds_finite dep la c hk τs hR cuts t p x) hy ?_ ?_
  · refine le_trans ?_ (add_le_add (le_add_right le_rfl) le_rfl)
    rw [← add_assoc,← add_assoc,← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add]
    exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) le_rfl
  rw [add_right_comm (request x) a,← add_assoc _ _ a]
  refine add_le_add ?_ le_rfl
  rw [← add_assoc,← add_assoc,add_right_comm _ (bill t p),← mul_add,← mul_add,← mul_add,
    ← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
  exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) le_rfl

include hR in
/-- Every extra issue can move the signed price by at most one miss,
even when it changes which side of zero is active. -/
theorem sourceBalance_bounds {x y : Mask} (h : ∀ j k, x j k → y j k) :
    (net y).1 ≤ (net x).1 ∧ (net x).2 ≤ (net y).2 ∧
    (net x).1 + (net y).2 ≤ (net y).1 + (net x).2 +
      unitP * (((∑ j, n y j) - ∑ j, n x j : ℕ) : ℝ≥0∞) := by
  simpa only [sourceBalance,add_zero] using adjusted_bounds dep la c hk τs hR cuts t p h 0

local notation "cone" => Service.coneAt dep la c hk

include hR in
/-- Using only comparisons with earlier offers can raise the service
charge or lower the spare credit. Their combined change costs at most
one miss per command that the simpler test fails to certify. -/
theorem coneBalance_bounds :
    (net (forced p)).1 ≤ (net (cone p)).1 ∧ (net (cone p)).2 ≤ (net (forced p)).2 ∧
    (net (cone p)).1 + (net (forced p)).2 ≤ (net (forced p)).1 + (net (cone p)).2 +
      unitP * (((∑ j, n (forced p) j) - ∑ j, n (cone p) j : ℕ) : ℝ≥0∞) :=
  sourceBalance_bounds dep la c hk τs hR cuts t p (Service.coneAt_forced dep la c hk p)

/-- Long-run service charge and spare credit for a common mask. -/
def sourceCostFor (x : U → Mask) := longRun fun s => ∫⁻ w,
  (sourceBalance dep la c hk τs cuts s w (x w)).1 ∂unifiedMeasure

def sourceCreditFor (x : U → Mask) := Balance.earnedRate fun s w =>
  (sourceBalance dep la c hk τs cuts s w (x w)).2

/-- The same feedback test supplies both inputs, with no command observations. -/
def sourceCost := sourceCostFor dep la c hk τs cuts forced

def sourceCredit := sourceCreditFor dep la c hk τs cuts forced

omit pop [DecidableEq H] [Fintype H] in
private theorem prefix_eq : unitP * (Balance.source dep t p : ℝ≥0∞) =
    F * (unitP * (Balance.source dep t p : ℝ≥0∞)) + unitP * (δ : ℝ≥0∞) := by
  rw [mul_left_comm F,← mul_add,Balance.source,rounding,Nat.cast_sum,Nat.cast_sum,
    Finset.mul_sum _ _ F,← sum_add_distrib]
  refine congrArg (unitP * ·) (sum_congr rfl fun j _ => ?_)
  rw [quota_fraction,← Nat.cast_add,← Nat.mul_add,Nat.add_sub_of_le (quota_le dep)]

local notation "gross" => ((c.missed : ℝ≥0∞) * slow)

omit pop [DecidableEq H] [Fintype H] in
include hR in
private theorem source_le (ht' : 0 ≤ t) :
    unitP * (Balance.source dep t p : ℝ≥0∞) ≤ gross * ENNReal.ofReal t := by
  have hd := dep.rate_pos
  have he := Deadline.prefix_upper dep ht'
  rw [add_zero, ENNReal.ofReal_mul (by positivity),mul_comm] at he
  rw [Balance.source,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_mul,Nat.cast_mul,
    Balance.unitPrice,mul_assoc,ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr hR.ne')
      (ENNReal.natCast_ne_top _),mul_assoc]
  exact mul_le_mul_right he _

section Windows

variable (span : ℕ) (step : ℝ) (reset : UnifiedSpace H R → Fin R → ℕ → Option ℝ) (hstep : 0 < step)
local notation "offered" => Position.offerAt dep la c hk

/-- A local test on receiver offers. The schedule and margin affect only
the analysis. In particular a fallback anchor is never sent to a node. -/
def windowAt (j : Fin R) (k : ℕ) : Bool :=
  Service.Cone.tested kn.speedBound (tp).playout (offered p j) span step (reset p j) k

local notation "tested" => windowAt dep la c hk p span step reset

/-- Keeping the full interval requires only two extra endpoint values
per speaker. The replay itself still uses the two most recent windows. -/
def confirmedWindow (j : Fin R) (k : ℕ) : Bool :=
  Service.Cone.confirmed kn.speedBound (tp).playout (offered p j) span step (reset p j) k

local notation "certified" => confirmedWindow dep la c hk p span step reset

include hstep in
theorem confirmedWindow_command (j : Fin R) (k : ℕ) (hc : certified j k) : actual p j k := by
  obtain ⟨mem,hz,hr⟩ := Pace.offer_run dep la c hk p j
  exact Service.Cone.confirmed_command kn.speedBound (tp).playout (offered p j)
    span step (reset p j) hk.speedBound_nonneg hk.speedBound_lt_one
    (commandPosition dep la c hk p j) mem hz hr hstep k hc

include hR in
/-- Earlier certified commands retain all their service credit. -/
theorem confirmedWindow_le_cone :
    (net certified).1 ≤ (net (cone p)).1 ∧ (net (cone p)).2 ≤ (net certified).2 := by
  have h := sourceBalance_bounds dep la c hk τs hR cuts t p (x := cone p) (y := certified)
    (fun j k => Service.Cone.history_confirmed kn.speedBound (tp).playout (offered p j)
      span step (reset p j) k)
  exact ⟨h.1,h.2.1⟩

local notation "common" => (fun j k => tested j k && certified j k)

/-- Cost in slots of dropping old offers. Use at most the number
of candidate slots for each speaker, even after a very large reset. -/
def windowDebit : ℝ≥0∞ := ∑ j, ENNReal.ofReal
  (min (n tested j : ℝ) ((∑ k ∈ range (K p j t), Service.Cone.debit
    kn.speedBound (tp).playout.gain (offered p j) step (reset p j) k) / step))

local notation "adjustment" => windowDebit dep la c hk t p span step reset

include hstep in
private theorem debit_bounds :
    (((∑ j, n tested j) - ∑ j, n common j : ℕ) : ℝ≥0∞) ≤ adjustment ∧
      adjustment ≤ ((∑ j, n tested j : ℕ) : ℝ≥0∞) := by
  let bad (j : Fin R) := ∑ k ∈ range (K p j t), Service.Cone.pending kn.speedBound
    (tp).playout (offered p j) span step (reset p j) k
  have he : (∑ j, n tested j) = (∑ j, n common j) + ∑ j, bad j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold issueCount bad
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    change (tested j k).toNat = (tested j k && certified j k).toNat +
      (tested j k && !(certified j k)).toNat
    cases tested j k <;> cases certified j k <;> rfl
  constructor
  · rw [he,Nat.add_sub_cancel_left,Nat.cast_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Service.Cone.retry_prefix_losses kn.speedBound (tp).playout
      (offered p j) span step (reset p j) hstep (K p j t))
  rw [Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (min_le_left ..)

/-- Use the same candidate mask in the demand and in the credit. Add the
history correction once, before splitting the signed room balance. -/
def windowBalance : ℝ≥0∞ × ℝ≥0∞ :=
  let owed := request tested + unitP * adjustment
  (owed - (funds tested),(funds tested) - owed)

local notation "balance" => windowBalance dep la c hk τs cuts t p span step reset

include hR hstep in
/-- The candidates need not all be feasible. Intersect with the
certified commands in the proof only. Discarding a pending candidate loses
one issue and can only decrease the capped demand. -/
theorem windowBalance_bounds :
    (net certified).1 ≤ balance.1 ∧ balance.2 ≤ (net certified).2 := by
  have hf := sourceBalance_bounds dep la c hk τs hR cuts t p (x := common) (y := certified)
    (fun _ _ h => (Bool.and_eq_true_iff.mp h).2)
  have hr : request common ≤ request tested :=
    mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right
      (room_bounds dep la c hk τs cuts t p (x := common) (y := tested)
        (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)).1 _)) _
  have hu : funds tested ≤ unitP * adjustment + (funds common) := by
    rw [← add_assoc,← mul_add]
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    rw [← tsub_le_iff_right,← ENNReal.natCast_sub]
    exact (debit_bounds dep la c hk t p span step reset hstep).1
  have hs : (net common).1 ≤ balance.1 ∧ balance.2 ≤ (net common).2 := by
    refine signed_mono (funds_finite dep la c hk τs hR cuts t p tested)
      (ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)) ?_
    rw [add_assoc]
    exact add_le_add hr hu
  exact ⟨hf.1.trans hs.1,hs.2.trans hf.2.1⟩

private theorem possible_of_tested (j : Fin R) (k : ℕ) (h : tested j k) :
    possible p j k := by
  have ht := Service.Cone.permits_of_candidate kn.speedBound (ctrl := (tp).playout)
    (o := offered p j k) hk.speedBound_nonneg h
  obtain ⟨z,hz,_⟩ := (SlotChoice.firstIn_correct (offered p j k)
    kn.speedBound (tp).playout none k).2 _ ⟨ht,fun _ he => by cases he⟩
  exact Option.isSome_iff_exists.mpr ⟨z,hz⟩

/-- Combined uncertainty in unpaid service and spare credit. Even
when the balance changes sign, a missed opportunity costs at most
one miss price. A discarded-history adjustment is charged only once. -/
def windowLimit :=
  unitP * (((∑ j, n (possible p) j) - ∑ j, n tested j : ℕ) : ℝ≥0∞) + unitP * adjustment

include hR in
theorem windowBalance_width :
    balance.1 + (net (possible p)).2 ≤ (net (possible p)).1 + balance.2 +
      windowLimit dep la c hk t p span step reset :=
  (adjusted_bounds dep la c hk τs hR cuts t p
    (possible_of_tested dep la c hk p span step reset) (unitP * adjustment)).2.2

include hR hstep in
/-- The extra interval information can only narrow the service range.
All four charges share the same credit for delivered source blocks. -/
theorem confirmedWindow_width :
    (net certified).1 + (net (possible p)).2 ≤ (net (possible p)).1 + (net certified).2 +
      unitP * (((∑ j, n (possible p) j) - ∑ j, n certified j : ℕ) : ℝ≥0∞) ∧
    unitP * (((∑ j, n (possible p) j) - ∑ j, n certified j : ℕ) : ℝ≥0∞) ≤
      windowLimit dep la c hk t p span step reset := by
  refine ⟨(sourceBalance_bounds dep la c hk τs hR cuts t p (x := certified) (y := possible p)
    (fun j k h => possible_of_actual dep la c hk p j k
      (confirmedWindow_command dep la c hk p span step reset hstep j k h))).2.2,?_⟩
  have hc : (∑ j, n common j) ≤ ∑ j, n certified j := by
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    change (tested j k && certified j k).toNat ≤ (certified j k).toNat
    cases tested j k
    · exact Nat.zero_le _
    · exact le_rfl
  rw [windowLimit,← mul_add]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (add_le_add le_rfl (debit_bounds dep la c hk t p span step reset hstep).1)
  rw [← Nat.cast_add,Nat.cast_le]
  omega

include hR hstep in
/-- The long-run price of this uncertainty is finite over the same
network law. The last inequality alone would allow total silence. -/
theorem window_width_rate :
    (longRun fun s => ∫⁻ w,
      (let b := windowBalance dep la c hk τs cuts s w span step reset
       let y := sourceBalance dep la c hk τs cuts s w (possible w)
       (b.1 + y.2) - (y.1 + b.2)) ∂unifiedMeasure) ≤
      (longRun fun s => ∫⁻ w, windowLimit dep la c hk s w span step reset ∂unifiedMeasure) ∧
    (longRun fun s => ∫⁻ w, windowLimit dep la c hk s w span step reset ∂unifiedMeasure) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c := by
  constructor
  · refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
      (lintegral_mono fun w => ?_) _)
    exact tsub_le_iff_left.mpr (windowBalance_width dep la c hk τs hR cuts s w span step reset)
  refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
    (lintegral_mono fun w => ?_) _)
  rw [← Balance.slot_eq dep la c,windowLimit,← mul_add]
  refine mul_le_mul_right ?_ _
  refine (add_le_add le_rfl (debit_bounds dep la c hk s w span step reset hstep).2).trans ?_
  rw [← Nat.cast_add,Nat.cast_le]
  have count (x : Mask) : (∑ j, issueCount dep s w x j) ≤ Balance.slots dep s w := by
    refine sum_le_sum fun j _ => ?_
    unfold issueCount
    exact (sum_le_sum (fun _ _ => Bool.toNat_le _)).trans (by simp)
  have hn := count (possible w)
  have ht := count (windowAt dep la c hk w span step reset)
  omega

def windowCost := longRun fun s => ∫⁻ w,
  (windowBalance dep la c hk τs cuts s w span step reset).1 ∂unifiedMeasure

def windowCredit := Balance.earnedRate fun s w =>
  (windowBalance dep la c hk τs cuts s w span step reset).2

include hR hstep in
/-- Full-prior comparison using an arbitrary schedule, with no assumption
on service, network history or independence of successive windows. -/
theorem window_rates :
    sourceCostFor dep la c hk τs cuts
      (fun w => confirmedWindow dep la c hk w span step reset) ≤
      windowCost dep la c hk τs cuts span step reset ∧
    windowCredit dep la c hk τs cuts span step reset ≤ sourceCreditFor dep la c hk τs cuts
      (fun w => confirmedWindow dep la c hk w span step reset) := by
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
      (lintegral_mono fun w => (windowBalance_bounds dep la c hk τs hR cuts s w span step reset hstep).1) _)
  exact liminf_le_liminf (Eventually.of_forall fun s => ENNReal.div_le_div_right
    (lintegral_mono fun w => (windowBalance_bounds dep la c hk τs hR cuts s w span step reset hstep).2) _)

include hR hstep in
/-- A uniform bound on the *whole* service term, including all resets.
It ensures finiteness, but by itself uses up all the source credit. -/
theorem windowCost_le_source :
    windowCost dep la c hk τs cuts span step reset ≤ gross := by
  refine longRun_le ENNReal.zero_ne_top 0 fun s hs => ?_
  rw [add_zero]
  refine le_trans (b := ∫⁻ _ : U, gross * ENNReal.ofReal s ∂unifiedMeasure)
    (lintegral_mono fun w => ?_) (by rw [lintegral_const,measure_univ,mul_one])
  refine le_trans ?_ (source_le dep c hR s w hs)
  rw [windowBalance,tsub_le_iff_right]
  refine add_le_add (mul_le_mul_right (Nat.cast_le.mpr ?_) _)
    (le_add_right (mul_le_mul_right (debit_bounds dep la c hk s w span step reset hstep).2 _))
  rw [rounding,Balance.source,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  refine (Nat.add_le_add_right (min_le_left ..) _).trans ?_
  rw [← Nat.mul_add,Nat.add_sub_of_le (quota_le dep)]

end Windows

omit pop [DecidableEq H] [Fintype H] in
private theorem rounding_le {s r y : ℝ≥0∞} (he : s = F * s + r) (hy : s ≤ y) :
    r + F * y ≤ y := by
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (dep.devBlockSize_pos _)
  have hf' : F ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((div_le_one hb).mpr (Nat.cast_le.mpr (quota_le dep)))
  obtain ⟨z,rfl⟩ := exists_add_of_le hy
  rw [mul_add,← add_assoc,add_comm r,← he]
  exact add_le_add le_rfl (mul_le_of_le_one_left zero_le hf')

omit pop [DecidableEq H] [Fintype H] in
private theorem shift_rate (f g : Time → U → ℝ≥0∞) (a b : ℝ≥0∞)
    (h : ∀ s, 0 < s → ∀ w, f s w + a * ENNReal.ofReal s ≤ g s w + b * ENNReal.ofReal s) :
    (longRun fun s => ∫⁻ w, f s w ∂unifiedMeasure) + a ≤
      (longRun fun s => ∫⁻ w, g s w ∂unifiedMeasure) + b := by
  unfold longRun
  rw [← limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault),
    ← limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hu := ENNReal.div_le_div_right (lintegral_mono (μ := unifiedMeasure) (h s hs)) (ENNReal.ofReal s)
  simpa only [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
    ENNReal.add_div,ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top] using hu

include hR in
/-- With the full source credit on the left, the new charge is never
worse than the quota-only offer price, even before crediting any spare. -/
theorem sourceCost_le_offers :
    sourceCost dep la c hk τs cuts + F * gross ≤ costRate forced + gross := by
  refine shift_rate (fun s w => (sourceBalance dep la c hk τs cuts s w (forced w)).1)
    (fun s w => offerCost dep la c hk τs cuts s w (forced w)) _ _ fun s hs w => ?_
  refine (add_le_add (sourceBalance_cost dep la c hk τs hR cuts s w (forced w)).2 le_rfl).trans ?_
  rw [add_assoc,mul_assoc F]
  exact add_le_add le_rfl (rounding_le dep (prefix_eq dep c s w) (source_le dep c hR s w hs.le))

private theorem spare_le (x : Mask) :
    (net x).2 ≤ unitP * (Balance.slots dep t p : ℝ≥0∞) +
      unitP * (Balance.source dep t p : ℝ≥0∞) := by
  refine (tsub_le_self ..).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_right (Nat.cast_le.mpr (sum_le_sum fun j _ => ?_)) _
    unfold issueCount
    exact (sum_le_sum (fun _ _ => Bool.toNat_le _)).trans (by simp)
  rw [Balance.wireBill,roomMean,← mul_assoc,Balance.source,Nat.cast_sum]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  rw [blockPrice,Nat.cast_mul,mul_comm (blocks dep t : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  exact (sum_le_sum (fun _ _ => Direct.wireCharge_le_one ..)).trans (by simp)

include hR in
/-- The credit can be safely subtracted even if another cost is infinite. -/
theorem sourceCreditFor_ne_top (x : U → Mask) : sourceCreditFor dep la c hk τs cuts x ≠ ⊤ := by
  have he := shift_rate (fun s w => (sourceBalance dep la c hk τs cuts s w (x w)).2)
    (fun s w => (W w).accruedCost ((Z).plays (W w) la) c s) 0 gross (by
      intro s hs w
      rw [zero_mul,add_zero,← Balance.slot_eq dep la c]
      exact (spare_le dep la c hk τs cuts s w (x w)).trans (add_le_add le_rfl (source_le dep c hR s w hs.le)))
  rw [add_zero] at he
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨(unified_silence_avgExpectedCost_lt_top dep la c).ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩)
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans he)

include hR in
theorem sourceCredit_ne_top : sourceCredit dep la c hk τs cuts ≠ ⊤ :=
  sourceCreditFor_ne_top dep la c hk τs hR cuts forced

private theorem target_funded (x : Mask) (hx : ∀ j k, x j k → actual p j k) :
    ref t p + (∑ j, n x j) ≤ (∑ j, cap x j) +
      (∑ j, exposed dep la c hk τs cuts t j p) + issued t p := by
  have hc := (room_bounds dep la c hk τs cuts t p (y := actual p) hx).2
  have hu := target_le_fresh dep la c hk τs cuts t p
  have ha : (∑ j, cap (actual p) j) = freshTarget dep la c hk τs cuts t p := by
    simp only [cappedFor,actual_idle]
    rfl
  rw [ha] at hc
  change freshTarget dep la c hk τs cuts t p + (∑ j, n x j) ≤
    (∑ j, cap x j) + issued t p at hc
  omega

omit pop [DecidableEq H] [Fintype H] in
private theorem carry {s i q base d l x y u a b spare due : ℝ≥0∞} (hi : i ≠ ⊤) (hx : x ≠ ⊤)
    (hp : s + i + q ≤ base + d + l) (ht' : d + x ≤ y + u + i)
    (he : y + a + spare = x + b + due) :
    s + (q + a + spare) ≤ base + (l + (b + (due + u))) := by
  apply (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨hi,hx⟩)).mp
  calc
    _ = (s + i + q) + x + (a + spare) := by ac_rfl
    _ ≤ (base + d + l) + x + (a + spare) := add_le_add (add_le_add hp le_rfl) le_rfl
    _ = base + l + (d + x) + (a + spare) := by ac_rfl
    _ ≤ base + l + (y + u + i) + (a + spare) := add_le_add (add_le_add le_rfl ht') le_rfl
    _ = base + l + (u + i) + (y + a + spare) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl

include ht hf hR in
private theorem source_payment (x : Mask) (hx : ∀ j k, x j k → actual p j k) :
    service t p + (unitP * (Balance.source dep t p : ℝ≥0∞) + (net x).2) ≤
      unitP * (Balance.slots dep t p : ℝ≥0∞) + unitP * ENNReal.ofReal (edge dep τs p) +
        (skips t p + (bill t p + ((net x).1 + c.missed *
          roomMean (fun j w => (exposed dep la c hk τs cuts t j w : ℝ≥0∞)) p))) := by
  rw [prefix_eq dep c t p]
  have hn (k : ℕ) : unitP * (k : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)
  have he := sourceBalance_eq dep la c hk τs cuts t p x
  rw [Nat.cast_add,mul_add] at he
  refine carry (hn _) (hn _) (payment dep la c hk τs ht hf t p) ?_ he
  have hu := mul_le_mul_right (Nat.cast_le (α := ℝ≥0∞) |>.mpr
    (target_funded dep la c hk τs cuts t p x hx)) unitP
  simp only [Nat.cast_add,mul_add] at hu
  simpa only [roomMean,Balance.unitPrice,mul_assoc,Nat.cast_sum] using hu

include ht hf hR hb in
/-- Give the receiver the full slow-clock source rate. Unfunded frames
are priced once. Any remaining delivery credit survives the horizon
limit at its lower expected rate. -/
theorem receiver_add_sourceBalanceFor (pairs : ℕ) (x : U → Mask)
    (hx : ∀ w j k, x w j k → actual w j k) :
    receiverPrefixRate dep la c (kn := kn) +
      ((c.missed : ℝ≥0∞) * slow + sourceCreditFor dep la c hk τs cuts x) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        ((probeTimingRate dep la c kn pairs +
          (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + Pace.jumpRate dep la c kn)) +
          (c.missed * Direct.wireDebit dep τs cuts + (sourceCostFor dep la c hk τs cuts x +
            c.missed * longRun (fun s => Erasure.expectedCount
              (exposed dep la c hk τs cuts s))))) := by
  let e := exposed dep la c hk τs cuts
  let g := fun s w => (sourceBalance dep la c hk τs cuts s w (x w)).1
  let f := fun s w => g s w + c.missed * roomMean (fun j w => (e s j w : ℝ≥0∞)) w
  have hu := Balance.split_rate c f g e (exposed_measurable dep la c hk τs hb cuts)
    (fun _ _ => le_rfl)
  exact Balance.receiver_add_signed dep la c hk τs cuts hR hb f pairs hu
    (fun s w => (sourceBalance dep la c hk τs cuts s w (x w)).2)
    (edge dep τs) (integrable_edge dep τs)
    (fun s w => source_payment dep la c hk τs ht hf hR cuts s w (x w) (hx w))

include ht hf hR hb in
theorem receiver_add_sourceBalance (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) +
      ((c.missed : ℝ≥0∞) * slow + sourceCredit dep la c hk τs cuts) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        ((probeTimingRate dep la c kn pairs +
          (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + Pace.jumpRate dep la c kn)) +
          (c.missed * Direct.wireDebit dep τs cuts + (sourceCost dep la c hk τs cuts +
            c.missed * longRun (fun s => Erasure.expectedCount
              (exposed dep la c hk τs cuts s))))) :=
  receiver_add_sourceBalanceFor dep la c hk τs ht hf hR hb cuts pairs forced
    (Service.forcedAt_command dep la c hk)

section Clock
variable (timing : Time → UnifiedSpace H R → ℝ≥0∞)
local notation "wide" j:max => ProbeGrid.covered dep j (Transit.Gates.longest (cuts j)) p
local notation "padN" => (blocks dep t * (B - m))
local notation "endpoint" => ENNReal.ofReal (crossingEdge dep kn)
local notation "extra" => ((R : ℝ≥0∞) * endpoint)

/-- Feedback already earns the lower demand of the certified issues.
Use the same demand on every route, including those fully paid by
delivery. The wire payment is kept on the credit side. -/
def clockDemand (j : Fin R) := cap (forced p) j + padN

local notation "heard" j:max => ENNReal.ofReal
  (crossingSlots kn.speedBound (heardFrames dep la c kn p j t))
local notation "certified" j:max => Service.intervals dep la c hk p j (K p j t)
local notation "witness" j:max => max (certified j : ℝ≥0∞) (heard j)
local notation "missingQuota" j:max => (blocks dep t * m - cap (forced p) j : ℕ)

def clockFunds (j : Fin R) : ℝ≥0∞ :=
  ENNReal.ofReal (matchedSlots kn.speedBound (heardFrames dep la c kn p j t)
    (n (forced p) j) (certified j) m (blocks dep t) (cap (forced p) j)) + (wireAt t) j p

local notation "want" => clockDemand dep la c hk τs cuts t p
local notation "haveAt" => clockFunds dep la c hk τs cuts t p
local notation "debit" => unitP * ((∑ j, want j : ℕ) : ℝ≥0∞)
local notation "paidIn" => unitP * (∑ j, haveAt j)

/-- The same price for all speakers and one positive part for the room.
Neither sign is taken after averaging over deployments or horizons. -/
def clockBalance : ℝ≥0∞ × ℝ≥0∞ :=
  (debit + timing t p - paidIn, paidIn - (debit + timing t p))

def clockCost := longRun fun s => ∫⁻ w,
  (clockBalance dep la c hk τs cuts s w timing).1 ∂unifiedMeasure

def clockCredit := Balance.earnedRate fun s w =>
  (clockBalance dep la c hk τs cuts s w timing).2

private theorem clock_rates_mono {new old : Time → U → ℝ≥0∞} (h : ∀ s w, new s w ≤ old s w) :
    clockCost dep la c hk τs cuts new ≤ clockCost dep la c hk τs cuts old ∧
      clockCredit dep la c hk τs cuts old ≤ clockCredit dep la c hk τs cuts new := by
  constructor
  · refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
      (lintegral_mono fun w => ?_) _)
    simp only [clockBalance]
    exact tsub_le_tsub (add_le_add le_rfl (h s w)) le_rfl
  refine liminf_le_liminf (Eventually.of_forall fun s => ENNReal.div_le_div_right
    (lintegral_mono fun w => ?_) _)
  simp only [clockBalance]
  exact tsub_le_tsub le_rfl (add_le_add le_rfl (h s w))

/-- Taking the better timing bound on each covered frame can only
reduce the remaining debit and increase the credit. The signs are
split before averaging under the full prior, as in the controller bound. -/
theorem reading_rates_le (a b : ℝ) :
    let old := fun s (w : U) =>
      (W w).accruedFrames (Readout.separateBill dep la c hk w a b) s
    let new := Readout.readingPrefix dep la c hk a b
    clockCost dep la c hk τs cuts new ≤ clockCost dep la c hk τs cuts old ∧
      clockCredit dep la c hk τs cuts old ≤ clockCredit dep la c hk τs cuts new := by
  intro old new
  exact clock_rates_mono dep la c hk τs cuts (new := new) (old := old)
    (fun s w => Readout.readingPrefix_le dep la c hk w a b s)

/-- Compare with the previous pair calculation using only local readings.
The same service payments, gates and device allowance apply on both sides. -/
theorem reading_rates_le_local (a b : ℝ) :
    let old := fun s (w : U) =>
      (W w).accruedFrames (Readout.localBill dep la c hk w a b) s
    let new := Readout.readingPrefix dep la c hk a b
    clockCost dep la c hk τs cuts new ≤ clockCost dep la c hk τs cuts old ∧
      clockCredit dep la c hk τs cuts old ≤ clockCredit dep la c hk τs cuts new := by
  intro old new
  exact clock_rates_mono dep la c hk τs cuts (new := new) (old := old)
    (fun s w => Readout.readingPrefix_le_local dep la c hk w a b s)

private theorem heard_le_commands (j : Fin R) :
    ENNReal.ofReal (crossingSlots kn.speedBound (heardFrames dep la c kn p j t)) ≤
      (n (actual p) j : ℝ≥0∞) + endpoint := by
  have h := heardFrames_le_plays dep la c hk p j t
  refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [issueCount,Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [commandPosition_played dep la c hk]
  unfold actualAt
  split <;> cases commandPosition dep la c hk p j k <;> simp

/-- The interval count proves commands inside the horizon. Only the
first-cover count can borrow commands from the following callback. -/
private theorem witness_le_commands (j : Fin R) :
    witness j ≤ (n (actual p) j : ℝ≥0∞) + endpoint :=
  max_le (le_add_right (Nat.cast_le.mpr (Service.intervals_le dep la c hk p j (K p j t))))
    (heard_le_commands dep la c hk t p j)

private theorem clockFunds_eq (j : Fin R) :
    haveAt j = max (n (forced p) j : ℝ≥0∞) (witness j - (missingQuota j : ℝ≥0∞)) +
      (wireAt t) j p := by
  unfold clockFunds
  change ENNReal.ofReal (max (n (forced p) j : ℝ)
    (max (certified j : ℝ) (crossingSlots kn.speedBound (heardFrames dep la c kn p j t)) -
      (missingQuota j : ℝ))) + _ = _
  rw [ENNReal.ofReal_max,ENNReal.ofReal_sub _ (Nat.cast_nonneg _),ENNReal.ofReal_max,
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

/-- Returning the unused quota to both sides makes the choice exact.
Compare individual slots, disjoint intervals and first covers on
each route. Only the individual slots also reduce the demand. -/
theorem clockRoute_eq (j : Fin R) :
    want j + missingQuota j = blocks dep t * B ∧
    haveAt j + (missingQuota j : ℝ≥0∞) =
      max ((n (forced p) j : ℝ≥0∞) + (missingQuota j : ℝ≥0∞)) (witness j) + (wireAt t) j p := by
  constructor
  · have h : cap (forced p) j ≤ blocks dep t * m := min_le_left ..
    rw [clockDemand,Nat.add_right_comm,Nat.add_sub_of_le h,← Nat.mul_add,
      Nat.add_sub_of_le (quota_le dep)]
  rw [clockFunds_eq,add_right_comm,← max_add_add_right,tsub_add_eq_max,max_comm (witness j),
    ← max_assoc,max_eq_left (le_add_left le_rfl)]

private theorem route_payment (j : Fin R) :
    ((cap (actual p) j + padN : ℕ) : ℝ≥0∞) + haveAt j ≤
      (want j : ℝ≥0∞) + (((n (actual p) j : ℝ≥0∞) + (wireAt t) j p) + endpoint) := by
  obtain ⟨hq,hf'⟩ := clockRoute_eq dep la c hk τs cuts t p j
  have h := (cap_mono dep la c hk τs cuts t p (y := actual p)
    (Service.forcedAt_command dep la c hk p) j).2
  have hs : cap (actual p) j + padN ≤ blocks dep t * B := by
    refine (Nat.add_le_add_right (min_le_left ..) _).trans_eq ?_
    rw [← Nat.mul_add,Nat.add_sub_of_le (quota_le dep)]
  apply (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top (missingQuota j))).mp
  rw [add_assoc,hf',add_right_comm (want j : ℝ≥0∞),← Nat.cast_add (want j),hq,
    add_right_comm _ ((wireAt t) j p),← add_assoc,← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [← max_add_add_left]
  refine max_le ?_ (add_le_add (Nat.cast_le.mpr hs) (witness_le_commands dep la c hk t p j))
  rw [← add_assoc ((blocks dep t * B : ℕ) : ℝ≥0∞),← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
  unfold clockDemand at hq
  exact le_add_right (Nat.cast_le.mpr (by omega))

private theorem room_payment :
    request (actual p) + paidIn ≤ debit + (funds (actual p) + unitP * extra) := by
  have h := sum_le_sum (s := univ) fun j _ => route_payment dep la c hk τs cuts t p j
  simp only [Nat.cast_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Balance.wireBill,roomMean,Balance.unitPrice,← mul_assoc _ _ (∑ j, (wireAt t) j p)]
  simp only [Nat.cast_add, Nat.cast_sum,rounding,← mul_add]
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.cast_mul,nsmul_eq_mul] at h ⊢
  exact mul_le_mul_right h (Balance.unitPrice R c)

private theorem funds_bound :
    paidIn ≤ unitP * (Balance.slots dep t p : ℝ≥0∞) +
      unitP * (Balance.source dep t p : ℝ≥0∞) + unitP * extra := by
  have hs (x : Mask) (j : Fin R) : n x j ≤ K p j t :=
    (sum_le_sum (s := range (K p j t)) (fun k _ => Bool.toNat_le (x j k))).trans (by simp)
  rw [← mul_add,← mul_add,Balance.slots,Balance.source,Nat.cast_sum,Nat.cast_sum]
  refine mul_le_mul_right ?_ _
  rw [show extra = ∑ _j : Fin R, endpoint by simp,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [clockFunds_eq,add_right_comm]
  refine add_le_add (max_le (le_add_right (Nat.cast_le.mpr (hs _ _)))
    ((tsub_le_self ..).trans ((witness_le_commands dep la c hk t p j).trans
      (add_le_add (Nat.cast_le.mpr (hs _ _)) le_rfl)))) ?_
  rw [blockPrice,Nat.cast_mul,mul_comm (blocks dep t : ℝ≥0∞)]
  exact mul_le_mul_right ((sum_le_sum (fun _ _ => Direct.wireCharge_le_one ..)).trans (by simp)) _

include hR in
private theorem clockFunds_finite : paidIn ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    have := Balance.unitPrice_ne_top c hR
    finiteness) (funds_bound dep la c hk τs cuts t p)

local notation "netClock" => clockBalance dep la c hk τs cuts t p timing
local notation "targetSlots" => unitP * (ref t p : ℝ≥0∞)
local notation "spareSlots" => unitP * (issued t p : ℝ≥0∞)
local notation "staleCost" => c.missed * roomMean
  (fun j w => (exposed dep la c hk τs cuts t j w : ℝ≥0∞)) p

/-- Compare the same timing charge and wire allowance with service
evaluated at all commands actually issued, before callback erasure. -/
def issuedBalance : ℝ≥0∞ × ℝ≥0∞ :=
  let d := request (actual p) + timing t p
  (d - (funds (actual p)), (funds (actual p)) - d)

/-- The gap to the most commands the cache and timing bands allow.
Recompute the demand for those commands before subtracting credit. -/
def serviceWidth : ℝ≥0∞ :=
  debit + (funds (possible p)) - (request (possible p) + paidIn)

local notation "issuedNet" => issuedBalance dep la c hk τs cuts t p timing
local notation "width" => serviceWidth dep la c hk τs cuts t p

private theorem forced_request : debit = request (forced p) := by
  simp only [clockDemand,sum_add_distrib,rounding]

private theorem feedback_funds : (funds (forced p)) ≤ paidIn := by
  rw [Balance.wireBill,roomMean,Balance.unitPrice,← mul_assoc _ _ (∑ j, (wireAt t) j p),
    ← mul_add,Nat.cast_sum,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  rw [clockFunds_eq]
  exact add_le_add (le_max_left ..) le_rfl

/-- On the same inputs the interval cannot be wider than the price of
the difference between possible and forced commands. -/
theorem serviceWidth_le :
    width ≤ unitP * (((∑ j, n (possible p) j) - ∑ j, n (forced p) j : ℕ) : ℝ≥0∞) := by
  have hl := (room_bounds dep la c hk τs cuts t p (x := forced p) (y := possible p)
    (fun j k h => possible_of_actual dep la c hk p j k
      (Service.forcedAt_command dep la c hk p j k h))).1
  rw [serviceWidth,forced_request,tsub_le_iff_left]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl
    (feedback_funds dep la c hk τs cuts t p)) le_rfl)
  rw [← add_assoc,← add_assoc,add_right_comm _ (bill t p),← mul_add,← mul_add,← mul_add,
    ← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
  exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) le_rfl

include hR in
private theorem payment_width :
    debit + (funds (actual p)) ≤ request (actual p) + paidIn + width := by
  have h := (room_bounds dep la c hk τs cuts t p (x := actual p) (y := possible p)
    (possible_of_actual dep la c hk p)).2
  have hp : request (possible p) ≠ ⊤ :=
    ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _)
  have hh : request (possible p) + (funds (actual p)) ≤
      request (actual p) + (funds (possible p)) := by
    rw [← add_assoc,← add_assoc,← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add]
    exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) le_rfl
  apply (ENNReal.add_le_add_iff_right hp).mp
  calc
    _ = debit + (request (possible p) + (funds (actual p))) := by ac_rfl
    _ ≤ debit + (request (actual p) + (funds (possible p))) := add_le_add le_rfl hh
    _ = request (actual p) + (debit + (funds (possible p))) := add_left_comm ..
    _ ≤ request (actual p) + (request (possible p) + paidIn + width) :=
      add_le_add le_rfl le_add_tsub
    _ = _ := by ac_rfl

include hR in
/-- Price both errors of replacing the issued commands in the timing
balance. The inequality survives a sign change between due and spare.
Only the fixed endpoint can make the estimate too favorable. -/
theorem clockBalance_error :
    (netClock).1 + (issuedNet).2 ≤ (issuedNet).1 + (netClock).2 + width ∧
    (issuedNet).1 + (netClock).2 ≤ (netClock).1 + (issuedNet).2 + unitP * extra := by
  have ha := funds_finite dep la c hk τs hR cuts t p (actual p)
  have hb' := clockFunds_finite dep la c hk τs hR cuts t p
  by_cases ht' : timing t p = ⊤
  · simp only [clockBalance,issuedBalance,ht',add_top,ENNReal.top_sub ha,
      ENNReal.top_sub hb',top_add,le_refl,and_self]
  have hq (v : ℕ) : unitP * (v : ℝ≥0∞) + timing t p ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR)
      (ENNReal.natCast_ne_top _),ht'⟩
  constructor
  · refine signed_deviation hb' (hq _) ?_
    rw [add_right_comm _ (timing t p),add_right_comm _ (timing t p) paidIn,
      add_right_comm _ (timing t p) width]
    exact add_le_add (payment_width dep la c hk τs hR cuts t p) le_rfl
  refine signed_deviation ha (hq _) ?_
  rw [add_right_comm _ (timing t p),add_right_comm _ (timing t p) (funds (actual p)),
    add_right_comm _ (timing t p) (unitP * extra),add_assoc debit]
  exact add_le_add (room_payment dep la c hk τs cuts t p) le_rfl

/-- Compare the signed balances before taking any expectation.
The two sides are the overcharge and undercharge, respectively. -/
def clockError : ℝ≥0∞ × ℝ≥0∞ :=
  let a := (netClock).1 + (issuedNet).2
  let b := (issuedNet).1 + (netClock).2
  (a - b, b - a)

local notation "excessAt" => clockError dep la c hk τs cuts
local notation "widthAt" => serviceWidth dep la c hk τs cuts

/-- Before subtracting unused quota, either the disjoint intervals or
the distinct first covers can pay for the same commands. Compare them
per speaker before averaging, even when the winning test changes. -/
def serviceEvidence := unitP * ∑ j, witness j

local notation "evidence" => serviceEvidence dep la c hk t p
local notation "capacity" => unitP * (Balance.slotCapacity dep t p : ℝ≥0∞)

private theorem evidence_receipt :
    debit + evidence + bill t p ≤ unitP * (Balance.source dep t p : ℝ≥0∞) + paidIn := by
  rw [serviceEvidence,Balance.wireBill,roomMean,Balance.unitPrice,← mul_assoc _ _ (∑ j, (wireAt t) j p),
    ← mul_add,← mul_add,← mul_add,Balance.source,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  obtain ⟨hq,hf⟩ := clockRoute_eq dep la c hk τs cuts t p j
  apply (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top (missingQuota j))).mp
  rw [add_assoc ((blocks dep t * B : ℕ) : ℝ≥0∞),hf,add_right_comm,
    add_right_comm (want j : ℝ≥0∞),← Nat.cast_add,hq,add_assoc]
  exact add_le_add le_rfl (add_le_add (le_max_right ..) le_rfl)

private theorem possible_capacity :
    unitP * (Balance.source dep t p : ℝ≥0∞) + unitP * ((∑ j, n (possible p) j : ℕ) : ℝ≥0∞) ≤
      capacity + request (possible p) := by
  rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add]
  refine mul_le_mul_right (Nat.cast_le.mpr ?_) _
  rw [Balance.source,Balance.slotCapacity,rounding,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h : n (possible p) j ≤ K p j t :=
    (sum_le_sum (fun _ _ => Bool.toNat_le _)).trans (by simp)
  have he : blocks dep t * m + padN = blocks dep t * B := by
    rw [← Nat.mul_add,Nat.add_sub_of_le (quota_le dep)]
  unfold cappedFor afterProbes demand
  omega

include hR in
/-- Independent of any classifier for requests. The uncertainty in the
signed service price can only spend capacity left over after the
larger count. Crossing a frame twice earns no extra reduction. -/
theorem serviceWidth_coverage :
    width ≤ capacity - evidence := by
  have hu := Balance.unitPrice_ne_top c hR
  have hx : evidence ≠ ⊤ := ENNReal.mul_ne_top hu
    (ENNReal.sum_ne_top.mpr fun j _ => ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,ENNReal.ofReal_ne_top⟩)
      (witness_le_commands dep la c hk t p j))
  have hy := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hu (ENNReal.natCast_ne_top (∑ j, want j)),
      funds_finite dep la c hk τs hR cuts t p (possible p)⟩
  refine (signed_mono hx hy ?_).1
  calc
    _ = (debit + evidence + bill t p) + unitP * ((∑ j, n (possible p) j : ℕ) : ℝ≥0∞) := by ac_rfl
    _ ≤ unitP * (Balance.source dep t p : ℝ≥0∞) + paidIn +
        unitP * ((∑ j, n (possible p) j : ℕ) : ℝ≥0∞) :=
      add_le_add (evidence_receipt dep la c hk τs cuts t p) le_rfl
    _ ≤ _ := by
      rw [add_right_comm,← add_assoc capacity]
      exact add_le_add (possible_capacity dep la c hk τs cuts t p) le_rfl

include hk in
private theorem evidence_limit :
    evidence ≤ capacity + unitP * extra := by
  rw [serviceEvidence,← mul_add,Balance.slotCapacity,Nat.cast_sum,
    show extra = ∑ _j : Fin R, endpoint by simp,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun j _ => ?_) _
  refine (witness_le_commands dep la c hk t p j).trans (add_le_add (Nat.cast_le.mpr ?_) le_rfl)
  exact le_max_of_le_left ((sum_le_sum (fun _ _ => Bool.toNat_le _)).trans (by simp))

include hR in
/-- Every unit of sustained service evidence removes a unit from
the maximum service approximation error. Both are evaluated on the
same network law, without an assumption on the playback rate. -/
theorem serviceWidth_rate_add_coverage :
    (longRun fun s => ∫⁻ w, widthAt s w ∂unifiedMeasure) +
      Balance.earnedRate (fun s w => serviceEvidence dep la c hk s w) ≤
        (Z).avgExpectedCost unifiedMeasure (W) la c := by
  let v := fun s w => serviceEvidence dep la c hk s w
  let k := fun s w => unitP * (Balance.slotCapacity dep s w : ℝ≥0∞)
  have hs (s : Time) (w : U) : widthAt s w + v s w ≤ k s w + unitP * extra := by
    refine (add_le_add (serviceWidth_coverage dep la c hk τs hR cuts s w) le_rfl).trans ?_
    rw [tsub_add_eq_max]
    exact max_le (le_add_right le_rfl) (evidence_limit dep la c hk s w)
  have he : unitP * extra ≠ ⊤ :=
    ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
  refine le_trans ?_ (Balance.slotCapacity_rate dep la c hR)
  refine le_trans ?_ (Callback.drop_constant (a := fun s => ∫⁻ w, k s w + unitP * extra
    ∂unifiedMeasure) he (fun s => by rw [lintegral_add_right _ measurable_const,lintegral_const,
      measure_univ,mul_one]))
  simpa only [zero_add,one_mul,Balance.earnedRate,v] using Service.sustain (q := 0) (a := 1)
    (f := fun s => ∫⁻ w, widthAt s w ∂unifiedMeasure)
    (g := fun s => ∫⁻ w, v s w ∂unifiedMeasure)
    (h := fun s => ∫⁻ w, k s w + unitP * extra ∂unifiedMeasure)
    (fun s => by rw [zero_mul,zero_add,one_mul]; exact
      (le_lintegral_add ..).trans (lintegral_mono (hs s)))

include hR in
/-- The crossing endpoint disappears after integration and division by
time. Excess cost from uncertain commands is controlled by the width
on the same draws, including when a surplus becomes a shortfall. -/
theorem clockError_rate :
    (longRun fun s => ∫⁻ w, (excessAt s w timing).2 ∂unifiedMeasure) = 0 ∧
    (longRun fun s => ∫⁻ w, (excessAt s w timing).1 ∂unifiedMeasure) ≤
      (longRun fun s => ∫⁻ w, widthAt s w ∂unifiedMeasure) := by
  constructor
  · have he : unitP * extra ≠ ⊤ :=
      ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    have hz : longRun (fun _ => (0 : ℝ≥0∞)) = 0 := by simp [longRun]
    refine le_antisymm (le_trans ?_ hz.le) zero_le
    refine Callback.drop_constant he fun s => ?_
    rw [zero_add]
    refine le_trans (lintegral_mono (g := fun _ => unitP * extra) fun w =>
      tsub_le_iff_left.mpr (clockBalance_error dep la c hk τs hR cuts s w timing).2) ?_
    rw [lintegral_const,measure_univ,mul_one]
  refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right
    (lintegral_mono fun w => ?_) _)
  exact tsub_le_iff_left.mpr (clockBalance_error dep la c hk τs hR cuts s w timing).1

omit pop [DecidableEq H] [Fintype H] in
private theorem add_clock {s i q base d l a u e w f ask clock due spare : ℝ≥0∞}
    (hi : i ≠ ⊤) (hf' : f ≠ ⊤)
    (hs : s + i + q ≤ base + d + l)
    (hd : d + a + f ≤ ask + (i + w + e) + u)
    (he : ask + clock + spare = f + due) :
    s + clock + (q + a + spare) ≤ base + e + (l + (w + (due + u))) := by
  apply (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨hi,hf'⟩)).mp
  calc
    _ = (s+i+q) + (a+f) + (clock+spare) := by ac_rfl
    _ ≤ base+d+l + (a+f) + (clock+spare) := add_le_add (add_le_add hs le_rfl) le_rfl
    _ = base+l + (d+a+f) + (clock+spare) := by ac_rfl
    _ ≤ base+l + (ask+(i+w+e)+u) + (clock+spare) := add_le_add (add_le_add le_rfl hd) le_rfl
    _ = base+l+(i+w+e)+u + (ask+clock+spare) := by ac_rfl
    _ = _ := by rw [he]; ac_rfl

private theorem clock_demand_le :
    targetSlots + unitP * (δ : ℝ≥0∞) + paidIn ≤
      debit + (spareSlots + bill t p + unitP * extra) + staleCost := by
  have hh := room_payment dep la c hk τs cuts t p
  rw [Nat.cast_add,mul_add] at hh
  have hd : targetSlots ≤ unitP * ((∑ j, cap (actual p) j : ℕ) : ℝ≥0∞) + staleCost := by
    have h := mul_le_mul_right (Nat.cast_le (α := ℝ≥0∞) |>.mpr
      (target_le_fresh dep la c hk τs cuts t p)) unitP
    rw [Nat.cast_add,mul_add] at h
    simp only [cappedFor,actual_idle,freshTarget,roomMean,Balance.unitPrice,mul_assoc,Nat.cast_sum] at h ⊢
    exact h
  refine (add_le_add (add_le_add hd le_rfl) le_rfl).trans ?_
  rw [add_right_comm _ staleCost,add_right_comm _ staleCost]
  exact add_le_add hh le_rfl

include ht hf hR in
private theorem clock_payment :
    service t p + timing t p + (unitP * (Balance.source dep t p : ℝ≥0∞) + (netClock).2) ≤
      unitP * (Balance.slots dep t p : ℝ≥0∞) +
        unitP * ENNReal.ofReal (edge dep τs p + (R : ℝ) * crossingEdge dep kn) +
        (skips t p + (bill t p + ((netClock).1 + staleCost))) := by
  have h0 : 0 ≤ crossingEdge dep kn := by unfold crossingEdge; positivity
  have hi : 0 ≤ edge dep τs p := sum_nonneg fun j _ => padCost_nonneg dep τs p j
  rw [ENNReal.ofReal_add hi (mul_nonneg (Nat.cast_nonneg _) h0), ENNReal.ofReal_mul
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast,mul_add,
    ← add_assoc (unitP * (Balance.slots dep t p : ℝ≥0∞))]
  rw [prefix_eq dep c t p]
  refine add_clock (ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR) (ENNReal.natCast_ne_top _))
    (clockFunds_finite dep la c hk τs hR cuts t p) (payment dep la c hk τs ht hf t p)
    (clock_demand_le dep la c hk τs cuts t p) ?_
  simp only [clockBalance,add_tsub_eq_max,max_comm]

include ht hf hR hb in
/-- One residual for timing and command availability. Its
opposite part is credited at its lower rate under the very same law. -/
theorem receiver_add_clockBalance {budget : ℝ≥0∞}
    (split : Balance.TimingSplit dep la c kn timing budget) :
    receiverPrefixRate dep la c (kn := kn) +
      (gross + clockCredit dep la c hk τs cuts timing) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        ((budget +
          (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + Pace.jumpRate dep la c kn)) +
          (c.missed * Direct.wireDebit dep τs cuts + (clockCost dep la c hk τs cuts timing +
            c.missed * longRun (fun s => Erasure.expectedCount
              (exposed dep la c hk τs cuts s))))) := by
  let e := exposed dep la c hk τs cuts
  let g := fun s w => (clockBalance dep la c hk τs cuts s w timing).1
  let f := fun s w => g s w + c.missed * roomMean (fun j w => (e s j w : ℝ≥0∞)) w
  have hu := Balance.split_rate c f g e (exposed_measurable dep la c hk τs hb cuts)
    (fun _ _ => le_rfl)
  exact Balance.receiver_add_balance dep la c hk τs cuts hR hb timing f split hu
    (fun s w => (clockBalance dep la c hk τs cuts s w timing).2)
    (fun w => edge dep τs w + R * crossingEdge dep kn)
    ((integrable_edge dep τs).add (integrable_const _))
    (fun s w => clock_payment dep la c hk τs ht hf hR cuts s w timing)


include hR in
theorem clockCredit_ne_top : clockCredit dep la c hk τs cuts timing ≠ ⊤ := by
  let y := fun s w => unitP * (Balance.slots dep s w : ℝ≥0∞) +
    unitP * (Balance.source dep s w : ℝ≥0∞)
  have hs := shift_rate y (fun s w => (W w).accruedCost ((Z).plays (W w) la) c s) 0 gross (by
    intro s h w
    rw [zero_mul,add_zero,← Balance.slot_eq dep la c]
    exact add_le_add le_rfl (source_le dep c hR s w h.le))
  rw [add_zero] at hs
  have hu : longRun (fun s => ∫⁻ w,
      (clockBalance dep la c hk τs cuts s w timing).2 ∂unifiedMeasure) ≤
      longRun (fun s => ∫⁻ w, y s w ∂unifiedMeasure) := by
    have he : unitP * extra ≠ ⊤ :=
      ENNReal.mul_ne_top (Balance.unitPrice_ne_top c hR)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    refine Callback.drop_constant he fun s => ?_
    refine (lintegral_mono (fun w => (tsub_le_self ..).trans
      (funds_bound dep la c hk τs cuts s w))).trans ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨(unified_silence_avgExpectedCost_lt_top dep la c).ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩)
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (hu.trans hs))

/-- The same certified service is valid for every timing charge. Once the
wire is fully paid, there is no remaining service charge on that
speaker and its actual first covers also reduce the timing charge. -/
def shortExposure (j : Fin R) : ℝ≥0∞ :=
  if wide j then 0 else ((unconfirmedFresh dep la c hk τs t j p + padN : ℕ) : ℝ≥0∞)

variable (kn) in
def heardCredit (j : Fin R) : ℝ≥0∞ :=
  if wide j then ENNReal.ofReal (crossingSlots kn.speedBound (heardFrames dep la c kn p j t))
  else 0

local notation "unpaid" => shortExposure dep la c hk τs cuts t p
local notation "cover" => heardCredit dep la c kn cuts t p

include hb in
private theorem shortExposure_le (j : Fin R) :
    (want j : ℝ≥0∞) + cover j ≤ unpaid j + haveAt j := by
  by_cases hg : wide j
  · obtain ⟨hq,hf'⟩ := clockRoute_eq dep la c hk τs cuts t p j
    have he (k : ℕ) : Direct.chosen dep la c hk τs cuts j k p = 1 :=
      Direct.wireCharge_full dep j (τs j) k _ _ p hg.1 hg.2
    simp only [blockPrice,he,sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_mul,
      Nat.mul_comm B (blocks dep t)] at hf'
    rw [shortExposure,heardCredit,ite_eq_left hg,ite_eq_left hg,zero_add]
    apply (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top (missingQuota j))).mp
    rw [hf',add_right_comm,← Nat.cast_add,hq,add_comm]
    exact add_le_add ((le_max_right ..).trans (le_max_right ..)) le_rfl
  rw [clockFunds_eq]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (le_max_left ..) le_rfl))
  simp only [clockDemand,cappedFor,afterProbes,shortExposure,heardCredit,
    hg,decide_false,Bool.false_eq_true,ite_false,add_zero,Nat.cast_add,unconfirmedFresh]
  rw [add_right_comm _ _ ((n (forced p) j : ℝ≥0∞) + (wireAt t) j p),add_comm
    (idleAt (forced p) j : ℝ≥0∞)]
  refine add_le_add ((Nat.cast_le.mpr (min_le_right ..)).trans ?_) le_rfl
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add le_rfl (Direct.late_le_wire dep la c hk τs hb cuts t j p)) le_rfl

include hb in
theorem clockBalance_le :
    (clockBalance dep la c hk τs cuts t p timing).1 ≤
      unitP * (∑ j, unpaid j) + (timing t p - unitP * (∑ j, cover j)) := by
  have h := sum_le_sum (s := univ) fun j _ => shortExposure_le dep la c hk τs hb cuts t p j
  rw [sum_add_distrib,sum_add_distrib] at h
  have hh := mul_le_mul_right h (Balance.unitPrice R c)
  rw [mul_add,mul_add,← Nat.cast_sum] at hh
  rw [clockBalance,tsub_le_iff_right,add_right_comm]
  refine (add_le_add le_rfl (show timing t p ≤ unitP * (∑ j, cover j) +
    (timing t p - unitP * (∑ j, cover j)) from le_add_tsub)).trans ?_
  rw [← add_assoc]
  exact add_le_add hh le_rfl

include hb in
/-- The residual under the full law is bounded by short-route exposure
plus the unpaid timing cost, with the positive part inside the average. -/
theorem clockCost_le :
    clockCost dep la c hk τs cuts timing ≤
      longRun fun s => ∫⁻ w, unitP * (∑ j, shortExposure dep la c hk τs cuts s w j) +
        (timing s w - unitP * (∑ j, heardCredit dep la c kn cuts s w j)) ∂unifiedMeasure := by
  refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right ?_ _)
  exact lintegral_mono fun w => clockBalance_le dep la c hk τs hb cuts s w timing

section Motion
variable (step : ℝ) (guide : UnifiedSpace H R → Fin R → ℕ → Option (ℝ × ℝ))
local notation "claim" => Service.motionAt dep la c hk guide p
local notation "offered" => Position.offerAt dep la c hk p

/-- A fresh opportunity can be charged either to a failed local guard
test or to the total motion correction. Never charge more than the
number of selected fresh opportunities. -/
def motionIdle (j : Fin R) : ℝ≥0∞ :=
  min (idleAt (fun _ _ => false) j : ℝ≥0∞)
    (idleAt claim j + ENNReal.ofReal (Service.motionDebit dep la c hk step guide p j (K p j t)))

theorem unconfirmedFresh_le_motion (hs : 0 < step) (j : Fin R) :
    (unconfirmedFresh dep la c hk τs t j p : ℝ≥0∞) ≤
      motionIdle dep la c hk τs t p step guide j := by
  refine le_min (Nat.cast_le.mpr ?_) ?_
  · unfold unconfirmedFresh idleFor
    refine sum_le_sum fun k _ => ?_
    split
    next h => rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.1,by simp⟩]
    exact Nat.zero_le _
  let bad := Service.Cone.unsupported kn.speedBound (tp).playout.gain (offered j) (guide p j)
  have hc : unconfirmedFresh dep la c hk τs t j p ≤ idleAt claim j +
      ∑ k ∈ range (K p j t), bad k := by
    unfold unconfirmedFresh idleFor
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    split
    next h =>
      by_cases ha : claim j k
      · have hn : ¬ Service.coneAt dep la c hk p j k :=
          fun hc => h.2.2.2 (Service.coneAt_forced dep la c hk p j k hc)
        have he : bad k = 1 := by
          change (claim j k && !Service.coneAt dep la c hk p j k).toNat = 1
          simp [ha,hn]
        rw [he]
        exact Nat.le_add_left ..
      rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.1,ha⟩]
      exact Nat.le_add_right ..
    exact Nat.zero_le _
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,← ENNReal.ofReal_natCast (∑ k ∈ range (K p j t), bad k)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (Service.Cone.unsupported_le kn.speedBound (tp).playout.gain (offered j)
      step (guide p j) hk.speedBound_nonneg hs _))

/-- Short-route charge, including the same integer rounding as
`shortExposure`. The fully paid routes keep their crossing credit. -/
def motionExposure (j : Fin R) : ℝ≥0∞ :=
  if wide j then 0 else motionIdle dep la c hk τs t p step guide j + ((padN : ℕ) : ℝ≥0∞)

def motionCost := longRun fun s => ∫⁻ w,
  unitP * (∑ j, motionExposure dep la c hk τs cuts s w step guide j) +
    (timing s w - unitP * (∑ j, heardCredit dep la c kn cuts s w j)) ∂unifiedMeasure

include hb in
/-- Replace unresolved fresh-playback outcomes by guard tests and
reference changes before integrating over the full joint law. -/
theorem clockCost_le_motion (hs : 0 < step) :
    clockCost dep la c hk τs cuts timing ≤ motionCost dep la c hk τs cuts timing step guide := by
  refine (clockCost_le dep la c hk τs hb cuts timing).trans ?_
  refine limsup_le_limsup (Eventually.of_forall fun s => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun w => add_le_add (mul_le_mul_right (sum_le_sum fun j _ => ?_) _) le_rfl
  unfold shortExposure motionExposure
  split
  · exact le_rfl
  rw [Nat.cast_add]
  exact add_le_add (unconfirmedFresh_le_motion dep la c hk τs s w step guide hs j) le_rfl

end Motion

end Clock

end Offers

private theorem cap_le (t : Time) (p : U) :
    ref t p ≤ issued t p + L t p + idleK t p := by
  rw [target,Balance.issued,Balance.lost,idle,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun j _ => min_le_right ..

/-- Unused credit for each speaker beyond the number of slots
financed by its quota. This deduction is taken before clipping. -/
def excessDemand (t : Time) (p : U) := issued t p + L t p + idleK t p - ref t p

include hR hb in
/-- Actual units of the shortfall before removing delay increases.
A late block is already paid for and cannot pay twice. -/
theorem joint_eq (clock : Time → U → ℝ≥0∞) (t : ℝ) (p : U) :
    Balance.jointBefore dep la c hk τs cuts ref clock t p =
    unitP * (idleK t p : ℝ≥0∞) + clock t p -
      (bill t p - unitP * (L t p : ℝ≥0∞)) -
      unitP * (excessDemand dep la c hk τs t p : ℝ≥0∞) := by
  have hn : unitP ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hR.ne'))
  have hi := ENNReal.mul_ne_top hn (ENNReal.natCast_ne_top (issued t p))
  have hl := ENNReal.mul_ne_top hn (ENNReal.natCast_ne_top (L t p))
  have he := Balance.late_le_bill dep la c hk τs cuts hb t p
  let e := unitP * (excessDemand dep la c hk τs t p : ℝ≥0∞)
  have hsum : unitP * (ref t p : ℝ≥0∞) + e =
      unitP * ((issued t p + L t p + idleK t p : ℕ) : ℝ≥0∞) := by
    unfold e
    rw [← mul_add,← Nat.cast_add,excessDemand,
      Nat.add_sub_of_le (cap_le dep la c hk τs t p)]
  have heq (a : ℝ≥0∞) : unitP * (ref t p : ℝ≥0∞) + a =
      unitP * ((issued t p + L t p + idleK t p : ℕ) : ℝ≥0∞) + a - e := by
    rw [← hsum,add_right_comm,ENNReal.add_sub_cancel_right
      (show e ≠ ⊤ from ENNReal.mul_ne_top hn (ENNReal.natCast_ne_top _))]
  rw [Balance.jointBefore,heq,tsub_right_comm (b := e),tsub_right_comm (b := e),
    Nat.cast_add,Nat.cast_add,mul_add,mul_add,
    add_assoc,add_assoc,ENNReal.add_sub_cancel_left hi,
    show bill t p = unitP * (L t p : ℝ≥0∞) + (bill t p - unitP * (L t p : ℝ≥0∞)) from
      (add_tsub_cancel_of_le he).symm]
  rw [ENNReal.add_sub_cancel_left hl,← tsub_tsub,ENNReal.add_sub_cancel_left hl]

include ht hf hR hb in
/-- The measured residual replaces the service term of the implemented
receiver. The same clock term is retained inside the positive part. -/
theorem receiver_add_buffer_le (pairs : ℕ) {ratio h : ℝ} (hr : 0 < ratio) (hh : 0 ≤ h) :
    receiverPrefixRate dep la c (kn := kn) + F * ((c.missed : ℝ≥0∞) * slow) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        (Balance.fixedCost dep la c kn pairs ratio + (c.missed * Direct.wireDebit dep τs cuts +
          (joint (ProbeBand.clockPrefix dep la c kn ratio) h + rise h))) :=
  Balance.receiver_add_fraction_le dep la c hk τs cuts ref hR hb ratio pairs hr hh γ
    (edge dep τs) (integrable_edge dep τs) (payment dep la c hk τs ht hf)

include ht hf hR hb in
/-- The same payment and finite endpoint loss apply when the clock
moment is bounded separately from the cache credit. -/
theorem receiver_add_buffer_separate (pairs : ℕ) :
    receiverPrefixRate dep la c (kn := kn) + F * ((c.missed : ℝ≥0∞) * slow) ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c +
        ((probeTimingRate dep la c kn pairs +
          (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + Pace.jumpRate dep la c kn)) +
          (c.missed * Direct.wireDebit dep τs cuts +
            Balance.beforeRate dep la c hk τs cuts ref)) :=
  Balance.receiver_add_fraction_separate dep la c hk τs cuts ref hR hb pairs γ
    (edge dep τs) (integrable_edge dep τs) (payment dep la c hk τs ht hf)

end Service

end Unisono.Solutions.Tight.Bellman.RequestBuffer
