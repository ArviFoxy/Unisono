-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# The capture block contribution to the policy floor

Only a full block can be handed over. At a first crossing, charge the
shortest possible wait for the block containing the last required
lookahead sample. The arrival comparison already permits the policy to
choose which frames to skip. Use its price cap to pay for those skips
before taking expectations, including for policies that depend on the
entire observed history.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false

namespace Arrival
open Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.Streaming (backlog_nonneg)
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

private theorem extend_ge (d : DelayMark ℝ) (hd : ∀ k, 0 ≤ d.scale k) (x y : ℝ) :
    y ≤ d.extend x y := by
  simp only [DelayMark.extend]
  split
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hd _) (Real.exp_pos _).le)
      (le_max_left ..))
  exact le_rfl

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)

private theorem reach_ge (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H)
    (leave release transmit later : ℝ) :
    transmit ≤ (pathDelays θ ω i j).stormReach leave release transmit later
      (baseSplit θ ω i j * baseRtt θ i j) (txNicBase θ ω i) (rxNicBase θ ω j) := by
  have h : transmit ≤ (pathDelays θ ω i j).reach leave release transmit
      (baseSplit θ ω i j * baseRtt θ i j) (txNicBase θ ω i) (rxNicBase θ ω j) := by
    refine le_trans ?_ (le_add_of_nonneg_right (rxNicBase_pos θ ω j).le)
    refine le_trans ?_ (extend_ge (rxMark θ ω j) (fun _ => (Real.exp_pos _).le) _ _)
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (baseSplit_pos θ ω i j).le (baseRtt_nonneg θ i j)))
    refine le_trans ?_ (le_add_of_nonneg_right (txNicBase_pos θ ω i).le)
    refine le_trans ?_ (extend_ge (linkMark θ ω i j) (fun _ => (Real.exp_pos _).le) _ _)
    refine le_trans ?_ (extend_ge (routeMark θ ω i j) (fun _ => (Real.exp_pos _).le) _ _)
    exact extend_ge (txMark θ ω i) (fun _ => (Real.exp_pos _).le) _ _
  unfold PathDelays.stormReach
  split
  · exact h.trans (le_max_left ..)
  exact h

/-- The first delivery witness, even without loss rechecks, includes
all the time up to handover. This also holds for an expired cutoff. -/
theorem handover_le_usable (t T : Time) : min T t ≤ usableAt dep p r t T := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let i := dep.sender
  let j := dep.host r
  have h : min T t ≤ readyAt dep p r t T := by
    by_cases hr : dep.host r = dep.sender
    · rw [readyAt, ite_eq_left hr]
      exact min_le_right ..
    refine le_trans ?_ (readyPass_le dep p r hr t T 0)
    refine min_le_min le_rfl (le_trans ?_ (le_max_left ..))
    refine le_trans ?_ (le_add_of_nonneg_right (backlog_nonneg (hostPaused θ ω j) _))
    refine le_trans ?_ (reach_ge θ ω i j _ _ _ _)
    have hw (x : ℝ) : x ≤ beaconRelease (linkRegime θ i j) (beaconWait θ ω i j) x := by
      simp only [beaconRelease]
      split
      · exact le_add_of_nonneg_right (beaconWait_nonneg ..)
      exact le_rfl
    refine le_trans ?_ (hw _)
    refine le_trans ?_ (le_add_of_nonneg_right (backlog_nonneg (macHolPaused θ ω i j) _))
    refine le_trans ?_ (le_add_of_nonneg_right (backlog_nonneg (outage θ ω i j) _))
    refine le_trans ?_ (le_add_of_nonneg_right (backlog_nonneg (linkPaused θ ω i j) _))
    exact le_trans (le_add_of_nonneg_right (backlog_nonneg (hostPaused θ ω i) t))
      (le_add_of_nonneg_right (le_min (backlog_nonneg (stormLoss θ ω i j) _)
        (le_trans (backlog_nonneg (mediumStorm θ ω i) _) (le_max_left ..))))
  simp only [usableAt]
  split
  · exact le_min (min_le_left ..) (h.trans (le_max_left ..))
  exact min_le_left ..

end Arrival

namespace Bellman

private theorem last_bounds {B : ℕ} (hB : 0 < B) (a j : ℕ) :
    j ≤ captureLast B a j ∧ captureLast B a j < j + a + B := by
  unfold captureLast
  rw [Nat.add_mul, one_mul]
  have := Nat.lt_div_mul_add (a := j + (a - 1)) hB
  have := Nat.div_mul_le_self (j + (a - 1)) B
  omega

private theorem last_periodic {B : ℕ} (hB : 0 < B) (a i j : ℕ) :
    captureLast B a (i*B+j) - (i*B+j) = captureLast B a j - j := by
  unfold captureLast
  rw [Nat.add_assoc, Nat.add_comm (i*B), Nat.add_mul_div_right _ _ hB, Nat.add_right_comm,
    Nat.add_mul]
  omega

private theorem block_sum (v z : ℕ → ℝ) (B N : ℕ)
    (h : ∀ i < N, ∀ j < B, z j ≤ v (i*B+j)) :
    N * (∑ j ∈ range B, z j) ≤ ∑ n ∈ range (N*B), v n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (sum_le_sum fun j hj => h N (Nat.lt_succ_self _) j (mem_range.mp hj))

private theorem blockPrice_eq (rate latency : ℝ) (B a : ℕ) (z : ℝ) :
    captureBlockPrice rate latency B a z =
      ∑ j ∈ range B, min z (capturePrice rate latency B a j) := by
  let f := fun j => min z (capturePrice rate latency B a j)
  suffices ∀ n, (List.range n).foldl (fun x j => x + f j) 0 = ∑ j ∈ range n, f j from this B
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl

private theorem least_latency {a b t d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * max 0 d ≤ arrivalPrice a b t d := by
  simp only [arrivalPrice]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hb (mul_self_nonneg _)))
  apply mul_le_mul_of_nonneg_left _ ha
  split
  · exact le_max_left ..
  exact le_rfl

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (u : ℝ) (p : UnifiedSpace H R) (r : Fin R)

local notation "B" => dep.devBlockSize none
local notation "W" => unifiedWorld dep p
local notation "C" => EvalWeights.ofWeights c
local notation "slow" => Real.exp (-maxClockLogRate) * dep.rate
local notation "fast" => Real.exp maxClockLogRate * dep.rate
local notation "short" => Real.exp (-maxClockLogRate) / dep.rate
local notation "long" => Real.exp maxClockLogRate / dep.rate

omit [DecidableEq H] pop in
private theorem price_eq (j : ℕ) :
    capturePrice dep.rate c.latency B la.val j =
      c.latency * max 0 (((captureLast B la.val j - j : ℕ) : ℝ) * short - long) * short := by
  rw [← maxClockLogRateK_eq]
  rfl

omit [DecidableEq H] pop in
private theorem price_nonneg (j : ℕ) :
    0 ≤ capturePrice dep.rate c.latency B la.val j := by
  rw [price_eq]
  exact mul_nonneg (mul_nonneg c.latency.coe_nonneg (le_max_left ..))
    (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)

private theorem capture_lt {n : ℕ} {T : ℝ} (h : (n : ℝ) < slow * T) :
    (W).source.capture n < T := by
  have ht := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep none 0 (div_nonneg (Nat.cast_nonneg n) dep.rate_pos.le)).2
  rw [devTimeOf_zero _ _ (extractRegular p.1 p.2), sub_zero, sub_zero] at ht
  refine lt_of_le_of_lt ht ?_
  rw [Real.exp_neg, inv_mul_eq_div, mul_comm (dep.rate / _), ← mul_div_assoc] at h
  rw [← mul_div_assoc, div_lt_iff₀ dep.rate_pos]
  exact (lt_div_iff₀' (Real.exp_pos _)).mp h

private theorem elapsed {n m : ℕ} (h : n ≤ m) :
    ((m-n : ℕ) : ℝ) * short ≤ (W).source.capture m - (W).source.capture n := by
  have ht := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep none 0 (div_le_div_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr h) dep.rate_pos.le)).1
  refine le_trans (le_of_eq ?_) ht
  rw [Nat.cast_sub h, ← sub_div, ← mul_div_assoc, ← mul_div_assoc, mul_comm]

private theorem framePrice_ge {n : ℕ} {T : ℝ} (ht : (n : ℝ) + la.val + B ≤ slow * T) :
    capturePrice dep.rate c.latency B la.val n ≤ Arrival.framePrice dep p la r c T n := by
  let m := captureLast B la.val n
  obtain ⟨hn,hm⟩ := last_bounds (dep.devBlockSize_pos none) la.val n
  have hT : (W).source.capture m < T := capture_lt dep p
    (lt_of_lt_of_le (by exact_mod_cast hm) ht)
  have hh : (W).source.capture m ≤ Arrival.handover dep p la n :=
    (W).source.handed_after ((n + (la.val-1)) / B)
  have hw := (le_min hT.le hh).trans (Arrival.handover_le_usable dep p r _ T)
  have hd : ((m-n : ℕ) : ℝ) * short - long ≤ Arrival.delay dep p la r T n := by
    unfold Arrival.delay
    have hnm : n ≤ m := hn
    linarith only [elapsed dep p hnm, hw]
  rw [price_eq]
  refine mul_le_mul ((mul_le_mul_of_nonneg_left (max_le_max le_rfl hd)
    c.latency.coe_nonneg).trans (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg))
    (captureAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep n).1 (div_nonneg (Real.exp_pos _).le dep.rate_pos.le) ?_
  exact (mul_nonneg c.latency.coe_nonneg (le_max_left ..)).trans
    (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg)

local notation "blockBill" => captureBlockPrice dep.rate c.latency B la.val

/-- The last partial block and any lookahead still outside the horizon
are omitted. Their cost is a boundary term independent of the horizon. -/
private theorem sum_ge (T : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ((slow * T - (la.val + (B : ℝ))) / B - 1) * blockBill z ≤
      ∑ n ∈ Arrival.captured dep p T, min z (Arrival.framePrice dep p la r c T n) := by
  let x := (slow * T - (la.val + (B : ℝ))) / B
  let N := ⌊x⌋₊
  have hB := dep.devBlockSize_pos none
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have en (n : ℕ) (hn : n < N*B) : (n : ℝ) < slow * T - (la.val + (B : ℝ)) := by
    have hN : 0 < ⌊x⌋₊ := (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hn))
    have hx := Nat.floor_le (Nat.floor_pos.mp hN |> zero_le_one.trans)
    have hmul : ((N*B : ℕ) : ℝ) ≤ slow * T - (la.val + (B : ℝ)) := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hBr).mp hx
    exact (Nat.cast_lt.mpr hn).trans_le hmul
  rw [blockPrice_eq]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show x-1 ≤ (N : ℝ) by linarith only [Nat.lt_floor_add_one x])
    (sum_nonneg fun j _ => le_min hz (price_nonneg dep la c j))) ?_
  let v := fun n => min z (Arrival.framePrice dep p la r c T n)
  refine le_trans (block_sum v _ B N ?_) ?_
  · intro i hi j hj
    have h := en _ (lt_of_lt_of_le (Nat.add_lt_add_left hj (i*B))
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi))
    refine min_le_min le_rfl (le_trans ?_ (framePrice_ge dep la c p r (n := i*B+j)
      (by linarith only [h])))
    rw [price_eq, price_eq, last_periodic hB]
  · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      exact (Arrival.mem_captured dep p).mpr (capture_lt dep p
        ((en n (mem_range.mp hn)).trans_le (sub_le_self _ (by positivity))))
    · intro n _ _
      refine le_min hz (mul_nonneg ?_ (sub_nonneg.mpr
        ((W).source.capture_strictMono (Nat.lt_succ_self n)).le))
      exact (mul_nonneg c.latency.coe_nonneg (le_max_left ..)).trans
        (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg)

open Arrival (holeLoss holeLoss_pos)

private def lateStart : ℝ :=
  ∑ j : Fin R, max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device j))


omit [DecidableEq H] pop in
private theorem deficit_eq :
    captureDeficit dep.rate u = fast - (1-u)*slow := by rw [← maxClockLogRateK_eq]; rfl

private theorem gap_le {T : ℝ} (hT : 0 < T) (hu : u < 1) :
    crossingUnitGap (1-u) (holeLoss c u) (↑(Arrival.captured dep p T).card)
      (speakerSampleCount dep p r T)
      (Arrival.adjacentMisses (Arrival.forcedAt dep p la r T) (speakerSampleCount dep p r T)) ≤
    captureDeficit dep.rate u * T + (2 + (1-u) * (slow * lateStart dep p + 2)) := by
  have hs := (sub_pos.mpr hu).le
  have hp := dep.rate_pos
  have hC : ((Arrival.captured dep p T).card : ℝ) ≤ fast * T + 1 := by
    unfold Arrival.captured
    refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
    rw [card_range, mul_comm (Real.exp maxClockLogRate)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hK : slow * (T - lateStart dep p) - 1 ≤ (speakerSampleCount dep p r T : ℝ) := by
    refine le_trans ?_ (speakerSampleCount_bounds dep p r hT).1
    refine sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) (by positivity)) le_rfl
    exact single_le_sum (f := fun j => max 0 (PathSample.devStartTime (extractDyn p.2)
      (dep.device j))) (fun _ _ => le_max_left ..) (mem_univ r)
  rw [deficit_eq]
  have hL : 1-u ≤ holeLoss c u := le_max_left ..
  refine le_trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg _))) ?_
  change ((Arrival.captured dep p T).card : ℝ) - (1-u)*((speakerSampleCount dep p r T : ℝ)-1)
    + 1 ≤ _
  linarith only [hC, mul_le_mul_of_nonneg_left hK hs]

/-! ## Combining delay and tracking

At delay x the tracking cost is at least its tangent at x = t - v.
Pay the slope out of the latency weight. The remaining latency weight
can still price the wait until handover. Clipping the tangent with a
quartic gives a finite omission price even for unbounded targets.
-/

private def residual (c : Weights) (v : ℝ) : Weights :=
  { c with latency := ((c.latency : ℝ) - trackingSlope (c.tracking : ℝ) v).toNNReal, tracking := 0 }

private def rebate (v w t : ℝ) : ℝ := t - t^4 / (4*w^3) - v/2

section Algebra
omit pop

private theorem cut_eq (w : ℝ) : targetCut w = 3/4*w := by
  change w - w / ((1+1)*(1+1)) = _
  ring

private theorem rebate_le {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (t : ℝ) :
    rebate v w t ≤ targetCut w := by
  rw [rebate, cut_eq]
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  have h := mul_nonneg (sq_nonneg (t-w))
    (add_nonneg (sq_nonneg (t+w)) (show 0 ≤ 2*w^2 by positivity))
  linarith only [h]

private theorem slope_eq (v : ℝ) : trackingSlope (c.tracking : ℝ) v = c.tracking * (v+v) := rfl

private theorem slope_nn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ trackingSlope (c.tracking : ℝ) v :=
  mul_nonneg c.tracking.coe_nonneg (add_nonneg hv hv)

private theorem residual_eq {v : ℝ} (hs : trackingSlope (c.tracking : ℝ) v ≤ c.latency) :
    ((residual c v).latency : ℝ) = c.latency - trackingSlope (c.tracking : ℝ) v :=
  Real.coe_toNNReal _ (sub_nonneg.mpr hs)

omit [DecidableEq H] in
private theorem credit_eq (v : ℝ) :
    trackingCredit dep.rate c.tracking v = short * trackingSlope (c.tracking : ℝ) v := by
  rw [← maxClockLogRateK_eq]
  rfl

private theorem tangent {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w)
    (hs : trackingSlope (c.tracking : ℝ) v ≤ c.latency) (t d : ℝ) :
    ((residual c v).latency : ℝ) * max 0 d +
      trackingSlope (c.tracking : ℝ) v * max 0 (rebate v w t) ≤
        arrivalPrice (c.latency : ℝ) c.tracking t d := by
  have bound (x : ℝ) (hd : max 0 d ≤ x) :
      ((residual c v).latency : ℝ) * max 0 d +
        trackingSlope (c.tracking : ℝ) v * max 0 (rebate v w t) ≤
        c.latency * x + c.tracking * ((x-t)*(x-t)) := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hd (residual c v).latency.coe_nonneg)
      le_rfl) ?_
    have h := (le_max_left 0 d).trans hd
    have hr : rebate v w t ≤ t - v/2 := sub_le_sub (sub_le_self _ (by positivity)) le_rfl
    rw [residual_eq c hs, mul_max_of_nonneg _ _ (slope_nn c hv), mul_zero, add_max, add_zero]
    refine max_le ?_ ?_
    · linarith only [mul_nonneg (slope_nn c hv) h,
        mul_nonneg c.tracking.coe_nonneg (mul_self_nonneg (x-t))]
    have ha := mul_le_mul_of_nonneg_left hr (slope_nn c hv)
    rw [slope_eq] at ha ⊢
    linarith only [ha, mul_nonneg c.tracking.coe_nonneg (sq_nonneg (x-t+v))]
  simp only [arrivalPrice]
  apply bound
  split
  · exact le_max_left ..
  exact le_rfl
end Algebra

local notation "credit" => trackingCredit dep.rate c.tracking
local notation "slope" => trackingSlope (c.tracking : ℝ)

private def bonus (v w : ℝ) (n : ℕ) : ℝ := credit v * rebate v w ((W).target n)

omit [DecidableEq H] pop in
private theorem credit_nn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ credit v := by
  rw [credit_eq]
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le dep.rate_pos.le) (slope_nn c hv)

private theorem bonus_le {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (n : ℕ) :
    max 0 (bonus dep c p v w n) ≤ credit v * targetCut w := by
  have hc := credit_nn dep c hv
  exact max_le (mul_nonneg hc (by rw [cut_eq]; positivity))
    (mul_le_mul_of_nonneg_left (rebate_le hv hw _) hc)

private theorem joint_le {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency)
    (T : ℝ) (n : ℕ) :
    Arrival.framePrice dep p la r (residual c v) T n + max 0 (bonus dep c p v w n) ≤
      Arrival.framePrice dep p la r c T n := by
  let t := (W).target n
  let d := Arrival.delay dep p la r T n
  let dt := (W).source.capture (n+1) - (W).source.capture n
  have hd : short ≤ dt := (captureAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep n).1
  have hn : 0 ≤ dt := (div_nonneg (Real.exp_pos _).le dep.rate_pos.le).trans hd
  have h0 : Arrival.framePrice dep p la r (residual c v) T n =
      ((residual c v).latency : ℝ) * max 0 d * dt := by
    have he (a : ℝ) : arrivalPrice a 0 t d = a * max 0 d := by
      change (let x := if decide ((0 : ℝ) < 0) then max (max 0 d) (t - a/(0+0)) else max 0 d
        a*x + 0*((x-t)*(x-t))) = _
      simp
    exact congrArg (· * dt) (he _)
  rw [h0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tangent c hv hw hs t d) hn)
  rw [add_mul]
  refine add_le_add le_rfl (max_le (mul_nonneg (mul_nonneg (slope_nn c hv)
    (le_max_left ..)) hn) ?_)
  rw [bonus, credit_eq, mul_assoc, mul_comm _ dt]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_max_right ..) (slope_nn c hv))
    (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
    (mul_le_mul_of_nonneg_right hd (mul_nonneg (slope_nn c hv) (le_max_left ..)))

private def bonusSum (T v w : ℝ) : ℝ := ∑ n ∈ range ⌊slow * T⌋₊, bonus dep c p v w n

private theorem joint_sum {v w z : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency)
    (hz : 0 ≤ z) (T : ℝ) :
    ((slow*T - (la.val + (B : ℝ))) / B - 1) *
      captureBlockPrice dep.rate (residual c v).latency B la.val z + bonusSum dep c p T v w ≤
      ∑ n ∈ Arrival.captured dep p T, min (z + credit v * targetCut w)
        (Arrival.framePrice dep p la r c T n) := by
  have hsub : range ⌊slow * T⌋₊ ⊆ Arrival.captured dep p T := by
    intro n hn
    rw [Arrival.mem_captured]
    exact capture_lt dep p (Nat.lt_of_lt_floor (mem_range.mp hn))
  have hb : bonusSum dep c p T v w ≤ ∑ n ∈ Arrival.captured dep p T,
      max 0 (bonus dep c p v w n) :=
    le_trans (sum_le_sum fun _ _ => le_max_right ..)
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left ..))
  refine le_trans (add_le_add (sum_ge dep la (residual c v) p r T hz) hb) ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun n _ => le_min (add_le_add (min_le_left ..) (bonus_le dep c p hv hw n))
    (le_trans (add_le_add (min_le_right ..) le_rfl) (joint_le dep la c p r hv hw hs T n))

private def bill (v z : ℝ) := captureBlockPrice dep.rate (residual c v).latency B la.val z

private def budget (z v w : ℝ) := z + credit v * targetCut w

private def net (z v w : ℝ) : ℝ :=
  slow / B * bill dep la c v z - budget dep c z v w * captureDeficit dep.rate u

private def boundary (z v w : ℝ) : ℝ :=
  (((la.val + (B : ℝ)) / B) + 1) * bill dep la c v z +
    budget dep c z v w * (2 + (1-u) * (slow * lateStart dep p + 2))

private theorem speaker_ge {T z v w : ℝ} (hT : 0 < T) (hu : u < 1)
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : budget dep c z v w ≤ captureCap u C) :
    ENNReal.ofReal (net dep la c u z v w * T - boundary dep la c u p z v w +
      bonusSum dep c p T v w) ≤ Arrival.speakerFloor dep p la r c T u := by
  have hprice := (le_div_iff₀ (holeLoss_pos c hu)).mp
    (show budget dep c z v w ≤ (c.missed : ℝ) / holeLoss c u from hm)
  have hd : 0 ≤ budget dep c z v w := add_nonneg hz
    (mul_nonneg (credit_nn dep c hv) (by rw [cut_eq]; positivity))
  let forced := Arrival.pricedSupply dep p la r c T u
  have hf : 0 ≤ forced := (Nat.cast_nonneg _).trans (Arrival.early_le_pricedSupply dep p la r c T hu)
  unfold Arrival.speakerFloor Arrival.cappedFloor
  refine le_iSup_of_le ⟨budget dep c z v w, hd, hprice⟩ (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
  have hsum := joint_sum dep la c p r hv hw hs hz T
  rw [sub_div, mul_div_right_comm] at hsum
  have hg := mul_le_mul_of_nonneg_left (gap_le dep la c u p r hT hu) hd
  have hp := mul_le_mul_of_nonneg_right hprice hf
  dsimp only [net, boundary, budget, bill] at hg hp ⊢
  linarith only [hsum, hg, hp]

private theorem bonusSum_le {T v w : ℝ} (hT : 0 < T) (hv : 0 ≤ v) (hw : 0 < w) :
    bonusSum dep c p T v w / T ≤ slow * (credit v * targetCut w) := by
  have h := sum_le_sum (s := range ⌊slow*T⌋₊)
    (fun j _ => (le_max_right ..).trans (bonus_le dep c p hv hw j))
  rw [sum_const, card_range, nsmul_eq_mul] at h
  have ha := mul_pos (mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos) hT
  rw [div_le_iff₀ hT, mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le ha.le)
    (mul_nonneg (credit_nn dep c hv) (by rw [cut_eq]; positivity)))

private theorem net_le_cap {T z v w : ℝ} (hT : 0 < T) (hu : u < 1)
    (hv : 0 ≤ v) (hw : 0 < w) (hz : 0 ≤ z)
    (hm : budget dep c z v w ≤ captureCap u C) :
    net dep la c u z v w + bonusSum dep c p T v w / T ≤
      c.missed * dep.rate * Real.exp maxClockLogRate := by
  have hB : (0 : ℝ) < B := by exact_mod_cast dep.devBlockSize_pos none
  have hslow := mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos
  have hsf : slow ≤ fast := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_self maxClockLogRate_pos.le)) dep.rate_pos.le
  have hd : 0 ≤ budget dep c z v w := add_nonneg hz
    (mul_nonneg (credit_nn dep c hv) (by rw [cut_eq]; positivity))
  have hprice : budget dep c z v w * (1-u) ≤ c.missed :=
    (mul_le_mul_of_nonneg_left (show 1-u ≤ holeLoss c u from le_max_left ..) hd).trans
      ((le_div_iff₀ (holeLoss_pos c hu)).mp hm)
  have he : bill dep la c v z ≤ (B : ℝ)*z := by
    rw [bill, blockPrice_eq]
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum (s := range B)
      (fun j _ => min_le_left z (capturePrice dep.rate (residual c v).latency B la.val j))
  have h := mul_le_mul_of_nonneg_left he (div_pos hslow hB).le
  rw [← mul_assoc, div_mul_cancel₀ _ hB.ne'] at h
  rw [net, deficit_eq]
  have ha := mul_le_mul_of_nonneg_left hsf hd
  have hb := mul_le_mul_of_nonneg_right hprice hslow.le
  unfold budget at ha hb ⊢
  linarith only [h, ha, hb, bonusSum_le dep c p hT hv hw, mul_le_mul_of_nonneg_left hsf c.missed.coe_nonneg]

private def observation (T z v w : ℝ) : ℝ :=
  net dep la c u z v w + bonusSum dep c p T v w / T - boundary dep la c u p z v w / T

private theorem prefix_ge {T z v w : ℝ} (hT : 0 < T) (hR : 0 < R) (hu : u < 1)
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : budget dep c z v w ≤ captureCap u C) :
    ENNReal.ofReal (observation dep la c u p T z v w) ≤ Arrival.prefixRate dep p la c T u := by
  have hpos : 0 ≤ boundary dep la c u p z v w := by
    have hlate : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
    have hbill : 0 ≤ bill dep la c v z := by
      rw [bill, blockPrice_eq]
      exact sum_nonneg fun j _ => le_min hz (price_nonneg dep la (residual c v) j)
    have hd : 0 ≤ budget dep c z v w := add_nonneg hz
      (mul_nonneg (credit_nn dep c hv) (by rw [cut_eq]; positivity))
    have := sub_pos.mpr hu
    have := dep.rate_pos
    unfold boundary
    positivity
  refine le_min (ENNReal.ofReal_le_ofReal ((sub_le_self _ (div_nonneg hpos hT.le)).trans
    (net_le_cap dep la c u p hT hu hv hw hz hm))) ?_
  let charge := net dep la c u z v w * T - boundary dep la c u p z v w + bonusSum dep c p T v w
  have he : observation dep la c u p T z v w = charge / T := by
    rw [observation, add_sub_right_comm, ← mul_div_cancel_right₀ (net dep la c u z v w) hT.ne',
      ← sub_div, ← add_div]
  rw [he, ENNReal.ofReal_div_of_pos hT]
  refine ENNReal.div_le_div_right (le_trans ?_ (le_trans (le_max_left ..) (le_max_left ..))) _
  have h0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have havg : (R : ℝ≥0∞)⁻¹ * ∑ _ : Fin R, ENNReal.ofReal charge = ENNReal.ofReal charge := by
    simp [← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top R)]
  exact havg.symm.le.trans (mul_le_mul_right (sum_le_sum fun j _ => le_trans
    (speaker_ge dep la c u p j hT hu hv hw hs hz hm) (le_trans (le_max_left ..) (le_max_left ..))) _)

/-! ## Integrating at random capture times -/

open ProbabilityTheory
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld)

omit [DecidableEq H] pop in
private theorem moment {f : UnifiedSpace H R → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (h : (∫⁻ ω, ENNReal.ofReal (f ω) ∂unifiedMeasure) = ENNReal.ofReal a) :
    Integrable f unifiedMeasure ∧ (∫ ω, f ω ∂unifiedMeasure) = a := by
  have hnn : 0 ≤ᵐ[unifiedMeasure] f := Eventually.of_forall hn
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable, h, ENNReal.toReal_ofReal ha]

private theorem mean_capture (n : ℕ) :
    Integrable (fun ω => (unifiedWorld dep ω).target n) unifiedMeasure ∧
      (∫ ω, (unifiedWorld dep ω).target n ∂unifiedMeasure) = targetMean := by
  refine moment (Real.exp_pos _).le ((unifiedWorld_measurableWorld dep).target n)
    (fun ω => (PathSample.targetLatencyAt_pos (extractHyper ω.1) _).le) ?_
  have h := targetMoment_capture dep n 1
  rw [Nat.cast_one, one_mul, one_mul] at h
  simp only [pow_one] at h
  rw [h]
  change _ = ENNReal.ofReal (Real.exp (Real.log pop.target.median +
    pop.target.logSd * (pop.target.logSd / (1 + 1))))
  congr 2
  ring

private theorem second_capture (n : ℕ) :
    Integrable (fun ω => (unifiedWorld dep ω).target n ^ 2) unifiedMeasure ∧
      (∫ ω, (unifiedWorld dep ω).target n ^ 2 ∂unifiedMeasure) = targetSecond := by
  refine moment (mul_self_nonneg _) (((unifiedWorld_measurableWorld dep).target n).pow_const 2)
    (fun _ => sq_nonneg _) ?_
  rw [targetMoment_capture]
  let σ := pop.target.logSd
  let x := Real.exp (Real.log pop.target.median + σ * σ)
  change _ = ENNReal.ofReal (x * x)
  unfold x σ
  rw [← Real.exp_add]
  congr 2
  push_cast
  ring

/-- Integrate over the switched target at the actual capture time,
before selecting any frames for playback. -/
theorem targetCenteredSq_capture (n : ℕ) (x : ℝ) :
    (∫⁻ ω, ENNReal.ofReal ((x - (unifiedWorld dep ω).target n)^2) ∂unifiedMeasure) =
      ENNReal.ofReal (targetCenteredSq x) := by
  obtain ⟨h₁,e₁⟩ := mean_capture dep n
  obtain ⟨h₂,e₂⟩ := second_capture dep n
  have hi : Integrable (fun ω => x^2 - 2*x*(unifiedWorld dep ω).target n) unifiedMeasure :=
    (integrable_const _).sub (h₁.const_mul (2*x))
  have expand (t : ℝ) : (x-t)^2 = x^2 - 2*x*t + t^2 := by ring
  simp_rw [expand]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (f := fun ω => x^2 - 2*x*(unifiedWorld dep ω).target n + (unifiedWorld dep ω).target n^2)
      (hi.add h₂)
      (Eventually.of_forall fun ω =>
        (sq_nonneg _).trans (expand ((unifiedWorld dep ω).target n)).le),
    integral_add hi h₂, integral_sub (integrable_const _) (h₁.const_mul _),
    integral_const_mul, e₁, e₂, integral_const, probReal_univ, one_smul]
  change _ = ENNReal.ofReal ((x-targetMean)*(x-targetMean) + (targetSecond - targetMean*targetMean))
  congr 1
  ring

private theorem fourth_capture (n : ℕ) :
    Integrable (fun ω => (unifiedWorld dep ω).target n ^ 4) unifiedMeasure ∧
      (∫ ω, (unifiedWorld dep ω).target n ^ 4 ∂unifiedMeasure) = targetFourth := by
  exact moment (mul_self_nonneg _) (((unifiedWorld_measurableWorld dep).target n).pow_const 4)
    (fun _ => by positivity) (targetFourth_capture dep n)

private def meanBonus (v w : ℝ) : ℝ :=
  credit v * (targetMean - targetDiscount w - v/2)

omit [TimingSupport pop] in
private theorem discount_eq (w : ℝ) : targetDiscount w = targetFourth / (4*w^3) := by
  change (targetFourth : ℝ) / (((1+1)*(1+1)) * (w*w*w)) = _
  ring

private theorem bonus_mean (v w : ℝ) (n : ℕ) :
    Integrable (fun ω => bonus dep c ω v w n) unifiedMeasure ∧
      (∫ ω, bonus dep c ω v w n ∂unifiedMeasure) = meanBonus dep c v w := by
  obtain ⟨h₁,e₁⟩ := mean_capture dep n
  obtain ⟨h₄,e₄⟩ := fourth_capture dep n
  have hi := h₁.sub' (h₄.div_const (4*w^3))
  refine ⟨(hi.sub (integrable_const _)).const_mul _, ?_⟩
  unfold bonus rebate meanBonus
  rw [integral_const_mul, integral_sub hi (integrable_const _),
    integral_sub h₁ (h₄.div_const _), integral_div, e₁, e₄, integral_const, probReal_univ, one_smul]
  rw [discount_eq]

private theorem bonusSum_mean (v w T : ℝ) :
    Integrable (fun ω => bonusSum dep c ω T v w) unifiedMeasure ∧
      (∫ ω, bonusSum dep c ω T v w ∂unifiedMeasure) =
        (⌊slow * T⌋₊ : ℝ) * meanBonus dep c v w := by
  unfold bonusSum
  refine ⟨integrable_finsetSum _ fun n _ => (bonus_mean dep c v w n).1, ?_⟩
  rw [integral_finsetSum _ fun n _ => (bonus_mean dep c v w n).1]
  simp only [(bonus_mean dep c v w _).2, sum_const, card_range, nsmul_eq_mul]

omit [DecidableEq H] [TimingSupport pop] in
private theorem lateStart_integrable : Integrable (lateStart dep) unifiedMeasure := by
  refine integrable_finsetSum _ fun j _ => ?_
  have hs : MeasurePreserving (Prod.snd : UnifiedSpace H R → DynSpace H R)
      unifiedMeasure dynMeasure := measurePreserving_snd
  have hg : MeasurePreserving (fun ω : DynSpace H R => ω (.devStartG (dep.device j)))
      dynMeasure (gaussianReal 0 1) := measurePreserving_eval_infinitePi dynCoordLaw _
  have hi := (hg.comp hs).integrable_comp_of_integrable
    ((memLp_id_gaussianReal 1).integrable (by simp))
  exact (integrable_const (0 : ℝ)).sup (hi.const_mul pop.startupStd)

omit [DecidableEq H] [TimingSupport pop] in
private theorem boundary_integrable (z v w : ℝ) :
    Integrable (fun ω => boundary dep la c u ω z v w) unifiedMeasure := by
  have := lateStart_integrable dep
  unfold boundary
  fun_prop

private def prefixMean (T z v w : ℝ) : ℝ :=
  net dep la c u z v w + ((⌊slow*T⌋₊ : ℝ) * meanBonus dep c v w) / T -
    (∫ ω, boundary dep la c u ω z v w ∂unifiedMeasure) / T

private theorem observation_mean (T z v w : ℝ) :
    Integrable (fun ω => observation dep la c u ω T z v w) unifiedMeasure ∧
      (∫ ω, observation dep la c u ω T z v w ∂unifiedMeasure) = prefixMean dep la c u T z v w := by
  obtain ⟨ha, he⟩ := bonusSum_mean dep c v w T
  have hb := boundary_integrable dep la c u z v w
  have h : Integrable (fun ω => net dep la c u z v w + bonusSum dep c ω T v w / T) unifiedMeasure :=
    (integrable_const _).add (ha.div_const T)
  refine ⟨h.sub' (hb.div_const T), ?_⟩
  unfold observation prefixMean
  rw [integral_sub h (hb.div_const T), integral_add (integrable_const _) (ha.div_const T),
    integral_const, probReal_univ, one_smul, integral_div, he, integral_div]

private theorem mean_le {T z v w : ℝ} (hT : 0 < T) (hR : 0 < R) (hu : u < 1)
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : budget dep c z v w ≤ captureCap u C) :
    ENNReal.ofReal (prefixMean dep la c u T z v w) ≤
      ∫⁻ ω, Arrival.prefixRate dep ω la c T u ∂unifiedMeasure := by
  obtain ⟨hi,he⟩ := observation_mean dep la c u T z v w
  rw [← he, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  refine le_trans ?_ (lintegral_mono fun ω => prefix_ge dep la c u ω hT hR hu hv hw hs hz hm)
  exact ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)

omit [DecidableEq H] [TimingSupport pop] in
private theorem mean_limit (z v w : ℝ) :
    Tendsto (fun n : ℕ => prefixMean dep la c u ((n : ℝ)+1) z v w) atTop
      (𝓝 (net dep la c u z v w + slow * meanBonus dep c v w)) := by
  let T := fun n : ℕ => (n : ℝ)+1
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hslow := mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos
  have h : Tendsto (fun n => (⌊slow*T n⌋₊ : ℝ) * meanBonus dep c v w / T n)
      atTop (𝓝 (slow * meanBonus dep c v w)) := by
    have h1 := (tendsto_nat_floor_div_atTop.comp (ht.const_mul_atTop hslow)).mul_const
      (slow * meanBonus dep c v w)
    rw [one_mul] at h1
    refine h1.congr fun n => ?_
    change (⌊slow*T n⌋₊ : ℝ) / (slow * T n) * _ = _
    have hn : 0 < T n := by unfold T; positivity
    field_simp [dep.rate_pos.ne']
  have hb : Tendsto (fun n => (∫ ω, boundary dep la c u ω z v w ∂unifiedMeasure) / T n)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  simpa only [sub_zero, prefixMean, T] using (h.const_add (net dep la c u z v w)).sub hb

omit [DecidableEq H] [TimingSupport pop] in
private theorem rate_eq {v : ℝ} (hs : slope v ≤ c.latency) (z w : ℝ) :
    captureTargetRate dep.rate u C B la.val z v w =
      max 0 (net dep la c u z v w + slow * meanBonus dep c v w) := by
  rw [net, meanBonus, bill, budget, residual_eq c hs, ← maxClockLogRateK_eq]
  refine congrArg (max (0 : ℝ)) ?_
  change Real.exp (-maxClockLogRateK) * dep.rate / B *
      captureBlockPrice dep.rate ((c.latency : ℝ) - slope v) B la.val z - z * captureDeficit dep.rate u +
      credit v * (Real.exp (-maxClockLogRateK) * dep.rate *
        (targetMean - targetDiscount w - v/(1+1)) - targetCut w * captureDeficit dep.rate u) = _
  ring

/-- A lower bound on the full arrival comparison, including the wait to
release the lookahead block and the switched target. The analysis may
use any tangent v, quartic scale w and residual price cap z obeying the
two budgets. No independence of the controller's choices is required. -/
theorem captureTargetRate_le_arrivalLimit (hR : 0 < R) (hu : u < 1)
    {z v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap u C) :
    ENNReal.ofReal (captureTargetRate dep.rate u C B la.val z v w) ≤
      Arrival.arrivalLimit dep la c u := by
  rw [rate_eq dep la c u hs, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le,
    ← (ENNReal.tendsto_ofReal (mean_limit dep la c u z v w)).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    mean_le dep la c u (T := (n : ℝ)+1) (by positivity) hR hu hv hw hs hz hm)

theorem captureTargetRate_le_rootLimit (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {z v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap u C) :
    ENNReal.ofReal (captureTargetRate dep.rate u C B la.val z v w) ≤ rootLimit dep la c u L :=
  (captureTargetRate_le_arrivalLimit dep la c u hR hu' hv hw hs hz hm).trans
    (arrivalLimit_le_rootLimit dep la c u L hu hu')

omit [DecidableEq H] pop in
private theorem deficit_pos (hu : 0 ≤ u) : 0 < captureDeficit dep.rate u := by
  rw [deficit_eq]
  have h := mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.mpr (neg_lt_self maxClockLogRate_pos)) dep.rate_pos
  exact sub_pos.mpr ((mul_le_of_le_one_left
    (mul_pos (Real.exp_pos _) dep.rate_pos).le (sub_le_self _ hu)).trans_lt h)

omit [DecidableEq H] [TimingSupport pop] in
private theorem balance (hu : 0 ≤ u) :
    let w := balancedTargetScale dep.rate u
    0 < w ∧ captureDeficit dep.rate u * w^4 = slow * targetFourth := by
  have he : balancedTargetScale dep.rate u =
      Real.sqrt (Real.sqrt (targetFourth / (captureDeficit dep.rate u / slow))) := by
    rw [← maxClockLogRateK_eq]
    rfl
  rw [he]
  have hd := deficit_pos dep u hu
  have hslow := mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos
  have ht : (0 : ℝ) < targetFourth := by
    have h : 0 < targetLatencyK ((1+1 : ℝ) * targetLogSpreadK) := Real.exp_pos _
    exact mul_pos (mul_pos h h) (mul_pos h h)
  intro w
  refine ⟨by unfold w; positivity, ?_⟩
  rw [show w^4 = (w^2)^2 by ring]
  unfold w
  rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), div_div_eq_mul_div]
  field_simp [hd.ne']

/-- With the tangent and the residual price fixed, the evaluator's
fourth root gives the largest joint lower rate over all positive
scales. Its own omission price must fit the budget to use this rate.
The comparison is between lower bounds on the same Bellman value. -/
theorem captureTargetRate_le_balanced (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {z v : ℝ} (hv : 0 ≤ v) (hs : slope v ≤ c.latency) (hz : 0 ≤ z) :
    let w := balancedTargetScale dep.rate u
    z + credit v * targetCut w ≤ captureCap u C →
    (∀ x : ℝ, 0 < x → captureTargetRate dep.rate u C B la.val z v x ≤
      captureTargetRate dep.rate u C B la.val z v w) ∧
    ENNReal.ofReal (captureTargetRate dep.rate u C B la.val z v w) ≤ rootLimit dep la c u L := by
  intro w hm
  obtain ⟨hw,he⟩ := balance dep u hu
  change captureDeficit dep.rate u * w^4 = slow * targetFourth at he
  change 0 < w at hw
  refine ⟨?_, captureTargetRate_le_rootLimit dep la c u L hR hu hu' hv hw hs hz hm⟩
  intro x hx
  have h := mul_le_mul_of_nonneg_left (rebate_le (v := 0) le_rfl hx w) (deficit_pos dep u hu).le
  rw [rebate, zero_div, sub_zero, mul_sub, ← mul_div_assoc, he] at h
  have hcut : slow * targetDiscount w = captureDeficit dep.rate u * w / 4 := by
    rw [discount_eq, ← mul_div_assoc, ← he]
    field_simp
  have hcost : slow * targetDiscount w + captureDeficit dep.rate u * targetCut w ≤
      slow * targetDiscount x + captureDeficit dep.rate u * targetCut x := by
    rw [hcut, cut_eq w, discount_eq, ← mul_div_assoc]
    linarith only [h]
  rw [rate_eq dep la c u hs, rate_eq dep la c u hs]
  refine max_le_max le_rfl ?_
  unfold net budget meanBonus
  linarith only [mul_le_mul_of_nonneg_left hcost (credit_nn dep c hv)]

omit [DecidableEq H] [TimingSupport pop] in
theorem captureTargetRate_zero (z w : ℝ) :
    captureTargetRate dep.rate u C B la.val z 0 w = captureRate dep.rate u C B la.val z := by
  have he : slope 0 = 0 := by rw [slope_eq, add_zero, mul_zero]
  have hc : credit 0 = 0 := by rw [credit_eq, he, mul_zero]
  change max 0 (captureNet dep.rate u ((c.latency : ℝ) - slope 0) B la.val z + credit 0 *
    (Real.exp (-maxClockLogRateK) * dep.rate * (targetMean - targetDiscount w - 0/(1+1)) -
      targetCut w * captureDeficit dep.rate u)) = _
  rw [he, hc, sub_zero, zero_mul, add_zero]
  rfl

/-- Taking a zero tangent recovers the capture-only bound, including
when the tracking weight vanishes. -/
theorem captureRate_le_arrivalLimit (hR : 0 < R) (hu : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u C)) :
    ENNReal.ofReal (captureRate dep.rate u C B la.val z) ≤ Arrival.arrivalLimit dep la c u := by
  rw [← captureTargetRate_zero dep la c u z short]
  have he : slope 0 = 0 := by rw [slope_eq, add_zero, mul_zero]
  refine captureTargetRate_le_arrivalLimit dep la c u hR hu le_rfl
    (div_pos (Real.exp_pos _) dep.rate_pos) (he.le.trans c.latency.coe_nonneg) hz.1 ?_
  rw [credit_eq, he, mul_zero, zero_mul, add_zero]
  exact hz.2

theorem captureRate_le_rootLimit (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u C)) :
    ENNReal.ofReal (captureRate dep.rate u C B la.val z) ≤ rootLimit dep la c u L :=
  (captureRate_le_arrivalLimit dep la c u hR hu' hz).trans
    (arrivalLimit_le_rootLimit dep la c u L hu hu')

/-! ## End-to-end comparison

The explicit lower rate needs no forecast hypotheses. The corresponding
upper rate uses only the uniform replay envelope, so its gap cannot
exclude silence for any choice of weights.
-/

open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "D" => frameDrain (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "S" => unifiedTightSolution dep la c kn

omit [TimingSupport pop] in
private theorem coarseRate_eq (x : ℝ) :
    ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) =
      cap dep c (comparisonThreshold dep.rate kn.speedBound D C x).toNNReal +
      ENNReal.ofReal (overflowTail dep.rate C x) := by
  let cutoff := comparisonThreshold dep.rate kn.speedBound D C x
  have hm : 0 ≤ playbackRateCap (c.missed : ℝ) dep.rate :=
    mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (Real.exp_pos _).le
  change ENNReal.ofReal (max (playbackRateCap (c.missed : ℝ) dep.rate) cutoff +
    max 0 (overflowTail dep.rate C x)) = _
  rw [ENNReal.ofReal_add (hm.trans (le_max_left ..)) (le_max_left ..),
    ENNReal.ofReal_max, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
  rfl

/-- The cap and tail cover even the policy that never plays audio. -/
theorem silence_le_coarseRate (x : ℝ) :
    (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) := by
  rw [coarseRate_eq]
  refine (unified_silence_avgExpectedCost_le dep la c).trans (le_add_right ?_)
  rw [← maxClockLogRateK_eq]
  exact le_max_left ..

variable [Fintype H]

include hk in
theorem controller_le_coarseRate {x : ℝ} (hx : 0 < x) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) := by
  let L := (comparisonThreshold dep.rate kn.speedBound D C x).toNNReal
  have hl : ENNReal.ofReal (comparisonThreshold dep.rate kn.speedBound D C x) ≤ cap dep c L :=
    le_max_right ..
  rw [avg_eq dep la c kn.speedBound L
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg), coarseRate_eq]
  refine (limsup_add_le_of_nat _ _).trans
    (add_le_add ?_ (limsup_excess_le dep la c hk hx L hl))
  exact limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun n => price_le_cap dep la c L n (S))

/-- The receiver and two capture bounds can charge the same frame. -/
def comparisonLower (a z v w : ℝ) (tilt : Fin R → ℝ → ℝ) : ℝ≥0∞ :=
  let rx := (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, (c.missed : ℝ≥0∞) *
    ENNReal.ofReal (receiverRate dep.rate (dep.speakerLead j)
      (dep.devBlockSize (some (dep.device j))) (tilt j))
  let handover := ENNReal.ofReal (captureRate dep.rate u C B la.val a)
  let joint := ENNReal.ofReal (captureTargetRate dep.rate u C B la.val z v w)
  max rx (max handover joint)

omit [Fintype H] in
theorem comparisonLower_le {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {a z v w : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (captureCap u C))
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap u C) (tilt : Fin R → ℝ → ℝ) :
    comparisonLower dep la c u a z v w tilt ≤
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  refine le_trans ?_ (rootLimit_le_leastExpectedCost dep la c u 0 hτ)
  exact max_le (receiverRate_le_rootLimit dep la c _ _ tilt) (max_le
    (captureRate_le_rootLimit dep la c _ _ hR hu hu' ha)
    (captureTargetRate_le_rootLimit dep la c _ _ hR hu hu' hv hw hs hz hm))

include hk in
/-- The three lower charges can overlap. This is a coarse finiteness
bound on the additive gap, with every physical and algorithm input
left symbolic. No assumptions are made on delivery or muted samples. -/
theorem controller_excess_le_coarseRate {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R)
    {x a z v w : ℝ} (hx : 0 < x) (ha : a ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound C))
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap kn.speedBound C)
    (tilt : Fin R → ℝ → ℝ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) -
        comparisonLower dep la c kn.speedBound a z v w tilt :=
  tsub_le_tsub (controller_le_coarseRate dep la c hk hx)
    (comparisonLower_le dep la c _ hτ hR hk.speedBound_nonneg hk.speedBound_lt_one
      ha hv hw hs hz hm tilt)

end Bellman
end Unisono.Solutions.Tight
