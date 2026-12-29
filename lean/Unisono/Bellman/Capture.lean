-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Overflow
public import Unisono.Bellman.Forward
public import Unisono.Bellman.RequestLead
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# The capture block contribution to the policy floor

Only a full block can be handed over. At a first crossing, charge the
shortest possible wait for the block containing the last required
lookahead sample and the propagation time of a remote delivery.
The arrival comparison already permits the policy to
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
    transmit + baseSplit θ ω i j * baseRtt θ i j ≤
      (pathDelays θ ω i j).stormReach leave release transmit later
      (baseSplit θ ω i j * baseRtt θ i j) (txNicBase θ ω i) (rxNicBase θ ω j) := by
  have h : transmit + baseSplit θ ω i j * baseRtt θ i j ≤ (pathDelays θ ω i j).reach leave release transmit
      (baseSplit θ ω i j * baseRtt θ i j) (txNicBase θ ω i) (rxNicBase θ ω j) := by
    refine le_trans ?_ (le_add_of_nonneg_right (rxNicBase_pos θ ω j).le)
    refine le_trans ?_ (extend_ge (rxMark θ ω j) (fun _ => (Real.exp_pos _).le) _ _)
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ (le_add_of_nonneg_right (txNicBase_pos θ ω i).le)
    refine le_trans ?_ (extend_ge (linkMark θ ω i j) (fun _ => (Real.exp_pos _).le) _ _)
    refine le_trans ?_ (extend_ge (routeMark θ ω i j) (fun _ => (Real.exp_pos _).le) _ _)
    exact extend_ge (txMark θ ω i) (fun _ => (Real.exp_pos _).le) _ _
  unfold PathDelays.stormReach
  split
  · exact h.trans (le_max_left ..)
  exact h

open Bellman (forwardDelay forwardDelay_nonneg)

/-- The first delivery pass includes the full forward propagation
delay. Local playback has zero transit. -/
theorem transit_le_ready (t T : Time) :
    min T (t + forwardDelay dep p (dep.host r)) ≤ readyAt dep p r t T := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let i := dep.sender
  let j := dep.host r
  by_cases hr : dep.host r = dep.sender
  · rw [readyAt, ite_eq_left hr, hr]
    simpa only [forwardDelay, baseRtt_self, mul_zero, add_zero] using (min_le_right T t)
  refine le_trans ?_ (readyPass_le dep p r hr t T 0)
  refine min_le_min le_rfl (le_trans ?_ (le_max_left ..))
  refine le_trans ?_ (le_add_of_nonneg_right (backlog_nonneg (hostPaused θ ω j) _))
  refine le_trans ?_ (reach_ge θ ω i j _ _ _ _)
  refine add_le_add ?_ le_rfl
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

theorem transit_le_usable (t T : Time) :
    min T (t + forwardDelay dep p (dep.host r)) ≤ usableAt dep p r t T := by
  have h := transit_le_ready dep p r t T
  simp only [usableAt]
  split
  · exact le_min (min_le_left ..) (h.trans (le_max_left ..))
  exact min_le_left ..

theorem handover_le_usable (t T : Time) : min T t ≤ usableAt dep p r t T :=
  (min_le_min le_rfl (le_add_of_nonneg_right (forwardDelay_nonneg dep p _))).trans
    (transit_le_usable dep p r t T)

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

omit [DecidableEq H] pop in
/-- Preserve the capture price even for the last frame of a block,
whose capture wait alone need not cover interpolation. -/
private theorem wait_add {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    max 0 (x - t) + max 0 (y - t) ≤ max 0 (x + y - t) := by
  rcases le_total x t with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_add]
    exact max_le_max le_rfl (sub_le_sub (le_add_of_nonneg_left hx) le_rfl)
  rw [max_eq_right (sub_nonneg.mpr h)]
  rcases le_total y t with k|k
  · rw [max_eq_left (sub_nonpos.mpr k), add_zero]
    exact (sub_le_sub (le_add_of_nonneg_right hy) le_rfl).trans (le_max_right ..)
  rw [max_eq_right (sub_nonneg.mpr k)]
  exact le_trans (by linarith only [ht] : x - t + (y - t) ≤ x + y - t) (le_max_right ..)

private def transitPrice (d : ℝ) : ℝ := c.latency * short * max 0 (d - long)

omit [DecidableEq H] pop in
private theorem transitPrice_nn (d : ℝ) : 0 ≤ transitPrice dep c d :=
  mul_nonneg (mul_nonneg c.latency.coe_nonneg
    (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)) (le_max_left ..)

omit [DecidableEq H] pop in
private theorem transitPrice_zero : transitPrice dep c 0 = 0 := by
  have hp := div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos
  rw [transitPrice, max_eq_left (sub_nonpos.mpr hp.le), mul_zero]

private theorem delay_ge {n : ℕ} {T d : ℝ} (hc : d ≤ forwardDelay dep p (dep.host r))
    (ht : (n : ℝ) + la.val + B ≤ slow * (T-d)) :
    ((captureLast B la.val n - n : ℕ) : ℝ) * short + d - long ≤ Arrival.delay dep p la r T n := by
  let m := captureLast B la.val n
  obtain ⟨hn,hm⟩ := last_bounds (dep.devBlockSize_pos none) la.val n
  have hT : (W).source.capture m < T-d := capture_lt dep p
    (lt_of_lt_of_le (by exact_mod_cast hm) ht)
  have hh : (W).source.capture m ≤ Arrival.handover dep p la n :=
    (W).source.handed_after ((n + (la.val-1)) / B)
  have hw := (le_min (le_sub_iff_add_le.mp hT.le) (add_le_add hh hc)).trans
    (Arrival.transit_le_usable dep p r _ T)
  unfold Arrival.delay
  have hnm : n ≤ m := hn
  linarith only [elapsed dep p hnm, hw]

private theorem frame_of_delay {n : ℕ} {T d : ℝ} (hd : 0 ≤ d)
    (hw' : ((captureLast B la.val n - n : ℕ) : ℝ) * short + d - long ≤
      Arrival.delay dep p la r T n) :
    capturePrice dep.rate c.latency B la.val n + transitPrice dep c d ≤
      Arrival.framePrice dep p la r c T n := by
  let m := captureLast B la.val n
  have hp := (div_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos).le
  have hs := (wait_add (mul_nonneg (Nat.cast_nonneg (m-n)) hp) hd
    (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos).le).trans (max_le_max le_rfl hw')
  rw [price_eq, transitPrice, mul_right_comm _ short, ← add_mul, ← mul_add]
  refine mul_le_mul ((mul_le_mul_of_nonneg_left hs
    c.latency.coe_nonneg).trans (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg))
    (captureAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
      dep n).1 hp ?_
  exact (mul_nonneg c.latency.coe_nonneg (le_max_left ..)).trans
    (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg)

private theorem framePrice_ge {n : ℕ} {T d : ℝ} (hd : 0 ≤ d)
    (hc : d ≤ forwardDelay dep p (dep.host r))
    (ht : (n : ℝ) + la.val + B ≤ slow * (T-d)) :
    capturePrice dep.rate c.latency B la.val n + transitPrice dep c d ≤
      Arrival.framePrice dep p la r c T n := by
  exact frame_of_delay dep la c p r hd (delay_ge dep la p r hc ht)

local notation "blockBill" => captureBlockPrice dep.rate c.latency B la.val

/-- Omit the last partial block and any lookahead or transit outside
the horizon. Each complete block earns the same additional price per
frame, with exactly that much added to the cap for omissions. -/
private theorem transit_sum_with (T : ℝ) {z d e cost : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hearly : 0 ≤ e) (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i)
    (hbudget : ∑ n ∈ Arrival.captured dep p T, f n ≤ cost)
    (hf : ∀ n : ℕ, (n : ℝ) + la.val + B ≤ slow * (T-e-d) →
      capturePrice dep.rate c.latency B la.val n + transitPrice dep c d ≤
        Arrival.framePrice dep p la r c T n + f n) :
    ((slow * (T-e-d) - (la.val + (B : ℝ))) / B - 1) *
      (blockBill z + B * transitPrice dep c d) - cost ≤
      ∑ n ∈ Arrival.captured dep p T, min (z + transitPrice dep c d)
        (Arrival.framePrice dep p la r c T n) := by
  let x := (slow * (T-e-d) - (la.val + (B : ℝ))) / B
  let N := ⌊x⌋₊
  have hB := dep.devBlockSize_pos none
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have en (n : ℕ) (hn : n < N*B) : (n : ℝ) < slow * (T-e-d) - (la.val + (B : ℝ)) := by
    have hN : 0 < ⌊x⌋₊ := (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hn))
    have hx := Nat.floor_le (Nat.floor_pos.mp hN |> zero_le_one.trans)
    have hmul : ((N*B : ℕ) : ℝ) ≤ slow * (T-e-d) - (la.val + (B : ℝ)) := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hBr).mp hx
    exact (Nat.cast_lt.mpr hn).trans_le hmul
  let price := transitPrice dep c d
  have hp := transitPrice_nn dep c d
  have he : blockBill z + B * price = ∑ j ∈ range B,
      (min z (capturePrice dep.rate c.latency B la.val j) + price) := by
    rw [blockPrice_eq, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl hbudget)
  rw [← sum_add_distrib, he]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show x-1 ≤ (N : ℝ) by linarith only [Nat.lt_floor_add_one x])
    (sum_nonneg fun j _ => add_nonneg (le_min hz (price_nonneg dep la c j)) hp)) ?_
  let v := fun n => min (z+price) (Arrival.framePrice dep p la r c T n) + f n
  refine le_trans (block_sum v _ B N ?_) ?_
  · intro i hi j hj
    have h := en _ (lt_of_lt_of_le (Nat.add_lt_add_left hj (i*B))
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi))
    unfold v
    conv_rhs => rw [← min_add_add_right]
    refine le_min ((add_le_add (min_le_left ..) le_rfl).trans (le_add_of_nonneg_right (hn _))) (le_trans
      (add_le_add ((min_le_right ..).trans ?_) le_rfl)
      (hf (i*B+j) (by linarith only [h])))
    rw [price_eq, price_eq, last_periodic hB]
  · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      have h := capture_lt dep p
        ((en n (mem_range.mp hn)).trans_le (sub_le_self _ (by positivity)))
      exact (Arrival.mem_captured dep p).mpr (h.trans_le ((sub_le_self _ hd).trans (sub_le_self _ hearly)))
    · intro n _ _
      refine add_nonneg (le_min (add_nonneg hz hp) (mul_nonneg ?_ (sub_nonneg.mpr
        ((W).source.capture_strictMono (Nat.lt_succ_self n)).le))) (hn _)
      exact (mul_nonneg c.latency.coe_nonneg (le_max_left ..)).trans
        (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg)

private theorem transit_sum (T : ℝ) {z d : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hc : d ≤ forwardDelay dep p (dep.host r)) :
    ((slow * (T-d) - (la.val + (B : ℝ))) / B - 1) *
      (blockBill z + B * transitPrice dep c d) ≤
      ∑ n ∈ Arrival.captured dep p T, min (z + transitPrice dep c d)
        (Arrival.framePrice dep p la r c T n) := by
  simpa only [sub_zero] using transit_sum_with dep la c p r T hz hd (le_refl 0)
    (fun _ => 0) (fun _ => le_refl 0) (cost := 0) (by simp) (fun n ht => by
      rw [sub_zero] at ht
      rw [add_zero]
      exact framePrice_ge dep la c p r hd hc ht)

private theorem sum_ge (T : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ((slow * T - (la.val + (B : ℝ))) / B - 1) * blockBill z ≤
      ∑ n ∈ Arrival.captured dep p T, min z (Arrival.framePrice dep p la r c T n) := by
  simpa only [transitPrice_zero, mul_zero, add_zero, sub_zero] using
    transit_sum dep la c p r T hz le_rfl (forwardDelay_nonneg dep p (dep.host r))

open Arrival (holeLoss holeLoss_pos)

def lateStart : ℝ :=
  ∑ j : Fin R, max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device j))


omit [DecidableEq H] pop in
theorem deficit_eq :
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

/-- Any affordable price cap can be chosen separately at each speaker
on each path. Forced misses already pay for their share of the deficit. -/
private theorem speaker_capped {T z amount : ℝ} (hT : 0 < T) (hu : u < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u C))
    (hsum : amount ≤ ∑ n ∈ Arrival.captured dep p T, min z (Arrival.framePrice dep p la r c T n)) :
    ENNReal.ofReal (amount - z * (captureDeficit dep.rate u * T +
      (2 + (1-u) * (slow * lateStart dep p + 2)))) ≤ Arrival.speakerFloor dep p la r c T u := by
  have hprice := (le_div_iff₀ (holeLoss_pos c hu)).mp
    (show z ≤ (c.missed : ℝ) / holeLoss c u from hz.2)
  let forced := Arrival.pricedSupply dep p la r c T u
  have hf : 0 ≤ forced := (Nat.cast_nonneg _).trans (Arrival.early_le_pricedSupply dep p la r c T hu)
  unfold Arrival.speakerFloor Arrival.cappedFloor
  refine le_iSup_of_le ⟨z, hz.1, hprice⟩ (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
  have hg := mul_le_mul_of_nonneg_left (gap_le dep la c u p r hT hu) hz.1
  linarith only [hsum, hg, mul_le_mul_of_nonneg_right hprice hf]

private theorem speaker_ge {T z v w : ℝ} (hT : 0 < T) (hu : u < 1)
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : budget dep c z v w ≤ captureCap u C) :
    ENNReal.ofReal (net dep la c u z v w * T - boundary dep la c u p z v w +
      bonusSum dep c p T v w) ≤ Arrival.speakerFloor dep p la r c T u := by
  have hd : 0 ≤ budget dep c z v w := add_nonneg hz
    (mul_nonneg (credit_nn dep c hv) (by rw [cut_eq]; positivity))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (speaker_capped dep la c u p r hT hu ⟨hd,hm⟩
    (joint_sum dep la c p r hv hw hs hz T))
  rw [net, boundary, bill]
  exact le_of_eq (by ring)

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
theorem lateStart_integrable : Integrable (lateStart dep) unifiedMeasure := by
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
theorem deficit_pos (hu : 0 ≤ u) : 0 < captureDeficit dep.rate u := by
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

/-! ## Remote transit

Let z be the price cap for handover. The unused interruption budget
buys a path-dependent increase in this cap. A fixed one-period discount
allows for interpolation. Both the increase and the propagation time
it prices are bounded before averaging over the network law.
-/

section Transit

local notation "limit" => captureCap u C
local notation "room" => transitRoom dep.rate u C
local notation "count" => slow - captureDeficit dep.rate u
local notation "base" => captureNet dep.rate u c.latency B la.val
local notation "ceiling" => (c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate

private def transitBoundary (z : ℝ) : ℝ :=
  (slow * room z true + (la.val + (B : ℝ)) + B) * limit +
    limit * (2 + (1-u) * (slow * lateStart dep p + 2))

private def transitValue (z d : ℝ) : ℝ :=
  max 0 (base z + max 0 count * transitPrice dep c d)

private def distance (z : ℝ) : ℝ :=
  min (room z (dep.host r != dep.sender)) (forwardDelay dep p (dep.host r))

omit [DecidableEq H] pop in
private theorem room_bounds {z : ℝ} (hz : z ≤ limit) (remote : Bool) :
    0 ≤ room z remote ∧ room z remote ≤ room z true ∧
    c.latency * short * room z remote ≤ limit - z := by
  have he (b : Bool) : room z b = if b = true ∧ 0 < c.latency * short then
      (limit-z) / (c.latency * short) else 0 := by
    rw [← maxClockLogRateK_eq]
    simp only [transitRoom, Bool.and_eq_true]
    change (if b = true ∧ decide (0 < (c.latency : ℝ) *
      (Real.exp (-maxClockLogRateK) / dep.rate)) = true then _ else _) = _
    simp only [decide_eq_true_eq]
    rfl
  have hp := sub_nonneg.mpr hz
  rw [he, he true]
  by_cases h : 0 < c.latency * short
  · rw [ite_eq_left (show true = true ∧ 0 < c.latency * short from ⟨rfl,h⟩)]
    have hx := div_nonneg hp h.le
    split
    · exact ⟨hx,le_rfl,(mul_div_cancel₀ _ h.ne').le⟩
    · rw [mul_zero]
      exact ⟨le_rfl,hx,hp⟩
  · simp only [h, and_false, ite_false, mul_zero, le_refl, hp, and_self]

omit [TimingSupport pop] in
private theorem distance_bounds {z : ℝ} (hz : z ≤ limit) :
    0 ≤ distance dep c u p r z ∧ distance dep c u p r z ≤ room z true ∧
    distance dep c u p r z ≤ forwardDelay dep p (dep.host r) :=
  ⟨le_min (room_bounds dep c u hz _).1 (forwardDelay_nonneg ..),
    (min_le_left ..).trans (room_bounds dep c u hz _).2.1, min_le_right ..⟩

omit [DecidableEq H] pop in
private theorem base_eq (z : ℝ) :
    base z = slow * (blockBill z / B) - z * captureDeficit dep.rate u := by
  rw [← maxClockLogRateK_eq]
  change Real.exp (-maxClockLogRateK) * dep.rate / B * blockBill z - z * captureDeficit dep.rate u = _
  ring

omit [DecidableEq H] pop in
private theorem block_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ blockBill z / B ∧ blockBill z / B ≤ z := by
  have hB : (0 : ℝ) < B := by exact_mod_cast dep.devBlockSize_pos none
  rw [blockPrice_eq]
  refine ⟨div_nonneg (sum_nonneg fun j _ => le_min hz (price_nonneg dep la c j)) hB.le,
    (div_le_iff₀' hB).mpr ?_⟩
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum (s := range B)
    (fun j _ => min_le_left z (capturePrice dep.rate c.latency B la.val j))

omit [DecidableEq H] pop in
private theorem transit_cap {z d : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit)
    (hd : d ≤ room z true) : z + transitPrice dep c d ∈ Set.Icc (0 : ℝ) limit := by
  have hr := room_bounds dep c u hz.2 true
  have hp := (div_pos (Real.exp_pos maxClockLogRate) dep.rate_pos).le
  refine ⟨add_nonneg hz.1 (transitPrice_nn dep c d), (le_sub_iff_add_le'.mp ?_)⟩
  exact (mul_le_mul_of_nonneg_left (max_le hr.1 ((sub_le_self _ hp).trans hd))
    (mul_nonneg c.latency.coe_nonneg (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))).trans hr.2.2

omit [DecidableEq H] pop in
private theorem transit_net_cap {z d : ℝ} (hu : u < 1) (hz : z ∈ Set.Icc (0 : ℝ) limit)
    (hd : d ≤ room z true) : base z + count * transitPrice dep c d ≤ ceiling := by
  have hq := transit_cap dep c u hz hd
  have hprice : (z + transitPrice dep c d) * (1-u) ≤ c.missed :=
    (mul_le_mul_of_nonneg_left (show 1-u ≤ holeLoss c u from le_max_left ..) hq.1).trans
      ((le_div_iff₀ (holeLoss_pos c hu)).mp hq.2)
  have hp := (mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos).le
  have hf : slow ≤ fast := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_self maxClockLogRate_pos.le)) dep.rate_pos.le
  rw [base_eq, deficit_eq]
  linarith only [mul_le_mul_of_nonneg_left (block_bounds dep la c hz.1).2 hp,
    mul_le_mul_of_nonneg_left hf hq.1, mul_le_mul_of_nonneg_right hprice hp,
    mul_le_mul_of_nonneg_left hf c.missed.coe_nonneg]

private theorem net_of_sum {T z d e cost : ℝ} (hT : 0 < T) (hu : u < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) limit) (hd : 0 ≤ d) (hr : d ≤ room z true)
    (hearly : 0 ≤ e)
    (h : ((slow * (T-e-d) - (la.val + (B : ℝ))) / B - 1) *
      (blockBill z + B * transitPrice dep c d) - cost ≤
      ∑ n ∈ Arrival.captured dep p T, min (z + transitPrice dep c d)
        (Arrival.framePrice dep p la r c T n)) :
    ENNReal.ofReal ((base z + count * transitPrice dep c d) * T - cost -
      (transitBoundary dep la c u p z + slow * e * limit)) ≤
      Arrival.speakerFloor dep p la r c T u := by
  have hq := transit_cap dep c u hz hr
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (speaker_capped dep la c u p r hT hu hq h)
  have hB : (0 : ℝ) < B := by exact_mod_cast dep.devBlockSize_pos none
  have hp := (mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos).le
  have hb := block_bounds dep la c hz.1
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  have hs := sub_pos.mpr hu
  have hspan : slow * d + (la.val + (B : ℝ)) + B ≤ slow * room z true + (la.val + (B : ℝ)) + B :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr hp) le_rfl) le_rfl
  have h1 := mul_le_mul hspan ((add_le_add hb.2 (le_refl (transitPrice dep c d))).trans hq.2)
    (add_nonneg hb.1 (transitPrice_nn dep c d)) (by have := hd.trans hr; positivity)
  have h2 := mul_le_mul_of_nonneg_right hq.2
    (show 0 ≤ 2 + (1-u) * (slow * lateStart dep p + 2) by positivity)
  have he : ((slow * (T-e-d) - (la.val + (B : ℝ))) / B - 1) *
      (blockBill z + B * transitPrice dep c d) =
      (slow * (T-e) - (slow * d + (la.val + (B : ℝ)) + B)) *
        (blockBill z / B + transitPrice dep c d) := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left
    ((add_le_add hb.2 (le_refl (transitPrice dep c d))).trans hq.2)
    (mul_nonneg hp hearly)
  rw [he, base_eq, transitBoundary]
  linarith only [h1,h2,h3]

private theorem transit_net_ge {T z d : ℝ} (hT : 0 < T) (hu : u < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) limit) (hd : 0 ≤ d) (hr : d ≤ room z true)
    (hc : d ≤ forwardDelay dep p (dep.host r)) :
    ENNReal.ofReal ((base z + count * transitPrice dep c d) * T -
      transitBoundary dep la c u p z) ≤ Arrival.speakerFloor dep p la r c T u := by
  simpa only [sub_zero, mul_zero, zero_mul, add_zero] using
    net_of_sum dep la c u p r hT hu hz hd hr (le_refl 0) (cost := 0)
      (by simpa only [sub_zero] using transit_sum dep la c p r T hz.1 hd hc)

omit [DecidableEq H] [TimingSupport pop] in
private theorem transit_boundary_nn {z : ℝ} (hu : u < 1) (hz : z ∈ Set.Icc (0 : ℝ) limit) :
    0 ≤ transitBoundary dep la c u p z := by
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  have := hz.1.trans hz.2
  have := (room_bounds dep c u hz.2 true).1
  have := sub_pos.mpr hu
  have := dep.rate_pos
  unfold transitBoundary
  positivity

private def payment (z : ℝ) : ℝ := transitValue dep la c u z (distance dep c u p r z)

private theorem payment_bounds {z T : ℝ} (hT : 0 < T) (hu : u < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) limit) :
    payment dep la c u p r z ≤ ceiling ∧
    ENNReal.ofReal (payment dep la c u p r z * T - transitBoundary dep la c u p z) ≤
      Arrival.speakerFloor dep p la r c T u := by
  let d := distance dep c u p r z
  obtain ⟨hd,hr,hc⟩ := distance_bounds dep c u p r hz.2
  -- Zero transit is also an affordable witness when the deficit
  -- exceeds the guaranteed capture rate.
  obtain ⟨y,hy,hyr,hyc,he⟩ : ∃ y, 0 ≤ y ∧ y ≤ room z true ∧
      y ≤ forwardDelay dep p (dep.host r) ∧
      max 0 count * transitPrice dep c d = count * transitPrice dep c y := by
    rcases le_total 0 count with h|h
    · exact ⟨d,hd,hr,hc,by rw [max_eq_right h]⟩
    · exact ⟨0,le_rfl,hd.trans hr,hd.trans hc,by rw [max_eq_left h, zero_mul,
        transitPrice_zero, mul_zero]⟩
  change max 0 (base z + max 0 count * transitPrice dep c d) ≤ _ ∧
    ENNReal.ofReal (max 0 (base z + max 0 count * transitPrice dep c d) * T - _) ≤ _
  rw [he]
  have hcap : 0 ≤ ceiling := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (Real.exp_pos _).le
  refine ⟨max_le hcap (transit_net_cap dep la c u hu hz hyr), ?_⟩
  rcases le_total 0 (base z + count * transitPrice dep c y) with h|h
  · rw [max_eq_right h]
    exact transit_net_ge dep la c u p r hT hu hz hy hyr hyc
  rw [max_eq_left h, zero_mul, ENNReal.ofReal_of_nonpos
    (sub_nonpos.mpr (transit_boundary_nn dep la c u p hu hz))]
  exact zero_le

/-- Convert a price per receiver to a common bound on the capped
prefix. The boundary need only be integrable and independent of T. -/
private theorem paid_prefix {T edge : ℝ} (hT : 0 < T) (hR : 0 < R)
    (pay : Fin R → ℝ) (hn : 0 ≤ edge)
    (hb : ∀ j, pay j ≤ ceiling ∧ ENNReal.ofReal (pay j * T - edge) ≤
      Arrival.speakerFloor dep p la j c T u) :
    ENNReal.ofReal ((∑ j, pay j) / R - edge / T) ≤ Arrival.prefixRate dep p la c T u := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hv : (∑ j, pay j) / R ≤ ceiling := by
    refine (div_le_iff₀' hr).mpr ?_
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => (hb j).1)
  refine le_min (ENNReal.ofReal_le_ofReal ((sub_le_self _
    (div_nonneg hn hT.le)).trans hv)) ?_
  let f := fun j => pay j * T - edge
  have he : (∑ j, pay j) / R - edge / T =
      ((∑ j : Fin R, f j) / R) / T := by
    simp only [f, sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [he, ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_natCast,
    div_eq_mul_inv _ (R : ℝ≥0∞), mul_comm _ (R : ℝ≥0∞)⁻¹]
  refine ENNReal.div_le_div_right (le_trans ?_ (le_trans (le_max_left ..) (le_max_left ..))) _
  exact mul_le_mul_right ((ofReal_sum_le _ _).trans (sum_le_sum fun j _ =>
    (hb j).2.trans ((le_max_left ..).trans (le_max_left ..)))) _

omit [TimingSupport pop] in
private theorem distance_integrable {z : ℝ} (hz : z ≤ limit) :
    Integrable (fun ω => distance dep c u ω r z) unifiedMeasure := by
  have hm : Measurable (fun ω => distance dep c u ω r z) :=
    measurable_const.min (forwardDelay_measurable dep (dep.host r))
  refine Integrable.of_bound hm.aestronglyMeasurable (room z true) (Eventually.of_forall ?_)
  intro ω
  have hd := distance_bounds dep c u ω r hz
  rw [Real.norm_eq_abs, abs_of_nonneg hd.1]
  exact hd.2.1

omit [TimingSupport pop] in
private theorem payment_integrable {z : ℝ} (hz : z ≤ limit) :
    Integrable (fun ω => payment dep la c u ω r z) unifiedMeasure := by
  have hd := distance_integrable dep c u r hz
  have he : Integrable (fun ω => max 0 (distance dep c u ω r z - long)) unifiedMeasure :=
    (integrable_const _).sup (hd.sub (integrable_const _))
  exact (integrable_const (0 : ℝ)).sup ((integrable_const (base z)).add
    ((he.const_mul ((c.latency : ℝ) * short)).const_mul (max 0 count)))

private theorem distance_mean {z : ℝ} (hz : z ≤ limit) (pairs : ℕ) :
    forwardMeanLower Real.pi (room z (dep.host r != dep.sender)) pairs ≤
      ∫ ω, distance dep c u ω r z ∂unifiedMeasure := by
  have h (ω) := (distance_bounds dep c u ω r hz).1
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h)).mp ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h)
    (distance_integrable dep c u r hz).aestronglyMeasurable, ENNReal.ofReal_toReal
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h) |>.mp
        (distance_integrable dep c u r hz).hasFiniteIntegral).ne]
  refine forwardMeanLower_le dep (dep.host r) (room_bounds dep c u hz _).1 ?_ pairs
  intro hp he
  rw [he, bne_self_eq_false] at hp
  exact (lt_irrefl (0 : ℝ)) hp

/-- The two positive parts can only increase the expected payment.
No independence between propagation and the policy is assumed. -/
private theorem payment_mean {z : ℝ} (hz : z ≤ limit) (pairs : ℕ) :
    transitRate dep.rate u C B la.val z Real.pi pairs (dep.host r != dep.sender) ≤
      ∫ ω, payment dep la c u ω r z ∂unifiedMeasure := by
  let d := fun ω => distance dep c u ω r z
  let m := forwardMeanLower Real.pi (room z (dep.host r != dep.sender)) pairs
  let price := (c.latency : ℝ) * short
  have hp : 0 ≤ price := mul_nonneg c.latency.coe_nonneg (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)
  have hd := distance_integrable dep c u r hz
  have he : Integrable (fun ω => max 0 (d ω - long)) unifiedMeasure :=
    (integrable_const _).sup (hd.sub (integrable_const _))
  have hm : max 0 (m - long) ≤ ∫ ω, max 0 (d ω - long) ∂unifiedMeasure := by
    refine max_le (integral_nonneg fun _ => le_max_left ..) ?_
    refine le_trans ?_ (integral_mono (hd.sub' (integrable_const _)) he (fun ω => le_max_right ..))
    rw [integral_sub hd (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_le_sub (distance_mean dep c u r hz pairs) le_rfl
  have eq : transitRate dep.rate u C B la.val z Real.pi pairs (dep.host r != dep.sender) =
      max 0 (base z + max 0 count * (price * max 0 (m - long))) := by
    unfold price
    rw [← maxClockLogRateK_eq]
    rfl
  rw [eq]
  have hi := payment_integrable dep la c u r hz
  have ha := (he.const_mul price).const_mul (max 0 count)
  refine max_le (integral_nonneg (fun _ => le_max_left ..)) ?_
  refine le_trans ?_ (integral_mono ((integrable_const (base z)).add ha) hi (fun _ => le_max_right ..))
  rw [integral_add' (integrable_const _) ha, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm hp) (le_max_left ..))

/-- Mean of the physical lower rates, with zero one-way distance for
local playback. All prices, speeds and the integration resolution are
inputs. -/
def transitLower (z : ℝ) (pairs : ℕ) : ℝ :=
  speakerMean fun j => transitRate dep.rate u C B la.val z Real.pi pairs (dep.host j != dep.sender)

/-- The physical charge guaranteed along every sequence of growing
horizons. A limsup alone cannot be deducted from a limsup of losses. -/
def sustainedArrival : ℝ≥0∞ :=
  liminf (fun n : ℕ =>
    ∫⁻ p, Arrival.prefixRate dep p la c ((n : ℝ) + 1) u ∂unifiedMeasure) atTop

private theorem sustained_le_arrivalLimit :
    sustainedArrival dep la c u ≤ Arrival.arrivalLimit dep la c u :=
  liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

/-- Only the expected payment must dominate the lower rate. The payment
may depend on the horizon and all of the disturbances on a path. -/
private theorem arrival_of_payments (hR : 0 < R)
    (rate : Fin R → ℝ) (pay : ℝ → Fin R → UnifiedSpace H R → ℝ)
    (edge : UnifiedSpace H R → ℝ) (hb : Integrable edge unifiedMeasure)
    (hn : ∀ ω, 0 ≤ edge ω)
    (hs : ∀ T, 0 < T → ∀ j ω, pay T j ω ≤ ceiling ∧
      ENNReal.ofReal (pay T j ω * T - edge ω) ≤ Arrival.speakerFloor dep ω la j c T u)
    (hm : ∀ᶠ T in atTop, 0 < T → ∀ j, Integrable (pay T j) unifiedMeasure ∧
      rate j ≤ ∫ ω, pay T j ω ∂unifiedMeasure) :
    ENNReal.ofReal (speakerMean rate) ≤ sustainedArrival dep la c u := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hb' : Tendsto (fun n : ℕ => (∫ ω, edge ω ∂unifiedMeasure) /
      ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have ht' := hb'.const_sub (speakerMean rate)
  rw [sub_zero] at ht'
  rw [← (ENNReal.tendsto_ofReal ht').liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [ht.eventually hm] with n hh
  let T := (n : ℝ) + 1
  have hT : 0 < T := by unfold T; positivity
  let avg (ω) := (∑ j, pay T j ω) / (R : ℝ)
  have hi (j) (_ : j ∈ (univ : Finset (Fin R))) := (hh hT j).1
  have ha : Integrable avg unifiedMeasure := (integrable_finsetSum _ hi).div_const _
  have hl : speakerMean rate ≤ ∫ ω, avg ω ∂unifiedMeasure := by
    unfold avg speakerMean
    rw [foldl_sum_finRange, integral_div, integral_finsetSum _ hi]
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => (hh hT j).2) (Nat.cast_nonneg R)
  refine (ENNReal.ofReal_le_ofReal (sub_le_sub hl (le_refl _))).trans ?_
  have hobs := ha.sub' (hb.div_const T)
  rw [← integral_div, ← integral_sub ha (hb.div_const T),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hobs]
  refine le_trans ?_ (lintegral_mono fun ω => paid_prefix dep la c u ω hT hR
    (fun j => pay T j ω) (hn ω) (fun j => hs T hT j ω))
  exact ENNReal.ofReal_le_of_le_toReal (sub_le_self _ ENNReal.toReal_nonneg)

theorem transitLower_le_arrivalLimit (hR : 0 < R) (hu : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit) (pairs : ℕ) :
    ENNReal.ofReal (transitLower dep la c u z pairs) ≤ Arrival.arrivalLimit dep la c u := by
  refine le_trans ?_ (sustained_le_arrivalLimit dep la c u)
  refine arrival_of_payments dep la c u hR _ (fun _ j ω => payment dep la c u ω j z)
    (fun ω => transitBoundary dep la c u ω z) ?_
    (fun ω => transit_boundary_nn dep la c u ω hu hz)
    (fun _ hT j ω => payment_bounds dep la c u ω j hT hu hz)
    (Eventually.of_forall fun _ _ j => ⟨payment_integrable dep la c u j hz.2,
      payment_mean dep la c u j hz.2 pairs⟩)
  have := lateStart_integrable dep
  unfold transitBoundary
  fun_prop

theorem transitLower_le_rootLimit (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit) (pairs : ℕ) :
    ENNReal.ofReal (transitLower dep la c u z pairs) ≤ rootLimit dep la c u L :=
  (transitLower_le_arrivalLimit dep la c u hR hu' hz pairs).trans
    (arrivalLimit_le_rootLimit dep la c u L hu hu')

section Lead

open RequestLead
local notation "O" => dep.devBlockSize (some (dep.device r))
local notation "unit" => ((c.latency : ℝ) * short)
local notation "lead" z:max e:max => leadCredit dep.rate u C z e
local notation "cap" z:max e:max => z + unit * lead z e
local notation "path" z:max e:max => distance dep c u p r (cap z e)
local notation "fee" z:max e:max => unit * lead z e * leadExposure B O
local notation "reserve" e:max => Real.exp (-maxClockLogRate) * e

omit [DecidableEq H] pop in
private theorem lead_bounds {z e : ℝ} (hz : z ≤ limit) (he : 0 ≤ e) :
    0 ≤ lead z e ∧ lead z e ≤ reserve e ∧ (cap z e) ≤ limit ∧
      lead z e + room (cap z e) true ≤ room z true := by
  have hx : lead z e = min (room z true) (reserve e) := by
    rw [← maxClockLogRateK_eq]
    rfl
  have hr := room_bounds dep c u hz true
  have hp : 0 ≤ unit := mul_nonneg c.latency.coe_nonneg
    (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)
  have hc : (cap z e) ≤ limit := le_sub_iff_add_le'.mp
    ((mul_le_mul_of_nonneg_left (hx.le.trans (min_le_left ..)) hp).trans hr.2.2)
  refine ⟨(le_min hr.1 (mul_nonneg (Real.exp_pos _).le he)).trans hx.ge,
    hx.le.trans (min_le_right ..), hc, ?_⟩
  have hm := (room_bounds dep c u hc true).2.2
  have eq (y : ℝ) : room y true = if 0 < unit then (limit-y)/unit else 0 := by
    rw [← maxClockLogRateK_eq]
    simp only [transitRoom,Bool.and_eq_true,true_and]
    change (if decide (0 < (c.latency : ℝ) *
      (Real.exp (-maxClockLogRateK) / dep.rate)) = true then _ else _) = _
    simp only [decide_eq_true_eq]
    rfl
  rcases hp.eq_or_lt with h|h
  · simp only [hx,eq,not_lt_of_ge h.ge,ite_false,add_zero]
    exact min_le_left ..
  have hroom : room z true = (limit-z)/unit := by rw [eq,ite_eq_left h]
  rw [hroom,le_div_iff₀' h]
  linarith only [hm]

private theorem lead_sum {T z e : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit) (he : 0 ≤ e) :
    let d := lead z e + path z e
    ((slow * (T-early dep p-d) - (la.val + (B : ℝ))) / B - 1) *
      (blockBill z + B * transitPrice dep c d) - RequestLead.bill dep p r T e (fee z e) ≤
      ∑ n ∈ Arrival.captured dep p T, min (z + transitPrice dep c d)
        (Arrival.framePrice dep p la r c T n) := by
  intro d
  obtain ⟨hl,hle,hc,_⟩ := lead_bounds dep c u hz.2 he
  obtain ⟨hp,_,hpath⟩ := distance_bounds dep c u p r hc
  have hd := add_nonneg hl hp
  have hx := mul_nonneg (mul_nonneg c.latency.coe_nonneg
    (div_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)) hl
  refine transit_sum_with dep la c p r T hz.1 hd (early_nn dep p) _
    (fun n => ite_nonneg hx le_rfl) (lost_sum dep p la r T e d _ hx) ?_
  intro n hn
  let m := captureLast B la.val n
  have ha := early_nn dep p
  by_cases hh : lost dep p r T e ((W).source.capture m + d)
  · rw [ite_eq_left hh]
    have hq := framePrice_ge dep la c p r hp hpath (T := T) (n := n)
      (hn.trans (mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith only [ha,hl])
        (mul_nonneg (Real.exp_pos _).le dep.rate_pos.le)))
    have hs : max 0 (d-long) ≤ max 0 (path z e-long) + lead z e := by
      refine max_le (add_nonneg (le_max_left ..) hl) ?_
      dsimp only [d]
      linarith only [le_max_right 0 (path z e-long)]
    unfold transitPrice at hq ⊢
    linarith only [hq,mul_le_mul_of_nonneg_left hs (mul_nonneg c.latency.coe_nonneg
      (div_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le))]
  rw [ite_eq_right hh,add_zero]
  obtain ⟨hm,hm'⟩ := last_bounds (dep.devBlockSize_pos none) la.val n
  have ht : (W).source.capture m + d ≤ T - early dep p :=
    le_sub_iff_add_le.mp (capture_lt dep p (n := m)
      ((show (m : ℝ) < (n : ℝ) + la.val + B by exact_mod_cast hm').trans_le hn)).le
  have hr : (W).source.capture m + path z e ≤
      Arrival.readyAt dep p r (Arrival.handover dep p la n) T := by
    refine (le_min ?_ (add_le_add ((W).source.handed_after
      ((n + (la.val-1)) / B)) hpath)).trans (Arrival.transit_le_ready dep p r _ T)
    change (W).source.capture m + path z e ≤ T
    unfold d at ht
    linarith only [ht,hl,ha]
  have hw := usable dep p r ht (h := Arrival.handover dep p la n)
    (by dsimp only [d]; linarith only [hr,hle]) hh
  refine frame_of_delay dep la c p r hd ?_
  unfold Arrival.delay
  linarith only [hw,elapsed dep p hm]

private def leadPayment (T z e : ℝ) : ℝ :=
  let gross := base z + count * transitPrice dep c (lead z e + path z e)
  max 0 (gross - RequestLead.bill dep p r T e (fee z e) / T)

private def leadBoundary (z : ℝ) : ℝ :=
  transitBoundary dep la c u p z + slow * early dep p * limit

omit [DecidableEq H] [TimingSupport pop] in
private theorem edge_nn (hu : u < 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit) :
    0 ≤ leadBoundary dep la c u p z :=
  add_nonneg (transit_boundary_nn dep la c u p hu hz) (mul_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le dep.rate_pos.le) (early_nn dep p)) (hz.1.trans hz.2))

private theorem lead_payment_bounds {T z e : ℝ} (hT : 0 < T) (hu : u < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) limit) (he : 0 ≤ e) :
    leadPayment dep la c u p r T z e ≤ ceiling ∧
    ENNReal.ofReal (leadPayment dep la c u p r T z e * T - leadBoundary dep la c u p z) ≤
      Arrival.speakerFloor dep p la r c T u := by
  obtain ⟨hl,_,hc,hr⟩ := lead_bounds dep c u hz.2 he
  obtain ⟨hp,hd,_⟩ := distance_bounds dep c u p r hc
  have hy := (add_le_add (le_refl (lead z e)) hd).trans hr
  have hx : 0 ≤ fee z e := mul_nonneg (mul_nonneg (mul_nonneg c.latency.coe_nonneg
    (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)) hl) (exposure_nn dep r)
  have hb : 0 ≤ RequestLead.bill dep p r T e (fee z e) := mul_nonneg hx (Nat.cast_nonneg _)
  have hc' := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (Real.exp_pos maxClockLogRate).le
  simp only [leadPayment]
  refine ⟨max_le hc' ((sub_le_self _ (div_nonneg hb hT.le)).trans
    (transit_net_cap dep la c u hu hz hy)), ?_⟩
  rw [max_mul_of_nonneg _ _ hT.le, ← max_sub_sub_right, ENNReal.ofReal_max,zero_mul,
    ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (edge_nn dep la c u p hu hz)),max_eq_right
      zero_le,sub_mul,div_mul_cancel₀ _ hT.ne']
  exact net_of_sum dep la c u p r hT hu hz (add_nonneg hl hp) hy
    (early_nn dep p) (lead_sum dep la c u p r hz he)

local notation "estimate" z:max e:max a:max n:max =>
  leadRate dep.rate u C B la.val O z (dep.speakerLead r) e a Real.pi n (dep.host r != dep.sender)
local notation "badRate" e:max a:max =>
  firstLateLimit dep.rate (dep.speakerLead r - e) O a
local notation "pred" z:max e:max n:max =>
  forwardMeanLower Real.pi (room (cap z e) (dep.host r != dep.sender)) n

omit [TimingSupport pop] in
private theorem lead_rate_eq (z e a : ℝ) (pairs : ℕ) :
    estimate z e a pairs = max 0
      (base z + count * transitPrice dep c (lead z e + pred z e pairs) -
        (fee z e) * badRate e a) := by
  rw [← maxClockLogRateK_eq]
  rfl

private theorem value_integrable {z e : ℝ} (hc : (cap z e) ≤ limit) (T : ℝ) :
    Integrable (fun ω => leadPayment dep la c u ω r T z e) unifiedMeasure := by
  have h := distance_integrable dep c u r hc
  have hp := bill_integrable dep r T e (fee z e)
  unfold leadPayment transitPrice
  dsimp only
  exact (integrable_const _).sup (((integrable_const _).add
    (((integrable_const _).sup
      (((integrable_const _).add h).sub (integrable_const _))).const_mul unit |>.const_mul _)).sub
      (hp.div_const _))

/-- No independence between the propagation mark and the number
of late requests. Their prices are combined before taking the mean. -/
private theorem lead_mean {z e a ε : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit)
    (he : 0 ≤ e) (ha : a ∈ Set.Ioo 0 (reserve (dep.speakerLead r - e)))
    (hε : 0 < ε) (pairs : ℕ) :
    ∀ᶠ T in atTop, (estimate z e a pairs) - ε ≤
      ∫ q, leadPayment dep la c u q r T z e ∂unifiedMeasure := by
  obtain ⟨hl,_,hc,_⟩ := lead_bounds dep c u hz.2 he
  have hp : 0 ≤ unit := mul_nonneg c.latency.coe_nonneg
    (div_nonneg (Real.exp_pos _).le dep.rate_pos.le)
  have hx := mul_nonneg (mul_nonneg hp hl) (exposure_nn dep r)
  filter_upwards [eventually_bill dep r ha hx hε] with T ht
  rw [lead_rate_eq,sub_le_iff_le_add]
  have hn : 0 ≤ ∫ q, leadPayment dep la c u q r T z e ∂unifiedMeasure :=
    integral_nonneg fun _ => le_max_left ..
  refine max_le (add_nonneg hn hε.le) ?_
  rcases le_total 0 count with h|h
  · let y := fun q => distance dep c u q r (cap z e)
    let m := lead z e + pred z e pairs
    have hi : Integrable (fun q => lead z e + y q) unifiedMeasure :=
      (integrable_const _).add (distance_integrable dep c u r hc)
    have hd : Integrable (fun q => lead z e + y q - long) unifiedMeasure :=
      hi.sub (integrable_const _)
    have hl' := (integrable_const (0 : ℝ)).sup hd
    have hm : max 0 (m - long) ≤
        ∫ q, max 0 (lead z e + y q - long) ∂unifiedMeasure := by
      refine max_le (integral_nonneg fun _ => le_max_left ..) ?_
      refine le_trans ?_ (integral_mono hd hl' fun _ => le_max_right ..)
      unfold y
      rw [integral_sub hi (integrable_const _),integral_add (integrable_const _)
        (distance_integrable dep c u r hc), integral_const, integral_const, probReal_univ,
        one_smul, one_smul]
      exact sub_le_sub (add_le_add le_rfl (distance_mean dep c u r hc pairs)) le_rfl
    have hj := ((integrable_const (base z)).add ((hl'.const_mul unit).const_mul count))
    have hk := (bill_integrable dep r T e (fee z e)).div_const T
    have hf := integral_mono (hj.sub' hk) (value_integrable dep la c u r hc T)
      (fun _ => le_max_right ..)
    rw [integral_sub hj hk,integral_add' (integrable_const _) ((hl'.const_mul unit).const_mul count),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,integral_div] at hf
    have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hp) h
    refine sub_le_iff_le_add.mpr ((add_le_add le_rfl hg).trans ((sub_le_iff_le_add.mp hf).trans ?_))
    linarith only [ht]
  · have hs := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le
    have hb := mul_le_mul_of_nonneg_left (block_bounds dep la c hz.1).2 hs
    have hq := mul_nonneg hx (Callback.Deadline.firstLate_nonneg dep r ha)
    have hy := mul_nonpos_of_nonpos_of_nonneg h (transitPrice_nn dep c (lead z e + pred z e pairs))
    rw [base_eq]
    linarith only [hb,hq,hy,mul_nonpos_of_nonpos_of_nonneg h hz.1,hn,hε]

/-- Lead allocations are analytical choices, independent for each
speaker. The host allowance must leave positive time for the FIFO. -/
def LeadAllocation (e a : Fin R → ℝ) : Prop :=
  ∀ j, 0 ≤ e j ∧ a j ∈ Set.Ioo 0 (reserve (dep.speakerLead j - e j))

def leadLower (z : ℝ) (e a : Fin R → ℝ) (pairs : ℕ) : ℝ :=
  speakerMean fun j => leadRate dep.rate u C B la.val (dep.devBlockSize (some (dep.device j)))
    z (dep.speakerLead j) (e j) (a j) Real.pi pairs (dep.host j != dep.sender)

theorem leadLower_le_sustained (hR : 0 < R) (hu : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit)
    {e a : Fin R → ℝ} (ha : LeadAllocation dep e a) (pairs : ℕ) :
    ENNReal.ofReal (leadLower dep la c u z e a pairs) ≤ sustainedArrival dep la c u := by
  let rate := fun j => leadRate dep.rate u C B la.val (dep.devBlockSize (some (dep.device j)))
    z (dep.speakerLead j) (e j) (a j) Real.pi pairs (dep.host j != dep.sender)
  have hB : Integrable (fun q => leadBoundary dep la c u q z) unifiedMeasure := by
    have hl := lateStart_integrable dep
    have he := early_integrable dep
    unfold leadBoundary transitBoundary
    fun_prop
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (leadLower dep la c u z e a pairs - ε))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (leadLower dep la c u z e a pairs))) := by
    simpa only [sub_zero] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := leadLower dep la c u z e a pairs)).sub
        (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hs : speakerMean (fun j => rate j - ε) = leadLower dep la c u z e a pairs - ε := by
    change speakerMean (fun j => rate j - ε) = speakerMean rate - ε
    unfold speakerMean
    rw [foldl_sum_finRange,foldl_sum_finRange,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    change ((∑ j, rate j) - R * ε) / (R : ℝ) = (∑ j, rate j) / (R : ℝ) - ε
    rw [sub_div, mul_div_cancel_left₀ _ hr]
  rw [← hs]
  refine arrival_of_payments dep la c u hR _ (fun T j ω => leadPayment dep la c u ω j T z (e j))
    _ hB (fun ω => edge_nn dep la c u ω hu hz)
    (fun _ hT j ω => lead_payment_bounds dep la c u ω j hT hu hz (ha j).1) ?_
  have hm := eventually_all.mpr fun j =>
    lead_mean dep la c u j hz (ha j).1 (ha j).2 (show 0 < ε from hε) pairs
  filter_upwards [hm] with T ht
  exact fun _ j => ⟨value_integrable dep la c u j (lead_bounds dep c u hz.2 (ha j).1).2.2.1 T,
    ht j⟩

theorem leadLower_le_arrivalLimit (hR : 0 < R) (hu : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit)
    {e a : Fin R → ℝ} (ha : LeadAllocation dep e a) (pairs : ℕ) :
    ENNReal.ofReal (leadLower dep la c u z e a pairs) ≤ Arrival.arrivalLimit dep la c u :=
  (leadLower_le_sustained dep la c u hR hu hz ha pairs).trans
    (sustained_le_arrivalLimit dep la c u)

theorem leadLower_le_rootLimit (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) limit)
    {e a : Fin R → ℝ} (ha : LeadAllocation dep e a) (pairs : ℕ) :
    ENNReal.ofReal (leadLower dep la c u z e a pairs) ≤ rootLimit dep la c u L :=
  (leadLower_le_arrivalLimit dep la c u hR hu' hz ha pairs).trans
    (arrivalLimit_le_rootLimit dep la c u L hu hu')


end Lead

end Transit

/-! ## Tracking on long forward paths

Even without a latency price, a sufficiently late crossing must pay for
tracking. Charge the fraction of the omission cap forced by the path
when the target is low at capture, using one common terminal prefix.
On each long path debit the entire possible deficit, allowing the policy
to leave precisely its most expensive frames uncovered.
-/

section LateTracking

local notation "limit" => captureCap u C
local notation "threshold" => lateTrackingDelay dep.rate u C
local notation "deficit" => captureDeficit dep.rate u
local notation "ceiling" => (c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate
local notation "low" => longLow dep (dep.host r)
local notation "event" => longForward dep (dep.host r)

omit [DecidableEq H] pop in
private theorem limit_nn (hu : u < 1) : 0 ≤ limit :=
  div_nonneg c.missed.coe_nonneg (holeLoss_pos c hu).le

local notation "cut" => trackingLayer dep.rate u C

/-- One increment of the permitted charge per omitted crossing. -/
def trackingIncrement (pairs : ℕ) : ℝ := limit / ((pairs + 1 : ℕ) : ℝ)

omit [DecidableEq H] pop in
private theorem increment_nn (hu : u < 1) (pairs : ℕ) : 0 ≤ trackingIncrement c u pairs :=
  div_nonneg (limit_nn c u hu) (Nat.cast_nonneg _)

omit [DecidableEq H] pop in
private theorem increment_le (hu : u < 1) {pairs j : ℕ} (hj : j ∈ range (pairs + 1)) :
    trackingIncrement c u pairs * ↑(j + 1) ≤ limit := by
  have h : (↑(j+1) : ℝ) ≤ ↑(pairs+1) := Nat.cast_le.mpr (mem_range.mp hj)
  refine (mul_le_mul_of_nonneg_left h (increment_nn c u hu pairs)).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

omit [DecidableEq H] [TimingSupport pop] in
private theorem trackingDelayAt_eq (z : ℝ) :
    trackingDelayAt dep.rate C z = if 0 < (c.tracking : ℝ) * short then
        long + pop.target.median + Real.sqrt (z / (c.tracking * short)) else 0 := by
  rw [← maxClockLogRateK_eq]
  unfold trackingDelayAt
  simp only [show ∀ x : ℝ, (AlgScalar.lt s0 x = true) ↔ 0 < x from
    fun _ => ⟨of_decide_eq_true,decide_eq_true⟩]
  rfl

omit [DecidableEq H] [TimingSupport pop] in
private theorem active_tracking (hd : 0 < threshold) : 0 < (c.tracking : ℝ) * short := by
  by_contra h
  rw [lateTrackingDelay, trackingDelayAt_eq, ite_eq_right h] at hd
  exact lt_irrefl _ hd

omit [DecidableEq H] [TimingSupport pop] in
private theorem layer_price (pairs j : ℕ) :
    cut pairs j = trackingDelayAt dep.rate C (trackingIncrement c u pairs * ↑(j+1)) := by
  change trackingDelayAt dep.rate C (limit * ((↑(j+1) : ℝ) / ↑(pairs+1))) = _
  unfold trackingIncrement
  rw [← mul_div_assoc, div_mul_eq_mul_div]

omit [DecidableEq H] [TimingSupport pop] in
private theorem trackingLayer_eq (hd : 0 < threshold) (pairs j : ℕ) :
    cut pairs j = long + pop.target.median + Real.sqrt
      ((trackingIncrement c u pairs * ↑(j+1)) / (c.tracking * short)) := by
  rw [layer_price, trackingDelayAt_eq, ite_eq_left (active_tracking dep c u hd)]

omit [DecidableEq H] in
private theorem cut_bounds (hu : u < 1) (hd : 0 < threshold) {pairs j : ℕ}
    (hj : j ∈ range (pairs+1)) : 0 < cut pairs j ∧ cut pairs j ≤ threshold := by
  have ht := (inferInstance : TimingSupport pop).positive pop.target.median
    (by simp [WorldPrior.positiveInputs])
  have hb := active_tracking dep c u hd
  rw [trackingLayer_eq dep c u hd, lateTrackingDelay, trackingDelayAt_eq, ite_eq_left hb]
  exact ⟨add_pos_of_pos_of_nonneg (add_pos (div_pos (Real.exp_pos _) dep.rate_pos) ht)
    (Real.sqrt_nonneg _), add_le_add le_rfl (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (increment_le c u hu hj) hb.le))⟩

omit pop in
/-- The highest triggered index pays for all triggered increments.
An index j represents j+1 increments, even when j is zero. -/
private theorem increments_le {Ω : Type} (A : ℕ → Set Ω) (ω : Ω) {w b : ℝ}
    (hw : 0 ≤ w) (hb : 0 ≤ b) (m : ℕ)
    (h : ∀ j ∈ range m, ω ∈ A j → w * ↑(j+1) ≤ b) :
    w * (∑ j ∈ range m, (A j).indicator 1 ω) ≤ b := by
  induction m with
  | zero => simpa only [range_zero, sum_empty, mul_zero] using hb
  | succ m ih =>
    by_cases hm : ω ∈ A m
    · refine (mul_le_mul_of_nonneg_left ?_ hw).trans (h m (mem_range.mpr (Nat.lt_succ_self m)) hm)
      have h1 (j : ℕ) : (A j).indicator (1 : Ω → ℝ) ω ≤ 1 := by
        simp only [Set.indicator, Pi.one_apply]
        split <;> norm_num
      simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
        sum_le_sum (s := range (m+1)) (fun j _ => h1 j)
    rw [sum_range_succ, Set.indicator_of_notMem hm, add_zero]
    exact ih fun j hj => h j (range_mono (Nat.le_succ m) hj)

/-- A single witness for the arrival bound on the whole prefix when
tracking has positive price. The controller never receives this value. -/
def pathTrackingPrice (pairs : ℕ) : ℝ :=
  trackingIncrement c u pairs * ∑ j ∈ range (pairs+1), (event (cut pairs j)).indicator 1 p

omit [TimingSupport pop] in
theorem pathTrackingPrice_bounds (hu : u < 1) (pairs : ℕ) :
    pathTrackingPrice dep c u p r pairs ∈ Set.Icc (0 : ℝ) limit := by
  have hw := increment_nn c u hu pairs
  refine ⟨mul_nonneg hw (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
    increments_le _ _ hw (limit_nn c u hu) _ ?_⟩
  exact fun _ hj _ => increment_le c u hu hj

omit pop in
private theorem within_increment {Ω : Type} (A : ℕ → Set Ω) (ω : Ω) {w z : ℝ}
    (hw : 0 ≤ w) (n : ℕ) (hz : z ≤ w * ((n : ℝ) + 1))
    (h : ∀ j ∈ range n, w * ↑(j+1) ≤ z → ω ∈ A j) :
    z ≤ w * (∑ j ∈ range n, (A j).indicator 1 ω) + w := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    by_cases hl : w * ↑(n+1) ≤ z
    · have he (j : ℕ) (hj : j ∈ range (n+1)) : (A j).indicator (1 : Ω → ℝ) ω = 1 := by
        have hk : (↑(j+1) : ℝ) ≤ ↑(n+1) := Nat.cast_le.mpr (mem_range.mp hj)
        exact Set.indicator_of_mem (h j hj ((mul_le_mul_of_nonneg_left hk hw).trans hl)) _
      rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul, mul_one]
      rwa [mul_add, mul_one] at hz
    have hb : z ≤ w * ((n : ℝ) + 1) := by
      rw [← Nat.cast_succ]
      exact le_of_not_ge hl
    rw [sum_range_succ]
    refine (ih hb (fun j hj => h j (range_mono (Nat.le_succ n) hj))).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hw) _

omit [TimingSupport pop] in
/-- The price used in the arrival proof loses at most one increment
compared with any charge the forward delay supports at a low target.
This controls price discretization, independently of the probability
estimate used when integrating the events. -/
theorem pathTrackingPrice_error (hu : u < 1) (pairs : ℕ) {z : ℝ} (hz : z ≤ limit)
    (hd : trackingDelayAt dep.rate C z ≤ forwardDelay dep p (dep.host r)) :
    z ≤ pathTrackingPrice dep c u p r pairs + limit / ↑(pairs+1) := by
  have hw := increment_nn c u hu pairs
  refine within_increment _ _ hw _ ?_ ?_
  · rw [mul_add, mul_one]
    exact hz.trans (le_add_of_le_of_nonneg (div_mul_cancel₀ _ (by positivity)).symm.le hw)
  intro j _ hj
  change cut pairs j ≤ forwardDelay dep p (dep.host r)
  refine le_trans ?_ hd
  rw [layer_price, trackingDelayAt_eq, trackingDelayAt_eq]
  split
  next hb => exact add_le_add le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hj hb.le))
  exact le_rfl

omit [DecidableEq H] pop in
private theorem late_price {a b d t z : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b * short) (hz : 0 ≤ z)
    (hd : t + Real.sqrt (z/(b * short)) ≤ d) :
    z ≤ arrivalPrice a b t d * short := by
  have hp := div_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos
  have hb' : 0 < b := pos_of_mul_pos_left hb hp.le
  let x := max (max 0 d) (t - a/(b+b))
  have hx : 0 ≤ x := (le_max_left ..).trans (le_max_left ..)
  have hg : Real.sqrt (z/(b * short)) ≤ x-t :=
    le_sub_iff_add_le'.mpr (hd.trans ((le_max_right ..).trans (le_max_left ..)))
  have he : arrivalPrice a b t d = a*x + b*((x-t)*(x-t)) := by
    unfold arrivalPrice
    dsimp only
    rw [ite_eq_left (show AlgScalar.lt s0 b = true from decide_eq_true hb')]
    rfl
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg ha hx)) hp.le)
  rw [mul_right_comm b, ← pow_two]
  exact (div_le_iff₀' hb).mp ((Real.sq_sqrt (div_nonneg hz hb.le)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hg 2))

private theorem low_price (hu : u < 1) (hd : 0 < threshold) (pairs : ℕ) {T : ℝ} {n : ℕ}
    (hn : (n : ℝ) + la.val + B ≤ slow * (T-threshold))
    (hl : p ∈ low 0 n) :
    pathTrackingPrice dep c u p r pairs ≤ Arrival.framePrice dep p la r c T n := by
  have hg := longLow_target dep p _ _ _ hl
  have hp := (div_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos).le
  have hb := active_tracking dep c u hd
  have hnn := ((mul_nonneg c.latency.coe_nonneg (le_max_left (0 : ℝ)
      (Arrival.delay dep p la r T n))).trans (least_latency (t := (W).target n) c.latency.coe_nonneg c.tracking.coe_nonneg))
  have hlen := (captureAt_succ_sub_bounds (extractHyper p.1) (extractDyn p.2)
    (extractRegular p.1 p.2) dep n).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlen hnn)
  refine increments_le _ _ (increment_nn c u hu pairs) (mul_nonneg hnn hp) _ ?_
  intro j hj he
  have hcut := (cut_bounds dep c u hu hd hj).2
  have ht := delay_ge dep la p r (n := n) (T := T) (d := cut pairs j) he
    (hn.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hcut _)
      (mul_pos (Real.exp_pos _) dep.rate_pos).le))
  have hd' : cut pairs j - long ≤ Arrival.delay dep p la r T n :=
    (sub_le_sub (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp)) le_rfl).trans ht
  rw [trackingLayer_eq dep c u hd] at hd'
  exact late_price dep (d := Arrival.delay dep p la r T n) (t := (W).target n)
    c.latency.coe_nonneg hb (mul_nonneg (increment_nn c u hu pairs) (Nat.cast_nonneg _))
    (by linarith only [hg,hd'])

private def lateFrames (T d : ℝ) : ℕ := ⌊slow * (T-d) - (la.val + (B : ℝ))⌋₊

private def lowCount (T d : ℝ) : ℝ :=
  ∑ n ∈ range (lateFrames dep la T threshold), (low d n).indicator 1 p

omit [TimingSupport pop] in
private theorem lowCount_le (T d : ℝ) :
    lowCount dep la c u p r T d ≤ (lateFrames dep la T threshold : ℝ) := by
  have h (n : ℕ) : (low d n).indicator (1 : UnifiedSpace H R → ℝ) p ≤ 1 := by
    simp only [Set.indicator, Pi.one_apply]
    split <;> norm_num
  unfold lowCount
  simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := range (lateFrames dep la T threshold)) (fun n _ => h n)

private theorem low_sum (hu : u < 1) (hd : 0 < threshold) (pairs : ℕ) (T : ℝ) :
    pathTrackingPrice dep c u p r pairs * lowCount dep la c u p r T 0 ≤
      ∑ n ∈ Arrival.captured dep p T, min (pathTrackingPrice dep c u p r pairs) (Arrival.framePrice dep p la r c T n) := by
  have hn {n} (h : n ∈ range (lateFrames dep la T threshold)) :
      (n : ℝ) + la.val + B < slow * (T-threshold) := by
    have hh : (n : ℝ) < slow * (T-threshold) - (la.val + (B : ℝ)) :=
      Nat.lt_of_lt_floor (mem_range.mp h)
    linarith only [hh]
  have hsub : range (lateFrames dep la T threshold) ⊆ Arrival.captured dep p T := by
    intro n h
    rw [Arrival.mem_captured]
    have he := hn h
    exact (capture_lt dep p (T := T-threshold) (n := n)
      (by linarith only [he,Nat.cast_nonneg (α := ℝ) la.val,Nat.cast_nonneg (α := ℝ) B])).trans_le
      (sub_le_self _ hd.le)
  have nn (n : ℕ) : 0 ≤ min (pathTrackingPrice dep c u p r pairs) (Arrival.framePrice dep p la r c T n) :=
    le_min (pathTrackingPrice_bounds dep c u p r hu pairs).1 (mul_nonneg
      ((mul_nonneg c.latency.coe_nonneg (le_max_left ..)).trans
        (least_latency c.latency.coe_nonneg c.tracking.coe_nonneg))
      (sub_nonneg.mpr ((W).source.capture_strictMono (Nat.lt_succ_self n)).le))
  rw [lowCount, mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => nn n))
  intro n h
  by_cases hl : p ∈ low 0 n
  · rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
    exact le_min le_rfl (low_price dep la c u p r hu hd pairs (hn h).le hl)
  rw [Set.indicator_of_notMem hl, mul_zero]
  exact nn n

/-- Center every layer at the same number of eligible captures. The
last threshold allows sufficient time even on the most expensive layer. -/
private def lateFactor (T d : ℝ) : ℝ :=
  lowCount dep la c u p r T d / T +
    (event d).indicator 1 p * (slow/2 - deficit - lateFrames dep la T threshold / (2*T))

private def latePay (T : ℝ) (pairs : ℕ) : ℝ :=
  pathTrackingPrice dep c u p r pairs * lateFactor dep la c u p r T 0

omit [TimingSupport pop] in
/-- Membership in the low-target event is the same on every active
layer. This identity does not assume independent marks across frames. -/
private theorem latePay_eq (T : ℝ) (pairs : ℕ) :
    latePay dep la c u p r T pairs = trackingIncrement c u pairs *
      ∑ j ∈ range (pairs+1), lateFactor dep la c u p r T (cut pairs j) := by
  rw [latePay, pathTrackingPrice, mul_assoc, sum_mul]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  have h0 : p ∈ event 0 := forwardDelay_nonneg dep p (dep.host r)
  by_cases h : p ∈ event (cut pairs j)
  · have he (n : ℕ) : p ∈ low 0 n ↔ p ∈ low (cut pairs j) n := by
      simp only [longLow, Set.mem_inter_iff, h0, h, true_and]
    simp only [lateFactor, Set.indicator_of_mem h, Set.indicator_of_mem h0, Pi.one_apply, one_mul]
    simp only [lowCount, Set.indicator, he]
  have hn (n : ℕ) : p ∉ low (cut pairs j) n := fun a => h a.1
  simp only [lateFactor, lowCount, Set.indicator_of_notMem h, Set.indicator_of_notMem (hn _),
    sum_const_zero, zero_mul, zero_div, add_zero]

private def lateBoundary (d : ℝ) : ℝ :=
  limit * ((slow*d + (la.val + (B : ℝ)) + 1)/2 + 2 + (1-u) * (slow * lateStart dep p + 2))

omit [DecidableEq H] [TimingSupport pop] in
private theorem lateBoundary_nn (hu : u < 1) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ lateBoundary dep la c u p d := by
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  have := dep.rate_pos
  have := sub_pos.mpr hu
  unfold lateBoundary
  exact mul_nonneg (limit_nn c u hu) (by positivity)

omit [DecidableEq H] pop in
private theorem pay_ceiling (hu : u < 1) : limit * (slow - deficit) ≤ ceiling := by
  have hv := limit_nn c u hu
  have hp : limit * (1-u) ≤ (c.missed : ℝ) :=
    (mul_le_mul_of_nonneg_left (show 1-u ≤ holeLoss c u from le_max_left ..) hv).trans
      ((le_div_iff₀ (holeLoss_pos c hu)).mp le_rfl)
  have hslow := (mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos).le
  have hf : slow ≤ fast := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_self maxClockLogRate_pos.le)) dep.rate_pos.le
  rw [deficit_eq]
  linarith only [mul_le_mul_of_nonneg_left hf hv, mul_le_mul_of_nonneg_right hp hslow,
    mul_le_mul_of_nonneg_left hf c.missed.coe_nonneg]

private theorem latePay_bounds (hu : u < 1) (hd : 0 < threshold) (hcount : 0 ≤ slow/2 - deficit)
    (pairs : ℕ) {T : ℝ} (ht : 0 < T) :
    latePay dep la c u p r T pairs ≤ ceiling ∧
      ENNReal.ofReal (latePay dep la c u p r T pairs * T - lateBoundary dep la c u p threshold)
        ≤ Arrival.speakerFloor dep p la r c T u := by
  let z := pathTrackingPrice dep c u p r pairs
  have hz : z ∈ Set.Icc (0 : ℝ) limit := pathTrackingPrice_bounds dep c u p r hu pairs
  have hs := (mul_pos (Real.exp_pos (-maxClockLogRate)) dep.rate_pos).le
  have hN : (lateFrames dep la T threshold : ℝ) ≤ slow * T := by
    refine (Nat.cast_le.mpr (Nat.floor_mono (R := ℝ)
      (a := slow * (T-threshold) - (la.val + (B : ℝ))) ?_)).trans
        (Nat.floor_le (mul_nonneg hs ht.le))
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) hs)
  have h0 : p ∈ event 0 := forwardDelay_nonneg dep p (dep.host r)
  rw [latePay, lateFactor, Set.indicator_of_mem h0, Pi.one_apply, one_mul]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hz.1)
      ((mul_le_mul_of_nonneg_right hz.2 (show 0 ≤ slow - deficit by linarith only [hs,hcount])).trans
        (pay_ceiling dep c u hu))
    have hspan := (div_le_iff₀ ht).mpr hN
    have hcnt := div_le_div_of_nonneg_right (lowCount_le dep la c u p r T 0) ht.le
    rw [show (lateFrames dep la T threshold : ℝ) / (2*T) =
      (lateFrames dep la T threshold : ℝ) / T / 2 by rw [div_div, mul_comm T]]
    linarith only [hspan,hcnt]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (speaker_capped dep la c u p r ht hu hz
    (low_sum dep la c u p r hu hd pairs T))
  have hN' : slow * (T-threshold) - (la.val + (B : ℝ)) <
      (lateFrames dep la T threshold : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [lateBoundary]
  have hl : 0 ≤ lateStart dep p := sum_nonneg fun _ _ => le_max_left ..
  have hv := sub_pos.mpr hu
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right hz.2 (by positivity)) _).trans ?_
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ ht.ne', sub_mul,
    show (lateFrames dep la T threshold : ℝ) / (2*T) * T =
      (lateFrames dep la T threshold : ℝ) / 2 by field_simp]
  unfold z at *
  linarith only [mul_le_mul_of_nonneg_left hN'.le hz.1]

private theorem layer_mass_le {d : ℝ} (hd : 0 < d) (ht : d ≤ threshold) (pairs : ℕ) :
    (if dep.host r != dep.sender then trackingMassAt Real.pi threshold d pairs else 0) ≤
      unifiedMeasure.real (event d) := by
  split
  next h =>
    have hr : dep.sender ≠ dep.host r := Ne.symm (of_decide_eq_true
      (show decide (dep.host r ≠ dep.sender) = true by simpa using h))
    change max (longRttMass Real.pi (threshold + threshold) pairs)
        (longRttMass Real.pi (d + d) pairs) / (1+1) ≤ _
    rw [one_add_one_eq_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine max_le ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ?_)
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (forwardMass_le dep hr hd pairs))
    exact (forwardMass_le dep hr (hd.trans_le ht) pairs).trans
      (measureReal_mono fun _ hω => ht.trans hω)
  exact measureReal_nonneg

private theorem lateFactor_mean {d : ℝ} (hd : 0 < d) (htop : d ≤ threshold)
    (hcount : 0 ≤ slow/2 - deficit) (pairs : ℕ) {T : ℝ} (ht : 0 < T) :
    Integrable (fun ω => lateFactor dep la c u ω r T d) unifiedMeasure ∧
      (slow/2 - deficit) * (if dep.host r != dep.sender then
        trackingMassAt Real.pi threshold d pairs else 0) ≤
        ∫ ω, lateFactor dep la c u ω r T d ∂unifiedMeasure := by
  let N := lateFrames dep la T threshold
  have hm := measurableSet_longForward dep (dep.host r) d
  have he : Integrable ((event d).indicator (1 : UnifiedSpace H R → ℝ)) unifiedMeasure :=
    (integrable_const (1 : ℝ)).indicator hm
  let term (n : ℕ) := (low d n).indicator (1 : UnifiedSpace H R → ℝ)
  have hi (n) (_ : n ∈ range N) : Integrable (term n) unifiedMeasure :=
    (integrable_const (1 : ℝ)).indicator (longLow_law dep (dep.host r) d n).1
  have hc : Integrable (fun ω => lowCount dep la c u ω r T d) unifiedMeasure :=
    integrable_finsetSum _ hi
  have hsum : (∫ ω, lowCount dep la c u ω r T d ∂unifiedMeasure) =
      (N : ℝ) * (unifiedMeasure.real (event d) / 2) := by
    have ht' (n : ℕ) : (∫ ω, term n ω ∂unifiedMeasure) =
        unifiedMeasure.real (event d) / 2 := by
      unfold term
      rw [integral_indicator_one
        (longLow_law dep (dep.host r) d n).1, (longLow_law dep (dep.host r) d n).2]
    change (∫ ω, ∑ n ∈ range N, term n ω ∂unifiedMeasure) = _
    rw [integral_finsetSum _ hi]
    simp only [ht', sum_const, card_range, nsmul_eq_mul]
  refine ⟨(hc.div_const T).add (he.mul_const _), ?_⟩
  unfold lateFactor
  rw [integral_add (hc.div_const T) (he.mul_const _), integral_div,
    hsum, integral_mul_const, integral_indicator_one hm]
  refine (mul_le_mul_of_nonneg_left (layer_mass_le dep c u r hd htop pairs) hcount).trans_eq ?_
  unfold N
  field_simp
  ring

def lateTrackingLower (pairs : ℕ) : ℝ :=
  speakerMean fun j => lateTrackingRate dep.rate u C Real.pi pairs (dep.host j != dep.sender)

omit [DecidableEq H] [TimingSupport pop] in
private theorem lateTrackingRate_eq (pairs : ℕ) (remote : Bool) :
    lateTrackingRate dep.rate u C Real.pi pairs remote =
      if 0 < threshold then trackingIncrement c u pairs * ∑ j ∈ range (pairs+1),
        max 0 (slow/2 - deficit) *
          (if remote then trackingMassAt Real.pi threshold (cut pairs j) pairs else 0)
      else 0 := by
  let f j := trackingMassAt Real.pi threshold (cut pairs j) pairs
  have he : trackingMass dep.rate u C Real.pi pairs =
      if 0 < threshold then (∑ j ∈ range (pairs+1), f j) / ↑(pairs+1) else 0 := by
    have heq (n : ℕ) : (List.range n).foldl (fun x j => x + f j) 0 = ∑ j ∈ range n, f j := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; rfl
    unfold trackingMass
    simp only [show ∀ x : ℝ, (AlgScalar.lt s0 x = true) ↔ 0 < x from
      fun _ => ⟨of_decide_eq_true,decide_eq_true⟩]
    rw [← heq]
    rfl
  change (if remote then max 0 (Real.exp (-maxClockLogRateK) * dep.rate / (1+1) - deficit) *
    limit * trackingMass dep.rate u C Real.pi pairs else 0) = _
  rw [maxClockLogRateK_eq, one_add_one_eq_two, he]
  by_cases hr : remote = true
  · simp only [ite_eq_left hr]
    split
    · rw [← mul_sum]
      unfold trackingIncrement f
      ring
    rw [mul_zero]
  simp only [ite_eq_right hr, mul_zero, sum_const_zero, ite_self]

private theorem latePay_mean (hu : u < 1) (hd : 0 < threshold) (hcount : 0 ≤ slow/2 - deficit)
    (pairs : ℕ) {T : ℝ} (ht : 0 < T) :
    Integrable (fun ω => latePay dep la c u ω r T pairs) unifiedMeasure ∧
      lateTrackingRate dep.rate u C Real.pi pairs (dep.host r != dep.sender) ≤
        ∫ ω, latePay dep la c u ω r T pairs ∂unifiedMeasure := by
  let f (j : ℕ) (ω : UnifiedSpace H R) := lateFactor dep la c u ω r T (cut pairs j)
  have hi (j) (hj : j ∈ range (pairs+1)) : Integrable (f j) unifiedMeasure := by
    have hj' := cut_bounds dep c u hu hd hj
    exact (lateFactor_mean dep la c u r hj'.1 hj'.2 hcount pairs ht).1
  simp_rw [latePay_eq]
  refine ⟨(integrable_finsetSum _ hi).const_mul _, ?_⟩
  rw [lateTrackingRate_eq, ite_eq_left hd, max_eq_right hcount, integral_const_mul]
  change _ ≤ trackingIncrement c u pairs * ∫ ω, ∑ j ∈ range (pairs+1), f j ω ∂unifiedMeasure
  rw [integral_finsetSum _ hi]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (increment_nn c u hu pairs)
  intro j hj
  have hj' := cut_bounds dep c u hu hd hj
  exact (lateFactor_mean dep la c u r hj'.1 hj'.2 hcount pairs ht).2

/-- The target need not change within the scoring window. The mean
above integrates each target at its actual capture before taking limits. -/
theorem lateTrackingLower_le_arrivalLimit (hR : 0 < R) (hu : u < 1) (pairs : ℕ) :
    ENNReal.ofReal (lateTrackingLower dep c u pairs) ≤ Arrival.arrivalLimit dep la c u := by
  by_cases h : 0 < threshold ∧ 0 ≤ slow/2 - deficit
  · have hl : Integrable (fun ω => lateBoundary dep la c u ω threshold) unifiedMeasure := by
      have := lateStart_integrable dep
      unfold lateBoundary
      fun_prop
    unfold lateTrackingLower
    refine le_trans ?_ (sustained_le_arrivalLimit dep la c u)
    exact arrival_of_payments dep la c u hR _ (fun T j ω => latePay dep la c u ω j T pairs)
      _ hl (fun ω => lateBoundary_nn dep la c u ω hu h.1.le)
      (fun _ hT j ω => latePay_bounds dep la c u ω j hu h.1 h.2 pairs hT)
      (Eventually.of_forall fun _ hT j => latePay_mean dep la c u j hu h.1 h.2 pairs hT)
  have hz (remote : Bool) : lateTrackingRate dep.rate u C Real.pi pairs remote = 0 := by
    rw [lateTrackingRate_eq]
    split
    next k =>
      simp only [max_eq_left (le_of_not_ge (fun hc => h ⟨k,hc⟩)), zero_mul, sum_const_zero, mul_zero]
    rfl
  unfold lateTrackingLower speakerMean
  rw [foldl_sum_finRange]
  simp only [hz, sum_const_zero]
  change ENNReal.ofReal (0 / (R : ℝ)) ≤ _
  rw [zero_div, ENNReal.ofReal_zero]
  exact zero_le

theorem lateTrackingLower_le_rootLimit (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    (pairs : ℕ) :
    ENNReal.ofReal (lateTrackingLower dep c u pairs) ≤ rootLimit dep la c u L :=
  (lateTrackingLower_le_arrivalLimit dep la c u hR hu' pairs).trans
    (arrivalLimit_le_rootLimit dep la c u L hu hu')

end LateTracking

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

local notation "V" => dep.rate * Real.exp maxClockLogRate

theorem twice_silence_le_clockCharge :
    2 * (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ ENNReal.ofReal ((c.missed : ℝ) * V + c.missed * V) := by
  have h := unified_silence_avgExpectedCost_le dep la c
  rw [mul_assoc] at h
  have hn := mul_nonneg c.missed.coe_nonneg (mul_pos dep.rate_pos (Real.exp_pos maxClockLogRate)).le
  rw [two_mul, ENNReal.ofReal_add hn hn]
  exact add_le_add h h

/-- The replay threshold allows both a mute and a source skip on every tick. -/
theorem twice_silence_le_coarseRate (x : ℝ) :
    2 * (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) := by
  rw [coarseRate_eq]
  refine (twice_silence_le_clockCharge dep la c).trans (le_add_right ?_)
  exact (ENNReal.ofReal_le_ofReal
    (twice_missed_le_comparisonThreshold dep la c (kn := kn) x)).trans (le_max_right ..)

theorem silence_le_coarseRate (x : ℝ) :
    (CodedSolution.silence : CodedSolution H R Unit).avgExpectedCost unifiedMeasure
      (unifiedWorld dep) la c ≤ ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) := by
  have h := twice_silence_le_coarseRate dep la c (kn := kn) x
  rw [two_mul] at h
  exact (le_add_right le_rfl).trans h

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

/-- Any admissible allocation can be used as a numerical witness.
The sender and the receiver never see this choice. -/
def deviceFloor (z : ℝ) (pairs : ℕ) : ℝ≥0∞ :=
  ⨆ (e : Fin R → ℝ) (a : Fin R → ℝ) (_ : LeadAllocation dep e a),
    ENNReal.ofReal (leadLower dep la c u z e a pairs)

omit [TimingSupport pop] [Fintype H] in
theorem leadLower_le_deviceFloor (z : ℝ) {e a : Fin R → ℝ}
    (ha : LeadAllocation dep e a) (pairs : ℕ) :
    ENNReal.ofReal (leadLower dep la c u z e a pairs) ≤ deviceFloor dep la c u z pairs :=
  le_iSup_of_le e (le_iSup_of_le a (le_iSup_of_le ha le_rfl))

omit [Fintype H] in
theorem deviceFloor_le_liminf_root (L : ℝ≥0) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u C)) (pairs : ℕ) :
    deviceFloor dep la c u z pairs ≤ liminf (root dep la c u L) atTop := by
  refine le_trans (b := sustainedArrival dep la c u)
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun he =>
      leadLower_le_sustained dep la c u hR hu' hz he pairs) ?_
  rw [← liminf_nat_add _ 1]
  refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
  simpa only [Nat.cast_add,Nat.cast_one] using arrival_le_root dep la c u L (k+1) hu hu'

/-- Charge the *same* horizon's initial decision, all sender
and intervening receiver losses and the clipping tail. The lower
charge is sustained, so it survives even on a subsequence realizing
the largest accumulated loss. -/
theorem deviceFloor_add_allLosses_le (L : ℝ≥0) (hR : 0 < R)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound C)) (pairs : ℕ) :
    deviceFloor dep la c kn.speedBound z pairs +
      limsup (fun n => allLosses dep la c L n hk (senderLoss dep la c L n hk)) atTop ≤
        (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  rw [avg_eq dep la c kn.speedBound L
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)]
  refine le_trans (add_le_add (deviceFloor_le_liminf_root dep la c _ L hR
    hk.speedBound_nonneg hk.speedBound_lt_one hz pairs) le_rfl) ?_
  rw [liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun k => ?_
  rw [← limsup_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [allLosses_balance dep la c L n hk]
  exact add_le_add (iInf₂_le n hn) le_rfl


/-- Receiver, handover, transit, device lead and tracking can charge the same frame. -/
def comparisonLower (a z v w : ℝ) (tilt : Fin R → ℝ → ℝ) (pairs : ℕ) : ℝ≥0∞ :=
  let rx := (R : ℝ≥0∞)⁻¹ * ∑ j : Fin R, (c.missed : ℝ≥0∞) *
    ENNReal.ofReal (receiverRate dep.rate (dep.speakerLead j)
      (dep.devBlockSize (some (dep.device j))) (tilt j))
  let handover := ENNReal.ofReal (captureRate dep.rate u C B la.val a)
  let joint := ENNReal.ofReal (captureTargetRate dep.rate u C B la.val z v w)
  let remote := ENNReal.ofReal (transitLower dep la c u a pairs)
  let late := ENNReal.ofReal (lateTrackingLower dep c u pairs)
  max (deviceFloor dep la c u a pairs) (max rx (max (max handover remote) (max joint late)))

omit [Fintype H] in
theorem comparisonLower_le {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c u M τ) (hR : 0 < R) (hu : 0 ≤ u) (hu' : u < 1)
    {a z v w : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (captureCap u C))
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap u C) (tilt : Fin R → ℝ → ℝ) (pairs : ℕ) :
    comparisonLower dep la c u a z v w tilt pairs ≤
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c := by
  refine le_trans ?_ (rootLimit_le_leastExpectedCost dep la c u 0 hτ)
  refine max_le (iSup_le fun _ => iSup_le fun _ => iSup_le fun he =>
    leadLower_le_rootLimit dep la c u _ hR hu hu' ha he pairs) ?_
  exact max_le (receiverRate_le_rootLimit dep la c _ _ tilt) (max_le
    (max_le (captureRate_le_rootLimit dep la c _ _ hR hu hu' ha)
      (transitLower_le_rootLimit dep la c _ _ hR hu hu' ha pairs))
    (max_le (captureTargetRate_le_rootLimit dep la c _ _ hR hu hu' hv hw hs hz hm)
      (lateTrackingLower_le_rootLimit dep la c _ _ hR hu hu' pairs)))

include hk in
/-- The lower charges can overlap. This is a coarse finiteness
bound on the additive gap, with every physical and algorithm input
left symbolic. No assumptions are made on delivery or muted samples. -/
theorem controller_excess_le_coarseRate {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hR : 0 < R)
    {x a z v w : ℝ} (hx : 0 < x) (ha : a ∈ Set.Icc (0 : ℝ) (captureCap kn.speedBound C))
    (hv : 0 ≤ v) (hw : 0 < w) (hs : slope v ≤ c.latency) (hz : 0 ≤ z)
    (hm : z + credit v * targetCut w ≤ captureCap kn.speedBound C)
    (tilt : Fin R → ℝ → ℝ) (pairs : ℕ) :
    (S).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      ENNReal.ofReal (coarseRate dep.rate kn.speedBound D C x) -
        comparisonLower dep la c kn.speedBound a z v w tilt pairs :=
  tsub_le_tsub (controller_le_coarseRate dep la c hk hx)
    (comparisonLower_le dep la c _ hτ hR hk.speedBound_nonneg hk.speedBound_lt_one
      ha hv hw hs hz hm tilt pairs)

end Bellman
end Unisono.Solutions.Tight
