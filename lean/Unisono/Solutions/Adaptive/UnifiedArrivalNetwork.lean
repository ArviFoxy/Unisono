/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
import Unisono.Solutions.Adaptive.UnifiedTightSyncProb

/-!
# Earliest possible network observation

Follow an arbitrary successful packet, allowing its send time and
ordinal to depend on the entire world. Work entering an outage while
a packet is blocked can extend the loss interval. Ordinary FIFO
work arriving later remains behind the packet.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Arrival
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.GenerativeWorld (Tame backlog handledAt handledAt_mono)
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

variable {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)

private theorem clearLoss_le {step : ℝ → ℝ} {y : ℝ} (h : ∀ x ≤ y, step x ≤ y)
    (n : ℕ) {t : ℝ} (ht : t ≤ y) : clearLoss step n t ≤ y := by
  induction n generalizing t with
  | zero => exact h t ht
  | succ n ih =>
    rw [clearLoss]
    dsimp only
    split
    · exact ih (h t ht)
    · exact h t ht

private theorem cleared {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {x y : Time} (h : x ≤ y) (hc : ¬ 0 < backlog X y) : backlog X x ≤ y - x :=
  le_sub_iff_add_le'.mpr ((handledAt_mono ht hm h).trans (add_le_of_nonpos_right (le_of_not_gt hc)))

/-- A successful send must avoid the intersection of the loss interval
with the union of the two storms. No independence of queues is used. -/
private theorem stormRelease_le (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H)
    {s : Time} {q : ℕ} {x : ℝ} (h : x ≤ leaves θ ω i s)
    (hs : ¬ lost θ ω dep i j s q) :
    stormRelease (backlog (stormLoss θ ω i j)) (backlog (mediumStorm θ ω i))
      (backlog (channelStorm θ ω)) (baseSplit θ ω i dep.sender * baseRtt θ i dep.sender)
      x ≤ leaves θ ω i s := by
  let off := baseSplit θ ω i dep.sender * baseRtt θ i dep.sender
  let y := leaves θ ω i s
  change x + min (backlog (stormLoss θ ω i j) x)
    (max (backlog (mediumStorm θ ω i) x) (backlog (channelStorm θ ω) (x + off))) ≤ y
  apply le_sub_iff_add_le'.mp
  by_cases hl : 0 < backlog (stormLoss θ ω i j) y
  · have hc : ¬ (0 < backlog (mediumStorm θ ω i) y ∨ 0 < backlog (channelStorm θ ω) (y + off)) :=
      fun hb => hs (Or.inr (Or.inr (Or.inr ⟨hb,hl⟩)))
    refine min_le_of_right_le (max_le ?_ ?_)
    · exact cleared (switchedCox_tame ..) (switchedCox_monotone ..) h (fun hm => hc (.inl hm))
    · rw [← add_sub_add_right_eq_sub y x off]
      exact cleared (switchedCox_tame ..) (switchedCox_monotone ..)
        (add_le_add_left h off) (fun hm => hc (.inr hm))
  · exact min_le_of_left_le (cleared (switchedCox_tame ..) (switchedCox_monotone ..) h hl)

/-- Phase wrap increases the release time. Between wraps the slope
is one minus the power-save amplitude. -/
private theorem beacon_mono {a T x y : ℝ} (phase : ℝ) (hT : 0 < T)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (h : x ≤ y) :
    x + a*T*(1 - Int.fract (x/T + phase)) ≤ y + a*T*(1 - Int.fract (y/T + phase)) := by
  have hf : (⌊x/T + phase⌋ : ℝ) ≤ (⌊y/T + phase⌋ : ℝ) :=
    Int.cast_le.mpr (Int.floor_le_floor (add_le_add_left (div_le_div_of_nonneg_right h hT.le) phase))
  have hd : Int.fract (y/T + phase) - Int.fract (x/T + phase) ≤ (y-x)/T := by
    rw [sub_div, Int.fract, Int.fract]
    linarith only [hf]
  have ht := mul_le_mul_of_nonneg_left hd (mul_nonneg ha hT.le)
  rw [mul_assoc a T ((y-x)/T), mul_div_cancel₀ _ hT.ne'] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr h)]

omit [DecidableEq H] in
/-- A later packet can beat the predicted beacon time only if its
link has changed regime by then. The switch index never decreases. -/
theorem beaconRelease_le (i j : H) {x y : Time} (h : x ≤ y) :
    let θ := extractHyper p.1
    let ω := extractDyn p.2
    beaconRelease (linkRegime θ i j) (beaconWait θ ω i j) x ≤ y + beaconWait θ ω i j y := by
  intro θ ω
  have hy := le_add_of_nonneg_right (a := y) (beaconWait_nonneg θ ω i j y)
  unfold beaconRelease
  dsimp only
  split
  next he =>
    by_cases hz : x + beaconWait θ ω i j x ≤ y
    · exact hz.trans hy
    have hm : Monotone (linkRegime θ i j) :=
      regimeIdx_mono ((extractRegular p.1 p.2).swLink_mono i j) (logNorm_pos _ _ _).le
    have heq : linkRegime θ i j y = linkRegime θ i j x :=
      le_antisymm ((hm (le_of_not_ge hz)).trans_eq he.symm) (hm h)
    change x + beaconWait θ ω i j x ≤ _
    unfold beaconWait
    rw [heq]
    refine beacon_mono _ (logNorm_pos _ _ _) ?_ ?_ h
    · exact mul_nonneg (by norm_num) (sigmoid_pos _).le
    · exact (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 9/10)
        (sigmoid_lt_one _).le).trans (by norm_num)
  next => exact h.trans hy

private theorem outageClear_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {x y : Time} (h : x ≤ y) (hc : ¬ 0 < backlog X y) (n : ℕ) :
    clearLoss (fun t => t + backlog X t) n x ≤ y := by
  exact clearLoss_le (fun _ ha => le_sub_iff_add_le'.mp (cleared ht hm ha hc)) n h

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.StreamingWorld (backlog_nonneg)

/-- When the actual sampling time is earlier than the candidate, equality
of the two monotone counters at its endpoints fixes the intervening mark. -/
private theorem extend_le (d : DelayMark ℝ) (hm : Monotone d.regime) (hi : Monotone d.index)
    {x t y b v : ℝ} (hx : x ≤ t) (ht : t ≤ b) (hy : y ≤ b)
    (hv : 0 ≤ v) (hd : d.minimum t ≤ v) : d.extend x y ≤ b + v := by
  let z := y + d.minimum x
  have hb := le_add_of_nonneg_right (a := b) hv
  unfold DelayMark.extend
  dsimp only
  split
  next he =>
    by_cases hz : z ≤ b
    · exact hz.trans hb
    have ht' := ht.trans (not_le.mp hz).le
    have hr : d.regime t = d.regime x := le_antisymm ((hm ht').trans_eq he.1.symm) (hm hx)
    have hk : d.index t = d.index x := le_antisymm ((hi ht').trans_eq he.2.symm) (hi hx)
    unfold DelayMark.minimum at hd
    rw [hr,hk] at hd
    exact add_le_add hy hd
  · exact hy.trans hb

private theorem minimum_le (a v l z : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    a * Real.exp (-v) * max 0 l ≤ a * Real.exp (v * Real.tanh z) * max 0 l := by
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_lt_tanh z).le hv
  rw [mul_neg_one] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) ha)
    (le_max_left ..)

private theorem index_mono {sw count : Time → ℝ} {lam : ℝ} {rate : ℤ → ℝ}
    (hs : Monotone sw) (hl : 0 ≤ lam) (hr : ∀ k, 0 ≤ rate k) (hc : Monotone count) :
    Monotone fun t => ⌊count (cumIntensity sw lam rate t)⌋ :=
  fun _ _ h => Int.floor_le_floor (hc (cumIntensity_mono hs hl hr h))

def txMark (θ : HyperPaths H R) (ω : DynPaths H R) (i : H) : DelayMark ℝ where
  regime := hostRegime θ i
  index t := ⌊ω (.txJitCount i) (cumIntensity (θ (.swHostCells i)) (hostSwRate θ i) (txJitRate θ i) t)⌋
  scale k := txJitScaleK (xiNet θ i) (θ (.hostRegimeParam i 11 k))
  volatility k := jitVolK (θ (.hostRegimeParam i 12 k))
  value k := ω (.txJitExp i k)

def rxMark (θ : HyperPaths H R) (ω : DynPaths H R) (j : H) : DelayMark ℝ where
  regime := hostRegime θ j
  index t := ⌊ω (.rxJitCount j) (cumIntensity (θ (.swHostCells j)) (hostSwRate θ j) (rxJitRate θ j) t)⌋
  scale k := txJitScaleK (xiNet θ j) (θ (.hostRegimeParam j 14 k))
  volatility k := jitVolK (θ (.hostRegimeParam j 15 k))
  value k := ω (.rxJitExp j k)

def routeMark (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : DelayMark ℝ where
  regime := linkRegime θ i j
  index t := ⌊ω (.routeJumpCount i j) (cumIntensity (θ (.swLinkCells i j)) (linkSwRate θ i j)
    (routeJumpRate θ i j) t)⌋
  scale k := dynBaseJmpScaleK (xiPairNet θ i j) (θ (.linkRegimeParam i j 18 k))
  volatility _ := 0
  value k := ω (.routeJumpExp i j k)

def linkMark (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : DelayMark ℝ where
  regime := linkRegime θ i j
  index t := ⌊ω (.ownJitCount i j) (cumIntensity (θ (.swLinkCells i j)) (linkSwRate θ i j)
    (ownJitRate θ i j) t)⌋
  scale k := ownJitScaleK (xiPairNet θ i j) (θ (.linkRegimeParam i j 20 k))
  volatility k := jitVolK (θ (.linkRegimeParam i j 21 k))
  value k := ω (.ownJitExp i j k)

def pathDelays (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) : PathDelays ℝ :=
  ⟨txMark θ ω i, routeMark θ ω i j, linkMark θ ω i j, rxMark θ ω j⟩

private theorem frac_eq (n : ℤ) (d : ℕ) : (sQ n d : ℝ) = (n : ℝ) / (d : ℝ) := rfl

private theorem vol_eq (x : ℝ) : jitVolK x = sigmoid (-1 / 2 + 1 / 2 * x) := by
  unfold jitVolK
  rw [sigmoidK_eq]
  simp only [frac_eq, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  rfl

private theorem host_scale (x y : ℝ) :
    txJitScaleK x y = logNorm (Real.log (8 / 100000) + 8 / 5 * x) (7 / 20) y := by
  unfold txJitScaleK
  simp only [frac_eq, Int.cast_ofNat, Nat.cast_ofNat]
  rfl

private theorem link_scale (x y : ℝ) :
    ownJitScaleK x y = logNorm (Real.log (1 / 10000) + 8 / 5 * x) (7 / 20) y := by
  unfold ownJitScaleK
  simp only [frac_eq, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat]
  rfl

private theorem route_scale (x y : ℝ) :
    dynBaseJmpScaleK x y = logNorm (Real.log (4 / 100000) + 8 / 5 * x) (7 / 20) y := by
  unfold dynBaseJmpScaleK
  simp only [frac_eq, Int.cast_ofNat, Nat.cast_ofNat]
  rfl

private theorem route_min (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (t u : ℝ) :
    (routeMark θ ω i j).minimum t ≤ dynBaseDelay θ ω i j t u := by
  have h : sExp (sNeg (0 : ℝ)) = 1 := by
    change Real.exp (-(0 : ℝ)) = 1
    rw [neg_zero, Real.exp_zero]
  simp only [DelayMark.minimum,routeMark,route_scale,h,dynBaseDelay]
  have h1 : ∀ a : ℝ, sMul a 1 = a := fun a => mul_one a
  rw [h1]
  refine le_add_of_nonneg_left (add_nonneg ?_ ?_)
  · exact mul_nonneg (logNorm_pos _ _ _).le (unitMod_pos _).le
  · exact mul_nonneg (logNorm_pos _ _ _).le (unitMod_pos _).le

omit [DecidableEq H] in
private theorem tx_min (θ : HyperPaths H R) (ω : DynPaths H R) (i : H) (t : ℝ) :
    (txMark θ ω i).minimum t ≤ txJitter θ ω i t := by
  simp only [DelayMark.minimum,txMark,host_scale,vol_eq,txJitter]
  exact minimum_le _ _ _ _ (logNorm_pos _ _ _).le (sigmoid_pos _).le

omit [DecidableEq H] in
private theorem rx_min (θ : HyperPaths H R) (ω : DynPaths H R) (j : H) (t : ℝ) :
    (rxMark θ ω j).minimum t ≤ rxJitter θ ω j t := by
  simp only [DelayMark.minimum,rxMark,host_scale,vol_eq,rxJitter]
  exact minimum_le _ _ _ _ (logNorm_pos _ _ _).le (sigmoid_pos _).le

omit [DecidableEq H] in
private theorem link_min (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) (t : ℝ) :
    (linkMark θ ω i j).minimum t ≤ ownJitter θ ω i j t := by
  simp only [DelayMark.minimum,linkMark,link_scale,vol_eq,ownJitter]
  exact minimum_le _ _ _ _ (logNorm_pos _ _ _).le (sigmoid_pos _).le

/-- A second of waiting may reduce both residual backlogs by one
second. Splitting that second between the queues avoids counting
overlapping waiting time twice. -/
private theorem offer_le {a b x y w : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ w) :
    a*x + min b (1-a)*y ≤ w + a * max 0 (x-w) + b * max 0 (y-w) := by
  let v := min b (1-a)
  have hv : 0 ≤ v := le_min hb.1 (sub_nonneg.mpr ha.2)
  have hs : v ≤ 1-a := min_le_right ..
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (x-w)) ha.1
  have h₂ := (mul_le_mul_of_nonneg_left (le_max_right 0 (y-w)) hv).trans
    (mul_le_mul_of_nonneg_right (show v ≤ b from min_le_left ..) (le_max_left ..))
  change a*x + v*y ≤ _
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hs hw]

/-- Exact overlap discount for residuals x and y. At rates whose sum
exceeds one, the common duration is only worth one unit per second. -/
theorem stormAllowance_eq {a b x y : ℝ} :
    stormAllowance a b x y = a*x + b*y - max 0 (a+b-1) * min x y := by
  change max (a*x + min b (1-a)*y) (b*y + min a (1-b)*x) = _
  rcases le_total (a+b) 1 with h|h
  · rw [max_eq_left (by linarith only [h] : a+b-1 ≤ 0),
      min_eq_left (by linarith only [h] : b ≤ 1-a),
      min_eq_left (by linarith only [h] : a ≤ 1-b), add_comm (b*y), max_self, zero_mul, sub_zero]
  have hp : 0 ≤ a+b-1 := by linarith only [h]
  rw [max_eq_right hp, min_eq_right (by linarith only [h] : 1-a ≤ b),
    min_eq_right (by linarith only [h] : 1-b ≤ a)]
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy, max_eq_right (by
      linarith only [mul_le_mul_of_nonneg_left hxy hp] : a*x + (1-a)*y ≤ b*y + (1-b)*x)]
    ring
  · rw [min_eq_right hxy, max_eq_left (by
      linarith only [mul_le_mul_of_nonneg_left hxy hp] : b*y + (1-b)*x ≤ a*x + (1-a)*y)]
    ring

/-- Given only the two residual workloads and their guaranteed
couplings, the sender may wait and let both queues drain. The exact
minimum waits zero or until the shorter workload clears. This concerns
only the storm contribution before adding jitter and propagation. -/
theorem stormAllowance_isLeast {a b x y : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsLeast ((fun w => w + a * max 0 (x-w) + b * max 0 (y-w)) '' Set.Ici (0 : ℝ))
      (stormAllowance a b x y) := by
  constructor
  · rw [stormAllowance_eq]
    rcases le_total (a+b) 1 with h|h
    · refine ⟨0, le_rfl, ?_⟩
      dsimp only
      rw [sub_zero, sub_zero, max_eq_right hx, max_eq_right hy,
        max_eq_left (sub_nonpos.mpr h), zero_mul, sub_zero, zero_add]
    · refine ⟨min x y, le_min hx hy, ?_⟩
      dsimp only
      rw [max_eq_right (sub_nonneg.mpr (min_le_left x y)),
        max_eq_right (sub_nonneg.mpr (min_le_right x y)), max_eq_right (sub_nonneg.mpr h)]
      ring
  · rintro _ ⟨w,hw,rfl⟩
    dsimp only
    exact max_le (offer_le ha hb hw) (by rw [add_right_comm]; exact offer_le hb ha hw)

/-- A lower bound on the storm at the earlier departure remains
usable until the corresponding work could have drained. The regime
only has to persist if the actual transmission precedes that time. -/
private theorem share_covers (regime : ℝ → ℤ) (coeff : ℝ → ℝ)
    {t actual finish w z rate work : ℝ}
    (hm : Monotone regime) (ht : t ≤ actual) (ha : actual ≤ z)
    (hf : finish ≤ z + work) (hc : 0 ≤ coeff t) (hn : 0 ≤ rate) (hx : 0 ≤ work)
    (hg : regime t = regime actual → coeff t * Real.exp (-1/5) ≤ rate) :
    let a := stormShare regime coeff t finish w
    a ∈ Set.Icc (0 : ℝ) 1 ∧
      a * max 0 (max 0 (finish-w) - (z-w)) ≤ rate*work := by
  intro a
  have eq : a = if w < finish ∧ regime t = regime finish then
      min 1 (coeff t * Real.exp (-1/5)) else 0 := by
    have he : (sExp (sQ (-1) 5) : ℝ) = Real.exp (-1/5) := by
      rw [frac_eq]
      change Real.exp _ = _
      norm_num
    unfold a stormShare
    rw [he]
    change (if (decide (w < finish) && decide (regime t = regime finish)) = true then
      min 1 (coeff t * Real.exp (-1/5)) else 0) = _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [eq]
  have hp := mul_nonneg hn hx
  split
  next hr =>
    refine ⟨⟨le_min zero_le_one (mul_nonneg hc (Real.exp_pos _).le), min_le_left ..⟩, ?_⟩
    rw [max_eq_right (sub_nonneg.mpr hr.1.le), sub_sub_sub_cancel_right]
    by_cases hz : finish ≤ z
    · rw [max_eq_left (sub_nonpos.mpr hz), mul_zero]
      exact hp
    have happ : regime t = regime actual :=
      le_antisymm (hm ht) ((hm (ha.trans (le_of_not_ge hz))).trans_eq hr.2.symm)
    exact mul_le_mul ((min_le_right ..).trans (hg happ))
      (max_le hx (sub_le_iff_le_add'.mpr hf)) (le_max_left ..) hn
  · rw [zero_mul]
    exact ⟨⟨le_rfl, zero_le_one⟩, hp⟩

/-- Residual storm work certified from the two sampling times on
the actual path, including the channel clock offset. -/
def stormWitness (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :=
  stormTransmit (backlog (mediumStorm θ ω i)) (backlog (channelStorm θ ω))
    (baseSplit θ ω i dep.sender * baseRtt θ i dep.sender)
    (hostRegime θ i) (linkRegime θ i j)
    (fun t => stormCouplingK (xiNet θ i) (θ (.hostRegimeParam i 16 (hostRegime θ i t))) 0)
    (fun t => channelCouplingK (xiPairNet θ i j) (θ (.linkRegimeParam i j 24 (linkRegime θ i j t))) 0)

private theorem unmodulated (x p : ℝ) :
    stormCouplingK x p 0 = sigmoid (-5/2 + 5/2*x + 2/5*p) := by
  unfold stormCouplingK
  rw [sigmoidK_eq]
  simp only [frac_eq, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one]
  change sigmoid (-5/2 + 5/2*x + 2/5*p) * Real.exp (1/5 * Real.tanh 0) = _
  rw [Real.tanh_zero, mul_zero, Real.exp_zero, mul_one]

private theorem modulation_le (x y : ℝ) :
    sigmoid x * Real.exp (-1/5) ≤ sigmoid x * Real.exp (1/5 * Real.tanh y) := by
  apply mul_le_mul_of_nonneg_left _ (sigmoid_pos x).le
  exact Real.exp_le_exp.mpr (by linarith only [Real.neg_one_lt_tanh y])

private theorem stormWitness_le (i j : H) {l x w s : Time}
    (hl : l ≤ leaves (extractHyper p.1) (extractDyn p.2) i s)
    (hx : x ≤ released (extractHyper p.1) (extractDyn p.2) i j s)
    (hw : let θ := extractHyper p.1
          let ω := extractDyn p.2
          let h := handledAt (macHolPaused θ ω i j) (released θ ω i j s)
          w ≤ h + beaconWait θ ω i j h) :
    stormWitness dep (extractHyper p.1) (extractDyn p.2) i j l x w ≤
      stormTime (extractHyper p.1) (extractDyn p.2) dep i j s := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let reg := extractRegular p.1 p.2
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let off := baseSplit θ ω i dep.sender * baseRtt θ i dep.sender
  let ct := lv + off
  let h := handledAt (macHolPaused θ ω i j) rel
  let z := h + beaconWait θ ω i j h
  let m := mediumStorm θ ω i
  let c := channelStorm θ ω
  have ht : rel ≤ z :=
    (le_add_of_nonneg_right (backlog_nonneg (macHolPaused θ ω i j) rel)).trans
      (le_add_of_nonneg_right (beaconWait_nonneg ..))
  have hv := le_trans (show lv ≤ rel from le_add_of_nonneg_right
    (backlog_nonneg (linkPaused θ ω i j) lv)) ht
  have hm : l + backlog m l ≤ z + backlog m lv :=
    le_trans (handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hl)
      (add_le_add_left hv _)
  have hc : l + backlog c (l+off) ≤ z + backlog c ct := by
    have hh : l + off + backlog c (l+off) ≤ ct + backlog c ct :=
      handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) (add_le_add_left hl off)
    change l + off + backlog c (l+off) ≤ lv + off + backlog c ct at hh
    linarith only [hh, hv]
  have host := share_covers (hostRegime θ i)
    (fun t => stormCouplingK (xiNet θ i) (θ (.hostRegimeParam i 16 (hostRegime θ i t))) 0)
    (w := w) (rate := stormCouplingAt θ i lv)
    (regimeIdx_mono (reg.swHost_mono i) (logNorm_pos _ _ _).le) hl hv hm
    (by rw [unmodulated]; exact (sigmoid_pos _).le)
    (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
    (by intro he; rw [unmodulated, he]; exact modulation_le _ _)
  have channel_eq (ξ v : ℝ) : channelCouplingK ξ v 0 =
      sigmoid (-5/2 + 5/2*ξ + 2/5*v) := unmodulated _ _
  have link := share_covers (linkRegime θ i j)
    (fun t => channelCouplingK (xiPairNet θ i j) (θ (.linkRegimeParam i j 24 (linkRegime θ i j t))) 0)
    (w := w) (rate := channelCouplingAt θ i j rel ct)
    (regimeIdx_mono (reg.swLink_mono i j) (logNorm_pos _ _ _).le) hx ht hc
    (by rw [channel_eq]; exact (sigmoid_pos _).le)
    (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)
    (by intro he; rw [channel_eq, he]; exact modulation_le _ _)
  have hpay := (stormAllowance_isLeast host.1 link.1
    (le_max_left 0 (l + backlog m l - w))
    (le_max_left 0 (l + backlog c (l+off) - w))).2
    ⟨z-w, sub_nonneg.mpr hw, rfl⟩
  have hcost := hpay.trans (add_le_add (add_le_add le_rfl host.2) link.2)
  rw [← add_sub_right_comm, ← add_sub_right_comm] at hcost
  exact le_sub_iff_add_le'.mp hcost

private theorem reach_le (i j : H) {l x w s : Time} (q : ℕ)
    (hl : l ≤ leaves (extractHyper p.1) (extractDyn p.2) i s)
    (hx : x ≤ released (extractHyper p.1) (extractDyn p.2) i j s)
    (hw : w ≤ stormTime (extractHyper p.1) (extractDyn p.2) dep i j s) :
    let θ := extractHyper p.1
    let ω := extractDyn p.2
    (pathDelays θ ω i j).reach l x w (baseSplit θ ω i j * baseRtt θ i j)
      (txNicBase θ ω i) (rxNicBase θ ω j) ≤ reaches θ ω dep i j s q := by
  intro θ ω
  let reg := extractRegular p.1 p.2
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let ct := channelTime θ ω dep i s
  let h := handledAt (macHolPaused θ ω i j) rel
  let sent := stormTime θ ω dep i j s
  have hs : rel ≤ sent :=
    (le_add_of_nonneg_right (backlog_nonneg (macHolPaused θ ω i j) rel)).trans
      ((le_add_of_nonneg_right (beaconWait_nonneg ..)).trans (beacon_le_stormTime θ ω dep i j s))
  have hv : lv ≤ rel := le_add_of_nonneg_right (backlog_nonneg (linkPaused θ ω i j) lv)
  have ht := extend_le (txMark θ ω i)
    (regimeIdx_mono (reg.swHost_mono i) (logNorm_pos _ _ _).le)
    (index_mono (reg.swHost_mono i) (logNorm_pos _ _ _).le
      (fun _ => (logNorm_pos _ _ _).le) (reg.txJit_mono i))
    hl (hv.trans hs) hw (txJitter_nonneg θ ω i lv) (tx_min θ ω i lv)
  have htx := hs.trans (le_add_of_nonneg_right (txJitter_nonneg θ ω i lv))
  have hr := extend_le (routeMark θ ω i j)
    (regimeIdx_mono (reg.swLink_mono i j) (logNorm_pos _ _ _).le)
    (index_mono (reg.swLink_mono i j) (logNorm_pos _ _ _).le
      (fun _ => (logNorm_pos _ _ _).le) (reg.routeJmp_mono i j))
    hx htx ht (dynBaseDelay_nonneg θ ω i j rel ct) (route_min θ ω i j rel ct)
  have hj := extend_le (linkMark θ ω i j)
    (regimeIdx_mono (reg.swLink_mono i j) (logNorm_pos _ _ _).le)
    (index_mono (reg.swLink_mono i j) (logNorm_pos _ _ _).le
      (fun _ => (logNorm_pos _ _ _).le) (reg.ownJit_mono i j))
    hx (htx.trans (le_add_of_nonneg_right (dynBaseDelay_nonneg θ ω i j rel ct))) hr
    (ownJitter_nonneg θ ω i j rel) (link_min θ ω i j rel)
  have ha := (add_le_add_left (add_le_add_left hj _) _).trans
    (stormTime_add_jitter_le_arrival θ ω dep i j s q)
  let arr := arrivesAtRx θ ω dep i j s q
  have hfinal := extend_le (rxMark θ ω j)
    (regimeIdx_mono (reg.swHost_mono j) (logNorm_pos _ _ _).le)
    (index_mono (reg.swHost_mono j) (logNorm_pos _ _ _).le
      (fun _ => (logNorm_pos _ _ _).le) (reg.rxJit_mono j))
    ha le_rfl ha (rxJitter_nonneg θ ω j arr) (rx_min θ ω j arr)
  exact (add_le_add_left hfinal (rxNicBase θ ω j)).trans_eq (add_right_comm ..)

/-- One finite witness for a lower bound on remote delivery.
The same count limits the rechecks at each of the two loss gates. -/
def readyPass (t : Time) (n : ℕ) : Time :=
  let i := dep.sender
  let j := dep.host r
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  readyAfter (pathDelays θ ω i j) n (backlog (hostPaused θ ω i))
    (stormRelease (backlog (stormLoss θ ω i j)) (backlog (mediumStorm θ ω i))
      (backlog (channelStorm θ ω)) (baseSplit θ ω i dep.sender * baseRtt θ i dep.sender))
    (backlog (linkPaused θ ω i j)) (backlog (outage θ ω i j)) (backlog (macHolPaused θ ω i j))
    (beaconRelease (linkRegime θ i j) (beaconWait θ ω i j)) (backlog (hostPaused θ ω j))
    (stormWitness dep θ ω i j) (baseSplit θ ω i j * baseRtt θ i j) (txNicBase θ ω i) (rxNicBase θ ω j) t

/-- A finite cutoff keeps the supremum defined even on paths where
no future packet survives. Use the observation horizon for playback
and the end of the delay grid for a sender deadline. -/
def readyAt (t cutoff : Time) : Time :=
  if dep.host r = dep.sender then t else ⨆ n : ℕ, min cutoff (readyPass dep p r t n)

/-- The native evaluator keeps both the initial and the last pass.
A later pass can lose credit across a jitter or beacon redraw. -/
theorem readyPass_le (hr : dep.host r ≠ dep.sender) (t cutoff : Time) (n : ℕ) :
    min cutoff (max (readyPass dep p r t 0) (readyPass dep p r t n)) ≤
      readyAt dep p r t cutoff := by
  rw [readyAt,ite_eq_right hr,min_max_distrib_left]
  have hb : BddAbove (Set.range fun m => min cutoff (readyPass dep p r t m)) :=
    ⟨cutoff, by rintro _ ⟨m,rfl⟩; exact min_le_left ..⟩
  exact max_le (le_ciSup hb 0) (le_ciSup hb n)

/-- Applies to every packet ordinal, even if the sender can choose the
transmission time after seeing the entire sample path. -/
theorem ready_le {t s a : Time} {q : ℕ} (cutoff : Time) (hr : dep.host r ≠ dep.sender) (ht : t ≤ s)
    (hd : (unifiedWorld dep p).network.deliver dep.sender (dep.host r) s q = some a) :
    readyAt dep p r t cutoff ≤ a := by
  rw [readyAt, ite_eq_right hr]
  refine ciSup_le fun n => (min_le_right ..).trans ?_
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let i := dep.sender
  let j := dep.host r
  change delivery θ ω dep i j s q = some a at hd
  unfold delivery at hd
  split at hd
  · contradiction
  next hsurvive =>
    have hlv : leaves θ ω i t ≤ leaves θ ω i s := by
      unfold leaves hostPaused
      exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) ht
    let lv := clearLoss (stormRelease (backlog (stormLoss θ ω i j)) (backlog (mediumStorm θ ω i))
      (backlog (channelStorm θ ω)) (baseSplit θ ω i dep.sender * baseRtt θ i dep.sender))
      n (leaves θ ω i t)
    have hstorm : lv ≤ leaves θ ω i s :=
      clearLoss_le (fun _ h => stormRelease_le dep θ ω i j h hsurvive) n hlv
    let rel := handledAt (linkPaused θ ω i j) lv
    have hrel : rel ≤ released θ ω i j s := by
      unfold rel
      unfold released linkPaused
      exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hstorm
    let clear := clearLoss (fun x => x + backlog (outage θ ω i j) x) n rel
    have hclear : clear ≤ released θ ω i j s :=
      outageClear_le (switchedCox_tame ..) (switchedCox_monotone ..) hrel
        (fun hpos => hsurvive (Or.inl hpos)) n
    let tx := handledAt (macHolPaused θ ω i j) clear
    have hhol : tx ≤ handledAt (macHolPaused θ ω i j) (released θ ω i j s) := by
      unfold tx macHolPaused
      exact handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) hclear
    have hw := beaconRelease_le p i j hhol
    have hreach := reach_le dep p i j q hstorm hclear
      (le_trans hw (beacon_le_stormTime θ ω dep i j s))
    have hpaid := reach_le dep p i j q hstorm hclear
      (stormWitness_le dep p i j hstorm hclear hw)
    rw [← Option.some.inj hd]
    refine handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..) ?_
    dsimp only [readyPass, readyAfter, PathDelays.stormReach]
    split
    · exact max_le hreach hpaid
    · exact hreach

end Unisono.Solutions.Tight.Arrival
