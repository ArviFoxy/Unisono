-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.TransitMoments
public import Unisono.Solutions.Adaptive.UnifiedTightRisk
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Wire delay before a block deadline

Account for just one draw at each random clock. Release and kernel
arrival can depend on all earlier draws. The retry count and loss
indicator need no independence from each other.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Transit
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorld.PathSample Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.Unified Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R

section Backoff

/-- Each failure increments the previous backoff, it does not add a
second copy of the whole slot multiplier. -/
private def slots (p : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, u => slots p n u + if u < p^(n+1) then 2^(n-1) else 0

private theorem slots_meas (p : ℝ) (n : ℕ) : Measurable (slots p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

private theorem slots_nonneg (p : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ slots p n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [slots]
    exact add_nonneg ih (by split <;> positivity)

private theorem slots_full {p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ)
    (hu : u < p^(n+1)) : slots p (n+1) u = 2^n := by
  induction n with
  | zero => simp only [slots, ite_eq_left hu, zero_add, Nat.zero_sub]
  | succ n ih =>
    rw [slots, ite_eq_left hu, ih (hu.trans_le (pow_le_pow_of_le_one hp hp' (Nat.le_succ _))),
      Nat.add_sub_cancel, pow_succ (2:ℝ) n, mul_two]

private theorem slots_dominate {p v : ℝ} (hp : 0 ≤ p) (hv : p ≤ v) (hv' : v ≤ 1)
    (n : ℕ) (u : ℝ) : (macSteps p u n).2.2 ≤ slots v n u := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [macSteps_next]
    split
    · next hu =>
      exact (slots_full (hp.trans hv) hv' n
        (hu.trans_le (pow_le_pow_left₀ hp hv _))).symm.le
    rw [slots]
    exact ih.trans (le_add_of_nonneg_right (by split <;> positivity))

private theorem mean_step (p : ℝ) (n : ℕ) :
    (retryMean p n).1 = p^n ∧
    (retryMean p (n+1)).2 = (retryMean p n).2 + 2^(n-1) * p^(n+1) := by
  have hp (k : ℕ) : (retryMean p k).1 = p^k := by
    induction k with
    | zero => exact (pow_zero p).symm
    | succ k ih =>
      change (retryMean p k).1 * p = _
      rw [ih, pow_succ]
  refine ⟨hp n, ?_⟩
  change (retryMean p n).2 + (↑((2:ℕ)^(n-1)) : ℝ) * ((retryMean p n).1 * p) = _
  rw [hp n, Nat.cast_pow, Nat.cast_ofNat, pow_succ]

private theorem mean_slots {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    0 ≤ (retryMean p n).2 ∧
    (∫⁻ u, ENNReal.ofReal (slots p n u) ∂unitUniform) ≤ ENNReal.ofReal (retryMean p n).2 := by
  induction n with
  | zero =>
    change 0 ≤ (0:ℝ) ∧ (∫⁻ _ : ℝ, ENNReal.ofReal 0 ∂unitUniform) ≤ ENNReal.ofReal 0
    simp
  | succ n ih =>
    rw [(mean_step p n).2]
    have hx : (0:ℝ) ≤ 2^(n-1) := by positivity
    have hv := pow_nonneg hp (n+1)
    refine ⟨add_nonneg ih.1 (mul_nonneg hx hv), ?_⟩
    rw [ENNReal.ofReal_add ih.1 (mul_nonneg hx hv), ENNReal.ofReal_mul hx]
    refine le_trans ?_ (add_le_add ih.2 (mul_le_mul_right (unitUniform_Iio_le_fp (p^(n+1))) _))
    rw [← setLIntegral_const, ← lintegral_indicator measurableSet_Iio,
      ← lintegral_add_left (slots_meas p n).ennreal_ofReal]
    apply lintegral_mono
    intro u
    simp only [slots, Set.indicator, Set.mem_Iio]
    split
    · exact ENNReal.ofReal_add_le
    · simp only [add_zero, le_refl]

end Backoff

variable [pop : WorldPrior ℝ] [DecidableEq H] [support : TimingSupport pop]
  (dep : Deployment H R) {j : H} (hj : dep.sender ≠ j) (b : ℕ) (B : ℝ)
local notation "i" => dep.sender
local notation "T" => start dep b
local notation "Θ" p => extractHyper (Prod.fst p)
local notation "Ω" p => extractDyn (Prod.snd p)
local notation "S" => gate (R := R) dep.sender j B

include hj

theorem retry_mean :
    Bound S (fun p => macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b)
      ((retryMean pop.failureCap pop.retryLimit).2 * amplitude Real.pi B 2 pop.retrySlot) := by
  have hc := support.fractions pop.failureCap (by simp [WorldPrior.fractions])
  have ha := link_scale dep hj b B LinkDraw.retrySlot pop.retrySlot
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have he := ha.exponential (c := fun _ => .pktMacExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h])
    (fun _ => exponential_mean)
  have hu := he.mark (c := fun _ => .pktMacU i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h,
        h (.pktMacExp i j b) (by nofun)])
    (slots_meas pop.failureCap pop.retryLimit) (slots_nonneg _ _)
    (mean_slots hc.1.le _).1 (fun _ => (mean_slots hc.1.le _).2)
  have ht := start_meas dep b
  refine hu.weaken (measurable_macRetryDelay _ _ _ measurable_id ht ht
    measurable_const measurable_const) fun p => ?_
  unfold macRetryDelay
  rw [mul_assoc, mul_comm (macRetryBackoff ..)]
  exact mul_le_mul_of_nonneg_left (slots_dominate (mul_nonneg hc.1.le (sigmoid_pos _).le)
    (mul_le_of_le_one_right hc.1.le (sigmoid_lt_one _).le) hc.2.le _ _)
    (mul_nonneg (logNorm_pos _ _ _).le (le_max_left _ _))


theorem route_mean :
    Bound S (fun p => dynBaseDelay (Θ p) (Ω p) i j (T p) (T p))
      (amplitude Real.pi B 2 pop.pairWander + direction + amplitude Real.pi B 2 pop.routeJump) := by
  have ha := link_scale dep hj b B LinkDraw.routeJump pop.routeJump
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have ht := start_meas dep b
  have he := ha.exponential (c := fun n => .routeJumpExp i j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_routeJumpIndex i j measurable_id ht) (by
      intro n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [linkScale, start]
        rw [capture_mark (by trivial) dep b θ ω ω' h]
      dsimp only [start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]
      simp only [id_eq, extractDyn, h (.routeJumpCount i j) (by nofun)])
    (fun _ => exponential_mean)
  have hp := link_scale dep hj b B LinkDraw.pairWander pop.pairWander
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  apply ((hp.add (direction_scale dep hj b B)).add he).weaken
    (measurable_dynBaseDelay _ _ measurable_id ht ht)
  intro p
  unfold dynBaseDelay
  exact add_le_add (add_le_add
    (mul_le_of_le_one_right (logNorm_pos _ _ _).le (unitMod_lt_one _).le)
    (mul_le_of_le_one_right (logNorm_pos _ _ _).le (unitMod_lt_one _).le)) le_rfl

theorem tx_mean :
    Bound S (fun p => txJitter (Θ p) (Ω p) i (T p))
      (Real.exp 1 * amplitude Real.pi B 1 pop.hostJitter) := by
  have ht := start_meas dep b
  have ha := host_scale hj (Or.inl rfl) B HostDraw.txScale ht
    (fun _ θ θ' ω h => capture_scale (by trivial) dep b θ θ' ω h)
  have he := ha.exponential (c := fun n => .txJitExp i n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_txJitIndex i measurable_id ht) (by
      intro n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [hostScale, start]
        rw [capture_mark (by trivial) dep b θ ω ω' h]
      dsimp only [start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]
      simp only [id_eq, extractDyn, h (.txJitCount i) (by nofun)])
    (fun _ => exponential_mean)
  exact (he.scale (Real.exp_pos _).le).weaken (measurable_txJitter _ measurable_id ht)
    (fun _ => jitter_cap (logNorm_pos _ _ _).le _ _ _)

theorem link_mean :
    Bound S (fun p => ownJitter (Θ p) (Ω p) i j (T p) + pktJitter (Θ p) (Ω p) i j (T p) b)
      (Real.exp 1 * (amplitude Real.pi B 2 pop.linkJitter + amplitude Real.pi B 2 pop.packetJitter)) := by
  have ht := start_meas dep b
  have ha := link_scale dep hj b B LinkDraw.jitterScale pop.linkJitter
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have he := ha.exponential (c := fun n => .ownJitExp i j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_ownJitIndex i j measurable_id ht) (by
      intro n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [linkScale, start]
        rw [capture_mark (by trivial) dep b θ ω ω' h]
      dsimp only [start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]
      simp only [id_eq, extractDyn, h (.ownJitCount i j) (by nofun)])
    (fun _ => exponential_mean)
  have hp := link_scale dep hj b B LinkDraw.packetScale pop.packetJitter
    (support.positive _ (by simp [WorldPrior.positiveInputs]))
  have hq := hp.exponential (c := fun _ => .pktJitExp i j b)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_const (a := (0:ℤ))) (by
      intro _ θ ω ω' h
      refine ⟨Iff.rfl, ?_, rfl⟩
      dsimp only [linkScale, start]
      rw [capture_mark (by trivial) dep b θ ω ω' h]) (fun _ => exponential_mean)
  apply ((he.add hq).scale (Real.exp_pos _).le).weaken
    ((measurable_ownJitter _ _ measurable_id ht).add (measurable_pktJitter _ _ b measurable_id ht))
  intro p
  rw [mul_add]
  exact add_le_add (jitter_cap (logNorm_pos _ _ _).le _ _ _) (jitter_cap (logNorm_pos _ _ _).le _ _ _)


/-- The receive-side jitter clock is evaluated at the actual arrival
time. Its scale and level cannot change that time. -/
def inbound (dep : Deployment H R) (j : H) (b : ℕ) (p : U) :=
  arrivesAtRx (Θ p) (Ω p) dep dep.sender j (start dep b p) b

omit support in
private theorem inbound_scale (n : ℤ) (θ θ' : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ l ≠ HyperCoord.hostRegimeParam j HostDraw.rxScale n, θ l = θ' l) :
    inbound dep j b (θ,ω) = inbound dep j b (θ',ω) := by
  have e (l : HyperCoord H R) (hl : l ≠ .hostRegimeParam j HostDraw.rxScale n) :
      extractHyper θ l = extractHyper θ' l := congrArg (extractHyperCoord l) (he l hl)
  let X := extractHyper θ
  let Y := extractHyper θ'
  let w := extractDyn ω
  have hh : hostPaused X w i = hostPaused Y w i := by
    unfold hostPaused hostPauseMean₁ hostPauseMean₂
    simp (disch := simp [hj]) only [X, Y, hostSwRate, hostBlockLoad, hostPauseWeight,
      xiNet, xiOs, hostGP, e]
  have hm : mediumStorm X w i = mediumStorm Y w i := by
    unfold mediumStorm hostStormMean₁ hostStormMean₂
    simp (disch := simp [hj]) only [X, Y, hostSwRate, hostBlockLoad, hostStormWeight,
      xiNet, xiOs, hostGP, e]
  have hl : linkPaused X w i j = linkPaused Y w i j := by
    unfold linkPaused linkPauseMean₁ linkPauseMean₂
    simp (disch := simp) only [X, Y, linkSwRate, linkBlockLoad, linkPauseWeight,
      xiPairNet, xiNet, linkGP, e]
  have hc : channelStorm X w = channelStorm Y w := by
    unfold channelStorm channelLoadAt channelMean₁ channelMean₂ channelWeight
    simp (disch := simp) only [X, Y, chSwRate, xiCh, chGP, e]
  have ha : macHolPaused X w i j = macHolPaused Y w i j := by
    unfold macHolPaused macHolMean
    simp (disch := simp) only [X, Y, linkSwRate, macHolLoad, xiPairNet, xiNet, e]
  have hr : hostRegime X i = hostRegime Y i := by
    funext s
    simp (disch := simp) only [X, Y, hostRegime, hostSwRate, e]
  have hk : linkRegime X i j = linkRegime Y i j := by
    funext s
    simp (disch := simp) only [X, Y, linkRegime, linkSwRate, e]
  have hd : routeJumpRate X i j = routeJumpRate Y i j := by
    funext m
    simp (disch := simp) only [X, Y, routeJumpRate, e]
  have ht : txJitRate X i = txJitRate Y i := by
    funext m
    simp (disch := simp [hj]) only [X, Y, txJitRate, xiNet, e]
  have ho : ownJitRate X i j = ownJitRate Y i j := by
    funext m
    simp (disch := simp) only [X, Y, ownJitRate, xiPairNet, xiNet, e]
  dsimp only [inbound, start]
  rw [capture_scale (by trivial) dep b θ θ' ω he]
  unfold X Y w at *
  dsimp only [arrivesAtRx]
  rw [channelTime_sender, channelTime_sender]
  unfold released leaves
  rw [hh, hm, hl, hc, ha]
  simp only [beaconWait, txNicBase, stormCouplingAt, channelCouplingAt, txJitter, dynBaseDelay,
    macRetryDelay, macRetrySlot, macFailProb, ownJitter, pktJitter, stormJitterFactorAt,
    channelJitterFactorAt]
  have hs : hostSwRate (extractHyper θ) i = hostSwRate (extractHyper θ') i := by
    simp (disch := simp) only [hostSwRate, e]
  have hlr : linkSwRate (extractHyper θ) i j = linkSwRate (extractHyper θ') i j := by
    simp (disch := simp) only [linkSwRate, e]
  rw [hr, hk, hd, ht, ho, hs, hlr, e (.swHostCells i) (by nofun), e (.swLinkCells i j) (by nofun)]
  simp (disch := simp [hj]) only [beaconPeriod, beaconAmp, hostNicScale, baseSplit, baseRtt,
    splitSpread, xiPair, xiPairNet, xiNet, hostGP, linkGP, pairGP, chGP, dite_eq_right hj, e]

omit hj support in
private theorem inbound_mark (n : ℤ) (θ : HyperSpace H R) (ω ω' : DynSpace H R)
    (he : ∀ l ≠ DynCoord.rxJitExp j n, ω l = ω' l) :
    inbound dep j b (θ,ω) = inbound dep j b (θ,ω') := by
  have e (l : DynCoord H R) (hl : l ≠ .rxJitExp j n) :
      extractDyn ω l = extractDyn ω' l := congrArg (extractDynCoord l) (he l hl)
  dsimp only [inbound, start]
  rw [capture_mark (by trivial) dep b θ ω ω' he]
  have eq (s : ℝ) : txJitter (extractHyper θ) (extractDyn ω) i s =
      txJitter (extractHyper θ) (extractDyn ω') i s := by
    unfold txJitter
    rw [e (.txJitCount i) (by nofun)]
    simp (disch := simp) only [e]
  have own (s : ℝ) : ownJitter (extractHyper θ) (extractDyn ω) i j s =
      ownJitter (extractHyper θ) (extractDyn ω') i j s := by
    unfold ownJitter
    rw [e (.ownJitCount i j) (by nofun)]
    simp (disch := simp) only [e]
  have route (s t : ℝ) : dynBaseDelay (extractHyper θ) (extractDyn ω) i j s t =
      dynBaseDelay (extractHyper θ) (extractDyn ω') i j s t := by
    unfold dynBaseDelay
    rw [e (.routeJumpCount i j) (by nofun)]
    simp (disch := simp) only [e]
  have hh : hostPaused (extractHyper θ) (extractDyn ω) i =
      hostPaused (extractHyper θ) (extractDyn ω') i := by
    unfold hostPaused
    simp (disch := simp) only [e]
  have hl : linkPaused (extractHyper θ) (extractDyn ω) i j =
      linkPaused (extractHyper θ) (extractDyn ω') i j := by
    unfold linkPaused
    simp (disch := simp) only [e]
  have hm : mediumStorm (extractHyper θ) (extractDyn ω) i =
      mediumStorm (extractHyper θ) (extractDyn ω') i := by
    unfold mediumStorm
    simp (disch := simp) only [e]
  have hc : channelStorm (extractHyper θ) (extractDyn ω) =
      channelStorm (extractHyper θ) (extractDyn ω') := by
    unfold channelStorm
    simp (disch := simp) only [e]
  have ha : macHolPaused (extractHyper θ) (extractDyn ω) i j =
      macHolPaused (extractHyper θ) (extractDyn ω') i j := by
    unfold macHolPaused
    simp (disch := simp) only [e]
  dsimp only [arrivesAtRx]
  rw [channelTime_sender, channelTime_sender]
  unfold released leaves
  rw [hh, hl, hm, hc, ha, eq, route, own]
  simp (disch := simp) only [beaconWait, txNicBase, macRetryDelay, pktJitter, baseSplit, e]


theorem rx_mean :
    Bound S (fun p => rxJitter (Θ p) (Ω p) j (inbound dep j b p))
      (Real.exp 1 * amplitude Real.pi B 1 pop.hostJitter) := by
  have ht : Measurable (inbound dep j b) := by
    have hm := (measurable_arrivesAtRx_fixed dep i j b).comp
      (measurable_id.prodMk (start_meas dep b))
    simp only [Function.comp_def, id_eq] at hm
    exact hm
  have ha := host_scale hj (Or.inr rfl) B HostDraw.rxScale ht (inbound_scale dep hj b)
  have he := ha.exponential (c := fun n => .rxJitExp j n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩)
    (measurable_rxJitIndex j measurable_id ht) (by
      intro n θ ω ω' h
      have ht' := inbound_mark dep b n θ ω ω' h
      refine ⟨Iff.rfl, ?_, ?_⟩
      · dsimp only [hostScale]
        rw [ht']
      rw [ht']
      simp only [id_eq, extractDyn, h (.rxJitCount j) (by nofun)])
    (fun _ => exponential_mean)
  exact (he.scale (Real.exp_pos _).le).weaken (measurable_rxJitter _ measurable_id ht)
    (fun _ => jitter_cap (logNorm_pos _ _ _).le _ _ _)

/-- Time on the wire in addition to the forward propagation floor
when all queues are clear. The receive mark uses the actual arrival. -/
def extra (j : H) (p : U) : ℝ :=
  (txNicBase (Θ p) (Ω p) i + rxNicBase (Θ p) (Ω p) j)
  + beaconWait (Θ p) (Ω p) i j (T p)
  + dynBaseDelay (Θ p) (Ω p) i j (T p) (T p)
  + (txJitter (Θ p) (Ω p) i (T p) + rxJitter (Θ p) (Ω p) j (inbound dep j b p))
  + (ownJitter (Θ p) (Ω p) i j (T p) + pktJitter (Θ p) (Ω p) i j (T p) b)
  + macRetryDelay (Θ p) (Ω p) i j (T p) (T p) 0 0 b

theorem extra_mean :
    Bound S (extra dep b j) (means Real.pi B).total := by
  have h := (((((interfaces (R := R) hj B).add (beacon_mean dep hj b B)).add
    (route_mean dep hj b B)).add ((tx_mean dep hj b B).add (rx_mean dep hj b B))).add
    (link_mean dep hj b B)).add (retry_mean dep hj b B)
  unfold means
  rw [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  exact h


omit hj support [DecidableEq H] in
private theorem tail_nonneg (pairs : ℕ) :
    0 ≤ forcedMuteProbUpper Real.pi B pairs := by
  let q := endpointRttTail Real.pi B pairs
  have hq : 0 ≤ q := le_min zero_le_one
    ((standardNormalMass_nonneg _).trans (centralCdfUpper_bounds _ pairs).1)
  have hq' : q ≤ 1 := min_le_left _ _
  unfold forcedMuteProbUpper
  split
  · exact zero_le_one
  dsimp only
  split
  · exact hq
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2:ℤ) : ℝ) / ((1:ℕ) : ℝ) = 2; norm_num]
  exact mul_nonneg hq (sub_nonneg.mpr (hq'.trans (by norm_num : (1:ℝ) ≤ 2)))

/-- Markov charge on the time left over after propagation. The tail and
the truncated delay are disjoint even though their drivers are shared. -/
def excess (j : H) (τ : ℝ) (p : U) : ℝ≥0∞ :=
  (gate i j B)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) p +
    (gate i j B).indicator (fun q => ENNReal.ofReal ((τ-B)⁻¹ * extra dep b j q)) p

theorem excess_meas (τ : ℝ) : Measurable (excess dep b B j τ) :=
  (measurable_const.indicator (gate_ms _ _ _).compl).add
    ((measurable_const.mul (extra_mean dep hj b B).meas).ennreal_ofReal.indicator (gate_ms ..))

theorem excess_mean {τ : ℝ} (hb : 0 < B) (ht : B < τ) (pairs : ℕ) :
    (∫⁻ p, excess dep b B j τ p ∂unifiedMeasure) ≤ ENNReal.ofReal (late Real.pi τ B pairs) := by
  have ha := (extra_mean dep hj b B).scale (inv_nonneg.mpr (sub_nonneg.mpr ht.le))
  let A := {θ : HyperSpace H R | B < baseRtt (extractHyper θ) i j}
  have hm : MeasurableSet A := measurableSet_lt measurable_const (measurable_baseRtt_hyper _ _)
  have hA : (gate (R := R) i j B)ᶜ = Prod.fst ⁻¹' A := by
    ext p
    simp only [gate, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, A, not_le]
  have he : late Real.pi τ B pairs =
      forcedMuteProbUpper Real.pi B pairs + (τ-B)⁻¹ * (means Real.pi B).total := by
    rw [mul_comm, ← div_eq_mul_inv]
    rfl
  rw [he, ENNReal.ofReal_add (tail_nonneg B pairs) ha.pos]
  unfold excess
  rw [lintegral_add_left (measurable_const.indicator (gate_ms _ _ _).compl)]
  refine add_le_add ?_ ha.avg
  rw [hA]
  refine le_trans (le_of_eq (lintegral_unified_fst
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hm))) ?_
  rw [lintegral_indicator hm, setLIntegral_const, one_mul]
  exact baseRtt_gt_prob_le hj hb pairs

omit support in
theorem excess_full {τ : ℝ} (ht : B < τ) (p : U)
    (h : τ < baseSplit (Θ p) (Ω p) i j * baseRtt (Θ p) i j + extra dep b j p) :
    1 ≤ excess dep b B j τ p := by
  unfold excess
  by_cases hs : p ∈ gate i j B
  · rw [Set.indicator_of_mem hs]
    have hp := (mul_le_of_le_one_left (baseRtt_pos (Θ p) hj).le
      (baseSplit_lt_one (Θ p) (Ω p) i j).le).trans (show baseRtt (Θ p) i j ≤ B from hs)
    apply le_add_left
    apply ENNReal.one_le_ofReal.mpr
    rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht), one_mul]
    exact sub_le_iff_le_add'.mpr (h.le.trans (add_le_add hp le_rfl))
  rw [Set.indicator_of_mem (Set.mem_compl hs)]
  exact le_self_add

end Unisono.Solutions.Tight.Bellman.Transit
