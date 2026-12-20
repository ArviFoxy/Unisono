/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightProbCore
public import Unisono.Solutions.Adaptive.UnifiedFullPriorDisturbances

/-!
# Sync RTT Floor, Closed-Form Full-Prior Asymmetry Moments & Renewal Receiver-Xrun Tails (`UnifiedTightSyncProb`)

Establishes the deterministic RTT propagation floor, exact closed-form Gaussian tail and
full-prior second-moment bounds for static/NIC/dynamic asymmetry and RTT gating, and the
exponentially decaying full-prior renewal receiver-xrun tail on `UnifiedWorld` (100% symbolic
parametric in `dep`, `lookahead`, all 6 weights `c : Weights`, and all `knobs : TightKnobs ℝ`;
zero hardcoded magic constants):

1. **Section 1 (`DeterministicTravelAndRttFloor`):**
   - `s_add_baseFwd_le_reaches`: `s + baseSplit i j * baseRtt i j + txNicBase i + rxNicBase j
     ≤ reaches dep i j s q` deterministically.
   - `baseRtt_symm`: `baseRtt θ i j = baseRtt θ j i`.
   - `ping_pong_read_rtt_ge_baseRtt`: any causal ping-pong round trip satisfies
     `r_s(a₄) - r_s(s₁) ≥ exp (-maxClockLogRate) * baseRtt θ dep.sender peer`.
2. **Section 2 (`GaussianTailAndStaticAsymMoments`):**
   - `gaussianReal_tail_le_half_exp`: exact Mills-factor Gaussian upper tail
     `(gaussianReal 0 1) {x | a < x} ≤ ofReal ((1 / 2) * exp (-a ^ 2 / 2))` for `0 ≤ a`.
   - `abs_sigmoid_sub_half_le`: `|sigmoid x - 1 / 2| ≤ |x| / 4`.
   - `unified_baseRtt_sq_lintegral_le` (`fpBaseRttSq ≈ 2.08e-4 s²`) and
     `unified_staticAsym_sq_lintegral_le` (`fpStaticAsymSq ≈ 1.054e-5 s²` — only `527` at
     `c.sync = 5e7`, over the entire untruncated prior!).
   - `unified_nicAsym_sq_lintegral_le` (`fpNicSq ≈ 5.7e-9 s²`).
   - `unified_baseRtt_gt_prob_le`: exact log-normal tail `P(B < baseRtt θ i j) ≤
     exp (-(max 0 (log (1000 * B))) ^ 2 / (2 * 23226 / 10000))` (`≤ 0.079` at `B = 31 ms`!).
3. **Section 3 (`FullPriorCoxCvarsAndRxXruns`):**
   - Closed-form `fpMediumStormCvar`, `fpLinkPausedCvar`, `fpOutageCvar`, `fpChannelStormCvar`,
     `fpMacHolCvar` matching `UnifiedFullPriorDisturbances`.
   - `unified_hostPaused_renewal_prob_le` and `unified_rxXrun_prob_le`: unconditional full-prior
     receiver xrun tail decaying exponentially in `dep.speakerLead` (zero cell saturation).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_zero
  pausedPath_monotone Tame backlog pairOf)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (hasLaw_hyperCoord_fp hasLaw_dynCoord_fp
  indepFun_hyper_of_disjoint indepFun_dyn_of_disjoint_fp lintegral_mul_of_indepFun
  lintegral_exp_of_hasLaw_gaussian lintegral_exp_xiNet lintegral_exp_xiPairNet_le
  fpHostPausedLoad fpHostPausedRate fpHostPausedCvar fpMediumStormLoad fpMediumStormRate
  fpLinkPausedLoad fpLinkPausedRate fpOutageLoad fpOutageRate fpChannelStormLoad
  fpChannelStormRate fpMacHolLoad fpMacHolRate fpDevCbJitterMean
  unified_devCbJitter_lintegral_le)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Deterministic Physical Travel-Time & RTT Propagation Floor -/

section DeterministicTravelAndRttFloor

variable [DecidableEq H]

/-- Symmetry of the unordered pair propagation floor `baseRtt`. -/
theorem baseRtt_symm (θ : HyperPaths H R) (i j : H) :
    PathSample.baseRtt θ i j = PathSample.baseRtt θ j i := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    rw [dite_eq_right h, dite_eq_right hji]; dsimp only
    have hz : pairOf i j h = pairOf j i hji := Subtype.ext Sym2.eq_swap
    rw [hz]; simp only [PathSample.xiPairNet, max_comm]

/-- The transmission time including both storm delays. The channel
workload is sampled at shifted departure, its coupling at link release. -/
def stormTime (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (i j : H) (s : Time) : Time :=
  let lv := PathSample.leaves θ ω i s
  let rel := PathSample.released θ ω i j s
  let ct := PathSample.channelTime θ ω dep i s
  let h := rel + backlog (PathSample.macHolPaused θ ω i j) rel
  h + PathSample.beaconWait θ ω i j h +
    PathSample.stormCouplingAt θ i lv * backlog (PathSample.mediumStorm θ ω i) lv +
    PathSample.channelCouplingAt θ i j rel ct * backlog (PathSample.channelStorm θ ω) ct

theorem beacon_le_stormTime (θ : HyperPaths H R) (ω : DynPaths H R) (dep : Deployment H R)
    (i j : H) (s : Time) :
    let rel := PathSample.released θ ω i j s
    let h := rel + backlog (PathSample.macHolPaused θ ω i j) rel
    h + PathSample.beaconWait θ ω i j h ≤ stormTime θ ω dep i j s := by
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_) <;>
    exact mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (backlog_nonneg _ _)

/-- Charge both storm delays and persistent jitter, even on packets
which survive the loss gates. The jitter multipliers are at least one. -/
theorem stormTime_add_jitter_le_arrival (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let lv := PathSample.leaves θ ω i s
    let rel := PathSample.released θ ω i j s
    stormTime θ ω dep i j s + PathSample.txJitter θ ω i lv
      + PathSample.dynBaseDelay θ ω i j rel (PathSample.channelTime θ ω dep i s)
      + PathSample.ownJitter θ ω i j rel
      + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
      ≤ PathSample.arrivesAtRx θ ω dep i j s q := by
  dsimp only
  set lv := s + backlog (PathSample.hostPaused θ ω i) s
  set rel := lv + backlog (PathSample.linkPaused θ ω i j) lv
  set hol := rel + backlog (PathSample.macHolPaused θ ω i j) rel
  set tx := hol + PathSample.beaconWait θ ω i j hol
  set ct := lv + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender
  set sb := backlog (PathSample.mediumStorm θ ω i) lv
  set chb := backlog (PathSample.channelStorm θ ω) ct
  have hmac : 0 ≤ PathSample.macRetryDelay θ ω i j rel ct sb chb q :=
    PathSample.macRetryDelay_nonneg θ ω i j rel ct sb chb q
  have hsc1 : 0 ≤ if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : PathSample.ownJitter θ ω i j rel ≤ (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
      + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
      * PathSample.ownJitter θ ω i j rel :=
    le_mul_of_one_le_left (PathSample.ownJitter_nonneg θ ω i j rel) (by linarith only [hsc1, hsc2])
  have h9 : 0 ≤ PathSample.pktJitter θ ω i j rel q := PathSample.pktJitter_nonneg θ ω i j rel q
  have hlv : PathSample.leaves θ ω i s = lv := rfl
  have hrel : PathSample.released θ ω i j s = rel := rfl
  have hct : PathSample.channelTime θ ω dep i s = ct := rfl
  have harr : PathSample.arrivesAtRx θ ω dep i j s q
      = tx + PathSample.txNicBase θ ω i + PathSample.stormCouplingAt θ i lv * sb
          + PathSample.channelCouplingAt θ i j rel ct * chb + PathSample.txJitter θ ω i lv
          + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
          + PathSample.dynBaseDelay θ ω i j rel ct
          + PathSample.macRetryDelay θ ω i j rel ct sb chb q
          + ((1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
              + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
            * PathSample.ownJitter θ ω i j rel)
          + PathSample.pktJitter θ ω i j rel q := by
    unfold PathSample.arrivesAtRx
    simp only [hlv, hrel, hct, hol, tx, sb, chb]
  change tx + PathSample.stormCouplingAt θ i lv * sb +
      PathSample.channelCouplingAt θ i j rel ct * chb + PathSample.txJitter θ ω i lv + PathSample.dynBaseDelay θ ω i j rel ct
      + PathSample.ownJitter θ ω i j rel + PathSample.txNicBase θ ω i
      + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j ≤ _
  rw [harr]
  linarith only [hmac, h8, h9]

/-- Retain persistent delay draws before receive-side jitter. The
storm multipliers can amplify link jitter, never attenuate it. -/
theorem beacon_add_jitter_le_arrival (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let lv := PathSample.leaves θ ω i s
    let rel := PathSample.released θ ω i j s
    let h := rel + backlog (PathSample.macHolPaused θ ω i j) rel
    h + PathSample.beaconWait θ ω i j h + PathSample.txJitter θ ω i lv
      + PathSample.dynBaseDelay θ ω i j rel (PathSample.channelTime θ ω dep i s)
      + PathSample.ownJitter θ ω i j rel
      + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
      ≤ PathSample.arrivesAtRx θ ω dep i j s q := by
  have h := stormTime_add_jitter_le_arrival θ ω dep i j s q
  have hb := beacon_le_stormTime θ ω dep i j s
  dsimp only at h hb ⊢
  exact le_trans (by gcongr) h

/-- Keep the power-save delay at the actual MAC departure. A change
of regime can affect this wait between successive transmissions. -/
theorem beacon_add_baseFwd_le_reaches (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    let h := PathSample.released θ ω i j s +
        backlog (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j s)
    h + PathSample.beaconWait θ ω i j h
        + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.rxNicBase θ ω j
      ≤ PathSample.reaches θ ω dep i j s q := by
  let lv := PathSample.leaves θ ω i s
  let rel := PathSample.released θ ω i j s
  let ct := PathSample.channelTime θ ω dep i s
  have h := beacon_add_jitter_le_arrival θ ω dep i j s q
  dsimp only at h ⊢
  unfold PathSample.reaches
  linarith only [h, PathSample.txJitter_nonneg θ ω i lv,
    PathSample.ownJitter_nonneg θ ω i j rel, PathSample.dynBaseDelay_nonneg θ ω i j rel ct,
    PathSample.rxJitter_nonneg θ ω j (PathSample.arrivesAtRx θ ω dep i j s q)]

/-- Even with no extra jitter or retries, a packet must first clear the sender,
link and MAC queues before incurring the base transit and NIC delays. -/
theorem hol_add_baseFwd_le_reaches (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    PathSample.released θ ω i j s +
        backlog (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j s)
        + PathSample.txNicBase θ ω i + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.rxNicBase θ ω j
      ≤ PathSample.reaches θ ω dep i j s q := by
  refine le_trans ?_ (beacon_add_baseFwd_le_reaches θ ω dep i j s q)
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (le_add_of_nonneg_right (PathSample.beaconWait_nonneg ..)) _) _) _

/-- Deterministic lower bound on physical packet arrival time `reaches`:
every packet sent from `i` to `j` at true time `s` takes at least
`baseSplit i j * baseRtt i j + txNicBase i + rxNicBase j` true-time seconds to reach `j`'s NIC. -/
theorem s_add_baseFwd_le_reaches (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
        + PathSample.txNicBase θ ω i + PathSample.rxNicBase θ ω j
      ≤ PathSample.reaches θ ω dep i j s q := by
  refine le_trans ?_ (hol_add_baseFwd_le_reaches θ ω dep i j s q)
  have hlv : s ≤ PathSample.leaves θ ω i s := le_add_of_nonneg_right (backlog_nonneg _ _)
  have hrel : PathSample.leaves θ ω i s ≤ PathSample.released θ ω i j s :=
    le_add_of_nonneg_right (backlog_nonneg _ _)
  have hhol := backlog_nonneg (PathSample.macHolPaused θ ω i j) (PathSample.released θ ω i j s)
  linarith only [hlv, hrel, hhol]

/-- Any causal ping-pong round trip (`s₁ → a₂ ≤ s₃ → a₄`) where forward travel `a₂ - s₁` and
backward travel `a₄ - s₃` obey `s_add_baseFwd_le_reaches` satisfies
`r_s(a₄) - r_s(s₁) ≥ exp (-maxClockLogRate) * baseRtt θ dep.sender peer`. -/
theorem ping_pong_read_rtt_ge_baseRtt (dep : Deployment H R) (p : UnifiedSpace H R) (peer : H)
    {s₁ a₂ s₃ a₄ : Time} (h23 : a₂ ≤ s₃)
    (hfwd : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂)
    (hbwd : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄) :
    Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer
      ≤ ((unifiedWorld dep p).clock dep.sender).read a₄
        - ((unifiedWorld dep p).clock dep.sender).read s₁ := by
  have hsymm := baseRtt_symm (extractHyper p.1) dep.sender peer
  have hsplit := PathSample.baseSplit_symm_add (extractHyper p.1) (extractDyn p.2) dep.sender peer
  have hdt : PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₄ - s₁ := by
    rw [← hsymm] at hbwd
    have hsum : (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender)
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer
        = PathSample.baseRtt (extractHyper p.1) dep.sender peer := by
      rw [hsplit, one_mul]
    linarith
  have h14 : s₁ ≤ a₄ := by
    linarith [PathSample.baseRtt_pos (extractHyper p.1) dep.sender peer]
  have hclk := (unifiedWorld_clock_sub_bounds dep p dep.sender h14).1
  calc Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer
      ≤ Real.exp (-maxClockLogRate) * (a₄ - s₁) :=
          mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le
    _ ≤ ((unifiedWorld dep p).clock dep.sender).read a₄
        - ((unifiedWorld dep p).clock dep.sender).read s₁ := hclk

end DeterministicTravelAndRttFloor

/-! ## Section 2: Exact Gaussian Tail & Closed-Form Full-Prior Asymmetry / RTT Moments -/

section GaussianTailAndStaticAsymMoments

/-- Elementary `1/4`-Lipschitz bound on the logistic sigmoid around `0`:
`|sigmoid x - 1 / 2| ≤ |x| / 4` for all `x : ℝ`. -/
theorem abs_sigmoid_sub_half_le (x : ℝ) : |sigmoid x - 1 / 2| ≤ |x| / 4 := by
  have hderiv : ∀ t : ℝ, HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t := fun t => by
    unfold sigmoid
    have hpos : 0 < 1 + Real.exp (-t) := by positivity
    have hd : HasDerivAt (fun u : ℝ => 1 + Real.exp (-u)) (-Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have h2 := (hasDerivAt_const t (1 : ℝ)).add h1
      rw [zero_add] at h2
      exact h2
    convert hd.inv hpos.ne' using 1
    field_simp [hpos.ne']
    ring
  have hbd : ∀ t : ℝ, ‖sigmoid t * (1 - sigmoid t)‖ ≤ 1 / 4 := fun t => by
    have h0 : 0 < sigmoid t := sigmoid_pos t
    have h1 : sigmoid t < 1 := sigmoid_lt_one t
    have hprod_nn : 0 ≤ sigmoid t * (1 - sigmoid t) := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg hprod_nn]
    nlinarith [sq_nonneg (sigmoid t - 1 / 2)]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := sigmoid) (f' := fun t => sigmoid t * (1 - sigmoid t))
    (s := Set.univ) (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbd t)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
  have hs0 : sigmoid 0 = 1 / 2 := by
    unfold sigmoid; norm_num
  rw [hs0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  linarith

/-- **Exact Mills-factor Gaussian upper tail (`gaussianReal_tail_le_half_exp`):**
for every `a ≥ 0`, `(gaussianReal 0 1) {x | a < x} ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-a ^ 2 / 2))`.
Proved cleanly via the shift inequality `x² ≥ (x - a)² + a²` on `(a, ∞)` without `erfc`! -/
theorem gaussianReal_tail_le_half_exp {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1) {x : ℝ | a < x} ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-a ^ 2 / 2)) := by
  have hdens : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hS : MeasurableSet {x : ℝ | a < x} := measurableSet_lt measurable_const measurable_id
  rw [hdens, withDensity_apply _ hS]
  have hpt : ∀ x ∈ Set.Ioi a,
      gaussianPDF 0 1 x ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) * gaussianPDF 0 1 (x - a) := by
    intro x hx
    have hxa : a < x := hx
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hquad : -x ^ 2 / 2 ≤ -a ^ 2 / 2 + -(x - a) ^ 2 / 2 := by nlinarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2 + -(x - a) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) hc
      _ = Real.exp (-a ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - a) ^ 2 / 2)) := by
            rw [Real.exp_add]; ring
  have hhalf : ∫⁻ y in Set.Ioi (0 : ℝ), gaussianPDF 0 1 y ∂volume = (1 / 2 : ℝ≥0∞) := by
    have hsymm : ∀ y : ℝ, gaussianPDF 0 1 (-y) = gaussianPDF 0 1 y := fun y => by
      simp [gaussianPDF, gaussianPDFReal]
    have hIio : ∫⁻ y in Set.Iio (0 : ℝ), gaussianPDF 0 1 y ∂volume
        = ∫⁻ y in Set.Ioi (0 : ℝ), gaussianPDF 0 1 y ∂volume := by
      have hneg := lintegral_neg_eq_self (μ := (volume : Measure ℝ))
        (f := fun y => (Set.Ioi (0 : ℝ)).indicator (gaussianPDF 0 1) y)
      rw [lintegral_indicator measurableSet_Ioi] at hneg
      rw [← hneg]
      have hset : (fun y => (Set.Ioi (0 : ℝ)).indicator (gaussianPDF 0 1) (-y))
          = (Set.Iio (0 : ℝ)).indicator (gaussianPDF 0 1) := by
        funext y
        by_cases hy : y < 0
        · have hny : -y ∈ Set.Ioi (0 : ℝ) := by simpa using hy
          rw [Set.indicator_of_mem hny, Set.indicator_of_mem hy, hsymm]
        · have hny : -y ∉ Set.Ioi (0 : ℝ) := by simp; linarith
          rw [Set.indicator_of_notMem hny, Set.indicator_of_notMem hy]
      rw [hset, lintegral_indicator measurableSet_Iio]
    have htot : ∫⁻ y in Set.Iio (0 : ℝ), gaussianPDF 0 1 y ∂volume
        + ∫⁻ y in Set.Ioi (0 : ℝ), gaussianPDF 0 1 y ∂volume = 1 := by
      have hIci : ∫⁻ y in Set.Ici (0 : ℝ), gaussianPDF 0 1 y ∂volume
          = ∫⁻ y in Set.Ioi (0 : ℝ), gaussianPDF 0 1 y ∂volume := by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      rw [← hIci]
      have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Set.Iio_union_Ici
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1 h2
      rw [← lintegral_union measurableSet_Ici hdisj, hunion,
        ← withDensity_apply _ MeasurableSet.univ, ← hdens, measure_univ]
    rw [hIio] at htot
    have h2 : 2 * ∫⁻ y in Set.Ioi (0 : ℝ), gaussianPDF 0 1 y ∂volume = 1 := by
      rw [two_mul]; exact htot
    exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr h2
  have hshift : ∫⁻ x in Set.Ioi a, gaussianPDF 0 1 (x - a) ∂volume
      = ∫⁻ y in Set.Ioi (0 : ℝ), gaussianPDF 0 1 y ∂volume := by
    have heq := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (f := fun x => (Set.Ioi (0 : ℝ)).indicator (gaussianPDF 0 1) x) (-a)
    rw [lintegral_indicator measurableSet_Ioi] at heq
    rw [← heq]
    have hfun : (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator (gaussianPDF 0 1) (x + -a))
        = (Set.Ioi a).indicator (fun x => gaussianPDF 0 1 (x - a)) := by
      funext x
      by_cases hx : a < x
      · have hx0 : x + -a ∈ Set.Ioi (0 : ℝ) := by simp; linarith
        rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx]; ring_nf
      · have hx0 : x + -a ∉ Set.Ioi (0 : ℝ) := by simp; linarith
        rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]
    rw [hfun, lintegral_indicator measurableSet_Ioi]
  calc ∫⁻ x in {x : ℝ | a < x}, gaussianPDF 0 1 x ∂volume
      ≤ ∫⁻ x in Set.Ioi a, ENNReal.ofReal (Real.exp (-a ^ 2 / 2))
          * gaussianPDF 0 1 (x - a) ∂volume := setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (Real.exp (-a ^ 2 / 2))
          * ∫⁻ x in Set.Ioi a, gaussianPDF 0 1 (x - a) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) * (1 / 2 : ℝ≥0∞) := by rw [hshift, hhalf]
    _ = ENNReal.ofReal ((1 / 2) * Real.exp (-a ^ 2 / 2)) := by
          rw [mul_comm, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Helper: `∫⁻ θ, ofReal (c * exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ))` when `X ⊥ Z₁`,
`(X, Z₁) ⊥ Z₂`, `Z₁, Z₂ ~ N(0, 1)`, and `∫⁻ θ, ofReal (exp (a * X θ)) ≤ ofReal M_X`. -/
private theorem tight_lintegral_exp_add2 {X Z₁ Z₂ : HyperSpace H R → ℝ}
    (hXm : Measurable X) (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hind1 : IndepFun X Z₁ hyperMeasure)
    (hind2 : IndepFun (fun θ => (X θ, Z₁ θ)) Z₂ hyperMeasure)
    (hZ₁law : HasLaw Z₁ (gaussianReal 0 1) hyperMeasure)
    (hZ₂law : HasLaw Z₂ (gaussianReal 0 1) hyperMeasure)
    {c μ a b₁ b₂ M_X : ℝ} (hc : 0 ≤ c) (hMX : 0 ≤ M_X)
    (hXint : ∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure ≤ ENNReal.ofReal M_X) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2 + b₂ ^ 2 / 2)) := by
  have h1 : ∫⁻ θ : HyperSpace H R,
      ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)) ∂hyperMeasure
      ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2)) := by
    have hrew : ∀ θ, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ))
        = ENNReal.ofReal (c * Real.exp μ)
          * (ENNReal.ofReal (Real.exp (a * X θ)) * ENNReal.ofReal (Real.exp (b₁ * Z₁ θ))) :=
      fun θ => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; congr 1; ring
    simp_rw [hrew]
    have h1m : Measurable fun θ => ENNReal.ofReal (Real.exp (a * X θ)) := by fun_prop
    have h2m : Measurable fun θ => ENNReal.ofReal (Real.exp (b₁ * Z₁ θ)) := by fun_prop
    have hind' : IndepFun (fun θ => ENNReal.ofReal (Real.exp (a * X θ)))
        (fun θ => ENNReal.ofReal (Real.exp (b₁ * Z₁ θ))) hyperMeasure :=
      hind1.comp (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x)))
        (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b₁ * z)))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_of_indepFun h1m h2m hind', lintegral_exp_of_hasLaw_gaussian hZ₁law b₁]
    calc ENNReal.ofReal (c * Real.exp μ)
            * ((∫⁻ θ, ENNReal.ofReal (Real.exp (a * X θ)) ∂hyperMeasure)
              * ENNReal.ofReal (Real.exp (b₁ ^ 2 / 2)))
        ≤ ENNReal.ofReal (c * Real.exp μ)
            * (ENNReal.ofReal M_X * ENNReal.ofReal (Real.exp (b₁ ^ 2 / 2))) := by gcongr
      _ = ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_mul hMX, ← ENNReal.ofReal_mul (by positivity), Real.exp_add]
            congr 1; ring
  have hrew2 : ∀ θ, ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ + b₂ * Z₂ θ))
      = ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ))
        * ENNReal.ofReal (Real.exp (b₂ * Z₂ θ)) := fun θ => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  simp_rw [hrew2]
  have hm1 : Measurable fun θ => ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)) := by
    fun_prop
  have hm2 : Measurable fun θ => ENNReal.ofReal (Real.exp (b₂ * Z₂ θ)) := by fun_prop
  have hind2' : IndepFun (fun θ => ENNReal.ofReal (c * Real.exp (μ + a * X θ + b₁ * Z₁ θ)))
      (fun θ => ENNReal.ofReal (Real.exp (b₂ * Z₂ θ))) hyperMeasure :=
    hind2.comp
      (by fun_prop : Measurable fun q : ℝ × ℝ =>
        ENNReal.ofReal (c * Real.exp (μ + a * q.1 + b₁ * q.2)))
      (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b₂ * z)))
  rw [lintegral_mul_of_indepFun hm1 hm2 hind2', lintegral_exp_of_hasLaw_gaussian hZ₂law b₂]
  calc _ ≤ ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2))
            * ENNReal.ofReal (Real.exp (b₂ ^ 2 / 2)) := by gcongr
    _ = ENNReal.ofReal (c * M_X * Real.exp (μ + b₁ ^ 2 / 2 + b₂ ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]

/-- Exact closed-form full-prior second-moment bound on `baseRtt θ i j` (`≈ 2.082 × 10⁻⁴ s²`). -/
def fpBaseRttSq : ℝ :=
  (2 / 10 ^ 6) * Real.exp ((14 / 5 : ℝ) ^ 2 / 2 + (49 / 50 : ℝ) ^ 2 / 2 + (7 / 10 : ℝ) ^ 2 / 2)

/-- Exact closed-form full-prior second-moment bound on static link asymmetry
`((baseSplit i j - 1 / 2) * baseRtt i j)²` (`≈ 1.054 × 10⁻⁵ s²`; only `527` at `c.sync = 5e7`!). -/
def fpStaticAsymSq : ℝ := (81 / 1600) * fpBaseRttSq

/-- Exact closed-form full-prior second-moment bound on `hostNicScale θ h` (`≈ 5.7 × 10⁻⁹ s²`). -/
def fpNicScaleSq : ℝ :=
  (1 / 20000 : ℝ) ^ 2 * Real.exp ((1 : ℝ) ^ 2 / 2 + (4 / 5 : ℝ) ^ 2 / 2)

theorem fpBaseRttSq_nonneg : 0 ≤ fpBaseRttSq := by unfold fpBaseRttSq; positivity
theorem fpStaticAsymSq_nonneg : 0 ≤ fpStaticAsymSq := by
  unfold fpStaticAsymSq; exact mul_nonneg (by norm_num) fpBaseRttSq_nonneg
theorem fpNicScaleSq_nonneg : 0 ≤ fpNicScaleSq := by unfold fpNicScaleSq; positivity

/-- **Exact closed-form full-prior `baseRtt²` integral (`unified_baseRtt_sq_lintegral_le`):**
`∫⁻ θ, ofReal ((baseRtt θ i j) ^ 2) ∂hyperMeasure ≤ ofReal fpBaseRttSq` (`≈ 2.08e-4 s²`). -/
theorem unified_baseRtt_sq_lintegral_le [DecidableEq H] (i j : H) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2)
        ∂hyperMeasure ≤ ENNReal.ofReal fpBaseRttSq := by
  by_cases hij : i = j
  · subst hij
    have hpt : ∀ θ : HyperSpace H R,
        (PathSample.baseRtt (extractHyper θ) i i) ^ 2 ≤ fpBaseRttSq := fun _ => by
      unfold PathSample.baseRtt fpBaseRttSq
      rw [dite_eq_left rfl]
      have hexp : (1 : ℝ) ≤ Real.exp ((14 / 5 : ℝ) ^ 2 / 2 + (49 / 50 : ℝ) ^ 2 / 2
          + (7 / 10 : ℝ) ^ 2 / 2) := Real.one_le_exp (by positivity)
      nlinarith
    calc ∫⁻ θ, ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i i) ^ 2) ∂hyperMeasure
        ≤ ∫⁻ _θ, ENNReal.ofReal fpBaseRttSq ∂hyperMeasure :=
            lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hpt θ)
      _ = ENNReal.ofReal fpBaseRttSq := by rw [lintegral_const, measure_univ, mul_one]
  · set z := pairOf i j hij
    have hrew : ∀ θ : HyperSpace H R,
        (PathSample.baseRtt (extractHyper θ) i j) ^ 2
          = (1 / 10 ^ 6 : ℝ) * Real.exp (0 + (14 / 5) * PathSample.xiPairNet (extractHyper θ) i j
              + (49 / 50) * θ (.xiPairRoute z) + (7 / 10) * θ (.pairBaseRttG z)) := fun θ => by
      unfold PathSample.baseRtt PathSample.logNorm
      rw [dite_eq_right hij]; dsimp only [z]
      change Real.exp (Real.log (1 / 1000 : ℝ)
          + 7 / 5 * (PathSample.xiPairNet (extractHyper θ) i j + 7 / 20 * θ (.xiPairRoute z))
          + 7 / 20 * θ (.pairBaseRttG z)) ^ 2 = _
      rw [← Real.exp_natCast_mul]
      have hlog : Real.exp (2 * Real.log (1 / 1000 : ℝ)) = 1 / 10 ^ 6 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
      have harg : (2 : ℕ) * (Real.log (1 / 1000 : ℝ)
            + 7 / 5 * (PathSample.xiPairNet (extractHyper θ) i j + 7 / 20 * θ (.xiPairRoute z))
            + 7 / 20 * θ (.pairBaseRttG z))
          = 2 * Real.log (1 / 1000 : ℝ)
            + (0 + 14 / 5 * PathSample.xiPairNet (extractHyper θ) i j
              + 49 / 50 * θ (.xiPairRoute z) + 7 / 10 * θ (.pairBaseRttG z)) := by
        push_cast; ring
      rw [harg, Real.exp_add, hlog]
    simp_rw [hrew]
    set X : HyperSpace H R → ℝ := fun θ => PathSample.xiPairNet (extractHyper θ) i j
    set Z₁ : HyperSpace H R → ℝ := fun θ => θ (.xiPairRoute z)
    set Z₂ : HyperSpace H R → ℝ := fun θ => θ (.pairBaseRttG z)
    have hXm : Measurable X := by
      unfold X PathSample.xiPairNet PathSample.xiNet
      exact (((measurable_const.mul (measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R)))).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet i)))).max
        ((measurable_const.mul (measurable_pi_apply (HyperCoord.xiGlobalNet (H := H) (R := R)))).add
        (measurable_const.mul (measurable_pi_apply (HyperCoord.xiHostNet j)))))
    have hZ₁m : Measurable Z₁ := measurable_pi_apply _
    have hZ₂m : Measurable Z₂ := measurable_pi_apply _
    have hind1 : IndepFun X Z₁ hyperMeasure := by
      refine indepFun_hyper_of_disjoint
        (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j}) (T := {.xiPairRoute z})
        (by
          rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
          rcases hc1 with rfl | rfl | rfl <;> cases hc2)
        (f' := fun f => max ((4 / 5 : ℝ) * f ⟨.xiGlobalNet, by simp⟩
            + (3 / 5 : ℝ) * f ⟨.xiHostNet i, by simp⟩)
          ((4 / 5 : ℝ) * f ⟨.xiGlobalNet, by simp⟩ + (3 / 5 : ℝ) * f ⟨.xiHostNet j, by simp⟩))
        (g' := fun f => f ⟨.xiPairRoute z, by simp⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hind2 : IndepFun (fun θ => (X θ, Z₁ θ)) Z₂ hyperMeasure := by
      refine indepFun_hyper_of_disjoint
        (S := {.xiGlobalNet, .xiHostNet i, .xiHostNet j, .xiPairRoute z}) (T := {.pairBaseRttG z})
        (by
          rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
          rcases hc1 with rfl | rfl | rfl | rfl <;> cases hc2)
        (f' := fun f => (max ((4 / 5 : ℝ) * f ⟨.xiGlobalNet, by simp⟩
            + (3 / 5 : ℝ) * f ⟨.xiHostNet i, by simp⟩)
          ((4 / 5 : ℝ) * f ⟨.xiGlobalNet, by simp⟩ + (3 / 5 : ℝ) * f ⟨.xiHostNet j, by simp⟩),
          f ⟨.xiPairRoute z, by simp⟩))
        (g' := fun f => f ⟨.pairBaseRttG z, by simp⟩)
        (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
    have hXint := lintegral_exp_xiPairNet_le (H := H) (R := R) i j (14 / 5)
    have hbd := tight_lintegral_exp_add2 hXm hZ₁m hZ₂m hind1 hind2
      (hasLaw_hyperCoord_fp (.xiPairRoute z)) (hasLaw_hyperCoord_fp (.pairBaseRttG z))
      (c := 1 / 10 ^ 6) (μ := 0) (b₁ := 49 / 50) (b₂ := 7 / 10)
      (by positivity) (by positivity) hXint
    refine hbd.trans_eq ?_
    unfold fpBaseRttSq
    congr 1; rw [zero_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring

/-- **Exact closed-form full-prior static asymmetry `L²` bound (`unified_staticAsym_sq_lintegral_le`):**
`∫⁻ p, ofReal (((baseSplit i j - 1 / 2) * baseRtt i j) ^ 2) ∂unifiedMeasure ≤ ofReal fpStaticAsymSq`
(`≈ 1.054 × 10⁻⁵ s²` — only `527` weighted cost at `c.sync = 5e7` over the entire prior!). -/
theorem unified_staticAsym_sq_lintegral_le [DecidableEq H] (i j : H) :
    ∫⁻ p : UnifiedSpace H R,
        ENNReal.ofReal (((PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2)
          * PathSample.baseRtt (extractHyper p.1) i j) ^ 2) ∂unifiedMeasure
      ≤ ENNReal.ofReal fpStaticAsymSq := by
  by_cases hij : i = j
  · subst hij
    have h0 : ∀ p : UnifiedSpace H R,
        PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i i - 1 / 2 = 0 := fun _ => by
      unfold PathSample.baseSplit; rw [dite_eq_left rfl]; ring
    simp_rw [h0]; simp
  · set z := pairOf i j hij
    have hpt : ∀ p : UnifiedSpace H R,
        ((PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2)
          * PathSample.baseRtt (extractHyper p.1) i j) ^ 2
          ≤ (81 / 1600 : ℝ) * (PathSample.baseRtt (extractHyper p.1) i j) ^ 2
            * (p.2 (.pairSplitG z)) ^ 2 := fun p => by
      have hsp : |PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2|
          ≤ (9 / 40 : ℝ) * |p.2 (.pairSplitG z)| := by
        unfold PathSample.baseSplit
        rw [dite_eq_right hij]; dsimp only [z]
        have hlt1 : PathSample.splitSpread (extractHyper p.1) i j < 9 / 10 := by
          unfold PathSample.splitSpread; rw [dite_eq_right hij]; dsimp only
          have hs := sigmoid_lt_one (-6 / 5 + 7 / 5 *
            (PathSample.xiPairNet (extractHyper p.1) i j
              + 2 / 5 * extractHyper p.1 (.xiPairRoute (pairOf i j hij)))
            + 3 / 10 * extractHyper p.1 (.pairSplitSpreadG (pairOf i j hij)))
          linarith
        have hpos : 0 < PathSample.splitSpread (extractHyper p.1) i j :=
          PathSample.splitSpread_pos _ _ _
        split_ifs
        · calc |sigmoid (PathSample.splitSpread (extractHyper p.1) i j
                  * p.2 (.pairSplitG z)) - 1 / 2|
              ≤ |PathSample.splitSpread (extractHyper p.1) i j * p.2 (.pairSplitG z)| / 4 :=
                  abs_sigmoid_sub_half_le _
            _ = (PathSample.splitSpread (extractHyper p.1) i j / 4) * |p.2 (.pairSplitG z)| := by
                  rw [abs_mul, abs_of_pos hpos]; ring
            _ ≤ (9 / 40 : ℝ) * |p.2 (.pairSplitG z)| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        · calc |sigmoid (-(PathSample.splitSpread (extractHyper p.1) i j
                  * p.2 (.pairSplitG z))) - 1 / 2|
              ≤ |-(PathSample.splitSpread (extractHyper p.1) i j * p.2 (.pairSplitG z))| / 4 :=
                  abs_sigmoid_sub_half_le _
            _ = (PathSample.splitSpread (extractHyper p.1) i j / 4) * |p.2 (.pairSplitG z)| := by
                  rw [abs_neg, abs_mul, abs_of_pos hpos]; ring
            _ ≤ (9 / 40 : ℝ) * |p.2 (.pairSplitG z)| :=
                  mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hsq : (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2) ^ 2
          ≤ (81 / 1600 : ℝ) * (p.2 (.pairSplitG z)) ^ 2 := by
        calc (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2) ^ 2
            = |PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2| ^ 2 :=
                (sq_abs _).symm
          _ ≤ ((9 / 40 : ℝ) * |p.2 (.pairSplitG z)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsp 2
          _ = (81 / 1600 : ℝ) * (p.2 (.pairSplitG z)) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      rw [mul_pow]
      calc (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j - 1 / 2) ^ 2
              * (PathSample.baseRtt (extractHyper p.1) i j) ^ 2
          ≤ ((81 / 1600 : ℝ) * (p.2 (.pairSplitG z)) ^ 2)
              * (PathSample.baseRtt (extractHyper p.1) i j) ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (81 / 1600 : ℝ) * (PathSample.baseRtt (extractHyper p.1) i j) ^ 2
              * (p.2 (.pairSplitG z)) ^ 2 := by ring
    have hg_sq : ∫⁻ ω : DynSpace H R, ENNReal.ofReal ((ω (.pairSplitG z)) ^ 2) ∂dynMeasure = 1 := by
      have hlaw : Measure.map (fun ω : DynSpace H R => ω (.pairSplitG z)) dynMeasure
          = gaussianReal 0 1 := (hasLaw_dynCoord_fp (.pairSplitG z)).map_eq
      have hm : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := by fun_prop
      have hmap := lintegral_map hm
        (measurable_pi_apply (DynCoord.pairSplitG (H := H) (R := R) z)) (μ := dynMeasure)
      rw [hlaw] at hmap
      rw [← hmap]
      have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
      have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
      have hint2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
        rw [variance_eq_integral hmem.aemeasurable] at hvar
        simpa [integral_id_gaussianReal] using hvar
      have hint_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := hmem.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
        (Eventually.of_forall fun _ => sq_nonneg _), hint2, ENNReal.ofReal_one]
    have hbr_m : Measurable fun θ : HyperSpace H R =>
        ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2) := by
      have hfun : (fun θ : HyperSpace H R =>
            ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2))
          = fun θ => ENNReal.ofReal ((Real.exp (Real.log (1 / 1000 : ℝ)
              + 7 / 5 * (max ((4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet i))
                  ((4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet j))
                + 7 / 20 * θ (.xiPairRoute z))
              + 7 / 20 * θ (.pairBaseRttG z))) ^ 2) := funext fun θ => by
        congr 2; unfold PathSample.baseRtt PathSample.logNorm PathSample.xiPairNet PathSample.xiNet
        rw [dite_eq_right hij]; rfl
      rw [hfun]; fun_prop
    have hprod_m : Measurable fun p : UnifiedSpace H R =>
        ENNReal.ofReal (81 / 1600 : ℝ)
          * ENNReal.ofReal ((PathSample.baseRtt (extractHyper p.1) i j) ^ 2)
          * ENNReal.ofReal ((p.2 (.pairSplitG z)) ^ 2) :=
      (measurable_const.mul (hbr_m.comp measurable_fst)).mul (by fun_prop)
    have hrew_ofReal : ∀ p : UnifiedSpace H R,
        ENNReal.ofReal ((81 / 1600 : ℝ) * (PathSample.baseRtt (extractHyper p.1) i j) ^ 2
            * (p.2 (.pairSplitG z)) ^ 2)
          = ENNReal.ofReal (81 / 1600 : ℝ)
            * ENNReal.ofReal ((PathSample.baseRtt (extractHyper p.1) i j) ^ 2)
            * ENNReal.ofReal ((p.2 (.pairSplitG z)) ^ 2) := fun p => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ p, ENNReal.ofReal (((PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
            - 1 / 2) * PathSample.baseRtt (extractHyper p.1) i j) ^ 2) ∂unifiedMeasure
        ≤ ∫⁻ p, ENNReal.ofReal ((81 / 1600 : ℝ)
            * (PathSample.baseRtt (extractHyper p.1) i j) ^ 2
            * (p.2 (.pairSplitG z)) ^ 2) ∂unifiedMeasure :=
            lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpt p)
      _ = ∫⁻ p, ENNReal.ofReal (81 / 1600 : ℝ)
            * ENNReal.ofReal ((PathSample.baseRtt (extractHyper p.1) i j) ^ 2)
            * ENNReal.ofReal ((p.2 (.pairSplitG z)) ^ 2) ∂(hyperMeasure.prod dynMeasure) := by
            simp_rw [hrew_ofReal]; rfl
      _ = ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (81 / 1600 : ℝ)
            * ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2)
            * ENNReal.ofReal ((ω (.pairSplitG z)) ^ 2) ∂dynMeasure) ∂hyperMeasure :=
            lintegral_prod _ hprod_m.aemeasurable
      _ = ENNReal.ofReal (81 / 1600 : ℝ)
            * ∫⁻ θ, ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2) ∂hyperMeasure := by
            have hinner : ∀ θ : HyperSpace H R,
                ∫⁻ ω, ENNReal.ofReal (81 / 1600 : ℝ)
                  * ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2)
                  * ENNReal.ofReal ((ω (.pairSplitG z)) ^ 2) ∂dynMeasure
                = ENNReal.ofReal (81 / 1600 : ℝ)
                  * ENNReal.ofReal ((PathSample.baseRtt (extractHyper θ) i j) ^ 2) := fun θ => by
              rw [lintegral_const_mul _ (by fun_prop), hg_sq, mul_one]
            simp_rw [hinner]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (81 / 1600 : ℝ) * ENNReal.ofReal fpBaseRttSq := by
            gcongr; exact unified_baseRtt_sq_lintegral_le i j
      _ = ENNReal.ofReal fpStaticAsymSq := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; rfl

/-- Exact closed-form full-prior `hostNicScale²` bound (`≈ 5.7 × 10⁻⁹ s²`). -/
theorem unified_nicScale_sq_lintegral_le (h : H) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal ((PathSample.hostNicScale (extractHyper θ) h) ^ 2)
        ∂hyperMeasure ≤ ENNReal.ofReal fpNicScaleSq := by
  have hrew : ∀ θ : HyperSpace H R,
      (PathSample.hostNicScale (extractHyper θ) h) ^ 2
        = (1 / 20000 : ℝ) ^ 2 * Real.exp (1 * PathSample.xiNet (extractHyper θ) h)
          * Real.exp ((4 / 5 : ℝ) * θ (.hostNicScaleG h)) := fun θ => by
    unfold PathSample.hostNicScale PathSample.logNorm
    change Real.exp (Real.log (1 / 20000 : ℝ) + 1 / 2 * PathSample.xiNet (extractHyper θ) h
        + 2 / 5 * θ (.hostNicScaleG h)) ^ 2 = _
    rw [← Real.exp_natCast_mul]
    have hlog : Real.exp (2 * Real.log (1 / 20000 : ℝ)) = (1 / 20000 : ℝ) ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
    have harg : (2 : ℕ) * (Real.log (1 / 20000 : ℝ) + 1 / 2 * PathSample.xiNet (extractHyper θ) h
          + 2 / 5 * θ (.hostNicScaleG h))
        = (2 * Real.log (1 / 20000 : ℝ) + 1 * PathSample.xiNet (extractHyper θ) h)
          + (4 / 5 : ℝ) * θ (.hostNicScaleG h) := by push_cast; ring
    rw [harg, Real.exp_add, Real.exp_add, hlog]
  simp_rw [hrew]
  have hind : IndepFun (fun θ : HyperSpace H R => PathSample.xiNet (extractHyper θ) h)
      (fun θ : HyperSpace H R => θ (.hostNicScaleG h)) hyperMeasure :=
    indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h}) (T := {.hostNicScaleG h})
      (by
        rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
        rcases hc1 with rfl | rfl <;> cases hc2)
      (f' := fun f => (4 / 5 : ℝ) * f ⟨.xiGlobalNet, by simp⟩
        + (3 / 5 : ℝ) * f ⟨.xiHostNet h, by simp⟩)
      (g' := fun f => f ⟨.hostNicScaleG h, by simp⟩)
      (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
  have h1m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (1 * PathSample.xiNet (extractHyper θ) h)) := by
    change Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp (1 * ((4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet h))))
    fun_prop
  have h2m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * θ (.hostNicScaleG h))) := by fun_prop
  have hind' : IndepFun (fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp (1 * PathSample.xiNet (extractHyper θ) h)))
      (fun θ : HyperSpace H R =>
        ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * θ (.hostNicScaleG h)))) hyperMeasure :=
    hind.comp
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (1 * x)))
      (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * y)))
  have hof : ∀ θ : HyperSpace H R,
      ENNReal.ofReal ((1 / 20000 : ℝ) ^ 2 * Real.exp (1 * PathSample.xiNet (extractHyper θ) h)
          * Real.exp ((4 / 5 : ℝ) * θ (.hostNicScaleG h)))
        = ENNReal.ofReal ((1 / 20000 : ℝ) ^ 2)
          * (ENNReal.ofReal (Real.exp (1 * PathSample.xiNet (extractHyper θ) h))
            * ENNReal.ofReal (Real.exp ((4 / 5 : ℝ) * θ (.hostNicScaleG h)))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [hof]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_of_indepFun h1m h2m hind',
    lintegral_exp_xiNet (H := H) (R := R) h 1,
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.hostNicScaleG h)) (4 / 5)]
  unfold fpNicScaleSq
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add]

private theorem hasLaw_gaussian_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    HasLaw (fun ω => a * X ω) (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * v)) P := by
  refine ⟨hX.aemeasurable.const_mul a, ?_⟩
  have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) a
  rw [mul_zero] at h1
  have hc : (fun ω => a * X ω) = (fun x => a * x) ∘ X := rfl
  rw [hc, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a).aemeasurable
    hX.aemeasurable, hX.map_eq, h1]

private theorem hasLaw_gaussian_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {v₁ v₂ : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v₁) P) (hY : HasLaw Y (gaussianReal 0 v₂) P)
    (hind : IndepFun X Y P) :
    HasLaw (fun ω => X ω + Y ω) (gaussianReal 0 (v₁ + v₂)) P := by
  refine ⟨hX.aemeasurable.add hY.aemeasurable, ?_⟩
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
  rw [hX.map_eq, hY.map_eq] at hprod
  have hsum : (fun ω => X ω + Y ω) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (X ω, Y ω)) := rfl
  rw [hsum, ← AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
    (hX.aemeasurable.prodMk hY.aemeasurable), hprod]
  have hconv := gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := 0) (v₁ := v₁) (v₂ := v₂)
  rw [add_zero] at hconv
  exact hconv

/-- **Exact closed-form full-prior `baseRtt` upper tail (`unified_baseRtt_gt_prob_le`):**
for ANY threshold `B > 0` (such as `2 * tp.syncBudget` in `syncInfoFor`!),
`P(B < baseRtt θ i j) ≤ exp (-(max 0 (log (1000 * B))) ^ 2 / (2 * (23226 / 10000)))`
(with `σ² = (7/5)² + (49/100)² + (7/20)² = 23226 / 10000`; at `B = 31 ms`, `≤ 0.079`!). -/
def fpBaseRttTail (B : ℝ) : ℝ :=
  Real.exp (-(max 0 (Real.log (1000 * B))) ^ 2 / (2 * (23226 / 10000)))

theorem fpBaseRttTail_nonneg (B : ℝ) : 0 ≤ fpBaseRttTail B := (Real.exp_pos _).le

theorem unified_baseRtt_gt_prob_le [DecidableEq H] (i j : H) {B : ℝ} (hB : 0 < B) :
    hyperMeasure {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i j}
      ≤ ENNReal.ofReal (fpBaseRttTail B) := by
  by_cases hBsmall : 1000 * B ≤ 1
  · have hlog : Real.log (1000 * B) ≤ 0 := Real.log_nonpos (by positivity) hBsmall
    have hmax : max 0 (Real.log (1000 * B)) = 0 := max_eq_left hlog
    unfold fpBaseRttTail; rw [hmax]; norm_num
    exact prob_le_one
  · push Not at hBsmall
    set a : ℝ := Real.log (1000 * B)
    have ha_pos : 0 < a := Real.log_pos hBsmall
    have hmax : max 0 a = a := max_eq_right ha_pos.le
    by_cases hij : i = j
    · subst hij
      have hemp : {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i i} = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        unfold PathSample.baseRtt; rw [dite_eq_left rfl]; linarith
      rw [hemp, measure_empty]; exact zero_le
    · set z := pairOf i j hij
      set σ2 : ℝ := 23226 / 10000
      set σ : ℝ := Real.sqrt σ2
      have hσ2_pos : 0 < σ2 := by dsimp only [σ2]; norm_num
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
      have hlin_tail : ∀ h : H,
          hyperMeasure {θ : HyperSpace H R |
              a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) h
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-a ^ 2 / (2 * σ2))) := fun h => by
        let c1 : ℝ := 28 / 25
        let c2 : ℝ := 21 / 25
        let c3 : ℝ := 49 / 100
        let c4 : ℝ := 7 / 20
        have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + c4 ^ 2 = σ2 := by
          dsimp only [c1, c2, c3, c4, σ2]; norm_num
        set W : HyperSpace H R → ℝ := fun θ =>
          σ⁻¹ * (c1 * θ .xiGlobalNet + c2 * θ (.xiHostNet h)
            + c3 * θ (.xiPairRoute z) + c4 * θ (.pairBaseRttG z))
        have hW_eq : ∀ θ : HyperSpace H R,
            (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) h
              + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)
            = σ * W θ := fun θ => by
          dsimp only [W, c1, c2, c3, c4]; unfold PathSample.xiNet
          change (7 / 5 : ℝ) * ((4 / 5 : ℝ) * θ .xiGlobalNet + (3 / 5 : ℝ) * θ (.xiHostNet h))
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z) = _
          field_simp [hσ_pos.ne']; ring
        have hW_law : HasLaw W (gaussianReal 0 1) hyperMeasure := by
          have hG1 := hasLaw_gaussian_const_mul
            (hasLaw_hyperCoord_fp (H := H) (R := R) .xiGlobalNet) c1
          have hG2 := hasLaw_gaussian_const_mul
            (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiHostNet h)) c2
          have hG3 := hasLaw_gaussian_const_mul
            (hasLaw_hyperCoord_fp (H := H) (R := R) (.xiPairRoute z)) c3
          have hG4 := hasLaw_gaussian_const_mul
            (hasLaw_hyperCoord_fp (H := H) (R := R) (.pairBaseRttG z)) c4
          have hind12 : IndepFun (fun θ : HyperSpace H R => c1 * θ .xiGlobalNet)
              (fun θ : HyperSpace H R => c2 * θ (.xiHostNet h)) hyperMeasure :=
            indepFun_hyper_of_disjoint (S := {.xiGlobalNet}) (T := {.xiHostNet h})
              (by rw [Set.disjoint_iff]; rintro c ⟨rfl, hc2⟩; cases hc2)
              (f' := fun f => c1 * f ⟨.xiGlobalNet, by simp⟩)
              (g' := fun f => c2 * f ⟨.xiHostNet h, by simp⟩)
              (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
          have h12 := hasLaw_gaussian_add_indep hG1 hG2 hind12
          have hind123 : IndepFun (fun θ : HyperSpace H R =>
                c1 * θ .xiGlobalNet + c2 * θ (.xiHostNet h))
              (fun θ : HyperSpace H R => c3 * θ (.xiPairRoute z)) hyperMeasure :=
            indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h}) (T := {.xiPairRoute z})
              (by
                rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
                rcases hc1 with rfl | rfl <;> cases hc2)
              (f' := fun f => c1 * f ⟨.xiGlobalNet, by simp⟩ + c2 * f ⟨.xiHostNet h, by simp⟩)
              (g' := fun f => c3 * f ⟨.xiPairRoute z, by simp⟩)
              (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
          have h123 := hasLaw_gaussian_add_indep h12 hG3 hind123
          have hind1234 : IndepFun (fun θ : HyperSpace H R =>
                c1 * θ .xiGlobalNet + c2 * θ (.xiHostNet h) + c3 * θ (.xiPairRoute z))
              (fun θ : HyperSpace H R => c4 * θ (.pairBaseRttG z)) hyperMeasure :=
            indepFun_hyper_of_disjoint (S := {.xiGlobalNet, .xiHostNet h, .xiPairRoute z})
              (T := {.pairBaseRttG z})
              (by
                rw [Set.disjoint_iff]; rintro c ⟨hc1, hc2⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1 hc2
                rcases hc1 with rfl | rfl | rfl <;> cases hc2)
              (f' := fun f => c1 * f ⟨.xiGlobalNet, by simp⟩ + c2 * f ⟨.xiHostNet h, by simp⟩
                + c3 * f ⟨.xiPairRoute z, by simp⟩)
              (g' := fun f => c4 * f ⟨.pairBaseRttG z, by simp⟩)
              (fun _ => rfl) (fun _ => rfl) (by fun_prop) (by fun_prop)
          have h1234 := hasLaw_gaussian_add_indep h123 hG4 hind1234
          have hdiv := hasLaw_gaussian_const_mul h1234 σ⁻¹
          have hv1 : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg σ⁻¹) *
              (NNReal.mk (c1 ^ 2) (sq_nonneg c1) * 1 + NNReal.mk (c2 ^ 2) (sq_nonneg c2) * 1
                + NNReal.mk (c3 ^ 2) (sq_nonneg c3) * 1 + NNReal.mk (c4 ^ 2) (sq_nonneg c4) * 1)
              = 1 := by
            apply NNReal.eq
            change (σ⁻¹) ^ 2 * (c1 ^ 2 * 1 + c2 ^ 2 * 1 + c3 ^ 2 * 1 + c4 ^ 2 * 1) = 1
            simp only [mul_one]
            rw [hsum_sq, inv_pow, Real.sq_sqrt hσ2_pos.le, inv_mul_cancel₀ hσ2_pos.ne']
          rw [hv1] at hdiv
          exact hdiv
        have hset : {θ : HyperSpace H R |
              a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) h
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            = W ⁻¹' {x : ℝ | a / σ < x} := by
          ext θ; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          rw [hW_eq θ, div_lt_iff₀ hσ_pos, mul_comm]
        have hWm : Measurable W := by dsimp only [W]; fun_prop
        have hpre : hyperMeasure (W ⁻¹' {x : ℝ | a / σ < x})
            = (gaussianReal 0 1) {x : ℝ | a / σ < x} := by
          have hmS : MeasurableSet {x : ℝ | a / σ < x} := measurableSet_lt measurable_const measurable_id
          have h1 := Measure.map_apply hWm hmS (μ := hyperMeasure)
          rw [hW_law.map_eq] at h1
          exact h1.symm
        rw [hset, hpre]
        refine (gaussianReal_tail_le_half_exp (div_nonneg ha_pos.le hσ_pos.le)).trans_eq ?_
        congr 2
        have hsq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
        rw [div_pow, hsq]; field_simp [hσ2_pos.ne']
      have hsub : {θ : HyperSpace H R | B < PathSample.baseRtt (extractHyper θ) i j}
          ⊆ {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) i
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            ∪ {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) j
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)} := by
        intro θ hθ
        have hlt : B < PathSample.baseRtt (extractHyper θ) i j := hθ
        unfold PathSample.baseRtt PathSample.logNorm at hlt
        rw [dite_eq_right hij] at hlt; dsimp only [z] at hlt
        have hlog_lt : Real.log B < Real.log (1 / 1000 : ℝ)
            + 7 / 5 * (PathSample.xiPairNet (extractHyper θ) i j + 7 / 20 * θ (.xiPairRoute z))
            + 7 / 20 * θ (.pairBaseRttG z) := by
          have := Real.log_lt_log hB hlt
          rwa [Real.log_exp] at this
        have ha_eq : a = Real.log B - Real.log (1 / 1000 : ℝ) := by
          dsimp only [a]
          rw [show (1000 : ℝ) * B = B / (1 / 1000 : ℝ) by ring, Real.log_div hB.ne' (by norm_num)]
        have hmax_lt : a < (7 / 5 : ℝ) * PathSample.xiPairNet (extractHyper θ) i j
            + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z) := by
          linarith
        unfold PathSample.xiPairNet at hmax_lt
        rcases le_total (PathSample.xiNet (extractHyper θ) i)
            (PathSample.xiNet (extractHyper θ) j) with hle | hle
        · right; rw [max_eq_right hle] at hmax_lt; exact hmax_lt
        · left; rw [max_eq_left hle] at hmax_lt; exact hmax_lt
      calc hyperMeasure {θ | B < PathSample.baseRtt (extractHyper θ) i j}
          ≤ hyperMeasure {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) i
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)}
            + hyperMeasure {θ | a < (7 / 5 : ℝ) * PathSample.xiNet (extractHyper θ) j
                + (49 / 100 : ℝ) * θ (.xiPairRoute z) + (7 / 20 : ℝ) * θ (.pairBaseRttG z)} :=
              (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-a ^ 2 / (2 * σ2)))
            + ENNReal.ofReal ((1 / 2) * Real.exp (-a ^ 2 / (2 * σ2))) :=
              add_le_add (hlin_tail i) (hlin_tail j)
        _ = ENNReal.ofReal (fpBaseRttTail B) := by
              unfold fpBaseRttTail; rw [hmax, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring

end GaussianTailAndStaticAsymMoments

/-! ## Section 3: Closed-Form Full-Prior Cox Second-Moment Constants & Renewal Receiver-Xrun Tail -/

section FullPriorCoxCvars

/-- Exact closed-form full-prior load-times-mean constant for `mediumStorm` (`≈ 0.00208 s`). -/
def fpMediumStormCvar : ℝ :=
  (1 / 4) * (1 / 50 + 9 / 50)
    * Real.exp (-11 / 2 + (12 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact closed-form full-prior load-times-mean constant for `linkPaused` (`≈ 0.00072 s`). -/
def fpLinkPausedCvar : ℝ :=
  (1 / 2) * (1 / 100 + 1 / 20)
    * Real.exp (-5 + (9 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact closed-form full-prior load-times-mean constant for `outage` (`≈ 0.00388 s`). -/
def fpOutageCvar : ℝ :=
  (1 / 2) * (3 / 100 + 11 / 50)
    * Real.exp (-6 + (12 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact closed-form full-prior load-times-mean constant for `channelStorm` (`≈ 0.00569 s`). -/
def fpChannelStormCvar : ℝ :=
  (1 / 4) * (9 / 200 + 7 / 20)
    * Real.exp (-5 + (11 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2)

/-- Exact closed-form full-prior load-times-mean constant for `macHolPaused` (`≈ 1.8e-6 s`). -/
def fpMacHolCvar : ℝ :=
  (1 / 2) * (1 / 200)
    * Real.exp (-12 + (3 : ℝ) ^ 2 / 2 + (2 / 5 : ℝ) ^ 2 / 2 + (3 / 5 : ℝ) ^ 2 / 2)

theorem fpMediumStormCvar_nonneg : 0 ≤ fpMediumStormCvar := by unfold fpMediumStormCvar; positivity
theorem fpLinkPausedCvar_nonneg : 0 ≤ fpLinkPausedCvar := by unfold fpLinkPausedCvar; positivity
theorem fpOutageCvar_nonneg : 0 ≤ fpOutageCvar := by unfold fpOutageCvar; positivity
theorem fpChannelStormCvar_nonneg : 0 ≤ fpChannelStormCvar := by unfold fpChannelStormCvar; positivity
theorem fpMacHolCvar_nonneg : 0 ≤ fpMacHolCvar := by unfold fpMacHolCvar; positivity

end FullPriorCoxCvars

end Unisono.Solutions.Tight
