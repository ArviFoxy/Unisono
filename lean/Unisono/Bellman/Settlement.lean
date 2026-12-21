-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Forecast
public import Unisono.Solutions.Adaptive.UnifiedTightDrain
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# A finite cutoff for decisions that can affect a scored prefix

After the replay deadline every scored crossing of the live controller
has settled. A continuation can add new crossings, which can only add
cost. Changing the next continuous step across a break can save at most
one roughness charge per speaker.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ} {M : Type} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (L : ℝ≥0) (n : ℕ)

variable {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

/-- A clock bound on the first frame suffices even if the capture FIFO
releases a batch of blocks at the same instant. -/
theorem cutoff_time (p : UnifiedSpace H R) (U : Time) :
    U ≤ (unifiedWorld dep p).source.handed (handoversThrough (AlgConfig.ofDeployment dep) U) := by
  let w := unifiedWorld dep p
  let B := handoversThrough (AlgConfig.ofDeployment dep) U
  have hb : 0 < (dep.devBlockSize none : ℝ) := Nat.cast_pos.mpr (dep.devBlockSize_pos none)
  have hc : dep.rate * Real.exp maxClockLogRate * U ≤ (w.source.first B : ℝ) := by
    change _ ≤ ((B * dep.devBlockSize none : ℕ) : ℝ)
    rw [Nat.cast_mul, ← div_le_iff₀ hb]
    have he : (AlgConfig.ofDeployment dep).capBlock = dep.devBlockSize none :=
      Nat.max_eq_right (dep.devBlockSize_pos none)
    unfold B handoversThrough
    rw [he,ceilSlots_eq,maxClockLogRateK_eq]
    exact Nat.le_ceil _
  have hfirst : U ≤ w.source.capture (w.source.first B) := le_of_not_gt fun ht =>
    hc.not_gt (Adaptive.Unified.unifiedWorld_capture_lt_bound dep p ht)
  exact hfirst.trans ((w.source.capture_strictMono.monotone
    (Nat.le_sub_one_of_lt (w.source.first_strictMono (Nat.lt_succ_self B)))).trans
      (w.source.handed_after B))

section Path
variable (p : UnifiedSpace H R) (T D : Time)
local notation "W" => unifiedWorld dep p
local notation "F" => CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la
variable {g : Fin R → ℕ → Option ℝ}
  (seen : ∀ (r : Fin R) (k : ℕ), ((unifiedWorld dep p).speaker r).out k < T + D →
    g r k = CodedSolution.plays (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la r k)
  (hd : Real.exp maxClockLogRate / dep.rate < D)

include seen hk in
private theorem frames_le (ha : tightHardLatencyCap dep kn ≤ D) (m : ℕ)
    (hm : (W).source.capture m < T) :
    (W).syncCost F m ≤ (W).syncCost g m ∧ (W).latencyCost F m ≤ (W).latencyCost g m ∧
      (W).trackingCost F m ≤ (W).trackingCost g m := by
  have he : observedPlays W g (T+D) = observedPlays W F (T+D) := by
    funext r k
    unfold observedPlays
    split
    · rename_i ht
      exact seen r k ht
    · rfl
  refine frameCosts_le_of_partial W g m F fun r => ?_
  rw [← observed_playTime_of_age dep la c hk p (T+D) r m (add_lt_add_of_lt_of_le hm ha), ← he]
  exact observed_partial W g (T+D) r m

include seen hk hd in
private theorem roughness_sum_le (r : Fin R) (I : Finset ℕ)
    (hI : ∀ k ∈ I, ((W).speaker r).out k < T) :
    (∑ k ∈ I, (W).roughnessCost F r k) ≤ (∑ k ∈ I, (W).roughnessCost g r k) +
      ENNReal.ofReal (TraceObjectives.roughnessDrainCap dep.rate kn.speedBound D) := by
  let out := ((W).speaker r).out
  let pending := unresolvedSteps out (F r) T D I
  refine (unifiedTightSolution_roughness_le_drain dep la c hk p r T D I hd).trans
    (add_le_add (le_trans ?_ (sum_le_sum_of_subset (sdiff_subset (s := I) (t := pending)))) ?_)
  · refine sum_le_sum fun k h => ?_
    obtain ⟨hi,hk'⟩ := mem_sdiff.mp h
    by_cases hc : PlaysContinuously (F r) k
    · have hj : ∃ j, k < j ∧ PlaysContinuously (F r) j ∧ out (j+1) < T + D := by
        by_contra! hn
        exact hk' (mem_filter.mpr ⟨hi,hI k hi,hc,hn⟩)
      obtain ⟨j,hkj,hj,hcut⟩ := hj
      exact ((W).roughnessCost_eq_of_prefix (y := g) (fun i hle => seen r i
        (lt_of_le_of_lt (((W).speaker r).out_strictMono.monotone hle) hcut)) hkj hj).ge
    rw [(W).roughnessCost_eq_zero_of_break hc]
    exact bot_le
  · split
    · exact le_rfl
    · exact bot_le

include seen hk hd in
private theorem roughness_le :
    (W).accruedOutputs ((W).roughnessCost F) T ≤
      (W).accruedOutputs ((W).roughnessCost g) T +
        ENNReal.ofReal (TraceObjectives.roughnessDrainCap dep.rate kn.speedBound D) := by
  have ho := unifiedWorld_output_exists dep p T
  let I := fun r => range (Nat.find (ho r))
  have ht (r) (k) (h : k ∈ I r) : ((W).speaker r).out k < T :=
    not_le.mp (Nat.find_min (ho r) (mem_range.mp h))
  rw [World.accruedOutputs_eq_sum _ _ ho, World.accruedOutputs_eq_sum _ _ ho]
  refine (mul_le_mul_right (sum_le_sum fun r _ =>
    roughness_sum_le dep la c hk p T D seen hd r (I r) (ht r)) _).trans ?_
  rw [sum_add_distrib,mul_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le)

include seen hd in
private theorem output_eq (r : Fin R) (k : ℕ) (ht : ((W).speaker r).out k < T) :
    missedAt (F r) k = missedAt (g r) k ∧
    discontinuityAt (F r) k = discontinuityAt (g r) k := by
  have hstep := output_period_le dep p r k
  have hnext : ((W).speaker r).out (k+1) < T+D := by linarith only [ht,hd,hstep]
  have he (i) (hi : i ≤ k+1) := seen r i
    (lt_of_le_of_lt (((W).speaker r).out_strictMono.monotone hi) hnext)
  refine ⟨(missedAt_congr k fun j hj => he _ (Nat.le_succ_of_le hj)).symm,?_⟩
  unfold discontinuityAt PlaysContinuously
  rw [he k (Nat.le_succ k),he (k+1) le_rfl]

/-- Total possible change after the drain. The objectives average over
speakers, so the bound charges the speed range only once. -/
def roughnessAllowance (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  c.roughness * ENNReal.ofReal (TraceObjectives.roughnessDrainCap dep.rate kn.speedBound D)

variable [Fintype H]

include hd hk in
/-- Any admissible continuation with the common history pays all the
settled charges. Extra frame crossings can only increase its cost. -/
theorem accrued_le_of_before {B : ℕ} (ha : tightHardLatencyCap dep kn ≤ D)
    (hB : T + D ≤ (W).source.handed B) {τ : Policy dep la c kn}
    (hτ : before dep la c hk B τ) :
    (W).accruedCost F c T ≤ (W).accruedCost (τ.val.plays W la) c T +
      roughnessAllowance dep c D kn := by
  let y := τ.val.plays W la
  have h (r k) (ht : ((W).speaker r).out k < T+D) : y r k = F r k :=
    CodedSolution.plays_eq_of_states (hτ.1 p) r k
      (ht.le.trans (hB.trans (handover_facts dep la c hk p B).1.ge))
  have hf := frames_le dep la c hk p T D h ha
  have ho := output_eq dep la c p T D h hd
  have hc {x z : Fin R → ℕ → ℝ≥0∞} (e : ∀ r k, ((W).speaker r).out k < T → x r k = z r k) :
      (W).accruedOutputs x T = (W).accruedOutputs z T := by
    unfold World.accruedOutputs
    congr 1
    refine sum_congr rfl fun r _ => tsum_congr fun k => ?_
    split
    · exact e _ _ ‹_›
    · rfl
  unfold World.accruedCost roughnessAllowance
  have reprice (a b x y z : ℝ≥0∞) : a + b + x + y + z = a + (b + z) + x + y := by
    ac_rfl
  conv_rhs => rw [reprice, ← mul_add]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact mul_le_mul_right (frame_sum_le _ le_rfl fun i hi => (hf i hi).1) _
  · exact mul_le_mul_right (frame_sum_le _ le_rfl fun i hi => (hf i hi).2.1) _
  · exact mul_le_mul_right (frame_sum_le _ le_rfl fun i hi => (hf i hi).2.2) _
  · exact mul_le_mul_right (roughness_le dep la c hk p T D h hd) _
  · exact mul_le_mul_right (hc fun r k ht => by rw [(ho r k ht).1]).le _
  · exact mul_le_mul_right (hc fun r k ht => by rw [(ho r k ht).2]).le _

end Path

variable [Fintype H]

private theorem prefix_le_value (T D : Time) (ht : T ≤ n)
    (hd : Real.exp maxClockLogRate / dep.rate < D) (ha : tightHardLatencyCap dep kn ≤ D) :
    (∫⁻ p, min (cap dep c L) ((unifiedWorld dep p).accruedCost
      ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la) c T /
        ENNReal.ofReal (n : ℝ)) ∂unifiedMeasure) ≤
      value dep la c L n hk (handoversThrough (AlgConfig.ofDeployment dep) (T+D)) +
        roughnessAllowance dep c D kn / ENNReal.ofReal (n : ℝ) := by
  let a := roughnessAllowance dep c D kn / ENNReal.ofReal (n : ℝ)
  have hconst : (∫⁻ _ : UnifiedSpace H R, a ∂unifiedMeasure) = a := by
    rw [lintegral_const,measure_univ,mul_one]
  unfold value
  simp only [ENNReal.iInf_add]
  refine le_iInf fun τ => le_iInf fun hτ => ?_
  change _ ≤ (∫⁻ p, clipped dep la c L n τ.val p ∂unifiedMeasure) + a
  rw [← hconst,← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun p => ?_
  have h := (accrued_le_of_before dep la c hk p T D hd ha (cutoff_time dep p (T+D)) hτ).trans
    (add_le_add (World.accruedCost_monotone _ _ _ ht) le_rfl)
  have hr := ENNReal.div_le_div_right h (ENNReal.ofReal (n : ℝ))
  rw [ENNReal.add_div] at hr
  unfold clipped
  rw [← min_add_add_right]
  exact min_le_min le_self_add hr

/-- After a deterministic number of sender decisions the only possible
saving on this horizon comes from the unresolved roughness term. -/
theorem remainingLoss_le_drain (D : Time) (hd : Real.exp maxClockLogRate / dep.rate < D)
    (ha : tightHardLatencyCap dep kn ≤ D) :
    remainingLoss dep la c L n hk (handoversThrough (AlgConfig.ofDeployment dep) (n+D)) ≤
      roughnessAllowance dep c D kn / ENNReal.ofReal (n : ℝ) :=
  tsub_le_iff_left.mpr (prefix_le_value dep la c L n hk n D le_rfl hd ha)

omit [Fintype H] [DecidableEq H] in
private theorem allowance_tendsto (kn : TightKnobs ℝ) (hn : 0 < n) :
    Tendsto (fun D : Time => roughnessAllowance dep c D kn / ENNReal.ofReal (n : ℝ))
      atTop (𝓝 0) := by
  have hr : Tendsto (fun D : Time => TraceObjectives.roughnessDrainCap dep.rate kn.speedBound D)
      atTop (𝓝 0) := by
    simp_rw [drain_cap_real,sub_eq_add_neg]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ tendsto_id)
  have he := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto 0).comp hr)
    (a := (c.roughness : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
  have hp := (ENNReal.ofReal_pos.mpr (show 0 < (n : ℝ) by exact_mod_cast hn)).ne'
  simpa [roughnessAllowance,Function.comp_def] using ENNReal.Tendsto.div_const he (Or.inr hp)

/-- The finite bound recovers convergence even if the continuation
changes with the cutoff. At time zero every policy pays the same bill. -/
theorem price_eq_iSup_value :
    price dep la c L n (unifiedTightSolution dep la c kn) =
      ⨆ i, value dep la c L n hk i := by
  refine le_antisymm ?_ (iSup_le fun i => (value_order dep la c L n hk i).2.2.2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans ?_ (le_iSup (value dep la c L 0 hk) 0)
    refine le_iInf fun τ => le_iInf fun _ => lintegral_mono fun p => ?_
    simp only [clipped,rate,Nat.cast_zero,
      accruedCost_zero_eq_preCaptureCost dep la c p _
        (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg).carriesFrames,
      accruedCost_zero_eq_preCaptureCost dep la c p τ.val τ.property.carriesFrames,le_refl]
  rw [← add_zero (⨆ i, value dep la c L n hk i)]
  refine ge_of_tendsto (tendsto_const_nhds.add (allowance_tendsto dep c n kn hn)) ?_
  filter_upwards [eventually_gt_atTop (Real.exp maxClockLogRate / dep.rate),
    eventually_ge_atTop (tightHardLatencyCap dep kn)] with D hd ha
  exact (tsub_le_iff_left.mp (remainingLoss_le_drain dep la c L n hk D hd ha)).trans
    (add_le_add (le_iSup _ _) le_rfl)

/-! ## A finite number of decisions at each horizon -/

/-- Score up to `n - D`, normalize by `n`, and include decisions only
through `n`. The overflow on the full horizon covers the shorter one. -/
private theorem lagged_le (hn : 0 < n) (D : Time) (hd : Real.exp maxClockLogRate / dep.rate < D)
    (ha : tightHardLatencyCap dep kn ≤ D) :
    let σ := unifiedTightSolution dep la c kn
    (∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) la) c (n-D)
      ∂unifiedMeasure) / ENNReal.ofReal (n : ℝ) ≤
      value dep la c L n hk (handoversThrough (AlgConfig.ofDeployment dep) n) +
        excess dep la c L n σ + roughnessAllowance dep c D kn / ENNReal.ofReal (n : ℝ) := by
  intro σ
  have ht : (n : ℝ) - D ≤ n :=
    sub_le_self _ ((div_pos (Real.exp_pos _) dep.rate_pos).le.trans hd.le)
  have hp := prefix_le_value dep la c L n hk (n-D) D ht hd ha
  rw [sub_add_cancel] at hp
  rw [add_right_comm]
  refine le_trans ?_ (add_le_add hp le_rfl)
  have hm := (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg).measurableAccrued
  have hi : (ENNReal.ofReal (n : ℝ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by exact_mod_cast hn)).ne'
  unfold excess
  rw [← lintegral_add_left (measurable_const.min ((hm (n-D)).div_const _)),
    div_eq_mul_inv,← lintegral_mul_const' _ _ hi]
  refine lintegral_mono fun p => ?_
  rw [← div_eq_mul_inv]
  generalize hx : (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) la)
    c (n-D) / ENNReal.ofReal (n : ℝ) = x
  have hxy : x ≤ rate dep la c n σ p := hx.ge.trans
    (ENNReal.div_le_div_right (World.accruedCost_monotone _ _ _ ht) _)
  rcases le_total (cap dep c L) x with h|h
  · rw [min_eq_left h,add_tsub_cancel_of_le (h.trans hxy)]
    exact hxy
  rw [min_eq_right h]
  exact le_self_add

/-- The comparison needs no decisions beyond the horizon in the long
run. This is an identity of limit superiors. It does not discard the
boundary cost at any particular finite horizon. -/
theorem avg_eq_prefix :
    let σ := unifiedTightSolution dep la c kn
    σ.avgExpectedCost unifiedMeasure (unifiedWorld dep) la c =
      limsup (fun k => value dep la c L k hk (handoversThrough (AlgConfig.ofDeployment dep) k) +
        excess dep la c L k σ) atTop := by
  intro σ
  refine le_antisymm ?_ ?_
  · obtain ⟨D,hD⟩ := exists_gt (max (Real.exp maxClockLogRate / dep.rate)
      (tightHardLatencyCap dep kn))
    obtain ⟨hd,ha⟩ := max_lt_iff.mp hD
    let A := fun t => ∫⁻ p, (unifiedWorld dep p).accruedCost
      (σ.plays (unifiedWorld dep p) la) c (t-D) ∂unifiedMeasure
    have hm : Monotone A := fun _ _ h =>
      lintegral_mono fun _ => World.accruedCost_monotone _ _ _ (sub_le_sub h le_rfl)
    have h0 := (div_pos (Real.exp_pos _) dep.rate_pos).le.trans hd.le
    refine (longRun_le_of_shift (b := A) h0
      (fun t => by simp only [A,add_sub_cancel_right,le_refl])).trans ?_
    rw [Streaming.longRun_eq_nat hm]
    have hv : Tendsto (fun k : ℕ => roughnessAllowance dep c D kn / ENNReal.ofReal (k : ℝ))
        atTop (𝓝 0) := by
      have hfin : roughnessAllowance dep c D kn ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      simpa using ENNReal.Tendsto.const_div
        (ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop) (Or.inr hfin)
    refine le_trans (limsup_le_limsup ((eventually_gt_atTop (0 : ℕ)).mono fun k hk' =>
      lagged_le dep la c L k hk hk' D hd ha.le)) ?_
    exact (limsup_add_le_of_nat _ _).trans_eq (by rw [hv.limsup_eq,add_zero])
  · rw [avg_eq dep la c kn.speedBound L
      (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)]
    exact limsup_le_limsup (Eventually.of_forall fun k =>
      add_le_add (value_order dep la c L k hk _).2.2.2 le_rfl)

/-- Fix the initial information and all prescriptions up to the scoring
horizon. These are differences of expected rates at one common cap. -/
def decisionLosses (sender : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    ∑ b ∈ range (handoversThrough (AlgConfig.ofDeployment dep) n),
      (sender b + betweenLoss dep la c L n hk b)

theorem decisionLosses_le_forecasts
    (f : (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j) :
    decisionLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
    decisionLosses dep la c L n hk (fun j => senderCharge dep la c L n hk j (f j)) :=
  add_le_add le_rfl (sum_le_sum fun j _ =>
    add_le_add (senderLoss_le_charge dep la c L n hk j (f j)) le_rfl)

/-- At a fixed cap the comparison pays the entire playback excess. -/
def prefixLosses (sender : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  decisionLosses dep la c L n hk sender +
    excess dep la c L n (unifiedTightSolution dep la c kn)

theorem excess_le_prefix {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => prefixLosses dep la c L k hk (senderLoss dep la c L k hk)) atTop := by
  rw [tsub_le_iff_left,avg_eq_prefix dep la c L hk]
  have h := (le_max_right _ _).trans (floor_le_leastExpectedCost dep la c kn.speedBound L hτ)
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans (add_le_add h le_rfl))
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
  dsimp only [prefixLosses,decisionLosses]
  rw [← add_assoc,← add_assoc,telescope]

/-- Only finitely many local forecast charges per horizon are required.
No summability of the forecast errors over the infinite future is needed. -/
theorem excess_le_prefix_forecasts
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => prefixLosses dep la c L k hk
      (fun j => senderCharge dep la c L k hk j (f k j))) atTop :=
  (excess_le_prefix dep la c L hk hτ).trans (limsup_le_limsup (Eventually.of_forall fun k =>
    add_le_add (decisionLosses_le_forecasts dep la c L k hk (f k)) le_rfl))

/-! ## Exact accounting for a fixed horizon -/

/-- The whole sequence of handover decisions for one accrual horizon.
Each term is a difference of *rates* with the same denominator. The
infinite sum is taken before the long-run limit. -/
def allLosses (sender : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  initialLoss dep la c L n hk +
    (∑' j, (sender j + betweenLoss dep la c L n hk j)) +
    excess dep la c L n (unifiedTightSolution dep la c kn)

/-- Exact full-prior identity with the terminal loss eliminated. -/
theorem allLosses_balance :
    let σ := unifiedTightSolution dep la c kn
    price dep la c L n σ + excess dep la c L n σ =
      root dep la c kn.speedBound L n +
        allLosses dep la c L n hk (senderLoss dep la c L n hk) := by
  dsimp only [allLosses]
  rw [← add_assoc,← add_assoc,ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup,
    price_eq_iSup_value dep la c L n hk]
  simp_rw [telescope]

/-- The exact comparison to the best admissible capped prefix is no
larger than the playback price minus the physical arrival bound. -/
theorem allLosses_le_arrival_gap :
    allLosses dep la c L n hk (senderLoss dep la c L n hk) ≤
      price dep la c L n (unifiedTightSolution dep la c kn) +
        excess dep la c L n (unifiedTightSolution dep la c kn) -
        (∫⁻ p, Arrival.prefixRate dep p la c n kn.speedBound ∂unifiedMeasure) := by
  have h := arrival_le_root dep la c kn.speedBound L n hk.speedBound_nonneg hk.speedBound_lt_one
  have fin : root dep la c kn.speedBound L n ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) ((root_le dep la c _ L n
      (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)).trans (price_le_cap ..))
  rw [allLosses_balance dep la c L n hk]
  exact le_trans (ENNReal.add_sub_cancel_left fin).ge (tsub_le_tsub le_rfl h)

/-- Full-prior bound with no terminal remainder and no assumption
about a learned predictor's accuracy. The initial policy restriction,
intervening decisions, estimation errors and clipping tail remain
explicit. Use the paired Bayes readouts to recover the exact sender
terms by `senderCharge_bayes`. -/
theorem excess_le_all_forecasts
    (f : ℕ → (j : ℕ) → Policy dep la c kn → Policy dep la c kn → Prediction dep la c hk j)
    {τ : CodedSolution H R M} (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    limsup (fun k => allLosses dep la c L k hk
      (fun j => senderCharge dep la c L k hk j (f k j))) atTop := by
  rw [tsub_le_iff_left,avg_eq dep la c kn.speedBound L
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg)]
  have h := (le_max_right _ _).trans (floor_le_leastExpectedCost dep la c kn.speedBound L hτ)
  refine le_trans ?_ ((limsup_add_le_of_nat _ _).trans (add_le_add h le_rfl))
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
  rw [allLosses_balance dep la c L k hk]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (tsum_le_tsum fun j => add_le_add
      (senderLoss_le_charge dep la c L k hk j (f k j)) le_rfl)) le_rfl)

end Unisono.Solutions.Tight.Bellman
