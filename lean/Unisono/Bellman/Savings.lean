-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightService
public import Unisono.Solutions.Adaptive.UnifiedTightInputLoss

/-!
# Expected credit for accepted playback

Charge every output to silence once. Return its price if the receiver's
checks accept it. Before passing to a rate, deduct the whole-frame
restart allowance and all five remaining costs on the same prefix.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop]
  [DecidableEq H] [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "S" => unifiedTightSolution dep la c kn
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "W" => unifiedWorld dep

/-- Only accepted requests earn credit, even following a gap. -/
def acceptedCredit (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  c.missed * (W p).accruedOutputs
    (fun r k => ((1 - (outputCheck dep la c hk p r k).minimum : ℕ) : ℝ≥0∞)) T

/-- A completed gap can skip more source frames than the number of
silent outputs. Account for the integer cap only at the restart. -/
def playbackDebit (kn : TightKnobs ℝ) (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := W p
  nonMissPrefix dep la c T p kn + c.missed * w.accruedOutputs
    (fun r k => extraCapAt dep w r ((unifiedTightSolution dep la c kn).plays w la r) k) T

omit [Fintype H] in
private theorem silence_eq (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((Z).plays (W p) la) c T =
      c.missed * (W p).accruedOutputs (fun _ _ => 1) T := by
  have h : (Z).plays (W p) la = fun _ _ => none :=
    funext fun r => funext fun k => CodedSolution.silence_plays_eq_none _ _ r k
  rw [h,world_accruedCost_none_eq]

theorem cost_add_credit_le (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((S).plays (W p) la) c T + acceptedCredit dep la c hk T p ≤
      (W p).accruedCost ((Z).plays (W p) la) c T + playbackDebit dep la c kn T p := by
  let w := W p
  let f := (S).plays w la
  have h : w.accruedCost f c T = nonMissPrefix dep la c T p kn +
      c.missed * w.accruedOutputs (fun r k => missedAt (f r) k) T := by
    dsimp only [World.accruedCost, nonMissPrefix, w, f]
    rw [add_right_comm]
  rw [h,silence_eq,playbackDebit,acceptedCredit,add_assoc,add_left_comm
    ((c.missed : ℝ≥0∞) * _), ← mul_add, ← mul_add]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  have ho := unifiedWorld_output_exists dep p T
  simp only [w, World.accruedOutputs_eq_sum _ _ ho, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => sum_le_sum fun k _ => ?_) _
  have hm := (missedAt_input_bounds dep la c hk p r k).2
  change missedAt (f r) k ≤ (outputCheck dep la c hk p r k).minimum +
    extraCapAt dep (W p) r (f r) k at hm
  have ht := InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k)
  norm_cast
  dsimp only [f, w] at hm ⊢
  split at ht <;> omega

def silencePrefix (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, (W p).accruedCost ((Z).plays (W p) la) c T ∂unifiedMeasure

def earned (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, acceptedCredit dep la c hk T p ∂unifiedMeasure

def charged (kn : TightKnobs ℝ) (T : Time) : ℝ≥0∞ :=
  ∫⁻ p, playbackDebit dep la c kn T p ∂unifiedMeasure

omit [Fintype H] in
private theorem silencePrefix_finite (T : Time) : silencePrefix dep la c T ≠ ⊤ := by
  intro ht
  apply (unified_silence_avgExpectedCost_lt_top dep la c).ne
  change limsup (fun t => silencePrefix dep la c t / ENNReal.ofReal t) atTop = ⊤
  refine (limsup_congr (v := fun _ => ⊤) ?_).trans (limsup_const ⊤)
  filter_upwards [eventually_ge_atTop T] with t h
  have hle : silencePrefix dep la c T ≤ silencePrefix dep la c t :=
    lintegral_mono fun p => (W p).accruedCost_monotone _ c h
  rw [ht] at hle
  rw [top_unique hle, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

private theorem earned_le (T : Time) :
    earned dep la c hk T ≤ silencePrefix dep la c T := by
  refine lintegral_mono fun p => ?_
  rw [silence_eq]
  have ho := unifiedWorld_output_exists dep p T
  simp only [acceptedCredit, World.accruedOutputs_eq_sum _ _ ho]
  refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun r _ =>
    sum_le_sum fun k _ => ?_) _) _
  exact_mod_cast Nat.sub_le 1 _

/-- One full-prior upper rate. The three expectations always use
the same horizon. The difference is nonnegative before truncation. -/
def jointRate : ℝ≥0∞ :=
  longRun fun T => silencePrefix dep la c T + charged dep la c kn T - earned dep la c hk T

theorem controller_le_jointRate :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ jointRate dep la c hk := by
  unfold CodedSolution.avgExpectedCost jointRate longRun
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  apply ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top
    (silencePrefix_finite dep la c t) (earned_le dep la c hk t))
  unfold earned silencePrefix charged
  rw [← lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
    hk.speedBound_nonneg).measurableAccrued t),
    ← lintegral_add_left ((unified_silence_unifiedCompared dep la c
      kn.speedBound).measurableAccrued t)]
  exact lintegral_mono (cost_add_credit_le dep la c hk t)

/-- Only sustained net gains count. The charge includes skipped
samples, interruptions, synchronization, latency, tracking and roughness. -/
def savingsMargin : ℝ≥0∞ :=
  liminf (fun t => (earned dep la c hk t - charged dep la c kn t) /
    ENNReal.ofReal t) atTop

omit pop in
private theorem restored {s p d : ℝ≥0∞} (hp : p ≤ s) (hd : d ≤ p) :
    (s + d - p) + (p - d) ≤ s := by
  have h : s + d = (s - (p - d)) + p := by
    calc
      _ = (s - (p - d) + (p - d)) + d := by
        rw [tsub_add_cancel_of_le ((tsub_le_self ..).trans hp)]
      _ = _ := by rw [add_assoc, tsub_add_cancel_of_le hd]
  rw [h]
  exact (add_le_add (tsub_le_iff_right.mpr le_rfl) le_rfl).trans
    (tsub_add_cancel_of_le ((tsub_le_self ..).trans hp)).le

/-- Every strictly smaller rate than the net margin can be deducted
from average silence. No convergence assumption on any of the six
components, nor interchange of time limit and prior integral. -/
theorem jointRate_add_le {q : ℝ≥0∞} (hq : q < savingsMargin dep la c hk) :
    jointRate dep la c hk + q ≤ (Z).avgExpectedCost unifiedMeasure (W) la c := by
  unfold jointRate CodedSolution.avgExpectedCost longRun
  rw [← limsup_add_const atTop _ _ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))]
  have he : ∀ᶠ t in atTop,
      q < (earned dep la c hk t - charged dep la c kn t) / ENNReal.ofReal t :=
    (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp le_rfl q hq
  refine limsup_le_limsup ?_
  filter_upwards [he] with t ht
  have hd : charged dep la c kn t ≤ earned dep la c hk t := by
    by_contra! h
    rw [tsub_eq_zero_of_le h.le, ENNReal.zero_div] at ht
    exact (not_lt_of_ge zero_le) ht
  refine (add_le_add le_rfl ht.le).trans ?_
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (restored (earned_le dep la c hk t) hd) _

/-- Sufficient test for the stronger comparison with the smaller of
the two silence costs. Establishing a positive margin from the prior
and deployment inputs alone is a separate, open obligation. -/
theorem below_silence_of_margin (hR : 0 < R)
    (h : ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp maxClockLogRate) -
      ENNReal.ofReal ((c.missed : ℝ) * dep.rate * Real.exp (-maxClockLogRate)) <
        savingsMargin dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c := by
  obtain ⟨q, hq, hq'⟩ := exists_between h
  refine lt_of_le_of_lt (controller_le_jointRate dep la c hk) ?_
  refine lt_of_lt_of_le ?_ (unified_silence_leastExpectedCost_ge dep la c hR)
  by_contra! hb
  apply hq.not_ge
  apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
  rw [add_comm]
  exact (add_le_add hb le_rfl).trans ((jointRate_add_le dep la c hk hq').trans
    (unified_silence_avgExpectedCost_le dep la c))

end Unisono.Solutions.Tight.Bellman
