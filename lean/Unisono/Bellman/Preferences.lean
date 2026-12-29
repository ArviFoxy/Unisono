-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.FirstLate

/-!
# Listening preferences and proved coverage

The proposed target is just a set of prices. A separate comparison
uses only a lower bound on the price of a break in seconds of missed
audio. It applies to other target shapes and to parts of the target.
The controller still receives all six original weights on every run.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_const_mul_le)

/-- Extra price of one interruption, in seconds of missed audio at
the nominal rate. Only used with positive miss price and rate. -/
def breakSeconds (rate : ℝ) (c : Weights) : ℝ :=
  c.discontinuities / (rate * (c.missed : ℝ))

private theorem breakSeconds_mul {rate : ℝ} (hf : 0 < rate) (c : Weights) :
    breakSeconds rate c * rate = c.discontinuities / (c.missed : ℝ) := by
  rw [breakSeconds,mul_comm rate,div_mul_eq_div_div,div_mul_cancel₀ _ hf.ne']

/-- Initial reference amounts for the target in the README. All times
are in seconds. The speed derivative has units of inverse seconds. -/
structure ListeningReferences where
  delay : ℝ
  targetError : ℝ
  spread : ℝ
  speedDerivative : ℝ
  gap : ℝ
  breakMin : ℝ
  breakMax : ℝ
  shortInterval : ℝ
  longInterval : ℝ
  delay_pos : 0 < delay
  error_pos : 0 < targetError
  spread_pos : 0 < spread
  derivative_pos : 0 < speedDerivative
  gap_pos : 0 < gap
  break_pos : 0 < breakMin
  ordered : breakMin ≤ breakMax
  below_silence : gap + breakMax < shortInterval
  room : 3 * shortInterval ≤ longInterval

namespace ListeningReferences

variable (t : ListeningReferences) {rate : ℝ}

/-- A provisional projective polytope. Each inequality prices a
physical reference amount. No hyperprior or controller knob occurs. -/
def target (rate : ℝ) : Set Weights := {c |
  let M := rate * (c.missed : ℝ)
  let B := breakSeconds rate c
  let L := (c.latency : ℝ) * t.delay / M
  let T := (c.tracking : ℝ) * t.targetError^2 / M
  let S := (c.sync : ℝ) * t.spread^2 / M
  let W := (c.roughness : ℝ) * t.speedDerivative^2 / M
  let low := (t.gap + B) / t.longInterval
  0 < (c.missed : ℝ) ∧ B ∈ Set.Icc t.breakMin t.breakMax ∧
    low ≤ L+T ∧ max low L ≤ S ∧ max low L ≤ W ∧
    L+T+S+W ≤ (t.gap + B) / t.shortInterval}

/-- Every proposed break price is represented, including both endpoints.
The timing budget can be split arbitrarily between delay and tracking. -/
theorem realize (hf : 0 < rate) {b x : ℝ} (hb : b ∈ Set.Icc t.breakMin t.breakMax)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c ∈ t.target rate, breakSeconds rate c = b ∧
      (c.latency : ℝ) * t.delay = x * ((c.latency : ℝ) * t.delay +
        (c.tracking : ℝ) * t.targetError^2) := by
  have hp := t.break_pos.trans_le hb.1
  have hg := add_pos t.gap_pos hp
  have hs : 0 < t.shortInterval :=
    hg.trans_le ((add_le_add le_rfl hb.2).trans t.below_silence.le)
  have hl : 0 < t.longInterval := (by positivity : 0 < 3 * t.shortInterval).trans_le t.room
  let p := (t.gap + b) / t.longInterval
  have h₀ : 0 ≤ p := (div_pos hg hl).le
  have budget : p + p + p ≤ (t.gap+b) / t.shortInterval := by
    rw [show p+p+p = 3*(t.gap+b)/t.longInterval by unfold p; ring,
      div_le_div_iff₀ hl hs]
    linarith only [mul_le_mul_of_nonneg_left t.room hg.le]
  let price (z scale : ℝ) := (z / scale).toNNReal
  have unit (z s : ℝ) (hz : 0 ≤ z) (hs : 0 < s) : (price z s : ℝ)*s = z := by
    rw [show (price z s : ℝ) = z/s from Real.coe_toNNReal _ (div_nonneg hz hs.le),
      div_mul_cancel₀ _ hs.ne']
  let c : Weights :=
    { missed := price 1 rate, discontinuities := b.toNNReal
      latency := price (x*p) t.delay, tracking := price ((1-x)*p) (t.targetError^2)
      sync := price p (t.spread^2), roughness := price p (t.speedDerivative^2) }
  have hm : rate * (c.missed : ℝ) = 1 := (mul_comm ..).trans (unit _ _ zero_le_one hf)
  have he : breakSeconds rate c = b := by
    rw [breakSeconds,hm,div_one]
    exact Real.coe_toNNReal _ hp.le
  have hl' := unit _ _ (mul_nonneg hx.1 h₀) t.delay_pos
  have ht := unit _ _ (mul_nonneg (sub_nonneg.mpr hx.2) h₀) (sq_pos_of_pos t.error_pos)
  have hsum : x*p+(1-x)*p = p := by ring
  refine ⟨c,?_,he,?_⟩
  · change 0 < (c.missed : ℝ) ∧ _
    refine ⟨pos_of_mul_pos_right (hm.symm ▸ zero_lt_one) hf.le,?_⟩
    simp only [he,hm,div_one]
    change b ∈ _ ∧ p ≤ _ ∧ _ ∧ _ ∧ _
    dsimp only [c]
    rw [hl',ht,hsum,unit _ _ h₀ (sq_pos_of_pos t.spread_pos),
      unit _ _ h₀ (sq_pos_of_pos t.derivative_pos)]
    have hu := max_le le_rfl (mul_le_of_le_one_left h₀ hx.2)
    exact ⟨hb,le_rfl,hu,hu,budget⟩
  · dsimp only [c]
    rw [hl',ht,hsum]

/-- Exactly when the start allowance is at most j throughout the target.
The cache and timing checks may further reduce the actual number. -/
theorem start_coverage_iff (hf : 0 < rate) {block j : ℕ} (hj : 0 < j) :
    (∀ c ∈ t.target rate, commandStartCapacity (c.missed : ℝ) c.discontinuities block ≤ j) ↔
      block ≤ 2*j ∨ ((block+1-2*j : ℕ) : ℝ) ≤ t.breakMin * rate := by
  have equiv (c : Weights) (hc : c ∈ t.target rate) :
      commandStartCapacity (c.missed : ℝ) c.discontinuities block ≤ j ↔
        block ≤ 2*j ∨ ((block+1-2*j : ℕ) : ℝ) ≤ breakSeconds rate c * rate := by
    rw [commandStartCapacity_le_iff hc.1 hj,breakSeconds_mul hf,le_div_iff₀ hc.1]
  constructor
  · intro h
    obtain ⟨c,hc,hb,_⟩ := t.realize hf (Set.left_mem_Icc.mpr t.ordered)
      (Set.left_mem_Icc.mpr zero_le_one)
    rw [← hb]
    exact (equiv c hc).mp (h c hc)
  · intro h c hc
    exact (equiv c hc).mpr (h.imp_right fun hh =>
      hh.trans (mul_le_mul_of_nonneg_right hc.2.1.1 hf.le))

end ListeningReferences

namespace Callback

private theorem fewer_starts {m d x : ℝ} (hm : 0 < m) (h : x ≤ d/m) (n : ℕ) :
    commandStartCapacity m d n ≤ commandStartCapacity 1 x n := by
  by_cases hn : n = 0
  · simp only [hn,commandStartCapacity, Nat.zero_min,le_rfl]
  have hj : 0 < commandStartCapacity 1 x n :=
    lt_min (Nat.pos_of_ne_zero hn) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  rw [commandStartCapacity_le_iff hm hj]
  refine ((commandStartCapacity_le_iff zero_lt_one hj).mp le_rfl).imp_right fun he => ?_
  rw [mul_one] at he
  exact (le_div_iff₀ hm).mp (he.trans h)

private theorem fewer_stops {m d x : ℝ} (hm : 0 < m) (h : x ≤ d/m) (n : ℕ) :
    refreshCapacity m d n ≤ refreshCapacity 1 x n := by
  have later : waitsOnRepeat 1 x n → waitsOnRepeat m d n := by
    change (decide ((1 : ℝ) < x) && decide (((n-1 : ℕ) : ℝ)*1 ≤ x)) = true →
      (decide (m < d) && decide (((n-1 : ℕ) : ℝ)*m ≤ d)) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq,mul_one]
    exact fun z => ⟨(one_lt_div hm).mp (z.1.trans_le h),(le_div_iff₀ hm).mp (z.2.trans h)⟩
  unfold refreshCapacity
  by_cases hx : waitsOnRepeat 1 x n
  · rw [ite_eq_left hx,ite_eq_left (later hx)]
  rw [ite_eq_right hx]
  split
  · exact min_le_right ..
  · exact le_rfl

set_option linter.concreteInstances false

variable [pop : WorldPrior ℝ]

/-- At a fixed device, the *allowance* for interruptions can only fall
as the relative price of breaks increases. No ordering of the actual
playbacks is assumed. One miss is the unit of account on the right. -/
theorem interruptionLimit_of_ratio {m d x rate : ℝ} (hm : 0 < m) (h : x ≤ d/m)
    (hf : 0 < rate) (lead : ℝ) (block : ℕ) (pause : ℝ) :
    interruptionLimit m d rate lead block pause ≤ interruptionLimit 1 x rate lead block pause := by
  let tick := rate * Real.exp maxClockLogRateK / (block : ℝ)
  have ht : 0 ≤ tick := div_nonneg (mul_nonneg hf.le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  exact min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fewer_stops hm h block)) ht)
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fewer_starts hm h block)) ht)
      (le_refl (firstLateLimit rate lead block pause)))

variable {H : Type} {R : ℕ} [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

/-- Same receiver and device formula as in the evaluator. Each speaker
keeps its own callback size and request lead. -/
def regionLimit (b : ℝ) (a : Fin R → ℝ) : ℝ :=
  speakerMean fun i => interruptionLimit 1 (b * dep.rate) dep.rate
    (dep.speakerLead i) ((AlgConfig.ofDeployment dep).outBlock i) (a i)

variable [Fintype H] {a : Fin R → ℝ}
  (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

include hk ha in
/-- Use this on any region or subregion with this lower price. The
result concerns the actual discontinuities under the entire prior,
including device erasures. Only the contract and prices are restricted. -/
theorem interruption_rate_of_break_floor (hR : 0 < R) {b : ℝ}
    (hm : 0 < (c.missed : ℝ)) (hb : b ≤ breakSeconds dep.rate c) :
    longRun (fun t => ∫⁻ q, interruptionCount dep la c kn t q ∂unifiedMeasure) ≤
      ENNReal.ofReal (regionLimit dep b a) := by
  refine (interruption_rate dep la c hk ha hR).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := mul_le_mul_of_nonneg_right hb dep.rate_pos.le
  rw [breakSeconds_mul dep.rate_pos] at h
  unfold meanInterruptions regionLimit speakerMean
  rw [foldl_sum_finRange,foldl_sum_finRange]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    interruptionLimit_of_ratio hm h dep.rate_pos _ _ _) (Nat.cast_nonneg R)

include hk ha in
/-- The target supplies a break floor. The bound holds even when the
receiver acts differently at every point of the target. -/
theorem interruption_rate_on_target (hR : 0 < R) (t : ListeningReferences)
    (hc : c ∈ t.target dep.rate) :
    longRun (fun T => ∫⁻ q, interruptionCount dep la c kn T q ∂unifiedMeasure) ≤
      ENNReal.ofReal (regionLimit dep t.breakMin a) :=
  interruption_rate_of_break_floor dep la c hk ha hR hc.1 hc.2.1.1

include hk ha in
/-- Price the actual discontinuity term in the objective. Use the lower
end of the interval to count breaks and the upper end to price them.
The result scales by the nominal cost of one second of missed samples. -/
theorem interruption_charge_of_interval (hR : 0 < R) {lo hi : ℝ}
    (hm : 0 < (c.missed : ℝ)) (hb : breakSeconds dep.rate c ∈ Set.Icc lo hi) :
    longRun (fun T => ∫⁻ q, (c.discontinuities : ℝ≥0∞) *
        interruptionCount dep la c kn T q ∂unifiedMeasure) ≤
      ENNReal.ofReal (dep.rate * c.missed) *
        (ENNReal.ofReal hi * ENNReal.ofReal (regionLimit dep lo a)) := by
  have hp := mul_pos dep.rate_pos hm
  have price : (c.discontinuities : ℝ≥0∞) ≤
      ENNReal.ofReal (dep.rate * c.missed) * ENNReal.ofReal hi := by
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_coe_nnreal, mul_comm]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mp hb.2)
  simp only [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [← mul_assoc]
  refine (longRun_const_mul_le ENNReal.coe_ne_top _).trans ?_
  exact (mul_le_mul_right (interruption_rate_of_break_floor dep la c hk ha hR hm hb.1) _).trans
    (mul_le_mul_left price _)

include hk ha in
/-- Cover the entire target using two price intervals. At the dividing
price either bound is valid. A split is useful when a higher price
rules out starts allowed at the lower end of the target. -/
theorem interruption_charge_on_target (hR : 0 < R) (t : ListeningReferences)
    (hc : c ∈ t.target dep.rate) (cut : ℝ) :
    longRun (fun T => ∫⁻ q, (c.discontinuities : ℝ≥0∞) *
        interruptionCount dep la c kn T q ∂unifiedMeasure) ≤
      ENNReal.ofReal (dep.rate * c.missed) * max
        (ENNReal.ofReal cut * ENNReal.ofReal (regionLimit dep t.breakMin a))
        (ENNReal.ofReal t.breakMax * ENNReal.ofReal (regionLimit dep cut a)) := by
  rcases le_total (breakSeconds dep.rate c) cut with h | h
  · exact (interruption_charge_of_interval dep la c hk ha hR hc.1 ⟨hc.2.1.1,h⟩).trans
      (mul_le_mul_right (le_max_left ..) _)
  exact (interruption_charge_of_interval dep la c hk ha hR hc.1 ⟨h,hc.2.1.2⟩).trans
    (mul_le_mul_right (le_max_right ..) _)

end Callback
end Unisono.Solutions.Tight.Bellman
