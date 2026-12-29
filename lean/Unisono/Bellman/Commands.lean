-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Availability

/-!
# Predicting the receiver's service cost from its local commands

Predict the next proposed mute separately after play and after silence.
The prediction uses only past commands. Reconcile requested silence
with actual device lateness on the same slot, without assuming that
the two events are independent.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive (playAt playAt_mem block_le askedNext_monotone askedNext_succ_of_asked
  asked_step_views)
open Unisono.Solutions.Adaptive.Unified (measurable_codedStates_of_world unifiedWorld_measurableWorld)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

set_option linter.concreteInstances false

namespace CommandRisk

variable (mass : ℕ) (x : ℕ → Bool)

/-- x k is the previous command at slot k. The update sees command k
only after returning the prediction for that slot. -/
def history : ℕ → CommandRisk ℝ
  | 0 => .init
  | k+1 => (history k).observe mass (x k) (!x (k+1))

def forecast (m : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, (history mass x k).price m (x k)

theorem update_mem {p y : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    p + (y-p) / (mass+1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < (mass+1 : ℝ) := by positivity
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    linarith only [hy.1,mul_nonneg hp.1 (Nat.cast_nonneg (α := ℝ) mass)]
  · rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    linarith only [hy.2,mul_nonneg (sub_nonneg.mpr hp.2) (Nat.cast_nonneg (α := ℝ) mass)]

theorem history_mem (k : ℕ) :
    (history mass x k).afterPlay ∈ Set.Icc (0 : ℝ) 1 ∧
    (history mass x k).afterMute ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => exact ⟨⟨le_rfl,zero_le_one⟩,⟨zero_le_one,le_rfl⟩⟩
  | succ k ih =>
    rw [history]
    have hy : (if !x (k+1) then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      split <;> exact ⟨by norm_num,by norm_num⟩
    cases x k
    · refine ⟨ih.1,?_⟩
      change _ + _ / (↑(mass+1 : ℕ) : ℝ) ∈ _
      rw [Nat.cast_add,Nat.cast_one]
      exact update_mem mass ih.2 hy
    · refine ⟨?_,ih.2⟩
      change _ + _ / (↑(mass+1 : ℕ) : ℝ) ∈ _
      rw [Nat.cast_add,Nat.cast_one]
      exact update_mem mass ih.1 hy

private def potential (m : ℝ) (q : CommandRisk ℝ) : ℝ :=
  (mass + 1 : ℝ) * (m * q.afterPlay + m * (q.afterMute - 1))

private theorem step_price (q : CommandRisk ℝ) (m : ℝ) (a b : Bool) :
    Gap.charge m b - q.price m a =
      potential mass m (q.observe mass a (!b)) - potential mass m q := by
  have he : (mass+1 : ℝ) ≠ 0 := by positivity
  have hcast : (AlgScalar.ofNat (mass+1) : ℝ) = (mass : ℝ)+1 := by
    change ((↑(mass+1 : ℕ)) : ℝ) = _
    rw [Nat.cast_add,Nat.cast_one]
  have ha (x y : ℝ) : sAdd x y = x + y := rfl
  have hs (x y : ℝ) : sSub x y = x - y := rfl
  have hd (x y : ℝ) : sDiv x y = x / y := rfl
  have hm (x y : ℝ) : sMul x y = x * y := rfl
  cases a <;> cases b <;>
    simp only [Gap.charge,price,read,observe,potential,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,ha,hs,hd,hm,hcast,show (s0 : ℝ) = 0 from rfl,
      show (s1 : ℝ) = 1 from rfl] <;> field_simp <;> ring

/-- Exact discrepancy for any sequence of commands. No hypothesis of
independent transitions, stationarity or successful clock admission. -/
theorem balance (m : ℝ) (K : ℕ) :
    Gap.paid m K x - forecast mass x m K =
      (mass + 1 : ℝ) * (m * (history mass x K).afterPlay +
        m * ((history mass x K).afterMute - 1)) := by
  let v k := potential mass m (history mass x k)
  have h (k : ℕ) : Gap.charge m (x (k+1)) -
      (history mass x k).price m (x k) = v (k+1) - v k :=
    step_price mass _ m _ _
  rw [Gap.paid, forecast, ← sum_sub_distrib,sum_congr (s₁ := range K) rfl (fun k _ => h k),
    sum_range_sub,show v 0 = 0 by change _ * (_ * (0 : ℝ) + _ * (1-1)) = _; ring,sub_zero]
  rfl

/-- The signed error stays between two fixed reserves at *every*
prefix, without a separate charge for restarts or regime changes. -/
theorem bounds {m : ℝ} (hm : 0 ≤ m) (K : ℕ) :
    Gap.paid m K x - forecast mass x m K ∈
      Set.Icc (-((mass+1 : ℝ)*m)) (commandReserve m mass) := by
  obtain ⟨hp,hs⟩ := history_mem mass x K
  rw [balance]
  change _ ∈ Set.Icc _ ((↑(mass+1 : ℕ) : ℝ) * m)
  rw [Nat.cast_add,Nat.cast_one,← mul_neg]
  have h : 0 ≤ (mass+1 : ℝ) := by positivity
  refine ⟨mul_le_mul_of_nonneg_left ?_ h,mul_le_mul_of_nonneg_left ?_ h⟩
  · linarith only [mul_nonneg hm hp.1,mul_nonneg hm hs.1]
  · exact add_le_of_le_of_nonpos (mul_le_of_le_one_right hm hp.2)
      (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hs.2))

/-- Commanded silence is the binary outcome. Compare a sequence of
predictions with the outcomes or with a second sequence of predictions. -/
def outcome (x : ℕ → Bool) (k : ℕ) : ℝ := if !x (k+1) then 1 else 0

def score (x : ℕ → Bool) (q : ℕ → CommandRisk ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, ((q k).read (x k) - outcome x k)^2

def disagreement (x : ℕ → Bool) (q b : ℕ → CommandRisk ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, ((q k).read (x k) - (b k).read (x k))^2

def distanceSq (q b : CommandRisk ℝ) : ℝ :=
  (q.afterPlay - b.afterPlay)^2 + (q.afterMute - b.afterMute)^2

def variation (b : ℕ → CommandRisk ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, (|(b (k+1)).afterPlay - (b k).afterPlay| +
    |(b (k+1)).afterMute - (b k).afterMute|)

private theorem step_score (q b : CommandRisk ℝ) (prev next : Bool) :
    let y : ℝ := if !next then 1 else 0
    let p := q.read prev
    let z := b.read prev
    (p-y)^2 + (p-z)^2 = (z-y)^2 + (p-y)^2 / (mass+1 : ℝ) +
      (mass+1 : ℝ) * (distanceSq q b - distanceSq (q.observe mass prev (!next)) b) := by
  have he : (mass+1 : ℝ) ≠ 0 := by positivity
  have hcast : (AlgScalar.ofNat (mass+1) : ℝ) = (mass : ℝ)+1 := by
    change ((↑(mass+1 : ℕ)) : ℝ) = _
    rw [Nat.cast_add,Nat.cast_one]
  have ha (x y : ℝ) : sAdd x y = x + y := rfl
  have hs (x y : ℝ) : sSub x y = x - y := rfl
  have hd (x y : ℝ) : sDiv x y = x / y := rfl
  cases prev <;>
    simp only [read,observe,distanceSq,Bool.false_eq_true,↓reduceIte,
      ha,hs,hd,hcast,show (s0 : ℝ) = 0 from rfl,show (s1 : ℝ) = 1 from rfl] <;>
    field_simp <;> ring

private theorem sum_score (b : ℕ → CommandRisk ℝ) (K : ℕ) :
    let q := history mass x
    score x q K + disagreement x q b K = score x b K + score x q K / (mass+1 : ℝ) +
      (mass+1 : ℝ) * ∑ k ∈ range K, (distanceSq (q k) (b k) -
        distanceSq (q (k+1)) (b k)) := by
  intro q
  simp only [score,disagreement,Finset.sum_div,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => step_score mass (q k) (b k) (x k) (x (k+1))

/-- A fixed reference can be chosen in hindsight. For persistence
the initial distance is zero. The discrepancy in the probabilities
then costs at most the adaptation term plus any reduction in score. -/
theorem score_balance (z : CommandRisk ℝ) (K : ℕ) :
    let q := history mass x
    let b := fun _ : ℕ => z
    score x q K + disagreement x q b K + (mass+1 : ℝ) * distanceSq (q K) z =
      score x b K + score x q K / (mass+1 : ℝ) + (mass+1 : ℝ) * distanceSq .init z := by
  intro q b
  have ht : (∑ k ∈ range K, (distanceSq (q k) z - distanceSq (q (k+1)) z)) =
      distanceSq .init z - distanceSq (q K) z := by
    let v k := distanceSq (q k) z
    change _ = v 0 - v K
    rw [← neg_sub (v K) (v 0),← sum_range_sub v,← sum_neg_distrib]
    simp only [neg_sub,v]
  rw [sum_score]
  dsimp only [q,b] at *
  rw [ht,mul_sub,add_assoc,sub_add_cancel]

theorem factor_eq (mass : ℕ) :
    (commandScoreFactor mass : ℝ) =
      2 * ((mass : ℝ) + 1) / (2 * ((mass : ℝ) + 1) - 1) := by
  change (((2 * (mass + 1) : ℕ) : ℝ) / ((2 * mass + 1 : ℕ) : ℝ)) = _
  push_cast
  congr 1
  ring

private theorem score_compare (z : CommandRisk ℝ) (K : ℕ) :
    let q := history mass x
    let b := fun _ : ℕ => z
    score x q K + disagreement x q b K ≤ score x b K + score x q K / (mass+1 : ℝ) +
        (mass+1 : ℝ) * distanceSq .init z := by
  intro q b
  rw [← score_balance]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private theorem factor_price {a d z l : ℝ} (hl : 1 ≤ l)
    (hc : a + d ≤ z + a / l) (hd : a ≤ z + d) :
    a ≤ 2*l/(2*l-1)*z := by
  have hp : 0 < l := by linarith only [hl]
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2*l-1 by linarith only [hl])]
  rw [← sub_le_iff_le_add', le_div_iff₀ hp] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hd hp.le]

/-- Persistence pays exactly once per change of the command bit.
The bound on the extra prediction error per change tends to zero
as the history mass increases. -/
theorem score_le_changes (K : ℕ) :
    score x (history mass x) K ≤ (commandScoreFactor mass : ℝ) *
      score x (fun _ => .init) K := by
  have h := score_compare mass x .init K
  simp only [show distanceSq .init .init = 0 by simp [distanceSq],mul_zero,add_zero] at h
  rw [factor_eq]
  refine factor_price (by simp) h ?_
  unfold score disagreement
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  obtain ⟨hp,hm⟩ := history_mem mass x k
  cases h₁ : x k <;> cases h₂ : x (k+1) <;>
    simp only [outcome,h₂,read,init,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,show (s0 : ℝ) = 0 from rfl,show (s1 : ℝ) = 1 from rfl] <;>
    linarith only [hp.1,hp.2,hm.1,hm.2]

/-- Completing the square relative to the constant forecast one half
avoids paying one unit per slot when the stream switches rapidly. -/
private theorem half_step {l : ℝ} (hl : 1 ≤ l) (p y : ℝ) :
    (p-y)^2 ≤ 2*l*(p-1/2)^2 + (2*l/(2*l-1))*(1/2-y)^2 := by
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by linarith only [hl])]
  linarith only [sq_nonneg ((2*l-1)*(p-1/2)-(1/2-y))]

private theorem half_price {a d k l : ℝ} (hl : 1 ≤ l)
    (hc : a + d ≤ k / 4 + a / l + l / 2)
    (hd : a ≤ 2*l*d + (2*l/(2*l-1))*(k/4)) :
    a ≤ (2*l/(2*l-1)/2) * (2*l/(2*l-1)/2) * k + l := by
  have hp : 0 < l := by linarith only [hl]
  have ht : 0 < 2*l-1 := by linarith only [hl]
  have hs : a * (2*l-1) ≤ 2*l * (k/4) + 2*l/(2*l-1)*(k/4) + l^2 := by
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp] at hc
    linarith only [hc, hd]
  rw [← mul_le_mul_iff_left₀ ht]
  refine hs.trans ?_
  have he : 2*l * (k/4) + 2*l/(2*l-1)*(k/4) =
      (2*l/(2*l-1)/2) * (2*l/(2*l-1)/2) * k * (2*l-1) := by
    field_simp
    ring
  rw [he,add_mul]
  exact add_le_add le_rfl (by linarith only [mul_le_mul_of_nonneg_left hl hp.le])

theorem score_le_half (K : ℕ) :
    let f := (commandScoreFactor mass : ℝ) / 2
    score x (history mass x) K ≤ f * f * K + (mass+1 : ℝ) := by
  intro f
  let z : CommandRisk ℝ := ⟨1/2,1/2⟩
  have hz (k : ℕ) : z.read (x k) = 1/2 := by unfold read; split <;> rfl
  have hy (k : ℕ) : (1/2 - outcome x k)^2 = 1/4 := by unfold outcome; split <;> norm_num
  have hbase : score x (fun _ => z) K = K / 4 := by
    simp only [score,hz,hy,sum_const,card_range,nsmul_eq_mul]
    ring
  have hc := score_compare mass x z K
  dsimp only at hc
  rw [hbase, show distanceSq .init z = 1/2 by
    change ((0 : ℝ)-1/2)^2 + (1-1/2)^2 = 1/2
    norm_num, mul_one_div] at hc
  unfold f
  rw [factor_eq]
  refine half_price (by simp) hc ?_
  rw [← hbase]
  simp only [score,disagreement,mul_sum,← sum_add_distrib,hz]
  exact sum_le_sum fun k _ => half_step (by simp) _ _

private theorem distance_move {q b a : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (q-a)^2 - (q-b)^2 ≤ 2 * |a-b| := by
  rw [show (q-a)^2 - (q-b)^2 = (a+b-2*q)*(a-b) by ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [ha.1,hb.1,hq.2],by linarith only [ha.2,hb.2,hq.1]⟩) (abs_nonneg _)

/-- A changing reference pays only for its movement and the initial
mismatch. A fixed mass leaves a per-slot error proportional to the
realized score divided by mass+1, even on a stationary sequence. -/
theorem score_le (b : ℕ → CommandRisk ℝ)
    (hb : ∀ k, (b k).afterPlay ∈ Set.Icc (0 : ℝ) 1 ∧ (b k).afterMute ∈ Set.Icc (0 : ℝ) 1)
    (K : ℕ) :
    let q := history mass x
    score x q K + disagreement x q b K ≤ score x b K + score x q K / (mass+1 : ℝ) +
      (mass+1 : ℝ) * (distanceSq .init (b 0) + 2 * variation b K) := by
  intro q
  let v k := distanceSq (q k) (b k)
  have ht : (∑ k ∈ range K, (v k - v (k+1))) = v 0 - v K := by
    rw [← neg_sub (v K) (v 0),← sum_range_sub v,← sum_neg_distrib]
    simp only [neg_sub]
  have h₀ : 0 ≤ v K := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [sum_score]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (add_le_add
    (ht.trans_le (sub_le_self _ h₀)) (le_refl (2 * variation b K)))
  rw [variation,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hq := history_mem mass x (k+1)
  have h₁ := distance_move hq.1 (hb k).1 (hb (k+1)).1
  have h₂ := distance_move hq.2 (hb k).2 (hb (k+1)).2
  dsimp only [v,q,distanceSq]
  linarith only [h₁,h₂]

/-- Translate disagreement into the error in the exact weighted
quantity that enters commandService. -/
theorem price_disagreement (m : ℝ) (b : ℕ → CommandRisk ℝ) (K : ℕ) :
    let q := history mass x
    (∑ k ∈ range K, ((q k).price m (x k) - (b k).price m (x k))^2) =
      m^2 * disagreement x q b K := by
  intro q
  rw [disagreement,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change (m * (q k).read (x k) - m * (b k).read (x k))^2 = _
  rw [← mul_sub,mul_pow]

end CommandRisk

namespace Gap

/-- Count a withheld command at an already late slot only once. -/
def refund (m : ℝ) (x y : ℕ → Bool) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, if !x (k+1) && !y (k+1) then m else 0

theorem mask_price (m : ℝ) (x y : ℕ → Bool) (K : ℕ) :
    paid m K x + paid m K y - refund m x y K =
      paid m K (fun k => x k && y k) := by
  unfold paid refund
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  cases hx : x (k+1) <;> cases hy : y (k+1) <;> simp [charge,hx,hy]

theorem paid_eq (m : ℝ) (z : ℕ → Bool) (K : ℕ) {x : ℕ → Bool}
    (h : ∀ k, x (k+1) = !z k) : paid m K x = optimum m z K := by
  rw [optimum,occurrences,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [h k]
  cases z k <;> simp [charge]

end Gap

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- A device property. True exactly when the preceding output could
still be supplied at its callback. -/
def timelyState (d : PlaybackDevice) := Gap.previous fun k => !callbackClosed d k

variable [Fintype H]

def requestStep (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) : ℕ :=
  Classical.choose (unifiedTightSolution_exists_asked_step dep la c hk p la r b)

/-- The position requested by the speaker host before the device deadline
check. Only the local view is passed to the receiver. -/
def commandPosition (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) : Option ℝ :=
  let b := ((W p).speaker r).blockOf k
  let n := requestStep dep la c hk p r b
  let h := dep.host r
  ((S) h (((S).states (W p) la (n+1)).views h)).plays k

/-- The preceding play/mute decision, with a silent sentinel at zero. -/
def commandState (p : UnifiedSpace H R) (r : Fin R) : ℕ → Bool
  | 0 => false
  | k+1 => (commandPosition dep la c hk p r k).isSome

theorem commandPosition_at_request (p : UnifiedSpace H R) (r : Fin R) {b k : ℕ}
    (hmem : k ∈ ((W p).speaker r).block b) :
    let w := W p
    let d := w.speaker r
    let h := dep.host r
    let n := requestStep dep la c hk p r b
    commandPosition dep la c hk p r k = (playAt
      (stepAsked (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
        (tightHostStateAt dep la c kn w la h n) ((w.clock h).read (d.asked b)) r
        (d.block b) (d.reported b)).plays k) := by
  intro w d h n
  have he := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  have hb : d.blockOf k = b :=
    le_antisymm (block_le (d.mem_blockOf k) hmem le_rfl) (block_le hmem (d.mem_blockOf k) le_rfl)
  unfold commandPosition
  rw [show ((W p).speaker r).blockOf k = b from hb]
  change ((S) (w.host r) (((S).states w la (n+1)).views (w.host r))).plays k = _
  rw [asked_step_views (S) w la (n := n) (b := b) (r := r) he.2,Function.update_self,
    unifiedTightSolution_append]
  rfl

theorem commandState_at_request (p : UnifiedSpace H R) (r : Fin R) {b k : ℕ}
    (hmem : k ∈ ((W p).speaker r).block b) :
    let w := W p
    let d := w.speaker r
    let h := dep.host r
    let n := requestStep dep la c hk p r b
    commandState dep la c hk p r (k+1) = (playAt
      (stepAsked (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
        (tightHostStateAt dep la c kn w la h n) ((w.clock h).read (d.asked b)) r
        (d.block b) (d.reported b)).plays k).isSome :=
  congrArg Option.isSome (commandPosition_at_request dep la c hk p r hmem)

/-- The transport filter never invalidates a position from this
receiver. The only difference from the issued command is a late request. -/
theorem commandPosition_played (p : UnifiedSpace H R) (r : Fin R) (k : ℕ) :
    (S).plays (W p) la r k =
      if callbackClosed ((W p).speaker r) k then none else commandPosition dep la c hk p r k := by
  let w := W p
  let d := w.speaker r
  let b := d.blockOf k
  let h := dep.host r
  let n := requestStep dep la c hk p r b
  have he := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let now := (w.clock h).read (d.asked b)
  let ls := (stepAsked (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
    (tightHostStateAt dep la c kn w la h n) now r (d.block b) (d.reported b)).plays
  have hproposed : commandPosition dep la c hk p r k = playAt ls k :=
    commandPosition_at_request dep la c hk p r (d.mem_blockOf k)
  have ha : playable la (((S).states w la n).held h) (playAt ls k) = playAt ls k := by
    cases hy : playAt ls k with
    | none => rfl
    | some x =>
      exact stepAsked_proposed_playable dep la c hk p r n now (d.block b) (d.reported b)
        (playAt_mem hy)
  have hp := unifiedTightSolution_plays_at_asked_step dep la c kn p la r
    (d.mem_blockOf k) he.1 he.2
  change (S).plays w la r k =
    if d.asked b < d.out k then playable la (((S).states w la n).held h) (playAt ls k) else none at hp
  rw [hproposed,hp,ha]
  change (if d.asked b < d.out k then playAt ls k else none) =
    if decide (d.out k ≤ d.asked b) then none else playAt ls k
  simp only [decide_eq_true_eq,← not_lt,ite_not]

theorem commandState_played (p : UnifiedSpace H R) (r : Fin R) :
    Gap.state ((S).plays (W p) la r) = fun k =>
      commandState dep la c hk p r k && timelyState ((W p).speaker r) k := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
  rw [Gap.state,commandPosition_played dep la c hk,commandState]
  change (if callbackClosed _ k then none else _).isSome =
    (_ && !callbackClosed ((W p).speaker r) k)
  cases callbackClosed ((W p).speaker r) k <;> simp

/-- Use the configured prior count in capture blocks as the observation
mass in slots. The signed estimate below allows any finite mass. -/
def commandMass (dep : Deployment H R) (kn : TightKnobs ℝ) :=
  (AlgConfig.ofDeployment dep).capBlock * kn.priorBlocks

/-- Per-command coefficient in the uniform squared-error bound.
The additive reserve disappears when divided by the horizon. -/
def commandMseLimit (mass : ℕ) : ℝ :=
  let a := (commandScoreFactor mass : ℝ) / 2
  a * a

/-- Error of the two-number predictor used in 'commandService'.
Count the issued commands at their request, before late erasures.
Only the ends of the prefix contribute an additive cost. -/
theorem commandScore_prefix (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let mass := commandMass dep kn
    let x := commandState dep la c hk p r
    CommandRisk.score x (CommandRisk.history mass x) K ≤
      commandMseLimit mass * K + (mass+1 : ℝ) :=
  CommandRisk.score_le_half _ _ _

/-- Price proposed commands. Remove only charges already covered by
compulsory lateness and add the actual excess skips. -/
def commandService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let w := W p
  let x := commandState dep la c hk p r
  let d := w.speaker r
  CommandRisk.forecast (commandMass dep kn) x c.missed K -
    Gap.refund c.missed x (timelyState d) K +
    c.missed * Gap.skips K ((S).plays w la r)

/-- Both endpoints are independent of the prefix length, feedback delay,
and of the joint law of lateness and command decisions. -/
theorem commandService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let mass := commandMass dep kn
    commandService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc (-(commandReserve (c.missed : ℝ) mass))
        ((mass+1 : ℝ)*c.missed) := by
  intro mass
  let d := (W p).speaker r
  let x := commandState dep la c hk p r
  let y := timelyState d
  let f := (S).plays (W p) la r
  let m := (c.missed : ℝ)
  have h := Gap.mask_price m x y K
  have hf := CommandRisk.bounds mass x c.missed.coe_nonneg K
  have h₁ : Gap.paid m K (Gap.state f) = Gap.optimum m
      (receiverClosed dep la c hk p r) K := by
    refine Gap.paid_eq _ _ _ fun k => ?_
    have he : receiverClosed dep la c hk p r k = decide (f k = none) := by
      rw [receiverClosed,InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k)]
      change decide ((if f k = none then 1 else 0) = 1) = _
      split <;> simp [*]
    rw [he,Gap.state]
    cases f k <;> rfl
  have h₂ := Gap.paid_eq m (callbackClosed d) K (x := y) (fun _ => rfl)
  have hxy : Gap.state f = fun k => x k && y k := commandState_played dep la c hk p r
  rw [← hxy,h₁,h₂] at h
  have heq : commandService dep la c hk p r K - receiverLossAt dep la c hk p r K =
      -(Gap.paid m K x - CommandRisk.forecast mass x m K) := by
    simp only [commandService,receiverLossAt,opportunityLoss,m,d,x,y,mass] at h ⊢
    linarith only [h]
  rw [heq]
  exact ⟨neg_le_neg hf.2,neg_le.mp hf.1⟩

def commandPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (commandService dep la c hk p r (speakerSampleCount dep p r T))

def commandServiceRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, commandPrefix dep la c hk t p ∂unifiedMeasure

omit [Fintype H] [DecidableEq H] pop in
theorem command_average_le {a b : Fin R → ℝ} {e : ℝ}
    (h : ∀ r, a r ≤ b r + e) :
    (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (a r) ≤
      (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (b r) + ENNReal.ofReal e := by
  have hsum := sum_le_sum (s := univ) fun r _ =>
    (ENNReal.ofReal_le_ofReal (h r)).trans ENNReal.ofReal_add_le
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  refine (mul_le_mul_right hsum ((R : ℝ≥0∞)⁻¹)).trans ?_
  rw [mul_add,← mul_assoc _ (R : ℝ≥0∞)]
  exact add_le_add le_rfl ((mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans_eq (one_mul _))

local notation "under" => ENNReal.ofReal
  (commandReserve (c.missed : ℝ) (commandMass dep kn))
local notation "over" => ENNReal.ofReal (((commandMass dep kn : ℕ) + 1 : ℝ) * c.missed)

theorem commandPrefix_bounds (T : Time) (p : UnifiedSpace H R) :
    serviceExcess dep la c (kn := kn) T p ≤ commandPrefix dep la c hk T p + under ∧
    commandPrefix dep la c hk T p ≤ serviceExcess dep la c (kn := kn) T p + over := by
  rw [serviceExcess_eq dep la c hk]
  let n r := speakerSampleCount dep p r T
  have hp (r) := commandService_bounds dep la c hk p r (n r)
  constructor
  · refine command_average_le ?_
    intro r
    have hr := (hp r).1
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le.mp hr)
  · exact command_average_le (fun r => sub_le_iff_le_add'.mp (hp r).2)

/-- This identifies the receiver service term in the Bellman comparison.
Only fixed boundary terms are lost, before taking either limit. The value
of the forecast, the late-slot refund and the skips still need estimates. -/
theorem commandServiceRate_eq :
    commandServiceRate dep la c hk = serviceExcessRate dep la c (kn := kn) := by
  exact le_antisymm
    (rate_le_of_prefix (e := over) ENNReal.ofReal_ne_top
      (fun t p => (commandPrefix_bounds dep la c hk t p).2))
    (rate_le_of_prefix (e := under)
      ENNReal.ofReal_ne_top
      (fun t p => (commandPrefix_bounds dep la c hk t p).1))

/-- Keep the four timing and regulation costs on the original positions.
The policy still receives all five weights. -/
def baseCost (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := W p
  w.accruedCost ((S).plays w la) { c with missed := 0 } T +
    callbackValue dep c T p

omit [Fintype H] in
private theorem baseCost_add_service (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((S).plays (W p) la) c T =
      baseCost dep la c (kn := kn) T p + serviceExcess dep la c (kn := kn) T p := by
  unfold baseCost serviceExcess
  rw [add_assoc,add_tsub_cancel_of_le (callbackValue_le dep la c (S) T p)]
  simp only [World.accruedCost,serviceCost,ENNReal.coe_zero,zero_mul,add_zero]

def commandCost (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  baseCost dep la c (kn := kn) T p + commandPrefix dep la c hk T p

def commandRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, commandCost dep la c hk t p ∂unifiedMeasure

theorem commandCost_bounds (T : Time) (p : UnifiedSpace H R) :
    let cost := (W p).accruedCost ((S).plays (W p) la) c T
    cost ≤ commandCost dep la c hk T p + (under) ∧
    commandCost dep la c hk T p ≤ cost + over := by
  obtain ⟨hl,hu⟩ := commandPrefix_bounds dep la c hk T p
  dsimp only [commandCost]
  rw [baseCost_add_service dep la c (kn := kn) T p]
  constructor
  · rw [add_assoc _ (commandPrefix ..)]
    exact add_le_add le_rfl hl
  · rw [add_assoc]
    exact add_le_add le_rfl hu

/-- Exactly the same long-run cost, expressed using the bounded-memory
command predictor, late callback corrections and the actual timing and
source skips. This identity alone does not show positive savings. -/
theorem commandRate_eq :
    commandRate dep la c hk = (S).avgExpectedCost unifiedMeasure (W) la c := by
  exact le_antisymm
    (rate_le_of_prefix (e := over) ENNReal.ofReal_ne_top
      (fun t p => (commandCost_bounds dep la c hk t p).2))
    (rate_le_of_prefix (e := under)
      ENNReal.ofReal_ne_top
      (fun t p => (commandCost_bounds dep la c hk t p).1))

private theorem requestStep_eq (p : UnifiedSpace H R) (r : Fin R) (b n : ℕ) :
    requestStep dep la c hk p r b = n ↔
      ((S).states (W p) la n).askedNext r = b ∧
      ((S).states (W p) la (n+1)).askedNext r = b+1 := by
  obtain ⟨ha,he⟩ := Classical.choose_spec
    (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  have hb := askedNext_succ_of_asked (S) (W p) la he
  constructor
  · rintro rfl
    exact ⟨ha,hb⟩
  rintro ⟨hx,hy⟩
  have hm := askedNext_monotone (S) (W p) la r
  apply le_antisymm
  · exact le_of_not_gt fun h => (Nat.not_succ_le_self b) (hy.ge.trans ((hm h).trans ha.le))
  · exact le_of_not_gt fun h => (Nat.not_succ_le_self b) (hb.ge.trans ((hm h).trans hx.le))

private theorem measurable_requestStep (r : Fin R) (b : ℕ) :
    Measurable fun p => requestStep dep la c hk p r b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let st := fun p n => (S).states (W p) la n
  have hm (n : ℕ) : Measurable fun p => st p n :=
    measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la n
  have hh (n : ℕ) : Measurable fun p => (st p n).askedNext r :=
    (measurable_pi_apply r).comp ((comap_measurable _).snd.snd.fst.comp
      (measurable_codedState_toState.comp (hm n)))
  refine measurable_to_countable fun y => ?_
  let i := requestStep dep la c hk y r b
  change MeasurableSet {p | requestStep dep la c hk p r b = i}
  simp_rw [requestStep_eq]
  exact (measurableSet_eq_fun (hh i) measurable_const).inter
    (measurableSet_eq_fun (hh (i+1)) measurable_const)

/-- Information held by the speaker host immediately after receiving
the request for slot k. Neither its global index nor device success
is part of the local event history. -/
def requestView (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) :=
  let b := ((W p).speaker r).blockOf k
  let n := requestStep dep la c hk p r b
  ((S).states (W p) la (n+1)).views (dep.host r)

theorem measurable_requestView [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (r : Fin R) (k : ℕ) : Measurable (requestView dep la c hk r k) := by
  let h := dep.host r
  let st := fun p n => (S).states (W p) la n
  let n := fun p => requestStep dep la c hk p r (((W p).speaker r).blockOf k)
  have hn : Measurable n := by
    refine Measurable.find (f := fun b p => requestStep dep la c hk p r b)
      (p := fun b p => k ∈ ((W p).speaker r).block b)
      (measurable_requestStep dep la c hk r) ?_ (fun p => ((W p).speaker r).exists_block k)
    intro b
    let B := dep.devBlockSize (some (dep.device r))
    exact MeasurableSet.const (k ∈ List.range' (b*B) ((b+1)*B-b*B))
  have hs : Measurable (Function.uncurry st) := measurable_from_prod_countable_left fun j =>
    measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la j
  have hv : Measurable fun p => (st p (n p + 1)).views h :=
    (measurable_pi_apply _).comp ((comap_measurable _).fst.comp (measurable_codedState_toState.comp
      (hs.comp (measurable_id.prodMk (hn.add_const 1)))))
  exact hv

theorem commandPosition_measurable (r : Fin R) (k : ℕ) :
    Measurable fun p => commandPosition dep la c hk p r k := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ha := (unifiedTightSolution_codedMeasurable dep la c kn (dep.host r)).comp
    (measurable_requestView dep la c hk r k)
  exact (measurable_pi_apply k).comp (measurable_codedAction_plays.comp ha)

theorem commandState_measurable (r : Fin R) (k : ℕ) :
    Measurable fun p => commandState dep la c hk p r k := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
  exact measurable_option_isSome (commandPosition_measurable dep la c hk r k)

/-- Only earlier proposals. No callback outcome or global event index is
provided to the predictor. Slot zero of the state sequence is a sentinel. -/
def pastCommands (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : Fin (k+1) → Bool :=
  fun i => commandState dep la c hk p r i

@[instance_reducible] def commandInformation (r : Fin R) (k : ℕ) :
    MeasurableSpace (UnifiedSpace H R) :=
  MeasurableSpace.comap (pastCommands dep la c hk r k) inferInstance

theorem commandInformation_le (r : Fin R) (k : ℕ) :
    commandInformation dep la c hk r k ≤ inferInstanceAs (MeasurableSpace (UnifiedSpace H R)) :=
  (show Measurable (pastCommands dep la c hk r k) from
    Measurable.of_eval fun i => commandState_measurable dep la c hk r i).comap_le

omit [Fintype H] [DecidableEq H] pop in
private theorem CommandRisk.history_congr (mass : ℕ) {x y : ℕ → Bool} (k : ℕ)
    (h : ∀ i ≤ k, x i = y i) : CommandRisk.history mass x k = CommandRisk.history mass y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CommandRisk.history,CommandRisk.history,ih (fun i hi => h i (hi.trans (Nat.le_succ _))),
      h k (Nat.le_succ _),h (k+1) le_rfl]

def commandPrediction (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  let x := commandState dep la c hk p r
  (CommandRisk.history (commandMass dep kn) x k).read (x k)

theorem commandPrediction_observable (r : Fin R) (k : ℕ) :
    StronglyMeasurable[commandInformation dep la c hk r k] (commandPrediction dep la c hk r k) := by
  let past := pastCommands dep la c hk r k
  let ext := fun (v : Fin (k+1) → Bool) (i : ℕ) => if h : i < k+1 then v ⟨i,h⟩ else false
  let calcRisk v := (CommandRisk.history (commandMass dep kn) (ext v) k).read (ext v k)
  have he : commandPrediction dep la c hk r k = calcRisk ∘ past := by
    funext p
    have he (i : ℕ) (hi : i ≤ k) : commandState dep la c hk p r i = ext (past p) i := by
      unfold ext
      rw [dite_eq_left (Nat.lt_succ_of_le hi)]
      rfl
    dsimp only [commandPrediction]
    rw [CommandRisk.history_congr _ k he,he k le_rfl]
    rfl
  rw [he]
  exact ((measurable_of_countable calcRisk).comp (comap_measurable past)).stronglyMeasurable

def commandOutcome (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  CommandRisk.outcome (commandState dep la c hk p r) k

theorem commandOutcome_memLp (r : Fin R) (k : ℕ) :
    MemLp (commandOutcome dep la c hk r k) 2 unifiedMeasure := by
  let g := fun u : Bool => if !u then (1 : ℝ) else 0
  have hm : Measurable (commandOutcome dep la c hk r k) :=
    (measurable_of_countable g).comp (commandState_measurable dep la c hk r (k+1))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  unfold commandOutcome CommandRisk.outcome
  split <;> simp

theorem commandPrediction_memLp (r : Fin R) (k : ℕ) :
    MemLp (commandPrediction dep la c hk r k) 2 unifiedMeasure := by
  have hm := (commandPrediction_observable dep la c hk r k).mono (commandInformation_le dep la c hk r k)
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  have hu := CommandRisk.history_mem (commandMass dep kn) (commandState dep la c hk p r) k
  have hv : commandPrediction dep la c hk r k p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [commandPrediction,CommandRisk.read]
    split
    · exact hu.1
    · exact hu.2
  rw [Real.norm_eq_abs,abs_of_nonneg hv.1]
  exact hv.2

/-- Best prediction given all earlier command bits. This benchmark
does not use the receiver's other observations. -/
def commandPosterior (r : Fin R) (k : ℕ) : UnifiedSpace H R → ℝ :=
  unifiedMeasure[commandOutcome dep la c hk r k | commandInformation dep la c hk r k]

theorem commandPrediction_mse (r : Fin R) (k : ℕ) :
    let y := commandOutcome dep la c hk r k
    let z := commandPosterior dep la c hk r k
    let f := commandPrediction dep la c hk r k
    mse y f = mse y z + mse z f :=
  projection_mse (commandInformation_le dep la c hk r k) (commandOutcome_memLp dep la c hk r k)
    (commandPrediction_observable dep la c hk r k) (commandPrediction_memLp dep la c hk r k)

def persistence (r : Fin R) (k : ℕ) (p : UnifiedSpace H R) : ℝ :=
  (CommandRisk.init : CommandRisk ℝ).read (commandState dep la c hk p r k)

private theorem persistence_obs (r : Fin R) (k : ℕ) :
    StronglyMeasurable[commandInformation dep la c hk r k] (persistence dep la c hk r k) := by
  let g (v : Fin (k+1) → Bool) :=
    (CommandRisk.init : CommandRisk ℝ).read (v ⟨k,Nat.lt_succ_self _⟩)
  exact ((measurable_of_countable g).comp
    (comap_measurable (pastCommands dep la c hk r k))).stronglyMeasurable

private theorem persistence_memLp (r : Fin R) (k : ℕ) :
    MemLp (persistence dep la c hk r k) 2 unifiedMeasure := by
  have hm := (persistence_obs dep la c hk r k).mono (commandInformation_le dep la c hk r k)
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  change ‖if commandState dep la c hk p r k then (0 : ℝ) else 1‖ ≤ 1
  split <;> simp

private theorem commandScore_le (r : Fin R) (K : ℕ) :
    let y := commandOutcome dep la c hk r
    let f := commandPrediction dep la c hk r
    let z := persistence dep la c hk r
    (∑ k ∈ range K, mse (y k) (f k)) + (∑ k ∈ range K, mse (f k) (z k)) ≤
      (∑ k ∈ range K, mse (y k) (z k)) +
        (∑ k ∈ range K, mse (y k) (f k)) / (commandMass dep kn+1 : ℝ) := by
  intro y f z
  let lam := (commandMass dep kn+1 : ℝ)
  have h₁ : ∀ k ∈ range K, Integrable (fun p => (y k p - f k p)^2) unifiedMeasure :=
    fun k _ => ((commandOutcome_memLp dep la c hk r k).sub
      (commandPrediction_memLp dep la c hk r k)).integrable_sq
  have h₂ : ∀ k ∈ range K, Integrable (fun p => (f k p - z k p)^2) unifiedMeasure :=
    fun k _ => ((commandPrediction_memLp dep la c hk r k).sub
      (persistence_memLp dep la c hk r k)).integrable_sq
  have h₃ : ∀ k ∈ range K, Integrable (fun p => (y k p - z k p)^2) unifiedMeasure :=
    fun k _ => ((commandOutcome_memLp dep la c hk r k).sub
      (persistence_memLp dep la c hk r k)).integrable_sq
  have h := integrable_finsetSum _ h₁
  unfold mse
  rw [← integral_finsetSum _ h₁,← integral_finsetSum _ h₂,← integral_finsetSum _ h₃,
    ← integral_div,← integral_add h (integrable_finsetSum _ h₂),
    ← integral_add (integrable_finsetSum _ h₃) (h.div_const lam)]
  refine integral_mono (h.add (integrable_finsetSum _ h₂))
    ((integrable_finsetSum _ h₃).add (h.div_const lam)) fun p => ?_
  let x := commandState dep la c hk p r
  let q := CommandRisk.history (commandMass dep kn) x
  have he := CommandRisk.score_balance (commandMass dep kn) x .init K
  have hi : CommandRisk.distanceSq .init .init = 0 := by simp [CommandRisk.distanceSq]
  simp only [hi,mul_zero,add_zero] at he
  have hn : 0 ≤ lam * CommandRisk.distanceSq (q K) .init :=
    mul_nonneg (by unfold lam; positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp_rw [show ∀ k, (y k p - f k p)^2 = (f k p - y k p)^2 by intro k; ring,
    show ∀ k, (y k p - z k p)^2 = (z k p - y k p)^2 by intro k; ring]
  exact (le_add_of_nonneg_right hn).trans_eq he

/-- Under the full prior compare excess squared error relative to the
Bayes prediction, using the same information at every slot. The cost
of adaptation is the algorithm's own score divided by mass+1. No
regularity of the sequence of conditional distributions is assumed. -/
theorem commandPosterior_error (r : Fin R) (K : ℕ) :
    let y := commandOutcome dep la c hk r
    let f := commandPrediction dep la c hk r
    let z := commandPosterior dep la c hk r
    let b := persistence dep la c hk r
    (∑ k ∈ range K, mse (z k) (f k)) + (∑ k ∈ range K, mse (f k) (b k)) ≤
      (∑ k ∈ range K, mse (z k) (b k)) +
        (∑ k ∈ range K, mse (y k) (f k)) / (commandMass dep kn+1 : ℝ) := by
  intro y f z b
  have hb (k) : mse (y k) (b k) = mse (y k) (z k) + mse (z k) (b k) :=
    projection_mse (commandInformation_le dep la c hk r k) (commandOutcome_memLp dep la c hk r k)
      (persistence_obs dep la c hk r k) (persistence_memLp dep la c hk r k)
  have hf (k) : mse (y k) (f k) = mse (y k) (z k) + mse (z k) (f k) :=
    commandPrediction_mse dep la c hk r k
  have h := commandScore_le dep la c hk r K
  change (∑ k ∈ range K, mse (y k) (f k)) + (∑ k ∈ range K, mse (f k) (b k)) ≤
    (∑ k ∈ range K, mse (y k) (b k)) + (∑ k ∈ range K, mse (y k) (f k)) / _ at h
  rw [sum_congr (s₁ := range K) rfl (fun k _ => hf k),sum_add_distrib,
    sum_congr (s₁ := range K) rfl (fun k _ => hb k),sum_add_distrib,
    add_assoc,add_assoc,add_le_add_iff_left] at h
  simp_rw [hf,sum_add_distrib]
  exact h

/-- Under the full law the same envelope pays both for conditional
variance and for the online forecast's error against the Bayes filter
on past commands. The horizon counts commands, including late ones. -/
theorem commandPosterior_prefix (r : Fin R) (K : ℕ) :
    let mass := commandMass dep kn
    let y := commandOutcome dep la c hk r
    let f := commandPrediction dep la c hk r
    let z := commandPosterior dep la c hk r
    (∑ k ∈ range K, (mse (y k) (z k) + mse (z k) (f k))) ≤
      commandMseLimit mass * K + (mass+1 : ℝ) := by
  intro mass y f z
  let upper := commandMseLimit mass * K + (mass+1 : ℝ)
  have hr (k : ℕ) : mse (y k) (z k) + mse (z k) (f k) = mse (y k) (f k) :=
    (commandPrediction_mse dep la c hk r k).symm
  have hi : ∀ k ∈ range K, Integrable (fun p => (y k p - f k p)^2) unifiedMeasure :=
    fun k _ => ((commandOutcome_memLp dep la c hk r k).sub
      (commandPrediction_memLp dep la c hk r k)).integrable_sq
  simp_rw [hr,mse]
  rw [← integral_finsetSum _ hi]
  have hu : (∫ _p : UnifiedSpace H R, upper ∂unifiedMeasure) = upper := by simp
  refine (integral_mono (integrable_finsetSum _ hi) (integrable_const upper) ?_).trans_eq hu
  intro p
  dsimp only
  refine le_trans ?_ (commandScore_prefix dep la c hk p r K)
  exact le_of_eq (sum_congr rfl fun k _ => show (y k p - f k p)^2 = (f k p - y k p)^2 by ring)

open scoped Topology in
private theorem command_error_rate (r : Fin R) (g : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ k, g k ∈ Set.Icc 0 (a * mse (commandOutcome dep la c hk r k)
      (commandPrediction dep la c hk r k))) :
    limsup (fun K : ℕ => (∑ k ∈ range K, g k) / K) atTop ≤
      a * commandMseLimit (commandMass dep kn) := by
  let mass := commandMass dep kn
  let u := commandMseLimit mass
  let e := (mass+1 : ℝ)
  have ht : Tendsto (fun K : ℕ => a * e / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun K : ℕ => a * u + a * e / (K : ℝ)) atTop (𝓝 (a * u)) := by
    simpa only [add_zero] using ht.const_add (a*u)
  refine le_trans (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (x := 0)
    (fun K => div_nonneg (sum_nonneg fun k _ => (hg k).1) (Nat.cast_nonneg K)))
    hb.isBoundedUnder_le) hb.limsup_eq.le
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  have hk' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [div_le_iff₀ hk',add_mul,div_mul_cancel₀ _ hk'.ne',mul_assoc,← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (commandPosterior_prefix dep la c hk r K) ha)
  rw [mul_sum]
  refine sum_le_sum fun k _ => (hg k).2.trans_eq ?_
  exact congrArg (a * ·) (commandPrediction_mse dep la c hk r k)

/-- The endpoint reserve is paid once and vanishes in the long run. -/
theorem commandPosterior_rate (r : Fin R) :
    let z := commandPosterior dep la c hk r
    let f := commandPrediction dep la c hk r
    limsup (fun K : ℕ => (∑ k ∈ range K, mse (z k) (f k)) / K) atTop ≤
      commandMseLimit (commandMass dep kn) := by
  intro z f
  refine le_trans (command_error_rate dep la c hk r (fun k => mse (z k) (f k))
    zero_le_one ?_) (one_mul _).le
  intro k
  rw [one_mul,commandPrediction_mse]
  exact ⟨integral_nonneg (fun _ => sq_nonneg _),
    le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))⟩

/-- The one-step charge predicted in 'commandService', compared with
the optimal squared-error forecast of the actual command cost from
past command bits. Late erasures and source skips are priced separately. -/
theorem commandPrice_rate (r : Fin R) :
    let x := fun p => commandState dep la c hk p r
    let paid := fun k p => Gap.charge (c.missed : ℝ) (x p (k+1))
    let z := fun k => unifiedMeasure[paid k | commandInformation dep la c hk r k]
    let f := fun k p => (CommandRisk.history (commandMass dep kn) (x p) k).price
      c.missed (x p k)
    limsup (fun K : ℕ => (∑ k ∈ range K, mse (z k) (f k)) / K) atTop ≤
      (c.missed : ℝ)^2 * commandMseLimit (commandMass dep kn) := by
  intro x paid z f
  refine command_error_rate dep la c hk r (fun k => mse (z k) (f k)) (sq_nonneg _) fun k =>
    ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  let a := (c.missed : ℝ)
  let y := commandOutcome dep la c hk r k
  let q := commandPrediction dep la c hk r k
  have eq : paid k = fun p => a * y p := by
    funext p
    change Gap.charge a (x p (k+1)) = a * (if !x p (k+1) then 1 else 0)
    cases x p (k+1) <;> simp [Gap.charge]
  have hy := commandOutcome_memLp dep la c hk r k
  have hq := commandPrediction_memLp dep la c hk r k
  have hpaid : MemLp (paid k) 2 unifiedMeasure := by rw [eq]; exact hy.const_mul a
  have hpred : MemLp (f k) 2 unifiedMeasure := hq.const_mul a
  have he : mse (paid k) (f k) = mse (paid k) (z k) + mse (z k) (f k) :=
    projection_mse (commandInformation_le dep la c hk r k) hpaid
      (stronglyMeasurable_const.mul (commandPrediction_observable dep la c hk r k)) hpred
  refine le_trans (b := mse (paid k) (f k)) ((le_add_of_nonneg_left
    (show 0 ≤ mse (paid k) (z k) from integral_nonneg (fun _ => sq_nonneg _))).trans_eq he.symm) ?_
  unfold mse
  rw [← integral_const_mul]
  refine integral_mono (hpaid.sub hpred).integrable_sq
    ((hy.sub hq).integrable_sq.const_mul _) fun p => ?_
  change (paid k p - f k p)^2 ≤ a^2 * (y p - q p)^2
  rw [eq]
  change (a * y p - a * q p)^2 ≤ a^2 * (y p - q p)^2
  rw [← mul_sub,mul_pow]

end Unisono.Solutions.Tight.Bellman
