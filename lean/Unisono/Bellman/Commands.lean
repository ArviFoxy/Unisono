-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Availability
import Unisono.Bellman.Refresh

/-!
# Predicting the receiver's service cost from its local commands

Predict the next proposed mute separately after play and after silence.
Only the former incurs a new interruption. A late device callback
can erase a play. Its effect can be reconstructed from the commands
at and next to the late slots. The prediction itself sees only past
commands. No accuracy hypothesis on the sender is required.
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

def forecast (m d : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, (history mass x k).price m d (x k)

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

private def potential (m d : ℝ) (q : CommandRisk ℝ) : ℝ :=
  (mass + 1 : ℝ) * ((m+d) * q.afterPlay + m * (q.afterMute - 1))

private theorem step_price (q : CommandRisk ℝ) (m d : ℝ) (a b : Bool) :
    Gap.charge m d a b - q.price m d a =
      potential mass m d (q.observe mass a (!b)) - potential mass m d q := by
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
theorem balance (m d : ℝ) (K : ℕ) :
    Gap.paid m d K x - forecast mass x m d K =
      (mass + 1 : ℝ) * ((m+d) * (history mass x K).afterPlay +
        m * ((history mass x K).afterMute - 1)) := by
  let v k := potential mass m d (history mass x k)
  have h (k : ℕ) : Gap.charge m d (x k) (x (k+1)) -
      (history mass x k).price m d (x k) = v (k+1) - v k :=
    step_price mass _ m d _ _
  rw [Gap.paid, forecast, ← sum_sub_distrib,sum_congr (s₁ := range K) rfl (fun k _ => h k),
    sum_range_sub,show v 0 = 0 by change _ * (_ * (0 : ℝ) + _ * (1-1)) = _; ring,sub_zero]
  rfl

/-- The signed error stays between two fixed reserves at *every*
prefix, without a separate charge for restarts or regime changes. -/
theorem bounds {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (K : ℕ) :
    Gap.paid m d K x - forecast mass x m d K ∈
      Set.Icc (-((mass+1 : ℝ)*m)) (commandReserve m d mass) := by
  obtain ⟨hp,hs⟩ := history_mem mass x K
  rw [balance]
  change _ ∈ Set.Icc _ ((↑(mass+1 : ℕ) : ℝ) * (m+d))
  rw [Nat.cast_add,Nat.cast_one,← mul_neg]
  have h : 0 ≤ (mass+1 : ℝ) := by positivity
  refine ⟨mul_le_mul_of_nonneg_left ?_ h,mul_le_mul_of_nonneg_left ?_ h⟩
  · linarith only [mul_nonneg (add_nonneg hm hd) hp.1,mul_nonneg hm hs.1]
  · exact add_le_of_le_of_nonpos (mul_le_of_le_one_right (add_nonneg hm hd) hp.2)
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
The online premium per change tends to zero with history mass. -/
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
theorem price_disagreement {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (b : ℕ → CommandRisk ℝ) (K : ℕ) :
    let q := history mass x
    (∑ k ∈ range K, ((q k).price m d (x k) - (b k).price m d (x k))^2) ≤
      (m+d)^2 * disagreement x q b K := by
  intro q
  rw [disagreement,mul_sum]
  refine sum_le_sum fun k _ => ?_
  let w := if x k then m+d else m
  change (w * (q k).read (x k) - w * (b k).read (x k))^2 ≤ _
  rw [← mul_sub,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold w
  split
  · exact le_rfl
  · exact pow_le_pow_left₀ hm (le_add_of_nonneg_right hd) _

end CommandRisk

namespace Gap

/-- Only adjacent command pairs touching a late slot contribute.
The previous state is muted at the beginning of a scoring prefix. -/
def refund (m d : ℝ) (x y : ℕ → Bool) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, callbackRefund m d (x k) (x (k+1)) (y k) (y (k+1))

private theorem refund_step (m d : ℝ) (a b u v : Bool) :
    charge m d a b + charge m d u v - callbackRefund m d a b u v =
      charge m d (a && u) (b && v) := by
  have ha (x y : ℝ) : sAdd x y = x + y := rfl
  have hz : (s0 : ℝ) = 0 := rfl
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp only [charge, callbackRefund, ha, hz, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The command predictor needs no independence between late callbacks
and the decisions that would have played there. Reconcile a late request
at both ends, even if it hides many commanded interruptions. -/
theorem mask_price (m d : ℝ) (x y : ℕ → Bool) (K : ℕ) :
    paid m d K x + paid m d K y - refund m d x y K =
      paid m d K (fun k => x k && y k) := by
  unfold paid refund
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => refund_step _ _ _ _ _ _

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

/-- Read just the bit sent to the local device from its own view, before
the simulator applies physical timeliness or transport constraints. -/
def commandState (p : UnifiedSpace H R) (r : Fin R) : ℕ → Bool
  | 0 => false
  | k+1 =>
    let b := ((W p).speaker r).blockOf k
    let n := requestStep dep la c hk p r b
    let h := dep.host r
    ((S) h (((S).states (W p) la (n+1)).views h)).plays k |>.isSome

theorem commandState_at_request (p : UnifiedSpace H R) (r : Fin R) {b k : ℕ}
    (hmem : k ∈ ((W p).speaker r).block b) :
    let w := W p
    let d := w.speaker r
    let h := dep.host r
    let n := requestStep dep la c hk p r b
    commandState dep la c hk p r (k+1) = (playAt
      (stepAsked (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
        (tightHostStateAt dep la c kn w la h n) ((w.clock h).read (d.asked b)) r
        (d.block b) (d.reported b)).plays k).isSome := by
  intro w d h n
  have he := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  have hb : d.blockOf k = b :=
    le_antisymm (block_le (d.mem_blockOf k) hmem le_rfl) (block_le hmem (d.mem_blockOf k) le_rfl)
  rw [commandState]
  dsimp only
  rw [show ((W p).speaker r).blockOf k = b from hb]
  change (((S) (w.host r) (((S).states w la (n+1)).views (w.host r))).plays k).isSome = _
  rw [asked_step_views (S) w la (n := n) (b := b) (r := r) he.2,Function.update_self,
    unifiedTightSolution_append]
  rfl

/-- The transport filter never invalidates a position from this
receiver. The only difference from the issued command is a late request. -/
theorem commandState_played (p : UnifiedSpace H R) (r : Fin R) :
    Gap.state ((S).plays (W p) la r) = fun k =>
      commandState dep la c hk p r k && timelyState ((W p).speaker r) k := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
  let w := W p
  let d := w.speaker r
  let b := d.blockOf k
  let h := dep.host r
  let n := requestStep dep la c hk p r b
  have he := Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r b)
  let now := (w.clock h).read (d.asked b)
  let ls := (stepAsked (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) h
    (tightHostStateAt dep la c kn w la h n) now r (d.block b) (d.reported b)).plays
  have hproposed : commandState dep la c hk p r (k+1) = (playAt ls k).isSome :=
    commandState_at_request dep la c hk p r (d.mem_blockOf k)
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
  rw [Gap.state,hproposed,hp,ha]
  change (if d.asked b < d.out k then playAt ls k else none).isSome =
    ((playAt ls k).isSome && !decide (d.out k ≤ d.asked b))
  by_cases ht : d.asked b < d.out k
  · simp only [ht,↓reduceIte,decide_eq_false (not_le.mpr ht),Bool.not_false,Bool.and_true]
  · simp only [ht,↓reduceIte,decide_eq_true (le_of_not_gt ht),Bool.not_true,Bool.and_false,
      Option.isSome_none]

/-- The carry bit at a callback boundary is the last command of the
preceding block, even when that command missed its physical deadline.
There is no new run charge just for crossing the boundary. -/
theorem command_starts_per_callback (p : UnifiedSpace H R) (r : Fin R) (b : ℕ) :
    let B := (AlgConfig.ofDeployment dep).outBlock r
    let x := commandState dep la c hk p r
    ∑ k ∈ range B, commandStart x (b*B+k) ≤
      commandStartCapacity (c.missed : ℝ) c.discontinuities B := by
  intro B x
  let w := W p
  let d := w.speaker r
  let h := dep.host r
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let n := requestStep dep la c hk p r
  let st i := tightHostStateAt dep la c kn w la h (n i)
  let prev i := assocGet (st i).lastPlayed r none
  have hB : 0 < B := by unfold B; rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have hreq (i) : ((S).states w la (n i)).askedNext r = i ∧
      earliest (((S).states w la (n i)).toState.key w) (((S).states w la (n i)).toState.due)
        = some (.asked r i) :=
    Classical.choose_spec (unifiedTightSolution_exists_asked_step dep la c hk p la r i)
  have hinit (i) (q) (hq : prev i = some q) : q.1 < i*B := by
    have hh := unifiedTightSolution_lastPlayed_lt_first dep la c kn
      hk.speedBound_nonneg hk.speedBound_lt_one w la r (n i) hq
    rw [(hreq i).1] at hh
    unfold B
    rw [outBlock_eq]
    exact hh
  have advance (i) (hi : x (i*B) = carrying (i*B) (prev i)) :
      x ((i+1)*B) = carrying ((i+1)*B) (prev (i+1)) ∧
      ∑ k ∈ range B, commandStart x (i*B+k) ≤
        commandStartCapacity (c.missed : ℝ) c.discontinuities B := by
    let now := (w.clock h).read (d.asked i)
    let act := stepAsked cfg tp h (st i) now r (d.block i) (d.reported i)
    have hl : prev (i+1) = assocGet act.state.lastPlayed r none := by
      have hsame := tightHostStateAt_lastPlayed_eq_of_askedNext dep la c kn p la r
        ((hreq (i+1)).1.trans (askedNext_succ_of_asked (S) w la (hreq i).2).symm)
      have hh := tightHostStateAt_lastPlayed_step dep la c kn p la r (n i)
      dsimp only at hh
      rw [(hreq i).1,ite_eq_left (hreq i).2] at hh
      exact hsame.trans hh
    have hblk : d.block i = List.range' (i*B) B := by
      unfold B
      rw [outBlock_eq]
      change List.range' (i*_) ((i+1)*dep.devBlockSize (some (dep.device r)) - i*_) = _
      rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
    have he (k) (hk' : k < B) : x (i*B+k+1) = (playAt act.plays (i*B+k)).isSome := by
      have mem : i*B+k ∈ d.block i := by rw [hblk,List.mem_range'_1]; omega
      exact commandState_at_request dep la c hk p r mem
    rw [Nat.succ_mul,hl]
    unfold act at he ⊢
    rw [hblk] at he ⊢
    exact asked_starts cfg tp h (st i) r now (d.reported i) rfl hB c.missed.coe_nonneg x
      (hinit i) hi he
  have carry (i) : x (i*B) = carrying (i*B) (prev i) := by
    induction i with
    | zero =>
      have hz : prev 0 = none := Option.eq_none_iff_forall_not_mem.mpr fun q hq => by
        have := hinit 0 q hq
        omega
      rw [hz,zero_mul]
      rfl
    | succ i ih => exact (advance i ih).1
  exact (advance b (carry b)).2

/-- Use the configured prior count in capture blocks as the observation
mass in slots. The signed estimate below allows any finite mass. -/
def commandMass (dep : Deployment H R) (kn : TightKnobs ℝ) :=
  (AlgConfig.ofDeployment dep).capBlock * kn.priorBlocks

omit [Fintype H] [DecidableEq H] pop in
private theorem persistence_changes (x : ℕ → Bool) (hx : x 0 = false) (K : ℕ) :
    CommandRisk.score x (fun _ => .init) K ≤
      2 * (∑ k ∈ range K, (commandStart x k : ℝ)) := by
  have h (n : ℕ) : CommandRisk.score x (fun _ => .init) n + (if x n then 1 else 0) =
      2 * (∑ k ∈ range n, (commandStart x k : ℝ)) := by
    induction n with
    | zero => simp [CommandRisk.score,hx]
    | succ n ih =>
      unfold CommandRisk.score at ih ⊢
      rw [sum_range_succ,sum_range_succ,mul_add,← ih]
      cases h₁ : x n <;> cases h₂ : x (n+1) <;>
        norm_num [commandStart,CommandRisk.read,CommandRisk.init,CommandRisk.outcome,h₁,h₂,
          show (s0 : ℝ) = 0 from rfl, show (s1 : ℝ) = 1 from rfl]
      ring
  exact le_trans (le_add_of_nonneg_right (by split <;> norm_num)) (h K).le

omit [Fintype H] [DecidableEq H] pop in
private theorem combine_limits {x f a z k u w : ℝ} (hk : 0 ≤ k) (hs : x ≤ a*k + u)
    (hc : x ≤ f*(2*(z*k+w))) :
    x ≤ min a (f*(2*z))*k + max u (f*(2*w)) := by
  rw [min_mul_of_nonneg _ _ hk, ← min_add_add_right]
  refine le_min (hs.trans (add_le_add le_rfl (le_max_left ..))) ?_
  refine hc.trans ?_
  calc
    _ = f*(2*z)*k + f*(2*w) := by ring
    _ ≤ _ := add_le_add le_rfl (le_max_right ..)

/-- Error of the two-number predictor used in 'commandService'.
Count the issued commands at their request, before late erasures.
Only the ends of the prefix contribute an additive cost. -/
theorem commandScore_prefix (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let B := (AlgConfig.ofDeployment dep).outBlock r
    let mass := commandMass dep kn
    let x := commandState dep la c hk p r
    CommandRisk.score x (CommandRisk.history mass x) K ≤
      commandScoreLimit (c.missed : ℝ) c.discontinuities B mass * K +
        commandScoreReserve (c.missed : ℝ) c.discontinuities B mass := by
  intro B mass x
  let cap := commandStartCapacity (c.missed : ℝ) c.discontinuities B
  let f := (commandScoreFactor mass : ℝ)
  have hf : 0 ≤ f := by
    unfold f
    rw [CommandRisk.factor_eq]
    exact div_nonneg (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) mass])
  have hb : 0 < B := by unfold B; rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have hc : ∑ k ∈ range K, (commandStart x k : ℝ) ≤ (cap : ℝ) / B * K + cap :=
    callback_count_rate (bound := cap) (Or.inr le_rfl) hb (commandStart x)
      (fun k => by unfold commandStart; split <;> simp) (command_starts_per_callback dep la c hk p r) K
  have he : commandScoreLimit (c.missed : ℝ) c.discontinuities B mass =
      min (f/2 * (f/2)) (f * (2 * ((cap : ℝ)/B))) := by
    change min (f/2 * (f/2)) (f * (((2*cap : ℕ) : ℝ) / B)) = _
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have hr : commandScoreReserve (c.missed : ℝ) c.discontinuities B mass =
      max (mass+1 : ℝ) (f * (2*cap)) := by
    change max ((mass+1 : ℕ) : ℝ) (f * ((2*cap : ℕ) : ℝ)) = _
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  rw [he,hr]
  refine combine_limits (Nat.cast_nonneg _) (CommandRisk.score_le_half mass x K) ?_
  refine (CommandRisk.score_le_changes mass x K).trans (mul_le_mul_of_nonneg_left ?_ hf)
  exact (persistence_changes x rfl K).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

/-- Use the online price of proposed commands. Restore the compulsory
callback charge above its Bellman floor and remove only the charges
counted twice at late requests. The refund is an audit quantity. -/
def commandService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let w := W p
  let x := commandState dep la c hk p r
  let d := w.speaker r
  CommandRisk.forecast (commandMass dep kn) x c.missed c.discontinuities K +
    Gap.shortRuns (callbackClosed d) K c.missed c.discontinuities (timelyState d) -
    Gap.refund c.missed c.discontinuities x (timelyState d) K +
    c.missed * Gap.skips K ((S).plays w la r)

/-- Both endpoints are independent of the prefix length, feedback delay,
number of interruptions and joint law of lateness and command decisions. -/
theorem commandService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let mass := commandMass dep kn
    commandService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc (-(commandReserve (c.missed : ℝ) c.discontinuities mass))
        ((mass+1 : ℝ)*c.missed) := by
  intro mass
  let d := (W p).speaker r
  let x := commandState dep la c hk p r
  let y := timelyState d
  let f := (S).plays (W p) la r
  let m := (c.missed : ℝ)
  let b := (c.discontinuities : ℝ)
  have hm := c.missed.coe_nonneg
  have hb := c.discontinuities.coe_nonneg
  have h := Gap.mask_price m b x y K
  have hf := CommandRisk.bounds mass x hm hb K
  have h₁ : Gap.paid m b K (Gap.state f) = Gap.optimum m b
      (receiverClosed dep la c hk p r) K +
      Gap.shortRuns (receiverClosed dep la c hk p r) K m b (Gap.state f) := by
    refine Gap.paid_eq _ _ _ _ rfl fun k => ?_
    have he : receiverClosed dep la c hk p r k = decide (f k = none) := by
      rw [receiverClosed,InputCheck.mute_eq (outputCheck_agrees dep la c hk p r k)]
      change decide ((if f k = none then 1 else 0) = 1) = _
      split <;> simp [*]
    rw [he,Gap.state]
    cases f k <;> rfl
  have h₂ := Gap.paid_eq (callbackClosed d) K m b (x := y) rfl (fun _ => rfl)
  have hxy : Gap.state f = fun k => x k && y k := commandState_played dep la c hk p r
  rw [← hxy,h₁,h₂] at h
  have heq : commandService dep la c hk p r K - receiverLossAt dep la c hk p r K =
      -(Gap.paid m b K x - CommandRisk.forecast mass x m b K) := by
    simp only [commandService,receiverLossAt,opportunityLoss,m,b,d,f,x,y,mass] at h ⊢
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
  (commandReserve (c.missed : ℝ) c.discontinuities (commandMass dep kn))
local notation "over" => ENNReal.ofReal (((commandMass dep kn : ℕ) + 1 : ℝ) * c.missed)

theorem commandPrefix_bounds (T : Time) (p : UnifiedSpace H R) :
    serviceExcess dep la c (kn := kn) T p ≤ commandPrefix dep la c hk T p +
      (under + c.discontinuities) ∧
    commandPrefix dep la c hk T p ≤ serviceExcess dep la c (kn := kn) T p +
      over := by
  let n r := speakerSampleCount dep p r T
  have h := serviceExcess_bounds dep la c hk T p
  have hp (r) := commandService_bounds dep la c hk p r (n r)
  constructor
  · rw [← add_assoc]
    refine h.2.trans (add_le_add (command_average_le ?_) le_rfl)
    intro r
    have hr := (hp r).1
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le.mp hr)
  · let cost r := receiverLossAt dep la c hk p r (n r)
    have hs : ∀ r, commandService dep la c hk p r (n r) ≤
        cost r + (commandMass dep kn+1 : ℝ)*c.missed :=
      fun r => sub_le_iff_le_add'.mp (hp r).2
    exact (command_average_le hs).trans (add_le_add h.1 le_rfl)

omit [Fintype H] [DecidableEq H] pop in
private theorem transfer_rate {f g w : Time → UnifiedSpace H R → ℝ≥0∞}
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hm : ∀ t, Measurable (f t))
    (h : ∀ t p, f t p ≤ g t p + a ∧ g t p ≤ f t p + w t p + b) :
    let rate := fun (u : Time → UnifiedSpace H R → ℝ≥0∞) =>
      longRun fun t => ∫⁻ p, u t p ∂unifiedMeasure
    rate g ∈ Set.Icc (rate f) (rate f + rate w) := by
  refine ⟨rate_le_of_prefix ha (fun t p => (h t p).1),?_⟩
  refine (rate_le_of_prefix (g := fun t p => f t p + w t p)
    hb (fun t p => (h t p).2)).trans ?_
  simp_rw [show ∀ t, ∫⁻ p, f t p + w t p ∂unifiedMeasure =
      (∫⁻ p, f t p ∂unifiedMeasure) + ∫⁻ p, w t p ∂unifiedMeasure from
    fun t => lintegral_add_left (hm t) _]
  exact Adaptive.Unified.longRun_add_le _ _

/-- This identifies the receiver service term in the Bellman comparison.
Only fixed boundary terms are lost, before taking either limit. The value
of the forecast, the late-slot refund and the skips still need estimates. -/
theorem commandServiceRate_eq :
    commandServiceRate dep la c hk = serviceExcessRate dep la c (kn := kn) := by
  exact le_antisymm
    (rate_le_of_prefix (e := over) ENNReal.ofReal_ne_top
      (fun t p => (commandPrefix_bounds dep la c hk t p).2))
    (rate_le_of_prefix (e := under + c.discontinuities)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩)
      (fun t p => (commandPrefix_bounds dep la c hk t p).1))

/-- Keep the four timing and regulation costs on the original positions.
The policy still receives all six weights. -/
def baseCost (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let w := W p
  w.accruedCost ((S).plays w la) { c with missed := 0, discontinuities := 0 } T +
    callbackValue dep c T p

omit [Fintype H] in
private theorem baseCost_add_service (T : Time) (p : UnifiedSpace H R) :
    (W p).accruedCost ((S).plays (W p) la) c T =
      baseCost dep la c (kn := kn) T p + serviceExcess dep la c (kn := kn) T p := by
  unfold baseCost serviceExcess
  rw [add_assoc,add_tsub_cancel_of_le (callbackValue_le dep la c (S) T p)]
  simp only [World.accruedCost,serviceCost,ENNReal.coe_zero,zero_mul,add_zero,add_assoc]

def commandCost (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  baseCost dep la c (kn := kn) T p + commandPrefix dep la c hk T p

def commandRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, commandCost dep la c hk t p ∂unifiedMeasure

theorem commandCost_bounds (T : Time) (p : UnifiedSpace H R) :
    let cost := (W p).accruedCost ((S).plays (W p) la) c T
    cost ≤ commandCost dep la c hk T p + (under + c.discontinuities) ∧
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
restart costs. This identity alone does not show positive savings. -/
theorem commandRate_eq :
    commandRate dep la c hk = (S).avgExpectedCost unifiedMeasure (W) la c := by
  exact le_antisymm
    (rate_le_of_prefix (e := over) ENNReal.ofReal_ne_top
      (fun t p => (commandCost_bounds dep la c hk t p).2))
    (rate_le_of_prefix (e := under + c.discontinuities)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.coe_ne_top⟩)
      (fun t p => (commandCost_bounds dep la c hk t p).1))

def waitPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (waitWidth dep la c hk p r (speakerSampleCount dep p r T))

def waitRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, waitPrefix dep la c hk t p ∂unifiedMeasure

def entryCost (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  baseCost dep la c (kn := kn) T p + entryPrefix dep la c hk T p

def entryRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, entryCost dep la c hk t p ∂unifiedMeasure

theorem entryCost_bounds (T : Time) (p : UnifiedSpace H R) :
    let cost := (W p).accruedCost ((S).plays (W p) la) c T
    cost ≤ entryCost dep la c hk T p + c.discontinuities ∧
    entryCost dep la c hk T p ≤ cost + waitPrefix dep la c hk T p := by
  have h := serviceExcess_bounds dep la c hk T p
  have hp (r) := entryService_bounds dep la c hk p r (speakerSampleCount dep p r T)
  dsimp only [entryCost]
  rw [baseCost_add_service dep la c (kn := kn) T p]
  constructor
  · rw [add_assoc _ (entryPrefix ..)]
    exact add_le_add le_rfl (h.2.trans (add_le_add (mul_le_mul_right (sum_le_sum fun r _ =>
      ENNReal.ofReal_le_ofReal (hp r).1) _) le_rfl))
  · rw [add_assoc _ (serviceExcess ..)]
    refine add_le_add le_rfl (le_trans ?_ (add_le_add h.1 le_rfl))
    unfold entryPrefix receiverLossPrefix waitPrefix
    rw [← mul_add,← sum_add_distrib]
    exact mul_le_mul_right (sum_le_sum fun r _ =>
      (ENNReal.ofReal_le_ofReal (hp r).2).trans ENNReal.ofReal_add_le) _

/-- All six objectives use one trajectory and horizon. The entire
overestimate is bounded by the rate of the wait allowances. This
prices the approximation, without asserting coverage or a gain. -/
theorem entryRate_bounds :
    let actual := (S).avgExpectedCost unifiedMeasure (W) la c
    entryRate dep la c hk ∈ Set.Icc actual (actual + waitRate dep la c hk) := by
  refine transfer_rate (f := fun t p => (W p).accruedCost ((S).plays (W p) la) c t)
    (g := entryCost dep la c hk) (w := waitPrefix dep la c hk)
    (a := c.discontinuities) ENNReal.coe_ne_top ENNReal.zero_ne_top
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg).measurableAccrued ?_
  intro t p
  rw [add_zero]
  exact entryCost_bounds dep la c hk t p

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

theorem commandState_measurable (r : Fin R) (k : ℕ) :
    Measurable fun p => commandState dep la c hk p r k := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have ha := (unifiedTightSolution_codedMeasurable dep la c kn (dep.host r)).comp
    (measurable_requestView dep la c hk r k)
  exact measurable_option_isSome ((measurable_pi_apply k).comp (measurable_codedAction_plays.comp ha))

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
    let B := (AlgConfig.ofDeployment dep).outBlock r
    let mass := commandMass dep kn
    let y := commandOutcome dep la c hk r
    let f := commandPrediction dep la c hk r
    let z := commandPosterior dep la c hk r
    (∑ k ∈ range K, (mse (y k) (z k) + mse (z k) (f k))) ≤
      commandScoreLimit (c.missed : ℝ) c.discontinuities B mass * K +
        commandScoreReserve (c.missed : ℝ) c.discontinuities B mass := by
  intro B mass y f z
  let upper := commandScoreLimit (c.missed : ℝ) c.discontinuities B mass * K +
    commandScoreReserve (c.missed : ℝ) c.discontinuities B mass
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
      a * commandScoreLimit (c.missed : ℝ) c.discontinuities
        ((AlgConfig.ofDeployment dep).outBlock r) (commandMass dep kn) := by
  let mass := commandMass dep kn
  let u := commandScoreLimit (c.missed : ℝ) c.discontinuities
    ((AlgConfig.ofDeployment dep).outBlock r) mass
  let e := commandScoreReserve (c.missed : ℝ) c.discontinuities
    ((AlgConfig.ofDeployment dep).outBlock r) mass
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
      commandScoreLimit (c.missed : ℝ) c.discontinuities
        ((AlgConfig.ofDeployment dep).outBlock r) (commandMass dep kn) := by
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
    let paid := fun k p => Gap.charge (c.missed : ℝ) c.discontinuities (x p k) (x p (k+1))
    let z := fun k => unifiedMeasure[paid k | commandInformation dep la c hk r k]
    let f := fun k p => (CommandRisk.history (commandMass dep kn) (x p) k).price
      c.missed c.discontinuities (x p k)
    limsup (fun K : ℕ => (∑ k ∈ range K, mse (z k) (f k)) / K) atTop ≤
      ((c.missed : ℝ) + c.discontinuities)^2 * commandScoreLimit (c.missed : ℝ) c.discontinuities
        ((AlgConfig.ofDeployment dep).outBlock r) (commandMass dep kn) := by
  intro x paid z f
  refine command_error_rate dep la c hk r (fun k => mse (z k) (f k)) (sq_nonneg _) fun k =>
    ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  let a := (c.missed : ℝ) + c.discontinuities
  let w := fun p => if x p k then a else (c.missed : ℝ)
  let y := commandOutcome dep la c hk r k
  let q := commandPrediction dep la c hk r k
  have hw (p) : w p ∈ Set.Icc 0 a := by
    unfold w a
    split
    · exact ⟨add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg, le_rfl⟩
    exact ⟨c.missed.coe_nonneg, le_add_of_nonneg_right c.discontinuities.coe_nonneg⟩
  have obs : StronglyMeasurable[commandInformation dep la c hk r k] w := by
    let cost := fun v : Fin (k+1) → Bool =>
      if v ⟨k,Nat.lt_succ_self _⟩ then a else (c.missed : ℝ)
    exact ((measurable_of_countable cost).comp
      (comap_measurable (pastCommands dep la c hk r k))).stronglyMeasurable
  have hs := obs.mono (commandInformation_le dep la c hk r k)
  have bound (u : UnifiedSpace H R → ℝ) (hu : MemLp u 2 unifiedMeasure) :
      MemLp (w * u) 2 unifiedMeasure := by
    refine hu.of_le_mul (c := a) (hs.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw p).1]
    exact mul_le_mul_of_nonneg_right (hw p).2 (norm_nonneg _)
  have eq : paid k = w * y := by
    funext p
    change Gap.charge (c.missed : ℝ) c.discontinuities (x p k) (x p (k+1)) =
      (if x p k then a else (c.missed : ℝ)) * (if !x p (k+1) then 1 else 0)
    cases x p k <;> cases x p (k+1) <;> simp [Gap.charge,a]
  have hy := commandOutcome_memLp dep la c hk r k
  have hq := commandPrediction_memLp dep la c hk r k
  have hpaid : MemLp (paid k) 2 unifiedMeasure := by rw [eq]; exact bound y hy
  have hpred : MemLp (f k) 2 unifiedMeasure := bound q hq
  have he : mse (paid k) (f k) = mse (paid k) (z k) + mse (z k) (f k) :=
    projection_mse (commandInformation_le dep la c hk r k) hpaid
      (obs.mul (commandPrediction_observable dep la c hk r k)) hpred
  refine le_trans (b := mse (paid k) (f k)) ((le_add_of_nonneg_left
    (show 0 ≤ mse (paid k) (z k) from integral_nonneg (fun _ => sq_nonneg _))).trans_eq he.symm) ?_
  unfold mse
  rw [← integral_const_mul]
  refine integral_mono (hpaid.sub hpred).integrable_sq
    ((hy.sub hq).integrable_sq.const_mul _) fun p => ?_
  change (paid k p - f k p)^2 ≤ a^2 * (y p - q p)^2
  rw [eq]
  change (w p * y p - w p * q p)^2 ≤ a^2 * (y p - q p)^2
  rw [← mul_sub,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw p).1 (hw p).2 _) (sq_nonneg _)

end Unisono.Solutions.Tight.Bellman
