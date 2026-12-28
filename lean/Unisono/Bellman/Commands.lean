-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Availability

/-!
# Predicting the receiver's service cost from its local commands

Predict the next proposed mute separately after play and after silence.
Only the former incurs a new interruption. A physical callback can
remove a proposed play, but never create one. Its whole contribution
can be bounded from the device process alone. No assumption on the
accuracy of the sender's delivery forecast is needed for this account.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming.RunMeasurable
open Unisono.Solutions.Adaptive (playAt playAt_mem askedNext_monotone askedNext_succ_of_asked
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

private theorem update_mem {p y : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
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

/-- Reserve the price of a hidden interruption at its preceding
erased play. That slot cannot also be a commanded mute. -/
private def hidden (t : ℝ) (x y : Bool) : ℝ := if x && !y then t else 0

private theorem masks {m d t e : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (ht : m ≤ t) (he : 0 ≤ e) (hde : d ≤ t+e) (a b u v : Bool) :
    charge m d a b + charge m d u v - charge m d (a && u) (b && v) ∈
      Set.Icc 0 (charge t d u v + charge 0 e a b +
        (hidden t a u - hidden t b v)) := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [Set.mem_Icc,charge,hidden,hm,hd] <;>
    first | constructor <;> linarith only [hm,hd,ht,he,hde]
          | linarith only [hm,hd,ht,he,hde]

private theorem mask_price_aux {m d t e : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (ht : m ≤ t) (he : 0 ≤ e) (hde : d ≤ t+e)
    (x y : ℕ → Bool) (h : x 0 = false) (K : ℕ) :
    paid m d K x + paid m d K y - paid m d K (fun k => x k && y k) ∈
      Set.Icc 0 (paid t d K y + paid 0 e K x) := by
  let v k := hidden t (x k) (y k)
  have hs (k : ℕ) := masks hm hd ht he hde (x k) (x (k+1)) (y k) (y (k+1))
  have ht0 : v 0 = 0 := by simp [v,hidden,h]
  have hK : 0 ≤ v K := by unfold v hidden; split; exact hm.trans ht; exact le_rfl
  have hl := sum_nonneg (s := range K) fun k _ => (hs k).1
  have hu := sum_le_sum (s := range K) fun k _ => (hs k).2
  have htelescope : (∑ k ∈ range K, (v k - v (k+1))) = v 0 - v K := by
    rw [← neg_sub (v K) (v 0),← sum_range_sub v,← sum_neg_distrib]
    simp only [neg_sub]
  simp only [sum_sub_distrib,sum_add_distrib] at hl hu htelescope
  refine ⟨hl,hu.trans (add_le_of_nonpos_right ?_)⟩
  exact htelescope.trans_le (sub_nonpos.mpr (ht0.le.trans hK))

/-- Bound the overlap by charging the larger price on every late
slot or by counting only the starts present in the command trace. -/
def width (m d : ℝ) (x y : ℕ → Bool) (K : ℕ) : ℝ :=
  min (paid (max m d) d K y) (paid m d K y + paid 0 (max 0 (d-m)) K x)

theorem mask_price {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (x y : ℕ → Bool) (h : x 0 = false) (K : ℕ) :
    paid m d K x + paid m d K y - paid m d K (fun k => x k && y k) ∈
      Set.Icc 0 (width m d x y K) := by
  have h₁ := mask_price_aux hm hd (le_max_left m d) le_rfl
    (by rw [add_zero]; exact le_max_right ..) x y h K
  have h₂ := mask_price_aux hm hd le_rfl (le_max_left 0 (d-m))
    (sub_le_iff_le_add'.mp (le_max_right ..)) x y h K
  have hz : paid 0 0 K x = 0 := sum_eq_zero fun k _ => by simp [charge]
  rw [hz,add_zero] at h₁
  exact ⟨h₁.1,le_min h₁.2 h₂.2⟩

end Gap

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn

/-- A device property. True exactly when the preceding output could
still be supplied at its callback. -/
def timelyState (d : PlaybackDevice) := Gap.previous fun k => !callbackClosed d k

/-- Upper bound for the cost of overlapping command and callback losses.
No policy or communication state enters. -/
def callbackWidth (c : Weights) (d : PlaybackDevice) (K : ℕ) : ℝ :=
  Gap.paid (max (c.missed : ℝ) c.discontinuities) c.discontinuities K (timelyState d)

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
  have hproposed : commandState dep la c hk p r (k+1) = (playAt ls k).isSome := by
    change (((S) (w.host r) (((S).states w la (n+1)).views (w.host r))).plays k).isSome = _
    rw [asked_step_views (S) w la (n := n) (b := b) (r := r) he.2,Function.update_self,
      unifiedTightSolution_append]
    rfl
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

/-- Use the configured prior count in capture blocks as the observation
mass in slots. The signed estimate below allows any finite mass. -/
def commandMass (dep : Deployment H R) (kn : TightKnobs ℝ) :=
  (AlgConfig.ofDeployment dep).capBlock * kn.priorBlocks

/-- The only remaining callback debit after subtracting the common
Bellman floor is the cost of starting too short a run between late
requests. Source skips are still charged at the actual restart. -/
def commandService (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) : ℝ :=
  let w := W p
  let x := commandState dep la c hk p r
  let d := w.speaker r
  CommandRisk.forecast (commandMass dep kn) x c.missed c.discontinuities K +
    Gap.shortRuns (callbackClosed d) K c.missed c.discontinuities (timelyState d) +
    c.missed * Gap.skips K ((S).plays w la r)

/-- Uniform-in-time estimation cost plus a device-only charge. The
preceding command may disagree with the preceding physical output. -/
theorem commandService_bounds (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let mass := commandMass dep kn
    commandService dep la c hk p r K - receiverLossAt dep la c hk p r K ∈
      Set.Icc (-(commandReserve (c.missed : ℝ) c.discontinuities mass))
        (callbackWidth c ((W p).speaker r) K + (mass+1 : ℝ)*c.missed) := by
  intro mass
  let d := (W p).speaker r
  let x := commandState dep la c hk p r
  let y := timelyState d
  let f := (S).plays (W p) la r
  let m := (c.missed : ℝ)
  let b := (c.discontinuities : ℝ)
  have hm := c.missed.coe_nonneg
  have hb := c.discontinuities.coe_nonneg
  have h := Gap.mask_price hm hb x y rfl K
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
  have heq : commandService dep la c hk p r K - receiverLossAt dep la c hk p r K =
      (Gap.paid m b K x + Gap.paid m b K y - Gap.paid m b K (fun k => x k && y k)) -
        (Gap.paid m b K x - CommandRisk.forecast mass x m b K) := by
    rw [← hxy,h₁,h₂]
    simp only [commandService,receiverLossAt,opportunityLoss,m,b,d,f,x,y,mass]
    ring
  rw [heq]
  constructor
  · simpa only [zero_sub] using sub_le_sub h.1 hf.2
  · simpa only [sub_neg_eq_add,callbackWidth,y,d,m,b] using sub_le_sub (h.2.trans (min_le_left ..)) hf.1

def commandPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (commandService dep la c hk p r (speakerSampleCount dep p r T))

def widthPrefix (T : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal
    (callbackWidth c ((W p).speaker r) (speakerSampleCount dep p r T))

def commandServiceRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, commandPrefix dep la c hk t p ∂unifiedMeasure

def callbackWidthRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, widthPrefix dep c t p ∂unifiedMeasure

omit [Fintype H] [DecidableEq H] pop in
private theorem average_le {a b : Fin R → ℝ} {e : ℝ}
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
    commandPrefix dep la c hk T p ≤ serviceExcess dep la c (kn := kn) T p + widthPrefix dep c T p +
      over := by
  let n r := speakerSampleCount dep p r T
  have h := serviceExcess_bounds dep la c hk T p
  have hp (r) := commandService_bounds dep la c hk p r (n r)
  constructor
  · rw [← add_assoc]
    refine h.2.trans (add_le_add (average_le ?_) le_rfl)
    intro r
    have hr := (hp r).1
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le.mp hr)
  · let cost r := receiverLossAt dep la c hk p r (n r)
    let width r := callbackWidth c ((W p).speaker r) (n r)
    have hs : ∀ r, commandService dep la c hk p r (n r) ≤
        cost r + width r + (commandMass dep kn+1 : ℝ)*c.missed := by
      intro r
      rw [add_assoc]
      exact sub_le_iff_le_add'.mp (hp r).2
    refine (average_le hs).trans (add_le_add ?_ le_rfl)
    refine le_trans ?_ (add_le_add h.1 le_rfl)
    unfold receiverLossPrefix widthPrefix
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_right (sum_le_sum fun _ _ => ENNReal.ofReal_add_le) _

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

/-- The prefix prediction error disappears without exchanging a
limsup and an expectation. Only the overlap with compulsory lateness
can make this upper rate larger than the actual service loss. -/
theorem commandServiceRate_bounds :
    let actual := serviceExcessRate dep la c (kn := kn)
    commandServiceRate dep la c hk ∈ Set.Icc actual (actual + callbackWidthRate dep c) :=
  transfer_rate (g := commandPrefix dep la c hk) (w := widthPrefix dep c)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.coe_ne_top⟩)
    ENNReal.ofReal_ne_top (serviceExcess_measurable dep la c) (commandPrefix_bounds dep la c hk)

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
    commandCost dep la c hk T p ≤ cost + widthPrefix dep c T p + over := by
  obtain ⟨hl,hu⟩ := commandPrefix_bounds dep la c hk T p
  dsimp only [commandCost]
  rw [baseCost_add_service dep la c (kn := kn) T p]
  constructor
  · rw [add_assoc _ (commandPrefix ..)]
    exact add_le_add le_rfl hl
  · rw [add_assoc,add_assoc,← add_assoc (serviceExcess ..)]
    exact add_le_add le_rfl hu

/-- An alternative upper rate for the complete objective. It uses the
joint horizon of the timing charges, command predictions, compulsory
callbacks and actual restart skips. No forecast reserve survives. -/
theorem commandRate_bounds :
    let actual := (S).avgExpectedCost unifiedMeasure (W) la c
    commandRate dep la c hk ∈ Set.Icc actual (actual + callbackWidthRate dep c) :=
  transfer_rate (f := fun t p => (W p).accruedCost ((S).plays (W p) la) c t)
    (g := commandCost dep la c hk) (w := widthPrefix dep c)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.coe_ne_top⟩) ENNReal.ofReal_ne_top
    (unifiedTightSolution_unifiedCompared dep la c hk.speedBound_nonneg).measurableAccrued
    (commandCost_bounds dep la c hk)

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

theorem commandState_measurable (r : Fin R) (k : ℕ) :
    Measurable fun p => commandState dep la c hk p r k := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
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
  have ha := (unifiedTightSolution_codedMeasurable dep la c kn h).comp hv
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

end Unisono.Solutions.Tight.Bellman
