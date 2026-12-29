-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.FirstLate
public import Unisono.Bellman.Decision
public import Unisono.Bellman.Restart
import Unisono.Solutions.Adaptive.UnifiedTightStartup

/-!
# What starting too close to a missed device deadline costs

On the actual receiver path, a start pays exactly the remaining premium
in the binary comparison with compulsory device closures. Once a slot is
timely, so is every later slot of that callback. A late callback can
therefore affect starts in at most n preceding blocks, up to an explicit
residual. Correlation between commands, queueing and device noise is
unrestricted. This comparison leaves the price of not playing and
changes of future state untouched.
-/
@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Starts
open MeasureTheory Filter Finset Callback
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.TraceObjectives
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

private theorem timely_starts (y : ℕ → Bool) (a B : ℕ)
    (h : ∀ i < B-1, y (a+i+1) → y (a+i+1+1)) :
    ∑ i ∈ range B, commandStart y (a+i) ≤ 1 := by
  suffices ∀ n ≤ B, ∑ i ∈ range n, commandStart y (a+i) ≤ (y (a+n)).toNat from
    (this B le_rfl).trans (by cases y (a+B) <;> decide)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [sum_range_succ]
    rw [← Nat.add_assoc]
    by_cases hn0 : n = 0
    · subst n
      simp only [range_zero,sum_empty,zero_add,Nat.add_zero]
      cases ha : y a <;> cases hb : y (a+1) <;> simp [commandStart,ha,hb]
    by_cases hy : y (a+n)
    · have ht : y (a+n+1) := by
        cases n with
        | zero => contradiction
        | succ n => exact h n (by omega) hy
      simpa [commandStart,hy,ht] using ih (by omega)
    · have z := ih (by omega)
      rw [Bool.eq_false_iff.mpr hy,Bool.toNat_false] at z
      rw [Nat.eq_zero_of_le_zero z]
      cases ht : y (a+n+1) <;> simp [commandStart,hy,ht]

private theorem start_and (x y : ℕ → Bool) (k : ℕ) :
    commandStart (fun j => x j && y j) k ≤ commandStart x k + commandStart y k := by
  simp only [commandStart]
  split_ifs <;> first | omega | grind

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ] [TimingSupport pop] [DecidableEq H]
  (dep : Deployment H R) (r : Fin R)

local notation "B" => AlgConfig.outBlock (AlgConfig.ofDeployment dep) r
local notation "W" => unifiedWorld dep
local notation "device" p:max => World.speaker (W p) r

private theorem later (p : UnifiedSpace H R) (b i j : ℕ) (hi : i ≤ j) (hj : j < B)
    (h : callbackClosed (device p) (b*B+i) = false) :
    callbackClosed (device p) (b*B+j) = false := by
  simp only [callbackClosed,block_index dep r p b i (by omega),block_index dep r p b j hj,
    decide_eq_false_iff_not,not_le] at h ⊢
  exact h.trans_le ((device p).out_strictMono.monotone (Nat.add_le_add_left hi _))

private theorem clear_run (p : UnifiedSpace H R) (b j n : ℕ) (hj : j < B)
    (h : callbackClosed (device p) (b*B+j) = false)
    (hf : ∀ l < n, p ∉ Deadline.closed dep r (b+1+l)) :
    ∀ i < n*B+1, callbackClosed (device p) (b*B+j+i) = false := by
  intro i hi
  rw [Nat.add_assoc]
  by_cases hl : j+i < B
  · exact later dep r p b j (j+i) (by omega) hl h
  have hb : 0 < B := by omega
  let q := (j+i)/B
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hb).mpr (by simpa using le_of_not_gt hl)
  have hu : q < n+1 := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.succ_mul]; omega)
  let a := b+1+(q-1)
  have h₀ : callbackClosed (device p) (a*B+0) = false := by
    rw [callbackClosed,block_index dep r p a 0 hb,Nat.add_zero,outBlock_eq,decide_eq_false_iff_not]
    exact hf _ (by omega)
  have he : b*B+(j+i) = a*B + (j+i)%B := by
    rw [show a = b+q by unfold a; omega,Nat.add_mul,Nat.add_assoc]
    exact congrArg (b*B + ·) (Nat.div_add_mod' (j+i) B).symm
  rw [he]
  exact later dep r p a 0 _ (Nat.zero_le _) (Nat.mod_lt _ hb) h₀

variable [Fintype H] (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn)

local notation "M" => (c.missed : ℝ)
local notation "D" => (c.discontinuities : ℝ)
local notation "S" => unifiedTightSolution dep la c kn
local notation "X" p:max => Gap.state (CodedSolution.plays (S) (W p) la r)
local notation "C" => (min B (commandStartCapacity M D B + 1) : ℕ)

include hk in
/-- At most one additional physical start, even if the same delay has
erased several commands in a block. -/
theorem per_callback (p : UnifiedSpace H R) (b : ℕ) :
    ∑ j ∈ range B, commandStart (X p) (b*B+j) ≤ C := by
  apply le_min
  · exact (sum_le_sum (g := fun _ => (1 : ℕ)) fun _ _ => by
      unfold commandStart; split <;> simp).trans_eq (by simp)
  let y := timelyState (device p)
  have h : ∑ j ∈ range B, commandStart y (b*B+j) ≤ 1 := by
    apply timely_starts
    intro i hi
    simp only [y,timelyState,Gap.previous,Bool.not_eq_true']
    exact later dep r p b i (i+1) (by omega) (by omega)
  rw [commandState_played dep la c hk p r]
  refine le_trans ?_ (Nat.add_le_add (command_starts_per_callback dep la c hk p r b) h)
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => start_and ..

local notation "gate" p:max => callbackClosed (device p)
local notation "K" t:max p:max => speakerSampleCount dep p r t
local notation "cmd" p:max => commandState dep la c hk p r

/-- Positive only on a physical start immediately preceding a short
open run in the compulsory callback mask. No charge on an erased play. -/
def paid (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (N k : ℕ) : ℝ :=
  let x := Gap.state ((unifiedTightSolution dep la c kn).plays (W p) la r)
  commandStart x k * Gap.premium M D (gate p) N k

local notation "price" => paid dep r la c kn

omit [Fintype H] in
private theorem paid_mem (p : UnifiedSpace H R) (N k : ℕ) :
    price p N k ∈ Set.Icc 0 D := by
  have hv := Gap.premium_mem (gate p) N c.missed.coe_nonneg c.discontinuities.coe_nonneg k
  unfold paid commandStart
  dsimp only
  split
  · simpa only [Nat.cast_one,one_mul] using hv
  · simp only [Nat.cast_zero,zero_mul]
    exact ⟨le_rfl,c.discontinuities.coe_nonneg⟩

/-- In the signed decision comparison, this is exactly the whole
issued-play branch. The other branch prices unissued plays. -/
theorem paid_eq (t : Time) (p : UnifiedSpace H R) {k : ℕ} (h : k < K t p) :
    price p (K t p) k =
      if (cmd p) (k+1) then slotLoss dep la c (kn := kn) t r k p else 0 := by
  have hx : (X p) (k+1) = ((cmd p) (k+1) && !(gate p) k) := by
    rw [commandState_played dep la c hk p r]
    rfl
  rw [slotLoss_eq]
  change (commandStart (X p) k : ℝ) * Gap.premium M D (gate p) (K t p) k = _
  by_cases h₀ : (gate p) k = false
  · have ht : Gap.premium M D (gate p) (K t p) k =
        max 0 (Gap.premium M D (gate p) (K t p) (k+1)-M) := by
      unfold Gap.premium
      rw [show K t p - k = K t p - (k+1) + 1 by omega,Gap.scan,h₀]
      rfl
    rw [ht]
    cases hy : (cmd p) (k+1) <;> cases hz : (X p) k <;>
      simp [commandStart,hx,h₀,h,hy,hz]
  · simp [commandStart,hx,h₀]

omit pop [Fintype H] [DecidableEq H] in
private theorem premium_mono {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    {a b : ℕ → Bool} (hab : ∀ j, a j → b j) (N k : ℕ) :
    Gap.premium m d a N k ≤ Gap.premium m d b N k := by
  unfold Gap.premium
  generalize N-k = n
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    cases h : b k with
    | true =>
      have hv := (Gap.premium_mem a (k+(n+1)) hm hd k).2
      rw [Gap.premium,Nat.add_sub_cancel_left] at hv
      conv_rhs => rw [Gap.scan,h]
      exact hv
    | false =>
      have h₀ : a k = false := Bool.eq_false_iff.mpr fun he =>
        Bool.false_ne_true (h.symm.trans (hab k he))
      rw [Gap.scan,Gap.scan,h,h₀]
      exact max_le_max le_rfl (sub_le_sub (ih (k+1)) le_rfl)

/-- The replay prices starts with every local restriction included.
This upper-bounds the deadline-only play branch slot by slot. -/
theorem paid_le_position (p : UnifiedSpace H R) {N k : ℕ} (h : k < N) :
    price p N k ≤
      if (X p) (k+1) then Position.errorAt dep la c hk p r N k else 0 := by
  let a := Position.closed dep la c hk p r
  by_cases hy : (X p) (k+1)
  · have hm : Gap.premium M D (gate p) N k ≤ Gap.premium M D a N k :=
      premium_mono c.missed.coe_nonneg c.discontinuities.coe_nonneg
        (fun i => (Position.masks dep la c hk p r i).1) N k
    rw [ite_eq_left hy,(Position.play_error dep la c hk p r h hy).1]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  · simp [paid,commandStart,hy]

/-- Charge unissued plays and skipped frames on the actual positions.
This retains both the cost of ending a run and of waiting to start. -/
def remaining (t : Time) (p : UnifiedSpace H R) : ℝ :=
  (∑ k ∈ range (K t p), if (cmd p) (k+1) then 0 else slotLoss dep la c (kn := kn) t r k p) +
    M * Gap.skips (K t p) ((S).plays (W p) la r)

theorem receiver_eq (t : Time) (p : UnifiedSpace H R) :
    receiverLossAt dep la c hk p r (K t p) = remaining dep r la c hk t p +
      ∑ k ∈ range (K t p), price p (K t p) k := by
  rw [receiverLossAt_eq_slots,remaining,add_right_comm _ (_ * _),← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun k hk' => ?_)
  rw [paid_eq dep r la c hk t p (mem_range.mp hk')]
  split <;> simp

section Price
variable (n : ℕ)

private def tail (c : Weights) (bs n : ℕ) : ℝ :=
  max 0 ((c.discontinuities : ℝ) - (↑(n*bs+1) : ℝ) * c.missed)

private def extra (c : Weights) (bs n : ℕ) : ℝ :=
  max 0 ((c.discontinuities : ℝ) - c.missed) - tail c bs n

omit pop [Fintype H] [DecidableEq H] in
private theorem extra_nonneg (bs : ℕ) : 0 ≤ extra c bs n := by
  have hm := c.missed.coe_nonneg
  unfold extra tail
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact sub_nonneg.mpr (max_le_max le_rfl
    (sub_le_sub_left (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hm)) _))

private def late (p : UnifiedSpace H R) (b : ℕ) : ℝ :=
  if p ∈ Deadline.closed dep r b then 1 else 0

local notation "L" p:max => late dep r p
local notation "tailFee" => tail c B n
local notation "extraFee" => extra c B n
local notation "base" => ((C : ℝ) * tailFee)
local notation "surcharge" => ((n : ℝ) * ((C : ℝ) * extraFee))

omit [Fintype H] in
private theorem late_nonneg (p : UnifiedSpace H R) (b : ℕ) : 0 ≤ (L p) b := by
  unfold late
  split <;> simp

omit [Fintype H] in
private theorem start_price (p : UnifiedSpace H R) (N b j : ℕ) (hj : j < B)
    (h : (X p) (b*B+j+1)) :
    Gap.premium M D (gate p) N (b*B+j) ≤
      tailFee + (∑ l ∈ range n, (L p) (b+1+l)) * extraFee := by
  have hm := c.missed.coe_nonneg
  have hd := c.discontinuities.coe_nonneg
  have ht : (gate p) (b*B+j) = false := by
    apply Bool.eq_false_iff.mpr
    intro h₀
    rw [Gap.state,callbackClosed_none la (S) (W p) r _ h₀] at h
    contradiction
  by_cases hf : ∀ l < n, p ∉ Deadline.closed dep r (b+1+l)
  · have hclear := clear_run dep r p b j n hj ht hf
    exact (Position.premium_le_of_open hm hd _ N _ _ hclear).trans
      (le_add_of_nonneg_right (mul_nonneg
        (sum_nonneg fun _ _ => late_nonneg dep r p _) (extra_nonneg c n B)))
  push Not at hf
  obtain ⟨l,hl,hz⟩ := hf
  have hc : 1 ≤ ∑ i ∈ range n, (L p) (b+1+i) := by
    have hu := single_le_sum (f := fun i => (L p) (b+1+i))
      (fun _ _ => late_nonneg dep r p _) (mem_range.mpr hl)
    simpa only [late,hz,↓reduceIte] using hu
  have h₀ := Position.premium_le_of_open hm hd (gate p) N (b*B+j) 1 (by
    intro i hi
    simpa only [show i = 0 by omega,Nat.add_zero] using ht)
  rw [Nat.cast_one,one_mul] at h₀
  refine h₀.trans ?_
  rw [show max 0 (D-M) = tailFee + extraFee by unfold extra; ring]
  exact add_le_add le_rfl (le_mul_of_one_le_left (extra_nonneg c n B) hc)

include hk in
private theorem block_price (p : UnifiedSpace H R) (N b : ℕ) :
    ∑ j ∈ range B, price p N (b*B+j) ≤
      base + (∑ l ∈ range n, (L p) (b+1+l)) * ((C : ℝ) * extraFee) := by
  let count := ∑ l ∈ range n, (L p) (b+1+l)
  let unit := tailFee + count * extraFee
  have hu : 0 ≤ unit := add_nonneg (le_max_left ..) (mul_nonneg
    (sum_nonneg fun _ _ => late_nonneg dep r p _) (extra_nonneg c n B))
  have hc : (∑ j ∈ range B, (commandStart (X p) (b*B+j) : ℝ)) ≤ (C : ℝ) := by
    exact_mod_cast per_callback dep r la c hk p b
  refine le_trans (b := (∑ j ∈ range B, (commandStart (X p) (b*B+j) : ℝ)) * unit) ?_
    ((mul_le_mul_of_nonneg_right hc hu).trans_eq ?_)
  · rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    change (commandStart (X p) (b*B+j) : ℝ) * _ ≤ _
    by_cases h : (X p) (b*B+j+1)
    · exact mul_le_mul_of_nonneg_left (start_price dep r la c (kn := kn) n p N b j
        (mem_range.mp hj) h) (Nat.cast_nonneg _)
    · simp [commandStart,h]
  · unfold unit count
    ring

/- Shifting the count by j+1 places includes at most n extra
callbacks on the right. No stationarity at the initial time is used. -/
omit pop [Fintype H] [DecidableEq H] in
private theorem count_ahead (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ℕ) :
    ∑ b ∈ range h, ∑ j ∈ range n, f (b+1+j) ≤ (n : ℝ) * ∑ i ∈ range (h+n), f i := by
  rw [sum_comm]
  have shifted (j : ℕ) (hj : j < n) :
      ∑ b ∈ range h, f (b+1+j) ≤ ∑ i ∈ range (h+n), f i := by
    have he := sum_range_add f (1+j) h
    have ht := sum_le_sum_of_subset_of_nonneg (f := f)
      (range_mono (show 1+j+h ≤ h+n by omega)) (fun i _ _ => hf i)
    rw [he] at ht
    have hz : 0 ≤ ∑ i ∈ range (1+j), f i := sum_nonneg fun i _ => hf i
    refine le_trans ?_ ((le_add_of_nonneg_left hz).trans ht)
    exact le_of_eq (sum_congr rfl fun b _ => congrArg f (by omega))
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    (sum_le_sum (s := range n) fun j hj => shifted j (mem_range.mp hj))

local notation "horizon" t:max => Deadline.horizon dep r t

include hk in
private theorem prefix_price (p : UnifiedSpace H R) (t : Time) :
    ∑ k ∈ range (K t p), price p (K t p) k ≤
      ((horizon t : ℝ)*base + surcharge * ∑ b ∈ range (horizon t+n), (L p) b) +
        D * (K 0 p : ℝ) := by
  let h := horizon t
  let f := price p (K t p)
  have hK : K t p ≤ h*B + K 0 p := by
    have hh : sampleBudget dep t ≤ h*B := by
      rw [outBlock_eq]
      exact count_cover (dep.devBlockSize_pos _) _
    exact (speaker_count_le_budget dep p r t).trans
      ((Nat.add_le_add_left hh _).trans_eq (Nat.add_comm ..))
  have hn : ∑ i ∈ range (K t p), f i ≤ ∑ i ∈ range (h*B+K 0 p), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hK) fun i _ _ =>
      (paid_mem dep r la c (kn := kn) p _ i).1
  rw [sum_range_add,sum_blocks] at hn
  refine hn.trans (add_le_add ?_ ?_)
  · refine le_trans (sum_le_sum fun b _ => block_price dep r la c hk n p (K t p) b) ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
    refine add_le_add le_rfl ?_
    have he := mul_le_mul_of_nonneg_right
      (count_ahead n (L p) (late_nonneg dep r p) h)
      (mul_nonneg (Nat.cast_nonneg C) (extra_nonneg c n B))
    exact he.trans_eq (by unfold h; ring)
  · refine le_trans (sum_le_sum (g := fun _ => D) fun i _ =>
      (paid_mem dep r la c (kn := kn) p (K t p) _).2) ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

private def envelope (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal ((horizon t : ℝ)*base) + ENNReal.ofReal surcharge *
    ∑ b ∈ range (horizon t+n), (Deadline.closed dep r b).indicator (fun _ => 1) p

omit [Fintype H] in
private theorem measurable_late (b : ℕ) :
    Measurable ((Deadline.closed dep r b).indicator (fun _ => (1 : ℝ≥0∞))) :=
  measurable_const.indicator (Deadline.measurable_closed dep r b)

omit [Fintype H] in
private theorem measurable_envelope (t : Time) : Measurable (envelope dep r c n t) := by
  unfold envelope
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum (range (horizon t+n)) fun b _ => measurable_late dep r b))

include hk in
private theorem price_prefix (p : UnifiedSpace H R) (t : Time) :
    ENNReal.ofReal (∑ k ∈ range (K t p), price p (K t p) k) ≤
      envelope dep r c n t p + c.discontinuities * (K 0 p : ℝ≥0∞) := by
  refine (ENNReal.ofReal_le_ofReal (prefix_price dep r la c hk n p t)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (extra_nonneg c n B))),
      ENNReal.ofReal_sum_of_nonneg (fun b _ => late_nonneg dep r p b)]
    exact le_of_eq (congrArg (_ * ·) (sum_congr rfl fun b _ => by
      simp only [late,Set.indicator_apply]
      split <;> simp))
  · rw [ENNReal.ofReal_mul c.discontinuities.coe_nonneg,ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast]

local notation "tick" => dep.rate * Real.exp maxClockLogRate / (B : ℝ)
local notation "lim" a:max => startLimit M D dep.rate (dep.speakerLead r) B a n
local notation "valid" a:max => a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)

omit [Fintype H] in
private theorem late_rate {a : ℝ} (ha : valid a) :
    longRun (fun t => ∑ b ∈ range (horizon t+n), unifiedMeasure (Deadline.closed dep r b)) ≤
      ENNReal.ofReal (Deadline.limit dep r a) := by
  refine le_trans ?_ (Deadline.closed_rate dep r ha)
  refine drop_constant (ENNReal.natCast_ne_top n) fun t => ?_
  rw [sum_range_add]
  refine add_le_add le_rfl ?_
  exact (sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun _ _ => prob_le_one).trans_eq (by simp)

omit [Fintype H] [DecidableEq H] [TimingSupport pop] in
private theorem limit_eq (a : ℝ) :
    lim a = tick * base + Deadline.limit dep r a * surcharge := by
  unfold startLimit firstLateLimit
  rw [maxClockLogRateK_eq,outBlock_eq]
  rfl

omit [Fintype H] [DecidableEq H] in
private theorem terms_nonneg {a : ℝ} (ha : valid a) :
    0 ≤ tick * base ∧ 0 ≤ Deadline.limit dep r a * surcharge := by
  have ht := div_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le)
    (Nat.cast_nonneg B : 0 ≤ (B : ℝ))
  exact ⟨mul_nonneg ht (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)),
    mul_nonneg (Deadline.limit_nonneg dep r ha)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (extra_nonneg c n B)))⟩

omit [Fintype H] in
private theorem envelope_rate {a : ℝ} (ha : valid a) :
    longRun (fun t => ∫⁻ p, envelope dep r c n t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (lim a) := by
  have hb : 0 ≤ base := mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  have hs : 0 ≤ surcharge :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (extra_nonneg c n B))
  have he := terms_nonneg dep r c n ha
  rw [limit_eq,ENNReal.ofReal_add he.1 he.2,mul_comm (Deadline.limit dep r a),ENNReal.ofReal_mul hs]
  have hf := Deadline.affine dep r hb 0
  rw [← outBlock_eq] at hf
  simp only [add_zero] at hf
  refine le_trans ?_ ((longRun_add_le _ _).trans (add_le_add hf
    ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
      (mul_le_mul_right (late_rate dep r n ha) _))))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  unfold envelope
  dsimp only
  have hm := measurable_late dep r
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ (Finset.measurable_sum (range (horizon t+n)) fun b _ => hm b),lintegral_finsetSum _ fun b _ => hm b]
  refine le_of_eq (congrArg (_ + ·) (congrArg (_ * ·) (sum_congr rfl fun b _ => ?_)))
  rw [lintegral_indicator (Deadline.measurable_closed dep r b),setLIntegral_const,one_mul]

end Price

local notation "invR" => (R : ℝ≥0∞)⁻¹

/-- On the actual trace, the service debit for issuing play is the
best saving from cancelling it with the benefit of hindsight. -/
theorem paid_eq_cancel (t : Time) (p : UnifiedSpace H R) (k : ℕ) :
    price p (K t p) k = max 0 (Decision.cancelGain dep la c hk t r k p) := by
  rw [Decision.cancelGain_price]
  by_cases h : k < K t p
  · exact paid_eq dep r la c hk t p h
  simp only [paid,Gap.premium,Nat.sub_eq_zero_of_le (le_of_not_gt h),Gap.scan,mul_zero,
    slotLoss,ite_eq_right h,ite_self]

def paidPrefix (kn : TightKnobs ℝ) (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  invR * ∑ i, ENNReal.ofReal (∑ k ∈ range (speakerSampleCount dep p i t),
    paid dep i la c kn p (speakerSampleCount dep p i t) k)

/-- Even a rule with access to future device failures cannot save
more in the single-decision service comparison. -/
def paidRate (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, paidPrefix dep la c kn t p ∂unifiedMeasure

/-- Accumulate the maximum saving at each actual request when the
decision can see the receiver history and can delete the command.
These local savings do not change the incoming states of later slots. -/
def cancellationRate : ℝ≥0∞ :=
  longRun fun t => invR * ∑ i, ∑' k, ENNReal.ofReal
    (Selection.opportunity (Decision.cancelPosterior dep la c hk t i k))

theorem paid_integral (t : Time) :
    Measurable (paidPrefix dep la c kn t) ∧
    (∫⁻ p, paidPrefix dep la c kn t p ∂unifiedMeasure) =
      invR * ∑ i, ∑' k, ENNReal.ofReal
        (Selection.opportunity (Decision.cancelGain dep la c hk t i k)) := by
  let z := Decision.cancelGain dep la c hk t
  let q := fun i k p => ENNReal.ofReal (max 0 (z i k p))
  have hm (i k) : Measurable (q i k) :=
    (measurable_const.max (Decision.cancelGain_measurable dep la c hk t i k)).ennreal_ofReal
  have hs (i) := Measurable.tsum (L := .unconditional ℕ) (hm i)
  have he : paidPrefix dep la c kn t = fun p => invR * ∑ i, ∑' k, q i k p := by
    funext p
    unfold paidPrefix
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    have hx (k : ℕ) (h : k ∉ range (speakerSampleCount dep p i t)) : q i k p = 0 := by
      have hk' : ¬k < speakerSampleCount dep p i t := mt mem_range.mpr h
      unfold q z
      rw [← paid_eq_cancel dep i la c hk t p k]
      simp only [paid,Gap.premium,Nat.sub_eq_zero_of_le (le_of_not_gt hk'),Gap.scan,mul_zero,
        ENNReal.ofReal_zero]
    rw [tsum_eq_sum hx,ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      (paid_mem dep i la c (kn := kn) p _ k).1)]
    exact sum_congr rfl fun k _ => congrArg _ (paid_eq_cancel dep i la c hk t p k)
  rw [he]
  have hm' := Finset.measurable_sum univ fun i _ => hs i
  refine ⟨measurable_const.mul hm',?_⟩
  rw [lintegral_const_mul _ hm',lintegral_finsetSum _ fun i _ => hs i]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [lintegral_tsum fun k => (hm i k).aemeasurable]
  refine tsum_congr fun k => ?_
  have hi := Selection.opportunity_integrable
    ((Decision.cancelGain_memLp dep la c hk t i k).integrable (by norm_num))
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
    le_max_left ..)).symm

/-- The same paid charge bounds every local Bayesian cancellation
over the infinite horizon without any filter performance assumption. -/
theorem cancellation_le_paid :
    cancellationRate dep la c hk ≤ paidRate dep la c kn := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [(paid_integral dep la c hk t).2]
  exact mul_le_mul_right (sum_le_sum fun i _ => tsum_le_tsum fun k =>
    ENNReal.ofReal_le_ofReal (Decision.cancellation_le dep la c hk t i k)) _

/-- The best gain from cancelling this command, even with future
deadline information, is at most the uncovered part of its break price.
On a mute, an erased command, or a continuation both sides vanish. -/
theorem cancel_le_startPrice (t : Time) (p : UnifiedSpace H R) (k : ℕ) :
    max 0 (Decision.cancelGain dep la c hk t r k p) ≤
      Position.startPrice dep la c hk p r k := by
  rw [← paid_eq_cancel dep r la c hk t p k]
  have hn : 0 ≤ Position.startPrice dep la c hk p r k :=
    mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  by_cases h : k < K t p
  · refine (paid_le_position dep r la c hk p h).trans ?_
    split
    next hy => exact (Position.play_error dep la c hk p r h hy).2
    · exact hn
  simpa only [paid,Gap.premium,Nat.sub_eq_zero_of_le (le_of_not_gt h),Gap.scan,mul_zero] using hn

theorem paidRate_le_startWidth :
    paidRate dep la c kn ≤ servicePriceRate dep (Position.startWidth dep la c hk) := by
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun i _ =>
      ENNReal.ofReal_le_ofReal (sum_le_sum fun k _ => ?_)) _) _)
  rw [paid_eq_cancel dep i la c hk t p k]
  exact cancel_le_startPrice dep i la c hk t p k

/-- Actual cost above the compulsory service value, omitting just the
cost of issuing play. Unissued commands retain their full debit. -/
def remainingRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, invR * ∑ i, ENNReal.ofReal (remaining dep i la c hk t p)
    ∂unifiedMeasure

/-- Per-speaker analysis horizons and queue allowances need not agree.
Neither number enters the algorithm. -/
def meanLimit (a : Fin R → ℝ) (n : Fin R → ℕ) : ℝ :=
  speakerMean fun i => startLimit M D dep.rate (dep.speakerLead i)
    ((AlgConfig.ofDeployment dep).outBlock i) (a i) (n i)

private theorem remaining_le :
    remainingRate dep la c hk ≤ serviceExcessRate dep la c (kn := kn) := by
  rw [serviceExcessRate_eq dep la c hk]
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono fun p => mul_le_mul_right (sum_le_sum fun i _ =>
      ENNReal.ofReal_le_ofReal ?_) _) _)
  rw [receiver_eq dep i la c hk t p]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ => (paid_mem dep i la c (kn := kn) p _ k).1)

include hk in
private theorem aggregate (n : Fin R → ℕ) (t : Time) :
    (∫⁻ p, paidPrefix dep la c kn t p ∂unifiedMeasure) ≤
      invR * (∑ i, ∫⁻ p, envelope dep i c (n i) t p ∂unifiedMeasure) +
      preCaptureMean dep {c with missed := c.discontinuities} := by
  let u := {c with missed := c.discontinuities}
  have h (p : UnifiedSpace H R) : paidPrefix dep la c kn t p ≤
      invR * (∑ i, envelope dep i c (n i) t p) + preCaptureCost dep u p := by
    unfold preCaptureCost u
    rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p 0)]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [mul_left_comm (c.discontinuities : ℝ≥0∞),mul_sum _ _ (c.discontinuities : ℝ≥0∞),
      ← mul_add,← sum_add_distrib]
    exact mul_le_mul_right (sum_le_sum fun i _ => price_prefix dep i la c hk (n i) p t) _
  refine (lintegral_mono h).trans_eq ?_
  have hm := Finset.measurable_sum univ fun i _ => measurable_envelope dep i c (n i) t
  rw [lintegral_add_right _ (measurable_preCaptureCost dep u),lintegral_const_mul _ hm,
    lintegral_finsetSum _ fun i _ => measurable_envelope dep i c (n i) t]
  rfl

include hk in
/-- Full-prior bound for the issued-play branch alone. The one-time
pre-capture charge has finite expectation, so it adds no rate. -/
theorem paidRate_le (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    paidRate dep la c kn ≤ ENNReal.ofReal (meanLimit dep c a n) := by
  have hp (i : Fin R) : 0 ≤ startLimit M D dep.rate (dep.speakerLead i)
      ((AlgConfig.ofDeployment dep).outBlock i) (a i) (n i) := by
    rw [limit_eq]
    have h := terms_nonneg dep i c (n i) (ha i)
    exact add_nonneg h.1 h.2
  let g (i : Fin R) (t : Time) := ∫⁻ p, envelope dep i c (n i) t p ∂unifiedMeasure
  have he := longRun_speakerMean (f := g) hR hp (fun i => envelope_rate dep i c (n i) (ha i))
  exact (drop_constant (preCaptureMean_ne_top dep {c with missed := c.discontinuities})
    (aggregate dep la c hk n)).trans he

theorem cancellationRate_le (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    cancellationRate dep la c hk ≤ ENNReal.ofReal (meanLimit dep c a n) :=
  (cancellation_le_paid dep la c hk).trans (paidRate_le dep la c hk hR ha n)

/-- Even the best selection based on the Bayesian posterior of the
cancellation gain cannot save more than either of these two rates. -/
theorem cancellationRate_le_runs (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    cancellationRate dep la c hk ≤ min (ENNReal.ofReal (meanLimit dep c a n))
      (servicePriceRate dep (Position.startWidth dep la c hk)) :=
  le_min (cancellationRate_le dep la c hk hR ha n)
    ((cancellation_le_paid dep la c hk).trans (paidRate_le_startWidth dep la c hk))

private theorem service_le_branches :
    serviceExcessRate dep la c (kn := kn) ≤ remainingRate dep la c hk + paidRate dep la c kn := by
  rw [serviceExcessRate_eq dep la c hk]
  refine le_trans ?_ (longRun_add_le _ _)
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [← lintegral_add_right _ (paid_integral dep la c hk t).1]
  refine lintegral_mono fun p => ?_
  unfold receiverLossPrefix paidPrefix
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun i _ => ?_) _
  rw [receiver_eq dep i la c hk t p]
  exact ENNReal.ofReal_add_le

/-- Remove only the issued-play branch. Remaining charges are kept
jointly on the same physical trajectory. -/
theorem service_bounds (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    serviceExcessRate dep la c (kn := kn) ∈ Set.Icc (remainingRate dep la c hk)
      (remainingRate dep la c hk + ENNReal.ofReal (meanLimit dep c a n)) :=
  ⟨remaining_le dep la c hk, (service_le_branches dep la c hk).trans
    (add_le_add le_rfl (paidRate_le dep la c hk hR ha n))⟩

/-- A second price for exactly the same branch, with the actual cache
and no device-tail approximation. -/
theorem service_le_runs :
    serviceExcessRate dep la c (kn := kn) ≤ remainingRate dep la c hk +
      servicePriceRate dep (Position.startWidth dep la c hk) :=
  (service_le_branches dep la c hk).trans (add_le_add le_rfl (paidRate_le_startWidth dep la c hk))

/-- Remaining issue decisions, priced only where the receiver did
not request play. A position need not have been feasible. -/
def withheldRate : ℝ≥0∞ :=
  longRun fun t => invR * ∑ i, ∑' k, ENNReal.ofReal
    (Selection.opportunity (Decision.withheldGain dep la c hk t i k))

private theorem service_branches (t : Time) :
    (∫⁻ p, receiverLossPrefix dep la c hk t p ∂unifiedMeasure) =
      (invR * (∑ i, ∑' k, ENNReal.ofReal
        (Selection.opportunity (Decision.withheldGain dep la c hk t i k))) +
        ∫⁻ p, paidPrefix dep la c kn t p ∂unifiedMeasure) +
        ∫⁻ p, skipPrefix dep la c (kn := kn) t p ∂unifiedMeasure := by
  rw [receiverLossPrefix_integral, (paid_integral dep la c hk t).2, ← mul_add, ← sum_add_distrib]
  refine congrArg (· + _) (congrArg _ (sum_congr rfl fun i _ => ?_))
  rw [← tsum_add]
  refine tsum_congr fun k => ?_
  rw [Decision.mean_slot_branches dep la c hk t i k]
  exact ENNReal.ofReal_add (integral_nonneg fun _ => le_max_left ..)
    (integral_nonneg fun _ => le_max_left ..)

/-- Price the difference between the unissued branch and the actual
service excess. The skip charge retains the full-prior mute rate. -/
theorem service_withheld_bounds (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    serviceExcessRate dep la c (kn := kn) ∈ Set.Icc (withheldRate dep la c hk)
      (withheldRate dep la c hk + ENNReal.ofReal (meanLimit dep c a n) +
        Restart.skipBudget dep la c kn) := by
  rw [serviceExcessRate_eq dep la c hk]
  simp only [service_branches]
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun _ =>
      ENNReal.div_le_div_right ((le_add_right le_rfl).trans (le_add_right le_rfl)) _)
  refine (longRun_add_le _ _).trans (add_le_add ?_ (Restart.skipRate_le dep la c hk))
  exact (longRun_add_le _ _).trans (add_le_add le_rfl (paidRate_le dep la c hk hR ha n))

local notation "q" => skipPerMute kn.speedBound M
local notation "mass" => commandMass dep kn

/-- A stop can only have its full price when the preceding command
was play. A long commanded mute pays only M per additional sample. -/
private theorem withheld_le_command (t : Time) (p : UnifiedSpace H R) (k : ℕ) :
    (if (cmd p) (k+1) then 0 else slotLoss dep la c (kn := kn) t r k p) ≤
      Gap.charge M D ((cmd p) k) ((cmd p) (k+1)) := by
  have hv := (Gap.premium_mem (gate p) (K t p) c.missed.coe_nonneg
    c.discontinuities.coe_nonneg (k+1)).1
  have hm := c.missed.coe_nonneg
  have hd := c.discontinuities.coe_nonneg
  rw [Gap.charge,slotLoss_eq,commandState_played dep la c hk p r]
  cases hn : (cmd p) (k+1)
  · cases hb : (cmd p) k <;>
      simp only [hn,hb,Bool.false_eq_true,↓reduceIte,Bool.false_and,Bool.true_and] <;>
      split_ifs <;> first | apply max_le <;> linarith only [hv,hm,hd]
                          | linarith only [hv,hm,hd]
  · exact le_rfl

def forecast (t : Time) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  invR * ∑ i, ENNReal.ofReal (CommandRisk.forecast mass
    (commandState dep la c hk p i) M D (speakerSampleCount dep p i t))

def forecastRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, forecast dep la c hk t p ∂unifiedMeasure

private theorem remaining_prefix (t : Time) (p : UnifiedSpace H R) :
    remaining dep r la c hk t p ≤
      CommandRisk.forecast mass (cmd p) M D (K t p) +
        M * Gap.skips (K t p) ((S).plays (W p) la r) + commandReserve M D mass := by
  rw [add_right_comm]
  refine add_le_add (le_trans ?_ (sub_le_iff_le_add'.mp
    (CommandRisk.bounds mass (cmd p) c.missed.coe_nonneg c.discontinuities.coe_nonneg (K t p)).2)) le_rfl
  exact sum_le_sum fun k _ => withheld_le_command dep r la c hk t p k

private theorem remaining_forecast :
    remainingRate dep la c hk ≤ forecastRate dep la c hk + Restart.skipBudget dep la c kn := by
  have h (t : Time) (p : UnifiedSpace H R) :
      invR * ∑ i, ENNReal.ofReal (remaining dep i la c hk t p) ≤
      (forecast dep la c hk t p + Restart.debit dep la c kn q t p) +
        ENNReal.ofReal (commandReserve M D mass) := by
    refine (command_average_le (fun i => remaining_prefix dep i la c hk t p)).trans
      (add_le_add (le_trans ?_ (add_le_add le_rfl (Restart.skipPrefix_le dep la c hk t p))) le_rfl)
    unfold forecast skipPrefix
    rw [← mul_add,← sum_add_distrib]
    exact mul_le_mul_right (sum_le_sum fun _ _ => ENNReal.ofReal_add_le) _
  have h' := rate_le_of_prefix ENNReal.ofReal_ne_top h
  simp only [lintegral_add_right' _ (Restart.debit_aemeasurable dep la c (kn := kn) q _)] at h'
  exact h'.trans ((longRun_add_le _ _).trans
    (add_le_add le_rfl (Restart.debit_rate dep la c (kn := kn) q)))

/-- All remaining policy-dependent terms in this service bound are
computed from earlier command bits. The other terms price starts near
device closures, clock drift and the loss of issued play commands. -/
def forecastBudget (a : Fin R → ℝ) (n : Fin R → ℕ) : ℝ≥0∞ :=
  forecastRate dep la c hk +
    (ENNReal.ofReal (restartSkipRate dep.rate kn.speedBound M) +
      ENNReal.ofReal q * (Restart.predictionRate dep la c hk + ENNReal.ofReal (erasureLimit dep a))) +
    ENNReal.ofReal (meanLimit dep c a n)

/-- Value of the positive posterior advantage on unissued slots.
The binary comparison omits audio availability, so some of those
play decisions can be infeasible in the original control problem. -/
def posteriorWithheldRate : ℝ≥0∞ :=
  longRun fun t => invR * ∑ i, ∑' k, ENNReal.ofReal
    (Selection.opportunity (Decision.withheldPosterior dep la c hk t i k))

theorem service_prediction_bounds (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))
    (n : Fin R → ℕ) :
    serviceExcessRate dep la c (kn := kn) ∈ Set.Icc (posteriorWithheldRate dep la c hk)
      (forecastBudget dep la c hk a n) := by
  constructor
  · refine le_trans ?_ (service_withheld_bounds dep la c hk hR ha n).1
    exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (mul_le_mul_right (sum_le_sum fun i _ => tsum_le_tsum fun k =>
        ENNReal.ofReal_le_ofReal (Decision.withheld_bounds dep la c hk t i k).1) _) _)
  · exact (service_bounds dep la c hk hR ha n).2.trans (add_le_add
      ((remaining_forecast dep la c hk).trans (add_le_add le_rfl (add_le_add le_rfl
        (mul_le_mul_right (Restart.muteRate_bounds dep la c hk hR ha).2 _)))) le_rfl)

section Service
local notation "ready" p:max => timelyState (device p)
local notation "slots" t:max => Deadline.horizon dep r t
local notation "charge" p:max k:max => Gap.charge M D ((ready p) k) ((ready p) (k+1))

private def delayed (p : UnifiedSpace H R) (b j : ℕ) : ℝ :=
  if p ∈ slotExposure dep r b j then 1 else 0

omit [Fintype H] in
private theorem delayed_nonneg (p : UnifiedSpace H R) (b j : ℕ) :
    0 ≤ delayed dep r p b j := by unfold delayed; split <;> norm_num

omit [Fintype H] in
private theorem callback_block (p : UnifiedSpace H R) (b : ℕ) :
    ∑ j ∈ range B, charge p (b*B+j) ≤
      M * (∑ j ∈ range B, delayed dep r p b j) + D * late dep r p b := by
  have hb : 0 < B := by rw [outBlock_eq]; exact dep.devBlockSize_pos _
  have h (j : ℕ) (hj : j ∈ range B) : charge p (b*B+j) ≤
      M * delayed dep r p b j + if j = 0 then D * late dep r p b else 0 := by
    have hn := mul_nonneg c.missed.coe_nonneg (delayed_nonneg dep r p b j)
    have hd := mul_nonneg c.discontinuities.coe_nonneg (late_nonneg dep r p b)
    by_cases he : (gate p) (b*B+j) = true
    · rw [delayed,ite_eq_left (closed_slot_exposed dep r p b j (mem_range.mp hj) he),mul_one]
      cases j with
      | zero =>
        have hc : p ∈ Deadline.closed dep r b := by
          rw [callbackClosed,block_index dep r p b 0 hb,Nat.add_zero,outBlock_eq,
            decide_eq_true_eq] at he
          exact he
        simp only [late,hc,↓reduceIte,mul_one,Gap.charge]
        split_ifs <;> linarith only [c.missed.coe_nonneg,c.discontinuities.coe_nonneg]
      | succ j =>
        have hp : (gate p) (b*B+j) = true := by
          by_contra h
          exact Bool.noConfusion (he.symm.trans
            (later dep r p b j (j+1) (Nat.le_succ j) (mem_range.mp hj) (Bool.eq_false_iff.mpr h)))
        rw [← Nat.add_assoc] at he ⊢
        simp only [Gap.charge,timelyState,Gap.previous,he,hp,Bool.not_true,
          Nat.succ_ne_zero, Bool.false_eq_true,↓reduceIte,add_zero]
        exact le_rfl
    · simp only [Gap.charge,timelyState,Gap.previous,Bool.eq_false_iff.mpr he,
        Bool.not_false,↓reduceIte]
      exact add_nonneg hn (by split <;> first | exact hd | exact le_rfl)
  refine (sum_le_sum h).trans_eq ?_
  simp [sum_add_distrib,← mul_sum,hb]

omit [Fintype H] in
private theorem callback_prefix (t : Time) (p : UnifiedSpace H R) :
    Gap.optimum M D (gate p) (K t p) ≤
      (M * (∑ b ∈ range (slots t), ∑ j ∈ range B, delayed dep r p b j) +
       D * (∑ b ∈ range (slots t), late dep r p b)) + (M+D) * (K 0 p : ℝ) := by
  have hh : sampleBudget dep t ≤ slots t * B := by
    rw [outBlock_eq]
    exact count_cover (dep.devBlockSize_pos _) _
  have hn := (speaker_count_le_budget dep p r t).trans
    ((Nat.add_le_add_left hh _).trans_eq (Nat.add_comm ..))
  refine (Gap.optimum_le _ _ c.missed.coe_nonneg c.discontinuities.coe_nonneg
    (x := ready p) ⟨rfl, fun k _ h => by simp only [timelyState,Gap.previous,h,Bool.not_true]⟩).trans ?_
  have h (k : ℕ) : charge p k ∈ Set.Icc (0:ℝ) (M+D) := by
    unfold Gap.charge
    split_ifs <;> constructor <;> linarith only [c.missed.coe_nonneg,c.discontinuities.coe_nonneg]
  unfold Gap.paid
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => (h i).1)).trans ?_
  rw [sum_range_add,sum_blocks,mul_sum _ _ M,mul_sum _ _ D,← sum_add_distrib]
  refine add_le_add (sum_le_sum fun b _ => callback_block dep r c p b) ?_
  exact (sum_le_sum fun i _ => (h (_ + i)).2).trans_eq (by simp [mul_comm,add_mul])

private def stopBill (t : Time) (p : UnifiedSpace H R) :=
  ENNReal.ofReal D * ∑ b ∈ range (slots t),
    (Deadline.closed dep r b).indicator (fun _ => (1 : ℝ≥0∞)) p

private def callbackBill (t : Time) (p : UnifiedSpace H R) :=
  (c.missed : ℝ≥0∞) * erasedSlots dep r t p + stopBill dep r c t p

omit [Fintype H] in
private theorem callback_measurable (t : Time) : Measurable (callbackBill dep r c t) :=
  (measurable_const.mul (measurable_erasedSlots dep r t)).add
    (measurable_const.mul (Finset.measurable_sum _ fun b _ => measurable_late dep r b))

omit [Fintype H] in
private theorem callback_price (t : Time) (p : UnifiedSpace H R) :
    ENNReal.ofReal (Gap.optimum M D (gate p) (K t p)) ≤ callbackBill dep r c t p +
      ((c.missed + c.discontinuities : ℝ≥0) : ℝ≥0∞) * (K 0 p : ℝ≥0∞) := by
  refine (ENNReal.ofReal_le_ofReal (callback_prefix dep r c t p)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) ?_))
  · rw [ENNReal.ofReal_mul c.missed.coe_nonneg,ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg (fun b _ => sum_nonneg fun j _ => delayed_nonneg dep r p b j)]
    refine le_of_eq (congrArg (_ * ·) (sum_congr rfl fun b _ => ?_))
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => delayed_nonneg dep r p b j)]
    exact sum_congr rfl fun j _ => by
      simp only [delayed,Set.indicator_apply]
      split <;> simp
  · rw [ENNReal.ofReal_mul c.discontinuities.coe_nonneg,
      ENNReal.ofReal_sum_of_nonneg (fun b _ => late_nonneg dep r p b)]
    exact le_of_eq (congrArg (_ * ·) (sum_congr rfl fun b _ => by
      simp only [late,Set.indicator_apply]
      split <;> simp))
  · rw [ENNReal.ofReal_mul (add_nonneg c.missed.coe_nonneg c.discontinuities.coe_nonneg),
      ← NNReal.coe_add,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast]

omit [Fintype H] in
private theorem stopBill_rate {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    longRun (fun t => ∫⁻ p, stopBill dep r c t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (D * Deadline.limit dep r a) := by
  rw [ENNReal.ofReal_mul c.discontinuities.coe_nonneg]
  refine le_trans ?_ ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
    (mul_le_mul_right (Deadline.closed_rate dep r ha) _))
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  unfold stopBill
  dsimp only
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun b _ => measurable_late dep r b),
    lintegral_finsetSum _ fun b _ => measurable_late dep r b]
  exact le_of_eq (congrArg (_ * ·) (sum_congr rfl fun b _ => by
    rw [lintegral_indicator (Deadline.measurable_closed dep r b),setLIntegral_const,one_mul]))

local notation "closure" a:max => lateBlockPrice M D dep.rate (dep.speakerLead r) B a

omit [Fintype H] [TimingSupport pop] [DecidableEq H] in
private theorem closure_eq (a : ℝ) :
    closure a = lostCreditLimit M dep.rate (dep.speakerLead r) B a +
      D * Deadline.limit dep r a := by
  unfold lateBlockPrice
  rw [outBlock_eq]
  rfl

omit [Fintype H] in
private theorem callback_rate {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead r)) :
    longRun (fun t => ∫⁻ p, callbackBill dep r c t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (closure a) := by
  rw [closure_eq,ENNReal.ofReal_add (lostCreditLimit_nonneg dep r c ha)
    (mul_nonneg c.discontinuities.coe_nonneg (Deadline.limit_nonneg dep r ha))]
  refine le_trans ?_ ((longRun_add_le _ _).trans
    (add_le_add (erasedSlots_rate dep r c ha) (stopBill_rate dep r c ha)))
  refine le_of_eq (congrArg longRun (funext fun t => ?_))
  exact lintegral_add_left (measurable_const.mul (measurable_erasedSlots dep r t)) _

/-- The compulsory service optimum pays for individual late slots and
at most one break per late first deadline. -/
def closureLimit (a : Fin R → ℝ) : ℝ :=
  speakerMean fun i => lateBlockPrice M D dep.rate (dep.speakerLead i)
    ((AlgConfig.ofDeployment dep).outBlock i) (a i)

omit [Fintype H] in
theorem callbackValue_rate (hR : 0 < R) {a : Fin R → ℝ}
    (ha : ∀ i, a i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i)) :
    longRun (fun t => ∫⁻ p, callbackValue dep c t p ∂unifiedMeasure) ≤
      ENNReal.ofReal (closureLimit dep c a) := by
  unfold closureLimit
  let z := {c with missed := c.missed + c.discontinuities}
  let f (i : Fin R) (t : Time) := ∫⁻ p, callbackBill dep i c t p ∂unifiedMeasure
  refine le_trans (b := longRun (fun t => invR * ∑ i, f i t)) ?_
    (longRun_speakerMean hR (fun i => by
      rw [closure_eq]
      exact add_nonneg (lostCreditLimit_nonneg dep i c (ha i))
        (mul_nonneg c.discontinuities.coe_nonneg (Deadline.limit_nonneg dep i (ha i))))
      (fun i => callback_rate dep i c (ha i)))
  refine drop_constant (preCaptureMean_ne_top dep z) fun t => ?_
  have h (p : UnifiedSpace H R) : callbackValue dep c t p ≤
      invR * ∑ i, callbackBill dep i c t p + preCaptureCost dep z p := by
    unfold preCaptureCost
    rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p 0)]
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    rw [mul_left_comm (z.missed : ℝ≥0∞),mul_sum _ _ (z.missed : ℝ≥0∞),← mul_add,← sum_add_distrib]
    exact mul_le_mul_right (sum_le_sum fun i _ => callback_price dep i c t p) _
  refine (lintegral_mono h).trans_eq ?_
  have hm := Finset.measurable_sum univ fun i _ => callback_measurable dep i c t
  rw [lintegral_add_right _ (measurable_preCaptureCost dep z),lintegral_const_mul _ hm,
    lintegral_finsetSum _ fun i _ => callback_measurable dep i c t]
  rfl

end Service
end Unisono.Solutions.Tight.Bellman.Starts
