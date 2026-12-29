-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.CleanWindows

/-!
# Joint price of missed outputs and uncovered source frames

When a speaker never covers a source frame, it incurs no timing cost on
that frame. Split the unused timing allowance between a credit for every
old source frame and a payment for extra skips. Every actual crossing
must repay the first credit. Charge the repayment to the output samples
that could have crossed the frame, leaving a fraction of the played
sample's value for the comparison with silence.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.Coverage
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open CleanWindows

set_option linter.concreteInstances false

/-- Each share is a multiple of one miss. A play can cover 1+u
frames on average. An extra skip can only be repaid once. -/
structure Feasible (u room : ℝ) (x : ℝ × ℝ) : Prop where
  first : 0 ≤ x.1
  second : 0 ≤ x.2
  plays : (1+u)*x.1 ≤ 1
  skips : x.2 ≤ 1
  total : x.1+x.2 ≤ room

private theorem allocate {a b c d z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hd : 0 ≤ d) (hc : d ≤ c) :
    let x := min a z
    let y := min b (z-x)
    (0 ≤ x ∧ 0 ≤ y ∧ x ≤ a ∧ y ≤ b ∧ x+y ≤ z) ∧
      ∀ i j : ℝ, 0 ≤ j → i ≤ a → j ≤ b → i+j ≤ z → c*i+d*j ≤ c*x+d*y := by
  intro x y
  have hx : x ≤ z := min_le_right ..
  have hy : y ≤ z-x := min_le_right ..
  refine ⟨⟨le_min ha hz,le_min hb (sub_nonneg.mpr hx),min_le_left ..,min_le_left ..,
    by linarith only [hy]⟩,?_⟩
  intro i j hj hi hjb hij
  have hi' : i ≤ x := le_min hi (by linarith only [hj,hij])
  have hh : i+j ≤ x+y := by
    unfold y
    rw [← min_add_add_left,add_sub_cancel]
    exact le_min (add_le_add hi' hjb) hij
  linarith only [mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hc),
    mul_le_mul_of_nonneg_left hh hd]

/-- Largest deduction from the absolute rate under these three
constraints. The coefficients are the slow/fast clock ratio and the
receiver's long-run skip fraction. This optimizes a proof allowance. -/
theorem splitUnplayed_spec {u j z : ℝ} (hu : 0 ≤ u) (hj : 0 ≤ j) (hz : 0 ≤ z) :
    let x := splitUnplayed u j z
    Feasible u z x ∧ ∀ y, Feasible u z y →
      slotDiscount 1 * y.1 + j * y.2 ≤ slotDiscount 1 * x.1 + j * x.2 := by
  have hp : 0 < 1+u := by positivity
  have hc : 0 ≤ 1/(1+u) := by positivity
  have hs := (slotDiscount_bounds (q := 1) zero_le_one).1
  simp only [splitUnplayed]
  split
  · next h =>
      obtain ⟨⟨hn,hm,hx,hy,ht⟩,hv⟩ := allocate hc zero_le_one hz hj (of_decide_eq_true h)
      refine ⟨⟨hn,hm, (le_div_iff₀' hp).mp hx,hy,ht⟩, fun y h' => ?_⟩
      exact hv y.1 y.2 h'.second ((le_div_iff₀' hp).mpr h'.plays) h'.skips h'.total
  · next h =>
      obtain ⟨⟨hn,hm,hx,hy,ht⟩,hv⟩ := allocate zero_le_one hc hz hs (le_of_not_ge (fun hle => h (decide_eq_true hle)))
      refine ⟨⟨hm,hn,(le_div_iff₀' hp).mp hy,hx,(add_comm ..).trans_le ht⟩, fun y h' => ?_⟩
      rw [add_comm,add_comm (slotDiscount 1 * _)]
      exact hv y.2 y.1 h'.first h'.skips ((le_div_iff₀' hp).mpr h'.plays)
        ((add_comm ..).trans_le h'.total)

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]
  [DecidableEq H] (dep : Deployment H R) (la : ℕ+) (c : Weights)
  {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

local notation "W" => unifiedWorld dep
local notation "S" => unifiedTightSolution dep la c kn
local notation "Z" => (CodedSolution.silence : CodedSolution H R Unit)
local notation "F" p:max => CodedSolution.plays (S) (W p) la
local notation "M" => (c.missed : ℝ)
local notation "u" => kn.speedBound
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "C" => EvalWeights.ofWeights c
local notation "slow" => dep.rate / Real.exp maxClockLogRate
local notation "room" => unplayedRoom cfg tp C
local notation "chosen" => unplayedShares cfg tp C

include hk in
theorem shares_spec (hR : 0 < R) :
    Feasible u room chosen ∧ ∀ y, Feasible u room y →
      slotDiscount 1 * y.1 + jumpShare tp * y.2 ≤
      slotDiscount 1 * (chosen).1 + jumpShare tp * (chosen).2 :=
  splitUnplayed_spec hk.speedBound_nonneg
    (le_min zero_le_one (add_nonneg hk.speedBound_nonneg (le_max_left ..)))
    (unplayedRoom_bounds dep la c hk ⟨0,hR⟩).1

variable {x : ℝ × ℝ}

include hk in
private theorem fits (hx : Feasible u room x) (r : Fin R) :
    playbackRateCap ((x.1+x.2)*M) dep.rate ≤ timingBase cfg tp C r := by
  refine le_trans ?_ (unplayedRoom_bounds dep la c hk r).2
  change ((x.1+x.2)*M)*dep.rate*Real.exp maxClockLogRateK ≤
    ((room)*M)*dep.rate*Real.exp maxClockLogRateK
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx.total c.missed.coe_nonneg) dep.rate_pos.le) (Real.exp_pos _).le

/-- Fraction of the gross credit left after paying for possible crossings. -/
def retained (speed : ℝ) (x : ℝ × ℝ) := 1 - (1+speed)*x.1

omit pop in
private theorem count_price {m v speed d t s a : ℝ} {n : ℕ} {z : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hd : 0 ≤ d) (hu : 0 ≤ speed)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hf : Feasible speed z x)
    (hc : v * (t-d) ≤ n + (1+speed)*(a+1)) (hn : s ≤ n) :
    ENNReal.ofReal (x.1*m*v) * ENNReal.ofReal t +
      ENNReal.ofReal (retained speed x) * ENNReal.ofReal (m*a) + ENNReal.ofReal (m*s) ≤
    ENNReal.ofReal (m*a) + ENNReal.ofReal ((x.1+x.2)*m) * n +
      ENNReal.ofReal (1-x.2) * ENNReal.ofReal (m*s) +
      ENNReal.ofReal (x.1*m*(v*d+(1+speed))) := by
  have ht : v * max t 0 ≤ n + (1+speed)*(a+1) + v*d := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h,mul_zero]; positivity
    rw [max_eq_left h]
    linarith only [hc]
  have hp := hf.first
  have hb := hf.second
  have hr : 0 ≤ retained speed x := sub_nonneg.mpr hf.plays
  have hk' := sub_nonneg.mpr hf.skips
  have ht' : ENNReal.ofReal t = ENNReal.ofReal (max t 0) := by
    rw [← ENNReal.toReal_ofReal',ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  rw [ht', ← ENNReal.ofReal_mul (by positivity : 0 ≤ x.1*m*v),
    ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_mul hk', ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (x.1+x.2)*m)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold retained
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hp hm),
    mul_le_mul_of_nonneg_left hn (mul_nonneg hb hm)]


variable [support : TimingSupport pop] [Fintype H]

local notation "U" => UnifiedSpace H R
local notation "ρ" => ENNReal.ofReal (retained u x)
local notation "σ" => ENNReal.ofReal (1-Prod.snd x)
local notation "refund" => ENNReal.ofReal (Prod.fst x*M*slow)
local notation "fee" => ENNReal.ofReal ((Prod.fst x+Prod.snd x)*M)
local notation "edge" => ENNReal.ofReal (Prod.fst x*M*(slow*tightHardLatencyCap dep kn+(1+u)))

private theorem speaker (hx : Feasible u room x) (p : U) (t : Time) {N : ℕ}
    (hn : ∀ n, (W p).source.capture n < t → n < N) (r : Fin R) :
    refund * ENNReal.ofReal t +
      ρ * ENNReal.ofReal (earnedAt dep la c hk false t p r) +
      ENNReal.ofReal (extra dep la c (kn := kn) t p r) ≤
    ENNReal.ofReal (earnedAt dep la c hk false t p r) +
      fee * (neverPlayed ((F p) r) N : ℝ≥0∞) +
      σ * ENNReal.ofReal (extra dep la c (kn := kn) t p r) + edge := by
  have he : earnedAt dep la c hk false t p r = M *
      (∑ i ∈ range (speakerSampleCount dep p r t), if ((F p) r i).isSome then (1:ℝ) else 0) := by
    unfold earnedAt covered Gap.occurrences
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [mask,Bool.false_eq_true,↓reduceIte,Bool.not_eq_true',Option.isSome_iff_ne_none]
    exact if_congr (Bool.eq_false_iff.trans (not_congr (receiverClosed_iff dep la c hk p r i))) rfl rfl
  rw [he]
  have h := unplayed_bounds dep la c hk p r t hn
  exact count_price c.missed.coe_nonneg (div_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (tightHardLatencyCap_pos dep kn).le hk.speedBound_nonneg
    (sum_nonneg fun _ _ => by split <;> positivity)
    (sum_nonneg fun _ _ => by split <;> positivity) hx h.1 h.2

omit pop in
private theorem average (hR : 0 < R) {A B C' : Fin R → ℝ≥0∞} {d a b e : ℝ≥0∞}
    (h : ∀ r, d + a * A r + B r ≤ A r + C' r + b * B r + e) :
    d + a * ((R : ℝ≥0∞)⁻¹ * ∑ r, A r) + (R : ℝ≥0∞)⁻¹ * ∑ r, B r ≤
    (R : ℝ≥0∞)⁻¹ * ∑ r, A r + (R : ℝ≥0∞)⁻¹ * ∑ r, C' r +
      b * ((R : ℝ≥0∞)⁻¹ * ∑ r, B r) + e := by
  have hr : (R : ℝ≥0∞) ≠ 0 := by positivity
  have hs := mul_le_mul_right (sum_le_sum (s := univ) fun r _ => h r) (R : ℝ≥0∞)⁻¹
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    mul_add, ← mul_assoc (R : ℝ≥0∞)⁻¹ (R : ℝ≥0∞),
    ENNReal.inv_mul_cancel hr (ENNReal.natCast_ne_top _), one_mul] at hs
  rw [mul_left_comm a,mul_left_comm b]
  exact hs


omit pop in
private theorem account {cost paid silent timing rough skips d owed withheld b e limit : ℝ≥0∞}
    (hp : paid ≠ ⊤) (he : cost + paid = silent + (timing + rough + skips))
    (ha : d + owed + skips ≤ paid + withheld + b + e)
    (ht : timing + withheld ≤ limit) :
    cost + (d + owed) ≤ silent + (limit + (rough + b) + e) := by
  apply (ENNReal.add_le_add_iff_right hp).mp
  rw [add_right_comm,he]
  calc
    _ = silent + (timing + rough + (d + owed + skips)) := by ac_rfl
    _ ≤ silent + (timing + rough + (paid + withheld + b + e)) :=
      add_le_add le_rfl (add_le_add le_rfl ha)
    _ = silent + (timing + withheld + (rough + b) + e) + paid := by ac_rfl
    _ ≤ _ := by gcongr

local notation "timing" t:max p:max =>
  (c.sync * World.accruedFrames (W p) (World.syncCost (W p) (F p)) t +
    c.latency * World.accruedFrames (W p) (World.latencyCost (W p) (F p)) t +
    c.tracking * World.accruedFrames (W p) (World.trackingCost (W p) (F p)) t)
local notation "smooth" t:max p:max =>
  (c.roughness * World.accruedOutputs (W p) (World.roughnessCost (W p) (F p)) t)
local notation "charge" t:max p:max => (σ * skipPrefix dep la c (kn := kn) t p)

private theorem path (hR : 0 < R) (hx : Feasible u room x)
    (p : U) (t : Time) {limit : ℝ≥0∞}
    (ht : ∀ hex : ∃ n, t ≤ (W p).source.capture n,
      timing t p + (R : ℝ≥0∞)⁻¹ * ∑ r, fee * (neverPlayed ((F p) r) (Nat.find hex) : ℝ≥0∞)
        ≤ limit) :
    (W p).accruedCost (F p) c t +
      (refund * ENNReal.ofReal t + ρ * revenue dep la c hk false t p) ≤
      (W p).accruedCost ((Z).plays (W p) la) c t + (limit + (smooth t p + charge t p) + edge) := by
  have hex : ∃ n, t ≤ (W p).source.capture n := by
    refine ⟨sampleBudget dep t, le_of_not_gt fun h => ?_⟩
    exact (Nat.lt_irrefl (sampleBudget dep t)) (Nat.cast_lt.mp
      ((unifiedWorld_capture_lt_bound dep p h).trans_le (Nat.le_ceil _)))
  have hn (n : ℕ) (hs : (W p).source.capture n < t) : n < Nat.find hex :=
    lt_of_not_ge fun h => hs.not_ge ((Nat.find_spec hex).trans
      ((W p).source.capture_strictMono.monotone h))
  have hp : revenue dep la c hk false t p ≠ ⊤ := by
    have hr : (R : ℝ≥0∞) ≠ 0 := by positivity
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hr)
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  exact account (rough := smooth t p) (skips := skipPrefix dep la c (kn := kn) t p)
    hp (cost_identity dep la c hk t p)
    (average hR (speaker dep la c hk hx p t hn)) (ht hex)


variable (kn x) in
/-- Rate charged before crediting old frames and the remaining value
of played samples. A share of the actual skips has already been paid. -/
def net (pairs : ℕ) : ℝ≥0∞ :=
  admittedTimingRate dep la c kn pairs +
    (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + σ * Pace.jumpRate dep la c kn)

local notation "bill" t:max => spent dep la c (kn := kn) t
local notation "mute" t:max => silencePrefix dep la c t
local notation "credit" t:max => expected dep la c hk false t
local notation "issued" t:max => expected dep la c hk true t

/-- Common prefix inequality on the full prior. All three terms use
the same receiver, cutoff, and physical playback. The finite startup
term disappears before taking the long-run cost. -/
theorem prefix_bound (pairs : ℕ) (hR : 0 < R) (hx : Feasible u room x) :
    ∃ e : Time → ℝ≥0∞, longRun e ≤ net dep la c kn x pairs ∧
      ∀ t, bill t + (refund * ENNReal.ofReal t + ρ * credit t) ≤ mute t + e t := by
  obtain ⟨f,hm,hf,hr⟩ := unplayed_timing_bound dep la c hk pairs hR
    (mul_nonneg (add_nonneg hx.first hx.second) c.missed.coe_nonneg) (fits dep la c hk hx)
  let rest := fun t p => f t p + (smooth t p + charge t p)
  let E := fun t => ∫⁻ p, rest t p ∂unifiedMeasure
  refine ⟨fun t => E t + edge, ?_, ?_⟩
  · refine (Callback.drop_constant (b := E) (e := edge) ENNReal.ofReal_ne_top
      (fun _ => le_rfl)).trans ?_
    refine (Pace.bill_add_le dep la c hk hm hr (fun t p => charge t p)).trans
      (add_le_add le_rfl (add_le_add le_rfl ?_))
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
      (mul_le_mul_right (Pace.skipRate_le dep la c hk) _)
  intro t
  have h := lintegral_mono (μ := unifiedMeasure)
    (fun p => path dep la c hk hR hx p t (hf p t))
  rw [lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
        hk.speedBound_nonneg).measurableAccrued t),
      lintegral_add_left measurable_const, lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left ((unified_silence_unifiedCompared dep la c
        kn.speedBound).measurableAccrued t),
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at h
  rw [expected_eq]
  exact h


include hk in
/-- Dropping the nonnegative residual play credit gives an absolute
comparison without an assumption on achieved coverage. -/
theorem controller_add_refund_le (pairs : ℕ) (hR : 0 < R) (hx : Feasible u room x) :
    (S).avgExpectedCost unifiedMeasure (W) la c + refund ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + net dep la c kn x pairs := by
  obtain ⟨e,he,h⟩ := prefix_bound dep la c hk pairs hR hx
  refine le_trans ?_ ((longRun_add_le (silencePrefix dep la c) e).trans (add_le_add le_rfl he))
  change longRun (spent dep la c (kn := kn)) + refund ≤ _
  unfold longRun
  rw [← limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ha : bill t + refund * ENNReal.ofReal t ≤ mute t + e t :=
    (add_le_add le_rfl (le_add_right le_rfl)).trans (h t)
  simpa only [ENNReal.add_div, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top] using
      ENNReal.div_le_div_right ha (ENNReal.ofReal t)

local notation "full" => ENNReal.ofReal (M * dep.rate * Real.exp maxClockLogRate)

variable (kn) in
/-- Coarse upper bound with the deterministic part of the shared
credit. It still admits silence at every weight vector. -/
def upper (pairs : ℕ) : ℝ≥0∞ :=
  full + (net dep la c kn chosen pairs -
    ENNReal.ofReal ((chosen).1 * M * slow))

include hk in
theorem controller_le_upper (pairs : ℕ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ upper dep la c kn pairs := by
  have h := controller_add_refund_le dep la c hk pairs hR (shares_spec dep la c hk hR).1
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := (chosen).1 * M * slow))).mp
  rw [upper,add_assoc]
  exact h.trans (add_le_add (unified_silence_avgExpectedCost_le dep la c) le_tsub_add)

variable (kn) in
def evaluated (pairs : ℕ) (d : ℝ) : ℝ≥0∞ :=
  min (Pace.separateUpper dep la c kn pairs d) (upper dep la c kn pairs)

include hk in
theorem controller_le_evaluated (pairs : ℕ) (hR : 0 < R) {d : ℝ} (hd : 0 < d) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ evaluated dep la c kn pairs d :=
  le_min (Pace.controller_le_separateUpper dep la c hk pairs hR hd)
    (controller_le_upper dep la c hk pairs hR)

include hk in
theorem silence_le_evaluated (pairs : ℕ) (hR : 0 < R) (d : ℝ) :
    (Z).avgExpectedCost unifiedMeasure (W) la c ≤ evaluated dep la c kn pairs d := by
  refine le_min (le_trans ?_ (Pace.scaled_silence_le_separateUpper dep la c hk pairs hR d))
    (le_add_right (unified_silence_avgExpectedCost_le dep la c))
  rw [add_mul,one_mul]
  exact le_add_right le_rfl

include hk in
/-- Absolute comparison with the device and network floor, at every
clipping level. This bound alone does not exclude silence. -/
theorem allLosses_le (pairs : ℕ) (clip : ℝ≥0) (hR : 0 < R) {d z : ℝ} (hd : 0 < d)
    (hz : z ∈ Set.Icc (0 : ℝ) (captureCap u C)) :
    limsup (fun n => allLosses dep la c clip n hk (senderLoss dep la c clip n hk)) atTop ≤
      evaluated dep la c kn pairs d - deviceFloor dep la c u z pairs := by
  have h := (deviceFloor_add_allLosses_le dep la c hk clip hR hz pairs).trans
    (controller_le_evaluated dep la c hk pairs hR hd)
  exact ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (((le_add_right le_rfl).trans h).trans ((min_le_left ..).trans (min_le_left ..)))) h


variable {pause : Fin R → ℝ}
  (hp : ∀ i, pause i ∈ Set.Ioo 0 (Real.exp (-maxClockLogRate) * dep.speakerLead i))

omit pop in
private theorem issue {s y v w e a d b : ℝ≥0∞} (hy : y ≠ ⊤)
    (h : s + (d + a*v) ≤ y + e) (hw : w ≤ v + b) :
    d + a*w ≤ y - s + (e + a*b) := by
  by_cases he : e = ⊤
  · rw [he,top_add,add_top]
    exact le_top
  have hs := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hy,he⟩)
    ((le_add_right le_rfl).trans h)
  refine (add_le_add le_rfl (mul_le_mul_right hw a)).trans ?_
  rw [mul_add,← add_assoc,← add_assoc]
  refine add_le_add ?_ le_rfl
  apply (ENNReal.add_le_add_iff_left hs).mp
  rw [← add_assoc s (y-s)]
  exact h.trans (add_le_add le_add_tsub le_rfl)

local notation "late" => ENNReal.ofReal (Callback.creditLimit dep c pause)

include hp in
/-- The same shares give a sufficient condition on gross issued credit.
A late callback erases only the remaining value of a play. No independence
of device errors, network delivery, and receiver decisions is needed. -/
theorem margin_of_issued_credit (pairs : ℕ) (hR : 0 < R) (hx : Feasible u room x) :
    refund + ρ * issuedCreditRate dep la c hk - (net dep la c kn x pairs + ρ * late) ≤
      margin dep la c hk := by
  obtain ⟨e,he,h⟩ := prefix_bound dep la c hk pairs hR hx
  let f := fun t => refund * ENNReal.ofReal t + ρ * issued t
  let g := fun t => credit t - debitMean dep la c (kn := kn) t
  let err := fun t => e t + ρ * callbackMean dep c t
  have hd : net dep la c kn x pairs + ρ * late ≠ ⊤ := by
    unfold net admittedTimingRate Pace.jumpRate
    finiteness
  have herr : longRun err ≤ net dep la c kn x pairs + ρ * late :=
    (longRun_add_le e _).trans (add_le_add he
      ((longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
        (mul_le_mul_right (Callback.callbackValue_rate dep c hR hp) _)))
  have hs (t) : f t ≤ g t + err t := by
    unfold g
    rw [net_eq]
    exact issue (silencePrefix_finite dep la c t) (h t) (expected_bounds dep la c hk t).2
  rw [tsub_le_iff_right]
  refine le_trans ?_ (transfer_margin hd herr hs)
  unfold issuedCreditRate
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    ← liminf_const_add atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold f
  rw [ENNReal.add_div, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
  exact add_le_add le_rfl (mul_assoc ρ (issued t) (ENNReal.ofReal t)⁻¹).symm.le

include hp in
/-- The strict inequality remains open. It is a condition on long-run
issued credit, not a consequence of the upper bound alone. -/
theorem below_silence_of_issued_credit (pairs : ℕ) (hR : 0 < R) (hx : Feasible u room x)
    (h : net dep la c kn x pairs + ρ * late < refund + ρ * issuedCreditRate dep la c hk) :
    (S).avgExpectedCost unifiedMeasure (W) la c <
      (Z).leastExpectedCost unifiedMeasure (W) la c :=
  below_silence dep la c hk ((tsub_pos_of_lt h).trans_le
    (margin_of_issued_credit dep la c hk hp pairs hR hx))

end Unisono.Solutions.Tight.Bellman.Coverage
