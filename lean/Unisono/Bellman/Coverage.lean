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

/-- Shares for the joint estimate. The skip multiplier gives a
credit of u times that multiplier per play. -/
structure Joint (u room : ℝ) (x : ℝ × ℝ) : Prop where
  first : 0 ≤ x.1
  second : 0 ≤ x.2
  total : x.1+x.2 ≤ room
  multiplier : 0 ≤ skipMultiplier u x.2
  plays : (1+u)*x.1 ≤ 1 + u * skipMultiplier u x.2

theorem skipShares_spec {u room : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hz : 0 ≤ room) :
    Joint u room (skipShares u room) := by
  have hd : 0 < 1+u := by positivity
  suffices ∀ b : ℝ, 0 ≤ b → b ≤ 1 → b ≤ room →
      Joint u room (min ((1 + u * skipMultiplier u b) / (1+u)) (room-b),b) from
    this _ (le_min (le_min zero_le_one hz) (le_max_left ..))
      ((min_le_left ..).trans (min_le_left ..)) ((min_le_left ..).trans (min_le_right ..))
  intro b hb hb' hbr
  have hw : 0 ≤ skipMultiplier u b :=
    div_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hu'.le)
  exact ⟨le_min (by positivity) (sub_nonneg.mpr hbr),hb,
    le_sub_iff_add_le.mp (min_le_right ..),hw,(le_div_iff₀' hd).mp (min_le_left ..)⟩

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
private theorem fits (hx : x.1+x.2 ≤ room) (r : Fin R) :
    playbackRateCap ((x.1+x.2)*M) dep.rate ≤ timingBase cfg tp C r := by
  refine le_trans ?_ (unplayedRoom_bounds dep la c hk r).2
  change ((x.1+x.2)*M)*dep.rate*Real.exp maxClockLogRateK ≤
    ((room)*M)*dep.rate*Real.exp maxClockLogRateK
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx c.missed.coe_nonneg) dep.rate_pos.le) (Real.exp_pos _).le

/-- Fraction of the gross credit left after paying for possible crossings. -/
def retained (speed : ℝ) (x : ℝ × ℝ) := 1 - (1+speed)*x.1

omit pop in
private theorem count_price {m v speed d t s a keep scale k reserve : ℝ} {n : ℕ}
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hd : 0 ≤ d) (hu : 0 ≤ speed)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hp : 0 ≤ x.1) (hb : 0 ≤ x.2)
    (hr : 0 ≤ keep) (hk' : 0 ≤ scale) (hk : 0 ≤ k) (hB : 0 ≤ reserve)
    (hc : v * (t-d) ≤ n + (1+speed)*(a+1))
    (hn : (1+speed)*x.1*a + keep*a + s ≤ a + x.2*n + scale*k + reserve) :
    ENNReal.ofReal (x.1*m*v) * ENNReal.ofReal t +
      ENNReal.ofReal keep * ENNReal.ofReal (m*a) + ENNReal.ofReal (m*s) ≤
    ENNReal.ofReal (m*a) + ENNReal.ofReal ((x.1+x.2)*m) * n +
      ENNReal.ofReal scale * ENNReal.ofReal (m*k) +
      ENNReal.ofReal (x.1*m*(v*d+(1+speed)) + m*reserve) := by
  have ht : v * max t 0 ≤ n + (1+speed)*(a+1) + v*d := by
    rcases le_total t 0 with h|h
    · rw [max_eq_right h,mul_zero]; positivity
    rw [max_eq_left h]
    linarith only [hc]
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
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hp hm),
    mul_le_mul_of_nonneg_left hn hm]


variable [support : TimingSupport pop] [Fintype H]

local notation "U" => UnifiedSpace H R
local notation "ρ" => ENNReal.ofReal (retained u x)
local notation "σ" => ENNReal.ofReal (1-Prod.snd x)
local notation "refund" => ENNReal.ofReal (Prod.fst x*M*slow)
local notation "fee" => ENNReal.ofReal ((Prod.fst x+Prod.snd x)*M)
local notation "edge" reserve:max =>
  (Prod.fst x*M*(slow*tightHardLatencyCap dep kn+(1+u)) + M*reserve)

omit [Fintype H] in
variable (kn) in
open Unisono.Spec.Streaming in
/-- Double-count first covers by source frame or by speaker. -/
theorem heard_eq (p : U) (j : Fin R) (T : Time) :
    ((range (Nat.find (capture_end dep p T))).filter fun n => j ∈ ProbeGrid.active dep la c kn p n).card =
      heardFrames dep la c kn p j T := by
  let N := Nat.find (capture_end dep p T)
  let f := (F p) j
  have he : ((range N).filter fun n => j ∈ ProbeGrid.active dep la c kn p n) =
      (range N).filter fun n => PlaysFrame f n := by
    ext n
    rw [mem_filter,mem_filter,ProbeGrid.active,ProbeGrid.mem_listeners]
  change ((range N).filter fun n => j ∈ ProbeGrid.active dep la c kn p n).card = N - neverPlayed f N
  rw [he,neverPlayed]
  have hc : ((range N).filter fun n => PlaysFrame f n).card +
      ((range N).filter fun n => ¬ PlaysFrame f n).card = N :=
    (card_filter_add_card_filter_not (PlaysFrame f)).trans (card_range N)
  omega

/-- The credit after the callback check counts actual output samples. -/
theorem earned_plays (p : U) (t : Time) (r : Fin R) :
    earnedAt dep la c hk false t p r = M *
      (∑ i ∈ range (speakerSampleCount dep p r t), if ((F p) r i).isSome then (1:ℝ) else 0) := by
  unfold earnedAt covered Gap.occurrences
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [mask,Bool.false_eq_true,↓reduceIte,Bool.not_eq_true',Option.isSome_iff_ne_none]
  exact if_congr (Bool.eq_false_iff.trans (not_congr (receiverClosed_iff dep la c hk p r i))) rfl rfl

private theorem speaker (hx : Feasible u room x) (p : U) (t : Time) {N : ℕ}
    (hn : ∀ n, (W p).source.capture n < t → n < N) (r : Fin R) :
    refund * ENNReal.ofReal t +
      ρ * ENNReal.ofReal (earnedAt dep la c hk false t p r) +
      ENNReal.ofReal (extra dep la c (kn := kn) t p r) ≤
    ENNReal.ofReal (earnedAt dep la c hk false t p r) +
      fee * (neverPlayed ((F p) r) N : ℝ≥0∞) +
      σ * ENNReal.ofReal (extra dep la c (kn := kn) t p r) + ENNReal.ofReal (edge 0) := by
  rw [earned_plays dep la c hk]
  have h := unplayed_bounds dep la c hk p r t hn
  have hs : 0 ≤ Gap.skips (speakerSampleCount dep p r t) ((F p) r) :=
    sum_nonneg fun _ _ => by split <;> positivity
  refine count_price (x := x) c.missed.coe_nonneg (div_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (tightHardLatencyCap_pos dep kn).le hk.speedBound_nonneg hs
    (sum_nonneg fun _ _ => by split <;> positivity) hx.first hx.second
    (sub_nonneg.mpr hx.plays) (sub_nonneg.mpr hx.skips) hs le_rfl h.1 ?_
  unfold retained
  linarith only [mul_le_mul_of_nonneg_left h.2 hx.second]

omit pop in
private theorem average (hR : 0 < R) {A B C' D : Fin R → ℝ≥0∞} {d a b e : ℝ≥0∞}
    (h : ∀ r, d + a * A r + B r ≤ A r + C' r + b * D r + e) :
    d + a * ((R : ℝ≥0∞)⁻¹ * ∑ r, A r) + (R : ℝ≥0∞)⁻¹ * ∑ r, B r ≤
    (R : ℝ≥0∞)⁻¹ * ∑ r, A r + (R : ℝ≥0∞)⁻¹ * ∑ r, C' r +
      b * ((R : ℝ≥0∞)⁻¹ * ∑ r, D r) + e := by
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

local notation "bill" t:max => spent dep la c (kn := kn) t
local notation "mute" t:max => silencePrefix dep la c t
local notation "credit" t:max => expected dep la c hk false t
local notation "issued" t:max => expected dep la c hk true t

section Prefix

variable (keep scale start : ℝ)
  (basis : Time → UnifiedSpace H R → Fin R → ℝ≥0∞)

/-- One inequality per speaker, before averaging. The first estimate
charges a fraction of the actual skips. The joint estimate uses a
fraction of the output count and the initial reserve. -/
private def Pays : Prop :=
  ∀ (p : U) (t : Time) {N : ℕ}, (∀ n, (W p).source.capture n < t → n < N) →
    ∀ r, refund * ENNReal.ofReal t +
        ENNReal.ofReal keep * ENNReal.ofReal (earnedAt dep la c hk false t p r) +
        ENNReal.ofReal (extra dep la c (kn := kn) t p r) ≤
      ENNReal.ofReal (earnedAt dep la c hk false t p r) +
        fee * (neverPlayed ((F p) r) N : ℝ≥0∞) +
        ENNReal.ofReal scale * basis t p r + ENNReal.ofReal start

local notation "charge" t:max p:max =>
  (ENNReal.ofReal scale * ((R : ℝ≥0∞)⁻¹ * ∑ r, basis t p r))

private theorem path (pay : Pays dep la c hk (x := x) keep scale start basis) (hR : 0 < R)
    (p : U) (t : Time) {limit : ℝ≥0∞}
    (ht : ∀ hex : ∃ n, t ≤ (W p).source.capture n,
      timing t p + (R : ℝ≥0∞)⁻¹ * ∑ r, fee * (neverPlayed ((F p) r) (Nat.find hex) : ℝ≥0∞)
        ≤ limit) :
    (W p).accruedCost (F p) c t +
      (refund * ENNReal.ofReal t + ENNReal.ofReal keep * revenue dep la c hk false t p) ≤
      (W p).accruedCost ((Z).plays (W p) la) c t + (limit + (smooth t p + charge t p) + ENNReal.ofReal start) := by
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
  have hav := average (D := basis t p) hR (pay p t hn)
  exact account (rough := smooth t p) (b := charge t p) (skips := skipPrefix dep la c (kn := kn) t p)
    hp (cost_identity dep la c hk t p)
    hav (ht hex)


private theorem prefix_with (pay : Pays dep la c hk (x := x) keep scale start basis)
    (hR : 0 < R) {budget : ℝ≥0∞}
    (ht : UnplayedTiming dep la c kn ((x.1+x.2)*M) budget) {rate : ℝ≥0∞}
    (hrate : longRun (fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, basis t p r ∂unifiedMeasure) ≤ rate) :
    ∃ e : Time → ℝ≥0∞, longRun e ≤ budget +
        (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + ENNReal.ofReal scale * rate) ∧
      ∀ t, bill t + (refund * ENNReal.ofReal t + ENNReal.ofReal keep * credit t) ≤ mute t + e t := by
  obtain ⟨f,hm,hf,hr⟩ := ht
  let rest := fun t p => f t p + (smooth t p + charge t p)
  let E := fun t => ∫⁻ p, rest t p ∂unifiedMeasure
  refine ⟨fun t => E t + ENNReal.ofReal start, ?_, ?_⟩
  · refine (Callback.drop_constant (b := E) (e := ENNReal.ofReal start) ENNReal.ofReal_ne_top
      (fun _ => le_rfl)).trans ?_
    refine (Pace.bill_add_le dep la c hk hm hr (fun t p => charge t p)).trans
      (add_le_add le_rfl (add_le_add le_rfl ?_))
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
      (mul_le_mul_right hrate _)
  intro t
  have h := lintegral_mono (μ := unifiedMeasure)
    (fun p => path dep la c hk (x := x) keep scale start basis pay hR p t (hf p t))
  rw [lintegral_add_left ((unifiedTightSolution_unifiedCompared dep la c
        hk.speedBound_nonneg).measurableAccrued t),
      lintegral_add_left measurable_const, lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left ((unified_silence_unifiedCompared dep la c
        kn.speedBound).measurableAccrued t),
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at h
  rw [expected_eq]
  exact h


end Prefix

/-- Drop the nonnegative play credit only after pricing the other
terms on the same prefix. The fixed refund survives the limit. -/
private theorem drop_credit {rate p d : ℝ≥0∞}
    (rule : ∃ e : Time → ℝ≥0∞, longRun e ≤ rate ∧
      ∀ t, bill t + (d * ENNReal.ofReal t + p * credit t) ≤ mute t + e t) :
    (S).avgExpectedCost unifiedMeasure (W) la c + d ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + rate := by
  obtain ⟨e,he,h⟩ := rule
  refine le_trans ?_ ((longRun_add_le (silencePrefix dep la c) e).trans (add_le_add le_rfl he))
  change longRun (spent dep la c (kn := kn)) + d ≤ _
  unfold longRun
  rw [← limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ha : bill t + d * ENNReal.ofReal t ≤ mute t + e t :=
    (add_le_add le_rfl (le_add_right le_rfl)).trans (h t)
  simpa only [ENNReal.add_div, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top] using
      ENNReal.div_le_div_right ha (ENNReal.ofReal t)

variable (kn x) in
/-- Rate charged before crediting old frames and the remaining value
of played samples. A share of the actual skips has already been paid. -/
def net (pairs : ℕ) : ℝ≥0∞ :=
  admittedTimingRate dep la c kn pairs +
    (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) + σ * Pace.jumpRate dep la c kn)

/-- Common prefix inequality on the full prior. All three terms use
the same receiver, cutoff, and physical playback. The finite startup
term disappears before taking the long-run cost. -/
theorem prefix_bound (pairs : ℕ) (hR : 0 < R) (hx : Feasible u room x) :
    ∃ e : Time → ℝ≥0∞, longRun e ≤ net dep la c kn x pairs ∧
      ∀ t, bill t + (refund * ENNReal.ofReal t + ρ * credit t) ≤ mute t + e t := by
  exact prefix_with dep la c hk (x := x) (retained u x) (1-x.2)
    (edge 0)
    (fun t p r => ENNReal.ofReal (extra dep la c (kn := kn) t p r))
    (speaker dep la c hk hx) hR (unplayed_timing_bound dep la c hk pairs hR
      (mul_nonneg (add_nonneg hx.first hx.second) c.missed.coe_nonneg)
      (fits dep la c hk (x := x) hx.total))
    (Pace.skipRate_le dep la c hk)

include hk in
/-- Dropping the nonnegative residual play credit gives an absolute
comparison without an assumption on achieved coverage. -/
theorem controller_add_refund_le (pairs : ℕ) (hR : 0 < R) (hx : Feasible u room x) :
    (S).avgExpectedCost unifiedMeasure (W) la c + refund ≤
      (Z).avgExpectedCost unifiedMeasure (W) la c + net dep la c kn x pairs := by
  exact drop_credit dep la c hk (prefix_bound dep la c hk pairs hR hx)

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

section JointPrice

local notation "β" => max 0 (Playout.jumpRefill (DerivedParams.playout tp))
local notation "B" => max 0 (Playout.jumpCap (DerivedParams.playout tp))
local notation "θ" => skipMultiplier u (Prod.snd x)

omit pop in
private theorem joint_count {speed z cap refill a s k : ℝ} {n : ℕ}
    (hu : 0 ≤ speed) (hu' : speed < 1) (hx : Joint speed z x) (ha : 0 ≤ a)
    (hn : s ≤ n) (hs : s ≤ skipLimit speed cap refill k (k-a+s)) :
    let w := skipMultiplier speed x.2
    (1+speed)*x.1*a + 0*a + s ≤
      a + x.2*n + w*(speed+max 0 refill)*k + w*max 0 cap := by
  intro w
  have hpay : (1-speed)*s + speed*a ≤ max 0 cap + (speed+max 0 refill)*k := by
    have he : s ≤ max 0 cap + max 0 refill * k + speed * (k-a+s) :=
      hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right ..) hu))
    linarith only [he]
  have hw : w*(1-speed) = 1-x.2 := div_mul_cancel₀ _ (sub_pos.mpr hu').ne'
  have h := mul_le_mul_of_nonneg_left hpay hx.multiplier
  change w * _ ≤ w * _ at h
  rw [mul_add,← mul_assoc,hw] at h
  linarith only [h,mul_le_mul_of_nonneg_right hx.plays ha,mul_le_mul_of_nonneg_left hn hx.second]

omit pop in
private theorem muted_count (f : ℕ → Option ℝ) (n : ℕ) :
    Gap.mutes n f = (n : ℝ) - ∑ k ∈ range n, if (f k).isSome then (1:ℝ) else 0 := by
  rw [eq_sub_iff_add_eq,Gap.mutes,← sum_add_distrib]
  refine (sum_congr rfl (g := fun _ => (1:ℝ)) fun k _ => ?_).trans (by simp)
  unfold Gap.mute
  split <;> simp only [add_zero,zero_add]

local notation "slot" => fun (t : Time) (p : U) (r : Fin R) =>
  ENNReal.ofReal (M * speakerSampleCount dep p r t)

private theorem joint_paid (hx : Joint u room x) :
    Pays dep la c hk (x := x) 0 (θ*(u+β)) (edge (θ*B)) (slot) := by
  intro p t N hn r
  rw [earned_plays dep la c hk]
  have h := unplayed_bounds dep la c hk p r t hn
  have hs := Pace.skips_le_limit dep la c hk p r (speakerSampleCount dep p r t)
  rw [Gap.missed_eq,muted_count] at hs
  have ha : 0 ≤ ∑ i ∈ range (speakerSampleCount dep p r t),
      if ((F p) r i).isSome then (1:ℝ) else 0 := sum_nonneg fun _ _ => by split <;> positivity
  have hu := hk.speedBound_nonneg
  exact count_price (x := x) c.missed.coe_nonneg (div_nonneg dep.rate_pos.le (Real.exp_pos _).le)
    (tightHardLatencyCap_pos dep kn).le hu
    (sum_nonneg fun _ _ => by split <;> positivity) ha hx.first hx.second
    le_rfl (mul_nonneg hx.multiplier (add_nonneg hu (le_max_left ..))) (Nat.cast_nonneg _)
    (mul_nonneg hx.multiplier (le_max_left ..)) h.1
    (joint_count hu hk.speedBound_lt_one hx ha h.2 hs)

local notation "joint" => skipShares u room

variable (kn) in
/-- Bound skips using exactly the same plays that
cover the source frames. One initial reserve per speaker vanishes in
the average. This estimate still permits silence. -/
def jointWith (budget : ℝ≥0∞) : ℝ≥0∞ :=
  let w := skipMultiplier u (joint).2
  full + ((budget +
    (c.roughness * ENNReal.ofReal (Pace.roughRate dep la c kn) +
      ENNReal.ofReal (w*(u+β)) * full)) - ENNReal.ofReal ((joint).1 * M * slow))

include hk in
theorem controller_le_jointWith (hR : 0 < R) {budget : ℝ≥0∞}
    (ht : UnplayedTiming dep la c kn (((joint).1+(joint).2)*M) budget) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ jointWith dep la c kn budget := by
  have hx := skipShares_spec hk.speedBound_nonneg hk.speedBound_lt_one
    (unplayedRoom_bounds dep la c hk ⟨0,hR⟩).1
  have hr : longRun (fun t => ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (slot) t p r ∂unifiedMeasure) ≤ full := by
    simp_rw [← silence_by_speaker dep la c]
    exact unified_silence_avgExpectedCost_le dep la c
  have h := drop_credit dep la c hk (prefix_with dep la c hk (x := joint) 0 _ _ (slot)
    (joint_paid dep la c hk hx) hR ht hr)
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := (joint).1 * M * slow))).mp
  simp only [jointWith,add_assoc full]
  exact h.trans (add_le_add (unified_silence_avgExpectedCost_le dep la c) le_tsub_add)

variable (kn) in
def jointUpper (pairs : ℕ) : ℝ≥0∞ :=
  jointWith dep la c kn (admittedTimingRate dep la c kn pairs)

include hk in
theorem controller_le_jointUpper (pairs : ℕ) (hR : 0 < R) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ jointUpper dep la c kn pairs := by
  have hx := skipShares_spec hk.speedBound_nonneg hk.speedBound_lt_one
    (unplayedRoom_bounds dep la c hk ⟨0,hR⟩).1
  exact controller_le_jointWith dep la c hk hR (unplayed_timing_bound dep la c hk pairs hR
    (mul_nonneg (add_nonneg hx.first hx.second) c.missed.coe_nonneg)
    (fits dep la c hk (x := joint) hx.total))

end JointPrice

variable (kn) in
def evaluated (pairs : ℕ) (d : ℝ) : ℝ≥0∞ :=
  min (Pace.separateUpper dep la c kn pairs d)
    (min (upper dep la c kn pairs) (jointUpper dep la c kn pairs))

include hk in
theorem controller_le_evaluated (pairs : ℕ) (hR : 0 < R) {d : ℝ} (hd : 0 < d) :
    (S).avgExpectedCost unifiedMeasure (W) la c ≤ evaluated dep la c kn pairs d :=
  le_min (Pace.controller_le_separateUpper dep la c hk pairs hR hd)
    (le_min (controller_le_upper dep la c hk pairs hR) (controller_le_jointUpper dep la c hk pairs hR))

include hk in
theorem silence_le_evaluated (pairs : ℕ) (hR : 0 < R) (d : ℝ) :
    (Z).avgExpectedCost unifiedMeasure (W) la c ≤ evaluated dep la c kn pairs d := by
  refine le_min (le_trans ?_ (Pace.scaled_silence_le_separateUpper dep la c hk pairs hR d))
    (le_min (le_add_right (unified_silence_avgExpectedCost_le dep la c))
      (le_add_right (unified_silence_avgExpectedCost_le dep la c)))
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
