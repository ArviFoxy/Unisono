-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeNoise
import Unisono.Solutions.Adaptive.UnifiedTightProbCore

/-!
# Pricing repeated private extremes at the actual probe deadlines

Align a grid to the capture of each frame. Every failed cell contains
a whole run on that grid. Either each attempt encounters an extreme
private draw, or an actual exchange fails despite bounded draws. Only
the latter event still needs a rate. Each deadline pays its own
increment in the receiver's squared clock error.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)

/-- Left-align at the first grid point at or after the cell boundary.
The last attempt must end strictly before the right boundary. -/
private theorem aligned {a y w s L : ℝ} (hL : 0 < L) (hs : L < s)
    (ha : a ≤ y) (hy : y + s ≤ a + w) :
    ∃ j : ℕ, j < ⌊w/L⌋₊ + 1 ∧ ∀ m : ℕ, m < ⌊s/L⌋₊ - 1 →
      y ≤ a + j*L + m*L ∧ a + j*L + m*L + L < y + s := by
  let j := ⌈(y-a)/L⌉₊
  have ht : y - a ≤ j*L := (div_le_iff₀ hL).mp (Nat.le_ceil _)
  have hb : (j : ℝ) < (y-a)/L + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ha) hL.le)
  have hu := mul_lt_mul_of_pos_right hb hL
  rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul] at hu
  refine ⟨j, Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hL).mpr ?_)),fun m hm => ?_⟩
  · linarith only [hs,hy,hu]
  have hm' : (m : ℝ) + 1 + 1 ≤ ⌊s/L⌋₊ := by exact_mod_cast (show m+1+1 ≤ ⌊s/L⌋₊ by omega)
  have hm'' := (le_div_iff₀ hL).mp (hm'.trans (Nat.floor_le (div_nonneg (hL.trans hs).le hL.le)))
  exact ⟨by linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hL.le],
    by linarith only [hm'',hu]⟩

private theorem repeat_mul (u : ℝ) (N : ℕ) : Nat.repeat (sMul u) N s1 = u^N := by
  induction N with
  | zero => rw [pow_zero]; rfl
  | succ N ih =>
    rw [Nat.repeat,ih,pow_succ']
    rfl

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R) (r : Fin R)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "W" => unifiedWorld dep p
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "rh" => Clock.read (World.clock (W) (dep.host r))
local notation "A" => tightSyncAgeCap dep la c r kn
local notation "lag" => tightSpeakerHardLatencyCap dep r kn

section Grid
variable (kn)

def anchor : ℝ := -(E * (E / dep.rate)) - A - span tp

omit pop support in
private theorem search_eq (hr : dep.host r ≠ dep.sender) :
    anchor dep la c kn r + searchSpan cfg tp r = E * lag + A := by
  have he : outputSyncAge cfg tp r = A := by
    rw [outputSyncAge,maxClockLogRateK_eq]
    rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num]
    rfl
  have hl : remoteLag cfg tp r = lag := by
    rw [remoteLag,maxClockLogRateK_eq,tightSpeakerHardLatencyCap,ite_eq_right hr]
    change E * ((dep.speakerLead r + (cfg).outBlockDur r +
      ((1+1)*kn.maxLat + kn.lqrClampDur)) + (((1+1)+(physRateBoundK : ℝ))*kn.syncWin +
      ((1+1)*(cfg).capBufDur + 1/dep.rate))) = _
    ring
  rw [searchSpan,he,hl,maxClockLogRateK_eq,anchor]
  change -(E * (E / dep.rate)) - A - span tp +
    (E * (E / dep.rate) + (A + span tp) + (E * lag + A)) = _
  ring

/-- A run at any possible grid start for this frame. -/
def extremeRun (d z : ℝ) (n : ℕ) : Prop :=
  ∃ j < starts cfg tp r d, streak dep la c kn p r n
    (anchor dep la c kn r + j * attemptSpan tp d) (attemptSpan tp d) z (attempts tp d)

private theorem meas_run [Fintype H] (d z : ℝ) (n : ℕ) :
    MeasurableSet {ω | extremeRun dep la c kn ω r d z n} := by
  simp only [extremeRun,Set.ofPred_exists,Set.ofPred_and]
  exact .iUnion fun j => (MeasurableSet.const _).inter
    (measurable_streak dep la c kn r n _ _ _ _)

omit pop support in
include hk in
private theorem span_ge {d : ℝ} (hd : 0 ≤ d) : (tp).tick ≤ attemptSpan tp d := by
  change (tp).tick ≤ (tp).tick + (roundTrip tp d + (tp).tick)
  rw [rtt_eq]
  have ht := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  have he := Real.one_le_exp maxClockLogRate_pos.le
  have hu := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le he he)
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq H] pop support in
private theorem noise_eq (d z : ℝ) :
    noiseRisk cfg tp r d z = min 1 ((starts cfg tp r d : ℝ) *
      (trialRisk (packetSlots tp d) z)^(attempts tp d)) := by
  unfold noiseRisk
  dsimp only
  rw [repeat_mul]
  rfl

include hk in
theorem extremeRun_bound [Fintype H] {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z) (n : ℕ) :
    μ {ω | extremeRun dep la c kn ω r d z n} ≤ ENNReal.ofReal (noiseRisk cfg tp r d z) := by
  let J := starts cfg tp r d
  let F (j : ℕ) := {ω | streak dep la c kn ω r n
    (anchor dep la c kn r + j * attemptSpan tp d) (attemptSpan tp d) z (attempts tp d)}
  have h (j) : μ (F j) ≤ ENNReal.ofReal ((trialRisk (packetSlots tp d) z)^(attempts tp d)) :=
    streak_bound dep la c kn hk r n _ _ _ (span_ge dep la c kn hk hd) hz _
  rw [noise_eq,ENNReal.ofReal_min,ENNReal.ofReal_one,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine le_min prob_le_one ?_
  calc
    _ ≤ μ (⋃ j ∈ range J, F j) := by
      apply measure_mono
      rintro ω ⟨j,hj,hs⟩
      exact Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,hs⟩
    _ ≤ ∑ j ∈ range J, μ (F j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range J, ENNReal.ofReal ((trialRisk (packetSlots tp d) z)^(attempts tp d)) :=
      sum_le_sum fun j _ => h j
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end Grid

section Rate
variable (kn)

def extremeCharge (d z : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if extremeRun dep la c kn ω r d z n then 1 else 0

include hk in
theorem extremeCharge_rate [Fintype H] {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z) :
    Charge dep (extremeCharge dep la c kn r d z) (noiseRate cfg tp r d z) := by
  have ht : 0 ≤ noiseRisk cfg tp r d z := by
    rw [noise_eq]
    exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (trial_nonneg _ _) _))
  have hm (n) : Measurable fun ω => extremeCharge dep la c kn r d z ω n :=
    Measurable.ite (meas_run dep la c kn r d z n) measurable_const measurable_const
  have he (n) : (∫⁻ ω, extremeCharge dep la c kn r d z ω n ∂μ) ≤
      ENNReal.ofReal (noiseRisk cfg tp r d z) := by
    refine le_trans (le_of_eq ?_) (extremeRun_bound dep la c kn hk r hd hz n)
    rw [← setLIntegral_one,← lintegral_indicator (meas_run dep la c kn r d z n)]
    rfl
  rw [noiseRate,ProbeBand.stretch,maxClockLogRateK_eq]
  change Charge dep _ (min 1 (noiseRisk cfg tp r d z * Real.exp (maxClockLogRate+maxClockLogRate)))
  rw [← two_mul]
  refine ⟨le_min zero_le_one (mul_nonneg ht (Real.exp_pos _).le),hm,?_⟩
  rw [ENNReal.ofReal_min,ENNReal.ofReal_mul ht]
  refine le_min ?_ (longRun_accruedFrames_le_of_tail_uniform dep hm ENNReal.one_ne_top 0
    (fun _ _ h => (Nat.not_lt_zero _ h).elim) (fun n _ => he n))
  refine le_trans ?_ (Charge.const (dep := dep) zero_le_one).bound
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine lintegral_mono fun ω => (unifiedWorld dep ω).accruedFrames_mono (fun n => ?_) T
  unfold extremeCharge
  rw [ENNReal.ofReal_one]
  split <;> first | exact le_rfl | exact zero_le

end Rate

section Failure
variable (kn)

/-- A real ping fails despite bounded draws. If it arrives within
budget, its reply also has bounded draws and fails to make the
remaining deadline. There is no assumption on unrelated traffic. -/
def boundedFailure (δ x z : ℝ) : Prop :=
  ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
    sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
    ¬extreme dep.sender (dep.host r) q z p ∧
    ∀ a, (W).network.deliver dep.sender (dep.host r) t q = some a → a-t ≤ δ →
      ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
        sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
        ¬extreme (dep.host r) dep.sender v z p ∧
        ∀ u, (W).network.deliver (dep.host r) dep.sender b v = some u → δ < (a-t) + (u-b)

private theorem bounded_of_quiet {d δ x z : ℝ} {n : ℕ} (hd : δ ≤ d)
    (hq : ¬noisy dep la c kn p r n x (attemptSpan tp d) z)
    (hf : failed dep la c kn p r δ (rs ((W).source.capture n) + x)) :
    boundedFailure dep la c kn p r δ (rs ((W).source.capture n) + x) z := by
  obtain ⟨k,t,q,ht,hu,hs,hf⟩ := hf
  refine ⟨k,t,q,ht,hu,hs,?_,?_⟩
  · exact fun he => hq (.inl ⟨k,t,q,by linarith only [ht],by linarith only [hu],hs,he⟩)
  intro a ha hδ
  obtain ⟨j,b,v,hj,hab,hb,hs',hr⟩ := hf a ha
  refine ⟨j,b,v,hj,hab,hb,hs',?_,hr⟩
  intro he
  have hta := (W).network.reach_mem _ _ _ _ _ ha
  have htb := (hta.1.le.trans hta.2).trans hab
  have hab' : b ≤ a + E * (tp).tick := by
    have h := (unifiedWorld_clock_sub_bounds dep p (dep.host r) hab).1
    have h' := mul_le_mul_of_nonneg_left (show D * (b-a) ≤ (tp).tick by linarith only [h,hb])
      (Real.exp_pos maxClockLogRate).le
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h'
    linarith only [h']
  have hl := (unifiedWorld_clock_sub_bounds dep p dep.sender htb).2.trans
    (duration tp (t := t) (z := b) (δ := d) hab' (by rw [sub_self,add_zero]; exact hδ.trans hd))
  refine hq (.inr ⟨j,b,v,?_,?_,hs',he⟩)
  · linarith only [ht,((W).clock dep.sender).strictMono.monotone htb]
  · change rs b - _ ≤ x + ((tp).tick + (roundTrip tp d + (tp).tick))
    linarith only [hu,hl]

include hk in
theorem outage_without_extremes (hr : dep.host r ≠ dep.sender) {d δ z : ℝ} {n : ℕ}
    (hf : Fits tp d) (hd : δ ≤ d) (ho : outage dep la c kn p r δ n)
    (hn : ¬extremeRun dep la c kn p r d z n) :
    ∃ x, rs ((W).source.capture n) + anchor dep la c kn r ≤ x ∧
      x + attemptSpan tp d ≤ rs ((W).source.capture n) + E * lag + A ∧
      boundedFailure dep la c kn p r δ x z := by
  let now := rs ((W).source.capture n)
  let L := attemptSpan tp d
  let a := anchor dep la c kn r
  have hL := (tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos).trans_le
    (span_ge dep la c kn hk hf.nonneg)
  obtain ⟨l,hl,hu,ho⟩ := ho
  have h₁ : a ≤ l - now := by
    dsimp only [a,now,anchor]
    linarith only [hl]
  have h₂ : l - now + step tp ≤ a + searchSpan cfg tp r := by
    rw [search_eq dep la c kn r hr]
    dsimp only [now]
    linarith only [hu]
  obtain ⟨j,hj,hfit⟩ := aligned hL hf.room h₁ h₂
  have hh : ¬streak dep la c kn p r n (a+j*L) L z (attempts tp d) := fun h => hn ⟨j,hj,h⟩
  unfold streak at hh
  push Not at hh
  obtain ⟨m,hm,hq⟩ := hh
  obtain ⟨hlo,hhi⟩ := hfit m hm
  let x := a + j*L + m*L
  have hx : l ≤ now + x := by dsimp only [x,L]; linarith only [hlo]
  have hx' : now + x + L < l + step tp := by dsimp only [x,L]; linarith only [hhi]
  have hδ : roundTrip tp δ ≤ roundTrip tp d := by
    rw [rtt_eq,rtt_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le) le_rfl
  refine ⟨now+x,?_,hx'.le.trans hu,bounded_of_quiet dep la c kn p r hd hq (ho _ hx ?_)⟩
  · exact (show now + a ≤ l by linarith only [h₁]).trans hx
  · change now + x + ((tp).tick + (roundTrip tp d + (tp).tick)) < _ at hx'
    linarith only [hx',hδ]

/-- The unpriced event still requires the whole outage, even when
the reserve deadline applies. -/
def filteredFailure (reserve d z : ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  if extremeRun dep la c kn ω r d z n then 0 else remainingFailure dep la c kn r reserve d ω n

include hk in
theorem filteredFailure_witness (hr : dep.host r ≠ dep.sender) {reserve d z : ℝ} {n : ℕ}
    (hf : Fits tp d) (hp : filteredFailure dep la c kn r reserve d z p n ≠ 0) :
    let δ := if ProbeClockSafe dep p (dep.host r) (replyLag tp d) then d else min d reserve
    baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ d ∧
    ∃ x, rs ((W).source.capture n) + anchor dep la c kn r ≤ x ∧
      x + attemptSpan tp d ≤ rs ((W).source.capture n) + E * lag + A ∧
      boundedFailure dep la c kn p r δ x z := by
  unfold filteredFailure remainingFailure at hp
  split at hp
  · exact (hp rfl).elim
  next hn =>
    have extract {P : Prop} [Decidable P] (h : (if P then (1 : ℝ≥0∞) else 0) ≠ 0) : P := by
      by_contra hh
      exact h (ite_eq_right hh)
    have h := extract hp
    refine ⟨h.1,outage_without_extremes dep la c kn hk p r hr hf ?_ h.2 hn⟩
    split
    · exact le_rfl
    · exact min_le_left ..

end Failure

section Budget

def Thresholds (ds : Fin R → List ℝ) (z : Fin R → ℝ → ℝ) : Prop :=
  ∀ j, ∀ d ∈ ds j, 0 ≤ z j d

variable (kn) (reserve : Fin R → ℝ) (ds : Fin R → List ℝ) (z : Fin R → ℝ → ℝ)

def filteredPaid (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => filteredFailure dep la c kn r (reserve r) d (z r d) ω n) (ds r)

/-- Only the joint event with an actual bounded-draw failure remains.
An empty deadline list leaves the original fallback cost unchanged. -/
def filteredRate : ℝ≥0∞ :=
  frameRate dep fun j => filteredPaid dep la c kn j reserve ds z

/-- A frame can require an additional allowance only when the sender
failed and the receiver interval exceeds the path allowance. -/
def overlapPaid (ω : U) (n : ℕ) : ℝ≥0∞ :=
  min (filteredPaid dep la c kn r reserve ds z ω n) (receiverExcess dep la c kn r ω n)

/-- Apply the individual outage caps and the common frame cap before
integrating. The latter is zero if the frame has no listening pair. -/
def overlapRate : ℝ≥0∞ :=
  totalRate dep (cappedTotal dep la c kn fun j => overlapPaid dep la c kn j reserve ds z)

theorem overlapRate_le_individual : overlapRate dep la c kn reserve ds z ≤
    frameRate dep (fun j => overlapPaid dep la c kn j reserve ds z) :=
  cappedTotal_le dep la c kn _

theorem overlapRate_le : overlapRate dep la c kn reserve ds z ≤
    filteredRate dep la c kn reserve ds z :=
  (overlapRate_le_individual dep la c kn reserve ds z).trans
    (frameRate_mono dep fun _ _ _ => min_le_left ..)

theorem overlapRate_le_joint : overlapRate dep la c kn reserve ds z ≤
    totalRate dep (jointExcess dep la c kn) :=
  totalRate_mono dep fun _ _ => min_le_right ..

theorem overlapRate_le_receiver : overlapRate dep la c kn reserve ds z ≤
    frameRate dep (receiverExcess dep la c kn) :=
  (overlapRate_le_joint dep la c kn reserve ds z).trans
    (totalRate_mono dep (jointExcess_le dep la c kn))

private def noisePaid (cut : ℝ → ℝ) (xs : List ℝ) (ω : U) (n : ℕ) : ℝ≥0∞ :=
  paid cfg tp r (fun d => extremeCharge dep la c kn r d (cut d) ω n) xs

include hk in
private theorem noise_paid_rate [Fintype H] (cut : ℝ → ℝ) (xs : List ℝ)
    (hf : FitsAll tp (reserve r) xs) (hz : ∀ d ∈ xs, 0 ≤ cut d) :
    Charge dep (noisePaid dep la c kn r cut xs) (noiseEnergy cfg tp r cut xs) := by
  induction xs with
  | nil =>
    change Charge dep (fun _ _ => 0) (0 : ℝ)
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | cons d xs ih =>
    have ht := extremeCharge_rate dep la c kn hk r (hf d List.mem_cons_self).1.le
      (hz d List.mem_cons_self)
    have ha := ih (fun a h => hf a (List.mem_cons_of_mem _ h))
      (fun a h => hz a (List.mem_cons_of_mem _ h))
    have hi : 0 ≤ increment cfg tp r d xs := le_max_left ..
    exact (ht.scale hi).add ha

private theorem paid_split (ω : U) (n : ℕ) :
    filteredPaid dep la c kn r reserve ds z ω n ≤
      remainingPaid dep la c kn r (reserve r) (ds r) ω n ∧
    remainingPaid dep la c kn r (reserve r) (ds r) ω n ≤
      noisePaid dep la c kn r (z r) (ds r) ω n + filteredPaid dep la c kn r reserve ds z ω n := by
  unfold remainingPaid noisePaid filteredPaid
  induction ds r with
  | nil => simp only [paid,zero_add,le_refl,and_self]
  | cons d xs ih =>
    have h : filteredFailure dep la c kn r (reserve r) d (z r d) ω n ≤
        remainingFailure dep la c kn r (reserve r) d ω n ∧
        remainingFailure dep la c kn r (reserve r) d ω n ≤
        extremeCharge dep la c kn r d (z r d) ω n + filteredFailure dep la c kn r (reserve r) d (z r d) ω n := by
      unfold filteredFailure extremeCharge
      by_cases hh : extremeRun dep la c kn ω r d (z r d) n
      · rw [ite_eq_left hh,ite_eq_left hh,add_zero]
        refine ⟨zero_le,?_⟩
        unfold remainingFailure
        split_ifs <;> first | exact le_rfl | exact zero_le
      rw [ite_eq_right hh,ite_eq_right hh,zero_add]
      exact ⟨le_rfl,le_rfl⟩
    simp only [paid]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 zero_le) ih.1,?_⟩
    rw [add_add_add_comm,← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left h.2 zero_le) ih.2

theorem filteredRate_le :
    filteredRate dep la c kn reserve ds z ≤ remainingRate dep la c kn reserve ds :=
  frameRate_mono dep fun j ω n => (paid_split dep la c kn j reserve ds z ω n).1

include hk in
private theorem split_noise [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (hz : Thresholds ds z)
    {a b : U → ℕ → ℝ≥0∞}
    (h : ∀ ω n, a ω n ≤ (∑ j, noisePaid dep la c kn j (z j) (ds j) ω n) + b ω n)
    (hle : totalRate dep b ≤ filteredRate dep la c kn reserve ds z) :
    (totalRate dep a).toReal ≤
      (speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) + (totalRate dep b).toReal := by
  have hb := Charge.mean hR (fun j => noise_paid_rate dep la c kn hk j reserve
    (z j) (ds j) (hf j) (hz j))
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hle.trans ((filteredRate_le dep la c kn reserve ds z).trans
      (remainingRate_le dep la c kn hR reserve ds)))
  have he : totalRate dep a ≤
      ENNReal.ofReal (speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) + totalRate dep b := by
    refine Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ * b ω n)
      (y := fun ω n => (R : ℝ≥0∞)⁻¹ * a ω n) hb ?_
    intro ω n
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h ω n) zero_le
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hp⟩) he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hp,ENNReal.toReal_ofReal hb.nonneg] at hm
  exact hm

include hk in
theorem remainingRate_split [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (hz : Thresholds ds z) :
    (remainingRate dep la c kn reserve ds).toReal ≤
      (speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) +
      (filteredRate dep la c kn reserve ds z).toReal := by
  refine split_noise dep la c kn hk reserve ds z hR hf hz
    (a := fun ω n => ∑ j, remainingPaid dep la c kn j (reserve j) (ds j) ω n)
    (b := fun ω n => ∑ j, filteredPaid dep la c kn j reserve ds z ω n) ?_ le_rfl
  intro ω n
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => (paid_split dep la c kn j reserve ds z ω n).2

/-- All threshold choices are analysis parameters. Increasing z
reduces the private tail charge and broadens the remaining event. -/
def attemptMoment (pairs : ℕ) : ℝ :=
  (speakerMean fun j => knownEnergy cfg tp j Real.pi (reserve j) pairs (ds j)) +
    ((speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) +
      (filteredRate dep la c kn reserve ds z).toReal)

include hk in
theorem moment_le_attempts [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (hz : Thresholds ds z) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ attemptMoment dep la c kn reserve ds z pairs :=
  (moment_le_deadlines dep la c hk hR hf pairs).trans
    (add_le_add le_rfl (remainingRate_split dep la c kn hk reserve ds z hR hf hz))

/-- Only simultaneous failures of the two histories are unresolved.
The same propagation, drift and private noise budgets still apply. -/
def overlapMoment (pairs : ℕ) : ℝ :=
  (speakerMean fun j => knownEnergy cfg tp j Real.pi (reserve j) pairs (ds j)) +
    ((speakerMean fun j => noiseEnergy cfg tp j (z j) (ds j)) +
      (overlapRate dep la c kn reserve ds z).toReal)

theorem overlapMoment_le (hR : 0 < R) (pairs : ℕ) :
    overlapMoment dep la c kn reserve ds z pairs ≤ attemptMoment dep la c kn reserve ds z pairs := by
  have hp := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((filteredRate_le dep la c kn reserve ds z).trans (remainingRate_le dep la c kn hR reserve ds))
  exact add_le_add le_rfl (add_le_add le_rfl
    (ENNReal.toReal_mono hp (overlapRate_le dep la c kn reserve ds z)))

include hk in
/-- Bound the joint moment under the full prior, with no assumption on
how often either history succeeds. -/
theorem moment_le_overlap [Fintype H] (hR : 0 < R)
    (hf : ∀ j, FitsAll tp (reserve j) (ds j)) (hz : Thresholds ds z) (pairs : ℕ) :
    (moment dep la c kn).toReal ≤ overlapMoment dep la c kn reserve ds z pairs := by
  refine (moment_le_capped dep la c hk hR hf pairs).trans (add_le_add le_rfl ?_)
  refine split_noise dep la c kn hk reserve ds z hR hf hz
    (a := cappedTotal dep la c kn fun j => cappedPaid dep la c kn j reserve ds)
    (b := cappedTotal dep la c kn fun j => overlapPaid dep la c kn j reserve ds z) ?_
    (overlapRate_le dep la c kn reserve ds z)
  intro ω n
  rw [cappedTotal, cappedTotal, ← min_add_add_left]
  refine le_min ((min_le_left ..).trans ?_) (le_add_left (min_le_right ..))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [overlapPaid, ← min_add_add_left]
  exact le_min ((min_le_left ..).trans (paid_split dep la c kn j reserve ds z ω n).2)
    (le_add_left (min_le_right ..))

end Budget
end Unisono.Solutions.Tight.Bellman.ProbeGrid
