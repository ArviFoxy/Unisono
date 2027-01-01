-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeExposure
public import Unisono.Bellman.TransitMoments
import Unisono.Solutions.Adaptive.UnifiedMeasurable

/-!
# Joint delay of a clock probe and its reply

After the queue, propagation, interface and beacon charges, the failed
exchange test holds for every split of the remaining time. Allocate
the forward leg its entire delay envelope and leave the balance for
the return leg. This works even when the history, the successful
original and the split are selected on the same random trajectory.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.Processes (pausedPath pausedPath_monotone)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]
local notation "U" => UnifiedSpace H R
local notation "θ" p:max => extractHyper (Prod.fst p)
local notation "ω" p:max => extractDyn (Prod.snd p)

section Leg

/-- Sum of the retry scales for the link regimes intersecting the window. -/
def retryWindow (i j : H) (a b : Time) (p : HyperSpace H R) : ℝ :=
  let lo := linkRegime (extractHyper p) i j a
  let hi := linkRegime (extractHyper p) i j b
  ∑ k ∈ range ((hi-lo).toNat + 1), logNorm
    (Real.log pop.retrySlot.median + pop.retrySlot.slope * xiPairNet (extractHyper p) i j)
    pop.retrySlot.logSd (p (.linkRegimeParam i j .retrySlot (lo + k)))

private theorem retry_le_window (i j : H) {a b s : Time} (hs : s ∈ Set.Icc a b) (p : U) :
    macRetrySlot (θ p) i j s ≤ retryWindow i j a b p.1 := by
  let m := linkRegime (θ p) i j
  have hm : Monotone m := fun _ _ h => Int.floor_mono
    (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h (logNorm_pos _ _ _).le))
  have hl := hm hs.1
  have hu := hm hs.2
  have hk : (m s - m a).toNat ∈ range ((m b - m a).toNat + 1) := by
    rw [mem_range]
    omega
  have e : m a + ((m s - m a).toNat : ℤ) = m s := by omega
  let scale (k : ℤ) := logNorm
    (Real.log pop.retrySlot.median + pop.retrySlot.slope * xiPairNet (θ p) i j)
    pop.retrySlot.logSd (p.1 (.linkRegimeParam i j .retrySlot k))
  change scale (m s) ≤ ∑ k ∈ range ((m b - m a).toNat + 1), scale (m a + k)
  conv_lhs => rw [← e]
  exact single_le_sum (f := fun k : ℕ => scale (m a + k)) (fun _ _ => (logNorm_pos ..).le) hk

/-- The packet-scale bound is independent of the exponential draw.
Evaluate the existing product inequality on the unit draw. -/
private theorem packet_scale_le (i j : H) {a b s : Time} (hs : s ∈ Set.Icc a b) (p : U) :
    pktJitterScale (θ p) i j s ≤ pktJitScaleWinSup i j a b p.1 := by
  let v : DynSpace H R := Function.update p.2 (.pktJitExp i j 0) (1 : ℝ)
  have he : v (.pktJitExp i j 0) = (1 : ℝ) := Function.update_self ..
  have h := pktJitter_le_scaleWinSup_mul_exp i j hs.1 hs.2 0 (p.1,v)
  rw [pktJitter_eq_scale_mul] at h
  change pktJitterScale (θ p) i j s * max 0 (v (.pktJitExp i j 0)) ≤
    pktJitScaleWinSup i j a b p.1 * max 0 (v (.pktJitExp i j 0)) at h
  rwa [he,max_eq_right zero_le_one,mul_one,mul_one] at h

/-- The marks are indexed by the physical process, independent of
which send and receive times the protocol will select. -/
def quietMarks (i j : H) (a b : Time) (x : ℝ) (p : U) : Prop :=
  ∀ t ∈ Set.Icc a b,
    p.2 (.txJitExp i ⌊(ω p) (.txJitCount i)
      (cumIntensity ((θ p) (.swHostCells i)) (hostSwRate (θ p) i) (txJitRate (θ p) i) t)⌋) ≤ x ∧
    p.2 (.rxJitExp j ⌊(ω p) (.rxJitCount j)
      (cumIntensity ((θ p) (.swHostCells j)) (hostSwRate (θ p) j) (rxJitRate (θ p) j) t)⌋) ≤ x ∧
    p.2 (.ownJitExp i j ⌊(ω p) (.ownJitCount i j)
      (cumIntensity ((θ p) (.swLinkCells i j)) (linkSwRate (θ p) i j) (ownJitRate (θ p) i j) t)⌋) ≤ x

variable [DecidableEq H]

def delayEnvelope (i j : H) (a b : Time) (x z retry : ℝ) (p : U) : ℝ :=
  x * (txJitScaleWinSup i a b p.1 + rxJitScaleWinSup j a b p.1 + ownJitScaleWinSup i j a b p.1)
    + dynBaseDelayWinSup i j a b p + z * (pktJitScaleWinSup i j a b p.1 + retry * retryWindow i j a b p.1)

private theorem envelope_nonneg (i j : H) (a b : Time) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (test : RetryScreen ℝ) (p : U) : 0 ≤ delayEnvelope i j a b x z (test.backoff z) p :=
  add_nonneg (add_nonneg (mul_nonneg hx (add_nonneg (add_nonneg
    (hostJitScaleWinSup_nonneg ..) (hostJitScaleWinSup_nonneg ..)) (linkJitScaleWinSup_nonneg ..)))
    (dynBaseDelayWinSup_nonneg ..)) (mul_nonneg hz (add_nonneg (linkJitScaleWinSup_nonneg ..)
      (mul_nonneg (macRetryBackoff_nonneg ..) (sum_nonneg fun _ _ => (logNorm_pos ..).le))))

private theorem envelope_covers (dep : Deployment H R) (i j : H) (p : U) {a b s d x z y : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hs : s ∈ Set.Icc a b) (hu : s+d ≤ b)
    {test : RetryScreen ℝ} (hq : quietMarks i j a b x p) (hl : jitterLate dep p i j s d z y test) :
    y < delayEnvelope i j a b x z (test.backoff z) p := by
  obtain ⟨t,ht,h⟩ := hl
  have ht' : t ∈ Set.Icc a b := ⟨hs.1.trans ((le_add_of_nonneg_right
    (mul_nonneg (baseSplit_pos ..).le (baseRtt_nonneg ..))).trans ht.1),ht.2.trans hu⟩
  have h₁ := (txJitter_le_scaleWinSup_mul_exp i hs.1 hs.2 p).trans
    (mul_le_mul_of_nonneg_left (max_le hx (hq s hs).1) (hostJitScaleWinSup_nonneg ..))
  have h₂ := (rxJitter_le_scaleWinSup_mul_exp j ht'.1 ht'.2 p).trans
    (mul_le_mul_of_nonneg_left (max_le hx (hq t ht').2.1) (hostJitScaleWinSup_nonneg ..))
  have h₃ := (ownJitter_le_scaleWinSup_mul_exp i j hs.1 hs.2 p).trans
    (mul_le_mul_of_nonneg_left (max_le hx (hq s hs).2.2) (linkJitScaleWinSup_nonneg ..))
  have h₄ := mul_le_mul_of_nonneg_right (packet_scale_le i j hs p) hz
  have h₅ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (retry_le_window i j hs p)
    (show 0 ≤ test.backoff z from macRetryBackoff_nonneg ..)) hz
  unfold jitterDelay at h
  let ct := s + baseSplit (θ p) (ω p) i dep.sender * baseRtt (θ p) i dep.sender
  have hr := dynBaseDelay_le_winSup i j (ct := ct) hs.1 hs.2 p
  refine h.trans_le ?_
  change txJitter (θ p) (ω p) i s + dynBaseDelay (θ p) (ω p) i j s ct + ownJitter (θ p) (ω p) i j s +
    (pktJitterScale (θ p) i j s * z + test.backoff z * macRetrySlot (θ p) i j s * z)
      + rxJitter (θ p) (ω p) j t ≤ _
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ hr) h₃) (add_le_add h₄ h₅)) h₂).trans ?_
  unfold delayEnvelope
  exact le_of_eq (by ring)

end Leg

variable [DecidableEq H] [support : TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
  (hk : TightKnobsValid kn) (r : Fin R)

local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "E" => Real.exp maxClockLogRate
local notation "L" => E * span tp
local notation "V" => E * kn.syncWin
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "W" p:max => unifiedWorld dep p

/-- A test on the physical path alone, with no quantification over
protocol decisions, retries or selected send times. The two legs
share the time left after the fixed allowances. -/
def jointDelay (i j : H) (a b : Time) (gate room x z : ℝ) (test : RetryScreen ℝ) (p : U) : Prop :=
  i ≠ j ∧ baseRtt (θ p) i j ≤ gate ∧
  (quietMarks i j a b x p → quietMarks j i a b x p →
    room < delayEnvelope i j a b x z (test.backoff z) p +
      delayEnvelope j i a b x z (test.backoff z) p)

include hk in
theorem joint_of_failures (p : U) {n count : ℕ} {a b d cut x z : ℝ} {τ : Option ℝ}
    (hd : 0 < d) (hx : 0 ≤ x) (hz : 0 ≤ z) (budget : BeaconBudget d)
    (ha : a ≤ (W p).source.capture n - L) (hb : (W p).source.capture n + (V+d) ≤ b)
    (hc : 0 < count)
    (h : jitterFailures dep la c kn r p d cut z budget count n (historyUse τ)) :
    jointDelay i₀ j₀ a b (min cut budget.gate)
      (afterBeacons d budget.gate budget.reserve budget.allowance) x z budget.retry p := by
  let rt := baseRtt (θ p) i₀ j₀
  let room := afterBeacons d rt budget.reserve budget.allowance
  have hrt : rt ≤ budget.gate := (le_min_iff.mp h.2.1).1
  refine ⟨Ne.symm h.1,le_min ((le_min_iff.mp (le_min_iff.mp h.2.1).2).2) hrt,?_⟩
  intro hf hr
  have hroom : afterBeacons d budget.gate budget.reserve budget.allowance ≤ room :=
    sub_le_sub (sub_le_sub (sub_le_sub le_rfl hrt) le_rfl) le_rfl
  refine lt_of_le_of_lt hroom ?_
  by_contra! small
  let forward := delayEnvelope i₀ j₀ a b x z (budget.retry.backoff z) p
  have he : forward ∈ Set.Icc 0 room :=
    ⟨envelope_nonneg _ _ _ _ hx hz _ _, (le_add_of_nonneg_right
      (envelope_nonneg j₀ i₀ a b hx hz budget.retry p)).trans small⟩
  obtain ⟨l,other,hl,hu,hn,_,hs⟩ := h.2.2.2 forward he
  obtain ⟨slot,hm⟩ := card_pos.mp (hc.trans_le hn)
  obtain ⟨hs₁,hs₂,s,hs₃,hs₄,late⟩ := hs slot hm
  have hsub := history_subset dep la c kn r τ
  obtain ⟨low,high⟩ := send_bounds dep la c kn hk r p (n := n) (t := s)
    ((hsub _).1.trans (hl.trans (hs₁.trans hs₃.le)))
    (hs₄.trans (hs₂.le.trans (hu.trans (hsub _).2)))
  have hsd : s+d ≤ b := by linarith only [high,hb]
  have hsb : s ∈ Set.Icc a b := ⟨ha.trans low,(le_add_of_nonneg_right hd.le).trans hsd⟩
  rcases late with late | late
  · exact (lt_irrefl forward) (envelope_covers dep _ _ p hx hz hsb hsd hf late)
  have hbad := envelope_covers dep _ _ p hx hz hsb hsd hr late
  exact hbad.not_ge (le_sub_iff_add_le'.mpr small)

include hk in
/-- The charge covers the entire capture interval. Its duration is at
most one sample at the slowest capture rate, even when the sampling
clock and network select the same history. -/
theorem unpaidJitter_le_joint {d x z : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (cut : ℝ) (τ : Option ℝ) (m k : ℕ) (budget : BeaconBudget d) (p : U) (n : ℕ) {s : Time}
    (hs : s ∈ Set.Ioc ((W p).source.capture n) ((W p).source.capture (n+1))) :
    unpaidJitter dep la c kn r τ d cut z m k budget p n ≤
      if jointDelay i₀ j₀ (s-E/dep.rate-L) (s+(V+d)) (min cut budget.gate)
        (afterBeacons d budget.gate budget.reserve budget.allowance) x z budget.retry p
      then 1 else 0 := by
  refine (unpaidJitter_le dep la c kn r τ d cut z m k budget p n).trans ?_
  unfold commonJitter
  split
  · next h =>
    have hw := joint_of_failures dep la c kn hk r p (n := n) (τ := τ)
      (a := s-E/dep.rate-L) (b := s+(V+d)) (cut := cut) (count := k+1) hd hx hz budget
      (by linarith only [hs.2,frame_duration_le dep p n]) (add_le_add_left hs.1.le _)
      (Nat.succ_pos _) h
    rw [ite_eq_left hw,admissionOutage]
    split
    · exact le_rfl
    exact zero_le
  exact zero_le

/-- Only physical paths enter this residual, evaluated over the
window around each capture. The same charge covers every grouping
of probe attempts. -/
def windowDelay (d cut x z : ℝ) (budget : BeaconBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  ⨅ s ∈ Set.Ioc ((W p).source.capture n) ((W p).source.capture (n+1)),
    if jointDelay i₀ j₀ (s-E/dep.rate-L) (s+(V+d)) (min cut budget.gate)
      (afterBeacons d budget.gate budget.reserve budget.allowance) x z budget.retry p
    then 1 else 0

variable (τs δ cut z β x : Fin R → ℝ) (m k : Fin R → ℕ)

/-- A physical upper bound on the share entering both receiver
coverage and the settled Bellman loss. The remaining rate is a
window probability, independent of the observed packet ordinals. -/
def windowShare (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :=
  ENNReal.ofReal (speakerMean fun j =>
    beaconWindowAllowance dep la c kn j (some (τs j)) (δ j) (cut j) (z j) (β j) (m j) (k j) pairs (b j)) +
    frameRate dep (fun j => windowDelay dep la c kn j (δ j) (cut j) (x j) (z j) (b j))

include hk in
theorem beaconShare_le_window (hd : ∀ j, 0 < δ j) (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ j, 0 ≤ z j) (pairs : ℕ) (b : ∀ j, BeaconBudget (δ j)) :
    beaconShare dep la c kn τs δ cut z β m k pairs b ≤
      windowShare dep la c kn τs δ cut z β x m k pairs b := by
  refine add_le_add le_rfl (frameRate_mono dep fun j p n => ?_)
  refine le_iInf fun s => le_iInf fun hs => ?_
  have h := unpaidJitter_le_joint dep la c kn hk j (hd j) (hx j) (hz j)
    (min (cut j) (b j).gate) (some (τs j)) (m j) (k j) (b j) p n hs
  rwa [min_assoc,min_self] at h

end Unisono.Solutions.Tight.Bellman.ProbeGrid
