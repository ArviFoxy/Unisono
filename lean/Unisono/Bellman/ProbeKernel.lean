-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeOutage
public import Unisono.Solutions.Adaptive.UnifiedTransportLaws
import Unisono.Solutions.Adaptive.UnifiedTightSyncCox
import Unisono.Solutions.Adaptive.UnifiedTightSyncProb
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Mathlib.Analysis.Convex.Mul

/-!
# Clock probes on paths with idle queues

Price fixed interfaces and beacon waits under the joint network
law once per route and window. Split the remaining time between
the two legs. A failed slot with bounded packet draws must see
excess jitter, propagation or retry delay for every such split.
The optional retry test charges high failure logits on both legs.
With that test, the remaining packet term only contains jitter.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.Processes (backlog)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ] [support : TimingSupport pop]
  (dep : Deployment H R)
local notation "U" => UnifiedSpace H R
local notation "μ" => (unifiedMeasure : Measure U)
local notation "θ" p:max => extractHyper (Prod.fst p)
local notation "ω" p:max => extractDyn (Prod.snd p)

section PrivateDraws

omit support in
/-- The uniform threshold and binary weights are common to both
runs. Smaller uniforms can only increase the selected backoff. -/
private theorem retry_antitone (prob : ℝ) {u v : ℝ} (h : u ≤ v) :
    macRetryBackoff prob v ≤ macRetryBackoff prob u := by
  let steps := retrySteps (· * ·) (· + ·) (fun x y : ℝ => decide (x < y)) 0 1 prob
  have compare (n : ℕ) :
      (steps v n).1 = (steps u n).1 ∧ (steps v n).2.1 = (steps u n).2.1 ∧
      0 ≤ (steps u n).2.1 ∧ (steps u n).2.2 ≤ (steps u n).2.1 ∧
      (steps v n).2.2 ≤ (steps u n).2.2 := by
    induction n with
    | zero => exact ⟨rfl,rfl,zero_le_one,zero_le_one,le_rfl⟩
    | succ n ih =>
      obtain ⟨hp,hw,hn,hb,hm⟩ := ih
      refine ⟨congrArg (· * prob) hp,congrArg (fun x => x + x) hw,add_nonneg hn hn,?_,?_⟩
      · change (if decide (u < (steps u n).1) then (steps u n).2.1 else (steps u n).2.2)
          ≤ (steps u n).2.1 + (steps u n).2.1
        split
        · exact le_add_of_nonneg_right hn
        exact hb.trans (le_add_of_nonneg_right hn)
      change (if decide (v < (steps v n).1) then (steps v n).2.1 else (steps v n).2.2)
        ≤ (if decide (u < (steps u n).1) then (steps u n).2.1 else (steps u n).2.2)
      rw [hp,hw]
      simp only [decide_eq_true_eq]
      split
      · next hv => rw [ite_eq_left (h.trans_lt hv)]
      split
      · exact hm.trans hb
      exact hm
  exact (compare pop.retryLimit).2.2.2.2

omit support [DecidableEq H] in
/-- Both exponentials and the retry uniform come from the same
non-extreme packet. No independence from its send time is needed. -/
theorem packet_le_extra_of_quiet (i j : H) (p : U) (s ct : Time) {q : ℕ} {z : ℝ}
    (hz : 0 ≤ z) (hq : ¬extreme i j q (.retry z) p) :
    pktJitter (θ p) (ω p) i j s q + macRetryDelay (θ p) (ω p) i j s ct 0 0 q ≤
      packetExtra z (macFailProb (θ p) i j s ct 0 0) (pktJitterScale (θ p) i j s)
        (macRetrySlot (θ p) i j s) := by
  have hu : macCut (.retry z) ≤ (ω p) (.pktMacU i j q) := le_of_not_gt fun h => hq (.inl h)
  have hj : (ω p) (.pktJitExp i j q) ≤ z := le_of_not_gt fun h => hq (.inr (.inr (.inl h)))
  have hm : (ω p) (.pktMacExp i j q) ≤ z := le_of_not_gt fun h => hq (.inr (.inr (.inr h)))
  rw [pktJitter_eq_scale_mul]
  have hs : 0 ≤ macRetrySlot (θ p) i j s := (logNorm_pos _ _ _).le
  refine add_le_add (mul_le_mul_of_nonneg_left (max_le hz hj) (pktJitterScale_pos ..).le) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (retry_antitone _ hu) hs)
    (max_le hz hm) (le_max_left ..) (mul_nonneg (macRetryBackoff_nonneg ..) hs)

omit support in
/-- The test uses strict comparison at each retry. Equality with the
failure probability already excludes every positive backoff. -/
theorem backoff_zero {v u : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hu : v ≤ u) :
    macRetryBackoff v u = 0 := by
  let steps := retrySteps (· * ·) (· + ·) (fun x y : ℝ => decide (x < y)) 0 1 v u
  have h (n : ℕ) : (steps n).1 ≤ v ∧ (steps n).2.2 = 0 := by
    induction n with
    | zero => exact ⟨le_rfl,rfl⟩
    | succ n ih =>
      refine ⟨(mul_le_mul_of_nonneg_right ih.1 hv.1).trans
        (mul_le_of_le_one_right hv.1 hv.2),?_⟩
      change (if decide (u < (steps n).1) then (steps n).2.1 else (steps n).2.2) = 0
      rw [decide_eq_false (ih.1.trans hu).not_gt,ite_eq_right Bool.false_ne_true,ih.2]
  exact (h pop.retryLimit).2

/-- The stricter test leaves only packet jitter. With the original
test the packet can still incur the full retry term. -/
def packetBound (z prob scale slot : ℝ) : Option ℝ → ℝ
  | none => packetExtra z prob scale slot
  | some _ => scale * z

omit [DecidableEq H] in
theorem packet_le_of_screen (i j : H) (p : U) (s ct : Time) {q : ℕ} {z : ℝ}
    {mac : Option ℝ} (hz : 0 ≤ z) (hq : ¬extreme i j q (.screen z mac) p)
    (h : ∀ u ∈ mac, macFailProb (θ p) i j s ct 0 0 ≤ u) :
    pktJitter (θ p) (ω p) i j s q + macRetryDelay (θ p) (ω p) i j s ct 0 0 q ≤
      packetBound z (macFailProb (θ p) i j s ct 0 0) (pktJitterScale (θ p) i j s)
        (macRetrySlot (θ p) i j s) mac := by
  cases mac with
  | none => exact packet_le_extra_of_quiet i j p s ct hz hq
  | some u =>
    have hc : pop.failureCap ∈ Set.Ioo (0 : ℝ) 1 :=
      support.fractions _ (by simp [WorldPrior.fractions])
    have hv : macFailProb (θ p) i j s ct 0 0 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hc.1.le (sigmoid_pos _).le,
        (mul_le_of_le_one_right hc.1.le (sigmoid_lt_one _).le).trans hc.2.le⟩
    have hu : macFailProb (θ p) i j s ct 0 0 ≤ (ω p) (.pktMacU i j q) := by
      refine le_trans (b := macCut (.screen z (some u))) ?_ (le_of_not_gt fun h => hq (.inl h))
      exact le_max_of_le_right (le_min hv.2 (le_max_of_le_left (h u rfl)))
    have hj : (ω p) (.pktJitExp i j q) ≤ z := le_of_not_gt fun e => hq (.inr (.inr (.inl e)))
    rw [macRetryDelay,backoff_zero hv hu,zero_mul,zero_mul,add_zero,pktJitter_eq_scale_mul]
    exact mul_le_mul_of_nonneg_left (max_le hz hj) (pktJitterScale_pos ..).le

end PrivateDraws

/-- Fixed time spent on a leg of the exchange, before any varying
delay. The two directions generally have different costs. -/
def legFixed (p : U) (i j : H) : ℝ :=
  baseSplit (θ p) (ω p) i j * baseRtt (θ p) i j +
    txNicBase (θ p) (ω p) i + rxNicBase (θ p) (ω p) j

/-- Half of the interface portion of a round trip. -/
def interfaceHalf (p : U) (i j : H) : ℝ :=
  ((txNicBase (θ p) (ω p) i + rxNicBase (θ p) (ω p) j) +
    (txNicBase (θ p) (ω p) j + rxNicBase (θ p) (ω p) i)) / 2

private theorem propagation_le_fixed (p : U) (i j : H) :
    baseSplit (θ p) (ω p) i j * baseRtt (θ p) i j ≤ legFixed p i j :=
  (le_add_of_nonneg_right (txNicBase_pos (θ p) (ω p) i).le).trans
    (le_add_of_nonneg_right (rxNicBase_pos (θ p) (ω p) j).le)

omit support in
private theorem fixed_sum (p : U) (i j : H) :
    legFixed p i j + legFixed p j i = baseRtt (θ p) i j + 2 * interfaceHalf p i j := by
  unfold legFixed interfaceHalf
  rw [baseRtt_symm (θ p) j i]
  linear_combination baseRtt (θ p) i j * baseSplit_symm_add (θ p) (ω p) i j

/-- Variable delay after removing the beacon wait. The channel
clock shifts on the reply. -/
def jitterDelay (p : U) (i j : H) (s : Time) (z : ℝ) (mac : Option ℝ := none) : ℝ :=
  let ct := s + baseSplit (θ p) (ω p) i dep.sender * baseRtt (θ p) i dep.sender
  txJitter (θ p) (ω p) i s + dynBaseDelay (θ p) (ω p) i j s ct + ownJitter (θ p) (ω p) i j s +
    packetBound z (macFailProb (θ p) i j s ct 0 0) (pktJitterScale (θ p) i j s)
      (macRetrySlot (θ p) i j s) mac

def varyingDelay (p : U) (i j : H) (s : Time) (z : ℝ) (mac : Option ℝ := none) : ℝ :=
  beaconWait (θ p) (ω p) i j s + jitterDelay dep p i j s z mac

/-- Charge receive jitter only over a bounded interval. Even a
packet already late before reaching the receiver passes this test. -/
def delayLate (p : U) (i j : H) (s : Time) (d delay x : ℝ) : Prop :=
  ∃ t ∈ Set.Icc (s + baseSplit (θ p) (ω p) i j * baseRtt (θ p) i j) (s+d),
    x < delay + rxJitter (θ p) (ω p) j t

/-- With a stricter test, this leg must be late unless the failure
probability exceeds the chosen cutoff. The beacon comparison prices
that exception over the whole observation window. -/
def varyingLate (p : U) (i j : H) (s : Time) (d z x : ℝ) (mac : Option ℝ := none) : Prop :=
  let ct := s + baseSplit (θ p) (ω p) i dep.sender * baseRtt (θ p) i dep.sender
  (∀ u ∈ mac, macFailProb (θ p) i j s ct 0 0 ≤ u) →
    delayLate p i j s d (varyingDelay dep p i j s z mac) x

def jitterLate (p : U) (i j : H) (s : Time) (d z x : ℝ) (mac : Option ℝ := none) : Prop :=
  delayLate p i j s d (jitterDelay dep p i j s z mac) x

section Clear

variable (p : UnifiedSpace H R) (i j : H) (s : Time)
local notation "ct₀" => s + baseSplit (θ p) (ω p) i dep.sender * baseRtt (θ p) i dep.sender
local notation "prop₀" => baseSplit (θ p) (ω p) i j * baseRtt (θ p) i j
local notation "rx" q:max => arrivesAtRx (θ p) (ω p) dep i j s q

private theorem arrival_bounds {mac : Option ℝ} {q : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (hl : leaves (θ p) (ω p) i s = s) (hr : released (θ p) (ω p) i j s = s)
    (hh : backlog (macHolPaused (θ p) (ω p) i j) s = 0)
    (hm : backlog (mediumStorm (θ p) (ω p) i) s = 0)
    (hc : backlog (channelStorm (θ p) (ω p)) (ct₀) = 0)
    (hq : ¬extreme i j q (.screen z mac) p)
    (hs : ∀ u ∈ mac, macFailProb (θ p) i j s (ct₀) 0 0 ≤ u) :
    s + prop₀ ≤ rx q ∧ rx q + rxNicBase (θ p) (ω p) j ≤
      s + legFixed p i j + varyingDelay dep p i j s z mac := by
  constructor
  · have ha := beacon_add_jitter_le_arrival (θ p) (ω p) dep i j s q
    dsimp only at ha
    rw [hr,hh,add_zero,hl] at ha
    refine le_trans (add_le_add_left ?_ _) ha
    exact (le_add_of_nonneg_right (beaconWait_nonneg ..)).trans
      ((le_add_of_nonneg_right (txJitter_nonneg ..)).trans
        ((le_add_of_nonneg_right (dynBaseDelay_nonneg ..)).trans
          ((le_add_of_nonneg_right (ownJitter_nonneg ..)).trans
            (le_add_of_nonneg_right (txNicBase_pos ..).le))))
  have ht : channelTime (θ p) (ω p) dep i s = ct₀ := by rw [channelTime, hl]
  unfold arrivesAtRx legFixed varyingDelay jitterDelay
  simp only [hr,hl,ht,hh,hm,hc,mul_zero,add_zero,lt_self_iff_false,ite_false,one_mul]
  linarith only [packet_le_of_screen i j p s (ct₀) hz hq hs]

/-- The preliminary channel-time obstruction is impossible once the
leg has its own propagation time. On a clear leg keep both the send
time and a possible receive time, even for an arbitrarily late packet. -/
theorem varyingLate_of_obstruction {mac : Option ℝ} (hleg : i = dep.sender ∨ j = dep.sender)
    {d z δ x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hf : legFixed p i j + x ≤ δ) (hd : δ ≤ d)
    (ho : backlog (PathSample.outage (θ p) (ω p) i j) s = 0)
    (hw : obstructionAt dep p i j z δ s .storms mac) : varyingLate dep p i j s d z x mac := by
  intro hs
  have hb : prop₀ ≤ δ := (propagation_le_fixed p i j).trans
    ((le_add_of_nonneg_right hx).trans hf)
  have ht : ct₀ - s ≤ δ := by
    rw [add_sub_cancel_left]
    rcases hleg with hi|hj
    · rw [hi,baseRtt_self,mul_zero]
      exact (mul_nonneg (baseSplit_pos ..).le (baseRtt_nonneg ..)).trans hb
    rw [hj] at hb
    exact hb
  simp only [obstructionAt,ite_true,ht.not_gt,ho,lt_self_iff_false,false_or] at hw
  obtain ⟨hl,hr,hh,hm,hc,q,_,hq,_,_,ha⟩ := hw
  obtain ⟨hlo,hhi⟩ := arrival_bounds dep p i j s hz hl hr hh hm hc hq hs
  by_cases he : rx q ≤ s+d
  · refine ⟨_,⟨hlo,he⟩,?_⟩
    unfold reaches at ha
    linarith only [hf,hhi,ha]
  refine ⟨s + prop₀,⟨le_rfl,add_le_add_right (hb.trans hd) _⟩,?_⟩
  linarith only [hf,hd,hhi,lt_of_not_ge he,rxNicBase_pos (θ p) (ω p) j,
    rxJitter_nonneg (θ p) (ω p) j (s + prop₀)]

end Clear

/-- Choices used only in the proof. The gate leaves enough room
for both halves of the interface time even on the slowest admitted
route. Faster routes keep all their additional time. -/
structure InterfaceBudget (d : ℝ) where
  gate : ℝ
  reserve : ℝ
  order : ℕ
  positive : 0 < gate
  pos : 0 < reserve
  fit : 0 ≤ interfaceRoom d gate reserve

/-- One allowance per direction. Charge excessive waits on the
whole window before testing the remaining delays at each send. -/
structure BeaconBudget (d : ℝ) extends InterfaceBudget d where
  allowance : ℝ
  pos_wait : 0 < allowance
  room : 0 ≤ afterBeacons d gate reserve allowance
  retry : RetryScreen ℝ := .exhaustion
  /-- A group of b+1 successive starts retains n−b common slots.
  The full-interval bound remains available for every choice. -/
  trim : Option ℕ := none

variable (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ) (r : Fin R)
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "i₀" => dep.sender
local notation "j₀" => dep.host r
local notation "rs" p:max => Clock.read (World.clock (unifiedWorld dep p) dep.sender)
local notation "rt" p:max => baseRtt (θ p) i₀ j₀

/-- For every split of the available round-trip time, a probe interval has
enough disjoint slots with excessive varying delay in either direction.
No send schedule or packet mark is quantified over. -/
def delayFailures (p : U) (d cut gate room : ℝ) (count n : ℕ) (purpose : ProbeUse)
    (late : H → H → Time → ℝ → Prop) : Prop :=
  j₀ ≠ i₀ ∧ rt p ≤ min gate (min d cut) ∧
  let now := (rs p) ((unifiedWorld dep p).source.capture n)
  0 ≤ room ∧ ∀ x ∈ Set.Icc 0 room, ∃ (l : ℝ) (other : Finset ℝ),
    searchLeft dep la c kn r purpose now ≤ l ∧
    l + probeWindow tp ≤ searchRight dep la c kn r purpose now ∧
    count ≤ other.card ∧
    (∀ a ∈ other, ∀ b ∈ other, a < b → a + attemptSpan tp d ≤ b) ∧
    (∀ a ∈ other, l ≤ a ∧ a + attemptSpan tp d < l + probeWindow tp ∧
      ∃ s, a < (rs p) s ∧ (rs p) s ≤ a + attemptSpan tp d ∧
        (late i₀ j₀ s x ∨ late j₀ i₀ s (room-x)))

def varyingFailures (p : U) (d cut z : ℝ) (b : InterfaceBudget d)
    (count n : ℕ) (purpose : ProbeUse) (mac : Option ℝ := none) : Prop :=
  delayFailures dep la c kn r p d cut b.gate (interfaceRoom d (rt p) b.reserve)
    count n purpose (fun i j s x => varyingLate dep p i j s d z x mac)

def jitterFailures (p : U) (d cut z : ℝ) (b : BeaconBudget d)
    (count n : ℕ) (purpose : ProbeUse) : Prop :=
  delayFailures dep la c kn r p d cut b.gate (afterBeacons d (rt p) b.reserve b.allowance)
    count n purpose (fun i j s x => jitterLate dep p i j s d z x b.retry.floor)

omit pop support in
theorem room_nonneg {d t : ℝ} (budget : InterfaceBudget d) (ht : t ≤ budget.gate) :
    0 ≤ interfaceRoom d t budget.reserve := by
  change 0 ≤ d - t - (budget.reserve + budget.reserve)
  exact le_trans (show 0 ≤ d - budget.gate - (budget.reserve + budget.reserve) from budget.fit)
    (sub_le_sub (sub_le_sub le_rfl ht) le_rfl)

private theorem legFixed_nonneg (p : U) (i j : H) : 0 ≤ legFixed p i j :=
  (mul_nonneg (baseSplit_pos (θ p) (ω p) i j).le (baseRtt_nonneg ..)).trans
    (propagation_le_fixed p i j)

/-- Split after the actual propagation and both interfaces. The
receiver need not know that split. The obstruction test holds for
every forward deadline, including this particular one. -/
theorem varyingFailures_of_other {mac : Option ℝ} (p : U) {d cut z : ℝ} (b : InterfaceBudget d)
    {count n : ℕ} {purpose : ProbeUse} (hz : 0 ≤ z) (hg : rt p ≤ b.gate)
    (hn : interfaceHalf p i₀ j₀ ≤ b.reserve)
    (ho : otherFailures dep la c kn r p d cut z count n .storms purpose mac) :
    varyingFailures dep la c kn r p d cut z b count n purpose mac := by
  refine ⟨ho.1,le_min hg ho.2.1,room_nonneg b hg,?_⟩
  let room := interfaceRoom d (rt p) b.reserve
  intro x hx
  have hy : 0 ≤ room - x := sub_nonneg.mpr hx.2
  let f := legFixed p i₀ j₀ + x
  have hf : 0 ≤ f := add_nonneg (legFixed_nonneg ..) hx.1
  have hb : legFixed p j₀ i₀ + (room - x) ≤ d - f := by
    have he : room = d - rt p - (b.reserve + b.reserve) := rfl
    unfold f
    linarith only [fixed_sum p i₀ j₀,he,hn]
  have hu : f ≤ d := sub_nonneg.mp ((add_nonneg (legFixed_nonneg ..) hy).trans hb)
  obtain ⟨l,other,hl,hr,hc,hsep,hslot⟩ := ho.2.2 f hu
  refine ⟨l,other,hl,hr,hc,hsep,fun a ha => ?_⟩
  obtain ⟨ha₁,ha₂,s,hs,hs',hw,h₁,h₂⟩ := hslot a ha
  refine ⟨ha₁,ha₂,s,hs,hs',?_⟩
  rcases hw with hw|hw
  · exact .inl (varyingLate_of_obstruction dep p i₀ j₀ s (.inl rfl) hz hx.1 le_rfl hu h₁ hw)
  exact .inr (varyingLate_of_obstruction dep p j₀ i₀ s (.inr rfl) hz hy hb
    (sub_le_self _ hf) h₂ hw)

section Interfaces

omit support in
theorem interfaceRisk_real (B v : ℝ) (k : ℕ) :
    interfaceRisk Real.pi B v k = min 1 ((v^k)⁻¹ * fpNicBasePairTruncMoment B k) := by
  have he (t : ℝ) (n : ℕ) : Nat.repeat (sMul t) n s1 = t^n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Nat.repeat,ih,pow_succ']; rfl
  unfold interfaceRisk
  dsimp only
  rw [he,admittedNetExpUpper_real]
  change min 1 ((pop.nicShare * pop.nic.median / v)^k *
    (Real.exp ((k * pop.nic.logSd) * (k * pop.nic.logSd) / (1+1)) *
      fpTruncXiNetExp (k * pop.nic.slope) B)) = _
  rw [div_pow,div_eq_mul_inv,mul_comm _ (v^k)⁻¹,mul_assoc,← pow_two,one_add_one_eq_two]
  rfl

omit pop support in
private theorem average_pow (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x+y)/2)^k ≤ (1/2) * (x^k+y^k) := by
  have h := (convexOn_pow (𝕜 := ℝ) k).2 (show x ∈ Set.Ici (0 : ℝ) from hx)
    (show y ∈ Set.Ici (0 : ℝ) from hy) (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num)
    (by norm_num)
  rw [show (x+y)/2 = (1/2)*x + (1/2)*y by ring, mul_add]
  exact h

/-- One charge for the whole route under the propagation gate.
The threshold applies to half the sum of both legs. -/
def interfacePaid (B v : ℝ) (p : U) (_ : ℕ) : ℝ≥0∞ :=
  if rt p ≤ B ∧ v < interfaceHalf p i₀ j₀ then 1 else 0

omit support in
private theorem interfacePaid_measurable (B v : ℝ) (n : ℕ) :
    Measurable fun p => interfacePaid dep r B v p n := by
  have hm : Measurable fun p : U => interfaceHalf p i₀ j₀ :=
    (((measurable_txNicBase i₀).add (measurable_rxNicBase j₀)).add
      ((measurable_txNicBase j₀).add (measurable_rxNicBase i₀))).div_const 2
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le ((measurable_baseRtt_hyper i₀ j₀).comp measurable_fst)
    measurable_const).inter (measurableSet_lt measurable_const hm)

private theorem interface_integral (hr : j₀ ≠ i₀) (B : ℝ) {v : ℝ} (hv : 0 < v) (k : ℕ) :
    ∫⁻ p, interfacePaid dep r B v p 0 ∂μ ≤ ENNReal.ofReal (interfaceRisk Real.pi B v k) := by
  rw [interfaceRisk_real,ENNReal.ofReal_min,ENNReal.ofReal_one]
  have hpow := pow_pos hv k
  refine le_min ?_ ?_
  · refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) ?_).trans ?_
    · intro p
      dsimp only [interfacePaid]
      split
      · exact le_rfl
      exact zero_le
    rw [lintegral_const,measure_univ,mul_one]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hpow.le)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (nicPair_moment (R := R) hr.symm B k (average_pow k)) zero_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  unfold interfacePaid
  split
  next h =>
    rw [Set.indicator_of_mem h.1,← ENNReal.ofReal_mul (inv_nonneg.mpr hpow.le),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← inv_mul_cancel₀ hpow.ne']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hv.le h.2.le k) (inv_nonneg.mpr hpow.le))
  exact zero_le

/-- Long-run full-prior cost of exceeding the fixed interface budget.
Convexity needs no independence between the two host scores. -/
theorem interfacePaid_rate (hr : j₀ ≠ i₀) (B : ℝ) {v : ℝ} (hv : 0 < v) (k : ℕ) :
    Charge dep (interfacePaid dep r B v) (interfaceRisk Real.pi B v k) := by
  have hi := interface_integral dep r hr B hv k
  refine ⟨?_,interfacePaid_measurable dep r B v,?_⟩
  · rw [interfaceRisk_real]
    have hs := mul_pos support.nic (support.positive pop.nic.median (by simp [WorldPrior.positiveInputs]))
    exact le_min zero_le_one (mul_nonneg (inv_nonneg.mpr (pow_pos hv k).le)
      (mul_nonneg (pow_nonneg hs.le _) (mul_nonneg (Real.exp_pos _).le (fpTruncXiNetExp_nonneg ..))))
  exact (longRun_accruedFrames_const_le dep (Z := fun p => interfacePaid dep r B v p 0)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)).trans hi

variable {d : ℝ}

/-- Static charges on a remote route. Only the additional propagation
band below the two previous cutoffs remains unpaid. -/
def fixedPaidAt (cut : ℝ) (b : InterfaceBudget d) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if j₀ = i₀ then 0 else
    baseTail dep r b.gate p 0 - baseTail dep r (min d cut) p 0 +
    interfacePaid dep r (min b.gate (min d cut)) b.reserve p n

def fixedAllowance (cut : ℝ) (b : InterfaceBudget d) (pairs : ℕ) : ℝ :=
  if j₀ = i₀ then 0 else
    pathBand Real.pi b.gate (min d cut) pairs +
    interfaceRisk Real.pi (min b.gate (min d cut)) b.reserve b.order

theorem fixedPaidAt_rate (cut : ℝ) (b : InterfaceBudget d) (pairs : ℕ) :
    Charge dep (fixedPaidAt dep r cut b) (fixedAllowance dep r cut b pairs) := by
  unfold fixedPaidAt fixedAllowance
  by_cases h : j₀ = i₀
  · simp only [ite_eq_left h]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  simp only [ite_eq_right h]
  exact (band_rate dep r h b.positive (min d cut) pairs).add
    (interfacePaid_rate dep r h _ b.pos _)

/-- Outside the static payment the failures are witnessed by the
varying terms alone. This holds even for a data-dependent count. -/
theorem fixed_or_varying {mac : Option ℝ} (p : U) {cut z : ℝ} (b : InterfaceBudget d)
    {count n : ℕ} {purpose : ProbeUse} (hz : 0 ≤ z)
    (ho : otherFailures dep la c kn r p d cut z count n .storms purpose mac) :
    1 ≤ fixedPaidAt dep r cut b p n ∨
      varyingFailures dep la c kn r p d cut z b count n purpose mac := by
  rw [fixedPaidAt,ite_eq_right ho.1]
  by_cases hg : rt p ≤ b.gate
  · by_cases hn : interfaceHalf p i₀ j₀ ≤ b.reserve
    · exact .inr (varyingFailures_of_other dep la c kn r p b hz hg hn ho)
    left
    rw [interfacePaid,ite_eq_left ⟨le_min hg ho.2.1,lt_of_not_ge hn⟩]
    exact le_add_left le_rfl
  left
  rw [baseTail,baseTail,ite_eq_left (lt_of_not_ge hg),ite_eq_right ho.2.1.not_gt,tsub_zero]
  exact le_add_right le_rfl

end Interfaces

/-- A beacon payment covers all probes on the same route and
window. Without it, move both deadlines inward by the allowance.
The new witnesses retain the send and receive times of the old ones. -/
theorem beacon_or_jitter (hk : TightKnobsValid kn) (p : U)
    {d cut z : ℝ} (b : BeaconBudget d) {count n : ℕ} {purpose : ProbeUse}
    (hd : 0 ≤ d) (hsub : ∀ t,
      searchLeft dep la c kn r .admission t ≤ searchLeft dep la c kn r purpose t ∧
      searchRight dep la c kn r purpose t ≤ searchRight dep la c kn r .admission t)
    (ho : varyingFailures dep la c kn r p d cut z b.toInterfaceBudget count n purpose b.retry.floor) :
    1 ≤ beaconPaid dep la c kn r (min b.gate (min d cut)) d b.allowance p n +
      failurePaid dep la c kn r (min b.gate (min d cut)) d b.retry.ceiling p n ∨
      jitterFailures dep la c kn r p d cut z b count n purpose := by
  by_cases hp : 1 ≤ beaconPaid dep la c kn r (min b.gate (min d cut)) d b.allowance p n
  · exact .inl (le_add_right hp)
  by_cases hm : 1 ≤ failurePaid dep la c kn r (min b.gate (min d cut)) d b.retry.ceiling p n
  · exact .inl (le_add_left hm)
  right
  rw [beaconPaid,ite_eq_right ho.1] at hp
  rw [failurePaid,ite_eq_right ho.1] at hm
  have hsum := (min_lt_iff.mp (lt_of_not_ge hm)).resolve_left (lt_irrefl _)
  let y := b.allowance
  let full := interfaceRoom d (rt p) b.reserve
  let room := afterBeacons d (rt p) b.reserve y
  have eq : room = full - (y+y) := rfl
  have hn : 0 ≤ room := b.room.trans
    (sub_le_sub (sub_le_sub (sub_le_sub le_rfl (le_min_iff.mp ho.2.1).1) le_rfl) le_rfl)
  refine ⟨ho.1,ho.2.1,hn,?_⟩
  intro x hx
  have hx' : x + y ∈ Set.Icc 0 full := by
    have h : x ≤ room := hx.2
    have hy : 0 < y := b.pos_wait
    exact ⟨add_nonneg hx.1 hy.le,by linarith only [h,eq,hy]⟩
  obtain ⟨l,other,hl,hu,hc,hsep,hslot⟩ := ho.2.2.2 (x+y) hx'
  refine ⟨l,other,hl,hu,hc,hsep,fun a ha => ?_⟩
  obtain ⟨ha₁,ha₂,s,hs,hs',hw⟩ := hslot a ha
  obtain ⟨low,high⟩ := send_bounds dep la c kn hk r p (n := n) (t := s)
    ((hsub _).1.trans (hl.trans (ha₁.trans hs.le)))
    (hs'.trans (ha₂.le.trans (hu.trans (hsub _).2)))
  have bound := high.trans (add_le_add le_rfl (le_add_of_nonneg_right hd))
  refine ⟨ha₁,ha₂,s,hs,hs',?_⟩
  rcases hw with hw|hw
  · obtain ⟨t,ht,ht'⟩ := hw (failure_le_floor dep la c kn i₀ j₀ p _ b.retry ho.2.1 low bound
      ((le_add_right le_rfl).trans_lt hsum))
    have hf : beaconWait (θ p) (ω p) i₀ j₀ s ≤ y := by
      refine le_of_not_gt fun h => hp (le_min le_rfl (le_add_right ?_))
      have hh := highBeacon_of_wait i₀ j₀ p b.pos_wait ho.2.1 low bound h
      rw [beaconLeg,ite_eq_left hh]
    refine .inl ⟨t,ht,?_⟩
    change x + y < beaconWait (θ p) (ω p) i₀ j₀ s + jitterDelay dep p i₀ j₀ s z b.retry.floor +
      rxJitter (θ p) (ω p) j₀ t at ht'
    linarith only [ht',hf]
  have hg : baseRtt (θ p) j₀ i₀ ≤ min b.gate (min d cut) := by
    rw [baseRtt_symm (θ p) j₀ i₀]
    exact ho.2.1
  obtain ⟨t,ht,ht'⟩ := hw (failure_le_floor dep la c kn j₀ i₀ p _ b.retry hg low bound
    ((le_add_left le_rfl).trans_lt hsum))
  have hr : beaconWait (θ p) (ω p) j₀ i₀ s ≤ y := by
    refine le_of_not_gt fun h => hp (le_min le_rfl (le_add_left ?_))
    have hh := highBeacon_of_wait j₀ i₀ p b.pos_wait hg low bound h
    rw [beaconLeg,ite_eq_left hh]
  refine .inr ⟨t,ht,?_⟩
  change full - (x+y) < beaconWait (θ p) (ω p) j₀ i₀ s + jitterDelay dep p j₀ i₀ s z b.retry.floor +
    rxJitter (θ p) (ω p) i₀ t at ht'
  change room - x < jitterDelay dep p j₀ i₀ s z b.retry.floor + rxJitter (θ p) (ω p) i₀ t
  linarith only [ht',hr,eq]

end Unisono.Solutions.Tight.Bellman.ProbeGrid
