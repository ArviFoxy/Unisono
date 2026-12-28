-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Receiver
public import Unisono.Bellman.Commands
import Unisono.Solutions.Adaptive.UnifiedSyncConcentration

/-!
# Clock admission at one sender handover

Keep every other field of the sender's prescription fixed. Compare
complete continuations, so an admission can affect later observations,
interruptions and restarts as well as the timing of a played sample.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}

/-- The comparator retains the actual sender bit. Missing estimates,
expired probes and empty schedules have no second action. -/
theorem admissionOffer_eq (tp : DerivedParams ℝ) (st : AlgState H R ℝ)
    (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (h : admissionOffer tp st dst now = some (a,x)) :
    (syncInfoFor tp st dst now).ready = a ∧ x ≤ tp.knobs.maxLat ∧
      (a = true ↔ x ≤ offerBudget tp (soleOffer R tp st.edges dst)) := by
  unfold admissionOffer at h
  cases he : lookupEdge st.edges dst with
  | none => simp [he] at h
  | some e =>
    have hh : (!st.levels.isEmpty && AlgScalar.le (sSub now e.refTime) tp.fenceAge &&
        AlgScalar.le (edgeRadius tp e now) tp.knobs.maxLat) = true := by
      by_contra hbad
      simp only [he, Option.bind_eq_bind, Option.bind_some, guard, hbad] at h
      cases h
    simp only [he, Option.bind_eq_bind, Option.bind_some, guard, hh, ↓reduceIte] at h
    have heq : (AlgScalar.le (edgeRadius tp e now)
        (offerBudget tp (soleOffer R tp st.edges dst)), edgeRadius tp e now) = (a,x) :=
      Option.some.inj h
    cases heq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
    refine ⟨?_,of_decide_eq_true hh.2, decide_eq_true_iff⟩
    unfold syncInfoFor
    rw [he]
    dsimp only
    rw [show AlgScalar.le (sSub now e.refTime) tp.fenceAge = true from hh.1.2,
      hh.1.1, Bool.not_false, Bool.and_true, Bool.true_and]

private theorem lookup_mem {edges : List (H × AlgEdgeEst ℝ)} {dst : H} {e : AlgEdgeEst ℝ}
    (h : lookupEdge edges dst = some e) : (dst,e) ∈ edges := by
  unfold lookupEdge at h
  obtain ⟨⟨d,f⟩,hf,rfl⟩ := Option.map_eq_some_iff.mp h
  have he : d = dst := by simpa using List.find?_some hf
  subst d
  exact List.mem_of_find?_eq_some hf

private theorem sole_shorter (tp : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    {i j : H} {a b : AlgEdgeEst ℝ} (hne : i ≠ j) (hs : soleOffer R tp edges i = true)
    (ha : lookupEdge edges i = some a) (hb : lookupEdge edges j = some b) :
    tp.pairedBudget < a.minRtt / 2 ∧ a.minRtt < b.minRtt := by
  simp only [soleOffer, ha, Option.elim_some, Bool.and_eq_true, List.all_eq_true] at hs
  have h := hs.2.2 (j,b) (lookup_mem hb)
  simp only [decide_eq_false hne.symm, Bool.false_or] at h
  have hlt : tp.pairedBudget < ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * a.minRtt :=
    of_decide_eq_true hs.2.1
  exact ⟨by norm_num at hlt; linarith only [hlt], of_decide_eq_true h⟩

/-- A solitary announcement excludes every other host at the same
sender state, even with extrapolation. Previously sent messages and
receiver queues still enter the cost of the complete continuation. -/
theorem soleOffer_excludes (tp : DerivedParams ℝ) (st : AlgState H R ℝ) {i j : H}
    (hne : i ≠ j) (hs : soleOffer R tp st.edges i = true) (now : ℝ) :
    (syncInfoFor tp st j now).ready = false := by
  cases ha : lookupEdge st.edges i with
  | none => simp [soleOffer, ha] at hs
  | some a =>
    unfold syncInfoFor
    cases hb : lookupEdge st.edges j with
    | none => rfl
    | some b =>
      obtain ⟨hg, hlt⟩ := sole_shorter tp st.edges hne hs ha hb
      have hj : soleOffer R tp st.edges j = false := Bool.eq_false_iff.mpr fun h =>
        (not_lt.mpr hlt.le) (sole_shorter tp st.edges hne.symm h hb ha).2
      apply Bool.eq_false_iff.mpr
      intro h
      dsimp only at h
      simp only [Bool.and_eq_true, hj] at h
      have hr : b.minRtt ≤ 2 * min tp.syncBudget tp.pairedBudget :=
        rtt_le_of_sync_radius h.1.2
      linarith only [hr, hg, hlt, min_le_right tp.syncBudget tp.pairedBudget]

omit [DecidableEq H] in
/-- The implemented bit maximizes the two instantaneous proxy values.
For an isolated offer only tracking enters the quadratic price. -/
theorem admissionMargin_iff (hk : TightKnobsValid kn) (hm : 0 < c.missed) (sole : Bool)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ kn.maxLat) :
    x ≤ offerBudget (tightParamsOfDeployment dep la c kn) sole ↔
      0 ≤ admissionMargin (if sole then 1 else R) dep.rate kn.syncRisk x (EvalWeights.ofWeights c) := by
  let w := EvalWeights.ofWeights c
  have h (count : ℕ) :
      x ≤ admissionRadius count dep.rate kn.maxLat kn.syncRisk w ↔
        0 ≤ admissionMargin count dep.rate kn.syncRisk x w := by
    rw [tightParams_admissionRadius_iff dep count c kn hm hx, and_iff_right hu]
    change _ ↔ 0 ≤ (c.missed : ℝ) * dep.rate - max ((c.latency : ℝ) * x)
      (kn.syncRisk * staticPrice count w * (x*x))
    rw [sub_nonneg, max_le_iff, sq]
  cases sole
  · change x ≤ min (admissionRadius 1 dep.rate kn.maxLat kn.syncRisk w)
      (admissionRadius R dep.rate kn.maxLat kn.syncRisk w) ↔ 0 ≤ admissionMargin R _ _ _ _
    rw [le_min_iff, ← h R]
    refine and_iff_right_of_imp fun hp => ?_
    rw [tightParams_admissionRadius_iff dep 1 c kn hm hx]
    obtain ⟨_, hl, hq⟩ := (tightParams_admissionRadius_iff dep R c kn hm hx).mp hp
    refine ⟨hu, hl, le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hk.syncRisk_nonneg) (sq_nonneg _)) hq⟩
    change (c.tracking : ℝ) + (c.sync : ℝ) * (↑(1 - 1 : ℕ) / ↑(max 1 1 : ℕ)) ≤
      (c.tracking : ℝ) + (c.sync : ℝ) * (↑(R - 1) / ↑(max 1 R))
    norm_num
    positivity
  · exact h 1

/-- The margin used in the continuation comparison is the difference
between the rejected and accepted instantaneous costs. Switching the
actual bit has nonnegative predicted cost. -/
theorem admissionOffer_margin (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let tp := tightParamsOfDeployment dep la c kn
    let count := if soleOffer R tp st.edges dst then 1 else R
    let m := admissionMargin count dep.rate kn.syncRisk x (EvalWeights.ofWeights c)
    (a = true ↔ 0 ≤ m) ∧ (if a then m else -m) = |m| := by
  intro tp count m
  obtain ⟨_,hu,he⟩ := admissionOffer_eq _ _ _ _ ho
  have ha : a = true ↔ 0 ≤ m :=
    he.trans (admissionMargin_iff dep la c hk hm _ hx hu)
  refine ⟨ha,?_⟩
  split
  next h => exact (abs_of_nonneg (ha.mp h)).symm
  next h => exact (abs_of_neg (lt_of_not_ge (mt ha.mpr h))).symm

variable [pop : WorldPrior ℝ]

/-- The same admission controls every transmitted copy and repair
after bandwidth gating. The state used by the evaluator includes the
new deadline and send log. Neither changes the bit on those packets. -/
theorem admission_packet (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (report : ℝ)
    {dst : H} {a fresh : Bool} {x cap target : ℝ} {b first : ℕ}
    {info : AlgSyncInfo R ℝ} {code : Option (ℕ × ℕ)}
    (ho : admissionOffer tp
      (stepHost cfg tp cfg.sender st ⟨now,.handed frames report⟩).1 dst now = some (a,x))
    (hs : (dst,.audio b first cap target fresh info,code) ∈
      (stepHost cfg tp cfg.sender st ⟨now,.handed frames report⟩).2.sends) :
    info.ready = a := by
  have ha := (admissionOffer_eq _ _ _ _ ho).1
  unfold stepHost at hs
  dsimp only at hs
  have h := gateOutbound_mem' hs
  rcases List.mem_append.mp h with hm | hc
  · obtain ⟨packet,hp,he⟩ := List.mem_map.mp hm
    rw [ite_eq_left rfl] at hp
    unfold stepHanded at hp
    dsimp only at hp
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hp
    split at hd
    · cases hd
    obtain ⟨_,_,_,rfl⟩ := capturePacket hd
    simp only [Prod.mk.injEq, AlgMsg.audio.injEq] at he
    obtain ⟨rfl,⟨_,_,_,_,_,rfl⟩,_⟩ := he
    simp only [stepHost, stepHanded] at ha
    exact ha
  · cases hc

/-- The local alternative and its predicted disadvantage per exposed
speaker-second. The action depends only on the sender's local history.
If there is no eligible estimate or no packet to change, the two actions
are identical. With zero miss price the gate is a horizon check, so
a negative predicted disadvantage earns no credit in the proof. -/
def admissionAlternative (kn : TightKnobs ℝ) (r : Fin R)
    (v : List (Event H R (AlgMsg H R ℝ × CodedSend))) :
    CodedAction H (AlgMsg H R ℝ) × ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let (st,act) := runHostStep cfg tp dep.sender (v.map toAlgEvent)
  let encode := AlgAction.toCodedAction (DerivedParams.fecKPos tp) cfg.capBlock
  match v.getLast?.bind (fun e => admissionOffer tp st (dep.host r) e.reading) with
  | none => (encode act,0)
  | some (ready,x) =>
    let count := if soleOffer R tp st.edges (dep.host r) then 1 else R
    let m := admissionMargin count dep.rate kn.syncRisk x (EvalWeights.ofWeights c)
    (encode (setAdmission (dep.host r) (!ready) act), max 0 (if ready then m else -m))

variable [TimingSupport pop] [Fintype H] (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ)
  (L : ℝ≥0) (n : ℕ)

local notation "livePolicy" => live dep la c hk
local notation "viewAt" => handoverView dep la c hk b

/-- All feasible prescriptions which may change only this host's
admission at this handover. Membership in Policy still requires
measurability, the bandwidth and playback contracts and causality.
There is no splicing on a set of hidden world states. -/
def admissionOnly (τ : Policy dep la c kn) : Prop :=
  before dep la c hk b τ ∧ ∀ p, τ.val dep.sender (viewAt p) =
      (livePolicy).val dep.sender (viewAt p) ∨
    τ.val dep.sender (viewAt p) =
      (admissionAlternative dep la c kn r (viewAt p)).1

def admissionValue : ℝ≥0∞ :=
  ⨅ τ, ⨅ _ : admissionOnly dep la c hk r b τ, price dep la c L n τ.val

def admissionLoss : ℝ≥0∞ :=
  chosenValue dep la c L n hk b - admissionValue dep la c hk r b L n

def otherSenderLoss : ℝ≥0∞ :=
  admissionValue dep la c hk r b L n - value dep la c L n hk b

theorem admission_order :
    value dep la c L n hk b ≤ admissionValue dep la c hk r b L n ∧
    admissionValue dep la c hk r b L n ≤ chosenValue dep la c L n hk b := by
  constructor
  · exact le_iInf fun τ => le_iInf fun h =>
      iInf_le_of_le τ (iInf_le_of_le h.1 le_rfl)
  · refine le_iInf fun τ => le_iInf fun h => iInf_le_of_le τ (iInf_le_of_le ?_ le_rfl)
    exact ⟨h.1,fun p => Or.inl (h.2 p)⟩

/-- Only one host at a time. Summing this split independently over
speakers could double count feedback or shared-host decisions. -/
theorem senderLoss_eq_admission :
    senderLoss dep la c L n hk b =
      admissionLoss dep la c hk r b L n + otherSenderLoss dep la c hk r b L n := by
  obtain ⟨h₁,h₂⟩ := admission_order dep la c hk r b L n
  exact (tsub_add_tsub_cancel h₂ h₁).symm

/-- Even if the number of handovers grows arbitrarily fast, the sum
of the exact admission losses pays at most one normalized horizon cap.
The host selection here is fixed before observing a draw. -/
theorem admission_sum_le (pick : ℕ → Fin R) (B : ℕ) :
    (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) ≤ cap dep c L := by
  refine le_trans ?_ ((value_order dep la c L n hk B).2.2.2.trans (price_le_cap ..))
  rw [← telescope dep la c L n hk B]
  refine le_add_left (sum_le_sum fun j _ => ?_)
  rw [senderLoss_eq_admission dep la c hk (pick j)]
  exact le_add_right (le_add_right le_rfl)

/-- Let z be the posterior saving from changing the action and m the
predicted cost of that change. Only an underestimate of z can hide an
improvement. With a strictly positive margin, the one-sided error
enters quadratically. At a tie use the linear price. A nonpositive
posterior saving incurs no loss, including an ineffective switch. -/
def switchError (m z : ℝ) : ℝ :=
  let err := max 0 (z + m)
  if z ≤ 0 then 0 else if 0 < m then min err (err^2 / (4*m)) else err

omit pop in
theorem switchError_bounds {m : ℝ} (hm : 0 ≤ m) (z : ℝ) :
    max 0 z ≤ switchError m z ∧ switchError m z ≤ max 0 (z+m) := by
  have h : max 0 z ≤ max 0 (z+m) := max_le_max le_rfl (le_add_of_nonneg_right hm)
  unfold switchError
  dsimp only
  split
  next hz => exact ⟨max_le le_rfl hz,le_max_left ..⟩
  split
  next hp =>
    refine ⟨le_min h (max_le (by positivity) ?_), min_le_left ..⟩
    rw [le_div_iff₀ (by positivity : 0 < 4*m)]
    have he : z + m ≤ max 0 (z+m) := le_max_right ..
    nlinarith only [sq_nonneg (max 0 (z+m) - 2*m),mul_le_mul_of_nonneg_right he hm]
  exact ⟨h,le_rfl⟩

/-- Credit a harmful switch on the very same pair of policies before
taking the positive part. Each candidate can still choose the events
on which it changes the bit from its own local information. -/
def switchCharge (m z : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (switchError (m p) (z p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

omit [Fintype H] [DecidableEq H] pop in
private theorem signed_mean {z : UnifiedSpace H R → ℝ} (hi : Integrable z unifiedMeasure) :
    ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) =
      (∫⁻ p, ENNReal.ofReal (max 0 (z p)) ∂unifiedMeasure) -
        ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure := by
  have hp : Integrable (fun p => max 0 (z p)) unifiedMeasure :=
    (integrable_const (0 : ℝ)).sup hi
  have hn : Integrable (fun p => max 0 (-z p)) unifiedMeasure :=
    (integrable_const (0 : ℝ)).sup hi.neg
  have he : (∫ p, z p ∂unifiedMeasure) = (∫ p, max 0 (z p) ∂unifiedMeasure) -
      ∫ p, max 0 (-z p) ∂unifiedMeasure := by
    rw [← integral_sub hp hn]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      change z p = max 0 (z p) - max 0 (-z p)
      rcases le_total 0 (z p) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg])
  have hn0 : 0 ≤ ∫ p, max 0 (-z p) ∂unifiedMeasure := integral_nonneg fun p => le_max_left ..
  rw [he, ENNReal.ofReal_sub _ hn0,
    ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun _ => le_max_left ..),
    ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall fun _ => le_max_left ..)]

omit [Fintype H] [DecidableEq H] pop in
/-- At zero predicted margin the correction is exact. At positive
margins it adds no more than the original one-sided allowance. -/
theorem switchCharge_bounds (m z : UnifiedSpace H R → ℝ)
    (hm : ∀ p, 0 ≤ m p) (hi : Integrable z unifiedMeasure) :
    ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) ≤ switchCharge m z ∧
    switchCharge m z ≤ ∫⁻ p, ENNReal.ofReal (switchError (m p) (z p)) ∂unifiedMeasure := by
  rw [signed_mean hi]
  exact ⟨tsub_le_tsub (lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (switchError_bounds (hm p) (z p)).1) le_rfl, tsub_le_self⟩

omit [Fintype H] [DecidableEq H] pop in
/-- A decision that occurs only on some histories need only pay for
its confidence on those histories. Keep both signs of the posterior. -/
theorem switchCharge_le_expected (m z : UnifiedSpace H R → ℝ)
    (hm : ∀ p, 0 ≤ m p) (hi : Integrable z unifiedMeasure)
    {budget : UnifiedSpace H R → ℝ} (hb : ∀ p, 0 ≤ budget p) (h : ∀ p, m p ≤ budget p) :
    switchCharge m z ≤ ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) +
      ∫⁻ p, ENNReal.ofReal (budget p) ∂unifiedMeasure := by
  rw [signed_mean hi, switchCharge, tsub_le_iff_right, add_right_comm]
  refine le_trans ?_ (add_le_add (tsub_le_iff_right.mp le_rfl) le_rfl)
  have hpos : AEMeasurable (fun p => ENNReal.ofReal (max 0 (z p))) unifiedMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((integrable_const (0 : ℝ)).sup hi).aemeasurable
  rw [← lintegral_add_left' hpos]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_add (le_max_left ..) (hb p)]
  exact ENNReal.ofReal_le_ofReal ((switchError_bounds (hm p) (z p)).2.trans
    (max_le (add_nonneg (le_max_left ..) (hb p)) (add_le_add (le_max_right ..) (h p))))

omit [Fintype H] [DecidableEq H] pop in
theorem switchCharge_le (m z : UnifiedSpace H R → ℝ)
    (hm : ∀ p, 0 ≤ m p) (hi : Integrable z unifiedMeasure)
    {budget : ℝ} (hb : 0 ≤ budget) (h : ∀ p, m p ≤ budget) :
    switchCharge m z ≤ ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) + ENNReal.ofReal budget := by
  simpa only [lintegral_const, measure_univ, mul_one] using
    switchCharge_le_expected m z hm hi (budget := fun _ => budget) (fun _ => hb) h

omit [Fintype H] [DecidableEq H] pop in
theorem switchCharge_zero (z : UnifiedSpace H R → ℝ) (hi : Integrable z unifiedMeasure) :
    switchCharge (fun _ => 0) z = ENNReal.ofReal (∫ p, z p ∂unifiedMeasure) := by
  rw [signed_mean hi]
  have hz (x : ℝ) : switchError 0 x = max 0 x := by
    obtain ⟨h₁,h₂⟩ := switchError_bounds (le_refl 0) x
    exact le_antisymm (by simpa only [add_zero] using h₂) h₁
  simp only [switchCharge,hz]

/-- Full-history and bounded-state posteriors have the same mean.
Use either to price a fixed pair of complete continuations. -/
theorem price_sub_le_switchError (π τ : Policy dep la c kn)
    (m : UnifiedSpace H R → ℝ) (hm : ∀ p, 0 ≤ m p) :
    price dep la c L n π.val - price dep la c L n τ.val ≤
      min (switchCharge m (bayes dep la c L n hk b π τ).readout)
        (switchCharge m (stateBayes dep la c L n hk b π τ).readout) := by
  rw [price_sub]
  refine le_min ?_ ?_
  · rw [← integral_condExp (information_le dep la c hk b)]
    exact (switchCharge_bounds m _ hm
      ((bayes dep la c L n hk b π τ).square.integrable (by norm_num))).1
  · rw [← integral_condExp ((memory_le dep la c hk b).trans (information_le dep la c hk b))]
    exact (switchCharge_bounds m _ hm
      ((stateBayes dep la c L n hk b π τ).square.integrable (by norm_num))).1

/-- Exposure converts a per-speaker-second price into a contribution
to the horizon average. Limit forecast confidence to the missed-output
price over that exposure. This only limits the approximation in the proof.
The decision and the six realized costs retain their original prices. -/
def admissionPrediction (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : ℝ :=
  if τ.val dep.sender (viewAt p) = (livePolicy).val dep.sender (viewAt p) then 0
  else exposure * min (admissionAlternative dep la c kn r (viewAt p)).2 (c.missed * dep.rate)

theorem admissionPrediction_nonneg (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : 0 ≤ admissionPrediction dep la c hk r b exposure τ p := by
  unfold admissionPrediction
  split
  · exact le_rfl
  refine mul_nonneg exposure.coe_nonneg (le_min ?_
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))
  unfold admissionAlternative
  dsimp only
  split
  · exact le_rfl
  exact le_max_left ..

theorem admissionPrediction_le (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : admissionPrediction dep la c hk r b exposure τ p ≤
      exposure * ((c.missed : ℝ) * dep.rate) := by
  unfold admissionPrediction
  split
  · exact mul_nonneg exposure.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  exact mul_le_mul_of_nonneg_left (min_le_right ..) exposure.coe_nonneg

/-- Optimize over whole policies in the same order as senderCharge.
A replay with the ordinary future policy is one sample of a fixed
comparison. It cannot replace either optimization. -/
def admissionCharge (exposure : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : admissionOnly dep la c hk r b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (livePolicy) π,
      let m := admissionPrediction dep la c hk r b exposure τ
      min (switchCharge m (bayes dep la c L n hk b π τ).readout)
        (switchCharge m (stateBayes dep la c L n hk b π τ).readout)

theorem admissionLoss_le_charge (exposure : ℝ≥0) :
    admissionLoss dep la c hk r b L n ≤ admissionCharge dep la c hk r b L n exposure := by
  unfold admissionLoss admissionValue admissionCharge
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
  have hc : chosenValue dep la c L n hk b ≤ price dep la c L n π.val :=
    iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
  exact (tsub_le_tsub hc le_rfl).trans (price_sub_le_switchError dep la c hk b L n π τ _
    (admissionPrediction_nonneg dep la c hk r b exposure τ))

/-- For an arbitrary pair, even a wrong confidence forecast introduces
at most one missed-stream charge times the forecast exposure. The
advantage itself may include much larger synchronization costs. -/
theorem admissionCharge_le (exposure : ℝ≥0) :
    admissionCharge dep la c hk r b L n exposure ≤
      admissionLoss dep la c hk r b L n + exposure * c.missed * ENNReal.ofReal dep.rate := by
  let extra := (exposure : ℝ≥0∞) * c.missed * ENNReal.ofReal dep.rate
  unfold admissionLoss admissionValue
  simp only [ENNReal.sub_iInf]
  refine iSup_le fun τ => iSup_le fun ha => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  refine le_trans (b := chosenValue dep la c L n hk b - price dep la c L n τ.val + extra) ?_
    (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  unfold chosenValue actionValue
  simp_rw [← iInf_sub_finite _ ht, ENNReal.iInf_add]
  refine le_iInf fun π => le_iInf fun hπ => iInf_le_of_le π (iInf_le_of_le hπ
    ((min_le_left ..).trans ?_))
  let z := bayes dep la c L n hk b π τ
  have hz : (∫ p, z.readout p ∂unifiedMeasure) =
      ∫ p, difference dep la c L n π τ p ∂unifiedMeasure :=
    integral_condExp (information_le dep la c hk b)
  have h := switchCharge_le _ z.readout (admissionPrediction_nonneg dep la c hk r b exposure τ)
    (z.square.integrable (by norm_num))
    (mul_nonneg exposure.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))
    (admissionPrediction_le dep la c hk r b exposure τ)
  rw [hz, ← price_sub dep la c L n π τ, ENNReal.ofReal_mul exposure.coe_nonneg,
    ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, ← mul_assoc] at h
  exact h

/-- Pricing with zero predicted exposure adds no relaxation, even
when a posterior has both signs and neither infimum is attained.
This identity still requires evaluating the posterior continuations. -/
theorem admissionCharge_zero :
    admissionCharge dep la c hk r b L n 0 = admissionLoss dep la c hk r b L n := by
  have hz (π τ : Policy dep la c kn) :
      let m := admissionPrediction dep la c hk r b 0 τ
      min (switchCharge m (bayes dep la c L n hk b π τ).readout)
        (switchCharge m (stateBayes dep la c L n hk b π τ).readout) =
        price dep la c L n π.val - price dep la c L n τ.val := by
    intro m
    refine le_antisymm ((min_le_left ..).trans ?_) (price_sub_le_switchError dep la c hk b L n π τ m
      (admissionPrediction_nonneg dep la c hk r b 0 τ))
    have he : m = fun _ => 0 := by funext p; simp [m,admissionPrediction]
    rw [he, switchCharge_zero _ ((bayes dep la c L n hk b π τ).square.integrable (by norm_num)),
      price_sub]
    exact (congrArg ENNReal.ofReal (integral_condExp (information_le dep la c hk b))).le
  unfold admissionCharge admissionLoss admissionValue
  simp only [ENNReal.sub_iInf]
  refine iSup_congr fun τ => iSup_congr fun _ => ?_
  have ht : price dep la c L n τ.val ≠ ⊤ :=
    ne_top_of_le_ne_top (cap_ne_top dep c L) (price_le_cap ..)
  simp_rw [hz, iInf_sub_finite _ ht]
  rfl

/-- Cap the whole sum, not each estimation error in isolation. -/
def admissionBudget (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) : ℝ≥0∞ :=
  min (cap dep c L) (∑ j ∈ range B, admissionCharge dep la c hk (pick j) j L n (exposure j))

theorem admission_sum_le_budget (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) :
    (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) ≤
      admissionBudget dep la c hk L n pick B exposure :=
  le_min (admission_sum_le dep la c hk L n pick B)
    (sum_le_sum fun j _ => admissionLoss_le_charge dep la c hk (pick j) j L n (exposure j))

/-- The price of estimating all handovers grows with the *total*
normalized exposure. The inequality holds uniformly in the clipping
level and horizon, without a term proportional to the handover count. -/
theorem admissionBudget_le (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) :
    admissionBudget dep la c hk L n pick B exposure ≤
      (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) +
        (∑ j ∈ range B, (exposure j : ℝ≥0∞)) * c.missed * ENNReal.ofReal dep.rate := by
  refine (min_le_right ..).trans ?_
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun j _ => admissionCharge_le dep la c hk (pick j) j L n (exposure j)

/-- No accumulation of positive parts at zero exposure. -/
theorem admissionBudget_zero (pick : ℕ → Fin R) (B : ℕ) :
    admissionBudget dep la c hk L n pick B (fun _ => 0) =
      ∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n := by
  simp only [admissionBudget, admissionCharge_zero,
    min_eq_right (admission_sum_le dep la c hk L n pick B)]

/-- Price the sender's admission separately and leave the other
prescriptions to the existing receiver decomposition. -/
def admissionResidual (pick : ℕ → Fin R) (exposure : ℕ → ℝ≥0) : ℝ≥0∞ :=
  let B := handoversThrough (AlgConfig.ofDeployment dep) n
  admissionBudget dep la c hk L n pick B exposure +
    (initialLoss dep la c L n hk +
      ∑ j ∈ range B, (otherSenderLoss dep la c hk (pick j) j L n +
        residualBetween dep la c L n hk j))

theorem residual_le_admission (pick : ℕ → Fin R) (exposure : ℕ → ℝ≥0) :
    residualDecisions dep la c L n hk ≤ admissionResidual dep la c hk L n pick exposure := by
  unfold residualDecisions admissionResidual
  dsimp only
  simp_rw [fun j => senderLoss_eq_admission dep la c hk (pick j) j L n,
    add_assoc (admissionLoss ..)]
  rw [sum_add_distrib, add_left_comm]
  exact add_le_add (admission_sum_le_budget dep la c hk L n pick _ exposure) le_rfl

/-- Uniform cost of the admission approximation inside the receiver
decomposition. The other decisions and all past and future playback
retain their original prices. -/
theorem admissionResidual_le (pick : ℕ → Fin R) (exposure : ℕ → ℝ≥0) :
    let B := handoversThrough (AlgConfig.ofDeployment dep) n
    admissionResidual dep la c hk L n pick exposure ≤ residualDecisions dep la c L n hk +
      (∑ j ∈ range B, (exposure j : ℝ≥0∞)) * c.missed * ENNReal.ofReal dep.rate := by
  unfold residualDecisions admissionResidual
  dsimp only
  simp_rw [fun j => senderLoss_eq_admission dep la c hk (pick j) j L n,
    add_assoc (admissionLoss ..)]
  conv_rhs => rw [sum_add_distrib, add_left_comm, add_right_comm]
  exact add_le_add (admissionBudget_le dep la c hk L n pick _ exposure) le_rfl

/-- All six prices accrue on complete networked continuations. The
receiver's missed samples, breaks and smooth roughness enter once.
Use the cheaper transfer from sender reports or receiver commands.
The remaining optimizations and posterior errors still need bounds. -/
theorem excess_le_admission {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (exposure : ℝ≥0 → ℕ → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j =>
      admissionResidual dep la c hk l j (pick j) (exposure l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        commandServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (commandServiceRate_eq dep la c hk).ge)))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le_admission dep la c hk l j (pick j) (exposure l j))

/-- Keep the cheaper full-prior comparison for the same actions.
The first prices the interruption forecast posted before the request.
The second preserves the order of the requested source windows and
charges disagreements with their grid deadlines. Neither changes the
information available to the controller. -/
theorem excess_le_issued {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (exposure : ℝ≥0 → ℕ → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j =>
      admissionResidual dep la c hk l j (pick j) (exposure l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        min (forecastServiceRate dep la c hk) (deadlineRate dep la c hk))) atTop := by
  exact (excess_le_admission dep la c hk hτ pick exposure).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add le_rfl
      ((commandServiceRate_eq dep la c hk).le.trans
        (le_min (serviceExcessRate_le_forecast dep la c hk)
          (deadlineRate_bounds dep la c hk).1)))))

end Unisono.Solutions.Tight.Bellman
