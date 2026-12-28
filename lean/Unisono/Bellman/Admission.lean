-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Receiver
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
      (a = true ↔ x ≤ tp.syncBudget) := by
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
    have heq : (AlgScalar.le (edgeRadius tp e now) tp.syncBudget, edgeRadius tp e now) = (a,x) :=
      Option.some.inj h
    cases heq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hh
    refine ⟨?_,of_decide_eq_true hh.2, decide_eq_true_iff⟩
    unfold syncInfoFor
    rw [he]
    dsimp only
    rw [show AlgScalar.le (sSub now e.refTime) tp.fenceAge = true from hh.1.2,
      hh.1.1, Bool.not_false, Bool.and_true, Bool.true_and]

omit [DecidableEq H] in
/-- On the feasible interval, the sign of the instantaneous margin is
exactly the gate in the real-valued implementation. With a free miss
the implementation uses the horizon alone. -/
theorem admissionMargin_iff (hm : 0 < c.missed) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ kn.maxLat) :
    x ≤ (tightParamsOfDeployment dep la c kn).syncBudget ↔
      0 ≤ admissionMargin R dep.rate kn.syncRisk x (EvalWeights.ofWeights c) := by
  rw [tightParams_syncBudget_iff dep la c kn hm hx, and_iff_right hu]
  change _ ↔ 0 ≤ (c.missed : ℝ) * dep.rate - max ((c.latency : ℝ) * x)
    (kn.syncRisk * staticPrice R (EvalWeights.ofWeights c) * (x*x))
  rw [sub_nonneg, max_le_iff, sq]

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
    let m := admissionMargin R dep.rate kn.syncRisk x (EvalWeights.ofWeights c)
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

/-- Upper bound on the normalized price of any paired continuation.
The comparison is made before taking a positive part. The integrand
may use a nonnegative predicted disadvantage computed by the sender.
No assumption on the accuracy of this prediction is needed. -/
theorem price_sub_le_switchError (π τ : Policy dep la c kn)
    (m : UnifiedSpace H R → ℝ) (hm : ∀ p, 0 ≤ m p) :
    price dep la c L n π.val - price dep la c L n τ.val ≤
      ∫⁻ p, ENNReal.ofReal (switchError (m p)
        ((bayes dep la c L n hk b π τ).readout p)) ∂unifiedMeasure := by
  let z := bayes dep la c L n hk b π τ
  have hi := z.square.integrable (by norm_num)
  have he : (∫ p, z.readout p ∂unifiedMeasure) =
      ∫ p, difference dep la c L n π τ p ∂unifiedMeasure :=
    integral_condExp (information_le dep la c hk b)
  have hp : Integrable (fun p => max 0 (z.readout p)) unifiedMeasure :=
    (integrable_const (0 : ℝ)).sup hi
  rw [price_sub,← he]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hp (fun p => le_max_right ..))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun p => le_max_left ..)]
  exact lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (switchError_bounds (hm p) (z.readout p)).1

/-- Exposure converts a per-speaker-second price into a contribution
to the horizon average. It is a forecast, not a claim about actual
coverage. If the sender keeps the bit, charge no predicted change.
All differences between the continuations remain in the posterior. -/
def admissionPrediction (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : ℝ :=
  if τ.val dep.sender (viewAt p) = (livePolicy).val dep.sender (viewAt p) then 0
  else exposure * (admissionAlternative dep la c kn r (viewAt p)).2

theorem admissionPrediction_nonneg (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : 0 ≤ admissionPrediction dep la c hk r b exposure τ p := by
  unfold admissionPrediction
  split
  · exact le_rfl
  refine mul_nonneg exposure.coe_nonneg ?_
  unfold admissionAlternative
  dsimp only
  split
  · exact le_rfl
  exact le_max_left ..

/-- Optimize over whole policies in the same order as senderCharge.
A replay with the ordinary future policy is one sample of a fixed
comparison. It cannot replace either optimization. -/
def admissionCharge (exposure : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : admissionOnly dep la c hk r b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (livePolicy) π,
      ∫⁻ p, ENNReal.ofReal (switchError
        (admissionPrediction dep la c hk r b exposure τ p)
        ((bayes dep la c L n hk b π τ).readout p)) ∂unifiedMeasure

theorem admissionLoss_le_charge (exposure : ℝ≥0) :
    admissionLoss dep la c hk r b L n ≤ admissionCharge dep la c hk r b L n exposure := by
  unfold admissionLoss admissionValue admissionCharge
  simp only [ENNReal.sub_iInf]
  refine iSup_mono fun τ => iSup_mono fun _ => le_iInf fun π => le_iInf fun hπ => ?_
  have hc : chosenValue dep la c L n hk b ≤ price dep la c L n π.val :=
    iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
  exact (tsub_le_tsub hc le_rfl).trans (price_sub_le_switchError dep la c hk b L n π τ _
    (admissionPrediction_nonneg dep la c hk r b exposure τ))

/-- Cap the whole sum, not each estimation error in isolation. -/
def admissionBudget (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) : ℝ≥0∞ :=
  min (cap dep c L) (∑ j ∈ range B, admissionCharge dep la c hk (pick j) j L n (exposure j))

theorem admission_sum_le_budget (pick : ℕ → Fin R) (B : ℕ) (exposure : ℕ → ℝ≥0) :
    (∑ j ∈ range B, admissionLoss dep la c hk (pick j) j L n) ≤
      admissionBudget dep la c hk L n pick B exposure :=
  le_min (admission_sum_le dep la c hk L n pick B)
    (sum_le_sum fun j _ => admissionLoss_le_charge dep la c hk (pick j) j L n (exposure j))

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

/-- All six prices accrue on complete networked continuations. The
receiver's missed samples, breaks and smooth roughness enter once.
The delivery allowance uses the requested window and run boundaries.
The remaining optimizations and posterior errors still need bounds. -/
theorem excess_le_admission {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (exposure : ℝ≥0 → ℕ → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j =>
      admissionResidual dep la c hk l j (pick j) (exposure l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        deliveryServiceRate dep la c hk true)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (serviceExcessRate_delivery dep la c hk).2)))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le_admission dep la c hk l j (pick j) (exposure l j))

/-- Use the prices issued before the output requests in the same
unconditional comparison. Forecast drift and partial blocks are charged
jointly with coverage before taking the long-run limit. -/
theorem excess_le_issued {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (exposure : ℝ≥0 → ℕ → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j =>
      admissionResidual dep la c hk l j (pick j) (exposure l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        forecastServiceRate dep la c hk)) atTop := by
  refine (excess_le_receiver dep la c hk hτ).trans (liminf_le_liminf
    (Eventually.of_forall fun l => add_le_add ?_
      (add_le_add le_rfl (serviceExcessRate_le_forecast dep la c hk))))
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    residual_le_admission dep la c hk l j (pick j) (exposure l j))

end Unisono.Solutions.Tight.Bellman
