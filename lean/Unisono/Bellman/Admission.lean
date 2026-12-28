-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Receiver
public import Unisono.Bellman.Commands
import Unisono.Solutions.Adaptive.UnifiedTightSyncInv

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
      (a = true ↔ x ≤ offerBudget tp (soleOffer R tp st.edges dst)) ∧
      ∃ e, lookupEdge st.edges dst = some e ∧ x = edgeRadius tp e now := by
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
    refine ⟨?_,of_decide_eq_true hh.2, decide_eq_true_iff, e, rfl, rfl⟩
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
Solitary offers use the midpoint of the possible overlap prices. -/
theorem admissionMargin_iff (hk : TightKnobsValid kn) (hm : 0 < c.missed) (sole : Bool)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ kn.maxLat) :
    x ≤ offerBudget (tightParamsOfDeployment dep la c kn) sole ↔
      0 ≤ admissionMargin R sole dep.rate kn.syncRisk x (EvalWeights.ofWeights c) := by
  let w := EvalWeights.ofWeights c
  have h (single : Bool) :
      x ≤ admissionRadius R single dep.rate kn.maxLat kn.syncRisk w ↔
        0 ≤ admissionMargin R single dep.rate kn.syncRisk x w := by
    rw [tightParams_admissionRadius_iff dep single c hk hm hx, and_iff_right hu]
    exact sub_nonneg.symm
  cases sole
  · change x ≤ min (admissionRadius R true dep.rate kn.maxLat kn.syncRisk w)
      (admissionRadius R false dep.rate kn.maxLat kn.syncRisk w) ↔ _
    rw [le_min_iff, ← h false]
    refine and_iff_right_of_imp fun hp => ?_
    rw [tightParams_admissionRadius_iff dep true c hk hm hx]
    have hq := ((tightParams_admissionRadius_iff dep false c hk hm hx).mp hp).2
    exact ⟨hu, le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (admissionPrice_sole_le R c) hk.syncRisk_nonneg) hx)) hx) hq⟩
  · exact h true

/-- The margin used in the continuation comparison is the difference
between the rejected and accepted instantaneous costs. Switching the
actual bit has nonnegative predicted cost. -/
theorem admissionOffer_margin (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let tp := tightParamsOfDeployment dep la c kn
    let sole := soleOffer R tp st.edges dst
    let m := admissionMargin R sole dep.rate kn.syncRisk x (EvalWeights.ofWeights c)
    (a = true ↔ 0 ≤ m) ∧ (if a then m else -m) = |m| := by
  intro tp sole m
  obtain ⟨_,hu,he,_⟩ := admissionOffer_eq _ _ _ _ ho
  have ha : a = true ↔ 0 ≤ m :=
    he.trans (admissionMargin_iff dep la c hk hm _ hx hu)
  refine ⟨ha,?_⟩
  split
  next h => exact (abs_of_nonneg (ha.mp h)).symm
  next h => exact (abs_of_neg (lt_of_not_ge (mt ha.mpr h))).symm

/-- Half the range of the timing proxy. The paired test fixes the
all-peer price. Only a solitary offer uses the interval between
no peers and all peers. This is uncertainty in the proxy, not a
probability of peer activity. -/
def overlapWidth (R : ℕ) (sole : Bool) (risk x : ℝ) (w : EvalWeights ℝ) : ℝ :=
  if sole then risk * (staticPrice R w - w.tracking) * x^2 / 2 else 0

/-- Endpoint algebra for both possible decisions. The signed upper
limit can be negative when every price favors the chosen action. -/
theorem admissionSwitchUpper_eq (count : ℕ) (sole ready : Bool) (rate risk x : ℝ)
    (w : EvalWeights ℝ) :
    let m := admissionMargin count sole rate risk x w
    admissionSwitchUpper count sole ready rate risk x w =
      overlapWidth count sole risk x w - (if ready then m else -m) := by
  have h₁ : staticPrice 1 w = w.tracking := by
    change w.tracking + w.sync * (↑(1 - 1 : ℕ) / ↑(max 1 1 : ℕ)) = _
    norm_num
  have h₀ (j : ℕ) : admissionMargin j false rate risk x w =
      w.missed * rate - x * (w.latency + risk * staticPrice j w * x) := rfl
  have hs : admissionMargin count true rate risk x w =
      w.missed * rate - x * (w.latency + risk * ((w.tracking + staticPrice count w)/(1+1)) * x) := rfl
  have hn (a : ℝ) : sNeg a = -a := rfl
  cases sole <;> cases ready <;>
    simp only [admissionSwitchUpper, overlapWidth, Bool.false_eq_true, ↓reduceIte, h₀, hs, h₁, hn] <;>
    ring

/-- Minimum worst regret among the two pure actions, for the actual
offer. It vanishes whenever every allowed price selects the same bit.
Positive regret and the error outside this interval enter the
continuation separately in `admissionPrediction_error`. -/
theorem admissionOffer_regret (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let tp := tightParamsOfDeployment dep la c kn
    let sole := soleOffer R tp st.edges dst
    let w := EvalWeights.ofWeights c
    let loss := fun bit => max 0 (admissionSwitchUpper R sole bit dep.rate kn.syncRisk x w)
    let m := admissionMargin R sole dep.rate kn.syncRisk x w
    loss a = max 0 (overlapWidth R sole kn.syncRisk x w - |m|) ∧
      ∀ bit, loss a ≤ loss bit := by
  intro tp sole w loss m
  have he : (if a then m else -m) = |m| := (admissionOffer_margin dep la c hk hm st dst now ho hx).2
  have eq : loss a = max 0 (overlapWidth R sole kn.syncRisk x w - |m|) := by
    unfold loss
    rw [admissionSwitchUpper_eq, he]
  refine ⟨eq,fun bit => ?_⟩
  rw [eq]
  unfold loss
  rw [admissionSwitchUpper_eq]
  exact max_le_max le_rfl (sub_le_sub_left
    (by cases bit; exact neg_le_abs m; exact le_abs_self m) _)

omit [DecidableEq H] in
private theorem pairedMargin_anti (hk : TightKnobsValid kn) (count : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    admissionMargin count false dep.rate kn.syncRisk y (EvalWeights.ofWeights c) ≤
      admissionMargin count false dep.rate kn.syncRisk x (EvalWeights.ofWeights c) := by
  have hq := mul_nonneg hk.syncRisk_nonneg (staticPrice_nonneg count c)
  exact sub_le_sub_left (mul_le_mul hxy
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hq))
    (add_nonneg c.latency.coe_nonneg (mul_nonneg hq hx)) (hx.trans hxy)) _

/-- The worst possible local regret occurs at the outer cutoff, even
for rejected offers whose radius is larger than this cutoff. -/
def admissionPeak (kn : TightKnobs ℝ) : ℝ :=
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  max 0 (admissionSwitchUpper R true true dep.rate kn.syncRisk t (EvalWeights.ofWeights c))

omit [DecidableEq H] in
theorem admissionPeak_le (hk : TightKnobsValid kn) (hm : 0 < c.missed) :
    admissionPeak dep la c kn ≤ (c.missed : ℝ) * dep.rate := by
  let t := (tightParamsOfDeployment dep la c kn).syncBudget
  let w := EvalWeights.ofWeights c
  have ht : 0 ≤ t := (tightParams_syncBudget_pos dep la c hk).le
  have hu : t ≤ kn.maxLat := ((tightParams_syncBudget_iff dep la c hk hm ht).mp le_rfl).1
  have hz := (admissionMargin_iff dep la c hk hm true ht hu).mp le_rfl
  refine max_le (mul_nonneg hm.le dep.rate_pos.le) ?_
  refine le_trans (b := admissionSwitchUpper R true false dep.rate kn.syncRisk t w) ?_ ?_
  · rw [admissionSwitchUpper_eq, admissionSwitchUpper_eq]
    exact sub_le_sub_left (neg_le_self hz) _
  · change w.missed * dep.rate - t * (w.latency + kn.syncRisk * staticPrice 1 w * t) ≤
      w.missed * dep.rate
    exact sub_le_self _ (mul_nonneg ht (add_nonneg c.latency.coe_nonneg
      (mul_nonneg (mul_nonneg hk.syncRisk_nonneg (staticPrice_nonneg 1 c)) ht)))

omit [DecidableEq H] in
private theorem declined_le_peak (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ kn.maxLat)
    (h : admissionMargin R true dep.rate kn.syncRisk x (EvalWeights.ofWeights c) < 0) :
    admissionMargin 1 false dep.rate kn.syncRisk x (EvalWeights.ofWeights c) ≤
      admissionPeak dep la c kn := by
  let w := EvalWeights.ofWeights c
  let m := fun z => admissionMargin R true dep.rate kn.syncRisk z w
  have hc : Continuous m := by
    change Continuous fun z => w.missed * dep.rate -
      z * (w.latency + kn.syncRisk * admissionPrice R true w * z)
    fun_prop
  have h₀ : 0 ≤ m 0 := by
    change 0 ≤ w.missed * dep.rate - 0 * _
    rw [zero_mul, sub_zero]
    exact mul_nonneg hm.le dep.rate_pos.le
  obtain ⟨y, ⟨hy, hyx⟩, he⟩ :=
    intermediate_value_Icc' hx hc.continuousOn (show (0:ℝ) ∈ Set.Icc (m x) (m 0) from ⟨h.le,h₀⟩)
  have ht : y ≤ (tightParamsOfDeployment dep la c kn).syncBudget :=
    (admissionMargin_iff dep la c hk hm true hy (hyx.trans hu)).mpr he.ge
  have htie : admissionSwitchUpper R true false dep.rate kn.syncRisk y w =
      admissionSwitchUpper R true true dep.rate kn.syncRisk y w := by
    rw [admissionSwitchUpper_eq, admissionSwitchUpper_eq]
    change _ - (-m y) = _ - m y
    rw [he,neg_zero]
  have hp := neg_le_neg (pairedMargin_anti dep c hk R hy ht)
  exact (pairedMargin_anti dep c hk 1 hy hyx).trans (htie.le.trans (hp.trans (le_max_right ..)))

theorem admissionOffer_le_peak (hk : TightKnobsValid kn) (hm : 0 < c.missed)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : Bool} {x : ℝ}
    (ho : admissionOffer (tightParamsOfDeployment dep la c kn) st dst now = some (a,x))
    (hx : 0 ≤ x) :
    let tp := tightParamsOfDeployment dep la c kn
    let sole := soleOffer R tp st.edges dst
    admissionSwitchUpper R sole a dep.rate kn.syncRisk x (EvalWeights.ofWeights c) ≤
      admissionPeak dep la c kn := by
  intro tp sole
  obtain ⟨_,hu,hbit,_⟩ := admissionOffer_eq _ _ _ _ ho
  have hopt := (admissionOffer_regret dep la c hk hm st dst now ho hx).1
  by_cases hs : sole = true
  · rw [hs]
    change a = true ↔ x ≤ offerBudget tp sole at hbit
    rw [hs] at hbit
    cases a
    · apply declined_le_peak dep la c hk hm hx hu
      exact lt_of_not_ge (mt (admissionMargin_iff dep la c hk hm true hx hu).mpr
        (mt hbit.mpr Bool.false_ne_true))
    · exact (neg_le_neg (pairedMargin_anti dep c hk R hx (hbit.mp rfl))).trans (le_max_right ..)
  · refine (le_max_right (0:ℝ) _).trans (hopt.le.trans (le_trans ?_ (le_max_left ..)))
    exact max_le le_rfl (sub_nonpos.mpr (by
      change overlapWidth R sole _ _ _ ≤ _
      rw [overlapWidth,ite_eq_right hs]
      exact abs_nonneg _))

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

/-- The local alternative and the largest signed gain from switching
in the proxy, per exposed speaker-second. The action depends only on the sender's local history.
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
    let sole := soleOffer R tp st.edges (dep.host r)
    let gain := admissionSwitchUpper R sole ready dep.rate kn.syncRisk x (EvalWeights.ofWeights c)
    (encode (setAdmission (dep.host r) (!ready) act), gain)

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
  else exposure * min (max 0 (-(admissionAlternative dep la c kn r (viewAt p)).2)) (c.missed * dep.rate)

theorem admissionPrediction_nonneg (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : 0 ≤ admissionPrediction dep la c hk r b exposure τ p := by
  unfold admissionPrediction
  split
  · exact le_rfl
  exact mul_nonneg exposure.coe_nonneg (le_min (le_max_left ..)
    (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le))

theorem admissionPrediction_le (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : admissionPrediction dep la c hk r b exposure τ p ≤
      exposure * ((c.missed : ℝ) * dep.rate) := by
  unfold admissionPrediction
  split
  · exact mul_nonneg exposure.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
  exact mul_le_mul_of_nonneg_left (min_le_right ..) exposure.coe_nonneg

/-- The largest signed gain from changing this particular decision
inside the local timing model. No exposure if the actions coincide. -/
def admissionProxyGain (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) : ℝ :=
  if τ.val dep.sender (viewAt p) = (livePolicy).val dep.sender (viewAt p) then 0
  else exposure * (admissionAlternative dep la c kn r (viewAt p)).2

/-- The sender history is taken just after the handover. The edge
invariant at this state supplies the nonnegative radius, even on
branches which do not transmit a ready clock. -/
private theorem liveAlternative_le_peak (hm : 0 < c.missed) (p : UnifiedSpace H R) :
    (admissionAlternative dep la c kn r (viewAt p)).2 ≤ admissionPeak dep la c kn := by
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let st := (runHostStep cfg tp dep.sender ((viewAt p).map toAlgEvent)).1
  unfold admissionAlternative
  dsimp only
  split
  · exact le_max_left ..
  next a x ho =>
    obtain ⟨ev,_,he⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨e,hl,hr⟩ := (admissionOffer_eq tp st (dep.host r) ev.reading he).2.2.2
    have hinv := tightSyncInv_run dep la c hk p la (handoverStep dep la c hk p b + 1)
    have hn : 0 ≤ e.minRtt := (hinv.edges_good _ e hl).1.2.1
    apply admissionOffer_le_peak dep la c hk hm st (dep.host r) ev.reading he
    rw [hr]
    exact add_nonneg (mul_nonneg (by
      change 0 ≤ ((1:ℤ):ℝ) / ((2:ℕ):ℝ)
      norm_num) hn) (abs_nonneg _)

/-- Same cutoff for every handover and every competing continuation.
No assumptions on mute rates, clocks, delivery or overlap are needed. -/
theorem admissionProxyGain_le (hm : 0 < c.missed) (exposure : ℝ≥0)
    (τ : Policy dep la c kn) (p : UnifiedSpace H R) :
    max 0 (admissionProxyGain dep la c hk r b exposure τ p) ≤
      exposure * admissionPeak dep la c kn := by
  have h : 0 ≤ (exposure : ℝ) * admissionPeak dep la c kn :=
    mul_nonneg exposure.coe_nonneg (le_max_left ..)
  refine max_le h ?_
  unfold admissionProxyGain
  split
  · exact h
  exact mul_le_mul_of_nonneg_left (liveAlternative_le_peak dep la c hk r b hm p) exposure.coe_nonneg

/-- Only a disadvantage common to both endpoints earns credit. -/
private theorem prediction_common (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) :
    admissionPrediction dep la c hk r b exposure τ p ≤
      max 0 (-admissionProxyGain dep la c hk r b exposure τ p) := by
  unfold admissionPrediction admissionProxyGain
  split
  · exact le_max_left ..
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_left ..) exposure.coe_nonneg) ?_
  rw [mul_max_of_nonneg _ _ exposure.coe_nonneg, mul_zero, mul_neg]

/-- An ineffective or harmful switch requires no positive allowance.
For a helpful switch, retain the part beyond the upper endpoint. -/
def outsideGain (g z : ℝ) : ℝ := if z ≤ 0 then 0 else max 0 (z - g)

/-- At each posterior, charge the proxy's worst regret and then
only savings beyond its upper endpoint. The posterior z may include
all subsequent actions, unobserved peers, breaks and restarts. -/
theorem admissionPrediction_error (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (p : UnifiedSpace H R) (z : ℝ) :
    let g := admissionProxyGain dep la c hk r b exposure τ p
    switchError (admissionPrediction dep la c hk r b exposure τ p) z ≤
      max 0 g + outsideGain g z := by
  intro g
  unfold outsideGain
  split
  next hz =>
    rw [switchError]
    dsimp only
    rw [ite_eq_left hz, add_zero]
    exact le_max_left ..
  have hm := prediction_common dep la c hk r b exposure τ p
  refine (switchError_bounds (admissionPrediction_nonneg dep la c hk r b exposure τ p) z).2.trans
    (max_le (add_nonneg (le_max_left ..) (le_max_left ..)) ?_)
  have hh : max 0 (-g) ≤ max 0 g - g :=
    max_le (sub_nonneg.mpr (le_max_right ..)) (by linarith only [le_max_left (0:ℝ) g])
  linarith only [hm.trans hh,le_max_right (0:ℝ) (z - g)]

/-- Use the same full-prior integral as the admission term of the
Bellman comparison. Keep the credit for switches that are harmful
under the posterior, even when the two proxy prices disagree. -/
theorem admissionSwitch_le (exposure : ℝ≥0) (τ : Policy dep la c kn)
    (z : UnifiedSpace H R → ℝ) :
    let g := admissionProxyGain dep la c hk r b exposure τ
    switchCharge (admissionPrediction dep la c hk r b exposure τ) z ≤
      (∫⁻ p, ENNReal.ofReal (max 0 (g p) + outsideGain (g p) (z p)) ∂unifiedMeasure) -
        ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure := by
  exact tsub_le_tsub (lintegral_mono fun p =>
    ENNReal.ofReal_le_ofReal (admissionPrediction_error dep la c hk r b exposure τ p (z p))) le_rfl

/-- The estimation error left after allowing for every overlap price.
As in `switchCharge`, harmful switches offset gains before optimizing. -/
def outsideCharge (exposure : ℝ≥0) (τ : Policy dep la c kn) (z : UnifiedSpace H R → ℝ) : ℝ≥0∞ :=
  let g := admissionProxyGain dep la c hk r b exposure τ
  (∫⁻ p, ENNReal.ofReal (outsideGain (g p) (z p)) ∂unifiedMeasure) -
    ∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure

private theorem switch_le_peak (hm : 0 < c.missed) (exposure : ℝ≥0)
    (τ : Policy dep la c kn) (z : UnifiedSpace H R → ℝ) :
    switchCharge (admissionPrediction dep la c hk r b exposure τ) z ≤
      outsideCharge dep la c hk r b exposure τ z +
        exposure * ENNReal.ofReal (admissionPeak dep la c kn) := by
  let g := admissionProxyGain dep la c hk r b exposure τ
  let e := fun p => ENNReal.ofReal (outsideGain (g p) (z p))
  let d := (∫⁻ p, ENNReal.ofReal (max 0 (-z p)) ∂unifiedMeasure)
  let a := (exposure : ℝ≥0∞) * ENNReal.ofReal (admissionPeak dep la c kn)
  have h : (∫⁻ p, ENNReal.ofReal (max 0 (g p) + outsideGain (g p) (z p)) ∂unifiedMeasure) ≤
      a + ∫⁻ p, e p ∂unifiedMeasure := by
    refine (lintegral_mono (g := fun p => a + e p) fun p => ?_).trans ?_
    · refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
      have hp := ENNReal.ofReal_le_ofReal (admissionProxyGain_le dep la c hk r b hm exposure τ p)
      rw [ENNReal.ofReal_mul exposure.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hp
      exact hp
    · rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  refine (admissionSwitch_le dep la c hk r b exposure τ z).trans (tsub_le_iff_right.mpr
    (h.trans ?_))
  change a + _ ≤ ((∫⁻ p, e p ∂unifiedMeasure) - d + a) + d
  rw [add_comm _ a, add_assoc]
  exact add_le_add le_rfl (tsub_le_iff_right.mp le_rfl)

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

/-- Preserve the full-history and retained-state information sets and
the original order of optimization over complete continuations. -/
def admissionOutside (exposure : ℝ≥0) : ℝ≥0∞ :=
  ⨆ τ, ⨆ _ : admissionOnly dep la c hk r b τ,
    ⨅ π, ⨅ _ : afterAction dep la c hk b (livePolicy) π,
      let cost := outsideCharge dep la c hk r b exposure τ
      min (cost (bayes dep la c L n hk b π τ).readout)
        (cost (stateBayes dep la c L n hk b π τ).readout)

theorem admissionCharge_le_peak (hm : 0 < c.missed) (exposure : ℝ≥0) :
    admissionCharge dep la c hk r b L n exposure ≤
      admissionOutside dep la c hk r b L n exposure +
        exposure * ENNReal.ofReal (admissionPeak dep la c kn) := by
  unfold admissionCharge admissionOutside
  refine iSup_le fun τ => iSup_le fun ha => le_trans ?_
    (add_le_add (le_iSup_of_le τ (le_iSup_of_le ha le_rfl)) le_rfl)
  simp_rw [ENNReal.iInf_add]
  refine iInf_mono fun π => iInf_mono fun _ => ?_
  rw [← min_add_add_right]
  exact min_le_min (switch_le_peak dep la c hk r b hm exposure τ _)
    (switch_le_peak dep la c hk r b hm exposure τ _)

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

/-- Distribute an arbitrary total exposure over this horizon's
possible handovers. This does not give the controller the horizon. -/
def admissionExposure (count : ℕ) (α : ℝ≥0) (_ : ℕ) : ℝ≥0 := α / count

omit pop [Fintype H] [DecidableEq H] in
private theorem admissionExposure_sum (count : ℕ) (α : ℝ≥0) :
    (∑ j ∈ range count, (admissionExposure count α j : ℝ≥0∞)) ≤ α := by
  simp only [admissionExposure, sum_const, card_range, nsmul_eq_mul]
  norm_cast
  by_cases h : count = 0
  · simp [h]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

/-- A single symbolic overlap allowance per horizon. Only posterior
gains beyond the timing model can add up across handovers. -/
theorem admissionBudget_le_peak (hm : 0 < c.missed) (pick : ℕ → Fin R) (B : ℕ) (α : ℝ≥0) :
    admissionBudget dep la c hk L n pick B (admissionExposure B α) ≤
      (∑ j ∈ range B, admissionOutside dep la c hk (pick j) j L n (admissionExposure B α j)) +
        α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  refine (min_le_right ..).trans ((sum_le_sum fun j _ =>
    admissionCharge_le_peak dep la c hk (pick j) j L n hm _).trans ?_)
  rw [sum_add_distrib, ← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_left (admissionExposure_sum B α) _)

/-- The approximation to the sender's admission loss has bounded
overhead even as the number of handovers tends to infinity. This
does not control the actual decision loss or the posterior residual. -/
theorem admissionResidual_rate (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    let count (j : ℕ) := handoversThrough (AlgConfig.ofDeployment dep) j
    let raw := limsup (fun j => residualDecisions dep la c L j hk) atTop
    limsup (fun j => admissionResidual dep la c hk L j (pick j)
      (admissionExposure (count j) α)) atTop ∈
        Set.Icc raw (raw + α * c.missed * ENNReal.ofReal dep.rate) := by
  intro count raw
  refine ⟨limsup_le_limsup (Eventually.of_forall fun _ =>
    residual_le_admission dep la c hk L _ _ _), ?_⟩
  let extra := (α : ℝ≥0∞) * c.missed * ENNReal.ofReal dep.rate
  refine le_trans (b := limsup (fun j => residualDecisions dep la c L j hk + extra) atTop)
    (limsup_le_limsup (Eventually.of_forall fun j => ?_)) ?_
  · exact (admissionResidual_le dep la c hk L j _ _).trans
      (add_le_add le_rfl (mul_le_mul_left
        (mul_le_mul_left (admissionExposure_sum (count j) α) _) _))
  · exact (limsup_add_le_of_nat _ _).trans_eq (by rw [limsup_const])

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

/-- Use the cheaper comparison for each speaker on each realized
prefix before integrating. Both charge the actions taken by the same
receiver. Neither comparison changes its information or behavior. -/
theorem excess_le_issued {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (pick : ℕ → ℕ → Fin R) (exposure : ℝ≥0 → ℕ → ℕ → ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j =>
      admissionResidual dep la c hk l j (pick j) (exposure l j)) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        issuedServiceRate dep la c hk)) atTop := by
  exact (excess_le_admission dep la c hk hτ pick exposure).trans (liminf_le_liminf
    (Eventually.of_forall fun _ => add_le_add le_rfl (add_le_add le_rfl
      ((commandServiceRate_eq dep la c hk).le.trans
        (issuedServiceRate_bounds dep la c hk).1))))

/-- Keep the posterior error outside the timing proxy, the remaining
sender choices and all unsettled receiver costs. The cap is applied
once after summing, as in `admissionBudget`. -/
def outsideWith (pick : ℕ → Fin R) (α : ℝ≥0) (between : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  let B := handoversThrough (AlgConfig.ofDeployment dep) n
  min (cap dep c L)
    (∑ j ∈ range B, admissionOutside dep la c hk (pick j) j L n (admissionExposure B α j)) +
    (initialLoss dep la c L n hk +
      ∑ j ∈ range B, (otherSenderLoss dep la c hk (pick j) j L n + between j))

def outsideResidual (pick : ℕ → Fin R) (α : ℝ≥0) : ℝ≥0∞ :=
  outsideWith dep la c hk L n pick α (residualBetween dep la c L n hk)

private theorem residual_le_outside (hm : 0 < c.missed) (pick : ℕ → Fin R) (α : ℝ≥0) :
    let B := handoversThrough (AlgConfig.ofDeployment dep) n
    admissionResidual dep la c hk L n pick (admissionExposure B α) ≤
      outsideResidual dep la c hk L n pick α + α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  intro B
  unfold admissionResidual outsideResidual outsideWith
  dsimp only
  rw [add_right_comm _ _ (α * ENNReal.ofReal (admissionPeak dep la c kn))]
  refine add_le_add ?_ le_rfl
  rw [← min_add_add_right]
  exact le_min ((min_le_left ..).trans (le_add_of_nonneg_right zero_le))
    (admissionBudget_le_peak dep la c hk L n hm pick B α)

/-- Charge the admission decision without changing the receiver
term. This lets both the posterior and the physical device comparison
use the same horizon and the same overlap allowance. -/
theorem residual_rate_le_outside (hm : 0 < c.missed) (pick : ℕ → ℕ → Fin R)
    (α : ℝ≥0) (receiver : ℝ≥0∞) :
    liminf (fun l => limsup (fun j => residualDecisions dep la c l j hk) atTop + receiver) atTop ≤
      liminf (fun l => limsup (fun j => outsideResidual dep la c hk l j (pick j) α) atTop +
        receiver) atTop + α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  rw [← liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine liminf_le_liminf (Eventually.of_forall fun l => ?_)
  rw [add_right_comm _ _ (α * ENNReal.ofReal (admissionPeak dep la c kn))]
  refine add_le_add ?_ le_rfl
  refine (limsup_le_limsup (Eventually.of_forall fun j =>
    (residual_le_admission dep la c hk l j (pick j) _).trans
      (residual_le_outside dep la c hk l j hm (pick j) α))).trans ?_
  exact (limsup_add_le_of_nat _ _).trans_eq (by rw [limsup_const])

/-- One explicit overlap term in the full-prior comparison, uniform in
the horizon and clipping level. The remaining posterior and service
terms need independent control before the gap is numerically useful. -/
theorem excess_le_overlap {M : Type} {τ : CodedSolution H R M}
    (hτ : UnifiedCompared dep la c kn.speedBound M τ) (hm : 0 < c.missed)
    (pick : ℕ → ℕ → Fin R) (α : ℝ≥0) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    liminf (fun l => limsup (fun j => outsideResidual dep la c hk l j (pick j) α) atTop +
      (c.roughness * ENNReal.ofReal (tightSmoothRoughRate dep la c kn) +
        Playback.posteriorExcessRate dep la c kn)) atTop +
        α * ENNReal.ofReal (admissionPeak dep la c kn) := by
  rw [← Playback.serviceExcessRate_eq_posterior dep la c hk]
  exact (excess_le_receiver dep la c hk hτ).trans
    (residual_rate_le_outside dep la c hk hm pick α _)

end Unisono.Solutions.Tight.Bellman
