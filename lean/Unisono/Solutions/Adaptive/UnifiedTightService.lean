-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightProtection
public import Unisono.Solutions.Adaptive.UnifiedTightDisruption
public import Unisono.Solutions.Adaptive.UnifiedTightStartup
public import Unisono.Solutions.Adaptive.UnifiedTightSyncAdmission
public import Unisono.Solutions.Adaptive.UnifiedArrivalBudget
import Unisono.Solutions.Adaptive.SenderHolds
import Unisono.Solutions.Adaptive.UnifiedTightSyncLive

/-!
# Delivery by the sender's deadline

For every issued remote original, integrate the first timely copy or
rank completion, whether the original was lost, late or on time. Only
the two fresh packet uniforms are integrated at a send. Earlier sends,
including any recovery before the original was selected, stay fixed.

For the realized deadline misses, separate those already forced by the
physical path from lost originals and other delays. Charge the signed
request correction once across all three terms.
-/
@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight
open MeasureTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (EvalDep)
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

variable [pop : WorldPrior ℝ] [support : TimingSupport pop]
variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R)

section Send
variable (b : ℕ) (T : Time) (j q : ℕ)

def serviceEvent (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b j T p ∧ firstRepair dep la c hk r b p q then 1 else 0

private theorem measurable_serviceEvent :
    Measurable (serviceEvent dep la c hk r b T j q) :=
  Measurable.ite ((measurable_originalSelected dep la c hk r b j T).inter
    (measurable_firstRepair dep la c hk r b q)) measurable_const measurable_const

/-- Scalar credit at an individual send, shared with the native audit. -/
def packetCredit (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal (serviceCredit j q (decide (pivotal dep la c hk r b q p))
    (decide (packetTimely dep la c hk r b q p)) (fun _ => timelyMass dep la c hk r b q p))

def serviceMass (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b j T p then packetCredit dep la c hk r b j q p else 0

private theorem refreshed_service (hj : j ≤ q) (p : UnifiedSpace H R) (u v : ℝ) :
    let s := sendInstant dep la c r q kn p
    let x := lossInputsAt dep p dep.sender (dep.host r) s
    serviceEvent dep la c hk r b T j q (redrawPacket p dep.sender (dep.host r) q u v) =
      if originalSelected dep la c hk r b j T p ∧ pivotal dep la c hk r b q p then
        if (x.sample u v).isSome then 0
        else if retryOnTime dep la c hk r b q p s u then 1 else 0
      else 0 := by
  intro s x
  obtain ⟨hsel,hp⟩ := refreshed_selection dep la c hk r b T j q p hj u v
  rw [serviceEvent, ← hsel]
  by_cases h : originalSelected dep la c hk r b j T p
  · have he := refreshed_first dep la c hk r b q p u v (hp h)
    dsimp only at he
    simp only [h,true_and,he]
    change (if pivotal dep la c hk r b q p ∧ ¬(x.sample u v).isSome ∧
      retryOnTime dep la c hk r b q p s u then 1 else 0) = _
    by_cases hpv : pivotal dep la c hk r b q p <;> cases (x.sample u v).isSome <;> simp [hpv]
  simp [h]

private theorem serviceMass_eq :
    serviceMass dep la c hk r b T j q =
    let f := serviceEvent dep la c hk r b T j q
    if q < j then f else averageCoordinate (.pktMacU dep.sender (dep.host r) q)
      (averageCoordinate (.pktDropU dep.sender (dep.host r) q) f) := by
  funext p
  by_cases hj : q < j
  · simp only [hj,↓reduceIte,serviceEvent,firstRepair_iff,serviceMass,packetCredit,
      serviceCredit,decide_eq_true_eq,show (s0 : ℝ) = 0 from rfl,show (s1 : ℝ) = 1 from rfl]
    split_ifs <;> simp_all
  simp only [hj,↓reduceIte]
  change _ = ∫⁻ u, ∫⁻ v, serviceEvent dep la c hk r b T j q
    (redrawPacket p dep.sender (dep.host r) q u v) ∂unitUniform ∂unitUniform
  have he := refreshed_service dep la c hk r b T j q (le_of_not_gt hj) p
  dsimp only at he
  simp_rw [he]
  by_cases hs : originalSelected dep la c hk r b j T p
  · by_cases hp : pivotal dep la c hk r b q p
    · simp only [serviceMass,hs,hp,true_and,↓reduceIte,packetCredit,serviceCredit,
        decide_eq_true_eq,hj]
      exact (timelyMass_eq dep la c hk r b q p).symm
    simp [serviceMass,hs,hp,packetCredit,serviceCredit,show (s0 : ℝ) = 0 from rfl]
  simp [serviceMass,hs]

private theorem measurable_serviceMass :
    Measurable (serviceMass dep la c hk r b T j q) := by
  rw [serviceMass_eq]
  dsimp only
  split
  · exact measurable_serviceEvent ..
  exact measurable_avg _ (measurable_avg _ (measurable_serviceEvent ..))

private theorem lintegral_serviceEvent :
    ∫⁻ p, serviceEvent dep la c hk r b T j q p ∂unifiedMeasure =
      ∫⁻ p, serviceMass dep la c hk r b T j q p ∂unifiedMeasure := by
  rw [serviceMass_eq]
  dsimp only
  split
  · rfl
  rw [lintegral_avg _ (measurable_avg _ (measurable_serviceEvent ..)),
    lintegral_avg _ (measurable_serviceEvent ..)]

/-- An authorized parity row for this group at this ordinal. -/
def parityOffered (kn : TightKnobs ℝ) (p : UnifiedSpace H R) : Prop :=
  ∃ i : ℕ, (tightParamsOfDeployment dep la c kn).fecK ≤ i ∧ offered dep la c r b q kn p i

/-- Partition by send order and the offered symbol. This test is independent
of whether the channel delivers that symbol. -/
def servicePart (kn : TightKnobs ℝ) (kind : ServiceKind)
    (f : UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let own := b % (tightParamsOfDeployment dep la c kn).fecK
  serviceShare kind (serviceKind j q (decide (offered dep la c r b q kn p own))
      (decide (parityOffered dep la c r b q kn p))) (f p)

private theorem measurable_servicePart (kn : TightKnobs ℝ) (kind : ServiceKind)
    {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    Measurable (servicePart dep la c r b j q kn kind f) := by
  let own := b % (tightParamsOfDeployment dep la c kn).fecK
  have hm : Measurable fun p => decide (offered dep la c r b q kn p own) := by
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
      measurable_offered dep la c r b q kn own
  have hpar : Measurable fun p => decide (parityOffered dep la c r b q kn p) := by
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    simp only [parityOffered,Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    by_cases hi : (tightParamsOfDeployment dep la c kn).fecK ≤ i
    · simpa only [hi,true_and] using measurable_offered dep la c r b q kn i
    · simp [hi]
  exact Measurable.ite ((hm.prodMk hpar) ((Set.to_countable
    {a : Bool × Bool | serviceKind j q a.1 a.2 = kind}).measurableSet)) hf measurable_const

/-- The expectation identity holds for each mechanism separately, even
though later feedback and repair decisions can depend on this outcome. -/
private theorem lintegral_servicePart (kind : ServiceKind) :
    let part := servicePart dep la c r b j q kn kind
    let event := serviceEvent dep la c hk r b T j q
    let mass := serviceMass dep la c hk r b T j q
    ∫⁻ p, part event p ∂unifiedMeasure = ∫⁻ p, part mass p ∂unifiedMeasure := by
  intro part event mass
  have hm : Measurable (part event) :=
    measurable_servicePart dep la c r b j q kn kind (measurable_serviceEvent ..)
  unfold mass
  rw [serviceMass_eq]
  dsimp only
  split
  · rfl
  rw [← lintegral_avg (.pktDropU dep.sender (dep.host r) q) hm,
    ← lintegral_avg (.pktMacU dep.sender (dep.host r) q) (measurable_avg _ hm)]
  refine lintegral_congr fun p => ?_
  change (∫⁻ u, ∫⁻ v, part event (redrawPacket p dep.sender (dep.host r) q u v)
    ∂unitUniform ∂unitUniform) = _
  have hp (u v : ℝ) : parityOffered dep la c r b q kn
      (redrawPacket p dep.sender (dep.host r) q u v) ↔ parityOffered dep la c r b q kn p := by
    simp only [parityOffered, refreshed_offer]
  simp only [part,servicePart,serviceShare,hp,refreshed_offer]
  split <;> first | rfl | simp

end Send

variable (T : Time)

section Feedback

open Unisono.Solutions.Adaptive (sendsAt numberAt codedSendOf fecGroup
  handed_frames_held codedSolution_held_mono)

open Unisono.Solutions.Adaptive (countTo countTo_eq_countP)

omit pop support [Fintype H] in
private theorem nextIndex {Msg : Type} (dst : H) (sym repairSym : ℕ × ℕ) (start : ℕ)
    (msg : Msg) (pre post : List (H × Msg × Option (ℕ × ℕ)))
    (code : Option (ℕ × ℕ) → CodedSend) (hp : ∀ x ∈ pre, x.1 ≠ dst) :
    let pkt := (dst,msg,some sym)
    let sends := pre ++ pkt :: (dst,msg,some repairSym) :: post
    let batch := sends.map fun s => (s.1,s.2.1,code s.2.2)
    systematicIndex dst sym start sends = some start ∧
      batch[pre.length+1]? = some (dst,msg,code (some repairSym)) ∧
      countTo batch (pre.length+1) dst = 1 := by
  induction pre with
  | nil => simp [systematicIndex, countTo_eq_countP]
  | cons x xs ih =>
    obtain ⟨d,m,s⟩ := x
    have hd : d ≠ dst := hp _ (List.mem_cons_self ..)
    have h := ih fun y hy => hp y (List.mem_cons_of_mem _ hy)
    simpa [systematicIndex, hd, countTo_eq_countP, List.countP_cons] using h

omit pop support [DecidableEq H] [Fintype H] in
/-- Reserving even one repair residue already implies the two lane
budgets for the original and all reserved repairs. -/
private theorem budget_of_residue {b : ℕ} (h :
    b % (tightParamsOfDeployment dep la c kn).fecK <
      (tightParamsOfDeployment dep la c kn).fecParities) :
    tightFreshAudioBudgetOk dep la c kn := by
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let span := freshSpan cfg
  let slots := audioSlots cfg tp
  have hh : span + 2 ≤ slots := by
    by_contra! he
    change b % tp.fecK < parityLimit span tp.fecK slots at h
    simp [parityLimit, Nat.sub_eq_zero_of_le he.le] at h
  exact ((tightFreshAudioBudgetOk_iff_slots dep la c kn 0).mpr
    ⟨Nat.zero_le _, by simpa only [freshReserve,zero_mul,add_zero] using hh⟩).1

/-- At a paced slot the sender cache covers the entire preceding group
exactly when capture kept all its blocks. Even the last possible row
requires at most k + (parities - 1) prior handovers of history. -/
theorem parityCache_iff_kept (p : UnifiedSpace H R) (b j : ℕ) :
    let tp := tightParamsOfDeployment dep la c kn
    let n := handoverStep dep la c hk p b
    let st := senderAt dep la c kn (unifiedWorld dep p) n
    pacedParitySlot tp.fecK (min tp.fecParities (assocGet st.fecPar (dep.host r) 0)) b = some j →
    (((List.range tp.fecK).all fun m =>
      st.cache.any fun e => e.1 == (b / tp.fecK - 1) * tp.fecK + m) = true ↔
      ∀ m < tp.fecK, (unifiedWorld dep p).source.kept ((b / tp.fecK - 1) * tp.fecK + m) = true) := by
  intro tp n st hslot
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have inv := tightEpochInv_run dep la c hk p la hR n
  rw [List.all_eq_true]
  constructor
  · intro hc m hm
    obtain ⟨e,he,hb⟩ := List.any_eq_true.mp (hc m (List.mem_range.mpr hm))
    rw [← beq_iff_eq.mp hb]
    exact (inv.cache_capRead e he).2.2.2
  intro hkeep m hm
  have hm' := List.mem_range.mp hm
  have hpace : 1 ≤ b / tp.fecK ∧ b % tp.fecK < tp.fecParities := by
    unfold pacedParitySlot at hslot
    split at hslot
    · rename_i h
      exact ⟨h.1,lt_of_lt_of_le h.2 (Nat.min_le_left ..)⟩
    · contradiction
  have he : (b / tp.fecK - 1) * tp.fecK + tp.fecK + b % tp.fecK = b := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hpace.1,Nat.div_add_mod' b tp.fecK]
  have hcap : tp.fecK + (tp.fecParities - 1) ≤ tp.cacheCap := le_max_left _ _
  have hn : ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p) la n).handedNext = b :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1
  have hrecent := inv.recent_cache
  rw [hn] at hrecent
  have ha : (b / tp.fecK - 1) * tp.fecK + m < b := by omega
  have hs : b - ((b / tp.fecK - 1) * tp.fecK + m) ≤ tp.cacheCap := by omega
  obtain ⟨pre,e,post,hp,hb,_⟩ := hrecent _ ha (hkeep m hm') hs
  refine List.any_eq_true.mpr ⟨e,?_,beq_iff_eq.mpr hb⟩
  unfold st senderAt
  rw [hp]
  exact List.mem_append_right _ (List.mem_cons_self ..)

omit pop support [Fintype H] in
private theorem packet_bounds {M : Type} (σ : CodedSolution H R M) (w : World H R)
    (la : ℕ+) (i d : H) {n l : ℕ} {msg : M} {cs : CodedSend}
    (hl : (sendsAt σ w la n i)[l]? = some (d,msg,cs)) :
    let q := numberAt σ w la i d n l
    (σ.states w la n).sentCount i d ≤ q ∧ q < (σ.states w la (n+1)).sentCount i d := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [sent_step, numberAt]
  have hu := Unisono.Solutions.Adaptive.countTo_le (sendsAt σ w la n i) (l+1) d
  rw [Unisono.Solutions.Adaptive.countTo_succ hl rfl] at hu
  exact Nat.add_lt_add_left hu _

include hk in
/-- When capture kept the preceding group and the current handover,
the pacing decision suffices to authorize a row for the whole group. Its
packet number on this link immediately follows that of the new block. -/
theorem freshParity_offered (p : UnifiedSpace H R) (b a j : ℕ)
    (hr : dep.host r ≠ dep.sender) (hkept : (unifiedWorld dep p).source.kept b) :
    let tp := tightParamsOfDeployment dep la c kn
    let n := handoverStep dep la c hk p b
    let st := senderAt dep la c kn (unifiedWorld dep p) n
    a / tp.fecK = b / tp.fecK - 1 →
    pacedParitySlot tp.fecK (min tp.fecParities (assocGet st.fecPar (dep.host r) 0)) b = some j →
    (∀ m < tp.fecK, (unifiedWorld dep p).source.kept ((b / tp.fecK - 1) * tp.fecK + m) = true) →
    let σ := unifiedTightSolution dep la c kn
    let q := (σ.states (unifiedWorld dep p) la n).sentCount dep.sender (dep.host r)
    originalIndex dep la c hk p r b = some q ∧ sentInHandover dep la c hk r b (q+1) p ∧
      offered dep la c r a (q+1) kn p (tp.fecK+j) := by
  intro tp n st ha hslot hgroup
  have hcache := (parityCache_iff_kept dep la c hk r p b j hslot).mpr hgroup
  let cfg := AlgConfig.ofDeployment dep
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let k := DerivedParams.fecKPos tp
  have hk' : (k : ℕ) = tp.fecK := max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  let dst := dep.host r
  let q := (σ.states w la n).sentCount dep.sender dst
  let sym := (b / tp.fecK, b % tp.fecK)
  let repairSym := (b / tp.fecK - 1, tp.fecK+j)
  have hb : tightFreshAudioBudgetOk dep la c kn := by
    apply budget_of_residue dep la c (b := b)
    unfold pacedParitySlot at hslot
    split at hslot
    · rename_i h
      exact lt_of_lt_of_le h.2 (Nat.min_le_left ..)
    · contradiction
  have hm : dst ∈ cfg.remotes :=
    List.mem_filter.mpr ⟨host_mem_algConfig_hosts dep r,decide_eq_true hr⟩
  have hn := Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)
  obtain ⟨cap,t,i,pre,post,hpre,hbatch⟩ :=
    unifiedTightSolution_handed_parity_pair dep la c kn p la hb hn.1 hkept hm hslot hcache
  let msg := AlgMsg.audio (H := H) b (b * cfg.capBlock) cap t true i
  have he : handoverBatch dep la c hk p b = pre ++
      (dst,msg,some sym) :: (dst,msg,some repairSym) :: post := hbatch
  obtain ⟨hi,hget,hnum⟩ := nextIndex dst sym repairSym q msg pre post
    (codedSendOf k cfg.capBlock) hpre
  obtain ⟨_,_,hout⟩ := handover_facts dep la c hk p b
  rw [he] at hout
  have hrow : (sendsAt σ w la n dep.sender)[pre.length+1]? =
      some (dst,msg,codedSendOf k cfg.capBlock (some repairSym)) := by
    rw [hout]
    exact hget
  have hq : numberAt σ w la dep.sender dst n (pre.length+1) = q + 1 := by
    rw [numberAt,hout,hnum]
  refine ⟨?_,?_,n,pre.length+1,msg,_,hq,hrow,?_⟩
  · unfold originalIndex
    rw [he]
    exact hi
  · rw [← hq]
    exact packet_bounds σ w la dep.sender dst hrow
  · have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
    have hneeds : (fecGroup k cfg.capBlock (b / tp.fecK - 1)).needs (tp.fecK+j) ⊆
        (σ.states w la (n+1)).held dep.sender := by
      have hge : ¬tp.fecK+j < (k : ℕ) := by rw [hk']; omega
      rw [FecGroup.needs]
      split
      · rename_i hx
        exact (hge hx).elim
      intro f hf
      obtain ⟨m,_,hfm⟩ := Finset.mem_biUnion.mp hf
      have hm' : m.val < tp.fecK := lt_of_lt_of_eq m.isLt hk'
      obtain ⟨e,he',heq⟩ := List.any_eq_true.mp
        (List.all_eq_true.mp hcache m.val (List.mem_range.mpr hm'))
      obtain ⟨hlt,_,_,hkeep⟩ := (tightEpochInv_run dep la c hk p la hR n).cache_capRead e he'
      have hh := handed_frames_held σ w la (bs := cfg.capBlock)
        (fun d => by unfold cfg; rw [capBlock_eq]; rfl) n e.1 hlt hkeep
      rw [beq_iff_eq.mp heq] at hh
      change f ∈ Ico (((b / tp.fecK - 1) * (k : ℕ) + m.val) * cfg.capBlock)
        (((b / tp.fecK - 1) * (k : ℕ) + m.val + 1) * cfg.capBlock) at hfm
      rw [hk'] at hfm
      exact (hh.trans (codedSolution_held_mono σ w la dep.sender (Nat.le_succ n))) hfm
    have ha' : a / (k : ℕ) = b / tp.fecK - 1 := by rw [hk',ha]
    unfold repairSym
    rw [ha']
    exact ite_eq_left hneeds

/-- One missing degree of freedom. The systematic symbol for the
target block is absent, the offered parity row is allocated and new,
and earlier timely parity falls exactly one short of the missing data. -/
def oneShort (k parity b i : ℕ) (seen : ℕ → Bool) : Prop :=
  ¬seen (b % k) ∧ i < k + parity ∧ ¬seen i ∧
    (∑ t ∈ range parity, (seen (k+t)).toNat) + 1 =
      ∑ t ∈ range k, (!(seen t)).toNat

omit pop support in
private theorem parityRank {k parity b i : ℕ} (hk : 0 < k) (hi : k ≤ i)
    (f g : ℕ → Bool) (hg : ∀ z, g z ↔ f z ∨ z = i) :
    (¬(repair k parity b f).isSome ∧ (repair k parity b g).isSome) ↔
      oneShort k parity b i f := by
  have hd (z : ℕ) (hz : z < k) : g z = f z :=
    Bool.eq_iff_iff.mpr ((hg z).trans (or_iff_left (ne_of_lt (hz.trans_le hi))))
  have hd' : (∑ z ∈ range k, (!(g z)).toNat) = ∑ z ∈ range k, (!(f z)).toNat :=
    sum_congr rfl fun z hz => by rw [hd z (mem_range.mp hz)]
  have ht (z : ℕ) : (g (k+z)).toNat = (f (k+z)).toNat +
      if z = i-k then (!(f i)).toNat else 0 := by
    by_cases h : z = i-k
    · rw [h,Nat.add_sub_of_le hi,ite_eq_left rfl, (hg i).mpr (.inr rfl)]
      cases f i <;> rfl
    have he : k+z ≠ i := by omega
    rw [Bool.eq_iff_iff.mpr ((hg (k+z)).trans (or_iff_left he)),ite_eq_right h,add_zero]
  have he : (∑ z ∈ range parity, (g (k+z)).toNat) =
      (∑ z ∈ range parity, (f (k+z)).toNat) + if i < k+parity then (!(f i)).toNat else 0 := by
    simp_rw [ht]
    rw [sum_add_distrib,sum_ite_eq']
    simp only [mem_range,show i-k < parity ↔ i < k+parity by omega]
  have hno := repair_shortfall k parity b f
  rw [Bool.eq_false_iff] at hno
  have hyes := not_congr (repair_shortfall k parity b g)
  rw [Bool.not_eq_false] at hyes
  unfold Ne at hno
  rw [hno,hyes,hd _ (Nat.mod_lt b hk),hd',he,oneShort]
  by_cases ho : f (b % k) = true
  · simp [ho]
  by_cases h : i < k+parity <;> cases f i <;> simp [ho,h]
  omega

private theorem pivotal_parity (p : UnifiedSpace H R) (b q i : ℕ)
    (hi : (tightParamsOfDeployment dep la c kn).fecK ≤ i)
    (ho : offered dep la c r b q kn p i) :
    let tp := tightParamsOfDeployment dep la c kn
    pivotal dep la c hk r b q p ↔ oneShort tp.fecK tp.fecParities b i
      (fun z => decide (timelyBefore dep la c hk r b q p z)) := by
  intro tp
  have he : ((DerivedParams.fecKPos tp : ℕ+) : ℕ) = tp.fecK :=
    max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  unfold pivotal recoveredBefore
  dsimp only
  unfold tp at he
  rw [he]
  refine parityRank (show 1 ≤ tp.fecK from le_max_left _ _) hi _ _ fun z => ?_
  simp only [decide_eq_true_eq]
  exact or_congr_right ⟨fun hz => offered_unique dep la c r b q kn p hz ho,
    fun hz => hz.symm ▸ ho⟩

/-- A parity offer earns its deadline mass only if it can complete the
group and the original was already selected. Earlier service is charged
to the initial term, avoiding a second credit for the same prefix. -/
theorem parity_credit_of_offered (p : UnifiedSpace H R) (b j q i : ℕ)
    (hi : (tightParamsOfDeployment dep la c kn).fecK ≤ i)
    (ho : offered dep la c r b q kn p i) :
    let tp := tightParamsOfDeployment dep la c kn
    servicePart dep la c r b j q kn .parity (serviceMass dep la c hk r b T j q) p =
      if originalSelected dep la c hk r b j T p ∧ j < q ∧ oneShort tp.fecK tp.fecParities b i
          (fun z => decide (timelyBefore dep la c hk r b q p z)) then
        ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0 := by
  intro tp
  have he := pivotal_parity dep la c hk r p b q i hi ho
  dsimp only at he
  unfold tp
  rw [← he]
  have hp : parityOffered dep la c r b q kn p := ⟨i,hi,ho⟩
  by_cases hj : j < q
  · simp only [servicePart,serviceShare,serviceKind,hp,Nat.not_le.mpr hj,decide_true,↓reduceIte,
      serviceMass,packetCredit,serviceCredit,decide_eq_true_eq,Nat.not_lt.mpr hj.le,
      show (s0 : ℝ) = 0 from rfl,hj,true_and]
    split_ifs <;> simp_all
  · simp [servicePart,serviceShare,serviceKind, Nat.le_of_not_gt hj,hj]

omit [Fintype H] in
include hk in
/-- At a sender feedback event, every selected retry is an authorized
systematic symbol at its actual packet ordinal. There is no assumption on
cache retention, free wire capacity, delivery, or the receiver's state. -/
theorem feedback_retry_offered (p : UnifiedSpace H R) (n l : ℕ)
    (ev : Event H R (AlgMsg H R ℝ × CodedSend)) (now : ℝ) (ep : ℕ)
    (missing : List ℕ) (stats : List (Fin R × AlgSpeakerStats ℝ)) (br : List ℕ) (stamp : ℝ)
    (x : H × AlgMsg H R ℝ × ℕ × ℕ) :
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let st := tightHostStateAt dep la c kn w la dep.sender n
    let q := numberAt σ w la dep.sender (dep.host r) n l
    (σ.states w la (n+1)).views dep.sender = (σ.states w la n).views dep.sender ++ [ev] →
    toAlgEvent ev = ⟨now,.received (dep.host r) (.feedback ep missing stats) br stamp⟩ →
    (receiveFeedback cfg tp (dep.host r) st now ep missing stats).2[l]? = some x →
    ∃ b, x.2.2 = (b / tp.fecK,b % tp.fecK) ∧
      offered dep la c r b q kn p (b % tp.fecK) := by
  intro σ w cfg tp st q hv he hx
  let k := DerivedParams.fecKPos tp
  have hk' : (k : ℕ) = tp.fecK := max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  obtain ⟨hd,e,hcache,_,hsym⟩ := (receiveFeedback_batch cfg tp (dep.host r) st now ep missing stats).2
    x (List.mem_of_getElem? hx)
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  obtain ⟨hb,_,_,hkept⟩ := (tightEpochInv_run dep la c hk p la hR n).cache_capRead e hcache
  let sym := (e.1 / tp.fecK,e.1 % tp.fecK)
  refine ⟨e.1,hsym,n,l,x.2.1,codedSendOf k cfg.capBlock (some sym),rfl,?_,?_⟩
  · unfold sendsAt
    rw [hv, List.length_append, List.length_singleton, ite_eq_right (Nat.succ_ne_self _)]
    unfold σ
    rw [unifiedTightSolution_append, he]
    change (List.map (fun s => (s.1,s.2.1,codedSendOf k cfg.capBlock s.2.2))
      (stepHost cfg tp cfg.sender st
        ⟨now,.received (dep.host r) (.feedback ep missing stats) br stamp⟩).2.sends)[l]? = _
    rw [stepHost_feedback_sends, List.getElem?_map, List.getElem?_map, hx, Option.map_some,
      Option.map_some, hd, hsym]
  · have hh := handed_frames_held σ w la (bs := cfg.capBlock)
      (fun j => by unfold cfg; rw [capBlock_eq]; rfl) n e.1 hb hkept
    have hs : (fecGroup k cfg.capBlock (e.1 / k)).needs (e.1 % k) ⊆
        (σ.states w la (n+1)).held dep.sender := by
      simp only [FecGroup.needs, fecGroup, Nat.mod_lt e.1 k.pos, ↓reduceDIte]
      rw [Nat.div_add_mod' e.1 k]
      exact hh.trans (codedSolution_held_mono σ w la dep.sender (Nat.le_succ n))
    unfold sym
    rw [← hk']
    exact ite_eq_left hs

/-- Once an authorized retry offers the missing systematic symbol,
the overlap test reduces to whether earlier traffic already supplied
the block. Only the first opportunity that succeeds earns credit. -/
theorem packetCredit_of_own_symbol (p : UnifiedSpace H R) (b j q : ℕ) (hj : j ≤ q)
    (ho : offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK)) :
    packetCredit dep la c hk r b j q p =
      if recoveredBefore dep la c hk r b q p then 0
      else ENNReal.ofReal (timelyMass dep la c hk r b q p) := by
  let tp := tightParamsOfDeployment dep la c kn
  have he : ((DerivedParams.fecKPos tp : ℕ+) : ℕ) = tp.fecK :=
    max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
  have hp : pivotal dep la c hk r b q p ↔ ¬recoveredBefore dep la c hk r b q p := by
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    unfold tp at he
    simp only [repair, he, ho, or_true, decide_true, ↓reduceIte, Option.isSome_some]
  by_cases hr : recoveredBefore dep la c hk r b q p
  · simp only [packetCredit, serviceCredit, hp, hr, not_true, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact ENNReal.ofReal_zero
  · simp only [packetCredit, serviceCredit, hp, hr, not_false_eq_true, decide_true, ↓reduceIte,
      Nat.not_lt.mpr hj]

/-- The copy term only credits a later packet if the original was selected
and no earlier timely symbol or set of symbols recovered this block. -/
theorem copy_credit_of_offered (p : UnifiedSpace H R) (b j q : ℕ)
    (ho : offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK)) :
    servicePart dep la c r b j q kn .copy (serviceMass dep la c hk r b T j q) p =
      if originalSelected dep la c hk r b j T p ∧ j < q ∧ ¬recoveredBefore dep la c hk r b q p
      then ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0 := by
  have hn : ¬parityOffered dep la c r b q kn p := by
    rintro ⟨i, hi, h⟩
    rw [offered_unique dep la c r b q kn p h ho] at hi
    exact Nat.not_le.mpr (Nat.mod_lt b (show 1 ≤ (tightParamsOfDeployment dep la c kn).fecK
      from le_max_left ..)) hi
  by_cases hj : j < q
  · simp only [servicePart, serviceShare, serviceKind, Nat.not_le.mpr hj, hn, ho, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte, serviceMass,
      packetCredit_of_own_symbol dep la c hk r p b j q hj.le ho, hj, true_and]
    split_ifs <;> simp_all
  · simp [servicePart, serviceShare, serviceKind, Nat.le_of_not_gt hj, hj]

private theorem handoverCopy_mem (p : UnifiedSpace H R) (b m : ℕ) (hr : dep.host r ≠ dep.sender)
    (hkept : (unifiedWorld dep p).source.kept b) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let now := (w.clock dep.sender).read (w.source.handed b)
    m ∈ copyBlocks cfg tp (tightHostStateAt dep la c kn w la dep.sender n) (dep.host r) now →
    ∃ f cap t i, (dep.host r, AlgMsg.audio b f cap t false i,
      some (m / tp.fecK,m % tp.fecK)) ∈ handoverBatch dep la c hk p b := by
  intro cfg tp w n now hs
  let st := tightHostStateAt dep la c kn w la dep.sender n
  let frames := (w.source.brings b).map fun m => (m,w.target m)
  have hne : frames.isEmpty = false := by
    have hpos := dep.devBlockSize_pos none
    dsimp only [frames, w, CaptureDevice.brings]
    rw [hkept]
    dsimp only [CaptureDevice.block]
    change ((List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map _).isEmpty = false
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => rfl
  have hm : dep.host r ∈ cfg.remotes :=
    List.mem_filter.mpr ⟨host_mem_algConfig_hosts dep r,decide_eq_true hr⟩
  have hc : st.capCount = b := (freshAudioLogInv_run dep la c kn p la n).1.trans
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1
  obtain ⟨f,cap,t,i,h,_⟩ := stepHost_copy cfg tp st now frames (w.source.reported b)
    (dep.host r) hm hne hs
  rw [hc] at h
  exact ⟨f,cap,t,i,h⟩

private theorem spareCopy_mem (p : UnifiedSpace H R) (b : ℕ) (hr : dep.host r ≠ dep.sender)
    (hkept : (unifiedWorld dep p).source.kept b) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let now := (w.clock dep.sender).read (w.source.handed b)
    spareCopy cfg tp (tightHostStateAt dep la c kn w la dep.sender n) (dep.host r) now →
    ∃ f cap t i, (dep.host r, AlgMsg.audio b f cap t false i,
      some (b / tp.fecK,b % tp.fecK)) ∈ handoverBatch dep la c hk p b := by
  intro cfg tp w n now hs
  let st := tightHostStateAt dep la c kn w la dep.sender n
  have hc : st.capCount = b := (freshAudioLogInv_run dep la c kn p la n).1.trans
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1
  have h := spareCopy_mem_copyBlocks cfg tp st (dep.host r) now hs
  rw [hc] at h
  exact handoverCopy_mem dep la c hk r p b b hr hkept h

private theorem handover_offer (p : UnifiedSpace H R) (a b l : ℕ) (msg : AlgMsg H R ℝ)
    (hab : a ≤ b) (hkept : (unifiedWorld dep p).source.kept a) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let q := numberAt σ w la dep.sender (dep.host r) n l
    (sendsAt σ w la n dep.sender)[l]? = some (dep.host r, msg,
      codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock (some (a / tp.fecK,a % tp.fecK))) →
    offered dep la c r a q kn p (a % tp.fecK) ∧ sentInHandover dep la c hk r b q p := by
  intro cfg tp σ w n q hl
  let k := DerivedParams.fecKPos tp
  let cs := codedSendOf k cfg.capBlock (some (a / tp.fecK,a % tp.fecK))
  obtain ⟨_,hnext,_⟩ := handover_facts dep la c hk p b
  have ho : offered dep la c r a q kn p (a % tp.fecK) := by
    refine ⟨n,l,_,cs,rfl,hl,?_⟩
    have hk' : (k : ℕ) = tp.fecK := max_eq_right (show 1 ≤ tp.fecK from le_max_left _ _)
    have hh := handed_frames_held σ w la (bs := cfg.capBlock)
      (fun j => by unfold cfg; rw [capBlock_eq]; rfl) (n+1) a
      (by rw [hnext]; exact Nat.lt_succ_of_le hab) hkept
    have hsub : (fecGroup k cfg.capBlock (a / k)).needs (a % k) ⊆
        (σ.states w la (n+1)).held dep.sender := by
      simp only [FecGroup.needs, fecGroup, Nat.mod_lt a k.pos, ↓reduceDIte]
      rw [Nat.div_add_mod' a k]
      exact hh
    unfold cs
    rw [← hk']
    exact ite_eq_left hsub
  exact ⟨ho,packet_bounds σ w la dep.sender (dep.host r) hl⟩

/-- The original at its selected link ordinal authorizes its systematic
symbol. This uses the gated batch, even if other sends share the event. -/
theorem originalIndex_offer (p : UnifiedSpace H R) {b q : ℕ}
    (hkept : (unifiedWorld dep p).source.kept b)
    (hi : originalIndex dep la c hk p r b = some q) :
    offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK) ∧
      sentInHandover dep la c hk r b q p := by
  let tp := tightParamsOfDeployment dep la c kn
  let code := codedSendOf (DerivedParams.fecKPos tp) (AlgConfig.ofDeployment dep).capBlock
  obtain ⟨_,_,hout⟩ := handover_facts dep la c hk p b
  unfold originalIndex at hi
  obtain ⟨l,msg,hl,hq⟩ := systematicIndex_spec _ _ _ _ code hi
  have h := handover_offer dep la c hk r p b b l msg le_rfl hkept (by rw [hout]; exact hl)
  simp only [numberAt,hout] at h
  rw [← hq]
  exact h

/-- At every remote capture with a surplus, the copy is authorized at
its own packet ordinal. Even if the fresh lane is exhausted, it counts
only once. A first systematic send belongs to the initial term. -/
theorem spareCopy_service (p : UnifiedSpace H R) (b : ℕ) (hr : dep.host r ≠ dep.sender)
    (hkept : (unifiedWorld dep p).source.kept b) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let now := (w.clock dep.sender).read (w.source.handed b)
    spareCopy cfg tp (tightHostStateAt dep la c kn w la dep.sender n) (dep.host r) now →
    ∃ l f cap t i,
      let q := numberAt σ w la dep.sender (dep.host r) n l
      (sendsAt σ w la n dep.sender)[l]? = some (dep.host r, AlgMsg.audio b f cap t false i,
        codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock (some (b / tp.fecK,b % tp.fecK))) ∧
      offered dep la c r b q kn p (b % tp.fecK) ∧
      sentInHandover dep la c hk r b q p ∧
      ∀ j, servicePart dep la c r b j q kn .copy (serviceMass dep la c hk r b T j q) p =
        if originalSelected dep la c hk r b j T p ∧ j < q ∧ ¬recoveredBefore dep la c hk r b q p
        then ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0 := by
  intro cfg tp σ w n now hs
  obtain ⟨f,cap,t,i,h⟩ := spareCopy_mem dep la c hk r p b hr hkept hs
  let k := DerivedParams.fecKPos tp
  let cs := codedSendOf k cfg.capBlock (some (b / tp.fecK,b % tp.fecK))
  obtain ⟨_,_,hout⟩ := handover_facts dep la c hk p b
  have hmem : (dep.host r, AlgMsg.audio b f cap t false i, cs) ∈ sendsAt σ w la n dep.sender := by
    rw [hout]
    exact List.mem_map.mpr ⟨_, h, rfl⟩
  obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hmem
  let q := numberAt σ w la dep.sender (dep.host r) n l
  obtain ⟨ho,hsent⟩ := handover_offer dep la c hk r p b b l _ le_rfl hkept hl
  exact ⟨l,f,cap,t,i,hl,ho,hsent,fun j => copy_credit_of_offered dep la c hk r T p b j q ho⟩

omit pop support [DecidableEq H] [Fintype H] in
private theorem le_minLag {α : Type} (xs : List α) (limit : α → ℕ) (n m : ℕ) :
    m ≤ xs.foldl (fun acc x => min acc (limit x)) n ↔
      m ≤ n ∧ ∀ x ∈ xs, m ≤ limit x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, le_min_iff, List.forall_mem_cons, and_assoc]

omit support [Fintype H] in
/-- The selected separation is the largest integer fitting the cache and
all nominal deadlines. A zero result means no positive separation fits.
The physical loss uses the actual send time and deadline instead. -/
theorem copyLag_ge_iff (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (dst : H) (hr : (cfg.speakersOn dst).isEmpty = false)
    (hd : 0 < cfg.blockDur) {m : ℕ} (hm : 0 < m) :
    m ≤ copyLag cfg tp st dst ↔ m < tp.cacheCap ∧ ∀ r ∈ cfg.speakersOn dst,
      let hw : EvalDep ℝ :=
        { rate := cfg.rate, capBlock := cfg.capBlock, outBlock := cfg.outBlock r
          capBuffer := cfg.capBuffer, speakerLead := cfg.speakerLead r, lookahead := tp.lookahead }
      (m : ℝ) * cfg.blockDur +
        startupDelay hw tp.knobs false (forecastRtt tp.knobs st.edges dst) ≤ assocGet st.levels r 0 := by
  unfold copyLag
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  rw [le_minLag]
  refine and_congr (by omega) (forall_congr' fun r => forall_congr' fun _ => ?_)
  let hw : EvalDep ℝ :=
    { rate := cfg.rate, capBlock := cfg.capBlock, outBlock := cfg.outBlock r
      capBuffer := cfg.capBuffer, speakerLead := cfg.speakerLead r, lookahead := tp.lookahead }
  let base := startupDelay hw tp.knobs false (forecastRtt tp.knobs st.edges dst)
  let level := assocGet st.levels r (0 : ℝ)
  change m ≤ ⌊max 0 (level - base) / cfg.blockDur⌋₊ ↔ (m : ℝ) * cfg.blockDur + base ≤ level
  have hpos : 0 < (m : ℝ) * cfg.blockDur := mul_pos (Nat.cast_pos.mpr hm) hd
  rw [Nat.le_floor_iff' hm.ne', le_div_iff₀ hd, le_max_iff, or_iff_right hpos.not_ge,
    le_sub_iff_add_le]

omit support [Fintype H] in
private theorem earlier_copy_cached (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) {a : ℕ} (hlt : a < st.capCount)
    (ha : a ∈ copyBlocks cfg tp st dst now) :
    copyLag cfg tp st dst = st.capCount - a ∧ ∃ e ∈ st.cache, e.1 = a := by
  unfold copyBlocks at ha
  dsimp only at ha
  split at ha
  · rcases List.mem_cons.mp ha with he | hm
    · exact absurd he hlt.ne
    split at hm
    · split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨e,he,h⟩ := List.any_eq_true.mp hc.2
        have hle := hc.1.2
        have heq := List.mem_singleton.mp hm
        exact ⟨by omega,e,he,(beq_iff_eq.mp h).trans heq.symm⟩
      · cases hm
    · cases hm
  · cases ha

/-- Sent in the source handover, sent with a later capture, or outside
capture (a feedback retry). Packet intervals separate simultaneous events. -/
inductive CopyKind where
  | immediate
  | scheduled
  | requested

def copyAt (b q : ℕ) (p : UnifiedSpace H R) (kind : CopyKind) : Prop :=
  let own := sentInHandover dep la c hk r b q p
  let later := ∃ d, sentInHandover dep la c hk r (b+1+d) q p
  match kind with
  | .immediate => own
  | .scheduled => ¬own ∧ later
  | .requested => ¬own ∧ ¬later

/-- A scheduled systematic in a later handover is never an immediate
copy, even when a capture backlog is handed over at one timestamp. -/
private theorem later_send_order (p : UnifiedSpace H R) {a b q : ℕ} (hab : a < b)
    (hq : sentInHandover dep la c hk r b q p) :
    ∀ j, sentInHandover dep la c hk r a j p → j < q := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let n := handoverStep dep la c hk p
  have hnext : Monotone fun m => (σ.states w la m).handedNext := by
    refine monotone_nat_of_le_succ fun m => ?_
    rcases handedNext_succ σ w la m with he | ⟨_,he⟩
    · exact he.ge
    · exact (Nat.le_succ _).trans he.ge
  have he (i) : (σ.states w la (n i)).handedNext = i :=
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la i)).1
  have hn : n a < n b := lt_of_not_ge fun h =>
    (not_le.mpr hab) ((he b).ge.trans ((hnext h).trans (he a).le))
  have hm : Monotone fun m => (σ.states w la m).sentCount dep.sender (dep.host r) :=
    monotone_nat_of_le_succ fun m => (Nat.le_add_right _ _).trans (sent_step σ w la _ _ m).ge
  exact fun _ hj => hj.2.trans_le ((hm (show n a + 1 ≤ n b from hn)).trans hq.1)

/-- The cached source block determines the
deadline, the earlier recoveries and the timely mass in the copy term. -/
theorem scheduledCopy_service (p : UnifiedSpace H R) (a b : ℕ) (hab : a < b)
    (hr : dep.host r ≠ dep.sender) (hkept : (unifiedWorld dep p).source.kept b) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let now := (w.clock dep.sender).read (w.source.handed b)
    a ∈ copyBlocks cfg tp (tightHostStateAt dep la c kn w la dep.sender n) (dep.host r) now →
    copyLag cfg tp (tightHostStateAt dep la c kn w la dep.sender n) (dep.host r) = b - a ∧
    ∃ q, sentInHandover dep la c hk r b q p ∧ copyAt dep la c hk r a q p .scheduled ∧
      offered dep la c r a q kn p (a % tp.fecK) ∧
      ∀ j, servicePart dep la c r a j q kn .copy (serviceMass dep la c hk r a T j q) p =
        if originalSelected dep la c hk r a j T p ∧ ¬recoveredBefore dep la c hk r a q p
        then ENNReal.ofReal (timelyMass dep la c hk r a q p) else 0 := by
  intro cfg tp w n now hs
  let st := tightHostStateAt dep la c kn w la dep.sender n
  have hc : st.capCount = b := (freshAudioLogInv_run dep la c kn p la n).1.trans
    (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1
  have hlt : a < st.capCount := by rw [hc]; exact hab
  obtain ⟨hlag,e,hmem,he⟩ := earlier_copy_cached cfg tp st (dep.host r) now hlt hs
  rw [hc] at hlag
  refine ⟨hlag,?_⟩
  have ha : w.source.kept a := by
    have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
    obtain ⟨_,_,_,h⟩ := (tightEpochInv_run dep la c hk p la hR n).cache_capRead e hmem
    rw [← he]
    exact h
  obtain ⟨f,cap,t,i,h⟩ := handoverCopy_mem dep la c hk r p b a hr hkept hs
  let σ := unifiedTightSolution dep la c kn
  let cs := codedSendOf (DerivedParams.fecKPos tp) cfg.capBlock (some (a / tp.fecK,a % tp.fecK))
  have hmem : (dep.host r, AlgMsg.audio b f cap t false i, cs) ∈ sendsAt σ w la n dep.sender := by
    rw [(handover_facts dep la c hk p b).2.2]
    exact List.mem_map.mpr ⟨_, h, rfl⟩
  obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hmem
  let q := numberAt σ w la dep.sender (dep.host r) n l
  obtain ⟨ho,ht⟩ := handover_offer dep la c hk r p a b l _ hab.le ha hl
  have horder := later_send_order dep la c hk r p hab ht
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b from hab)
  have hclass : copyAt dep la c hk r a q p .scheduled :=
    ⟨fun hq => lt_irrefl q (horder q hq),d,by rw [← hd]; exact ht⟩
  refine ⟨q,ht,hclass,ho,fun j => ?_⟩
  rw [copy_credit_of_offered dep la c hk r T p a j q ho]
  by_cases hj : originalSelected dep la c hk r a j T p
  · have hlt : j < q := horder j (originalIndex_offer dep la c hk r p ha hj.2.2).2
    simp only [hj,hlt,true_and]
  · simp only [hj,false_and,↓reduceIte]

omit pop support [Fintype H] in
private theorem twoSystematics {Msg : Type} (dst : H) (sym : ℕ × ℕ) (start : ℕ)
    (sends : List (H × Msg × Option (ℕ × ℕ))) (code : Option (ℕ × ℕ) → CodedSend)
    {x y : Msg} (hne : x ≠ y) (hx : (dst,x,some sym) ∈ sends) (hy : (dst,y,some sym) ∈ sends) :
    let batch := sends.map fun s => (s.1,s.2.1,code s.2.2)
    ∃ j l m, systematicIndex dst sym start sends = some j ∧
      batch[l]? = some (dst,m,code (some sym)) ∧ j < start + countTo batch l dst := by
  induction sends generalizing start with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨d,m,o⟩ := z
    by_cases hd : d = dst
    · subst d
      by_cases ho : o = some sym
      · subst o
        have hm : ∃ v, (dst,v,some sym) ∈ zs := by
          rcases List.mem_cons.mp hx with h|h
          · exact ⟨y,(List.mem_cons.mp hy).resolve_left (fun e => hne
              (congrArg (fun a => a.2.1) (h.trans e.symm)))⟩
          · exact ⟨x,h⟩
        obtain ⟨v,hv⟩ := hm
        obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp (List.mem_map_of_mem
          (f := fun s => (s.1,s.2.1,code s.2.2)) hv)
        refine ⟨start,l+1,v,by simp [systematicIndex],hl,?_⟩
        simp [countTo_eq_countP]
      have h := ih (start+1)
        ((List.mem_cons.mp hx).resolve_left fun e => ho (congrArg (fun a => a.2.2) e.symm))
        ((List.mem_cons.mp hy).resolve_left fun e => ho (congrArg (fun a => a.2.2) e.symm))
      obtain ⟨j,l,v,hj,hl,hle⟩ := h
      refine ⟨j,l+1,v,by simpa [systematicIndex,ho] using hj,hl,?_⟩
      simp only [List.map_cons, countTo_eq_countP, List.take_succ_cons, List.countP_cons,
        decide_true, ↓reduceIte] at hle ⊢
      omega
    obtain ⟨j,l,v,hj,hl,hle⟩ := ih start
      ((List.mem_cons.mp hx).resolve_left fun e => hd (congrArg Prod.fst e.symm))
      ((List.mem_cons.mp hy).resolve_left fun e => hd (congrArg Prod.fst e.symm))
    refine ⟨j,l+1,v,by simpa [systematicIndex,hd] using hj,hl,?_⟩
    simpa [countTo_eq_countP, List.countP_cons, hd] using hle

/-- Inspect only the finite batch of the original handover. Keep
authorized copies to this host strictly after the first systematic. -/
def immediateSlots (p : UnifiedSpace H R) (b j : ℕ) : Finset ℕ :=
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let n := handoverStep dep la c hk p b
  let batch := sendsAt σ w la n dep.sender
  let ord := fun l : Fin batch.length => numberAt σ w la dep.sender (dep.host r) n l.val
  let tp := tightParamsOfDeployment dep la c kn
  let k := DerivedParams.fecKPos tp
  let symbol := CodedSend.fec (fecGroup k (AlgConfig.ofDeployment dep).capBlock (b/k)) (b % tp.fecK)
  let held := (σ.states w la (n+1)).held dep.sender
  (univ.filter fun l : Fin batch.length => j < ord l ∧ (batch.get l).1 = dep.host r ∧
    CodedSend.authorize held (batch.get l).2.2 = symbol).image ord

theorem mem_immediateSlots (p : UnifiedSpace H R) (b j q : ℕ) :
    q ∈ immediateSlots dep la c hk r p b j ↔
      sentInHandover dep la c hk r b q p ∧ j < q ∧
      offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK) := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let n := handoverStep dep la c hk p b
  let dst := dep.host r
  let batch := sendsAt σ w la n dep.sender
  let count := fun m => (σ.states w la m).sentCount dep.sender dst
  unfold immediateSlots
  dsimp only
  rw [mem_image]
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨hj,hd,ha⟩ := (mem_filter.mp h).2
    have hl : batch[l.val]? = some (dst,(batch.get l).2.1,(batch.get l).2.2) := by
      rw [List.getElem?_eq_getElem l.isLt]
      exact congrArg some (Prod.ext hd rfl)
    exact ⟨packet_bounds σ w la dep.sender dst hl,hj,n,l.val,_,_,rfl,hl,ha⟩
  rintro ⟨ht,hj,m,l,msg,cs,hq,hl,ha⟩
  have hb := packet_bounds σ w la dep.sender dst hl
  dsimp only at hb
  rw [hq] at hb
  have hm : Monotone count := monotone_nat_of_le_succ fun i =>
    (Nat.le_add_right _ _).trans (sent_step σ w la dep.sender dst i).ge
  have he : m = n := le_antisymm
    (le_of_not_gt fun h => (not_lt_of_ge ((hm h).trans hb.1)) ht.2)
    (le_of_not_gt fun h => (not_lt_of_ge ((hm h).trans ht.1)) hb.2)
  subst m
  have hlen : l < batch.length := by
    by_contra hn
    rw [List.getElem?_eq_none (le_of_not_gt hn)] at hl
    contradiction
  rw [List.getElem?_eq_getElem hlen] at hl
  have hx : batch.get ⟨l,hlen⟩ = (dst,msg,cs) := Option.some.inj hl
  refine ⟨⟨l,hlen⟩,mem_filter.mpr ⟨mem_univ _,hq.symm ▸ hj,?_⟩,hq⟩
  rw [hx]
  exact ⟨rfl,ha⟩

/-- At any retained remote handover with retry capacity for the whole window, either
there are two distinct authorized systematic offers or recent traffic
exceeds the entire handover span in messages or frames. A later offer
may still be lost, late or redundant. -/
theorem spareWindowFits_service (p : UnifiedSpace H R) (b : ℕ) (hr : dep.host r ≠ dep.sender)
    (hkept : (unifiedWorld dep p).source.kept b) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    let w := unifiedWorld dep p
    let n := handoverStep dep la c hk p b
    let st := tightHostStateAt dep la c kn w la dep.sender n
    let now := (w.clock dep.sender).read (w.source.handed b)
    let recent := (assocGet st.log (.audioRetx,dep.host r) []).filter fun x =>
      AlgScalar.lt (sSub now physRateBoundK) x.1
    spareWindowFits cfg tp →
      (∃ j, originalIndex dep la c hk p r b = some j ∧
        (immediateSlots dep la c hk r p b j).Nonempty) ∨
      freshSpan cfg < recent.length ∨
      freshSpan cfg * cfg.capBlock < recent.foldl (fun n x => n + x.2) 0 := by
  intro cfg tp w n st now recent hf
  let σ := unifiedTightSolution dep la c kn
  rcases spareWindowFits_or_overflow cfg tp st (dep.host r) now hf with hs|h
  · left
    have hm : dep.host r ∈ cfg.remotes :=
      List.mem_filter.mpr ⟨host_mem_algConfig_hosts dep r,decide_eq_true hr⟩
    have hn := Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)
    obtain ⟨cap,t,i,hx⟩ := unifiedTightSolution_handed_audio_noDrop dep la c kn p la
      (spareWindowFits_fresh dep la c kn hf) hn.1 hkept hm
    obtain ⟨f,cap',t',i',hy⟩ := spareCopy_mem dep la c hk r p b hr hkept hs
    let k := DerivedParams.fecKPos tp
    let start := (σ.states w la n).sentCount dep.sender (dep.host r)
    have ne : AlgMsg.audio (H := H) b (b * cfg.capBlock) cap t true i ≠
        AlgMsg.audio b f cap' t' false i' := by simp
    obtain ⟨j,l,m,hj,hl,hlt⟩ := twoSystematics (dep.host r) (b / tp.fecK,b % tp.fecK)
      start (handoverBatch dep la c hk p b) (codedSendOf k cfg.capBlock) ne hx hy
    obtain ⟨_,_,hout⟩ := handover_facts dep la c hk p b
    let q := numberAt σ w la dep.sender (dep.host r) n l
    have hq : j < q := by
      unfold q numberAt
      rw [hout]
      exact hlt
    obtain ⟨ho,hsent⟩ := handover_offer dep la c hk r p b b l m le_rfl hkept
      (by rw [hout]; exact hl)
    exact ⟨j,hj,q,(mem_immediateSlots dep la c hk r p b j q).mpr ⟨hsent,hq,ho⟩⟩
  · exact Or.inr h

end Feedback

section Block

/-- Remote blocks with a systematic send in the actual handover batch. -/
def remoteIssued (p : UnifiedSpace H R) (b : ℕ) : Bool :=
  decide (dep.host r ≠ dep.sender) && (originalIndex dep la c hk p r b).isSome

/-- For a lane satisfying the hardware headroom test, a remote original is
issued exactly when the source kept the block. No history condition is needed. -/
theorem remoteIssued_of_slots (p : UnifiedSpace H R) (b : ℕ)
    (headroom : freshSpan (AlgConfig.ofDeployment dep) + 2 ≤
      audioSlots (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)) :
    remoteIssued dep la c hk r p b =
      (decide (dep.host r ≠ dep.sender) && (unifiedWorld dep p).source.kept b) := by
  have hb := ((tightFreshAudioBudgetOk_iff_slots dep la c kn 0).mpr
    ⟨Nat.zero_le _,by simpa only [freshReserve,zero_mul,add_zero] using headroom⟩).1
  unfold remoteIssued
  by_cases hr : dep.host r = dep.sender
  · simp [hr]
  cases h : (unifiedWorld dep p).source.kept b
  · simp [originalIndex_none dep la c hk r b p h]
  · rw [originalIndex_of_budget dep la c hk p r b hb hr h]

def servedFrames (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    (remoteIssued dep la c hk r p b &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat

/-- Sum of the credits in a single run. There is no pointwise cap
of one per block, since a failed attempt can have positive mass. -/
def averagedServiceFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    if dep.host r = dep.sender then 0 else
      (originalIndex dep la c hk p r b).elim 0 fun j => ∑' q, packetCredit dep la c hk r b j q p

private theorem servedFrames_eq (p : UnifiedSpace H R) :
    (servedFrames dep la c hk r T p : ℝ≥0∞) =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, serviceEvent dep la c hk r b T j q p := by
  simp only [servedFrames, Nat.cast_mul, Nat.cast_sum]
  rw [sum_handed dep T (fun b p => ((remoteIssued dep la c hk r p b &&
    (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat : ℝ≥0∞))]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  by_cases hr : dep.host r = dep.sender
  · simp [serviceEvent,originalSelected,remoteIssued,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [serviceEvent,originalSelected,remoteIssued,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [serviceEvent,originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left ((mem_handoversBefore dep p T b).mpr hb)]
      simp only [serviceEvent,hs,true_and,first_sum]
      cases (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;>
        simp [remoteIssued,hr,h]
    rw [ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]
    simp [serviceEvent,originalSelected,hb]

private theorem averagedServiceFrames_eq (p : UnifiedSpace H R) :
    averagedServiceFrames dep la c hk r T p =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, serviceMass dep la c hk r b T j q p := by
  unfold averagedServiceFrames
  rw [sum_handed dep T (fun b p => if dep.host r = dep.sender then 0 else
    (originalIndex dep la c hk p r b).elim 0 fun j => ∑' q, packetCredit dep la c hk r b j q p)]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  by_cases hr : dep.host r = dep.sender
  · simp [serviceMass,originalSelected,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [serviceMass,originalSelected,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [serviceMass,originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left ((mem_handoversBefore dep p T b).mpr hb)]
      simp [serviceMass,hs,hr]
    rw [ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]
    simp [serviceMass,originalSelected,hb]

theorem measurable_servedFrames :
    Measurable fun p => (servedFrames dep la c hk r T p : ℝ≥0∞) := by
  simp_rw [servedFrames_eq]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_serviceEvent ..)

theorem measurable_averagedServiceFrames :
    Measurable (averagedServiceFrames dep la c hk r T) := by
  rw [show averagedServiceFrames dep la c hk r T = _ from
    funext (averagedServiceFrames_eq dep la c hk r T)]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_serviceMass ..)

/-- The full-prior mean of the shared scalar calculation is exactly
the number of issued frames whose block is recoverable by its deadline,
in expectation. This includes the original packet at ordinal zero. -/
theorem lintegral_servedFrames :
    ∫⁻ p, (servedFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure =
      ∫⁻ p, averagedServiceFrames dep la c hk r T p ∂unifiedMeasure := by
  simp only [servedFrames_eq, averagedServiceFrames_eq]
  exact frame_integrals _ (fun b => measurable_serviceEvent dep la c hk r b T)
    (fun b => measurable_serviceMass dep la c hk r b T)
    (fun b => lintegral_serviceEvent dep la c hk r b T)

/-- Timely frames credited to a single delivery mechanism, with each
packet averaged only after the sender has selected its symbol. -/
def serviceFramesBy (kind : ServiceKind) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, ∑' q,
    servicePart dep la c r b j q kn kind (serviceMass dep la c hk r b T j q) p

/-- Split only the later systematic credit. The first packet belongs
to the initial term even if it used the retry lane. The original block's
handover batch identifies immediate copies even across timestamp ties. -/
def copyFramesBy (kind : CopyKind) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, ∑' q,
    if copyAt dep la c hk r b q p kind then
      servicePart dep la c r b j q kn .copy (serviceMass dep la c hk r b T j q) p
    else 0

/-- The physical credit uses the packet's own deadline law. No squaring
of the loss forecast, nor any assumption about an earlier failure, enters
the cost calculation. -/
def immediateCredit (p : UnifiedSpace H R) (b j : ℕ) : ℝ≥0∞ :=
  ∑ q ∈ immediateSlots dep la c hk r p b j,
    if recoveredBefore dep la c hk r b q p then 0
    else ENNReal.ofReal (timelyMass dep la c hk r b q p)

/-- Each ordinal in the handover sees the same outage and storm.
The packet-specific retry draws can still differ. -/
theorem sendInstant_of_handover (p : UnifiedSpace H R) {b q : ℕ}
    (h : sentInHandover dep la c hk r b q p) :
    sendInstant dep la c r q kn p = (unifiedWorld dep p).source.handed b := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let n := handoverStep dep la c hk p b
  let count := fun m => (σ.states w la m).sentCount dep.sender (dep.host r)
  have hm : Monotone count := monotone_nat_of_le_succ fun m =>
    (Nat.le_add_right _ _).trans (sent_step σ w la dep.sender (dep.host r) m).ge
  have he : ∃ m, q < count (m+1) := ⟨n,h.2⟩
  have hn : Nat.find he = n := le_antisymm (Nat.find_min' he h.2)
    (le_of_not_gt fun hl => (not_lt_of_ge ((hm hl).trans h.1)) (Nat.find_spec he))
  unfold sendInstant issuedAt
  rw [dite_eq_left he,hn]
  exact (handover_facts dep la c hk p b).1

theorem immediateCredit_shared_loss (p : UnifiedSpace H R) (b j : ℕ) :
    let x := lossInputsAt dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b)
    (x.outage || x.storm) → immediateCredit dep la c hk r p b j = 0 := by
  intro x hl
  refine sum_eq_zero fun q hq => ?_
  have ht := ((mem_immediateSlots dep la c hk r p b j q).mp hq).1
  have hz : timelyMass dep la c hk r b q p = 0 := by
    unfold timelyMass
    rw [sendInstant_of_handover dep la c hk r p ht]
    exact ite_eq_left hl
  rw [hz, ENNReal.ofReal_zero, ite_self]

private theorem immediateCredit_sum (p : UnifiedSpace H R) (b j : ℕ) :
    (∑' q, if copyAt dep la c hk r b q p .immediate then
      servicePart dep la c r b j q kn .copy (serviceMass dep la c hk r b T j q) p else 0) =
      if originalSelected dep la c hk r b j T p then immediateCredit dep la c hk r p b j
      else 0 := by
  rw [tsum_eq_sum (s := immediateSlots dep la c hk r p b j)]
  · have he (q : ℕ) (hq : q ∈ immediateSlots dep la c hk r p b j) :=
      (mem_immediateSlots dep la c hk r p b j q).mp hq
    unfold immediateCredit
    split
    next hs =>
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨ht,hj,ho⟩ := he q hq
      rw [ite_eq_left (show copyAt dep la c hk r b q p .immediate from ht),
        copy_credit_of_offered dep la c hk r T p b j q ho]
      by_cases hr : recoveredBefore dep la c hk r b q p <;> simp [hs,hj,hr]
    next hs =>
      refine sum_eq_zero fun q hq => ?_
      obtain ⟨ht,_,ho⟩ := he q hq
      rw [ite_eq_left (show copyAt dep la c hk r b q p .immediate from ht),
        copy_credit_of_offered dep la c hk r T p b j q ho]
      exact ite_eq_right (fun h => hs h.1)
  · intro q hq
    split
    next ht =>
      by_cases ho : offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK)
      · rw [copy_credit_of_offered dep la c hk r T p b j q ho]
        exact ite_eq_right fun h => hq ((mem_immediateSlots dep la c hk r p b j q).mpr
          ⟨ht,h.2.1,ho⟩)
      by_cases hj : q ≤ j
      · simp [servicePart,serviceShare,serviceKind,hj]
      by_cases hp : parityOffered dep la c r b q kn p
        <;> simp [servicePart,serviceShare,serviceKind,hj,hp,ho]
    exact rfl

/-- A finite sum on each path. Only kept remote blocks with an
original offer can contribute. An empty or exhausted lane earns zero. -/
def immediateFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    if dep.host r = dep.sender then 0 else
      (originalIndex dep la c hk p r b).elim 0 (immediateCredit dep la c hk r p b)

theorem copyFramesBy_immediate (p : UnifiedSpace H R) :
    copyFramesBy dep la c hk r T .immediate p = immediateFrames dep la c hk r T p := by
  unfold copyFramesBy immediateFrames
  rw [sum_handed dep T (fun b p => if dep.host r = dep.sender then 0 else
    (originalIndex dep la c hk p r b).elim 0 (immediateCredit dep la c hk r p b))]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  simp_rw [immediateCredit_sum dep la c hk r T p b]
  by_cases hr : dep.host r = dep.sender
  · simp [originalSelected,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [originalSelected,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left hs, ite_eq_left ((mem_handoversBefore dep p T b).mpr hb), ite_eq_right hr]
      rfl
    have hs : ¬ originalSelected dep la c hk r b j T p := fun s => hb s.2.1
    rw [ite_eq_right hs, ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]

private theorem measurable_copyFramesBy (kind : CopyKind) :
    Measurable (copyFramesBy dep la c hk r T kind) := by
  refine measurable_const.mul (.tsum fun b => .tsum fun j => .tsum fun q => ?_)
  have ho := measurable_sentInHandover dep la c hk r b q
  have hl : MeasurableSet {p | ∃ d, sentInHandover dep la c hk r (b+1+d) q p} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun d => measurable_sentInHandover dep la c hk r (b+1+d) q
  refine Measurable.ite ?_
    (measurable_servicePart dep la c r b j q kn .copy (measurable_serviceMass dep la c hk r b T j q))
    measurable_const
  cases kind
  · exact ho
  · exact ho.compl.inter hl
  · exact ho.compl.inter hl.compl

theorem copyFramesBy_add (p : UnifiedSpace H R) :
    copyFramesBy dep la c hk r T .immediate p + copyFramesBy dep la c hk r T .scheduled p +
        copyFramesBy dep la c hk r T .requested p =
      serviceFramesBy dep la c hk r T .copy p := by
  simp only [copyFramesBy, serviceFramesBy, ← mul_add, ← tsum_add]
  refine congrArg (_ * ·) (tsum_congr fun b => tsum_congr fun j => tsum_congr fun q => ?_)
  by_cases ho : sentInHandover dep la c hk r b q p
  · simp [copyAt,ho]
  by_cases hl : ∃ d, sentInHandover dep la c hk r (b+1+d) q p <;> simp [copyAt,ho,hl]

/-- Candidate handover for row t of the group containing a. -/
def parityHandover (k a t : ℕ) := (a / k + 1) * k + t

/-- Enumerate only the finite set of allocated rows. All tests use
the real capture mask and the sender's decision at that handover. -/
def pacedRows (p : UnifiedSpace H R) (a : ℕ) : Finset ℕ :=
  let w := unifiedWorld dep p
  let tp := tightParamsOfDeployment dep la c kn
  (range tp.fecParities).filter fun t =>
    let b := parityHandover tp.fecK a t
    let st := senderAt dep la c kn w (handoverStep dep la c hk p b)
    w.source.kept b = true ∧
    pacedParitySlot tp.fecK (min tp.fecParities (assocGet st.fecPar (dep.host r) 0)) b = some t ∧
    ∀ m < tp.fecK, w.source.kept (a / tp.fecK * tp.fecK + m) = true

def pacedOrdinal (p : UnifiedSpace H R) (a t : ℕ) : ℕ :=
  let b := parityHandover (tightParamsOfDeployment dep la c kn).fecK a t
  let n := handoverStep dep la c hk p b
  let σ := unifiedTightSolution dep la c kn
  (σ.states (unifiedWorld dep p) la n).sentCount dep.sender (dep.host r) + 1

/-- Each enabled row is sent at the selected link ordinal immediately
after the systematic. This certifies both the symbol and the handover. -/
theorem pacedRows_offer (p : UnifiedSpace H R) (a t : ℕ)
    (hr : dep.host r ≠ dep.sender) (ht : t ∈ pacedRows dep la c hk r p a) :
    let k := (tightParamsOfDeployment dep la c kn).fecK
    let b := parityHandover k a t
    ∃ q, originalIndex dep la c hk p r b = some q ∧
      q + 1 = pacedOrdinal dep la c hk r p a t ∧ sentInHandover dep la c hk r b (q+1) p ∧
      offered dep la c r a (q+1) kn p (k+t) := by
  let tp := tightParamsOfDeployment dep la c kn
  let b := parityHandover tp.fecK a t
  obtain ⟨_,hkept,hs,hgroup⟩ := mem_filter.mp ht
  have hslot := hs
  unfold pacedParitySlot at hs
  split at hs
  · rename_i h
    have ht' : b % tp.fecK = t := Option.some.inj hs
    have hk' : 0 < tp.fecK := show 1 ≤ tp.fecK from le_max_left _ _
    have hg : a / tp.fecK = b / tp.fecK - 1 := by
      have hdiv := Nat.div_add_mod' b tp.fecK
      rw [ht'] at hdiv
      have he : b / tp.fecK = a / tp.fecK + 1 :=
        Nat.eq_of_mul_eq_mul_right hk' (Nat.add_right_cancel hdiv)
      rw [he,Nat.add_sub_cancel]
    obtain ⟨hi,ho⟩ := freshParity_offered dep la c hk r p b a t hr hkept hg hslot
      (by rw [← hg]; exact hgroup)
    exact ⟨_,hi,rfl,ho⟩
  · contradiction

private theorem pacedOffered (p : UnifiedSpace H R) (a t : ℕ)
    (hr : dep.host r ≠ dep.sender) (ht : t ∈ pacedRows dep la c hk r p a) :
    offered dep la c r a (pacedOrdinal dep la c hk r p a t) kn p
      ((tightParamsOfDeployment dep la c kn).fecK+t) := by
  obtain ⟨q,_,hq,_,ho⟩ := pacedRows_offer dep la c hk r p a t hr ht
  exact hq ▸ ho

/-- Credit a scheduled row exactly one step from full rank. The
original's ordinal j and this row's ordinal q are on the same link. -/
def pacedCredit (p : UnifiedSpace H R) (a j : ℕ) : ℝ≥0∞ :=
  let tp := tightParamsOfDeployment dep la c kn
  ∑ t ∈ pacedRows dep la c hk r p a,
    let q := pacedOrdinal dep la c hk r p a t
    if j < q ∧ oneShort tp.fecK tp.fecParities a (tp.fecK+t)
        (fun z => decide (timelyBefore dep la c hk r a q p z)) then
      ENNReal.ofReal (timelyMass dep la c hk r a q p) else 0

private theorem pacedCredit_le (p : UnifiedSpace H R) (a j : ℕ)
    (hs : originalSelected dep la c hk r a j T p) :
    pacedCredit dep la c hk r p a j ≤ ∑' q,
      servicePart dep la c r a j q kn .parity (serviceMass dep la c hk r a T j q) p := by
  let ord := pacedOrdinal dep la c hk r p a
  let rows := pacedRows dep la c hk r p a
  have hinj : Set.InjOn ord rows := by
    intro t ht u hu he
    have h := pacedOffered dep la c hk r p a t hs.1 ht
    have h' := pacedOffered dep la c hk r p a u hs.1 hu
    unfold ord at he
    rw [he] at h
    exact Nat.add_left_cancel (offered_unique dep la c r a _ kn p h h')
  refine le_trans ?_ (sum_le_tsum (rows.image ord))
  rw [sum_image hinj]
  unfold pacedCredit
  refine le_of_eq (sum_congr rfl fun t ht => ?_)
  have h := pacedOffered dep la c hk r p a t hs.1 ht
  unfold ord
  rw [parity_credit_of_offered dep la c hk r T p a j _ _ (Nat.le_add_right _ _) h]
  simp only [hs,true_and]

/-- Finite parity credit per draw. There is one sum over handovers
before T and at most fecParities tests per block, with no search over
packet numbers or cache states. -/
def pacedFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    (AlgConfig.ofDeployment dep).capBlock * ∑ a ∈ handoversBefore dep p T,
      (originalIndex dep la c hk p r a).elim 0 (pacedCredit dep la c hk r p a)

theorem pacedFrames_le (p : UnifiedSpace H R) :
    pacedFrames dep la c hk r T p ≤ serviceFramesBy dep la c hk r T .parity p := by
  unfold pacedFrames serviceFramesBy
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left hr]; exact zero_le
  rw [ite_eq_right hr]
  refine mul_le_mul_right (le_trans ?_ (sum_le_tsum (handoversBefore dep p T))) _
  refine sum_le_sum fun a ha => ?_
  cases he : originalIndex dep la c hk p r a with
  | none => exact zero_le
  | some j =>
    have hs : originalSelected dep la c hk r a j T p :=
      ⟨hr,(mem_handoversBefore dep p T a).mp ha,he⟩
    refine (pacedCredit_le dep la c hk r T p a j hs).trans ?_
    refine le_trans ?_ (sum_le_tsum {j})
    rw [sum_singleton]

/-- Count realized first successes using the very same partition. -/
def firstFramesBy (kind : ServiceKind) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑' b, ∑' j, ∑' q,
    servicePart dep la c r b j q kn kind (serviceEvent dep la c hk r b T j q) p

theorem lintegral_firstFramesBy (kind : ServiceKind) :
    ∫⁻ p, firstFramesBy dep la c hk r T kind p ∂unifiedMeasure =
      ∫⁻ p, serviceFramesBy dep la c hk r T kind p ∂unifiedMeasure :=
  frame_integrals _ (fun b j q => measurable_servicePart dep la c r b j q kn kind
      (measurable_serviceEvent dep la c hk r b T j q))
    (fun b j q => measurable_servicePart dep la c r b j q kn kind
      (measurable_serviceMass dep la c hk r b T j q))
    (fun b j q => lintegral_servicePart dep la c hk r b T j q kind)

private theorem measurable_serviceFramesBy (kind : ServiceKind) :
    Measurable (serviceFramesBy dep la c hk r T kind) :=
  measurable_const.mul (.tsum fun b => .tsum fun j => .tsum fun q =>
    measurable_servicePart dep la c r b j q kn kind (measurable_serviceMass dep la c hk r b T j q))

private theorem splitService (p : UnifiedSpace H R) :
    let byKind := serviceFramesBy dep la c hk r T
    averagedServiceFrames dep la c hk r T p =
      byKind .initial p + byKind .copy p + byKind .parity p + byKind .decode p := by
  intro byKind
  rw [averagedServiceFrames_eq]
  simp only [byKind,serviceFramesBy,← mul_add,← tsum_add]
  refine congrArg (_ * ·) (tsum_congr fun b => tsum_congr fun j => tsum_congr fun q => ?_)
  simp only [servicePart,serviceShare]
  cases serviceKind j q (decide (offered dep la c r b q kn p
    (b % (tightParamsOfDeployment dep la c kn).fecK))) (decide (parityOffered dep la c r b q kn p)) <;> simp

end Block

section Deadlines
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (physicalDelay)
variable (p : UnifiedSpace H R)

/-- Minimum possible delivery-grid delay, including the hardware and
lookahead allowances used to set the sender deadline. This is not a
lower bound on the playback latency of a particular output sample. -/
def minimumGridDelay (kn : TightKnobs ℝ) (b : ℕ) : ℝ :=
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  physicalDelay cfg (tightParamsOfDeployment dep la c kn) r (w.source.capture (b * cfg.capBlock))
    (Arrival.readyAt dep p r (w.source.handed b) (w.source.handed b + kn.maxLat))

omit [Fintype H] in
theorem minimumGridDelay_le {b : ℕ} {level : ℝ}
    (h : receiptReady dep la c kn p r b level) :
    minimumGridDelay dep la c r p kn b ≤ level := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let k := b * (AlgConfig.ofDeployment dep).capBlock
  have hb : k ∈ w.source.block b := by
    unfold k
    rw [capBlock_eq, CaptureDevice.block, List.mem_range'_1]
    let B := dep.devBlockSize none
    change b * B ≤ b * B ∧ b * B < b * B + ((b+1)*B - b*B)
    rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right (dep.devBlockSize_pos none)⟩
  dsimp only [receiptReady, meetsGrid, blockReceipt] at h
  split at h
  · next hex =>
      rw [Option.any_some] at h
      have ha := (Arrival.held_after_ready dep p la r σ
        (unifiedTightSolution_carriesFrames dep la c kn) (w.source.handed b + kn.maxLat)
        hb le_rfl (Nat.find_spec hex)).2
      have he : physicalDelay (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
          r (w.source.capture k) (σ.eventTime w la (Nat.find hex)) ≤ level :=
        of_decide_eq_true h
      exact le_trans (add_le_add_left (add_le_add_left
        (add_le_add_left (sub_le_sub_right ha _) _) _) _) he
  · contradiction

/-- Use the actual post-handover price even on blocks where it changes. -/
def deadlineBlocks (b : ℕ) : DeadlineCounts :=
  let level := physicalPrice dep la c hk p r b
  deadlineCounts (minimumGridDelay dep la c r p kn b) level
    (originalPath dep la c hk p r b) (receiptReady dep la c kn p r b level)

omit pop support in
private theorem deadlineCounts_total (x level : ℝ) (packet : Original ℝ) (met : Bool)
    (h : met → x ≤ level) :
    let d := deadlineCounts x level packet met
    d.impossible + d.openLoss + d.openDelay = (!met).toNat := by
  cases met with
  | true =>
    have hlt : AlgScalar.lt level x = false := decide_eq_false (not_lt.mpr (h rfl))
    simp [deadlineCounts, hlt]
  | false =>
    cases packet <;> simp only [deadlineCounts] <;> split <;> rfl

private theorem deadlineBlocks_eq (B : Finset ℕ) {b : ℕ} (hb : b ∈ B) :
    let d := deadlineBlocks dep la c hk r p b
    d.impossible + d.openLoss + d.openDelay =
      (senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r) b).toNat := by
  let level := physicalPrice dep la c hk p r b
  have he : handoverPrice dep la c hk p r B b = some level := ite_eq_left hb
  dsimp only [deadlineBlocks, senderLate]
  rw [he, Option.any_some]
  exact deadlineCounts_total _ _ _ _ (minimumGridDelay_le dep la c r p)

/-- Signed request corrections convert nominal deadline misses back to
the schedule charge. A forced grid miss need not cost a playback sample. -/
def deadlineCharge : ℝ :=
  let B := handoversBefore dep p T
  let d := deadlineBlocks dep la c hk r p
  ((AlgConfig.ofDeployment dep).capBlock : ℝ) * (↑((∑ b ∈ B, (d b).impossible) +
    (∑ b ∈ B, (d b).openLoss) + (∑ b ∈ B, (d b).openDelay) : ℕ) : ℝ) +
    speakerAdjustment dep la c hk p r B (range (Nat.find (unifiedWorld_output_exists dep p T r)))

theorem deadlineCharge_eq :
    deadlineCharge dep la c hk r T p =
      ((∑ k ∈ range (Nat.find (unifiedWorld_output_exists dep p T r)),
        scheduledMaximum dep la c hk p r k : ℕ) : ℝ) := by
  rw [scheduled_sum dep la c hk p r (handoversBefore dep p T)]
  dsimp only [deadlineCharge]
  rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl
    (fun _ hb => deadlineBlocks_eq dep la c hk r p (handoversBefore dep p T) hb)]

theorem accrued_scheduled_eq_deadlines :
    (unifiedWorld dep p).accruedOutputs (fun r k => scheduledMaximum dep la c hk p r k) T =
      (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (deadlineCharge dep la c hk r T p) := by
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  simp only [deadlineCharge_eq, ENNReal.ofReal_natCast]
  simp only [Nat.cast_sum]

/-- Full-prior bound with the deadline misses split by physical feasibility.
The two remaining terms depend on the realized packet and repair history. -/
theorem unifiedTightSolution_longRun_missed_deadlines :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      longRun fun t => ∫⁻ p : UnifiedSpace H R,
        (R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (deadlineCharge dep la c hk r t p) ∂unifiedMeasure := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans_eq ?_
  unfold inputRate
  exact congrArg longRun (funext fun t => lintegral_congr
    (accrued_scheduled_eq_deadlines dep la c hk t))

section OtherCosts

/-- The other four charges on the actual closed-loop playback. The
controller still makes every decision with all five weights. -/
def nonMissPrefix (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  c.sync * w.accruedFrames (w.syncCost f) T
    + c.latency * w.accruedFrames (w.latencyCost f) T
    + c.tracking * w.accruedFrames (w.trackingCost f) T
    + c.roughness * w.accruedOutputs (w.roughnessCost f) T

open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld
  measurable_accruedCost_of_world) in
theorem measurable_nonMissPrefix (kn : TightKnobs ℝ) :
    Measurable (nonMissPrefix dep la c T · kn) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  simpa only [World.accruedCost, ENNReal.coe_zero, zero_mul, add_zero, nonMissPrefix] using
    (measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la {c with missed := 0} T)

end OtherCosts

/-- Joint prefix charge in the five original units. Keep the deadline
split and signed correction on the same path as all four other costs. -/
def schedulePrefix : ℝ≥0∞ :=
  nonMissPrefix dep la c T p kn +
    c.missed * ((R : ℝ≥0∞)⁻¹ * ∑ r, ENNReal.ofReal (deadlineCharge dep la c hk r T p))

private theorem missed_le_scheduled :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T ≤
      w.accruedOutputs (fun r k => scheduledMaximum dep la c hk p r k) T := by
  intro w f
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right (sum_le_sum fun r _ => sum_le_sum fun k _ => Nat.cast_le.mpr ?_) _
  refine (missedAt_block_bounds dep la c hk p r k).2.trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (outputService_le_scheduled dep la c hk p r k) _) _

theorem accruedCost_le_schedulePrefix :
    let w := unifiedWorld dep p
    w.accruedCost ((unifiedTightSolution dep la c kn).plays w la) c T ≤
      schedulePrefix dep la c hk T p := by
  intro w
  have hm := missed_le_scheduled dep la c hk T p
  dsimp only [World.accruedCost, schedulePrefix, nonMissPrefix]
  rw [← accrued_scheduled_eq_deadlines dep la c hk T p]
  exact add_le_add le_rfl (mul_le_mul_right hm _)

/-- One expectation and one limsup, without summing worst-case rates
from different horizons. -/
def scheduleRate : ℝ≥0∞ :=
  longRun fun t => ∫⁻ p, schedulePrefix dep la c hk t p ∂unifiedMeasure

theorem unifiedTightSolution_avgExpectedCost_le_schedule :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      scheduleRate dep la c hk := by
  unfold CodedSolution.avgExpectedCost scheduleRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (lintegral_mono (accruedCost_le_schedulePrefix dep la c hk t)) _)

/-- Unconditional comparison to any admissible transport at the same
speed and budget. The two bounds are still prior integrals. This does
not certify a finite numerical ratio or exclude silence. -/
theorem unifiedTightSolution_excess_le_schedule_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    scheduleRate dep la c hk - Arrival.arrivalFloor dep la c kn.speedBound :=
  tsub_le_tsub (unifiedTightSolution_avgExpectedCost_le_schedule dep la c hk)
    (Arrival.arrivalFloor_le_leastExpectedCost dep la τ c
      hk.speedBound_nonneg hk.speedBound_lt_one hτ)

/-- Charge the sender's ranking, fee and restriction terms together with
request corrections and the other four costs on the same playback path. -/
def commitmentPrefix (lo hi N : ℕ) (charge : CommitmentCharge → ℝ := CommitmentCharge.actual) :
    ℝ≥0∞ :=
  nonMissPrefix dep la c T p kn +
    c.missed * commitmentOutputs dep la c hk T p lo hi N charge

theorem schedulePrefix_le_commitmentPrefix (lo hi N : ℕ) :
    schedulePrefix dep la c hk T p ≤ commitmentPrefix dep la c hk T p lo hi N := by
  unfold schedulePrefix commitmentPrefix
  rw [← accrued_scheduled_eq_deadlines dep la c hk T p]
  exact add_le_add le_rfl (mul_le_mul_right
    (scheduled_le_commitmentOutputs dep la c hk T p lo hi N) _)

/-- Compare all five objectives in one prior integral. The cutoffs can
depend on the path. Realized offer losses, actual requests and
non-miss costs still have to be integrated to obtain numerical bounds. -/
theorem unifiedTightSolution_excess_le_commitments_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (lo hi N : Time → UnifiedSpace H R → ℕ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) ∂unifiedMeasure) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  refine (unifiedTightSolution_excess_le_schedule_sub_arrival dep la c hk τ hτ).trans
    (tsub_le_tsub ?_ le_rfl)
  unfold scheduleRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun q =>
      schedulePrefix_le_commitmentPrefix dep la c hk t q (lo t q) (hi t q) (N t q)) _)

/-- Preserve both comparisons through every physical correction and
the long-run prior integral. The cutoffs can depend on the full path. -/
theorem jointWaiting_rates (lo hi N : Time → UnifiedSpace H R → ℕ) :
    let rate (f : CommitmentCharge → ℝ) := longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) f ∂unifiedMeasure
    rate CommitmentCharge.actual ≤ rate CommitmentCharge.joint ∧
      rate CommitmentCharge.joint ≤ rate CommitmentCharge.waiting := by
  intro rate
  have mono (f g : CommitmentCharge → ℝ)
      (h : ∀ t q, commitmentOutputs dep la c hk t q (lo t q) (hi t q) (N t q) f ≤
        commitmentOutputs dep la c hk t q (lo t q) (hi t q) (N t q) g) : rate f ≤ rate g := by
    unfold rate longRun
    exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun q =>
        add_le_add le_rfl (mul_le_mul_right (h t q) _)) _)
  have h (t q) := commitmentOutputs_joint dep la c hk t q (lo t q) (hi t q) (N t q)
  exact ⟨mono _ _ (fun t q => (h t q).1),mono _ _ (fun t q => (h t q).2)⟩

/-- Replace the ceiling loss by the largest upward improvement on the
joint grid. Retain the new command's synchronization cost, the other
sender losses, startup and all request corrections under the full prior. -/
theorem unifiedTightSolution_excess_le_jointWaiting_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (lo hi N : Time → UnifiedSpace H R → ℕ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) CommitmentCharge.joint ∂unifiedMeasure) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  exact (unifiedTightSolution_excess_le_commitments_sub_arrival dep la c hk τ hτ lo hi N).trans
    (tsub_le_tsub (jointWaiting_rates dep la c hk lo hi N).1 le_rfl)

/-- Bound the forecast ceiling by the error on longer deadlines,
capped by the cost of waiting for them. Keep all five objectives,
startup and the physical request corrections in the full prior.
This does not assume calibrated forecasts or a successful playback rate. -/
theorem unifiedTightSolution_excess_le_waiting_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (lo hi N : Time → UnifiedSpace H R → ℕ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) CommitmentCharge.waiting ∂unifiedMeasure) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  exact (unifiedTightSolution_excess_le_jointWaiting_sub_arrival dep la c hk τ hτ lo hi N).trans
    (tsub_le_tsub (jointWaiting_rates dep la c hk lo hi N).2 le_rfl)

/-- Remove only the negative initial targets. Stale synchronization, missing
references, and every other reason for silence remain charged. -/
def recurringCommitmentPrefix (lo hi N : ℕ) : ℝ≥0∞ :=
  nonMissPrefix dep la c T p kn + c.missed *
    (commitmentOutputs dep la c hk T p lo hi N - startupOutputs dep la c hk T p)

section Startup

/-- The same removal on the actual playback path. This is a decomposition
of the cost after running the controller, with its original weights. -/
def recurringPlaybackPrefix : ℝ≥0∞ :=
  let w := unifiedWorld dep p
  let f := (unifiedTightSolution dep la c kn).plays w la
  nonMissPrefix dep la c T p kn + c.missed *
    (w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T - startupOutputs dep la c hk T p)

private theorem startup_le_missed :
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    startupOutputs dep la c hk T p ≤ w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T := by
  intro w f
  unfold startupOutputs World.accruedOutputs
  refine mul_le_mul_right (sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) _
  split
  · refine Nat.cast_le.mpr ?_
    have hm := (missedAt_input_bounds dep la c hk p r k).1
    unfold startupAt
    split
    · rename_i hs
      rw [hs] at hm
      exact hm
    · exact Nat.zero_le _
  · exact le_rfl

theorem accruedCost_eq_startup_add :
    let w := unifiedWorld dep p
    w.accruedCost ((unifiedTightSolution dep la c kn).plays w la) c T =
      c.missed * startupOutputs dep la c hk T p + recurringPlaybackPrefix dep la c hk T p := by
  intro w
  dsimp only [World.accruedCost, recurringPlaybackPrefix, nonMissPrefix]
  rw [add_left_comm (↑c.missed * startupOutputs dep la c hk T p),
    ← mul_add, add_tsub_cancel_of_le (startup_le_missed dep la c hk T p)]

end Startup

theorem recurringPlayback_le_commitment (lo hi N : ℕ) :
    recurringPlaybackPrefix dep la c hk T p ≤
      recurringCommitmentPrefix dep la c hk T p lo hi N := by
  exact add_le_add le_rfl (mul_le_mul_right (tsub_le_tsub
    ((missed_le_scheduled dep la c hk T p).trans
      (scheduled_le_commitmentOutputs dep la c hk T p lo hi N)) le_rfl) _)

/-- The menu comparison includes every startup debit. -/
theorem commitmentPrefix_eq_startup_add (lo hi N : ℕ) :
    commitmentPrefix dep la c hk T p lo hi N =
      c.missed * startupOutputs dep la c hk T p +
        recurringCommitmentPrefix dep la c hk T p lo hi N := by
  have h := (startup_le_missed dep la c hk T p).trans ((missed_le_scheduled dep la c hk T p).trans
    (scheduled_le_commitmentOutputs dep la c hk T p lo hi N))
  unfold recurringCommitmentPrefix commitmentPrefix
  rw [add_left_comm, ← mul_add, add_tsub_cancel_of_le h]

section StartupLimit

private theorem drop_startup {A B : Time → UnifiedSpace H R → ℝ≥0∞}
    (he : ∀ t q, A t q = c.missed * startupOutputs dep la c hk t q + B t q) :
    (longRun fun t => ∫⁻ q, A t q ∂unifiedMeasure) =
      longRun fun t => ∫⁻ q, B t q ∂unifiedMeasure := by
  refine le_antisymm ?_ ?_
  · have hfin := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := c.missed))
      (startupAllowance_finite dep la c kn)
    have h := longRun_le_mul_add (A := fun t => ∫⁻ q, A t q ∂unifiedMeasure)
      (B := fun t => ∫⁻ q, B t q ∂unifiedMeasure) hfin 1 (fun t => by
        rw [ENNReal.coe_one, one_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          ← lintegral_add_left (f := fun q => ↑c.missed * startupAllowance dep la c kn q)
            (measurable_const.mul (measurable_startupAllowance dep la c kn))]
        refine lintegral_mono fun q => ?_
        rw [he]
        exact add_le_add (mul_le_mul_right (startupOutputs_le dep la c hk t q) _) le_rfl)
    rwa [ENNReal.coe_one, one_mul] at h
  · unfold longRun
    refine limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (lintegral_mono fun q => ?_) _)
    change B t q ≤ A t q
    rw [he]
    exact le_add_self

/-- Removing startup leaves the actual unconditional five-objective cost unchanged. -/
theorem unifiedTightSolution_avgExpectedCost_eq_recurring :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c =
      longRun fun t => ∫⁻ q, recurringPlaybackPrefix dep la c hk t q ∂unifiedMeasure :=
  drop_startup dep la c hk fun t q => accruedCost_eq_startup_add dep la c hk t q

end StartupLimit

/-- The full-prior long-run charge is unchanged by dropping startup, including
when the other terms are infinite. Only the dominating count needs measurability. -/
theorem commitmentRate_eq_recurring
    (lo hi N : Time → UnifiedSpace H R → ℕ) :
    (longRun fun t => ∫⁻ q, commitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) ∂unifiedMeasure) =
    (longRun fun t => ∫⁻ q, recurringCommitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) ∂unifiedMeasure) := by
  exact drop_startup dep la c hk fun t q =>
    commitmentPrefix_eq_startup_add dep la c hk t q (lo t q) (hi t q) (N t q)

/-- The unconditional five-cost comparison with the transient startup debit
removed. Its remaining rate and the arrival floor still require evaluation. -/
theorem unifiedTightSolution_excess_le_recurring_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ)
    (lo hi N : Time → UnifiedSpace H R → ℕ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => ∫⁻ q, recurringCommitmentPrefix dep la c hk t q
      (lo t q) (hi t q) (N t q) ∂unifiedMeasure) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  rw [unifiedTightSolution_avgExpectedCost_eq_recurring dep la c hk]
  refine tsub_le_tsub ?_ (Arrival.arrivalFloor_le_leastExpectedCost dep la τ c
    hk.speedBound_nonneg hk.speedBound_lt_one hτ)
  unfold longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (lintegral_mono fun q =>
      recurringPlayback_le_commitment dep la c hk t q (lo t q) (hi t q) (N t q)) _)

end Deadlines

section Playback
variable (p : UnifiedSpace H R)

/-- Debit every issued remote original. Local and unissued blocks
are charged only on a late receipt. Keep the signed difference between
the actual requests and one block per late handover. -/
def serviceDebit : ℝ :=
  let B := handoversBefore dep p T
  let price := handoverPrice dep la c hk p r B
  let ready := receiptReady dep la c kn p r
  ((AlgConfig.ofDeployment dep).capBlock : ℝ) * ((∑ b ∈ B,
    (remoteIssued dep la c hk r p b || senderLate price ready b).toNat : ℕ) : ℝ) +
    speakerAdjustment dep la c hk p r B (range (Nat.find (unifiedWorld_output_exists dep p T r)))

private theorem late_add_served_le (B : Finset ℕ) :
    let late := senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r)
    let sent := remoteIssued dep la c hk r p
    (∑ b ∈ B, (late b).toNat) + (∑ b ∈ B, (sent b &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat) ≤
      ∑ b ∈ B, (sent b || late b).toNat := by
  intro late sent
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  cases hs : sent b
  · simp
  cases hw : (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome
  · simpa using Bool.toNat_le (late b)
  have he : handoverPrice dep la c hk p r B b = some (physicalPrice dep la c hk p r b) :=
    ite_eq_left hb
  have h := wireRepair_ready dep la c p r hk hw
  simp [late,senderLate,he,h]

/-- The signed adjustment cannot make the debit negative. A realized
credit is subtracted only when the receiver really has the block. -/
theorem scheduled_add_served_le :
    ((∑ k ∈ range (Nat.find (unifiedWorld_output_exists dep p T r)),
      scheduledMaximum dep la c hk p r k : ℕ) : ℝ) + (servedFrames dep la c hk r T p : ℝ) ≤
        serviceDebit dep la c hk r T p := by
  let B := handoversBefore dep p T
  rw [scheduled_sum dep la c hk p r B,add_right_comm,servedFrames,Nat.cast_mul,← mul_add,
    ← Nat.cast_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (late_add_served_le dep la c hk r p B)) (Nat.cast_nonneg _)) _

private theorem served_le :
    servedFrames dep la c hk r T p ≤
      (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  refine Nat.mul_le_mul_left _ (le_trans ?_ (handovers_card_le dep T p))
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum fun b (_ : b ∈ handoversBefore dep p T) =>
      Bool.toNat_le (remoteIssued dep la c hk r p b &&
        (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome))

end Playback

section Prior

/-- Subtract the expected timely service from the expected debit.
The first integral retains endpoint counts and other playback causes. -/
def serviceCharge : ℝ≥0∞ :=
  (∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p ∂unifiedMeasure) -
  (∫⁻ p, roomMean (fun r p => averagedServiceFrames dep la c hk r T p) p ∂unifiedMeasure)

/-- Full-prior recovery credit in frames per speaker up to time T. -/
def expectedServiceBy (kind : ServiceKind) : ℝ≥0∞ :=
  ∫⁻ p, roomMean (fun r => serviceFramesBy dep la c hk r T kind) p ∂unifiedMeasure

/-- Full-prior credit from immediate and scheduled systematic copies
and requested retries. Only unrecovered histories
contribute, even when the same sender offers many copies. -/
def expectedCopies : ℝ≥0∞ :=
  let k := (tightParamsOfDeployment dep la c kn).fecK
  ∫⁻ p, roomMean (fun r p => (AlgConfig.ofDeployment dep).capBlock *
    ∑' b, ∑' j, ∑' q, if originalSelected dep la c hk r b j T p ∧ j < q ∧
      offered dep la c r b q kn p (b % k) ∧ ¬recoveredBefore dep la c hk r b q p
      then ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0) p ∂unifiedMeasure

theorem expectedServiceBy_copy :
    expectedServiceBy dep la c hk T .copy = expectedCopies dep la c hk T := by
  unfold expectedServiceBy expectedCopies
  refine lintegral_congr fun p => ?_
  rw [roomMean,roomMean]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  unfold serviceFramesBy
  refine congrArg (_ * ·) (tsum_congr fun b => tsum_congr fun j => tsum_congr fun q => ?_)
  by_cases ho : offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK)
  · rw [copy_credit_of_offered dep la c hk r T p b j q ho]
    simp only [ho, true_and]
  · by_cases hj : q ≤ j
    · simp [servicePart,serviceShare,serviceKind,hj,ho]
    by_cases hp : parityOffered dep la c r b q kn p
      <;> simp [servicePart,serviceShare,serviceKind,hj,hp,ho]

/-- Expected timely credit in frames per speaker before T by send event. -/
def expectedCopyFrames (kind : CopyKind) : ℝ≥0∞ :=
  ∫⁻ p, roomMean (fun r => copyFramesBy dep la c hk r T kind) p ∂unifiedMeasure

/-- Average the finite handover calculation over the full prior. -/
def immediateMean : ℝ≥0∞ :=
  ∫⁻ p, roomMean (fun r => immediateFrames dep la c hk r T) p ∂unifiedMeasure

/-- Exact unconditional credit for immediate copies in the missed-frame
bound. Each draw uses the finite batch and the same earlier recovery
test as the simulator, whether or not a full window fits. -/
theorem expectedCopyFrames_immediate :
    expectedCopyFrames dep la c hk T .immediate = immediateMean dep la c hk T := by
  unfold expectedCopyFrames immediateMean
  refine lintegral_congr fun p => ?_
  rw [roomMean, roomMean]
  exact congrArg (_ * ·) (sum_congr rfl fun r _ => copyFramesBy_immediate dep la c hk r T p)

theorem expectedCopies_split :
    expectedCopies dep la c hk T =
      expectedCopyFrames dep la c hk T .immediate + expectedCopyFrames dep la c hk T .scheduled +
        expectedCopyFrames dep la c hk T .requested := by
  rw [← expectedServiceBy_copy]
  unfold expectedServiceBy expectedCopyFrames
  have hm (i : CopyKind) := fun r => measurable_copyFramesBy dep la c hk r T i
  rw [lintegral_mean (fun r => measurable_serviceFramesBy dep la c hk r T .copy),
    lintegral_mean (hm .immediate), lintegral_mean (hm .scheduled), lintegral_mean (hm .requested),
    ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  rw [← lintegral_add_left (hm .immediate r),
    ← lintegral_add_right _ (hm .requested r)]
  exact lintegral_congr fun p => (copyFramesBy_add dep la c hk r T p).symm

/-- The full-prior parity term only samples histories one row short.
The deadline and the decision to send can both depend on earlier losses. -/
def expectedParity : ℝ≥0∞ :=
  let tp := tightParamsOfDeployment dep la c kn
  ∫⁻ p, roomMean (fun r p => (AlgConfig.ofDeployment dep).capBlock *
    ∑' b, ∑' j, ∑' q, if originalSelected dep la c hk r b j T p ∧ j < q ∧
      ∃ i, tp.fecK ≤ i ∧ offered dep la c r b q kn p i ∧
        oneShort tp.fecK tp.fecParities b i (fun z => decide (timelyBefore dep la c hk r b q p z))
      then ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0) p ∂unifiedMeasure

theorem expectedServiceBy_parity :
    expectedServiceBy dep la c hk T .parity = expectedParity dep la c hk T := by
  unfold expectedServiceBy expectedParity
  refine lintegral_congr fun p => ?_
  rw [roomMean,roomMean]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  unfold serviceFramesBy
  refine congrArg (_ * ·) (tsum_congr fun b => tsum_congr fun j => tsum_congr fun q => ?_)
  by_cases h : parityOffered dep la c r b q kn p
  · obtain ⟨i,hi,ho⟩ := h
    rw [parity_credit_of_offered dep la c hk r T p b j q i hi ho]
    congr 1
    apply propext
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun hs => ⟨i,hi,ho,hs⟩,?_⟩
    rintro ⟨z,_,hz,hs⟩
    exact (offered_unique dep la c r b q kn p hz ho) ▸ hs
  · symm
    refine (ite_eq_right fun ⟨_,_,i,hi,ho,_⟩ => h ⟨i,hi,ho⟩).trans ?_
    by_cases hj : q ≤ j
    · simp [servicePart,serviceShare,serviceKind,hj]
    by_cases ho : offered dep la c r b q kn p (b % (tightParamsOfDeployment dep la c kn).fecK)
      <;> simp [servicePart,serviceShare,serviceKind,hj,h,ho]

/-- Unconditional lower credit from the actual paced slots. The
cache, gate and frame authorization checks have all been discharged. -/
theorem pacedFrames_le_expectedParity :
    (∫⁻ p, roomMean (fun r => pacedFrames dep la c hk r T) p ∂unifiedMeasure) ≤
      expectedParity dep la c hk T := by
  rw [← expectedServiceBy_parity,expectedServiceBy]
  refine lintegral_mono fun p => ?_
  exact mul_le_mul_right (sum_le_sum fun r _ => pacedFrames_le dep la c hk r T p) _

/-- Each credit reduces the same unconditional charge. Take the expectations
before subtracting. A failed transmission can still have positive mass. -/
theorem serviceCharge_eq :
    let credit := expectedServiceBy dep la c hk T
    serviceCharge dep la c hk T =
      (∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p
        ∂unifiedMeasure) - credit .initial - credit .copy - credit .parity - credit .decode := by
  intro credit
  have hm (k : ServiceKind) := fun r => measurable_serviceFramesBy dep la c hk r T k
  unfold serviceCharge
  rw [← tsub_add_eq_tsub_tsub,← tsub_add_eq_tsub_tsub,← tsub_add_eq_tsub_tsub]
  apply congrArg (_ - ·)
  simp only [credit,expectedServiceBy]
  rw [lintegral_mean (fun r => measurable_averagedServiceFrames dep la c hk r T),
    lintegral_mean (hm .initial),lintegral_mean (hm .copy),lintegral_mean (hm .parity),
    lintegral_mean (hm .decode),← mul_add,← mul_add,← mul_add,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
  simp_rw [splitService dep la c hk r T]
  rw [lintegral_add_right _ (hm .decode r), lintegral_add_right _ (hm .parity r),
    lintegral_add_left (hm .initial r), add_assoc, add_assoc]

theorem playback_le_serviceCharge :
    (∫⁻ p, (unifiedWorld dep p).accruedOutputs
      (fun r k => scheduledMaximum dep la c hk p r k) T ∂unifiedMeasure) ≤
    serviceCharge dep la c hk T := by
  have he : (∫⁻ p, roomMean (fun r p => ↑(servedFrames dep la c hk r T p)) p ∂unifiedMeasure) =
      ∫⁻ p, roomMean (fun r p => averagedServiceFrames dep la c hk r T p) p ∂unifiedMeasure := by
    rw [lintegral_mean (fun r => measurable_servedFrames dep la c hk r T),
        lintegral_mean (fun r => measurable_averagedServiceFrames dep la c hk r T)]
    simp_rw [lintegral_servedFrames]
  rw [serviceCharge, ← he]
  apply ENNReal.le_sub_of_add_le_right (roomMean_finite (fun r p => served_le dep la c hk r T p))
  refine (le_lintegral_add _ _).trans (lintegral_mono fun p => ?_)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    roomMean, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (scheduled_add_served_le dep la c hk r T p))
  rw [← Nat.cast_add, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_sum]

/-- Missed frames per speaker per second under the full UnifiedWorld
law. No performance or independence hypotheses. The right side still
depends on the controller's prices, prefix rank and request process. -/
theorem unifiedTightSolution_longRun_missed_service :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤ longRun (serviceCharge dep la c hk) := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans ?_
  unfold inputRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (playback_le_serviceCharge dep la c hk t) _)

/-- Price originals, copies, parity and other systematic completions at their own send
times. Subtract their expectations before taking the common limsup
with the other four objectives. The debit includes the signed playback
adjustment, including local and unissued blocks. -/
def weightedServicePrefix : ℝ≥0∞ :=
  let credit := expectedServiceBy dep la c hk T
  let debit := ∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p
    ∂unifiedMeasure
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * (debit - credit .initial - immediateMean dep la c hk T -
      expectedCopyFrames dep la c hk T .scheduled - expectedCopyFrames dep la c hk T .requested -
      expectedParity dep la c hk T - credit .decode)

theorem schedulePrefix_le_weightedService :
    (∫⁻ p, schedulePrefix dep la c hk T p ∂unifiedMeasure) ≤
      weightedServicePrefix dep la c hk T := by
  unfold schedulePrefix weightedServicePrefix
  dsimp only
  rw [lintegral_add_left (measurable_nonMissPrefix dep la c T kn),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← expectedCopyFrames_immediate dep la c hk T,
    ← tsub_add_eq_tsub_tsub _ (expectedCopyFrames dep la c hk T .immediate)
      (expectedCopyFrames dep la c hk T .scheduled),
    ← tsub_add_eq_tsub_tsub _ _ (expectedCopyFrames dep la c hk T .requested),
    ← expectedCopies_split, ← expectedServiceBy_copy, ← expectedServiceBy_parity, ← serviceCharge_eq]
  simp_rw [← accrued_scheduled_eq_deadlines dep la c hk T]
  exact add_le_add le_rfl (mul_le_mul_right (playback_le_serviceCharge dep la c hk T) _)

/-- Full-prior comparison with separate expected delivery credits.
The expectations still depend on the adaptive send and playback histories. -/
theorem unifiedTightSolution_excess_le_service_sub_arrival {M : Type}
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    longRun (weightedServicePrefix dep la c hk) - Arrival.arrivalFloor dep la c kn.speedBound := by
  refine (unifiedTightSolution_excess_le_schedule_sub_arrival dep la c hk τ hτ).trans
    (tsub_le_tsub ?_ le_rfl)
  unfold scheduleRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (schedulePrefix_le_weightedService dep la c hk t) _)

/-- Keep all five objectives on the same prefix. The erasure threshold
partitions the loss calculation. It never changes the policy. -/
def weightedErasurePrefix (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * Erasure.charge dep la c hk T n

/-- Requested misses per speaker on the actual callback schedule. -/
theorem expected_missed_le_packetCharge :
    (∫⁻ p, (unifiedWorld dep p).accruedOutputs
      (fun r k => (missedAt ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la r) k :
        ℝ≥0∞)) T ∂unifiedMeasure) ≤ averagedPacketCharge dep la c hk T := by
  refine le_trans (lintegral_mono fun p => ?_) (playback_le_averagedPacketCharge dep la c hk T)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T)]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((sum_le_sum fun k _ => (missedAt_block_bounds dep la c hk p r k).2).trans
    (block_le_playback dep la c hk r T p))

/-- Use the true callback in the packet bound. The hardware-floor
schedule can count more misses than this charge covers. -/
theorem accruedCost_le_weightedErasure (n : ℕ)
    (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    (∫⁻ p, (unifiedWorld dep p).accruedCost
      ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la) c T ∂unifiedMeasure) ≤
      weightedErasurePrefix dep la c hk T n := by
  let missed (p : UnifiedSpace H R) :=
    let w := unifiedWorld dep p
    let f := (unifiedTightSolution dep la c kn).plays w la
    w.accruedOutputs (fun r k => (missedAt (f r) k : ℝ≥0∞)) T
  have he (p : UnifiedSpace H R) : (unifiedWorld dep p).accruedCost
      ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la) c T =
      nonMissPrefix dep la c T p kn + c.missed * missed p := by
    dsimp only [World.accruedCost, nonMissPrefix, missed]
  simp_rw [he]
  unfold weightedErasurePrefix
  rw [lintegral_add_left (measurable_nonMissPrefix dep la c T kn),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, Erasure.charge_eq dep la c hk T n hn]
  exact add_le_add le_rfl (mul_le_mul_right (expected_missed_le_packetCharge dep la c hk T) _)

theorem avgExpectedCost_le_erasure (n : ℕ)
    (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
      longRun fun t => weightedErasurePrefix dep la c hk t n := by
  unfold CodedSolution.avgExpectedCost longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (accruedCost_le_weightedErasure dep la c hk t n hn) _)

/-- Full-prior comparison for arbitrary topology and weights. The physical
curve integrates out the original packet draws. Timely rank, request and
non-miss terms still depend on the joint history of the adaptive run. -/
theorem unifiedTightSolution_excess_le_erasure_sub_arrival {M : Type}
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => weightedErasurePrefix dep la c hk t n) -
      Arrival.arrivalFloor dep la c kn.speedBound := by
  exact tsub_le_tsub (avgExpectedCost_le_erasure dep la c hk n hn)
    (Arrival.arrivalFloor_le_leastExpectedCost dep la τ c
    hk.speedBound_nonneg hk.speedBound_lt_one hτ)

/-- Stop counting successful repairs outside n. All physical costs and
credits that remain include both ends of the scored interval. -/
def weightedErasureCeiling (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * Erasure.ceilingCharge dep la c hk T n

/-- The cost of dropping those repairs is bounded by the missed-frame
price times a physical tail, without an assumption on the controller. -/
theorem weightedErasure_bounds (n : ℕ)
    (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    weightedErasurePrefix dep la c hk T n ≤ weightedErasureCeiling dep la c hk T n ∧
    weightedErasureCeiling dep la c hk T n ≤ weightedErasurePrefix dep la c hk T n +
      c.missed * Erasure.physicalTail dep la c T kn 0 n := by
  obtain ⟨hl,hu⟩ := Erasure.charge_bounds dep la c hk T n hn
  unfold weightedErasurePrefix weightedErasureCeiling
  rw [add_assoc,← mul_add]
  exact ⟨add_le_add le_rfl (mul_le_mul_right hl _),add_le_add le_rfl (mul_le_mul_right hu _)⟩

theorem unifiedTightSolution_excess_le_erasureCeiling_sub_arrival {M : Type}
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => weightedErasureCeiling dep la c hk t n) -
      Arrival.arrivalFloor dep la c kn.speedBound := by
  refine (unifiedTightSolution_excess_le_erasure_sub_arrival dep la c hk n hn τ hτ).trans
    (tsub_le_tsub ?_ le_rfl)
  unfold longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (weightedErasure_bounds dep la c hk t n hn).1 _)

/-- Same prefix for all five costs. The budget affects analysis only. -/
def weightedProtectionPrefix (e : ℝ) : ℝ≥0∞ :=
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * Protection.charge dep la c hk T e

/-- Exact excess over the erasure charge. The repair forecast and
the capped forecast need not agree on any one simulated run. -/
theorem weightedProtection_eq {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    weightedProtectionPrefix dep la c hk T e = weightedErasurePrefix dep la c hk T n +
      c.missed * Protection.omittedFrames dep la c hk T e := by
  rw [weightedProtectionPrefix,weightedErasurePrefix,Protection.charge_eq dep la c hk T he n hn,
    mul_add,add_assoc]

theorem weightedProtection_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    weightedErasurePrefix dep la c hk T n ≤ weightedProtectionPrefix dep la c hk T e ∧
    weightedProtectionPrefix dep la c hk T e ≤ weightedErasurePrefix dep la c hk T n +
      c.missed * (ENNReal.ofReal e * Protection.recoveredFrames dep la c hk T) := by
  obtain ⟨hl,hu⟩ := Protection.charge_bounds dep la c hk T he n hn
  unfold weightedErasurePrefix weightedProtectionPrefix
  rw [add_assoc,← mul_add]
  exact ⟨add_le_add le_rfl (mul_le_mul_right hl _),add_le_add le_rfl (mul_le_mul_right hu _)⟩

/-- An envelope on the rate of original losses, using only capture
speed. This is a worst-case scale for the truncation error. -/
theorem exposureRate_le :
    longRun (Erasure.exposure dep la c hk) ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  refine le_trans ?_ (Exposure.captureRate_le dep)
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (Erasure.exposure_le_capture dep la c hk t) _)

/-- The cost of early stopping is controlled by the rate of successful repairs.
The last inequality needs only the disruption part of the loss rate
and the two full-prior background caps. -/
theorem weightedProtection_rate_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    let base := longRun fun t => weightedErasurePrefix dep la c hk t n
    let approx := longRun fun t => weightedProtectionPrefix dep la c hk t e
    let width := c.missed * (ENNReal.ofReal e * longRun (Protection.recoveredFrames dep la c hk))
    base ≤ approx ∧ approx ≤ base + width ∧
    width ≤ c.missed * (ENNReal.ofReal e * Exposure.rateCap dep la c hk) := by
  intro base approx width
  have hr : longRun (Protection.recoveredFrames dep la c hk) ≤ longRun (Erasure.exposure dep la c hk) :=
    limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (Protection.recovered_le dep la c hk t) _)
  refine ⟨limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (weightedProtection_bounds dep la c hk t he n hn).1 _),?_,
    mul_le_mul_right (mul_le_mul_right (hr.trans (Exposure.rate_le dep la c hk)) _) _⟩
  let extra := fun t => (c.missed : ℝ≥0∞) * (ENNReal.ofReal e * Protection.recoveredFrames dep la c hk t)
  have hu : approx ≤ longRun fun t => weightedErasurePrefix dep la c hk t n + extra t :=
    limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (weightedProtection_bounds dep la c hk t he n hn).2 _)
  refine hu.trans ((Adaptive.Unified.longRun_add_le _ extra).trans (add_le_add le_rfl ?_))
  exact (Adaptive.Unified.longRun_const_mul_le ENNReal.coe_ne_top _).trans
    (mul_le_mul_right (Adaptive.Unified.longRun_const_mul_le ENNReal.ofReal_ne_top _) _)

theorem unifiedTightSolution_excess_le_protection_sub_arrival {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
    (longRun fun t => weightedProtectionPrefix dep la c hk t e) -
      Arrival.arrivalFloor dep la c kn.speedBound :=
  (unifiedTightSolution_excess_le_erasure_sub_arrival dep la c hk _ le_rfl τ hτ).trans
    (tsub_le_tsub (weightedProtection_rate_bounds dep la c hk he _ le_rfl).1 le_rfl)

def weightedThroughFor (e : ℝ) (count : Fin R → UnifiedSpace H R → ℕ) : ℝ≥0∞ :=
  (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * Protection.throughChargeFor dep la c hk T e count

/-- Same adaptive actions and stopping budget. Include the entire success
mass of the opportunity that first lowers the product to the budget. -/
def weightedThroughPrefix (e : ℝ) : ℝ≥0∞ :=
  weightedThroughFor dep la c hk T e (fun r p => playbackMaximum dep la c hk r T p)

theorem weightedThrough_eq {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    weightedThroughPrefix dep la c hk T e = weightedErasurePrefix dep la c hk T n +
      c.missed * Protection.laterFrames dep la c hk T e := by
  change (∫⁻ p, nonMissPrefix dep la c T p kn ∂unifiedMeasure) +
    c.missed * Protection.throughCharge dep la c hk T e = _
  rw [weightedErasurePrefix,Protection.throughCharge_eq dep la c hk T he n hn,
    mul_add,add_assoc]

/-- Exact saving in the upper charge, before any limit in time. -/
theorem weightedThrough_gain {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    weightedProtectionPrefix dep la c hk T e = weightedThroughPrefix dep la c hk T e +
      c.missed * Protection.crossingFrames dep la c hk T e := by
  rw [weightedProtection_eq dep la c hk T he _ le_rfl,weightedThrough_eq dep la c hk T he _ le_rfl,
    ← Protection.crossing_balance dep la c hk T he,mul_add,add_assoc]

/-- Both allowances need only the original loss exposure and credits
through the crossing. Take the minimum after averaging, on a common
interval. Subtracting separate upper limits would be unsound. -/
def throughAllowance (e : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Protection.stoppedBudget dep la c hk T e))
    (ENNReal.ofReal e * Erasure.exposure dep la c hk T - Protection.crossingFrames dep la c hk T e)

theorem throughAllowance_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    Protection.laterFrames dep la c hk T e ≤ throughAllowance dep la c hk T e ∧
    throughAllowance dep la c hk T e ≤ ENNReal.ofReal e * Erasure.exposure dep la c hk T := by
  refine ⟨le_min (Protection.laterFrames_le_stoppedBudget dep la c hk T he) ?_,
    (min_le_right ..).trans tsub_le_self⟩
  exact (Protection.laterFrames_le dep la c hk T he).trans
    (tsub_le_tsub (mul_le_mul_right (Protection.recovered_le dep la c hk T) _) le_rfl)

theorem weightedThrough_rate_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    let base := longRun fun t => weightedErasurePrefix dep la c hk t n
    let approx := longRun fun t => weightedThroughPrefix dep la c hk t e
    let width := c.missed * longRun (fun t => throughAllowance dep la c hk t e)
    base ≤ approx ∧ approx ≤ base + width ∧
      width ≤ c.missed * (ENNReal.ofReal e * Exposure.rateCap dep la c hk) := by
  intro base approx width
  have h (t : Time) := weightedThrough_eq dep la c hk t he n hn
  refine ⟨limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (le_self_add.trans_eq (h t).symm) _),?_,?_⟩
  · let extra := fun t => (c.missed : ℝ≥0∞) * throughAllowance dep la c hk t e
    have hu : approx ≤ longRun fun t => weightedErasurePrefix dep la c hk t n + extra t :=
      limsup_le_limsup (Eventually.of_forall fun t =>
        ENNReal.div_le_div_right ((h t).le.trans (add_le_add le_rfl
          (mul_le_mul_right (throughAllowance_bounds dep la c hk t he).1 _))) _)
    exact hu.trans ((Adaptive.Unified.longRun_add_le _ extra).trans
      (add_le_add le_rfl (Adaptive.Unified.longRun_const_mul_le ENNReal.coe_ne_top _)))
  · have hu : longRun (fun t => throughAllowance dep la c hk t e) ≤
        longRun (fun t => ENNReal.ofReal e * Erasure.exposure dep la c hk t) :=
      limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
        (throughAllowance_bounds dep la c hk t he).2 _)
    exact mul_le_mul_right (hu.trans
      ((Adaptive.Unified.longRun_const_mul_le ENNReal.ofReal_ne_top _).trans
        (mul_le_mul_right (Exposure.rate_le dep la c hk) _))) _

/-- Tightening the cutoff can only decrease the upper charge. This uses
the same adaptive history at both budgets. -/
theorem weightedThrough_rate_mono :
    MonotoneOn (fun e => longRun fun t => weightedThroughPrefix dep la c hk t e)
      (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  refine limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
  dsimp only
  rw [weightedThrough_eq dep la c hk t ha _ le_rfl,weightedThrough_eq dep la c hk t hb _ le_rfl]
  exact add_le_add le_rfl (mul_le_mul_right (Protection.laterFrames_mono dep la c hk t hab) _)

open scoped Topology in
/-- The limit is the full erasure bound. The comparison with an oracle
still contains the estimation, control and transport costs. -/
theorem weightedThrough_rate_tendsto (n : ℕ)
    (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    Tendsto (fun e => longRun fun t => weightedThroughPrefix dep la c hk t e)
      (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (longRun fun t => weightedErasurePrefix dep la c hk t n)) := by
  let base := longRun fun t => weightedErasurePrefix dep la c hk t n
  let a := Exposure.rateCap dep la c hk
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Exposure.rateCap_le dep la c hk)
  let f := 𝓝[Set.Icc (0 : ℝ) 1] 0
  have ht : Tendsto ENNReal.ofReal f (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ((ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1)))
  have hw : Tendsto (fun e => base + c.missed * (ENNReal.ofReal e * a)) f (𝓝 base) := by
    have h := ENNReal.Tendsto.mul_const ht (b := a) (Or.inr ha)
    have h' := ENNReal.Tendsto.const_mul h (a := (c.missed : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top)
    simpa only [zero_mul,mul_zero,add_zero] using (tendsto_const_nhds (x := base)).add h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun _ he =>
      (weightedThrough_rate_bounds dep la c hk he n hn).1
  · apply eventually_nhdsWithin_of_forall
    intro e he
    obtain ⟨_,hu,hw'⟩ := weightedThrough_rate_bounds dep la c hk he n hn
    exact hu.trans (add_le_add le_rfl hw')

/-- Full-prior comparison. The new rate cannot exceed the clipped one,
even when the two charges reach their upper limits on different prefixes. -/
theorem unifiedTightSolution_excess_le_through_sub_arrival {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let rate := longRun fun t => weightedThroughPrefix dep la c hk t e
    let floor := Arrival.arrivalFloor dep la c kn.speedBound
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ rate - floor ∧
    rate ≤ longRun fun t => weightedProtectionPrefix dep la c hk t e := by
  intro rate floor
  refine ⟨(unifiedTightSolution_excess_le_erasure_sub_arrival dep la c hk _ le_rfl τ hτ).trans
    (tsub_le_tsub (weightedThrough_rate_bounds dep la c hk he _ le_rfl).1 le_rfl),?_⟩
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (le_self_add.trans_eq (weightedThrough_gain dep la c hk t he).symm) _)

/-- Credit only parity rows that completed the rank after the product
reached the cutoff. Each mass already includes original loss and the
test against all earlier timely symbols. The crossing row is excluded.
This requires the later parity offers and their actual histories. -/
def laterParityFrames (e : ℝ) : ℝ≥0∞ :=
  Protection.bill dep fun r b j => ∑' q,
    ∫⁻ p, servicePart dep la c r b j q kn .parity (fun z =>
      recoveryMass dep la c hk r b T j q z -
        Protection.stoppedCredit dep la c hk r b T j e q z) p ∂unifiedMeasure

/-- Mask by the product *before* this packet, then select only a
parity transmission after the original. -/
def laterParityPart (b j q : ℕ) (e : ℝ) (f : UnifiedSpace H R → ℝ≥0∞) :=
  servicePart dep la c r b j q kn .parity (fun z =>
    if Protection.product dep la c hk r b T j q z ≤ e then f z else 0)

private theorem laterParityPart_mass (b j q : ℕ) (e : ℝ) (p : UnifiedSpace H R) :
    servicePart dep la c r b j q kn .parity (fun z =>
      recoveryMass dep la c hk r b T j q z -
        Protection.stoppedCredit dep la c hk r b T j e q z) p =
    laterParityPart dep la c hk r T b j q e (recoveryMass dep la c hk r b T j q) p := by
  simp only [laterParityPart, servicePart, Protection.stoppedCredit_eq]
  by_cases h : Protection.product dep la c hk r b T j q p ≤ e
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), tsub_zero]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), tsub_self]

/-- An authorized parity row contributes exactly its timely retry mass
on a lost original with rank one short and the cutoff already reached. -/
theorem laterParityPart_of_offered (p : UnifiedSpace H R) (b j q i : ℕ) (e : ℝ)
    (hi : (tightParamsOfDeployment dep la c kn).fecK ≤ i)
    (ho : offered dep la c r b q kn p i) :
    let tp := tightParamsOfDeployment dep la c kn
    laterParityPart dep la c hk r T b j q e (recoveryMass dep la c hk r b T j q) p =
      if j < q ∧ Protection.product dep la c hk r b T j q p ≤ e ∧
        slotLoss dep la c hk r b j T p = 1 ∧ oneShort tp.fecK tp.fecParities b i
          (fun z => decide (timelyBefore dep la c hk r b q p z)) then
        ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0 := by
  intro tp
  have hp : parityOffered dep la c r b q kn p := ⟨i,hi,ho⟩
  have h := pivotal_parity dep la c hk r p b q i hi ho
  dsimp only at h
  by_cases hj : j < q
  · simp only [laterParityPart, servicePart, serviceShare, serviceKind, Nat.not_le.mpr hj,
      hp, decide_true, ↓reduceIte, recoveryMass_eq, hj, true_and, h, tp]
    split <;> simp_all only [true_and, false_and, ↓reduceIte]
  · simp [laterParityPart, servicePart, serviceShare, serviceKind, Nat.le_of_not_gt hj, hj]

/-- The classification and the incoming product stay fixed while
integrating the two uniforms of q. No later feedback is frozen. -/
private theorem lintegral_laterParityPart (b j q : ℕ) (e : ℝ) :
    let part := laterParityPart dep la c hk r T b j q e
    (∫⁻ p, part (recoveryEvent dep la c hk r b T j q) p ∂unifiedMeasure) =
    ∫⁻ p, part (recoveryMass dep la c hk r b T j q) p ∂unifiedMeasure := by
  intro part
  by_cases hj : j < q
  · let event := recoveryEvent dep la c hk r b T j q
    have hm : Measurable (part event) :=
      measurable_servicePart dep la c r b j q kn .parity (Measurable.ite
        (measurableSet_le (Protection.product_meas dep la c hk r b T j q) measurable_const)
        (measurable_recoveryEvent ..) measurable_const)
    rw [← lintegral_avg (.pktDropU dep.sender (dep.host r) q) hm,
      ← lintegral_avg (.pktMacU dep.sender (dep.host r) q) (measurable_avg _ hm)]
    refine lintegral_congr fun p => ?_
    let z := redrawPacket p dep.sender (dep.host r) q
    simp only [recoveryMass, hj, ↓reduceIte]
    change (∫⁻ u, ∫⁻ v, part event (z u v) ∂unitUniform ∂unitUniform) =
      part (fun x => ∫⁻ u, ∫⁻ v, event (redrawPacket x dep.sender (dep.host r) q u v)
        ∂unitUniform ∂unitUniform) p
    have hp (u v : ℝ) : parityOffered dep la c r b q kn (z u v) ↔ parityOffered dep la c r b q kn p := by
      simp only [z, parityOffered, refreshed_offer]
    simp only [part, laterParityPart, servicePart, serviceShare, hp, z, refreshed_offer,
      Protection.product_fixed dep la c hk r b T j hj (Nat.le_succ q)]
    split_ifs <;> first | rfl | simp
  · simp only [recoveryMass, hj, ↓reduceIte]

/-- The full-prior gain can also be evaluated by counting actual first
repairs after the cutoff. That count uses the triggering row and its
receipt, without computing any later retry probabilities. -/
theorem laterParityFrames_eq_first (e : ℝ) :
    laterParityFrames dep la c hk T e = Protection.bill dep fun r b j => ∑' q,
      ∫⁻ p, laterParityPart dep la c hk r T b j q e
        (recoveryEvent dep la c hk r b T j q) p ∂unifiedMeasure := by
  unfold laterParityFrames
  refine congrArg (Protection.bill dep) ?_
  funext r b j
  refine tsum_congr fun q => ?_
  rw [lintegral_laterParityPart dep la c hk r T b j q e]
  exact lintegral_congr (laterParityPart_mass dep la c hk r T b j q e)

theorem laterParityFrames_le (e : ℝ) :
    laterParityFrames dep la c hk T e ≤ Protection.laterFrames dep la c hk T e := by
  unfold laterParityFrames Protection.laterFrames Protection.bill
  refine mul_le_mul_right (sum_le_sum fun r _ => mul_le_mul_right (tsum_le_tsum fun b =>
    tsum_le_tsum fun j => tsum_le_tsum fun q => lintegral_mono fun p => ?_) _) _
  simp only [servicePart, serviceShare]
  split
  · exact le_rfl
  · exact zero_le

def weightedParityFor (e : ℝ) (count : Fin R → UnifiedSpace H R → ℕ) : ℝ≥0∞ :=
  weightedThroughFor dep la c hk T e count - c.missed * laterParityFrames dep la c hk T e

/-- Evaluate the credit and debit on the same prefix, before taking
the long-run rate. No change to any action or other objective. -/
def weightedParityPrefix (e : ℝ) : ℝ≥0∞ :=
  weightedParityFor dep la c hk T e (fun r p => playbackMaximum dep la c hk r T p)

/-- Exact discrepancy from full repair accounting. The remaining
term consists only of mass omitted on non-parity transmissions. -/
theorem weightedParity_eq {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    weightedParityPrefix dep la c hk T e = weightedErasurePrefix dep la c hk T n +
      c.missed * (Protection.laterFrames dep la c hk T e - laterParityFrames dep la c hk T e) := by
  have h := laterParityFrames_le dep la c hk T e
  have hf := ne_top_of_le_ne_top (Erasure.exposure_finite dep la c hk T)
    (h.trans ((le_self_add.trans_eq (Protection.through_balance dep la c hk T he)).trans
      (Protection.recovered_le dep la c hk T)))
  change weightedThroughPrefix dep la c hk T e - c.missed * laterParityFrames dep la c hk T e = _
  apply ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hf)
  rw [weightedThrough_eq dep la c hk T he n hn, add_assoc, ← mul_add, tsub_add_cancel_of_le h]

theorem weightedParity_gain {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    weightedThroughPrefix dep la c hk T e = weightedParityPrefix dep la c hk T e +
      c.missed * laterParityFrames dep la c hk T e := by
  rw [weightedParity_eq dep la c hk T he _ le_rfl, weightedThrough_eq dep la c hk T he _ le_rfl,
    add_assoc, ← mul_add, tsub_add_cancel_of_le (laterParityFrames_le dep la c hk T e)]

/-- The remaining allowance deducts exactly the same credit. Only
expectations at the same horizon are subtracted. -/
def parityAllowance (e : ℝ) : ℝ≥0∞ :=
  throughAllowance dep la c hk T e - laterParityFrames dep la c hk T e

theorem weightedParity_rate_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    let base := longRun fun t => weightedErasurePrefix dep la c hk t n
    let rate := longRun fun t => weightedParityPrefix dep la c hk t e
    let width := c.missed * longRun (fun t => parityAllowance dep la c hk t e)
    base ≤ rate ∧ rate ≤ base + width ∧
      width ≤ c.missed * (ENNReal.ofReal e * Exposure.rateCap dep la c hk) := by
  intro base rate width
  have h (t : Time) := weightedParity_eq dep la c hk t he n hn
  refine ⟨limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (le_self_add.trans_eq (h t).symm) _), ?_, ?_⟩
  · let extra := fun t => (c.missed : ℝ≥0∞) * parityAllowance dep la c hk t e
    have hu : rate ≤ longRun fun t => weightedErasurePrefix dep la c hk t n + extra t :=
      limsup_le_limsup (Eventually.of_forall fun t =>
        ENNReal.div_le_div_right ((h t).le.trans (add_le_add le_rfl
          (mul_le_mul_right (tsub_le_tsub (throughAllowance_bounds dep la c hk t he).1 le_rfl) _))) _)
    exact hu.trans ((Adaptive.Unified.longRun_add_le _ extra).trans
      (add_le_add le_rfl (Adaptive.Unified.longRun_const_mul_le ENNReal.coe_ne_top _)))
  · refine le_trans ?_ (weightedThrough_rate_bounds dep la c hk he n hn).2.2
    exact mul_le_mul_right (limsup_le_limsup (Eventually.of_forall fun _ =>
      ENNReal.div_le_div_right tsub_le_self _)) _

open scoped Topology in
/-- A single sequence of finite-horizon calculations suffices. Any
deterministic cutoff tending to zero removes the entire truncation
term in the long-run charge, with no uniform-in-time assumption on
the controller or its recovery probabilities. -/
theorem weightedParity_rate_eq_of_tendsto (e : Time → ℝ)
    (he : ∀ᶠ t in atTop, e t ∈ Set.Icc (0 : ℝ) 1) (hz : Tendsto e atTop (𝓝 0))
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    (longRun fun t => weightedParityPrefix dep la c hk t (e t)) =
      longRun fun t => weightedErasurePrefix dep la c hk t n := by
  refine le_antisymm ?_ ?_
  · have hs : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem (mem_of_superset self_mem_nhdsWithin Set.Ioi_subset_Ici_self)
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
    have h := (weightedThrough_rate_tendsto dep la c hk n hn).mono_left (nhdsWithin_le_of_mem hs)
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin, hs] with a ha ha'
    have hpos : 0 < a := ha
    refine limsup_le_limsup ?_
    filter_upwards [he, hz.eventually (gt_mem_nhds hpos)] with t ht hta
    refine ENNReal.div_le_div_right (le_trans
      (le_self_add.trans_eq (weightedParity_gain dep la c hk t ht).symm) ?_) _
    rw [weightedThrough_eq dep la c hk t ht n hn, weightedThrough_eq dep la c hk t ha' n hn]
    exact add_le_add le_rfl (mul_le_mul_right
      (Protection.laterFrames_mono dep la c hk t (le_of_lt hta)) _)
  · refine limsup_le_limsup ?_
    filter_upwards [he] with t ht
    exact ENNReal.div_le_div_right
      (le_self_add.trans_eq (weightedParity_eq dep la c hk t ht n hn).symm) _

/-- The repair cutoff costs at most this explicit amount per second
even without evaluating the expected exposure of issued originals. -/
theorem weightedParity_rate_le_analytic {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : n ≤ (tightParamsOfDeployment dep la c kn).fecParities) :
    (longRun fun t => weightedParityPrefix dep la c hk t e) ≤
      (longRun fun t => weightedErasurePrefix dep la c hk t n) +
        c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep) := by
  obtain ⟨_,hr,hw⟩ := weightedParity_rate_bounds dep la c hk he n hn
  exact hr.trans (add_le_add le_rfl (hw.trans (mul_le_mul_right
    (mul_le_mul_right (Exposure.rateCap_le_analytic dep la c hk) _) _)))

/-- Unconditional comparison on the same adaptive run, including
parity credit beyond the stopping threshold. The last inequality
isolates the cost of truncation from all other sources of error. -/
theorem unifiedTightSolution_excess_le_parity_sub_arrival {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let rate := longRun fun t => weightedParityPrefix dep la c hk t e
    let floor := Arrival.arrivalFloor dep la c kn.speedBound
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ rate - floor ∧
    rate ≤ (longRun fun t => weightedThroughPrefix dep la c hk t e) ∧
    rate ≤ (longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities) +
      c.missed * (ENNReal.ofReal e * Exposure.rateCap dep la c hk) := by
  intro rate floor
  obtain ⟨hb,hr,hw⟩ := weightedParity_rate_bounds dep la c hk he _ le_rfl
  refine ⟨(unifiedTightSolution_excess_le_erasure_sub_arrival dep la c hk _ le_rfl τ hτ).trans
    (tsub_le_tsub hb le_rfl), ?_, hr.trans (add_le_add le_rfl hw)⟩
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (le_self_add.trans_eq (weightedParity_gain dep la c hk t he).symm) _)

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (staticSyncFactor staticOffsetSqUpper
  splitMomentCap productRttSqUpper midpointRttSqUpper truncatedRttSqUpper splitCredit
  meanSplitCredit)

/-- All-pair propagation cost before playback selection. The signed
remainder in the evaluator subtracts this random quantity even when
the pair did not play. Only its expectation appears here. -/
def priorStaticMean (kn : TightKnobs ℝ) : ℝ≥0∞ :=
  ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (TraceObjectives.frameCosts (Array.ofFn fun r =>
    some (traceOffset dep.sender (dep.host r) (syncBaseRttGate dep la c kn) p)) 0 0 1).1
    ∂unifiedMeasure

def priorStaticCap (kn : TightKnobs ℝ) (pairs : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
    ENNReal.ofReal (staticOffsetSqUpper Real.pi (syncBaseRttGate dep la c kn) pairs)

/-- Vary only the frame counts charged to playback, keeping the
controller, the complete packet history and all other prices fixed. -/
def weightedParityStaticFor (e : ℝ) (pairs : ℕ) (count : Fin R → UnifiedSpace H R → ℕ) : ℝ≥0∞ :=
  weightedParityFor dep la c hk T e count +
    c.sync * priorStaticCap dep la c kn pairs * ENNReal.ofReal T -
    c.sync * priorStaticMean dep la c kn * ENNReal.ofReal T

/-- The deterministic term is paid once. The subtraction is *after*
integration so there is no truncation of negative sample differences. -/
def weightedParityStaticPrefix (e : ℝ) (pairs : ℕ) : ℝ≥0∞ :=
  weightedParityStaticFor dep la c hk T e pairs (fun r p => playbackMaximum dep la c hk r T p)

/-- The credit survives both signed subtractions in the packet bound.
This comparison holds at every horizon, including when a weight is zero. -/
theorem weightedParityStatic_le_rounded (e : ℝ) (pairs : ℕ) :
    weightedParityStaticPrefix dep la c hk T e pairs ≤
      weightedParityStaticFor dep la c hk T e pairs (fun r p => roundedPlayback dep la c hk r T p) := by
  have h : (fun r p => playbackMaximum dep la c hk r T p) ≤
      (fun r p => roundedPlayback dep la c hk r T p) := fun _ _ => Nat.sub_le _ _
  exact tsub_le_tsub (add_le_add (tsub_le_tsub (add_le_add le_rfl (mul_le_mul_right
    (Protection.throughChargeFor_mono dep la c hk T e h) _)) le_rfl) le_rfl) le_rfl

/-- Compare rates directly. Subtracting a separate limsup of the
refund could overstate the gain if the maximizing horizons differ. -/
theorem parityStatic_gap_le_rounded (e : ℝ) (pairs : ℕ) :
    (longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs) -
      Arrival.arrivalFloor dep la c kn.speedBound ≤
    (longRun fun t => weightedParityStaticFor dep la c hk t e pairs
      (fun r p => roundedPlayback dep la c hk r t p)) -
        Arrival.arrivalFloor dep la c kn.speedBound := by
  refine tsub_le_tsub ?_ le_rfl
  unfold longRun
  exact limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
    (weightedParityStatic_le_rounded dep la c hk t e pairs) _)

theorem weightedParityStatic_eq (e : ℝ) (pairs : ℕ) :
    weightedParityStaticPrefix dep la c hk T e pairs =
      weightedParityPrefix dep la c hk T e +
        c.sync * (priorStaticCap dep la c kn pairs - priorStaticMean dep la c kn) *
          ENNReal.ofReal T := by
  have h : priorStaticMean dep la c kn ≤ priorStaticCap dep la c kn pairs := by
    simp only [priorStaticMean, frameCosts_staticSyncEnvelope]
    exact staticSyncEnvelope_le_kernel dep (syncBaseRttGate_pos dep la c hk) pairs
  have hf := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  change weightedParityPrefix dep la c hk T e +
    c.sync * priorStaticCap dep la c kn pairs * ENNReal.ofReal T -
    c.sync * priorStaticMean dep la c kn * ENNReal.ofReal T = _
  apply ENNReal.sub_eq_of_eq_add
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf) ENNReal.ofReal_ne_top)
  rw [add_assoc, ← add_mul, ← mul_add, tsub_add_cancel_of_le h]

/-- Exact price of using a deterministic propagation bound. There
is no independence assumption between the two prefix terms. -/
theorem weightedParityStatic_rate_eq (e : ℝ) (pairs : ℕ) :
    (longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs) =
      (longRun fun t => weightedParityPrefix dep la c hk t e) +
        c.sync * (priorStaticCap dep la c kn pairs - priorStaticMean dep la c kn) := by
  unfold longRun
  rw [← limsup_add_const atTop _ _ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))]
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [weightedParityStatic_eq, ENNReal.add_div,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]

private theorem static_rate_reduction (e : ℝ) (pairs : ℕ) (saved previous : ℝ)
    (hs : 0 ≤ saved)
    (he : staticOffsetSqUpper Real.pi (syncBaseRttGate dep la c kn) pairs + saved = previous) :
    let factor := ENNReal.ofReal (staticSyncFactor dep.sender dep.host)
    let charge := longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs
    let oldCharge := (longRun fun t => weightedParityPrefix dep la c hk t e) +
      c.sync * (factor * ENNReal.ofReal previous - priorStaticMean dep la c kn)
    let price := c.sync * (factor * ENNReal.ofReal saved)
    let floor := Arrival.arrivalFloor dep la c kn.speedBound
    charge + price = oldCharge ∧ charge - floor = oldCharge - floor - price := by
  intro factor charge oldCharge price floor
  suffices h : charge + price = oldCharge by
    have ht : price ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    exact ⟨h, by rw [← h, tsub_right_comm, ENNReal.add_sub_cancel_right ht]⟩
  have hp : priorStaticMean dep la c kn ≤ priorStaticCap dep la c kn pairs := by
    simp only [priorStaticMean, frameCosts_staticSyncEnvelope]
    exact staticSyncEnvelope_le_kernel dep (syncBaseRttGate_pos dep la c hk) pairs
  have hf := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hp
  unfold charge price oldCharge
  rw [weightedParityStatic_rate_eq, add_assoc, ← mul_add]
  congr 2
  symm
  apply ENNReal.sub_eq_of_eq_add hf
  rw [add_right_comm, tsub_add_cancel_of_le hp, ← he,
    ENNReal.ofReal_add (staticOffsetSqUpper_nonneg _ _) hs, mul_add]
  rfl

/-- Recover the previous long-run charge by adding exactly the price
of the extra admitted propagation moment. The controller, cutoff, arrival
floor and numerical precision stay fixed. No finiteness of the full
long-run charge is needed. After the floor, the reduction uses
truncated subtraction, including when the old gap is zero. -/
theorem weightedParityStatic_rate_saving (hnet : ∃ r, dep.host r ≠ dep.sender)
    (e : ℝ) (pairs : ℕ) :
    let b := syncBaseRttGate dep la c kn
    let factor := ENNReal.ofReal (staticSyncFactor dep.sender dep.host)
    let saved := splitMomentCap WorldPrior.splitCap * max 0
      (productRttSqUpper Real.pi b pairs - midpointRttSqUpper Real.pi b pairs)
    let previous := splitMomentCap WorldPrior.splitCap * productRttSqUpper Real.pi b pairs -
      splitCredit Real.pi b pairs
    let charge := longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs
    let oldCharge := (longRun fun t => weightedParityPrefix dep la c hk t e) +
      c.sync * (factor * ENNReal.ofReal previous - priorStaticMean dep la c kn)
    let price := c.sync * (factor * ENNReal.ofReal saved)
    let floor := Arrival.arrivalFloor dep la c kn.speedBound
    charge + price = oldCharge ∧ charge - floor = oldCharge - floor - price := by
  exact static_rate_reduction dep la c hk e pairs _ _
    (mul_nonneg (splitMomentCap_nonneg _) (le_max_left ..))
    (staticOffsetSqUpper_saving dep hnet (syncBaseRttGate_pos dep la c hk) pairs)

/-- Long-run reduction from short routes at the same cutoff and precision.
Both charges use the same truncated second moment. The equality after
subtracting the arrival floor also applies to a zero or infinite gap. -/
theorem weightedParityStatic_rate_shortRtt (hnet : ∃ r, dep.host r ≠ dep.sender)
    (e : ℝ) (pairs : ℕ) :
    let b := syncBaseRttGate dep la c kn
    let factor := ENNReal.ofReal (staticSyncFactor dep.sender dep.host)
    let saved := splitCredit Real.pi b pairs - meanSplitCredit Real.pi b pairs
    let previous := splitMomentCap WorldPrior.splitCap * truncatedRttSqUpper Real.pi b pairs -
      meanSplitCredit Real.pi b pairs
    let charge := longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs
    let oldCharge := (longRun fun t => weightedParityPrefix dep la c hk t e) +
      c.sync * (factor * ENNReal.ofReal previous - priorStaticMean dep la c kn)
    let price := c.sync * (factor * ENNReal.ofReal saved)
    let floor := Arrival.arrivalFloor dep la c kn.speedBound
    charge + price = oldCharge ∧ charge - floor = oldCharge - floor - price := by
  exact static_rate_reduction dep la c hk e pairs _ _
    (splitCredit_gain_nonneg _ _)
    (staticOffsetSqUpper_mean_saving dep hnet (syncBaseRttGate_pos dep la c hk) pairs)

/-- Full-prior comparison for the adjusted charge. Its Monte Carlo
estimate at one horizon does not bound the long-run expectation. -/
theorem unifiedTightSolution_excess_le_parityStatic_sub_arrival {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
        (longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs) -
          Arrival.arrivalFloor dep la c kn.speedBound := by
  rw [weightedParityStatic_rate_eq]
  exact (unifiedTightSolution_excess_le_parity_sub_arrival dep la c hk he τ hτ).1.trans
    (tsub_le_tsub le_self_add le_rfl)

section CaptureOrigin

omit [Fintype H] in
/-- At the capture origin the entire five-objective bill is known, even
for a competing policy that can anticipate every future disturbance. -/
theorem accruedCost_zero_eq_preCaptureCost {M : Type} (p : UnifiedSpace H R)
    (τ : CodedSolution H R M)
    (hstar : τ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender) :
    let w := unifiedWorld dep p
    w.accruedCost (τ.plays w la) c 0 = preCaptureCost dep c p := by
  intro w
  let f := τ.plays w la
  have h0 : w.source.capture 0 = 0 :=
    Unisono.Solutions.Adaptive.Unified.unifiedWorld_capture_zero dep p
  have hc (g : ℕ → ℝ≥0∞) : w.accruedFrames g 0 = 0 := by
    unfold World.accruedFrames
    refine (tsum_congr (g := fun _ => 0) fun k => ite_eq_right (not_lt_of_ge ?_)).trans tsum_zero
    exact h0.ge.trans (w.source.capture_strictMono.monotone (Nat.zero_le _))
  have he (g g' : Fin R → ℕ → ℝ≥0∞)
      (h : ∀ r k, f r k = none → g r k = g' r k) :
      w.accruedOutputs g 0 = w.accruedOutputs g' 0 := by
    unfold World.accruedOutputs
    congr 1
    refine sum_congr rfl fun r _ => tsum_congr fun k => ?_
    split
    · rename_i hk
      exact h r k (Arrival.plays_none_before_capture dep p la r τ hstar hk)
    · rfl
  have hz : w.accruedOutputs (fun _ _ => 0) 0 = 0 := by simp [World.accruedOutputs]
  have hr := he (w.roughnessCost f) (fun _ _ => 0) (fun r k h => by
    simp [World.roughnessCost, World.speed, h])
  have hm := he (fun r k => (missedAt (f r) k : ℝ≥0∞)) (fun _ _ => 1)
    (fun r k h => by rw [missedAt_of_none h, Nat.cast_one])
  change w.accruedCost f c 0 = _
  rw [World.accruedCost, hc, hc, hc, hr, hm, hz]
  simp only [mul_zero, zero_add, add_zero]
  rfl

/-- Expected cost on [0,T), with the debit removed on each path before
integration. This convention also works for infinite expected cost. -/
def expectedFromZero {M : Type} (τ : CodedSolution H R M) : ℝ≥0∞ :=
  ∫⁻ p, (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T -
    preCaptureCost dep c p ∂unifiedMeasure

omit [Fintype H] in
theorem expected_prefix_eq {M : Type} (hT : 0 ≤ T) (τ : CodedSolution H R M)
    (hstar : τ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender) :
    (∫⁻ p, (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T
      ∂unifiedMeasure) = preCaptureMean dep c + expectedFromZero dep la c T τ := by
  unfold expectedFromZero preCaptureMean
  rw [← lintegral_add_left (measurable_preCaptureCost dep c)]
  refine lintegral_congr fun p => (add_tsub_cancel_of_le ?_).symm
  rw [← accruedCost_zero_eq_preCaptureCost dep la c p τ hstar]
  exact (unifiedWorld dep p).accruedCost_monotone _ _ hT

omit [Fintype H] in
/-- Exact cancellation at every horizon against every competing transport.
No speed, delivery, tracking or finite-cost premise on the adaptive policy. -/
theorem unifiedTightSolution_prefix_excess_eq_fromZero {M : Type} (kn : TightKnobs ℝ)
    (hT : 0 ≤ T) (τ : CodedSolution H R M)
    (hstar : τ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender) :
    let σ := unifiedTightSolution dep la c kn
    (∫⁻ p, (unifiedWorld dep p).accruedCost (σ.plays (unifiedWorld dep p) la) c T ∂unifiedMeasure) -
      (∫⁻ p, (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) la) c T ∂unifiedMeasure) =
    expectedFromZero dep la c T σ - expectedFromZero dep la c T τ := by
  intro σ
  rw [expected_prefix_eq dep la c T hT σ (unifiedTightSolution_carriesFrames dep la c kn),
    expected_prefix_eq dep la c T hT τ hstar]
  have h (x y z : ℝ≥0∞) :
      preCaptureMean dep c + x - (preCaptureMean dep c + y) ≤ z ↔ x - y ≤ z := by
    rw [tsub_le_iff_left, tsub_le_iff_left, add_assoc,
      ENNReal.add_le_add_iff_left (preCaptureMean_ne_top dep c)]
  exact le_antisymm ((h _ _ _).mpr le_rfl) ((h _ _ _).mp le_rfl)

/-- Clip only after removing the common cost. Subtracting it from
a clipped rate could discard part of a valid lower bound. -/
def arrivalRateFromZero (u : ℝ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
    ((Arrival.prefixCharge dep p la c T u - preCaptureCost dep c p) / ENNReal.ofReal T)

omit [Fintype H] in
theorem arrivalRateFromZero_le {M : Type} (p : UnifiedSpace H R) (τ : CodedSolution H R M)
    (hstar : τ.CarriesFramesOn fun i j => i = dep.sender ∨ j = dep.sender)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hs : τ.WithinStep (unifiedWorld dep p) la u) :
    let w := unifiedWorld dep p
    let f := τ.plays w la
    arrivalRateFromZero dep la c T u p ≤
      (w.accruedCost f c T - w.accruedCost f c 0) / ENNReal.ofReal T := by
  dsimp only
  rw [accruedCost_zero_eq_preCaptureCost dep la c p τ hstar]
  exact min_le_of_right_le (ENNReal.div_le_div_right (tsub_le_tsub
    (Arrival.prefixCharge_le dep p la τ hstar c T hu hu' hs) le_rfl) _)

omit pop support in
private theorem rate_refund (cap charge debit t : ℝ≥0∞) :
    min cap (charge / t) ≤ debit / t + min cap ((charge - debit) / t) := by
  rcases le_total cap ((charge - debit) / t) with h | h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans le_add_self
  rw [min_eq_right h, ← ENNReal.add_div]
  exact (min_le_right ..).trans (ENNReal.div_le_div_right le_add_tsub _)

omit [Fintype H] in
private theorem expected_rate_refund (cap : ℝ≥0∞) (charge : UnifiedSpace H R → ℝ≥0∞) :
    (∫⁻ p, min cap (charge p / ENNReal.ofReal T) ∂unifiedMeasure) ≤
      preCaptureMean dep c / ENNReal.ofReal T +
        ∫⁻ p, min cap ((charge p - preCaptureCost dep c p) / ENNReal.ofReal T) ∂unifiedMeasure := by
  unfold preCaptureMean
  simp only [div_eq_mul_inv]
  rw [← lintegral_mul_const _ (measurable_preCaptureCost dep c),
    ← lintegral_add_left ((measurable_preCaptureCost dep c).mul_const _)]
  exact lintegral_mono fun p => rate_refund _ _ _ _

open scoped Topology in
omit [Fintype H] in
private theorem floor_refund_eq (cap : ℝ≥0∞) (charge : ℕ → UnifiedSpace H R → ℝ≥0∞) :
    limsup (fun n => ∫⁻ p, min cap ((charge n p - preCaptureCost dep c p) /
      ENNReal.ofReal ((n : ℝ)+1)) ∂unifiedMeasure) atTop =
    limsup (fun n => ∫⁻ p, min cap (charge n p / ENNReal.ofReal ((n : ℝ)+1))
      ∂unifiedMeasure) atTop := by
  refine le_antisymm (limsup_le_limsup (Eventually.of_forall fun _ =>
    lintegral_mono fun _ => min_le_min le_rfl (ENNReal.div_le_div_right tsub_le_self _))) ?_
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => preCaptureMean dep c / ENNReal.ofReal ((n : ℝ)+1))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp ht)
      (Or.inr (preCaptureMean_ne_top dep c))
  refine (limsup_le_limsup (Eventually.of_forall fun n : ℕ =>
    expected_rate_refund dep c ((n : ℝ)+1) cap (charge n))).trans ?_
  refine (limsup_add_le_of_nat _ _).trans ?_
  rw [h0.limsup_eq, zero_add]

omit [Fintype H] in
/-- Removing the common pre-capture payment before clipping preserves
the arrival lower bound in the limit for every supported population. -/
theorem arrivalLimitFromZero_eq (u : ℝ) :
    (limsup (fun n : ℕ => ∫⁻ p, arrivalRateFromZero dep la c ((n : ℝ)+1) u p
      ∂unifiedMeasure) atTop) = Arrival.arrivalLimit dep la c u :=
  floor_refund_eq dep c _ fun n p => Arrival.prefixCharge dep p la c ((n : ℝ)+1) u

end CaptureOrigin

def arrivalFloorFromZero (u : ℝ) : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u)
    (limsup (fun n : ℕ => ∫⁻ p, arrivalRateFromZero dep la c ((n : ℝ)+1) u p
      ∂unifiedMeasure) atTop)

omit [Fintype H] in
theorem arrivalFloorFromZero_eq (u : ℝ) :
    arrivalFloorFromZero dep la c u = Arrival.arrivalFloor dep la c u := by
  unfold arrivalFloorFromZero Arrival.arrivalFloor
  rw [arrivalLimitFromZero_eq]

/-- The evaluator removes pre-capture misses from every path after
combining all witnesses, before applying the maximum rate. -/
def scanFloorFromZero {u : ℝ} (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c u R)
    (grid : Option ℕ) : ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u)
    (limsup (fun n : ℕ => ∫⁻ p, min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
      (((book p n).amount dep la p ((n : ℝ)+1) grid - preCaptureCost dep c p) /
        ENNReal.ofReal ((n : ℝ)+1)) ∂unifiedMeasure) atTop)

omit [Fintype H] in
theorem scanFloorFromZero_eq {u : ℝ} (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c u R)
    (grid : Option ℕ) :
    scanFloorFromZero dep la c book grid = Arrival.scanFloor dep la book grid := by
  unfold scanFloorFromZero Arrival.scanFloor
  congr 1
  exact floor_refund_eq dep c _ fun n p => (book p n).amount dep la p ((n : ℝ)+1) grid

section PriceFromZero

/-- Expected deadline price on the scored interval. Refund the common
pre-capture cost on each path before clipping the price per second. -/
def settledRateFromZero {u : ℝ} (book : UnifiedSpace H R → Arrival.DeadlineScan c u R) :
    ℝ≥0∞ :=
  ∫⁻ p, min (ENNReal.ofReal (c.missed * dep.rate * Real.exp maxClockLogRate))
    (((book p).settledAmount dep la p T - preCaptureCost dep c p) /
      ENNReal.ofReal T) ∂unifiedMeasure

include hk in
omit [Fintype H] in
theorem settledRateFromZero_le {M : Type}
    (book : UnifiedSpace H R → Arrival.DeadlineScan c kn.speedBound R)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    settledRateFromZero dep la c T book ≤
      expectedFromZero dep la c T τ / ENNReal.ofReal T := by
  have hm : Measurable fun p => (unifiedWorld dep p).accruedCost
      (τ.plays (unifiedWorld dep p) la) c T - preCaptureCost dep c p :=
    (hτ.measurableAccrued T).sub (measurable_preCaptureCost dep c)
  unfold expectedFromZero settledRateFromZero
  rw [div_eq_mul_inv, ← lintegral_mul_const _ hm]
  refine lintegral_mono_ae (hτ.withinStep.mono fun p hs => ?_)
  rw [← div_eq_mul_inv]
  have h := (book p).settledAmount_le dep la p T hk.speedBound_lt_one
  exact min_le_of_right_le (ENNReal.div_le_div_right (tsub_le_tsub
    (h.trans (Arrival.prefixCharge_le dep p la τ hτ.carriesFrames c T
      hk.speedBound_nonneg hk.speedBound_lt_one hs)) le_rfl) _)

omit [Fintype H] in
theorem settledLimitFromZero_eq {u : ℝ} (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c u R) :
    (limsup (fun n : ℕ => settledRateFromZero dep la c ((n : ℝ)+1) (fun p => book p n)) atTop)
      = Arrival.settledLimit dep la book :=
  floor_refund_eq dep c _ fun n p => (book p n).settledAmount dep la p ((n : ℝ)+1)

end PriceFromZero

/-- Reprice the selected intervals before taking the maximum over the
available witnesses. Remove the common pre-capture cost only once. -/
def settledFloorFromZero {u : ℝ} (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c u R) :
    ℝ≥0∞ :=
  max (unifiedNonGaugeFloor dep c u)
    (limsup (fun n : ℕ => settledRateFromZero dep la c ((n : ℝ)+1) (fun p => book p n)) atTop)

omit [Fintype H] in
theorem settledFloorFromZero_eq {u : ℝ} (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c u R) :
    settledFloorFromZero dep la c book = Arrival.settledFloor dep la book := by
  unfold settledFloorFromZero Arrival.settledFloor
  rw [settledLimitFromZero_eq]

/-- The finite-prefix comparison starting at source time zero certifies
the same unconditional excess. Neither term pays for negative-time outputs. -/
theorem unifiedTightSolution_excess_le_fromZero_sub_arrival {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤
        (longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs - preCaptureMean dep c) -
          arrivalFloorFromZero dep la c kn.speedBound := by
  rw [longRun_sub_preCaptureMean, arrivalFloorFromZero_eq]
  exact unifiedTightSolution_excess_le_parityStatic_sub_arrival dep la c hk he pairs τ hτ

/-- The cost of truncating the recovery sum is at most the miss weight
times the cutoff times the analytic exposure. The last two identities
isolate the change from counting delayed blocks. They compare the analytic
allowances at a fixed cutoff, not two different controller trajectories. -/
theorem unifiedTightSolution_excess_le_callback_adjusted {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let floor := arrivalFloorFromZero dep la c kn.speedBound
    let charged := longRun fun t => weightedParityStaticPrefix dep la c hk t e pairs -
      preCaptureMean dep c
    let full := longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities
    let propagation := c.sync * (priorStaticCap dep la c kn pairs - priorStaticMean dep la c kn)
    let upper := full + propagation + c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep)
    let previous := full + propagation +
      c.missed * (ENNReal.ofReal e * Exposure.fourthMomentCap dep)
    let saved := c.missed * (ENNReal.ofReal e * Exposure.callbackReduction dep)
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ charged - floor ∧
      charged ≤ upper ∧ upper + saved = previous ∧ upper - floor = previous - floor - saved := by
  intro floor charged full propagation upper previous saved
  have h : upper + saved = previous := by
    unfold upper saved previous
    rw [add_assoc, ← mul_add, ← mul_add, Exposure.analyticCap_add_callbackReduction]
  refine ⟨unifiedTightSolution_excess_le_fromZero_sub_arrival dep la c hk he pairs τ hτ, ?_, h, ?_⟩
  · unfold charged upper
    rw [longRun_sub_preCaptureMean, weightedParityStatic_rate_eq, add_right_comm full]
    exact add_le_add (weightedParity_rate_le_analytic dep la c hk he _ le_rfl) le_rfl
  · have hs : saved ≠ ⊤ := by
      have hf : Exposure.callbackReduction dep ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          ((min_le_left ..).trans tsub_le_self)
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    rw [← h, tsub_right_comm, ENNReal.add_sub_cancel_right hs]

/-- Cost comparison after averaging the five queue amplitudes. The exact
correction to the allowance includes clipping at the physical capture
limit. Subtraction from the previous gap truncates at zero. Neither the
controller nor the comparison class changes with the accounting cutoff. -/
theorem unifiedTightSolution_excess_le_modulated {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let floor := arrivalFloorFromZero dep la c kn.speedBound
    let full := longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities
    let propagation := c.sync * (priorStaticCap dep la c kn pairs - priorStaticMean dep la c kn)
    let upper := full + propagation + c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep)
    let previous := full + propagation + c.missed * (ENNReal.ofReal e * Exposure.peakModulationCap dep)
    let saved := c.missed * (ENNReal.ofReal e * Exposure.modulationReduction dep)
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ upper - floor ∧
      upper + saved = previous ∧ upper - floor = previous - floor - saved ∧
      (0 < saved ↔ 0 < c.missed ∧ 0 < e ∧ (∃ r, dep.host r ≠ dep.sender) ∧
        Exposure.analyticCap dep < ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)) := by
  intro floor full propagation upper previous saved
  obtain ⟨hgap, hupper, _⟩ :=
    unifiedTightSolution_excess_le_callback_adjusted dep la c hk he pairs τ hτ
  have h : upper + saved = previous := by
    unfold upper saved previous
    rw [add_assoc, ← mul_add, ← mul_add, Exposure.analyticCap_add_modulationReduction]
  refine ⟨hgap.trans (tsub_le_tsub hupper le_rfl), h, ?_, ?_⟩
  · have hf : Exposure.modulationReduction dep ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((min_le_left ..).trans tsub_le_self)
    have hs : saved ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    rw [← h, tsub_right_comm, ENNReal.add_sub_cancel_right hs]
  · have hp (x y : ℝ≥0∞) : 0 < x * y ↔ 0 < x ∧ 0 < y := by
      simp only [pos_iff_ne_zero, mul_ne_zero_iff]
    unfold saved
    rw [hp, hp, ENNReal.ofReal_pos, Exposure.modulationReduction_pos_iff]
    simp

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (staticChargeError splitChargeError)

include hk in
omit [Fintype H] in
/-- The deterministic radius covers the split approximation under the
joint law of network conditions. Sampling and Float errors are separate. -/
theorem priorSplit_interval (pairs : ℕ) :
    let b := syncBaseRttGate dep la c kn
    let width := ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticChargeError Real.pi b pairs)
    priorStaticMean dep la c kn ≤ splitSyncPrior dep b ∧
      splitSyncPrior dep b ≤ priorStaticMean dep la c kn + width := by
  intro b width
  have hb := syncBaseRttGate_pos dep la c hk
  have hu := truncatedRttSqUpper_real b hb pairs
  have he : ENNReal.ofReal (staticChargeError Real.pi b pairs) =
      ENNReal.ofReal (truncatedRttSqUpper Real.pi b pairs) *
        ENNReal.ofReal (splitChargeError WorldPrior.splitCap) := by
    unfold staticChargeError
    rw [← ENNReal.ofReal_mul ((fpBaseRttTruncSq_nonneg b).trans hu)]
    rfl
  simp only [width, he, priorStaticMean, frameCosts_staticSyncEnvelope]
  exact splitSyncPrior_interval dep b hu

/-- Applying the same propagation correction to playback and its upper
bound leaves their difference unchanged. The interval covers the true
prior comparison at every choice of cutoff and CDF precision. -/
theorem split_playback_interval (e : ℝ) (pairs : ℕ) :
    let b := syncBaseRttGate dep la c kn
    let playback := (unifiedTightSolution dep la c kn).avgExpectedCost
      unifiedMeasure (unifiedWorld dep) la c
    let full := longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities
    let repair := c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep)
    let mean := priorStaticMean dep la c kn
    let charge := splitSyncPrior dep b
    let width := ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticChargeError Real.pi b pairs)
    let delta := c.sync * (charge - mean)
    let corrected := playback + delta
    let upper := full + repair + delta
    corrected + c.sync * mean = playback + c.sync * charge ∧
    corrected - c.sync * width ≤ playback ∧ playback ≤ corrected ∧
    corrected ≤ upper ∧ upper - corrected = full + repair - playback := by
  intro b playback full repair mean charge width delta corrected upper
  obtain ⟨hl, hu⟩ := priorSplit_interval dep la c hk pairs
  have hd : delta ≤ c.sync * width := mul_le_mul_right (tsub_le_iff_left.mpr hu) _
  have hf : delta ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) hd
  have hc : playback ≤ full := avgExpectedCost_le_erasure dep la c hk _ le_rfl
  refine ⟨?_, tsub_le_iff_right.mpr (add_le_add le_rfl hd), le_self_add,
    add_le_add (hc.trans le_self_add) le_rfl, ?_⟩
  · unfold corrected delta
    rw [add_assoc, ← mul_add, tsub_add_cancel_of_le hl]
  · unfold upper corrected
    rw [← tsub_tsub, tsub_right_comm, ENNReal.add_sub_cancel_right hf]

/-- Replace all-pairs propagation once, after integration, in the full
five-weight comparison. The identity with the mean on the left keeps the
signed playback remainder. The last inequality isolates the price of this
replacement from the packet-repair allowance and the oracle floor. -/
theorem unifiedTightSolution_excess_le_split {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let b := syncBaseRttGate dep la c kn
    let floor := arrivalFloorFromZero dep la c kn.speedBound
    let full := longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities
    let repair := c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep)
    let mean := priorStaticMean dep la c kn
    let charge := splitSyncPrior dep b
    let width := ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticChargeError Real.pi b pairs)
    let upper := full + repair + c.sync * (charge - mean)
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ upper - floor ∧
    upper + c.sync * mean = full + repair + c.sync * charge ∧
    upper ≤ full + repair + c.sync * width := by
  intro b floor full repair mean charge width upper
  obtain ⟨hl, hu⟩ := priorSplit_interval dep la c hk pairs
  refine ⟨?_, ?_, add_le_add le_rfl (mul_le_mul_right (tsub_le_iff_left.mpr hu) _)⟩
  · unfold floor
    rw [arrivalFloorFromZero_eq]
    exact (unifiedTightSolution_excess_le_parity_sub_arrival dep la c hk he τ hτ).1.trans
      (tsub_le_tsub ((weightedParity_rate_le_analytic dep la c hk he _ le_rfl).trans
        le_self_add) le_rfl)
  · unfold upper
    rw [add_assoc, ← mul_add, tsub_add_cancel_of_le hl]

/-- The five-weight comparison for the finite miss budget search. At a
fixed controller, cap and set of offers, the gap over the continuous
search with exact propagation and all repairs grows by at most three
terms. They price the repair cutoff, directional split and budget mesh.
The remaining continuous gap still includes the choice of offers. -/
theorem unifiedTightSolution_excess_le_deadlineScan {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c kn.speedBound R)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let b := syncBaseRttGate dep la c kn
    let full := longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities
    let repair := c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep)
    let width := ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticChargeError Real.pi b pairs)
    let upper := full + repair + c.sync * (splitSyncPrior dep b - priorStaticMean dep la c kn)
    let cont := scanFloorFromZero dep la c book none
    let disc := scanFloorFromZero dep la c book (some kn.latGrid)
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ upper - disc ∧
    upper - disc ≤ full - cont + repair + c.sync * width +
      ENNReal.ofReal (1 / (↑(max 1 kn.latGrid) : ℝ)) * disc ∧
    (0 < R → 0 < c.missed → 0 < disc) := by
  simp only [scanFloorFromZero_eq]
  have hu := hk.speedBound_lt_one
  obtain ⟨hcost, _, hup⟩ := unifiedTightSolution_excess_le_split dep la c hk he pairs τ hτ
  rw [arrivalFloorFromZero_eq] at hcost
  have hfloor := (Arrival.scanFloor_grid dep la book hu kn.latGrid).1.trans
    (Arrival.scanFloor_le_arrivalFloor dep la book hu)
  refine ⟨hcost.trans (tsub_le_tsub_left hfloor _), ?_, fun hR hm =>
    lt_of_lt_of_le (unifiedNonGaugeFloor_pos dep kn.speedBound hR hm) (le_max_left ..)⟩
  refine (Arrival.scanFloor_gap dep la book hu _ kn.latGrid).2.trans (add_le_add ?_ le_rfl)
  exact (tsub_le_tsub_right hup _).trans
    (add_tsub_le_tsub_add.trans (add_le_add add_tsub_le_tsub_add le_rfl))

/-- At each positive scoring duration, keep the remaining non-parity
tail with the actual erasure charge. The propagation correction is paid
once after integration. No asymptotic exposure estimate is needed here. -/
theorem unifiedTightSolution_prefix_excess_le_repricedDeadlines {M : Type}
    (hT : 0 < T) {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (book : UnifiedSpace H R → Arrival.DeadlineScan c kn.speedBound R)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let t := ENNReal.ofReal T
    let σ := unifiedTightSolution dep la c kn
    let playback := expectedFromZero dep la c T σ / t
    let other := expectedFromZero dep la c T τ / t
    let full := weightedErasurePrefix dep la c hk T (tightParamsOfDeployment dep la c kn).fecParities
    let omitted := Protection.laterFrames dep la c hk T e - laterParityFrames dep la c hk T e
    let delta := c.sync * (splitSyncPrior dep (syncBaseRttGate dep la c kn) -
      priorStaticMean dep la c kn)
    let charge := (weightedParityPrefix dep la c hk T e - preCaptureMean dep c) / t + delta
    let floor := settledRateFromZero dep la c T book
    playback + delta ≤ charge ∧ floor ≤ other ∧ playback - other ≤ charge - floor ∧
      charge = (full - preCaptureMean dep c) / t + c.missed * omitted / t + delta := by
  intro t σ playback other full omitted delta charge floor
  have hf := accruedCost_le_weightedErasure dep la c hk T _ le_rfl
  rw [expected_prefix_eq dep la c T hT.le σ (unifiedTightSolution_carriesFrames dep la c kn)] at hf
  have hl : playback ≤ (full - preCaptureMean dep c) / t := by
    have h := tsub_le_tsub_right hf (preCaptureMean dep c)
    rw [ENNReal.add_sub_cancel_left (preCaptureMean_ne_top dep c)] at h
    exact ENNReal.div_le_div_right h _
  have hp : charge = (full - preCaptureMean dep c) / t + c.missed * omitted / t + delta := by
    have h : AddLECancellable (preCaptureMean dep c) :=
      fun _ _ => (ENNReal.add_le_add_iff_left (preCaptureMean_ne_top dep c)).mp
    have hpre : preCaptureMean dep c ≤ full := le_self_add.trans hf
    unfold charge
    rw [weightedParity_eq dep la c hk T he _ le_rfl, ← h.tsub_add_eq_add_tsub hpre,
      ENNReal.add_div]
  have hu : playback + delta ≤ charge := by
    rw [hp]
    exact add_le_add (hl.trans le_self_add) le_rfl
  have hd := settledRateFromZero_le dep la c hk T book τ hτ
  exact ⟨hu, hd, tsub_le_tsub (le_self_add.trans hu) hd, hp⟩

/-- The finite threshold search removes the miss budget grid loss.
For any choice of offers the recomputed cap can only improve the floor.
Keep the parity credit before bounding its price by the analytic width.
The remaining full-repair gap still includes the choice of offers and
the difference between physical deadlines and achievable control. -/
theorem unifiedTightSolution_excess_le_repricedDeadlines {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c kn.speedBound R)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let b := syncBaseRttGate dep la c kn
    let full := longRun fun t => weightedErasurePrefix dep la c hk t
      (tightParamsOfDeployment dep la c kn).fecParities
    let repair := c.missed * (ENNReal.ofReal e * Exposure.analyticCap dep)
    let width := ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticChargeError Real.pi b pairs)
    let delta := c.sync * (splitSyncPrior dep b - priorStaticMean dep la c kn)
    let charge := (longRun fun t => weightedParityPrefix dep la c hk t e - preCaptureMean dep c) +
      delta
    let upper := full + repair + delta
    let floor := settledFloorFromZero dep la c book
    (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c -
      τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ≤ charge - floor ∧
    charge ≤ upper ∧
    upper - floor ≤ full - floor + repair + c.sync * width ∧
    (∀ grid, scanFloorFromZero dep la c book grid ≤ floor) ∧
    floor ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c ∧
    (0 < R → 0 < c.missed → 0 < floor) := by
  simp only [settledFloorFromZero_eq, scanFloorFromZero_eq, longRun_sub_preCaptureMean]
  have hu := hk.speedBound_lt_one
  have hcost := (avgExpectedCost_le_erasure dep la c hk _ le_rfl).trans
    (weightedParity_rate_bounds dep la c hk he _ le_rfl).1
  have hfloor := Arrival.settledFloor_le_leastExpectedCost dep la book hk.speedBound_nonneg hu hτ
  have hup := (unifiedTightSolution_excess_le_split dep la c hk he pairs τ hτ).2.2
  refine ⟨tsub_le_tsub (hcost.trans le_self_add) hfloor,
    add_le_add (weightedParity_rate_le_analytic dep la c hk he _ le_rfl) le_rfl,
    ?_, Arrival.scanFloor_le_settledFloor dep la book,
    hfloor,
    fun hR hm => lt_of_lt_of_le (unifiedNonGaugeFloor_pos dep kn.speedBound hR hm) (le_max_left ..)⟩
  exact (tsub_le_tsub_right hup _).trans
    (add_tsub_le_tsub_add.trans (add_le_add add_tsub_le_tsub_add le_rfl))

/-- Take the smaller of two unconditional upper bounds on playback cost.
Both charge the other four objectives on the same playback prefix.
The minimum is outside the expectations. Neither accounting rule
selects the cheaper outcome separately on individual paths. -/
def recoveryPrefix (e : ℝ) : ℝ≥0∞ :=
  min (weightedServicePrefix dep la c hk T) (weightedParityPrefix dep la c hk T e)

theorem accruedCost_le_recoveryPrefix {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ p, (unifiedWorld dep p).accruedCost
      ((unifiedTightSolution dep la c kn).plays (unifiedWorld dep p) la) c T ∂unifiedMeasure) ≤
      recoveryPrefix dep la c hk T e := by
  refine le_min ((lintegral_mono (accruedCost_le_schedulePrefix dep la c hk T)).trans
    (schedulePrefix_le_weightedService dep la c hk T)) ?_
  rw [weightedParity_eq dep la c hk T he _ le_rfl]
  exact (accruedCost_le_weightedErasure dep la c hk T _ le_rfl).trans le_self_add

/-- Refund pre-capture frames exactly once. The independent propagation
correction is common to playback and both delivery calculations. -/
theorem unifiedTightSolution_prefix_excess_le_splitService {M : Type}
    (hT : 0 < T) {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1)
    (book : UnifiedSpace H R → Arrival.DeadlineScan c kn.speedBound R)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let t := ENNReal.ofReal T
    let σ := unifiedTightSolution dep la c kn
    let playback := expectedFromZero dep la c T σ / t
    let other := expectedFromZero dep la c T τ / t
    let delta := c.sync * (splitSyncPrior dep (syncBaseRttGate dep la c kn) -
      priorStaticMean dep la c kn)
    let price := fun u : ℝ≥0∞ => (u - preCaptureMean dep c) / t + delta
    let upper := price (recoveryPrefix dep la c hk T e)
    let floor := settledRateFromZero dep la c T book
    playback + delta ≤ upper ∧ floor ≤ other ∧ playback - other ≤ upper - floor ∧
      upper = min (price (weightedServicePrefix dep la c hk T))
        (price (weightedParityPrefix dep la c hk T e)) := by
  intro t σ playback other delta price upper floor
  have h := accruedCost_le_recoveryPrefix dep la c hk T he
  rw [expected_prefix_eq dep la c T hT.le σ (unifiedTightSolution_carriesFrames dep la c kn)] at h
  have hu : playback + delta ≤ upper := by
    have hl := tsub_le_tsub_right h (preCaptureMean dep c)
    rw [ENNReal.add_sub_cancel_left (preCaptureMean_ne_top dep c)] at hl
    exact add_le_add (ENNReal.div_le_div_right hl _) le_rfl
  have hf := settledRateFromZero_le dep la c hk T book τ hτ
  have mono : Monotone price := fun _ _ hab =>
    add_le_add (ENNReal.div_le_div_right (tsub_le_tsub_right hab _) _) le_rfl
  exact ⟨hu, hf, tsub_le_tsub (le_self_add.trans hu) hf, mono.map_min⟩

/-- The common prefix bound improves or preserves either long-run
charge. The two differences below isolate the numerical propagation
width and the cost of using a finite set of deadline offers. -/
theorem unifiedTightSolution_excess_le_splitService {M : Type}
    {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (pairs : ℕ)
    (book : UnifiedSpace H R → ℕ → Arrival.DeadlineScan c kn.speedBound R)
    (τ : CodedSolution H R M) (hτ : UnifiedCompared dep la c kn.speedBound M τ) :
    let b := syncBaseRttGate dep la c kn
    let rate := longRun fun t => recoveryPrefix dep la c hk t e
    let width := ENNReal.ofReal (staticSyncFactor dep.sender dep.host) *
      ENNReal.ofReal (staticChargeError Real.pi b pairs)
    let delta := c.sync * (splitSyncPrior dep b - priorStaticMean dep la c kn)
    let floor := settledFloorFromZero dep la c book
    let physical := arrivalFloorFromZero dep la c kn.speedBound
    let other := τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) la c
    let playback := (unifiedTightSolution dep la c kn).avgExpectedCost unifiedMeasure (unifiedWorld dep) la c
    playback ≤ rate ∧ rate ≤ min (longRun (weightedServicePrefix dep la c hk))
      (longRun fun t => weightedParityPrefix dep la c hk t e) ∧
    floor ≤ physical ∧ physical ≤ other ∧
    playback - other ≤ rate + delta - floor ∧
    rate + delta - floor ≤ rate - physical + (physical - floor) + c.sync * width ∧
    (0 < R → 0 < c.missed → 0 < floor) := by
  intro b rate width delta floor physical other playback
  have hu : playback ≤ rate := by
    unfold playback rate CodedSolution.avgExpectedCost longRun
    exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (accruedCost_le_recoveryPrefix dep la c hk t he) _)
  have hl : floor ≤ physical := by
    rw [show floor = _ from settledFloorFromZero_eq dep la c book,
      show physical = _ from arrivalFloorFromZero_eq dep la c kn.speedBound]
    exact Arrival.settledFloor_le_arrivalFloor dep la book hk.speedBound_lt_one
  have hf : physical ≤ other := by
    rw [show physical = _ from arrivalFloorFromZero_eq dep la c kn.speedBound]
    exact Arrival.arrivalFloor_le_leastExpectedCost dep la τ c
      hk.speedBound_nonneg hk.speedBound_lt_one hτ
  have hd : delta ≤ c.sync * width :=
    mul_le_mul_right (tsub_le_iff_left.mpr (priorSplit_interval dep la c hk pairs).2) _
  refine ⟨hu, le_min ?_ ?_, hl, hf, tsub_le_tsub (hu.trans le_self_add) (hl.trans hf),
    ?_, fun hR hm => lt_of_lt_of_le (unifiedNonGaugeFloor_pos dep kn.speedBound hR hm)
      (le_max_left ..)⟩
  · unfold rate longRun recoveryPrefix
    exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (min_le_left ..) _)
  · unfold rate longRun recoveryPrefix
    exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (min_le_right ..) _)
  · exact add_tsub_le_tsub_add.trans (add_le_add tsub_le_tsub_add_tsub hd)

end Prior
end Unisono.Solutions.Tight
