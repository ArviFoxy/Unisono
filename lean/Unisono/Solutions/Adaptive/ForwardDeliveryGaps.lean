/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ForwardDeliveryTail
public import Unisono.Solutions.Adaptive.PredictableGaps

/-!
# The forward delivery lag for a sender that numbers only the blocks it sends

`streaming_forward_delivery_exp_tail` bounds the forward delivery lag when every capture
block has a message number. A sender that sends nothing for a block that the capture device
has overwritten has message numbers only for the blocks it still holds at their handover
(`capBlockKeptM`).

* `relinkDraw` replaces the drops and extra jitters of the messages of one link by a given
  sequence; `relinkedDraw` builds the same draw measurably from the other parts of the draw.
* `KeptNumbers` states what the message numbers must satisfy: at the kept blocks they are
  chosen without looking at the drop and jitter of the message they name or of later
  messages, and they increase strictly along the kept blocks; both up to an event of
  probability zero.
* `streaming_forward_delivery_exp_tail_kept` is the exponential tail for such numbers. It
  follows from the tail for the fixed numbers `0, 1, 2, …` because the two sequences of
  drops and jitters read at the kept blocks have the same joint law with the rest of the
  draw (`map_keptEval_eq`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

section Relink

variable {H : Type} {R : ℕ}

/-- The draw `d` with the drop and the extra jitter of message `q` of the link `(a, b)`
replaced by `z q`. -/
def relinkDraw [DecidableEq H] (a b : H) (z : ℕ → Bool × ℝ) (d : Draw H R) : Draw H R :=
  { d with
    dropped := fun i j q => if i = a ∧ j = b then (z q).1 else d.dropped i j q
    pktJitter := fun i j => if i = a ∧ j = b then fun q => (z q).2 else d.pktJitter i j }

/-- The delivery of message `q` in the replaced draw is the delivery in the draw `d` of the
message `q'` whose drop and extra jitter were put at `q`. -/
theorem relinkDraw_deliveryAtM [DecidableEq H] {m : Told H R} (f : Member m) (a b : H)
    (z : ℕ → Bool × ℝ) (d : Draw H R) {q q' : ℕ}
    (hz : z q = (d.dropped a b q', d.pktJitter a b q')) (t : Time) :
    (relinkDraw a b z d).deliveryAtM f a b t q = d.deliveryAtM f a b t q' := by
  have hp : (relinkDraw a b z d).pktJitter a b q = d.pktJitter a b q' := by
    simp [relinkDraw, hz]
  have hdr : (relinkDraw a b z d).dropped a b q = d.dropped a b q' := by
    simp [relinkDraw, hz]
  simp only [Draw.deliveryAtM, Draw.observedAtM, Draw.reachesAtM, Draw.arrivesAtRxAtM, hp, hdr]
  rfl

/-- Replacing the drops and extra jitters of a link leaves the oscillator parts unchanged. -/
theorem relinkDraw_oscPart [DecidableEq H] (a b : H) (z : ℕ → Bool × ℝ) (d : Draw H R) :
    (fun p : oscParts H R => (relinkDraw a b z d).part (GenerativeWorld.refOrientation H) p.1)
      = fun p : oscParts H R => d.part (GenerativeWorld.refOrientation H) p.1 := by
  funext ⟨p, hp⟩
  rcases hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, k, rfl⟩ | ⟨x, rfl⟩ | ⟨x, k, rfl⟩ <;> rfl

/-- Putting the drops and extra jitters of the draw itself back gives the draw. -/
theorem relinkDraw_self [DecidableEq H] (a b : H) (d : Draw H R) :
    relinkDraw a b (fun q => (d.dropped a b q, d.pktJitter a b q)) d = d := by
  have hdr : (fun i j q => if i = a ∧ j = b then d.dropped a b q else d.dropped i j q)
      = d.dropped := by
    funext i j q
    by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h]
  have hpk : (fun i j => if i = a ∧ j = b then fun q => d.pktJitter a b q else d.pktJitter i j)
      = d.pktJitter := by
    funext i j
    by_cases h : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h]
  unfold relinkDraw
  simp only [hdr, hpk]

/-- The value that a sequence of drops and extra jitters gives to a part of the draw: the
drops for a `dropped` part, the jitters for a `pktJitter` part, a fixed value otherwise. -/
def linkPartVal (z : ℕ → Bool × ℝ) : (p : Part H R) → p.Val
  | .split _ => 0
  | .offset _ => 0
  | .logRate _ => 0
  | .wander _ _ => fun _ => 0
  | .deviceLogRate _ => 0
  | .deviceWander _ _ => fun _ => 0
  | .reportError _ => fun _ => 0
  | .deviceJitter _ => fun _ => 0
  | .jitterCount _ _ => fun _ => 0
  | .jitterLevel _ _ => fun _ => 0
  | .linkPaused _ _ => fun _ => 0
  | .outage _ _ => fun _ => 0
  | .dropped _ _ q => (z q).1
  | .hostPaused _ => fun _ => 0
  | .reportQuant _ => fun _ => 0
  | .reportOutlier _ => fun _ => 0
  | .txJitterCount _ => fun _ => 0
  | .txJitterLevel _ => fun _ => 0
  | .rxJitterCount _ => fun _ => 0
  | .rxJitterLevel _ => fun _ => 0
  | .pktJitter _ _ => fun q => (z q).2
  | .mediumStorm _ => fun _ => 0
  | .stormLoss _ _ => fun _ => 0
  | .channelStorm => fun _ => 0

/-- The parts of a draw given by the values `g` of all parts other than the drops and extra
jitters of the link `(a, b)`, and by the sequence `z` for those. -/
def relinkParts [DecidableEq H] (a b : H) (g : (p : nonDropPktParts (R := R) a b) → p.1.Val)
    (z : ℕ → Bool × ℝ) : (p : Part H R) → p.Val := by
  classical
  exact fun p => if hp : p ∈ nonDropPktParts a b then g ⟨p, hp⟩ else linkPartVal z p

/-- The draw with the parts `relinkParts a b g z`. -/
def relinkedDraw [DecidableEq H] (a b : H) (g : (p : nonDropPktParts (R := R) a b) → p.1.Val)
    (z : ℕ → Bool × ℝ) : Draw H R :=
  Draw.ofParts (relinkParts a b g z)

/-- The draw built from the other parts and a sequence is measurable in both. -/
theorem measurable_relinkedDraw [DecidableEq H] (a b : H) :
    Measurable fun p : ((q : nonDropPktParts (R := R) a b) → q.1.Val) × (ℕ → Bool × ℝ) =>
      relinkedDraw a b p.1 p.2 := by
  classical
  unfold relinkedDraw
  refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
  unfold relinkParts
  by_cases hp : p ∈ nonDropPktParts a b
  · simp only [dite_eq_left hp]
    exact (measurable_pi_apply (⟨p, hp⟩ : nonDropPktParts (R := R) a b)).comp measurable_fst
  · simp only [dite_eq_right hp]
    cases p with
    | dropped i j q => exact measurable_fst.comp ((measurable_pi_apply q).comp measurable_snd)
    | pktJitter i j =>
      exact measurable_pi_iff.mpr fun q =>
        measurable_snd.comp ((measurable_pi_apply q).comp measurable_snd)
    | _ => exact measurable_const

/-- Built from the other parts of a draw `d`, the draw is `d` with the drops and extra
jitters of the link replaced. -/
theorem relinkedDraw_nonDropPktVal [DecidableEq H] (a b : H) (d : Draw H R)
    (z : ℕ → Bool × ℝ) (hswap : ∀ i j, d.split i j + d.split j i = 1) :
    relinkedDraw a b (nonDropPktVal a b d) z = relinkDraw a b z d := by
  classical
  have h := Draw.ofParts_eq (relinkDraw a b z d) hswap
  rw [← h]
  unfold relinkedDraw
  congr 1
  funext p
  unfold relinkParts
  by_cases hp : p ∈ nonDropPktParts a b
  · simp only [dite_eq_left hp]
    cases p with
    | dropped i j q =>
      have hne : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ => hp.1 q (by rw [hi, hj])
      change d.dropped i j q = if i = a ∧ j = b then (z q).1 else d.dropped i j q
      rw [ite_eq_right hne]
    | pktJitter i j =>
      have hne : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ => hp.2 (by rw [hi, hj])
      change d.pktJitter i j = if i = a ∧ j = b then (fun q => (z q).2) else d.pktJitter i j
      rw [ite_eq_right hne]
    | _ => rfl
  · simp only [dite_eq_right hp]
    have hcase : (∃ q, p = .dropped a b q) ∨ p = .pktJitter a b := by
      by_contra hnot
      rw [not_or, not_exists] at hnot
      exact hp ⟨hnot.1, hnot.2⟩
    rcases hcase with ⟨q, rfl⟩ | rfl
    · change (z q).1 = if a = a ∧ b = b then (z q).1 else d.dropped a b q
      rw [ite_eq_left ⟨rfl, rfl⟩]
    · change (fun q => (z q).2) = if a = a ∧ b = b then (fun q => (z q).2) else d.pktJitter a b
      rw [ite_eq_left ⟨rfl, rfl⟩]

/-- **An event that does not depend on the drops and extra jitters of the messages from `j`
on is decided by the rest of the draw and the messages before `j`.** -/
theorem measurableSet_comap_pastOf_of_relink [DecidableEq H] {Ω : Type} {D : Ω → Draw H R}
    (hswap : ∀ ω i j, (D ω).split i j + (D ω).split j i = 1) (a b : H) {E : Set (Draw H R)}
    (hE : MeasurableSet E) (j : ℕ)
    (hinv : ∀ d (z : ℕ → Bool × ℝ), (∀ q < j, z q = (d.dropped a b q, d.pktJitter a b q)) →
      (relinkDraw a b z d ∈ E ↔ d ∈ E)) :
    MeasurableSet[MeasurableSpace.comap
      (pastOf (fun ω => nonDropPktVal a b (D ω))
        (fun ω q => ((D ω).dropped a b q, (D ω).pktJitter a b q)) j) inferInstance]
      {ω | D ω ∈ E} := by
  let pad : (Fin j → Bool × ℝ) → ℕ → Bool × ℝ := fun x q =>
    if h : q < j then x ⟨q, h⟩ else (false, 0)
  have hpad : Measurable pad := measurable_pi_iff.mpr fun q => by
    by_cases h : q < j
    · simp only [pad, dite_eq_left h]; exact measurable_pi_apply _
    · simp only [pad, dite_eq_right h]; exact measurable_const
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨{p | relinkedDraw a b p.1 (pad p.2) ∈ E},
      ((measurable_relinkedDraw a b).comp
        (measurable_fst.prodMk (hpad.comp measurable_snd))) hE, ?_⟩
  ext ω
  change relinkedDraw a b (nonDropPktVal a b (D ω))
    (pad fun i : Fin j => ((D ω).dropped a b i, (D ω).pktJitter a b i)) ∈ E ↔ D ω ∈ E
  rw [relinkedDraw_nonDropPktVal a b (D ω) _ (hswap ω)]
  exact hinv (D ω) _ fun q hq => by simp only [pad, dite_eq_left hq]

end Relink

section KeptNumbers

variable {H : Type} {R : ℕ}

/-- The values of the other parts of the draw for which the capture device still holds the
block `b` at its handover. -/
def keptValues [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R) (b : ℕ) :
    Set ((p : nonDropPktParts (R := R) m.sender (m.host r)) → p.1.Val) :=
  {g | capBlockKeptM m f b (relinkedDraw m.sender (m.host r) g fun _ => (false, 0))}

theorem measurableSet_keptValues [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (b : ℕ) : MeasurableSet (keptValues m f r b) :=
  ((measurable_relinkedDraw m.sender (m.host r)).comp
    (measurable_id.prodMk measurable_const)) (measurableSet_capBlockKeptM f b)

theorem mem_keptValues_iff [DecidableEq H] {m : Told H R} {f : Member m} (r : Fin R) (b : ℕ)
    {d : Draw H R} (hswap : ∀ i j, d.split i j + d.split j i = 1) :
    nonDropPktVal m.sender (m.host r) d ∈ keptValues m f r b ↔ capBlockKeptM m f b d := by
  change capBlockKeptM m f b (relinkedDraw m.sender (m.host r)
    (nonDropPktVal m.sender (m.host r) d) fun _ => (false, 0)) ↔ _
  rw [relinkedDraw_nonDropPktVal _ _ d _ hswap]
  exact Iff.rfl

/-- **Message numbers of the blocks that are sent** (`KeptNumbers`). `Q b ω` is the number,
among the messages from the sender to the host of speaker `r`, of the audio message of the
capture block `b`. Only the blocks that the capture device still holds at their handover
have one. Up to an event of probability zero, whether such a block has the number `j` is
decided by the parts of the draw other than the drops and extra jitters of that link
together with the drops and extra jitters of the messages before `j`; and almost surely the
numbers increase strictly along these blocks. -/
structure KeptNumbers [DecidableEq H] {Ω : Type} [MeasurableSpace Ω] (m : Told H R)
    (f : Member m) (r : Fin R) (P : Measure Ω) (D : Ω → Draw H R) (Q : ℕ → Ω → ℕ) : Prop where
  /-- The number of a kept block is known before the message with that number is sent. -/
  pred : ∀ b j, ∃ S, MeasurableSet[MeasurableSpace.comap
      (pastOf (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
        (fun ω q => ((D ω).dropped m.sender (m.host r) q,
          (D ω).pktJitter m.sender (m.host r) q)) j) inferInstance] S
    ∧ S =ᵐ[P] ({ω | capBlockKeptM m f b (D ω) ∧ Q b ω = j} : Set Ω)
  /-- The numbers increase strictly along the kept blocks. -/
  mono : ∀ᵐ ω ∂P, ∀ b b', b < b' → capBlockKeptM m f b (D ω) → capBlockKeptM m f b' (D ω) →
    Q b ω < Q b' ω

variable [DecidableEq H] {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The numbers of the kept blocks, in the form of `KeptPredictable`. -/
theorem KeptNumbers.keptPredictable {r : Fin R} {Q : ℕ → Ω → ℕ} (hQ : KeptNumbers m f r P D Q)
    (hswap : ∀ ω i j, (D ω).split i j + (D ω).split j i = 1) :
    KeptPredictable P (keptValues m f r) (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) Q where
  pred b j := by
    obtain ⟨S, hS, hSe⟩ := hQ.pred b j
    refine ⟨S, hS, ?_⟩
    have hset : ((fun ω => nonDropPktVal m.sender (m.host r) (D ω)) ⁻¹' keptValues m f r b
        ∩ {ω | Q b ω = j} : Set Ω) = {ω | capBlockKeptM m f b (D ω) ∧ Q b ω = j} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        mem_keptValues_iff r b (hswap ω)]
    rw [hset]
    exact hSe
  mono := by
    filter_upwards [hQ.mono] with ω hω b b' hb hk hk'
    exact hω b b' hb ((mem_keptValues_iff r b (hswap ω)).mp hk)
      ((mem_keptValues_iff r b' (hswap ω)).mp hk')

/-- Numbers that are defined for every block, are chosen without looking ahead and increase
strictly are numbers of the kept blocks. -/
theorem KeptNumbers.of_predictable (hswap : ∀ ω i j, (D ω).split i j + (D ω).split j i = 1)
    {r : Fin R} {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) : KeptNumbers m f r P D Q where
  pred b j := by
    refine ⟨{ω | capBlockKeptM m f b (D ω)} ∩ {ω | Q b ω = j}, ?_, Filter.EventuallyEqSet.rfl⟩
    refine MeasurableSet.inter ?_ (hQ_pred b j)
    refine MeasurableSpace.measurableSet_comap.mpr
      ⟨keptValues m f r b ×ˢ Set.univ,
        (measurableSet_keptValues m f r b).prod MeasurableSet.univ, ?_⟩
    ext ω
    simp only [pastOf, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, mem_keptValues_iff r b (hswap ω)]
  mono := Filter.Eventually.of_forall fun ω b b' hb _ _ =>
    (strictMono_nat_of_lt_succ fun k => hQ_mono k ω) hb

/-- For a speaker at the sender the forward delivery lag does not depend on the message
numbers. -/
theorem forwardDeliveryLag_of_local (f : Member m) {r : Fin R} (hloc : m.host r = m.sender)
    (Q Q' : ℕ → ℕ) (b₀ : ℕ) (d : Draw H R) :
    forwardDeliveryLag m f r Q b₀ d = forwardDeliveryLag m f r Q' b₀ d := by
  unfold forwardDeliveryLag capBlockDelivAtM
  simp only [ite_eq_left hloc]

/-- The forward delivery lag with the numbers `Q` is the lag with the fixed numbers
`0, 1, 2, …` in the draw whose message `b` has the drop and the extra jitter of the message
`Q b`, for every kept block `b`. -/
theorem forwardDeliveryLag_relinkDraw (f : Member m) (r : Fin R) (Q : ℕ → ℕ) (b₀ : ℕ)
    (d : Draw H R) (z : ℕ → Bool × ℝ)
    (hz : ∀ b, capBlockKeptM m f b d →
      z b = (d.dropped m.sender (m.host r) (Q b), d.pktJitter m.sender (m.host r) (Q b))) :
    forwardDeliveryLag m f r (fun b => b) b₀ (relinkDraw m.sender (m.host r) z d)
      = forwardDeliveryLag m f r Q b₀ d := by
  unfold forwardDeliveryLag
  refine iInf_congr fun b => ?_
  have hc : capBlockDelivAtM m f r (fun b => b) b.1 (relinkDraw m.sender (m.host r) z d)
      = capBlockDelivAtM m f r Q b.1 d := by
    unfold capBlockDelivAtM
    by_cases hloc : m.host r = m.sender
    · rw [ite_eq_left hloc, ite_eq_left hloc]; rfl
    · rw [ite_eq_right hloc, ite_eq_right hloc]
      by_cases hk : capBlockKeptM m f b.1 d
      · have hk' : capBlockKeptM m f b.1 (relinkDraw m.sender (m.host r) z d) := hk
        rw [ite_eq_left hk, ite_eq_left hk']
        exact relinkDraw_deliveryAtM f _ _ z d (hz b.1 hk) _
      · have hk' : ¬ capBlockKeptM m f b.1 (relinkDraw m.sender (m.host r) z d) := hk
        rw [ite_eq_right hk, ite_eq_right hk']
  rw [hc]
  rfl

/-- **Uniform exponential tail of the forward delivery lag for a sender that numbers only
the blocks it sends** (`streaming_forward_delivery_exp_tail_kept`). The message numbers `Q`
need to be defined only for the capture blocks that the capture device still holds at their
handover (`KeptNumbers`); for a speaker at the sender nothing is assumed about them. -/
theorem streaming_forward_delivery_exp_tail_kept [Countable H]
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ} (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (φ : ((p : oscParts H R) → p.1.Val) → ℕ), Measurable φ →
      ∀ (u : ℝ),
        P {ω | ENNReal.ofReal u <
            forwardDeliveryLag m f r (fun b => Q b ω)
              (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := by
  obtain ⟨C, α, hC, hα, hbound⟩ := streaming_forward_delivery_exp_tail_det hD hsub hst hsubS
    hstS hsubC hstC hjit hdev r (Q := fun b => b) (fun b => Nat.lt_succ_self b) hbuf
  refine ⟨C, α, hC, hα, fun φ hφ u => ?_⟩
  by_cases hloc : m.host r = m.sender
  · refine le_of_eq_of_le ?_ (hbound φ hφ u)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, forwardDeliveryLag_of_local f hloc (fun b => Q b ω) fun b => b]
  have _ := hD.prob
  obtain ⟨hG, hX, hind⟩ := prior_linkDraws_law_past hD m.sender (m.host r)
  set G : Ω → (p : nonDropPktParts (R := R) m.sender (m.host r)) → p.1.Val :=
    fun ω => nonDropPktVal m.sender (m.host r) (D ω) with hGdef
  set X : Ω → ℕ → Bool × ℝ := fun ω q =>
    ((D ω).dropped m.sender (m.host r) q, (D ω).pktJitter m.sender (m.host r) q) with hXdef
  have hK := measurableSet_keptValues m f r
  have hQ' := (hQ hloc).keptPredictable hD.split_swap
  have hid := keptPredictable_id P hK G X
  have hlaw := map_keptEval_eq (dflt := ((false, 0) : Bool × ℝ)) hG hX hind hK hQ'
  -- The lag as a measurable function of the other parts and the sequence at the kept blocks.
  let Λ : ((p : nonDropPktParts (R := R) m.sender (m.host r)) → p.1.Val) × (ℕ → Bool × ℝ)
      → ℝ≥0∞ := fun p =>
    forwardDeliveryLag m f r (fun b => b)
      (φ fun q => (relinkedDraw m.sender (m.host r) p.1 p.2).part
        (GenerativeWorld.refOrientation H) q.1)
      (relinkedDraw m.sender (m.host r) p.1 p.2)
  have hΛ : Measurable Λ := by
    have hRB := measurable_relinkedDraw (R := R) m.sender (m.host r)
    have hosc : Measurable fun p : ((p : nonDropPktParts (R := R) m.sender (m.host r)) → p.1.Val)
        × (ℕ → Bool × ℝ) => fun q : oscParts H R =>
          (relinkedDraw m.sender (m.host r) p.1 p.2).part
            (GenerativeWorld.refOrientation H) q.1 :=
      measurable_pi_iff.mpr fun q =>
        (measurable_part (GenerativeWorld.refOrientation H) q.1).comp hRB
    have hlagN : Measurable fun x : Draw H R × ℕ =>
        forwardDeliveryLag m f r (fun b => b) x.2 x.1 :=
      measurable_from_prod_countable_left fun n => measurable_forwardDeliveryLag f r _ n
    exact hlagN.comp (hRB.prodMk (hφ.comp hosc))
  have hpt : ∀ (Q' : ℕ → Ω → ℕ) ω,
      Λ (G ω, keptEval (keptValues m f r) (false, 0) G X Q' ω)
        = forwardDeliveryLag m f r (fun b => Q' b ω)
            (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω) := by
    intro Q' ω
    change forwardDeliveryLag m f r (fun b => b)
      (φ fun q => (relinkedDraw m.sender (m.host r) (nonDropPktVal m.sender (m.host r) (D ω))
        (keptEval (keptValues m f r) (false, 0) G X Q' ω)).part
          (GenerativeWorld.refOrientation H) q.1)
      (relinkedDraw m.sender (m.host r) (nonDropPktVal m.sender (m.host r) (D ω))
        (keptEval (keptValues m f r) (false, 0) G X Q' ω)) = _
    rw [relinkedDraw_nonDropPktVal _ _ (D ω) _ (hD.split_swap ω), relinkDraw_oscPart]
    exact forwardDeliveryLag_relinkDraw f r (fun b => Q' b ω) _ (D ω) _ fun b hk =>
      keptEval_of_mem ((mem_keptValues_iff r b (hD.split_swap ω)).mpr hk)
  have hA : MeasurableSet {p | ENNReal.ofReal u < Λ p} := measurableSet_lt measurable_const hΛ
  have hZ := aemeasurable_keptEval (dflt := ((false, 0) : Bool × ℝ)) hG hX hK hQ'
  have hZid := aemeasurable_keptEval (dflt := ((false, 0) : Bool × ℝ)) hG hX hK hid
  have hev : ∀ (Q' : ℕ → Ω → ℕ),
      {ω | ENNReal.ofReal u < forwardDeliveryLag m f r (fun b => Q' b ω)
          (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
        = (fun ω => (G ω, keptEval (keptValues m f r) (false, 0) G X Q' ω))
            ⁻¹' {p | ENNReal.ofReal u < Λ p} := by
    intro Q'
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hpt Q' ω]
  calc P {ω | ENNReal.ofReal u < forwardDeliveryLag m f r (fun b => Q b ω)
          (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
      = P.map (fun ω => (G ω, keptEval (keptValues m f r) (false, 0) G X Q ω))
          {p | ENNReal.ofReal u < Λ p} := by
        rw [Measure.map_apply_of_aemeasurable (hG.prodMk hZ) hA, hev Q]
    _ = P.map (fun ω => (G ω, keptEval (keptValues m f r) (false, 0) G X (fun b _ => b) ω))
          {p | ENNReal.ofReal u < Λ p} := by rw [hlaw]
    _ = P {ω | ENNReal.ofReal u < forwardDeliveryLag m f r (fun b => b)
          (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)} := by
        rw [Measure.map_apply_of_aemeasurable (hG.prodMk hZid) hA, hev fun b _ => b]
    _ ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := hbound φ hφ u

end KeptNumbers

end Unisono.Solutions.Adaptive
