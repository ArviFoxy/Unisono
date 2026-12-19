/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CausalRunLaw
public import Unisono.Solutions.Optimal.FastArqBounds

/-!
# Messages that a run chooses

A run of a solution sends messages whose numbers on their links, whose order and whose times depend
on what it has seen: a retransmission is sent when a request arrives. This file bounds the
probability that such messages are dropped, as if their drops were independent.

* `KnownAt q E`: the event `E` of the draws `d` is known when the run has sent `q d` messages on
  each link; it does not depend on the jitters and drops of the later messages.
* `ChosenMessage`: a message that is known before it is sent, at any position of the run.
* `measure_chosen_sentIn_le`: for finitely many different chosen messages, in any order, the
  probability that all are sent with their jitters and drops in a set `A` is at most the product of
  the probabilities of `A` for one message of their links, also together with an event that does not
  depend on the messages. `measure_chosen_groups_le` is the version for groups of messages.
* `chosen_attempts_fail_le`: the bound `attemptsBound` of `FastArqBounds` for repeated attempts, for
  chosen messages.
* `emitted`, `sentBefore`: what the hosts of a coded run send at a step, and the numbers of messages
  sent before a position of the run, as measurable functions of the draw, known there
  (`knownAt_sentBefore`).
* `SendRule`: a rule by which a run chooses a message: the first one with a given kind of content
  that a host sends to another in a window of its clock (`SendRule.message`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

section Known

variable {H : Type} {R : ℕ}

/-- **An event that is known when a run has sent `q d` messages** (`KnownAt`): the event `E` of the
draws `d` is measurable, and whether `d ∈ E` and `q d = c` is decided by the draw in which the
jitters and drops of the messages `n ≥ c ℓ` of each link `ℓ` are replaced (`maskDraw c`). -/
structure KnownAt (q : Draw H R → H × H → ℕ) (E : Set (Draw H R)) : Prop where
  /-- The event is measurable. -/
  measurable : MeasurableSet E
  /-- The event and the counts are decided by the draws below the counts. -/
  known : ∀ c d, (maskDraw c d ∈ E ∧ q (maskDraw c d) = c) ↔ (d ∈ E ∧ q d = c)

/-- Masking with fewer messages kept than before is masking once. -/
private theorem maskDraw_maskDraw_of_le {c c' : H × H → ℕ} (h : c ≤ c') (d : Draw H R) :
    maskDraw c (maskDraw c' d) = maskDraw c d := by
  have hJ : ∀ i j n, (if n < c (i, j) then if n < c' (i, j) then d.pktJitter i j n else 0 else 0)
      = if n < c (i, j) then d.pktJitter i j n else 0 := fun i j n => by
    by_cases hn : n < c (i, j)
    · simp only [hn, hn.trans_le (h (i, j)), ↓reduceIte]
    · simp only [hn, ↓reduceIte]
  have hB : ∀ i j n, (if n < c (i, j) then if n < c' (i, j) then d.dropped i j n else false
      else false) = if n < c (i, j) then d.dropped i j n else false := fun i j n => by
    by_cases hn : n < c (i, j)
    · simp only [hn, hn.trans_le (h (i, j)), ↓reduceIte]
    · simp only [hn, ↓reduceIte]
  simp only [maskDraw, hJ, hB]

variable {q q' : Draw H R → H × H → ℕ} {E F : Set (Draw H R)}

/-- The counts of a known event are unchanged by the mask at the counts. -/
theorem KnownAt.count (hq : KnownAt q Set.univ) {c : H × H → ℕ} {d : Draw H R} (h : q d = c) :
    q (maskDraw c d) = c :=
  ((hq.known c d).2 ⟨trivial, h⟩).2

/-- Where the counts are `c`, a known event does not change under the mask at `c`. -/
theorem KnownAt.mem_iff (hq : KnownAt q Set.univ) (hE : KnownAt q E) {c : H × H → ℕ}
    {d : Draw H R} (h : q d = c) : maskDraw c d ∈ E ↔ d ∈ E :=
  ⟨fun hm => ((hE.known c d).1 ⟨hm, hq.count h⟩).1, fun hm => ((hE.known c d).2 ⟨hm, h⟩).1⟩

/-- An event is known when, where the counts are `c`, it does not change under the mask at `c`. -/
theorem KnownAt.of_mem_iff (hq : KnownAt q Set.univ) (hE : MeasurableSet E)
    (h : ∀ c d, q d = c → (maskDraw c d ∈ E ↔ d ∈ E)) : KnownAt q E := by
  refine ⟨hE, fun c d => ⟨fun ⟨hm, hc⟩ => ?_, fun ⟨hm, hc⟩ => ⟨(h c d hc).2 hm, hq.count hc⟩⟩⟩
  have hd : q d = c := ((hq.known c d).1 ⟨trivial, hc⟩).2
  exact ⟨(h c d hd).1 hm, hd⟩

/-- The intersection of two known events is known. -/
theorem KnownAt.inter (hq : KnownAt q Set.univ) (hE : KnownAt q E) (hF : KnownAt q F) :
    KnownAt q (E ∩ F) :=
  .of_mem_iff hq (hE.measurable.inter hF.measurable) fun _ _ h =>
    and_congr (hq.mem_iff hE h) (hq.mem_iff hF h)

/-- The complement of a known event is known. -/
theorem KnownAt.compl (hq : KnownAt q Set.univ) (hE : KnownAt q E) : KnownAt q Eᶜ :=
  .of_mem_iff hq hE.measurable.compl fun _ _ h => not_congr (hq.mem_iff hE h)

/-- The intersection of countably many known events is known. -/
theorem KnownAt.iInter {ι : Sort*} [Countable ι] (hq : KnownAt q Set.univ)
    {E : ι → Set (Draw H R)} (hE : ∀ i, KnownAt q (E i)) : KnownAt q (⋂ i, E i) :=
  .of_mem_iff hq (MeasurableSet.iInter fun i => (hE i).measurable) fun _ _ h => by
    simp only [Set.mem_iInter, hq.mem_iff (hE _) h]

/-- Earlier counts are unchanged by the mask at later counts. -/
theorem KnownAt.count_of_le (hqq : ∀ d, q d ≤ q' d) (hq : KnownAt q Set.univ) {c : H × H → ℕ}
    {d : Draw H R} (h : q' d = c) : q (maskDraw c d) = q d := by
  have hle : q d ≤ c := h ▸ hqq d
  have h1 := hq.count (d := d) rfl
  rw [← maskDraw_maskDraw_of_le hle] at h1
  exact ((hq.known (q d) (maskDraw c d)).1 ⟨trivial, h1⟩).2

/-- **What is known stays known**: an event known at some counts is known at later counts. -/
theorem KnownAt.mono (hqq : ∀ d, q d ≤ q' d) (hq : KnownAt q Set.univ)
    (hq' : KnownAt q' Set.univ) (hE : KnownAt q E) : KnownAt q' E := by
  refine .of_mem_iff hq' hE.measurable fun c d h => ?_
  have hle : q d ≤ c := h ▸ hqq d
  rw [← hq.mem_iff hE (c := q d) (d := d) rfl,
    ← hq.mem_iff hE (c := q d) (d := maskDraw c d) (hq.count_of_le hqq h),
    maskDraw_maskDraw_of_le hle]

/-- An event of the draw that does not depend on the jitters and drops of the messages. -/
def MaskInvariant (E : Set (Draw H R)) : Prop :=
  MeasurableSet E ∧ ∀ c d, maskDraw c d ∈ E ↔ d ∈ E

/-- An event that does not depend on the jitters and drops of the messages is always known. -/
theorem MaskInvariant.knownAt (hq : KnownAt q Set.univ) (hE : MaskInvariant E) : KnownAt q E :=
  .of_mem_iff hq hE.1 fun c d _ => hE.2 c d

/-- The jitter and the drop of the message `n` of the link `ℓ`, read from the draw `d`. -/
def drawOf (ℓ : H × H) (n : ℕ) (d : Draw H R) : ℝ × Bool :=
  (d.pktJitter ℓ.1 ℓ.2 n, d.dropped ℓ.1 ℓ.2 n)

/-- The law of the jitter and the drop of one message of the link `ℓ`. -/
def drawLaw {m : Told H R} (f : Member m) (ℓ : H × H) : Measure (ℝ × Bool) :=
  (f.pktJitterLaw ℓ.1 ℓ.2).prod (dropLaw (f.lossProbability ℓ.1 ℓ.2))

/-- The law of the drop of one message. -/
theorem drawLaw_dropped {m : Told H R} (f : Member m) (ℓ : H × H) :
    drawLaw f ℓ {z | z.2 = true} = ENNReal.ofReal (f.lossProbability ℓ.1 ℓ.2) := by
  have hset : {z : ℝ × Bool | z.2 = true} = Set.univ ×ˢ {b : Bool | b = true} := by
    ext z
    simp
  have _ : IsProbabilityMeasure (f.pktJitterLaw ℓ.1 ℓ.2) := f.pktJitterLaw_prob _ _
  rw [hset, drawLaw, Measure.prod_prod, measure_univ, one_mul, dropLaw_true]

/-- Reading the jitter and the drop of a message from a draw is measurable. -/
theorem measurable_drawOf (ℓ : H × H) (n : ℕ) : Measurable (drawOf (R := R) ℓ n) :=
  ((measurable_pi_apply n).comp ((measurable_pi_apply ℓ.2).comp ((measurable_pi_apply ℓ.1).comp
    measurable_draw_pktJitter))).prodMk ((measurable_pi_apply n).comp
    ((measurable_pi_apply ℓ.2).comp ((measurable_pi_apply ℓ.1).comp measurable_draw_dropped)))

/-- The mask keeps the jitter and the drop of the messages below it. -/
theorem drawOf_maskDraw {c : H × H → ℕ} {ℓ : H × H} {n : ℕ} (h : n < c ℓ) (d : Draw H R) :
    drawOf ℓ n (maskDraw c d) = drawOf ℓ n d := by
  simp only [drawOf, maskDraw, Prod.mk.eta, h, ↓reduceIte]

end Known

section OneStep

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The draw of the next message of a link is independent of the other parts of the draw and of
the draws of the messages before it, for independent parts with i.i.d. extra jitters. -/
private theorem indep_linkCoord_sigmaBelow {ν : Measure (PartsSpace H R)} [IsProbabilityMeasure ν]
    (hν : iIndepFun (fun p (x : PartsSpace H R) => x p) ν)
    (hJ : ∀ ℓ : H × H, HasLaw (fun x : PartsSpace H R => x (.pktJitter ℓ.1 ℓ.2))
      (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw ℓ.1 ℓ.2) ν)
    (c : H × H → ℕ) (ℓ : H × H) :
    Indep (MeasurableSpace.comap (linkCoord (R := R) ℓ (c ℓ)) inferInstance)
      (sigmaBelow sigmaNonLink linkCoord c) ν := by
  have hle : ∀ ℓ : H × H, (⨆ q, MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance)
      ≤ MeasurableSpace.pi := fun ℓ => iSup_le fun q => (measurable_linkCoord ℓ q).comap_le
  have h₀ : (sigmaNonLink : MeasurableSpace (PartsSpace H R)) ≤ MeasurableSpace.pi :=
    measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun p =>
      (measurable_maskPart 0 p).comp (measurable_pi_apply p))
  have hYB : Indep (⨆ q ∈ ({c ℓ} : Set ℕ),
        MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance)
      (⨆ q ∈ {q | q < c ℓ}, MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance) ν :=
    indep_iSup_of_disjoint (fun q => (measurable_linkCoord ℓ q).comap_le)
      (iIndep_linkCoord hν ℓ (hJ ℓ)) (Set.disjoint_singleton_left.mpr (lt_irrefl (c ℓ)))
  have h1 := indep_sup_of_le
    (Y := MeasurableSpace.comap (linkCoord (R := R) ℓ (c ℓ)) inferInstance)
    (B := ⨆ q ∈ {q | q < c ℓ}, MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance)
    (M := ⨆ q, MeasurableSpace.comap (linkCoord (R := R) ℓ q) inferInstance)
    (C := sigmaNonLink ⊔ ⨆ ℓ', ⨆ (_ : ℓ' ≠ ℓ), ⨆ q,
      MeasurableSpace.comap (linkCoord (R := R) ℓ' q) inferInstance)
    (le_iSup_of_le (c ℓ) le_rfl) (iSup₂_le fun q _ => le_iSup_of_le q le_rfl) (hle ℓ)
    (sup_le h₀ (iSup₂_le fun ℓ' _ => hle ℓ'))
    (indep_of_indep_of_le_left hYB (le_iSup₂_of_le (c ℓ) rfl le_rfl))
    (indep_of_indep_of_le_right (indep_linkCoord_otherParts hν ℓ) (sigmaNonLink_sup_le ℓ))
  refine indep_of_indep_of_le_right h1 (sup_le (le_sup_of_le_right le_sup_left)
    (iSup_le fun ℓ' => ?_))
  by_cases h : ℓ' = ℓ
  · subst h
    exact le_sup_of_le_left le_rfl
  · exact le_sup_of_le_right (le_sup_of_le_right (iSup₂_le fun q _ =>
      le_iSup₂_of_le ℓ' h (le_iSup_of_le q le_rfl)))

/-- **The draw of the next message, on a known event** (`measure_known_inter_draw_eq`): when the
event `E` is known at the counts `q`, the probability that `E` happens and the jitter and drop of
the next message of the link `ℓ` lie in `A` is `P E` times the probability of `A` under the law
of one message. -/
theorem measure_known_inter_draw_eq [Finite H] [DecidableEq H] (hD : Prior m f P D)
    {q : Draw H R → H × H → ℕ} {E : Set (Draw H R)} (hE : KnownAt q E) (hqm : Measurable q)
    (ℓ : H × H) {A : Set (ℝ × Bool)} (hA : MeasurableSet A) :
    P {ω | D ω ∈ E ∧ drawOf ℓ (q (D ω) ℓ) (D ω) ∈ A} = P {ω | D ω ∈ E} * drawLaw f ℓ A := by
  obtain ⟨hY, hν, hJ, hDr⟩ := prior_parts hD
  have _ := hD.prob
  have hYD : ∀ ω, Draw.ofParts (partsOf D ω) = D ω := fun ω =>
    Draw.ofParts_eq _ (hD.split_swap ω)
  have _ : IsProbabilityMeasure (P.map (partsOf D)) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have h𝒢 : ∀ c : H × H → ℕ, sigmaBelow sigmaNonLink (linkCoord (R := R)) c
      ≤ MeasurableSpace.pi := fun c =>
    sup_le (measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun p =>
      (measurable_maskPart 0 p).comp (measurable_pi_apply p))) (iSup_le fun ℓ' => iSup₂_le
        fun q _ => (measurable_linkCoord ℓ' q).comap_le)
  set G : Set (PartsSpace H R) := {x | Draw.ofParts x ∈ E} with hG
  have hGc : ∀ c : H × H → ℕ, MeasurableSet[sigmaBelow sigmaNonLink linkCoord c]
      (G ∩ {x | q (Draw.ofParts x) = c}) := fun c => by
    have hset : G ∩ {x | q (Draw.ofParts x) = c}
        = maskParts c ⁻¹' (G ∩ {x | q (Draw.ofParts x) = c}) :=
      Set.ext fun x => (hE.known c (Draw.ofParts x)).symm
    rw [hset]
    exact measurable_maskParts c ((measurable_ofParts hE.measurable).inter
      ((hqm.comp measurable_ofParts) (measurableSet_singleton c)))
  have h := measure_inter_eval_counts_eq (P := P.map (partsOf D))
    (fun c => sigmaBelow sigmaNonLink (linkCoord (R := R)) c) h𝒢 measurable_linkCoord
    (fun c ℓ => indep_linkCoord_sigmaBelow hν hJ c ℓ)
    (μ := drawLaw f) (fun ℓ q => map_linkCoord hν ℓ (hJ ℓ) (hDr ℓ) q)
    (q := fun x => q (Draw.ofParts x)) hGc ℓ hA
  have hGm : MeasurableSet G := measurable_ofParts hE.measurable
  have hGA : MeasurableSet (G ∩ {x | linkCoord ℓ (q (Draw.ofParts x) ℓ) x ∈ A}) := by
    refine hGm.inter (measurableSet_preimage (measurable_eval_index
      (X := fun n => linkCoord (R := R) ℓ n) (measurable_linkCoord ℓ)
      ((measurable_pi_apply ℓ).comp (hqm.comp measurable_ofParts))) hA)
  rw [Measure.map_apply_of_aemeasurable hY hGA, Measure.map_apply_of_aemeasurable hY hGm] at h
  have e1 : partsOf D ⁻¹' (G ∩ {x | linkCoord ℓ (q (Draw.ofParts x) ℓ) x ∈ A})
      = {ω | D ω ∈ E ∧ drawOf ℓ (q (D ω) ℓ) (D ω) ∈ A} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, hG, Set.mem_ofPred_eq, hYD]
    rfl
  have e2 : partsOf D ⁻¹' G = {ω | D ω ∈ E} := by
    ext ω
    simp only [Set.mem_preimage, hG, Set.mem_ofPred_eq, hYD]
  rwa [e1, e2] at h

end OneStep

section Chosen

variable {H : Type} {R : ℕ} {T : Type} [LinearOrder T]

/-- **A message that a run chooses** (`ChosenMessage`). A run sends its messages one after the
other, at positions `t`; before the position `t` it has sent `q t d` messages on each link. The
message is on the link `link`; for the draws in `isAt t` it is the one at the position `t`, which
is known before it is sent; it has at most one position; and its link has one message more at every
later position. -/
structure ChosenMessage (q : T → Draw H R → H × H → ℕ) where
  /-- The link of the message. -/
  link : H × H
  /-- The draws for which the message is the one at a position. -/
  isAt : T → Set (Draw H R)
  /-- Whether the message is the one at a position is known before it is sent. -/
  known : ∀ t, KnownAt (q t) (isAt t)
  /-- The message has at most one position. -/
  unique : ∀ t t', t ≠ t' → Disjoint (isAt t) (isAt t')
  /-- At later positions its link has at least one message more. -/
  next : ∀ t t', t < t' → ∀ d ∈ isAt t, q t d link < q t' d link

variable {q : T → Draw H R → H × H → ℕ}

/-- The draws for which the message is sent at a position in `S` and its jitter and drop lie in
`A`. -/
def ChosenMessage.sentIn (x : ChosenMessage q) (S : Set T) (A : Set (ℝ × Bool)) :
    Set (Draw H R) :=
  {d | ∃ t ∈ S, d ∈ x.isAt t ∧ drawOf x.link (q t d x.link) d ∈ A}

/-- **The draw of a chosen message is known after it**: when the event `E` is known at the position
`t` and implies that the message is there, then the event that `E` happens and the jitter and drop
of the message lie in `A` is known at every later position. -/
theorem ChosenMessage.knownAt_after (x : ChosenMessage q) (hq : ∀ t, KnownAt (q t) Set.univ)
    (hqm : ∀ t, Measurable (q t)) (hmono : ∀ d, Monotone fun t => q t d) {t t' : T} (htt : t < t')
    {E : Set (Draw H R)} (hE : KnownAt (q t) E) (hEx : E ⊆ x.isAt t) {A : Set (ℝ × Bool)}
    (hA : MeasurableSet A) :
    KnownAt (q t') (E ∩ {d | drawOf x.link (q t d x.link) d ∈ A}) := by
  have hm : Measurable fun d : Draw H R => drawOf x.link (q t d x.link) d := by
    have h : Measurable fun p : Draw H R × ℕ => drawOf x.link p.2 p.1 :=
      measurable_from_prod_countable_left fun n => measurable_drawOf x.link n
    exact h.comp (measurable_id.prodMk ((measurable_pi_apply x.link).comp (hqm t)))
  refine .of_mem_iff (hq t') (hE.measurable.inter (hm hA)) fun c d hc => ?_
  have hE' := (KnownAt.mono (fun d => hmono d htt.le) (hq t) (hq t') hE)
  have hcount : q t (maskDraw c d) = q t d :=
    KnownAt.count_of_le (fun d => hmono d htt.le) (hq t) hc
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, (hq t').mem_iff hE' hc]
  refine and_congr_right fun hd => ?_
  have hlt : q t d x.link < c x.link := by
    rw [← hc]
    exact x.next t t' htt d (hEx hd)
  rw [hcount, drawOf_maskDraw hlt]

end Chosen

section ChosenProbability

variable {H : Type} {R : ℕ} {T : Type} [LinearOrder T] {q : T → Draw H R → H × H → ℕ}
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {D : Ω → Draw H R}

/-- The case of `measure_chosen_sentIn_le` for messages at positions in an upper set `S`. -/
private theorem measure_chosen_sentIn_le_aux [Finite H] [DecidableEq H] [Countable T]
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t)) {A : Set (ℝ × Bool)}
    (hA : MeasurableSet A) {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link A ≤ p a) (n : ℕ) :
    ∀ (U : Finset κ) (S : Set T) (F : Set (Draw H R)), U.card = n → IsUpperSet S →
      MeasurableSet F → (∀ t ∈ S, KnownAt (q t) F) →
      P {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn S A} ≤ P {ω | D ω ∈ F} * ∏ a ∈ U, p a := by
  have _ := hD.prob
  induction n with
  | zero =>
    intro U S F hU _ _ _
    rw [Finset.card_eq_zero.1 hU]
    simp
  | succ n ih =>
    intro U S F hU hS hFm hF
    -- the first of the messages of `U` that is sent, and its position
    set G : U × T → Set (Draw H R) := fun i =>
      {d | i.2 ∈ S} ∩ (F ∩ (x i.1).isAt i.2 ∩ ⋂ b : U.erase i.1.1, ⋂ t' : {t' // t' ≤ i.2 ∧ t' ∈ S},
        ((x b.1).isAt t'.1)ᶜ) with hG
    have hGknown : ∀ i : U × T, KnownAt (q i.2) (G i) := fun i => by
      by_cases hi : i.2 ∈ S
      · have huniv : {d : Draw H R | i.2 ∈ S} = Set.univ := Set.eq_univ_of_forall fun _ => hi
        simp only [hG, huniv, Set.univ_inter]
        refine KnownAt.inter (hq _) (KnownAt.inter (hq _) (hF _ hi) ((x i.1).known i.2))
          (KnownAt.iInter (hq _) fun b => KnownAt.iInter (hq _) fun t' => KnownAt.compl (hq _) ?_)
        exact KnownAt.mono (fun d => hmono d t'.2.1) (hq _) (hq _) ((x b.1).known t'.1)
      · have hempty : G i = ∅ := by
          simp only [hG]
          exact Set.eq_empty_of_forall_notMem fun d hd => hi hd.1
        rw [hempty]
        exact ⟨MeasurableSet.empty, fun c d => by simp⟩
    have hGx : ∀ i : U × T, G i ⊆ (x i.1).isAt i.2 := fun i d hd => hd.2.1.2
    have hGS : ∀ (i : U × T) d, d ∈ G i → i.2 ∈ S := fun i d hd => hd.1
    have hGF : ∀ i : U × T, G i ⊆ F := fun i d hd => hd.2.1.1
    have hGout : ∀ (i : U × T) d, d ∈ G i → ∀ b ∈ U, b ≠ i.1.1 → ∀ t' ≤ i.2, t' ∈ S →
        d ∉ (x b).isAt t' := fun i d hd b hb hbi t' ht' hS' =>
      Set.mem_iInter.1 (Set.mem_iInter.1 hd.2.2 ⟨b, Finset.mem_erase.2 ⟨hbi, hb⟩⟩) ⟨t', ht', hS'⟩
    have hdisj : Pairwise (Function.onFun Disjoint G) := by
      rintro ⟨a, t⟩ ⟨b, t'⟩ hne
      refine Set.disjoint_left.2 fun d hd hd' => ?_
      by_cases hab : a = b
      · subst hab
        have htt : t ≠ t' := fun h => hne (by rw [h])
        exact Set.disjoint_left.1 ((x a).unique t t' htt) (hGx _ hd) (hGx _ hd')
      · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        rcases le_total t t' with h | h
        · exact hGout (b, t') d hd' a.1 a.2 hab' t h (hGS _ _ hd) (hGx _ hd)
        · exact hGout (a, t) d hd b.1 b.2 hab'.symm t' h (hGS _ _ hd') (hGx _ hd')
    set B : U × T → Set (Draw H R) := fun i =>
      G i ∩ {d | drawOf (x i.1).link (q i.2 d (x i.1).link) d ∈ A} with hB
    have hcover : {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn S A}
        ⊆ ⋃ i : U × T, {ω | D ω ∈ B i
          ∧ ∀ b ∈ U.erase i.1.1, D ω ∈ (x b).sentIn (S ∩ Set.Ioi i.2) A} := by
      rintro ω ⟨hωF, hω⟩
      have hUne : U.Nonempty := Finset.card_pos.1 (by omega)
      have : Nonempty T := ⟨(hω _ hUne.choose_spec).choose⟩
      choose! τ hτS hτat hτA using hω
      obtain ⟨a, haU, hamin⟩ := U.exists_min_image τ hUne
      have hlt : ∀ b ∈ U, b ≠ a → τ a < τ b := fun b hb hba => by
        refine lt_of_le_of_ne (hamin b hb) fun heq => ?_
        have h1 := hτat a haU
        rw [heq] at h1
        exact Set.disjoint_left.1 (hdis a b (Ne.symm hba) (τ b)) h1 (hτat b hb)
      refine Set.mem_iUnion.2 ⟨(⟨a, haU⟩, τ a), ⟨⟨hτS a haU, ⟨hωF, hτat a haU⟩, ?_⟩, hτA a haU⟩,
        fun b hb => ?_⟩
      · refine Set.mem_iInter.2 fun b => Set.mem_iInter.2 fun t' hmem => ?_
        obtain ⟨hba, hbU⟩ := Finset.mem_erase.1 b.2
        have heq : t'.1 = τ b.1 := by
          by_contra hne
          exact Set.disjoint_left.1 ((x b.1).unique _ _ hne) hmem (hτat b.1 hbU)
        exact absurd t'.2.1 (not_le.2 (heq ▸ hlt b.1 hbU hba))
      · obtain ⟨hba, hbU⟩ := Finset.mem_erase.1 hb
        exact ⟨τ b, ⟨hτS b hbU, hlt b hbU hba⟩, hτat b hbU, hτA b hbU⟩
    have hone : ∀ i : U × T, P {ω | D ω ∈ B i
          ∧ ∀ b ∈ U.erase i.1.1, D ω ∈ (x b).sentIn (S ∩ Set.Ioi i.2) A}
        ≤ P {ω | D ω ∈ G i} * ∏ a ∈ U, p a := fun i => by
      have hBm : MeasurableSet (B i) := by
        have h : Measurable fun d : Draw H R =>
            drawOf (x i.1).link (q i.2 d (x i.1).link) d :=
          (measurable_from_prod_countable_left (f := fun p : Draw H R × ℕ =>
            drawOf (x i.1).link p.2 p.1) fun n => measurable_drawOf (x i.1).link n).comp
            (measurable_id.prodMk ((measurable_pi_apply (x i.1).link).comp (hqm i.2)))
        exact (hGknown i).measurable.inter (h hA)
      have h1 := ih (U.erase i.1.1) (S ∩ Set.Ioi i.2) (B i)
        (by rw [Finset.card_erase_of_mem i.1.2, hU]; rfl) (hS.inter (IsUpperSet.Ioi i.2)) hBm
        fun t ht => (x i.1).knownAt_after hq hqm hmono ht.2 (hGknown i) (hGx i) hA
      have h2 : P {ω | D ω ∈ B i} ≤ P {ω | D ω ∈ G i} * p i.1 := by
        have h := measure_known_inter_draw_eq hD (hGknown i) (hqm i.2) (x i.1).link hA
        exact h.le.trans (mul_le_mul' le_rfl (hp i.1))
      refine h1.trans ((mul_le_mul' h2 le_rfl).trans_eq ?_)
      rw [mul_assoc, Finset.mul_prod_erase U p i.1.2]
    have hnull : ∀ i : U × T, NullMeasurableSet {ω | D ω ∈ G i} P := fun i =>
      hD.aemeasurable.nullMeasurable (hGknown i).measurable
    calc P {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn S A}
        ≤ ∑' i : U × T, P {ω | D ω ∈ B i
            ∧ ∀ b ∈ U.erase i.1.1, D ω ∈ (x b).sentIn (S ∩ Set.Ioi i.2) A} :=
          (measure_mono hcover).trans (measure_iUnion_le _)
      _ ≤ ∑' i : U × T, P {ω | D ω ∈ G i} * ∏ a ∈ U, p a := tsum_le_tsum hone
      _ = (∑' i : U × T, P {ω | D ω ∈ G i}) * ∏ a ∈ U, p a := ENNReal.tsum_mul_right
      _ ≤ P {ω | D ω ∈ F} * ∏ a ∈ U, p a := by
          refine mul_le_mul' ?_ le_rfl
          refine (tsum_meas_le_meas_iUnion_of_disjoint₀ P hnull fun i j hij =>
            ((hdisj hij).preimage D).aedisjoint).trans (measure_mono ?_)
          exact Set.iUnion_subset fun i ω hω => hGF i hω

/-- **Messages that a run chooses, in any order, fail independently**
(`measure_chosen_sentIn_le`). Let a run choose finitely many different messages `x a`, `a ∈ U`,
each known before it is sent; their order may depend on the run. Let `F` be an event that does not
depend on the jitters and drops of the messages. The probability that `F` happens and all the
messages of `U` are sent with jitters and drops in `A` is at most `P F` times the product of bounds
`p a` of the probability of `A` for one message of the link of `x a`. -/
theorem measure_chosen_sentIn_le [Finite H] [DecidableEq H] [Countable T]
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t)) {A : Set (ℝ × Bool)}
    (hA : MeasurableSet A) {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link A ≤ p a)
    (U : Finset κ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ A}
      ≤ P {ω | D ω ∈ F} * ∏ a ∈ U, p a :=
  measure_chosen_sentIn_le_aux hD hq hqm hmono x hdis hA hp U.card U Set.univ F rfl isUpperSet_univ
    hF.1 fun t _ => hF.knownAt (hq t)

/-- **Groups of messages that a run chooses** (`measure_chosen_groups_le`): the setting of
`measure_chosen_sentIn_le`, with disjoint groups `M i` of messages. The probability that `F`
happens, some message of every group `M i`, `i ∈ J`, is sent with its jitter and drop in `A`, and so
are all the messages of `S`, is at most `P F` times the product of the sums of the bounds over the
groups and of the bounds over `S`. -/
theorem measure_chosen_groups_le [Finite H] [DecidableEq H] [Countable T]
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t)) {A : Set (ℝ × Bool)}
    (hA : MeasurableSet A) {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link A ≤ p a)
    (J : Finset ℕ) (M : ℕ → Finset κ) (S : Finset κ)
    (hM : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → Disjoint (M i) (M i')) (hS : ∀ i ∈ J, Disjoint (M i) S)
    {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ (∀ i ∈ J, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∀ a ∈ S, D ω ∈ (x a).sentIn Set.univ A}
      ≤ P {ω | D ω ∈ F} * ((∏ i ∈ J, ∑ a ∈ M i, p a) * ∏ a ∈ S, p a) := by
  set U : ((i : ℕ) → i ∈ J → κ) → Finset κ := fun g => (J.attach.image fun i => g i.1 i.2) ∪ S
    with hU
  have hcover : {ω | D ω ∈ F ∧ (∀ i ∈ J, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∀ a ∈ S, D ω ∈ (x a).sentIn Set.univ A}
      ⊆ ⋃ g ∈ J.pi M, {ω | D ω ∈ F ∧ ∀ a ∈ U g, D ω ∈ (x a).sentIn Set.univ A} := by
    rintro ω ⟨hωF, hωJ, hωS⟩
    choose g hgM hg using hωJ
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_pi.2 hgM)) ⟨hωF, fun a ha => ?_⟩
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      exact hg i.1 i.2
    · exact hωS a ha
  have hprod : ∀ g ∈ J.pi M, ∏ a ∈ U g, p a = (∏ i ∈ J.attach, p (g i.1 i.2)) * ∏ a ∈ S, p a := by
    intro g hg
    rw [Finset.mem_pi] at hg
    have hdisjU : Disjoint (J.attach.image fun i => g i.1 i.2) S :=
      Finset.disjoint_left.2 fun a ha haS => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        exact Finset.disjoint_left.1 (hS i.1 i.2) (hg i.1 i.2) haS
    rw [Finset.prod_union hdisjU, Finset.prod_image]
    intro i _ i' _ hii
    by_contra hne
    refine Finset.disjoint_left.1 (hM i.1 i.2 i'.1 i'.2 fun h => hne (Subtype.ext h))
      (hg i.1 i.2) ?_
    rw [show g i.1 i.2 = g i'.1 i'.2 from hii]
    exact hg i'.1 i'.2
  calc P {ω | D ω ∈ F ∧ (∀ i ∈ J, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∀ a ∈ S, D ω ∈ (x a).sentIn Set.univ A}
      ≤ ∑ g ∈ J.pi M, P {ω | D ω ∈ F ∧ ∀ a ∈ U g, D ω ∈ (x a).sentIn Set.univ A} :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ g ∈ J.pi M, P {ω | D ω ∈ F} * ((∏ i ∈ J.attach, p (g i.1 i.2)) * ∏ a ∈ S, p a) :=
        Finset.sum_le_sum fun g hg => (hprod g hg) ▸
          measure_chosen_sentIn_le hD hq hqm hmono x hdis hA hp (U g) hF
    _ = P {ω | D ω ∈ F} * ((∏ i ∈ J, ∑ a ∈ M i, p a) * ∏ a ∈ S, p a) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.prod_sum]

/-- **The first and the last attempt that fail at their times**: when all `K` attempts fail at their
times or are dropped, and so do the `r` messages of `S ⊆ O`, then either all attempts are dropped
and so are `r` messages of `O`, or all attempts are dropped and a message of `O` fails at its time,
or there are a first attempt `a` and a last attempt `a + s` that fail at their times, and all
attempts before and after them are dropped. -/
private theorem attempts_cases {κ : Type} {K r : ℕ} {timed dropped : ℕ → Prop}
    {timedO droppedO : κ → Prop} {O S : Finset κ} (hall : ∀ i < K, timed i ∨ dropped i)
    (hSO : S ⊆ O) (hSr : S.card = r) (hS : ∀ a ∈ S, timedO a ∨ droppedO a) :
    ((∃ S ∈ O.powersetCard r, (∀ i ∈ Finset.range K, dropped i) ∧ ∀ a ∈ S, droppedO a)
      ∨ ∃ a ∈ O, timedO a ∧ ∀ i ∈ Finset.range K, dropped i)
      ∨ ∃ s ∈ Finset.range K, ∃ a ∈ Finset.range (K - s), (timed a ∧ timed (a + s))
        ∧ ∀ i ∈ (Finset.range K).filter fun i => i < a ∨ a + s < i, dropped i := by
  classical
  set N : Finset ℕ := (Finset.range K).filter fun i => timed i with hN
  rcases N.eq_empty_or_nonempty with hne | hne
  · have hU : ∀ i ∈ Finset.range K, dropped i := fun i hi =>
      (hall i (Finset.mem_range.1 hi)).resolve_left fun h =>
        Finset.notMem_empty i (hne ▸ Finset.mem_filter.2 ⟨hi, h⟩)
    refine Or.inl ?_
    by_cases hx : ∃ a ∈ S, timedO a
    · obtain ⟨a, haS, haT⟩ := hx
      exact Or.inr ⟨a, hSO haS, haT, hU⟩
    · exact Or.inl ⟨S, Finset.mem_powersetCard.2 ⟨hSO, hSr⟩, hU, fun a ha =>
        (hS a ha).resolve_left fun h => hx ⟨a, ha, h⟩⟩
  · have ha := Finset.mem_filter.1 (N.min'_mem hne)
    have hb := Finset.mem_filter.1 (N.max'_mem hne)
    have hle : N.min' hne ≤ N.max' hne := N.min'_le_max' hne
    have hbK := Finset.mem_range.1 hb.1
    refine Or.inr ⟨N.max' hne - N.min' hne, Finset.mem_range.2 (by omega), N.min' hne,
      Finset.mem_range.2 (by omega), ⟨ha.2, ?_⟩, fun i hi => ?_⟩
    · rw [Nat.add_sub_cancel' hle]
      exact hb.2
    · obtain ⟨hiK, hout⟩ := Finset.mem_filter.1 hi
      refine (hall i (Finset.mem_range.1 hiK)).resolve_left fun hmem => ?_
      have hiN : i ∈ N := Finset.mem_filter.2 ⟨hiK, hmem⟩
      have h₁ := N.min'_le i hiN
      have h₂ := N.le_max' i hiN
      omega

/-- The sum of the bounds of the cases of `attempts_cases` is `attemptsBound`. -/
private theorem sum_attempts_eq {κ : Type} (O : Finset κ) (K r : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    {d : ℕ → ℝ} (hd0 : ∀ s, 0 ≤ d s) :
    (∑ _S ∈ O.powersetCard r, ENNReal.ofReal (p ^ K * p ^ r)
          + ∑ _b ∈ O, ENNReal.ofReal (p ^ K * d 0))
        + ∑ s ∈ Finset.range K, ∑ _a ∈ Finset.range (K - s),
            ENNReal.ofReal (p ^ (K - 1 - s) * d s)
      = ENNReal.ofReal (attemptsBound K O.card r p d) := by
  have hnn : ∀ s, 0 ≤ p ^ (K - 1 - s) * d s := fun s => mul_nonneg (pow_nonneg hp0 _) (hd0 s)
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
  rw [attemptsBound, ENNReal.ofReal_add (mul_nonneg (pow_nonneg hp0 _) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (mul_nonneg (Nat.cast_nonneg _) (hd0 0))))
      (Finset.sum_nonneg fun s _ => by
        rw [mul_assoc]
        exact mul_nonneg (Nat.cast_nonneg _) (hnn s)),
    ENNReal.ofReal_sum_of_nonneg fun s _ => by
      rw [mul_assoc]
      exact mul_nonneg (Nat.cast_nonneg _) (hnn s)]
  congr 1
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp0 _)))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp0 _) (hd0 0)))]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- **All attempts of a run and the code block fail** (`chosen_attempts_fail_le`): the bound
`attemptsBound` of `FastArqBounds` for messages that a run chooses, in any order
(`measure_chosen_groups_le`). Attempt `i < K` fails when the draw is in `T i`, a failure at its
time, or when some message of its group `M i` is sent with its jitter and drop in `A`; the other
messages `a ∈ O` fail when the draw is in `TO a`, or when they are sent with jitter and drop in
`A`; at least `r` messages of `O` fail too. The bounds of the probabilities of `A` sum to at most
`p` over each group and are at most `p` for each message of `O`; `d s` bounds the probability that
two attempts `s` apart both fail at their times, and `d 0` also that of `TO a`. -/
theorem chosen_attempts_fail_le [Finite H] [DecidableEq H] [Countable T]
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t)) {A : Set (ℝ × Bool)}
    (hA : MeasurableSet A) {pm : κ → ℝ≥0∞} (hpm : ∀ a, drawLaw f (x a).link A ≤ pm a)
    {K r : ℕ} {M : ℕ → Finset κ} {O : Finset κ}
    (hM : ∀ i < K, ∀ i' < K, i ≠ i' → Disjoint (M i) (M i')) (hO : ∀ i < K, Disjoint (M i) O)
    {TA : ℕ → Set (Draw H R)} {TO : κ → Set (Draw H R)} (hTA : ∀ i, MaskInvariant (TA i))
    (hTO : ∀ a, MaskInvariant (TO a)) {p : ℝ} (hp0 : 0 ≤ p)
    (hpM : ∀ i < K, ∑ a ∈ M i, pm a ≤ ENNReal.ofReal p) (hpO : ∀ a ∈ O, pm a ≤ ENNReal.ofReal p)
    {d : ℕ → ℝ} (hd0 : ∀ s, 0 ≤ d s)
    (hd : ∀ a s, a + s < K → P {ω | D ω ∈ TA a ∩ TA (a + s)} ≤ ENNReal.ofReal (d s))
    (hdO : ∀ a ∈ O, P {ω | D ω ∈ TO a} ≤ ENNReal.ofReal (d 0)) :
    P {ω | (∀ i < K, D ω ∈ TA i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ a ∈ S, D ω ∈ TO a ∨ D ω ∈ (x a).sentIn Set.univ A}
      ≤ ENNReal.ofReal (attemptsBound K O.card r p d) := by
  have huniv : MaskInvariant (Set.univ : Set (Draw H R)) := ⟨.univ, fun _ _ => Iff.rfl⟩
  have hgroups := fun (J : Finset ℕ) (S : Finset κ) (hJ : ∀ i ∈ J, i < K) (hSO : S ⊆ O)
      {F : Set (Draw H R)} (hF : MaskInvariant F) =>
    (measure_chosen_groups_le hD hq hqm hmono x hdis hA hpm J M S
      (fun i hi i' hi' => hM i (hJ i hi) i' (hJ i' hi'))
      (fun i hi => (hO i (hJ i hi)).mono_right hSO) hF).trans (mul_le_mul' le_rfl (mul_le_mul'
        (Finset.prod_le_prod fun i hi => hpM i (hJ i hi))
        (Finset.prod_le_prod fun a ha => hpO a (hSO ha))))
  simp only [Finset.prod_const] at hgroups
  set oth : ℕ → ℕ → Finset ℕ := fun a s => (Finset.range K).filter fun i => i < a ∨ a + s < i
  have hoth : ∀ a s, a + s < K → (oth a s).card = K - 1 - s := fun a s h => by
    have hset : oth a s = Finset.range a ∪ Finset.Ico (a + s + 1) K := by
      ext i
      simp only [oth, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hi hi' => by
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico] at hi'
      omega), Finset.card_range, Nat.card_Ico]
    omega
  set G₁ : Finset κ → Set Ω := fun S => {ω | D ω ∈ Set.univ
    ∧ (∀ i ∈ Finset.range K, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
    ∧ ∀ a ∈ S, D ω ∈ (x a).sentIn Set.univ A}
  set G₂ : κ → Set Ω := fun b => {ω | D ω ∈ TO b
    ∧ (∀ i ∈ Finset.range K, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
    ∧ ∀ a ∈ (∅ : Finset κ), D ω ∈ (x a).sentIn Set.univ A}
  set G₃ : ℕ → ℕ → Set Ω := fun s a => {ω | D ω ∈ TA a ∩ TA (a + s)
    ∧ (∀ i ∈ oth a s, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
    ∧ ∀ a ∈ (∅ : Finset κ), D ω ∈ (x a).sentIn Set.univ A}
  have hcover : {ω | (∀ i < K, D ω ∈ TA i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A)
        ∧ ∃ S ⊆ O, S.card = r ∧ ∀ a ∈ S, D ω ∈ TO a ∨ D ω ∈ (x a).sentIn Set.univ A}
      ⊆ ((⋃ S ∈ O.powersetCard r, G₁ S) ∪ ⋃ b ∈ O, G₂ b)
        ∪ ⋃ s ∈ Finset.range K, ⋃ a ∈ Finset.range (K - s), G₃ s a := by
    rintro ω ⟨hall, S, hSO, hSr, hS⟩
    rcases attempts_cases (timed := fun i => D ω ∈ TA i) (timedO := fun a => D ω ∈ TO a) hall hSO
      hSr hS with (⟨S', hS', h₁, h₂⟩ | ⟨b, hb, h₁, h₂⟩) | ⟨s, hs, a, ha, h₁, h₂⟩
    · exact Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hS') ⟨trivial, h₁, h₂⟩))
    · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hb) ⟨h₁, h₂, by simp⟩))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hs) (Set.mem_biUnion (Finset.mem_coe.2 ha)
        ⟨⟨h₁.1, h₁.2⟩, h₂, by simp⟩))
  have hpow : ∀ n : ℕ, ENNReal.ofReal p ^ n = ENNReal.ofReal (p ^ n) := fun n =>
    (ENNReal.ofReal_pow hp0 n).symm
  have _ := hD.prob
  have h₁ : ∀ S ∈ O.powersetCard r, P (G₁ S) ≤ ENNReal.ofReal (p ^ K * p ^ r) := fun S hS => by
    obtain ⟨hSO, hSr⟩ := Finset.mem_powersetCard.1 hS
    refine (hgroups (Finset.range K) S (fun i hi => Finset.mem_range.1 hi) hSO huniv).trans ?_
    rw [Finset.card_range, hSr, hpow, hpow, ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]
    exact (mul_le_mul' prob_le_one le_rfl).trans_eq (one_mul _)
  have h₂ : ∀ b ∈ O, P (G₂ b) ≤ ENNReal.ofReal (p ^ K * d 0) := fun b hb => by
    refine (hgroups (Finset.range K) ∅ (fun i hi => Finset.mem_range.1 hi)
      (Finset.empty_subset _) (hTO b)).trans ?_
    rw [Finset.card_range, Finset.card_empty, pow_zero, mul_one, hpow, mul_comm,
      ENNReal.ofReal_mul (pow_nonneg hp0 _)]
    exact mul_le_mul' le_rfl (hdO b hb)
  have h₃ : ∀ s ∈ Finset.range K, ∀ a ∈ Finset.range (K - s),
      P (G₃ s a) ≤ ENNReal.ofReal (p ^ (K - 1 - s) * d s) := fun s hs a ha => by
    rw [Finset.mem_range] at hs ha
    have has : a + s < K := by omega
    refine (hgroups (oth a s) ∅ (fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      (Finset.empty_subset _) (F := TA a ∩ TA (a + s)) ⟨(hTA a).1.inter (hTA (a + s)).1, fun c d =>
        and_congr ((hTA a).2 c d) ((hTA (a + s)).2 c d)⟩).trans ?_
    rw [hoth a s has, Finset.card_empty, pow_zero, mul_one, hpow, mul_comm,
      ENNReal.ofReal_mul (pow_nonneg hp0 _)]
    exact mul_le_mul' le_rfl (hd a s has)
  have hnn : ∀ s, 0 ≤ p ^ (K - 1 - s) * d s := fun s => mul_nonneg (pow_nonneg hp0 _) (hd0 s)
  calc P _ ≤ (∑ S ∈ O.powersetCard r, P (G₁ S) + ∑ b ∈ O, P (G₂ b))
        + ∑ s ∈ Finset.range K, ∑ a ∈ Finset.range (K - s), P (G₃ s a) := by
        refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _)
            (measure_biUnion_finset_le _ _))) ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun s _ => measure_biUnion_finset_le _ _))))
    _ ≤ (∑ _S ∈ O.powersetCard r, ENNReal.ofReal (p ^ K * p ^ r)
          + ∑ _b ∈ O, ENNReal.ofReal (p ^ K * d 0))
        + ∑ s ∈ Finset.range K, ∑ _a ∈ Finset.range (K - s),
            ENNReal.ofReal (p ^ (K - 1 - s) * d s) :=
        add_le_add (add_le_add (Finset.sum_le_sum h₁) (Finset.sum_le_sum h₂))
          (Finset.sum_le_sum fun s hs => Finset.sum_le_sum (h₃ s hs))
    _ = ENNReal.ofReal (attemptsBound K O.card r p d) := sum_attempts_eq O K r hp0 hd0

end ChosenProbability

/-! ## The messages of a run, one after the other -/

section RunPositions

open scoped Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H] {m : Told H R} {f : Member m}

/-- The host that handles the next event of a run, and the event as the host observes it. -/
def stepEvent (m : Told H R) (f : Member m) (d : Draw H R) (st : State H R Msg) :
    Option (H × Event H R Msg) :=
  match earliest (keyM m f d st) st.due with
  | some (.handed b) => some (m.sender, ⟨d.readingAtM f m.sender (d.handedAtM f b),
      .handed (d.bringsAtM f b) (d.captureReportedAtM f b)⟩)
  | some (.asked r b) => some (m.host r, ⟨d.readingAtM f (m.host r) (d.askedAtM f r b),
      .asked r (List.range' (b * m.devBlockSize (some (m.device r)))
        (m.devBlockSize (some (m.device r)))) (d.speakerReportedAtM f r b)⟩)
  | some (.arrival p) => st.inFlight[p]?.map fun msg => (msg.destination,
      ⟨d.readingAtM f msg.destination msg.arrival, .received msg.origin msg.contents msg.frames
        (d.readingAtM f msg.destination msg.reached)⟩)
  | some (.timer p) => st.timers[p]?.map fun u => (u.host, ⟨d.readingAtM f u.host u.time, .timer⟩)
  | none => none

/-- The next event of a run does not depend on the jitters and drops of the messages. -/
theorem stepEvent_maskDraw (c : H × H → ℕ) (d : Draw H R) (st : State H R Msg) :
    stepEvent m f (maskDraw c d) st = stepEvent m f d st := by
  have hkey : keyM m f (maskDraw c d) st = keyM m f d st := by
    funext e
    cases e <;> rfl
  unfold stepEvent
  simp only [hkey, maskDraw_nonLink c d, maskDraw_bringsAtM c d]

/-- Sending messages does not change the views. -/
theorem sendAllM_views (d : Draw H R) (st : State H R Msg) (h : H) (t : Time) (held : Finset ℕ)
    (sends : List (H × Msg × Finset ℕ)) : (sendAllM m f d st h t held sends).views = st.views := by
  induction sends generalizing st with
  | nil => rfl
  | cons msg l ih => exact ih _

/-- The numbers of messages sent after sending a list of messages. -/
theorem sendAllM_sentCount_eq (d : Draw H R) (st : State H R Msg) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × Finset ℕ)) (h' j : H) :
    (sendAllM m f d st h t held sends).sentCount h' j
      = st.sentCount h' j + if h' = h then sends.countP (fun s => decide (s.1 = j)) else 0 := by
  induction sends generalizing st with
  | nil => simp [sendAllM]
  | cons msg l ih =>
    change (sendAllM m f d (sendM m f d st h t msg.1 msg.2.1 _) h t held l).sentCount h' j = _
    rw [ih, List.countP_cons]
    by_cases hh : h' = h
    · subst hh
      by_cases hj : msg.1 = j
      · subst hj
        simp only [sendM, Function.update_self, ↓reduceIte, decide_true]
        omega
      · simp only [sendM, Function.update_self, Function.update_of_ne (Ne.symm hj), ↓reduceIte, hj,
          decide_false, Bool.false_eq_true, Nat.add_zero]
    · simp only [sendM, Function.update_of_ne hh, hh, ↓reduceIte, Nat.add_zero]

/-- The views and the numbers of messages sent after a step of a run. -/
theorem stepM_views_sentCount (σ : Solution H R Msg) (la : ℕ+) (d : Draw H R)
    (st : State H R Msg) :
    (stepEvent m f d st = none ∧ (stepM σ m f la d st).views = st.views
        ∧ (stepM σ m f la d st).sentCount = st.sentCount)
      ∨ ∃ h ev, stepEvent m f d st = some (h, ev)
        ∧ (stepM σ m f la d st).views = Function.update st.views h (st.views h ++ [ev])
        ∧ ∀ h' j, (stepM σ m f la d st).sentCount h' j = st.sentCount h' j
          + if h' = h then (σ h (st.views h ++ [ev])).sends.countP (fun s => decide (s.1 = j))
            else 0 := by
  have hhandle : ∀ (st' : State H R Msg) (h : H) (t : Time) (obs : Observation H R Msg),
      (handleM σ m f la d st' h t obs).views
          = Function.update st'.views h (st'.views h ++ [⟨d.readingAtM f h t, obs⟩])
        ∧ ∀ h' j, (handleM σ m f la d st' h t obs).sentCount h' j = st'.sentCount h' j
          + if h' = h then (σ h (st'.views h ++ [⟨d.readingAtM f h t, obs⟩])).sends.countP
              (fun s => decide (s.1 = j)) else 0 := fun st' h t obs =>
    ⟨sendAllM_views d _ h t _ _, sendAllM_sentCount_eq d _ h t _ _⟩
  unfold stepEvent stepM
  rcases he : earliest (keyM m f d st) st.due with _ | ⟨b⟩ | ⟨r, b⟩ | ⟨p⟩ | ⟨p⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨_, _, rfl, hhandle st _ _ _⟩
  · exact Or.inr ⟨_, _, rfl, hhandle st _ _ _⟩
  · dsimp only [stepDispatch]
    cases hp : st.inFlight[p]? with
    | none => exact Or.inl ⟨rfl, rfl, rfl⟩
    | some msg => exact Or.inr ⟨_, _, rfl, hhandle { st with inFlight := _ } _ _ _⟩
  · dsimp only [stepDispatch]
    cases hp : st.timers[p]? with
    | none => exact Or.inl ⟨rfl, rfl, rfl⟩
    | some u => exact Or.inr ⟨_, _, rfl, hhandle { st with timers := _ } _ _ _⟩

omit [DecidableEq H] in
/-- The view of a host in a coded run has as many events as in the run of its simulator. -/
theorem codedSimView_length (v : List (Event H R (Msg × CodedSend))) :
    (codedSimView v).1.length = v.length := by
  have key : ∀ (l : List (Event H R (Msg × CodedSend))) acc,
      (l.foldl codedSimStep acc).1.length = acc.1.length + l.length := by
    intro l
    induction l with
    | nil => exact fun acc => rfl
    | cons e l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.length_cons]
      have : (codedSimStep acc e).1.length = acc.1.length + 1 := by
        unfold codedSimStep
        rcases e with ⟨ρ, obs⟩
        cases obs with
        | handed _ _ => simp
        | asked _ _ _ => simp
        | received o c fr st =>
          rcases c with ⟨c, s⟩
          cases s <;> simp
        | timer => simp
      omega
  have h := key v ([], fun _ => ∅, ∅)
  rwa [List.length_nil, Nat.zero_add] at h

/-- **What host `h` sends at step `n` of a coded run** (`emitted`): the sends of its action at the
event of the step, when it handles that event, and nothing otherwise. -/
def emitted (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m) (la : ℕ+) (n : ℕ) (h : H)
    (d : Draw H R) : List (H × Msg × CodedSend) :=
  if ((codedStatesM τ m f la (n + 1) d).views h).length
      = ((codedStatesM τ m f la n d).views h).length then []
  else (τ h ((codedStatesM τ m f la (n + 1) d).views h)).sends

/-- The number of the first `l` entries of a list of sends that go to host `j`. -/
def countTo (L : List (H × Msg × CodedSend)) (l : ℕ) (j : H) : ℕ :=
  ∑ k ∈ Finset.range l, if L[k]?.map Prod.fst = some j then 1 else 0

/-- **The numbers of messages sent before a position of a coded run** (`sentBefore`): before the
entry `t.2` of what the hosts send at step `t.1`, the number of messages sent on each link. -/
def sentBefore (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m) (la : ℕ+) (t : ℕ ×ₗ ℕ)
    (d : Draw H R) : H × H → ℕ := fun ℓ =>
  (codedStatesM τ m f la (ofLex t).1 d).sentCount ℓ.1 ℓ.2
    + countTo (emitted τ m f la (ofLex t).1 ℓ.1 d) (ofLex t).2 ℓ.2

variable {τ : CodedSolution H R Msg} {la : ℕ+}

/-- `countTo` counts the entries of the first `l` that go to `j`. -/
theorem countTo_eq_countP (L : List (H × Msg × CodedSend)) (l : ℕ) (j : H) :
    countTo L l j = (L.take l).countP fun s => decide (s.1 = j) := by
  induction l with
  | zero => simp [countTo]
  | succ l ih =>
    rw [countTo, Finset.sum_range_succ, ← countTo, ih, List.take_add_one, List.countP_append]
    congr 1
    cases L[l]? with
    | none => simp
    | some s => by_cases hs : s.1 = j <;> simp [hs]

/-- `countTo` grows with the number of entries. -/
theorem countTo_mono (L : List (H × Msg × CodedSend)) (j : H) : Monotone fun l => countTo L l j :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- `countTo` is at most the number of all entries that go to `j`. -/
theorem countTo_le (L : List (H × Msg × CodedSend)) (l : ℕ) (j : H) :
    countTo L l j ≤ L.countP fun s => decide (s.1 = j) := by
  rw [countTo_eq_countP]
  exact (List.take_sublist l L).countP_le

/-- The entry `l` of a list of sends, when it goes to `j`, raises the count by one. -/
theorem countTo_succ {L : List (H × Msg × CodedSend)} {l : ℕ} {j : H} {s : H × Msg × CodedSend}
    (hs : L[l]? = some s) (hj : s.1 = j) : countTo L (l + 1) j = countTo L l j + 1 := by
  rw [countTo, Finset.sum_range_succ, ← countTo]
  simp [hs, hj]

/-- Where two draws agree up to the jitters and drops of the messages that a run has not sent by
step `n`, its states at step `n` and the views after the step are the same. -/
theorem codedStatesM_agree {c : H × H → ℕ} {d₁ d₂ : Draw H R}
    (hd : maskDraw c d₁ = maskDraw c d₂) {n : ℕ}
    (hc : Function.uncurry (codedStatesM τ m f la n d₁).sentCount ≤ c) :
    codedStatesM τ m f la n d₁ = codedStatesM τ m f la n d₂
      ∧ (codedStatesM τ m f la (n + 1) d₁).views = (codedStatesM τ m f la (n + 1) d₂).views := by
  have hst := statesM_eq_of_maskDraw_eq (codedSimUncoded τ la) la hd n hc
  refine ⟨congrArg (codedReconstructState τ) hst, ?_⟩
  have hev : stepEvent m f d₁ (statesM (codedSimUncoded τ la) m f la n d₁)
      = stepEvent m f d₂ (statesM (codedSimUncoded τ la) m f la n d₂) := by
    rw [← stepEvent_maskDraw c d₁, hd, stepEvent_maskDraw, hst]
  have hv : (statesM (codedSimUncoded τ la) m f la (n + 1) d₁).views
      = (statesM (codedSimUncoded τ la) m f la (n + 1) d₂).views := by
    have h₁ := stepM_views_sentCount (m := m) (f := f) (codedSimUncoded τ la) la d₁
      (statesM (codedSimUncoded τ la) m f la n d₁)
    have h₂ := stepM_views_sentCount (m := m) (f := f) (codedSimUncoded τ la) la d₂
      (statesM (codedSimUncoded τ la) m f la n d₂)
    change (stepM (codedSimUncoded τ la) m f la d₁ _).views
      = (stepM (codedSimUncoded τ la) m f la d₂ _).views
    rcases h₁ with ⟨e₁, v₁, -⟩ | ⟨h, ev, e₁, v₁, -⟩ <;>
      rcases h₂ with ⟨e₂, v₂, -⟩ | ⟨h', ev', e₂, v₂, -⟩
    · rw [v₁, v₂, hst]
    · rw [hev, e₂] at e₁
      exact absurd e₁ (by simp)
    · rw [hev, e₂] at e₁
      exact absurd e₁ (by simp)
    · rw [hev, e₂] at e₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e₁)
      rw [v₁, v₂, hst]
  exact congrArg (fun v : H → List (Event H R (Msg × CodedSend)) => fun h => (codedSimView (v h)).1)
    hv

/-- What the hosts send at step `n` is decided by the draws of the messages sent before it. -/
theorem emitted_agree {c : H × H → ℕ} {d₁ d₂ : Draw H R} (hd : maskDraw c d₁ = maskDraw c d₂)
    {n : ℕ} (hc : Function.uncurry (codedStatesM τ m f la n d₁).sentCount ≤ c) (h : H) :
    emitted τ m f la n h d₁ = emitted τ m f la n h d₂ := by
  obtain ⟨h₁, h₂⟩ := codedStatesM_agree hd hc
  simp only [emitted, h₁, h₂]

/-- **One step of a coded run, by what its hosts send**: the number of messages sent on a link
grows by the number of entries to its destination that its host sends, and at most one host sends
anything. -/
theorem emitted_step (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m) (la : ℕ+) (n : ℕ)
    (d : Draw H R) :
    (∀ h j, (codedStatesM τ m f la (n + 1) d).sentCount h j
        = (codedStatesM τ m f la n d).sentCount h j
          + (emitted τ m f la n h d).countP fun s => decide (s.1 = j))
      ∧ ∀ h h', emitted τ m f la n h d ≠ [] → emitted τ m f la n h' d ≠ [] → h = h' := by
  set u := statesM (codedSimUncoded τ la) m f la n d with hu
  have hcases := stepM_views_sentCount (m := m) (f := f) (codedSimUncoded τ la) la d u
  have hviews : ∀ h, (codedStatesM τ m f la n d).views h = (codedSimView (u.views h)).1 :=
    fun _ => rfl
  have hviews' : ∀ h, (codedStatesM τ m f la (n + 1) d).views h
      = (codedSimView ((stepM (codedSimUncoded τ la) m f la d u).views h)).1 := fun _ => rfl
  have hcount : ∀ h j, (codedStatesM τ m f la n d).sentCount h j = u.sentCount h j :=
    fun _ _ => rfl
  have hcount' : ∀ h j, (codedStatesM τ m f la (n + 1) d).sentCount h j
      = (stepM (codedSimUncoded τ la) m f la d u).sentCount h j := fun _ _ => rfl
  rcases hcases with ⟨-, hv, hs⟩ | ⟨h₀, ev, -, hv, hs⟩
  · have hem : ∀ h, emitted τ m f la n h d = [] := fun h => by
      simp only [emitted, hviews, hviews', hv, ↓reduceIte]
    refine ⟨fun h j => ?_, fun h h' hh => absurd (hem h) hh⟩
    rw [hem, hcount, hcount', hs]
    simp
  · have hother : ∀ h, h ≠ h₀ → emitted τ m f la n h d = [] := fun h hh => by
      simp only [emitted, hviews, hviews', hv, Function.update_of_ne hh, ↓reduceIte]
    refine ⟨fun h j => ?_, fun h h' hh hh' => ?_⟩
    · rw [hcount, hcount', hs]
      by_cases hh : h = h₀
      · subst hh
        have hlen : ((codedStatesM τ m f la (n + 1) d).views h).length
            ≠ ((codedStatesM τ m f la n d).views h).length := by
          rw [hviews, hviews', hv, codedSimView_length, codedSimView_length, Function.update_self]
          simp
        simp only [emitted, hlen, ↓reduceIte]
        rw [hviews', hv, Function.update_self]
        simp only [codedSimUncoded, List.countP_map]
        rfl
      · rw [hother h hh]
        simp [hh]
    · by_contra hne
      by_cases h0 : h = h₀
      · exact hh' (hother h' fun h1 => hne (h0.trans h1.symm))
      · exact hh (hother h h0)

/-- The numbers of messages sent do not decrease from position to position. -/
theorem sentBefore_mono (d : Draw H R) : Monotone fun t => sentBefore τ m f la t d := by
  have hstate : ∀ n (ℓ : H × H) l, (codedStatesM τ m f la n d).sentCount ℓ.1 ℓ.2
      + countTo (emitted τ m f la n ℓ.1 d) l ℓ.2
      ≤ (codedStatesM τ m f la (n + 1) d).sentCount ℓ.1 ℓ.2 := fun n ℓ l => by
    rw [(emitted_step τ m f la n d).1]
    exact Nat.add_le_add_left (countTo_le _ _ _) _
  have hmono : ∀ {a b : ℕ}, a ≤ b → ∀ ℓ : H × H, (codedStatesM τ m f la a d).sentCount ℓ.1 ℓ.2
      ≤ (codedStatesM τ m f la b d).sentCount ℓ.1 ℓ.2 := fun hab ℓ =>
    statesM_sentCount_mono (codedSimUncoded τ la) la d hab ℓ.1 ℓ.2
  intro t t' htt ℓ
  rcases (Prod.Lex.le_iff).1 htt with hlt | ⟨heq, hle⟩
  · exact (hstate _ ℓ _).trans ((hmono hlt ℓ).trans (Nat.le_add_right _ _))
  · simp only [sentBefore, heq]
    exact Nat.add_le_add_left (countTo_mono _ _ hle) _

/-- The numbers of messages sent before a position are known there. -/
theorem sentBefore_agree {c : H × H → ℕ} {d₁ d₂ : Draw H R} (hd : maskDraw c d₁ = maskDraw c d₂)
    {t : ℕ ×ₗ ℕ}
    (hc : Function.uncurry (codedStatesM τ m f la (ofLex t).1 d₁).sentCount ≤ c) :
    sentBefore τ m f la t d₁ = sentBefore τ m f la t d₂ := by
  funext ℓ
  simp only [sentBefore, (codedStatesM_agree hd hc).1, emitted_agree hd hc]

/-- The numbers of messages sent before a position are known there. -/
theorem knownAt_sentBefore (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m) (la : ℕ+)
    (t : ℕ ×ₗ ℕ) : KnownAt (sentBefore τ m f la t) Set.univ := by
  have hle : ∀ d, Function.uncurry (codedStatesM τ m f la (ofLex t).1 d).sentCount
      ≤ sentBefore τ m f la t d := fun d ℓ => Nat.le_add_right _ _
  refine ⟨.univ, fun c d => ⟨fun ⟨_, h⟩ => ⟨trivial, ?_⟩, fun ⟨_, h⟩ => ⟨trivial, ?_⟩⟩⟩
  · have e := sentBefore_agree (d₁ := maskDraw c d) (d₂ := d) (maskDraw_maskDraw c d) (t := t)
      ((hle _).trans h.le)
    exact e ▸ h
  · have e := sentBefore_agree (d₁ := d) (d₂ := maskDraw c d) (maskDraw_maskDraw c d).symm (t := t)
      ((hle _).trans h.le)
    exact e ▸ h

variable [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg]

/-- The views of a coded run are measurable functions of the draw. -/
theorem measurable_codedViews (hτ : CodedMeasurableSolution τ) (n : ℕ) (h : H) :
    Measurable fun d => (codedStatesM τ m f la n d).views h := by
  have hst : Measurable fun cst : CodedState H R Msg => cst.toState := (comap_measurable _).fst
  have hv : Measurable fun st : State H R (Msg × CodedSend) => st.views := (comap_measurable _).fst
  exact (measurable_pi_apply h).comp ((hv.comp hst).comp (hτ.states_measurable m f la n))

/-- The numbers of messages sent by a coded run are measurable functions of the draw. -/
theorem measurable_codedSentCount (hτ : CodedMeasurableSolution τ) (n : ℕ) (h j : H) :
    Measurable fun d => (codedStatesM τ m f la n d).sentCount h j := by
  have hst : Measurable fun cst : CodedState H R Msg => cst.toState := (comap_measurable _).fst
  have hsc : Measurable fun st : State H R (Msg × CodedSend) => st.sentCount :=
    (comap_measurable _).snd.snd.snd.snd.snd.fst
  exact (measurable_pi_apply j).comp ((measurable_pi_apply h).comp
    ((hsc.comp hst).comp (hτ.states_measurable m f la n)))

/-- What a host sends at a step is a measurable function of the draw. -/
theorem measurable_emitted (hτ : CodedMeasurableSolution τ) (n : ℕ) (h : H) :
    Measurable (emitted τ m f la n h) := by
  refine Measurable.ite (measurableSet_eq_fun
    (RunMeasurable.measurable_list_length (measurable_codedViews hτ (n + 1) h))
    (RunMeasurable.measurable_list_length (measurable_codedViews hτ n h))) measurable_const ?_
  exact RunMeasurable.measurable_codedAction_sends.comp
    ((hτ h).comp (measurable_codedViews hτ (n + 1) h))

/-- The numbers of messages sent before a position are measurable functions of the draw. -/
theorem measurable_sentBefore (hτ : CodedMeasurableSolution τ) (t : ℕ ×ₗ ℕ) :
    Measurable (sentBefore τ m f la t) := by
  refine measurable_pi_iff.mpr fun ℓ => (measurable_codedSentCount hτ _ _ _).add ?_
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  have hk : Measurable fun d => (emitted τ m f la (ofLex t).1 ℓ.1 d)[k]?.map Prod.fst :=
    RunMeasurable.measurable_option_map measurable_snd.fst
      (RunMeasurable.measurable_list_getElem?_const (measurable_emitted hτ _ _) k)
  exact hk (MeasurableSet.of_discrete (s := {some ℓ.2}))

/-- The clock reading of the last event of the view of host `h` after step `n` of a coded run. -/
def lastReading (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m) (la : ℕ+) (n : ℕ) (h : H)
    (d : Draw H R) : ℝ :=
  (((codedStatesM τ m f la (n + 1) d).views h).getLast?.map Event.reading).getD 0

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg] in
/-- The last clock reading of a view is decided by the draws of the messages sent before the
step. -/
theorem lastReading_agree {c : H × H → ℕ} {d₁ d₂ : Draw H R} (hd : maskDraw c d₁ = maskDraw c d₂)
    {n : ℕ} (hc : Function.uncurry (codedStatesM τ m f la n d₁).sentCount ≤ c) (h : H) :
    lastReading τ m f la n h d₁ = lastReading τ m f la n h d₂ := by
  simp only [lastReading, (codedStatesM_agree hd hc).2]

/-- The last clock reading of a view is a measurable function of the draw. -/
theorem measurable_lastReading (hτ : CodedMeasurableSolution τ) (n : ℕ) (h : H) :
    Measurable (lastReading τ m f la n h) := by
  have hr : Measurable fun e : Event H R (Msg × CodedSend) => e.reading :=
    (comap_measurable _).fst
  have hv := measurable_codedViews (m := m) (f := f) (la := la) hτ (n + 1) h
  have hlast : Measurable fun d => ((codedStatesM τ m f la (n + 1) d).views h).getLast? := by
    simp only [List.getLast?_eq_getElem?]
    exact RunMeasurable.measurable_list_getElem? hv
      ((Measurable.of_discrete (f := fun k : ℕ => k - 1)).comp
        (RunMeasurable.measurable_list_length hv))
  exact RunMeasurable.measurable_option_getD measurable_const
    (RunMeasurable.measurable_option_map (hr.comp measurable_snd) hlast)

/-- **A rule by which a run chooses a message** (`SendRule`): the first message that host `host`
sends to host `dest` with a content in `content`, at an event at which its clock reads at least
`start` and less than `stop`. -/
structure SendRule (H : Type) (R : ℕ) (Msg : Type) where
  /-- The host that sends the message. -/
  host : H
  /-- The host that the message goes to. -/
  dest : H
  /-- The content of the message. -/
  content : Set (Msg × CodedSend)
  /-- The least clock reading. -/
  start : Draw H R → ℝ
  /-- The clock reading from which on messages do not count. -/
  stop : Draw H R → ℝ

/-- **The rule can be decided along the run**: its content is measurable, and its clock readings
are measurable and do not depend on the jitters and drops of the messages. -/
structure SendRule.Decided [MeasurableSpace Msg] (x : SendRule H R Msg) : Prop where
  content : MeasurableSet x.content
  start : Measurable x.start
  stop : Measurable x.stop
  start_mask : ∀ c d, x.start (maskDraw c d) = x.start d
  stop_mask : ∀ c d, x.stop (maskDraw c d) = x.stop d

/-- The draws for which the message at a position satisfies the conditions of the rule. -/
def SendRule.hit (x : SendRule H R Msg) (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m)
    (la : ℕ+) (t : ℕ ×ₗ ℕ) : Set (Draw H R) :=
  {d | (∃ s ∈ {s : H × Msg × CodedSend | s.1 = x.dest ∧ s.2 ∈ x.content},
      (emitted τ m f la (ofLex t).1 x.host d)[(ofLex t).2]? = some s)
    ∧ x.start d ≤ lastReading τ m f la (ofLex t).1 x.host d
    ∧ lastReading τ m f la (ofLex t).1 x.host d < x.stop d}

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
/-- An option holds an element of a measurable set: a measurable condition. -/
theorem measurableSet_exists_some {α : Type*} [MeasurableSpace α] {B : Set α}
    (hB : MeasurableSet B) : MeasurableSet {o : Option α | ∃ s ∈ B, o = some s} := by
  have hset : {o : Option α | ∃ s ∈ B, o = some s}
      = RunMeasurable.optionEmbed ⁻¹' (Sum.inr '' B) := by
    ext o
    cases o <;> simp [RunMeasurable.optionEmbed]
  rw [hset]
  exact RunMeasurable.measurable_optionEmbed hB.inr_image

/-- Whether the message at a position satisfies the conditions of a rule is known before it is
sent. -/
theorem SendRule.knownAt_hit (hτ : CodedMeasurableSolution τ) {x : SendRule H R Msg}
    (hx : x.Decided) (t : ℕ ×ₗ ℕ) : KnownAt (sentBefore τ m f la t) (x.hit τ m f la t) := by
  refine .of_mem_iff (knownAt_sentBefore τ m f la t) ?_ fun c d hc => ?_
  · have hlr := measurable_lastReading (m := m) (f := f) (la := la) hτ (ofLex t).1 x.host
    have hA : MeasurableSet {s : H × Msg × CodedSend | s.1 = x.dest ∧ s.2 ∈ x.content} :=
      (measurable_fst (measurableSet_singleton x.dest)).inter (measurable_snd hx.content)
    have hsend := RunMeasurable.measurable_list_getElem?_const
      (measurable_emitted (m := m) (f := f) (la := la) hτ (ofLex t).1 x.host) (ofLex t).2
    exact (hsend (measurableSet_exists_some hA)).inter
      ((measurableSet_le hx.start hlr).inter (measurableSet_lt hlr hx.stop))
  · have hle : Function.uncurry (codedStatesM τ m f la (ofLex t).1 d).sentCount ≤ c :=
      fun ℓ => (Nat.le_add_right _ _).trans (congrFun hc ℓ).le
    have e₁ := emitted_agree (maskDraw_maskDraw c d).symm hle x.host
    have e₂ := lastReading_agree (maskDraw_maskDraw c d).symm hle x.host
    simp only [SendRule.hit, Set.mem_ofPred_eq, ← e₁, ← e₂, hx.start_mask, hx.stop_mask]

/-- **The message that a run chooses by a rule**: the first one that satisfies its conditions. -/
def SendRule.message (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m) (la : ℕ+)
    (x : SendRule H R Msg) (hx : x.Decided) : ChosenMessage (sentBefore τ m f la) where
  link := (x.host, x.dest)
  isAt t := x.hit τ m f la t ∩ ⋂ t' : {t' // t' < t}, (x.hit τ m f la t'.1)ᶜ
  known t := by
    have : Countable {t' : ℕ ×ₗ ℕ // t' < t} :=
      inferInstanceAs (Countable {t' : ℕ × ℕ // toLex t' < t})
    refine KnownAt.inter (knownAt_sentBefore τ m f la t) (x.knownAt_hit hτ hx t)
      (KnownAt.iInter (knownAt_sentBefore τ m f la t) fun t' =>
        KnownAt.compl (knownAt_sentBefore τ m f la t) ?_)
    exact KnownAt.mono (fun d => sentBefore_mono d t'.2.le) (knownAt_sentBefore τ m f la _)
      (knownAt_sentBefore τ m f la t) (x.knownAt_hit hτ hx t'.1)
  unique t t' hne := by
    refine Set.disjoint_left.2 fun d hd hd' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.mem_iInter.1 hd'.2 ⟨t, h⟩ hd.1
    · exact Set.mem_iInter.1 hd.2 ⟨t', h⟩ hd'.1
  next t t' htt d hd := by
    obtain ⟨⟨s, ⟨hs₁, -⟩, hs⟩, -⟩ := hd.1
    have hnext : toLex ((ofLex t).1, (ofLex t).2 + 1) ≤ t' := by
      rw [Prod.Lex.le_iff]
      rcases (Prod.Lex.lt_iff).1 htt with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
    refine lt_of_lt_of_le ?_ (sentBefore_mono d hnext (x.host, x.dest))
    simp only [sentBefore, ofLex_toLex]
    rw [countTo_succ hs hs₁]
    omega

/-- Two rules of different hosts, to different hosts, with different contents, or with clock
readings that do not overlap choose different messages. -/
theorem SendRule.disjoint_message (hτ : CodedMeasurableSolution τ) {x y : SendRule H R Msg}
    (hx : x.Decided) (hy : y.Decided)
    (h : x.host ≠ y.host ∨ x.dest ≠ y.dest ∨ Disjoint x.content y.content
      ∨ x.host = y.host ∧ ((∀ d, x.stop d ≤ y.start d) ∨ ∀ d, y.stop d ≤ x.start d))
    (t : ℕ ×ₗ ℕ) :
    Disjoint ((x.message hτ m f la hx).isAt t) ((y.message hτ m f la hy).isAt t) := by
  refine Set.disjoint_left.2 fun d hd hd' => ?_
  obtain ⟨⟨s, ⟨hs₁, hs₂⟩, hs⟩, hr₁, hr₂⟩ := hd.1
  obtain ⟨⟨s', ⟨hs₁', hs₂'⟩, hs'⟩, hr₁', hr₂'⟩ := hd'.1
  have hne : emitted τ m f la (ofLex t).1 x.host d ≠ [] := fun h => by simp [h] at hs
  have hne' : emitted τ m f la (ofLex t).1 y.host d ≠ [] := fun h => by simp [h] at hs'
  have hhost := (emitted_step τ m f la (ofLex t).1 d).2 _ _ hne hne'
  rw [hhost, hs'] at hs
  obtain rfl := Option.some.inj hs
  rcases h with h | h | h | ⟨-, h | h⟩
  · exact h hhost
  · exact h (hs₁.symm.trans hs₁')
  · exact Set.disjoint_left.1 h hs₂ hs₂'
  · rw [← hhost] at hr₁'
    linarith [h d]
  · rw [← hhost] at hr₂'
    linarith [h d]

end RunPositions

end Unisono.Solutions.Adaptive

end
