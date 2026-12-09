/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/

module
public import Unisono.Solutions.Adaptive.RegimeRefAgeCerts
public import Unisono.Solutions.Adaptive.RunArqDeliveryBound

/-!
# The message numbers of the blocks that the adaptive algorithm sends

The sender of the adaptive algorithm sends nothing for a block that the capture device has
overwritten before its handover. The message of a block that the device still holds
(`capBlockKeptM`) therefore has, on the link to a remote host, a number that depends on the
run: on how many blocks were overwritten before, and on the retransmissions and parity
symbols that the sender has sent before.

This file defines that number from the draw (`handoverNumber`) and proves, for almost every
draw of the prior, the two facts that the tail of the delivery lag needs.

* `handoverNumber_spec`: in a run read from a regular draw, the first message with the
  systematic symbol of a block that the sender can send is sent at the step that handles the
  handover of the block.
* `handoverEmitsAudio_of_run`: so the sender sends the audio message of the block at its
  handover with the number `handoverNumber` (`HandoverEmitsAudio`).
* `keptNumbers_handoverNumber`: the numbers are chosen without looking ahead and increase
  along the kept blocks (`KeptNumbers`).
* `streaming_keptNumbers_adaptive`, `streaming_handoverEmitsAudio_adaptive`: both facts for
  the adaptive algorithm under the prior of a member of the model, when the audio lane has
  room for the blocks of one limiter window.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Replacing the draws of one link, and the mask of a run -/

section MaskRelink

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Replacing the drops and extra jitters of the messages of a link from the number `c (a, b)`
on does not change the draw that the mask `c` keeps. -/
theorem maskDraw_relinkDraw (c : H × H → ℕ) (a b : H) (z : ℕ → Bool × ℝ) (d : Draw H R)
    (hz : ∀ q < c (a, b), z q = (d.dropped a b q, d.pktJitter a b q)) :
    maskDraw c (relinkDraw a b z d) = maskDraw c d := by
  have hp : (fun i j q => if q < c (i, j) then (relinkDraw a b z d).pktJitter i j q else 0)
      = fun i j q => if q < c (i, j) then d.pktJitter i j q else 0 := by
    funext i j q
    by_cases hq : q < c (i, j)
    · rw [ite_eq_left hq, ite_eq_left hq]
      by_cases hij : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := hij
        change (if i = i ∧ j = j then fun q => (z q).2 else d.pktJitter i j) q = _
        rw [ite_eq_left ⟨rfl, rfl⟩, hz q hq]
      · change (if i = a ∧ j = b then fun q => (z q).2 else d.pktJitter i j) q = _
        rw [ite_eq_right hij]
    · rw [ite_eq_right hq, ite_eq_right hq]
  have hdr : (fun i j q => if q < c (i, j) then (relinkDraw a b z d).dropped i j q else false)
      = fun i j q => if q < c (i, j) then d.dropped i j q else false := by
    funext i j q
    by_cases hq : q < c (i, j)
    · rw [ite_eq_left hq, ite_eq_left hq]
      by_cases hij : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := hij
        change (if i = i ∧ j = j then (z q).1 else d.dropped i j q) = _
        rw [ite_eq_left ⟨rfl, rfl⟩, hz q hq]
      · change (if i = a ∧ j = b then (z q).1 else d.dropped i j q) = _
        rw [ite_eq_right hij]
    · rw [ite_eq_right hq, ite_eq_right hq]
  unfold maskDraw
  rw [hp, hdr]
  rfl

/-- **An event that is known when a run has sent `q d` messages does not depend on the later
draws of a link**: together with the count `j` of the link, it is the same in the draw whose
drops and extra jitters of the messages of the link from `j` on are replaced. -/
theorem KnownAt.relink_iff {q : Draw H R → H × H → ℕ} {E : Set (Draw H R)} (hE : KnownAt q E)
    (a b : H) (z : ℕ → Bool × ℝ) (d : Draw H R) {j : ℕ}
    (hz : ∀ k < j, z k = (d.dropped a b k, d.pktJitter a b k)) :
    (relinkDraw a b z d ∈ E ∧ q (relinkDraw a b z d) (a, b) = j) ↔ (d ∈ E ∧ q d (a, b) = j) := by
  have key : ∀ d₁ d₂ : Draw H R,
      (∀ c : H × H → ℕ, c (a, b) = j → maskDraw c d₁ = maskDraw c d₂) →
      (d₁ ∈ E ∧ q d₁ (a, b) = j) → (d₂ ∈ E ∧ q d₂ (a, b) = j) := by
    intro d₁ d₂ hm h
    have h1 := (hE.known (q d₁) d₁).2 ⟨h.1, rfl⟩
    rw [hm _ h.2] at h1
    have h2 := (hE.known (q d₁) d₂).1 h1
    exact ⟨h2.1, by rw [h2.2]; exact h.2⟩
  exact ⟨key _ _ fun c hc => maskDraw_relinkDraw c a b z d fun k hk => hz k (hc ▸ hk),
    key _ _ fun c hc => (maskDraw_relinkDraw c a b z d fun k hk => hz k (hc ▸ hk)).symm⟩

end MaskRelink

/-! ## The number of the message that a rule chooses -/

section RuleNumber

variable {H : Type} {R : ℕ} {Msg : Type} [DecidableEq H] {m : Told H R} {f : Member m}
  {τ : CodedSolution H R Msg} {la : ℕ+}

/-- The draws for which the first message that satisfies the conditions of a rule is the one
at a position. -/
def SendRule.firstAt (x : SendRule H R Msg) (τ : CodedSolution H R Msg) (m : Told H R)
    (f : Member m) (la : ℕ+) (t : ℕ ×ₗ ℕ) : Set (Draw H R) :=
  x.hit τ m f la t ∩ ⋂ t' : {t' // t' < t}, (x.hit τ m f la t'.1)ᶜ

open Classical in
/-- **The number of the message that a rule chooses** (`SendRule.number`), among the messages
of its link; `0` when the run sends no message that satisfies the conditions of the rule. -/
def SendRule.number (x : SendRule H R Msg) (τ : CodedSolution H R Msg) (m : Told H R)
    (f : Member m) (la : ℕ+) (d : Draw H R) : ℕ :=
  if h : ∃ t, d ∈ x.firstAt τ m f la t then sentBefore τ m f la h.choose d (x.host, x.dest)
  else 0

/-- The number of the message that a rule chooses, from its position. -/
theorem SendRule.number_eq {x : SendRule H R Msg} {d : Draw H R} {t : ℕ ×ₗ ℕ}
    (ht : d ∈ x.firstAt τ m f la t) :
    x.number τ m f la d = sentBefore τ m f la t d (x.host, x.dest) := by
  have h : ∃ t, d ∈ x.firstAt τ m f la t := ⟨t, ht⟩
  have hu : h.choose = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact Set.mem_iInter.1 ht.2 ⟨_, h1⟩ h.choose_spec.1
    · exact Set.mem_iInter.1 h.choose_spec.2 ⟨_, h1⟩ ht.1
  unfold SendRule.number
  rw [dite_eq_left h, hu]

end RuleNumber

/-! ## The systematic symbol of a block is first sent at its handover -/

section Handover

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **The systematic symbol of a handover is sent** (`handed_fresh_symbol_sent`): when the
sender handles a handover that brings frames, and the `.audioFresh` lane to `dst` has room for
`fecParities + 1` symbols, it sends to `dst` a fresh audio message of the block with the
block's systematic symbol. -/
theorem handed_fresh_symbol_sent {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {st : HostState H R ℝ} {now : ℝ} {frames : List (ℕ × ℝ)} {reported : ℝ} {dst : H}
    (hdst : dst ∈ cfg.remotes) (hne : frames ≠ [])
    (hroom : HasRoom cfg p st.log now .audioFresh dst (p.fecParities + 1)
      ((p.fecParities + 1) * cfg.capBlock)) :
    ∃ first capRead tgt info, (dst, Msg.audio st.capCount first capRead tgt true info,
        some (st.capCount / (p.fecK : ℕ), st.capCount % (p.fecK : ℕ)))
      ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
        ⟨now, .handed frames reported⟩).2.sends := by
  set e : HostEvent H R ℝ := ⟨now, .handed frames reported⟩ with he
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  have hcap : st0.capCount = st.capCount := by rw [hst0]; split_ifs <;> rfl
  have haudio : (handlerOutcome cfg p cfg.sender st e).audio
      = cfg.remotes.flatMap (handedSymbols cfg p st0 now frames reported) := rfl
  have hspec := handedSymbols_spec cfg p st0 now frames reported
  have hnodup : cfg.remotes.Nodup := (List.nodup_dedup _).filter _
  have hdec : frames.isEmpty = false := by
    cases frames with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hmem : (dst, Msg.audio st0.capCount
        ((frames.head?.map Prod.fst).getD (st0.capCount * cfg.capBlock))
        (capReadAt cfg p st0 now frames reported)
        ((frames.head?.map Prod.snd).getD cfg.targetLatency) true (syncFor cfg p st0 dst),
        st0.capCount / (p.fecK : ℕ), st0.capCount % (p.fecK : ℕ))
      ∈ handedSymbols cfg p st0 now frames reported dst := by
    unfold handedSymbols
    dsimp only
    rw [hdec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact List.mem_cons_self
  have hsend := mem_sends_of_audio (l := .audioFresh) (n := p.fecParities + 1)
    (show _ ∈ (handlerOutcome cfg p cfg.sender st e).audio by
      rw [haudio]
      exact List.mem_flatMap.2 ⟨dst, hdst, hmem⟩)
    (by
      rw [haudio]
      intro a ha
      obtain ⟨d, -, had⟩ := List.mem_flatMap.1 ha
      exact ((hspec d).2 a had).2)
    (fun c hc => absurd hc List.not_mem_nil)
    (by
      rw [haudio]
      exact (length_filter_flatMap_le (fun d y hy => ((hspec d).2 y hy).1) dst hnodup).trans
        (hspec dst).1) hroom
  rw [hcap] at hsend
  exact ⟨_, _, _, _, hsend⟩

variable {m : Told H R} {f : Member m} {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
  {w : World H R} {la : ℕ+} {d : Draw H R}

/-- **The first message with the systematic symbol of a block is sent at its handover**
(`firstSent_fresh_at_handover`): when the sender can send the block to `j`, the first such
message from the handover on is sent at the step that handles the handover, at which the
sender has counted the blocks before it. -/
theorem firstSent_fresh_at_handover (hR : RunOfDraw f cfg p w la d) {j : H}
    (hj : j ∈ cfg.remotes) {b : ℕ} (hcan : CanSend cfg p w la j b) {t₁ : Time}
    (ht₁ : w.source.handed b < t₁) :
    ∃ n l, FirstSent (adaptiveCodedSolution cfg p) w la cfg.sender j
        (freshOwnContent p cfg.capBlock b) (w.source.handed b) t₁ n l
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n = w.source.handed b
      ∧ ((adaptiveCodedSolution cfg p).states w la n).handedNext = b := by
  obtain ⟨n₀, hat, ht, hcount⟩ := handover_step cfg p w la hR.sender hR.passes b
  obtain ⟨hfresh, hroom⟩ := hcan n₀ hat
  obtain ⟨first, capRead, tgt, info, hmsg⟩ := handed_fresh_symbol_sent hj hfresh hroom
  rw [hcount] at hmsg
  obtain ⟨l₀, hl₀⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat hmsg)
  have hsent : SentIn (adaptiveCodedSolution cfg p) w la cfg.sender j
      (freshOwnContent p cfg.capBlock b) (w.source.handed b) t₁ n₀ l₀ :=
    ⟨⟨_, hl₀, rfl, ⟨first, capRead, tgt, info, rfl⟩, rfl⟩, ht.ge, ht ▸ ht₁⟩
  obtain ⟨n, l, hfirst⟩ := hsent.exists_first
  have hle : n ≤ n₀ := by
    rcases hfirst.2 n₀ l₀ hsent with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  obtain ⟨⟨s, hs, -, -, hc⟩, -, -⟩ := hfirst.1
  have hlt := symbolBlock_lt_handedNext hR (List.mem_of_getElem? hs) hc
  rw [symbolBlock_own] at hlt
  have hcount' : ((adaptiveCodedSolution cfg p).states w la n₀).handedNext = b := by
    rw [← (hostAt_sender cfg p w la hR.sender n₀).1]
    exact hcount
  have hn : n = n₀ := by
    refine le_antisymm hle (not_lt.1 fun hn => ?_)
    have h1 := handedNext_mono (adaptiveCodedSolution cfg p) w la (show n + 1 ≤ n₀ from hn)
    simp only [hcount'] at h1
    omega
  subst hn
  exact ⟨n, l, hfirst, ht, hcount'⟩

end Handover

/-! ## The number of the message of a block -/

section BlockNumbers

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}

/-- **The rule that chooses the message of a block** (`handoverRule`): the first message with
the systematic symbol of block `b` that the sender sends to `j` from the handover of the block
on, until its clock has advanced by one. -/
def handoverRule (f : Member m) (p : ProtocolParams ℝ) (j : H) (b : ℕ) :
    SendRule H R (Msg H R ℝ) :=
  freshOwnRule p (ToldConfig.ofTold m).capBlock m.sender j b
    (fun d => d.readingAtM f m.sender (d.handedAtM f b))
    (fun d => d.readingAtM f m.sender (d.handedAtM f b) + 1)

omit [DecidableEq H] in
/-- The rule of a block can be decided along the run. -/
theorem handoverRule_decided [MeasurableSpace H] (f : Member m) (p : ProtocolParams ℝ) (j : H)
    (b : ℕ) : (handoverRule f p j b).Decided :=
  freshOwnRule_decided p _ _ _ b (measurable_readingAtM f _ (measurable_handedAtM f b))
    ((measurable_readingAtM f _ (measurable_handedAtM f b)).add_const 1) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- **The number of the message of a block** (`handoverNumber`), among the messages from the
sender to `j`, in the run of the adaptive algorithm that the draw `d` gives. -/
def handoverNumber (f : Member m) (p : ProtocolParams ℝ) (la : ℕ+) (j : H) (b : ℕ)
    (d : Draw H R) : ℕ :=
  (handoverRule f p j b).number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d

variable {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}

/-- The number of the message of a block, from its position. -/
theorem handoverNumber_eq {j : H} {b : ℕ} {t : ℕ ×ₗ ℕ}
    (ht : d ∈ (handoverRule f p j b).firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
      m f la t) :
    handoverNumber f p la j b d
      = sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t d (m.sender, j) :=
  SendRule.number_eq ht

/-- **Where the message of a block is in the run** (`handoverNumber_spec`): in a run read from
a regular draw, when the sender can send block `b` to the remote host `j`, the first message
with the systematic symbol of the block is at an entry `l` of what the sender sends at the step
`n` that handles the handover of the block; its number on the link is `handoverNumber`. -/
theorem handoverNumber_spec [Countable H] (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {j : H} (hj : j ∈ (ToldConfig.ofTold m).remotes) {b : ℕ}
    (hcan : CanSend (ToldConfig.ofTold m) p w la j b) :
    ∃ n l, d ∈ (handoverRule f p j b).firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
          m f la (toLex (n, l))
      ∧ (∃ first capRead tgt info cs,
          (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
            = some (j, Msg.audio b first capRead tgt true info, cs))
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n = w.source.handed b
      ∧ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).handedNext = b
      ∧ handoverNumber f p la j b d
        = numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  have hx := handoverRule_decided f p j b
  set t₁ : Time := d.timeOf f m.sender (d.readingAtM f m.sender (d.handedAtM f b) + 1) with ht₁
  have h₀ : (handoverRule f p j b).start d
      = (w.clock (handoverRule f p j b).host).read (w.source.handed b) := by
    change d.readingAtM f m.sender (d.handedAtM f b)
      = (w.clock m.sender).read (w.source.handed b)
    rw [hR.clock, hR.handed, Draw.readingAtM_eq hR.regular]
  have h₁ : (handoverRule f p j b).stop d = (w.clock (handoverRule f p j b).host).read t₁ := by
    change d.readingAtM f m.sender (d.handedAtM f b) + 1 = (w.clock m.sender).read t₁
    rw [hR.clock, ht₁, hR.regular.reading_timeOf]
  have hlt : w.source.handed b < t₁ := by
    refine (w.clock m.sender).strictMono.lt_iff_lt.1 ?_
    have e₀ : d.readingAtM f m.sender (d.handedAtM f b)
        = (w.clock m.sender).read (w.source.handed b) := h₀
    have e₁ : d.readingAtM f m.sender (d.handedAtM f b) + 1 = (w.clock m.sender).read t₁ := h₁
    linarith
  obtain ⟨n, l, hfirst, ht, hnext⟩ := firstSent_fresh_at_handover hR hj hcan hlt
  have hat : d ∈ (handoverRule f p j b).firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
      m f la (toLex (n, l)) :=
    (SendRule.mem_isAt_iff hσ hR.states hx h₀ h₁ n l).2 hfirst
  refine ⟨n, l, hat, ?_, ht, hnext, ?_⟩
  · obtain ⟨⟨s, hs, hdest, ⟨first, capRead, tgt, info, hmsg⟩, -⟩, -, -⟩ := hfirst.1
    obtain ⟨dst, msg, cs⟩ := s
    dsimp only at hdest hmsg
    subst hdest hmsg
    exact ⟨first, capRead, tgt, info, cs, hs⟩
  · rw [handoverNumber_eq hat]
    exact sentBefore_eq_numberAt hR.states n l m.sender j

/-- **The sender sends the audio message of a block at its handover, with the number of the
block** (`handoverEmitsAudio_of_run`). -/
theorem handoverEmitsAudio_of_run [Fintype H] {c : Weights} {u adaptTime : ℝ}
    (hR : RunOfDraw f (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la d)
    {j : H} (hj : j ∈ (ToldConfig.ofTold m).remotes) {b : ℕ}
    (hcan : CanSend (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la j b) :
    HandoverEmitsAudio m la c u adaptTime w j b
      (handoverNumber f (paramsOfTold m la c u adaptTime) la j b d) := by
  obtain ⟨n, l, -, ⟨first, capRead, tgt, info, cs, hs⟩, ht, -, hnum⟩ :=
    handoverNumber_spec hR hj hcan
  exact ⟨n, l, first, capRead, tgt, true, info, cs, ht, hs, hnum.symm⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- Whether the capture device still holds a block does not depend on the draws of a link. -/
theorem capBlockKeptM_relinkDraw (f : Member m) (b : ℕ) (a c : H) (z : ℕ → Bool × ℝ)
    (d : Draw H R) : capBlockKeptM m f b (relinkDraw a c z d) ↔ capBlockKeptM m f b d :=
  Iff.rfl

/-- The draws for which the capture device still holds block `b` and the message of the block
has the number `j` on the link to `i`. -/
def keptWithNumber (f : Member m) (p : ProtocolParams ℝ) (la : ℕ+) (i : H) (b j : ℕ) :
    Set (Draw H R) :=
  {d | capBlockKeptM m f b d}
    ∩ ⋃ t : ℕ ×ₗ ℕ, ((handoverRule f p i b).firstAt
        (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t
      ∩ {d | sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t d
        (m.sender, i) = j})

/-- The event that a kept block has a given number is measurable. -/
theorem measurableSet_keptWithNumber [Countable H] (f : Member m) (p : ProtocolParams ℝ)
    (la : ℕ+) (i : H) (b j : ℕ) : MeasurableSet (keptWithNumber f p la i b j) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  have hx := handoverRule_decided f p i b
  refine (measurableSet_capBlockKeptM f b).inter (MeasurableSet.iUnion fun t => ?_)
  refine (((handoverRule f p i b).message hσ m f la hx).known t).measurable.inter ?_
  exact ((measurable_pi_apply (m.sender, i)).comp
    (measurable_sentBefore (m := m) (f := f) (la := la) hσ t)) (measurableSet_singleton j)

/-- The event that a kept block has the number `j` does not depend on the drops and extra
jitters of the messages of the link from `j` on. -/
theorem keptWithNumber_relinkDraw [Countable H] (f : Member m) (p : ProtocolParams ℝ)
    (la : ℕ+) (i : H) (b j : ℕ) (d : Draw H R) (z : ℕ → Bool × ℝ)
    (hz : ∀ q < j, z q = (d.dropped m.sender i q, d.pktJitter m.sender i q)) :
    relinkDraw m.sender i z d ∈ keptWithNumber f p la i b j ↔ d ∈ keptWithNumber f p la i b j := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  have hx := handoverRule_decided f p i b
  unfold keptWithNumber
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iUnion]
  refine and_congr (capBlockKeptM_relinkDraw f b m.sender i z d) (exists_congr fun t => ?_)
  exact (((handoverRule f p i b).message hσ m f la hx).known t).relink_iff m.sender i z d hz

/-- Up to probability zero, a kept block has the number `j` exactly for the draws of
`keptWithNumber`. -/
theorem ae_mem_keptWithNumber_iff [Countable H] (p : ProtocolParams ℝ) (la : ℕ+) {r : Fin R}
    (hr : m.host r ≠ m.sender)
    (hfacts : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω)
      ∧ ∀ b, capBlockKeptM m f b (D ω) →
        CanSend (ToldConfig.ofTold m) p (world ω) la (m.host r) b) (b j : ℕ) :
    ∀ᵐ ω ∂P, D ω ∈ keptWithNumber f p la (m.host r) b j
      ↔ (capBlockKeptM m f b (D ω) ∧ handoverNumber f p la (m.host r) b (D ω) = j) := by
  filter_upwards [hfacts] with ω ⟨hR, hcan⟩
  unfold keptWithNumber
  rw [Set.mem_inter_iff, Set.mem_iUnion]
  refine and_congr_right fun hk => ?_
  obtain ⟨n, l, hat, -⟩ := handoverNumber_spec hR (host_mem_remotes hr) (hcan b hk)
  refine ⟨fun ⟨t, ht, hj⟩ => ?_, fun h => ⟨toLex (n, l), hat, ?_⟩⟩
  · rw [handoverNumber_eq ht]
    exact hj
  · rw [handoverNumber_eq hat] at h
    exact h

/-- Almost surely the numbers of the messages increase along the kept blocks. -/
theorem ae_handoverNumber_lt [Countable H] (p : ProtocolParams ℝ) (la : ℕ+) {r : Fin R}
    (hr : m.host r ≠ m.sender)
    (hfacts : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω)
      ∧ ∀ b, capBlockKeptM m f b (D ω) →
        CanSend (ToldConfig.ofTold m) p (world ω) la (m.host r) b) :
    ∀ᵐ ω ∂P, ∀ b b', b < b' → capBlockKeptM m f b (D ω) → capBlockKeptM m f b' (D ω) →
      handoverNumber f p la (m.host r) b (D ω) < handoverNumber f p la (m.host r) b' (D ω) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  filter_upwards [hfacts] with ω ⟨hR, hcan⟩ b b' hbb hk hk'
  obtain ⟨n, l, hat, -, -, hn, -⟩ :=
    handoverNumber_spec hR (host_mem_remotes hr) (hcan b hk)
  obtain ⟨n', l', hat', -, -, hn', -⟩ :=
    handoverNumber_spec hR (host_mem_remotes hr) (hcan b' hk')
  have hlt : n < n' := by
    by_contra hle
    have h1 := handedNext_mono (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
      (not_lt.1 hle)
    simp only [hn, hn'] at h1
    omega
  have hnext : sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (toLex (n, l))
        (D ω) (m.sender, m.host r)
      < sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (toLex (n', l'))
        (D ω) (m.sender, m.host r) :=
    ((handoverRule f p (m.host r) b).message hσ m f la
      (handoverRule_decided f p (m.host r) b)).next (toLex (n, l)) (toLex (n', l'))
      (Prod.Lex.lt_iff.2 (Or.inl hlt)) (D ω) hat
  rw [handoverNumber_eq hat, handoverNumber_eq hat']
  exact hnext

/-- **The numbers of the messages of the kept blocks are chosen without looking ahead and
increase** (`keptNumbers_handoverNumber`), when almost every run is read from its draw and can
send every block that the capture device still holds. -/
theorem keptNumbers_handoverNumber [Countable H] (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hfacts : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω)
      ∧ ∀ b, capBlockKeptM m f b (D ω) →
        CanSend (ToldConfig.ofTold m) p (world ω) la (m.host r) b) :
    KeptNumbers m f r P D (fun b ω => handoverNumber f p la (m.host r) b (D ω)) where
  pred b j :=
    ⟨{ω | D ω ∈ keptWithNumber f p la (m.host r) b j},
      measurableSet_comap_pastOf_of_relink hD.split_swap m.sender (m.host r)
        (measurableSet_keptWithNumber f p la (m.host r) b j) j
        (keptWithNumber_relinkDraw f p la (m.host r) b j),
      Filter.eventuallyEqSet_iff.2 (ae_mem_keptWithNumber_iff p la hr hfacts b j)⟩
  mono := ae_handoverNumber_lt p la hr hfacts

/-- **Almost every run of the adaptive algorithm is read from its draw and can send every block
that the capture device still holds** (`ae_run_canSend_kept`), when the fresh audio lane has
room for the symbols of the `captureBuffer + N` blocks that one limiter window can bring. -/
theorem ae_run_canSend_kept [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (la : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) {N : ℕ}
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)) :
    ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
        (D ω)
      ∧ ∀ j b, capBlockKeptM m f b (D ω) →
        CanSend (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la j b := by
  filter_upwards [ae_runOfDraw hD hB hex la c u hadapt la] with ω hR
  refine ⟨hR, fun j b hk => ?_⟩
  have htimes := builds_times_eq_AtM (hB ω) hR.regular hR.shaped
  refine canSend_of_kept (hB ω) hex hR.regular hR.shaped _ ((List.nodup_dedup _).filter _) la j
    (((hB ω).capture_kept b).2 ?_) hmsg hfr hN
  rw [(hB ω).capture_first, htimes.1, htimes.2.2.1]
  exact hk

/-- **The message numbers of the adaptive algorithm satisfy the hypotheses of the tail of the
delivery lag** (`streaming_keptNumbers_adaptive`): on the link to a remote speaker, the number
of the message of a kept block is chosen without looking ahead, and the numbers increase along
the kept blocks. -/
theorem streaming_keptNumbers_adaptive [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (la : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) {N : ℕ}
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {r : Fin R} (hr : m.host r ≠ m.sender) :
    KeptNumbers m f r P D
      (fun b ω => handoverNumber f (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω)) := by
  refine keptNumbers_handoverNumber (world := world) hD _ la hr ?_
  filter_upwards [ae_run_canSend_kept hD hB hex la c u hadapt hmsg hfr hN] with ω h
  exact ⟨h.1, fun b hk => h.2 _ b hk⟩

/-- **The adaptive algorithm sends the audio message of every kept block at its handover**
(`streaming_handoverEmitsAudio_adaptive`), to every remote speaker, with the number
`handoverNumber`, for almost every draw. -/
theorem streaming_handoverEmitsAudio_adaptive [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (la : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) {N : ℕ}
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)) :
    ∀ᵐ ω ∂P, ∀ r, m.host r ≠ m.sender → ∀ b, capBlockKeptM m f b (D ω) →
      HandoverEmitsAudio m la c u adaptTime (world ω) (m.host r) b
        (handoverNumber f (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω)) := by
  filter_upwards [ae_run_canSend_kept hD hB hex la c u hadapt hmsg hfr hN] with ω h r hr b hk
  exact handoverEmitsAudio_of_run h.1 (host_mem_remotes hr) (h.2 _ b hk)

end BlockNumbers

end Unisono.Solutions.Adaptive

end
