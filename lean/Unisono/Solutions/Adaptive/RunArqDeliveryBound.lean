/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunDeliveryBound
public import Unisono.Solutions.Adaptive.LoadPrefactorCore

/-!
# Unconditional Delivery & Paced Oldest-First ARQ Bounds on `adaptiveCodedSolutionOfTold`

Provides the delivery link for the unconditional end-to-end cost closure directly on
`adaptiveCodedSolutionOfTold` (`Algorithm.lean` with sender-paced oldest-first `B = arqBatchCap`
ARQ):

* **Section 1 — Fresh own-symbol, feedback, and retransmission `SendRule`s & Branch 1:**
  - `freshOwnRule`, `feedbackTickRule`, `retxBlockRule`: `Decided` and pairwise `Disjoint`
    `SendRule`s for fresh systematic audio symbols, receiver timer feedbacks, and sender ARQ
    retransmissions.
  - `own_symbol_held_or_bad`: deterministic Branch 1 inclusion showing that whenever `CanSendSoon`
    holds at `b`, missing block `b` at `tDead` forces either exogenous `EpisodeLossAt`, a random
    fresh drop (`d.dropped = true`), or a late fresh arrival (`tDead < d.observed`).
  - `measure_freshOwn_subproduct_le` & `measure_feedbackTick_subproduct_le`: multi-block and
    multi-tick sub-product bounds for `ChosenMessages` packet events, feeding directly into
    `UnboundedCellAvg`.
* **Section 2 — Deterministic paced oldest-first ARQ drain (`retx_sent_or_older_batch`):**
  - `pairwise_lt_retransmissionQueue`: `retransmissionQueue` is strictly increasing.
  - `retx_sent_or_older_batch`: whenever `b ∈ missing`, `b` is fresh in cache, off cooldown,
    `arqPaced = true`, and `.audioRetx` has room (discharged deterministically by
    `LaneRoom.always_hasRoom_audioRetx`!), either `cfg.sender` sends `b`'s systematic symbol or
    it sends `p.arqBatchCap` distinct older blocks `s < b` with `s ∈ missing`.
  - `card_ge_mul_of_disjoint_batches`: across `m` pairwise-disjoint clean paced batches that fail
    to include `b`, at least `p.arqBatchCap * m` older blocks `< b` were unheld.
* **Section 3 — Exogenous + sub-product Branch 1 Abel bound & unconditional ARQ closure:**
  - `streaming_algo_own_branch1_decomp_le`: combines `own_symbol_held_or_bad`,
    `RunDeliveryBound.measure_not_canSendSoon_le`,
    `LoadPrefactorCore.streaming_observed_delay_abel_le`, and `ChosenMessages` to give tight
    unconditional Branch 1 bounds and exact exogenous / sub-product decompositions directly on
    `adaptiveCodedSolutionOfTold`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Fresh Own-Symbol, Feedback, and Retransmission `SendRule`s -/

section SendRulesAndBranch1

variable {H : Type} {R : ℕ}

/-- Measurable predicate selecting block `b`'s fresh systematic symbol on `.audioFresh`. -/
def freshOwnContent (p : ProtocolParams ℝ) (bs b : ℕ) : Set (Msg H R ℝ × CodedSend) :=
  {x | (∃ first capRead tgt info, x.1 = Msg.audio b first capRead tgt true info)
    ∧ x.2 = .fec (fecGroup p.fecK bs (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ))}

/-- Measurable predicate selecting block `b`'s ARQ retransmission symbol on `.audioRetx`. -/
def retxBlockContent (p : ProtocolParams ℝ) (bs b : ℕ) : Set (Msg H R ℝ × CodedSend) :=
  {x | (∃ first capRead tgt info, x.1 = Msg.audio b first capRead tgt false info)
    ∧ x.2 = .fec (fecGroup p.fecK bs (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ))}

/-- Measurable predicate selecting any `.feedback` control message. -/
def feedbackContent : Set (Msg H R ℝ × CodedSend) :=
  {x | ∃ ep miss stats, x.1 = Msg.feedback ep miss stats}

theorem measurableSet_freshOwnContent [MeasurableSpace H]
    (p : ProtocolParams ℝ) (bs b : ℕ) :
    MeasurableSet (freshOwnContent (H := H) (R := R) p bs b) := by
  let A : Set (ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ) :=
    {t | t.1 = b ∧ t.2.2.2.2.1 = true}
  have hA : MeasurableSet A :=
    (measurable_fst (measurableSet_singleton b)).inter
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))) (measurableSet_singleton true))
  have h1 : {x : Msg H R ℝ × CodedSend |
        ∃ first capRead tgt info, x.1 = Msg.audio b first capRead tgt true info}
      = (Msg.embed ∘ Prod.fst) ⁻¹'
          (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inl '' A))))) := by
    ext ⟨m, cs⟩
    cases m <;> simp [Msg.embed, A]
    exact fun _ => eq_comm
  have hm1 : MeasurableSet {x : Msg H R ℝ × CodedSend |
      ∃ first capRead tgt info, x.1 = Msg.audio b first capRead tgt true info} := by
    rw [h1]
    exact ((comap_measurable Msg.embed).comp measurable_fst)
      hA.inl_image.inr_image.inr_image.inr_image.inr_image
  exact hm1.inter (measurable_snd (measurableSet_singleton _))

theorem measurableSet_retxBlockContent [MeasurableSpace H]
    (p : ProtocolParams ℝ) (bs b : ℕ) :
    MeasurableSet (retxBlockContent (H := H) (R := R) p bs b) := by
  let A : Set (ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ) :=
    {t | t.1 = b ∧ t.2.2.2.2.1 = false}
  have hA : MeasurableSet A :=
    (measurable_fst (measurableSet_singleton b)).inter
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))) (measurableSet_singleton false))
  have h1 : {x : Msg H R ℝ × CodedSend |
        ∃ first capRead tgt info, x.1 = Msg.audio b first capRead tgt false info}
      = (Msg.embed ∘ Prod.fst) ⁻¹'
          (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inl '' A))))) := by
    ext ⟨m, cs⟩
    cases m <;> simp [Msg.embed, A]
    exact fun _ => eq_comm
  have hm1 : MeasurableSet {x : Msg H R ℝ × CodedSend |
      ∃ first capRead tgt info, x.1 = Msg.audio b first capRead tgt false info} := by
    rw [h1]
    exact ((comap_measurable Msg.embed).comp measurable_fst)
      hA.inl_image.inr_image.inr_image.inr_image.inr_image
  exact hm1.inter (measurable_snd (measurableSet_singleton _))

theorem measurableSet_feedbackContent [MeasurableSpace H] :
    MeasurableSet (feedbackContent (H := H) (R := R)) := by
  have heq : feedbackContent (H := H) (R := R)
      = (Msg.embed ∘ Prod.fst) ⁻¹'
          (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inr '' Set.univ))))) := by
    ext ⟨m, cs⟩
    cases m <;> simp [feedbackContent, Msg.embed]
  rw [heq]
  exact ((comap_measurable Msg.embed).comp measurable_fst)
    MeasurableSet.univ.inr_image.inr_image.inr_image.inr_image.inr_image

theorem disjoint_freshOwnContent {p : ProtocolParams ℝ} {bs b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (freshOwnContent (H := H) (R := R) p bs b₁)
      (freshOwnContent (H := H) (R := R) p bs b₂) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hx₁
  obtain ⟨⟨_, _, _, _, h2⟩, -⟩ := hx₂
  rw [h1] at h2; injection h2 with hseq; exact hne hseq

theorem disjoint_retxBlockContent {p : ProtocolParams ℝ} {bs b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) :
    Disjoint (retxBlockContent (H := H) (R := R) p bs b₁)
      (retxBlockContent (H := H) (R := R) p bs b₂) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hx₁
  obtain ⟨⟨_, _, _, _, h2⟩, -⟩ := hx₂
  rw [h1] at h2; injection h2 with hseq; exact hne hseq

theorem disjoint_freshOwn_retxBlock (p : ProtocolParams ℝ) (bs b₁ b₂ : ℕ) :
    Disjoint (freshOwnContent (H := H) (R := R) p bs b₁)
      (retxBlockContent (H := H) (R := R) p bs b₂) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hx₁
  obtain ⟨⟨_, _, _, _, h2⟩, -⟩ := hx₂
  rw [h1] at h2; injection h2 with _ _ _ _ hf; exact Bool.noConfusion hf

/-- `SendRule` selecting the fresh systematic symbol of block `b` sent from `i` to `j` inside
clock window `[tStart d, tStop d)`. -/
def freshOwnRule (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) (b : ℕ)
    (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := i
  dest := j
  content := freshOwnContent p bs b
  start := tStart
  stop := tStop

/-- `SendRule` selecting the `.feedback` sent by host `j` to `i` inside `[tStart d, tStop d)`. -/
def feedbackTickRule (j i : H) (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := j
  dest := i
  content := feedbackContent
  start := tStart
  stop := tStop

/-- `SendRule` selecting an ARQ retransmission of block `b` from `i` to `j` in `[tStart, tStop)`. -/
def retxBlockRule (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) (b : ℕ)
    (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := i
  dest := j
  content := retxBlockContent p bs b
  start := tStart
  stop := tStop

theorem freshOwnRule_decided [MeasurableSpace H]
    (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) (b : ℕ) {tStart tStop : Draw H R → ℝ}
    (h1 : Measurable tStart) (h2 : Measurable tStop)
    (hm1 : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hm2 : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (freshOwnRule p bs i j b tStart tStop).Decided :=
  ⟨measurableSet_freshOwnContent p bs b, h1, h2, hm1, hm2⟩

theorem feedbackTickRule_decided [MeasurableSpace H]
    (j i : H) {tStart tStop : Draw H R → ℝ}
    (h1 : Measurable tStart) (h2 : Measurable tStop)
    (hm1 : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hm2 : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (feedbackTickRule j i tStart tStop).Decided :=
  ⟨measurableSet_feedbackContent, h1, h2, hm1, hm2⟩

theorem retxBlockRule_decided [MeasurableSpace H]
    (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) (b : ℕ) {tStart tStop : Draw H R → ℝ}
    (h1 : Measurable tStart) (h2 : Measurable tStop)
    (hm1 : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hm2 : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (retxBlockRule p bs i j b tStart tStop).Decided :=
  ⟨measurableSet_retxBlockContent p bs b, h1, h2, hm1, hm2⟩

theorem freshOwnRule_disjoint_message [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m}
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ b, (freshOwnRule p bs i j b (tStart b) (tStop b)).Decided)
    {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) (t : ℕ ×ₗ ℕ) :
    Disjoint
      (((freshOwnRule p bs i j b₁ (tStart b₁) (tStop b₁)).message hτ m f la (hd b₁)).isAt t)
      (((freshOwnRule p bs i j b₂ (tStart b₂) (tStop b₂)).message hτ m f la (hd b₂)).isAt t) :=
  SendRule.disjoint_message hτ (hd b₁) (hd b₂)
    (Or.inr (Or.inr (Or.inl (disjoint_freshOwnContent hne)))) t

theorem feedbackTickRule_disjoint_message [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m}
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (j i : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ k, (feedbackTickRule j i (tStart k) (tStop k)).Decided)
    {k₁ k₂ : ℕ} (hsep : (∀ d, tStop k₁ d ≤ tStart k₂ d) ∨ ∀ d, tStop k₂ d ≤ tStart k₁ d)
    (t : ℕ ×ₗ ℕ) :
    Disjoint
      (((feedbackTickRule j i (tStart k₁) (tStop k₁)).message hτ m f la (hd k₁)).isAt t)
      (((feedbackTickRule j i (tStart k₂) (tStop k₂)).message hτ m f la (hd k₂)).isAt t) :=
  SendRule.disjoint_message hτ (hd k₁) (hd k₂) (Or.inr (Or.inr (Or.inr ⟨rfl, hsep⟩))) t

/-- **Multi-block sub-product bound for fresh own-symbol packet events**
(`measure_freshOwn_subproduct_le`): for any measurable packet-outcome set `A : Set (ℝ × Bool)`,
any `MaskInvariant` exogenous event `F`, and any finite set `U` of blocks, the probability that `F`
holds and every block `b ∈ U` hits `A` on its fresh own-symbol send is at most
`P(F) * q ^ U.card`. -/
theorem measure_freshOwn_subproduct_le [Finite H] [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ b, (freshOwnRule p bs i j b (tStart b) (tStop b)).Decided)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (i, j) A ≤ q)
    (U : Finset ℕ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ b ∈ U,
        D ω ∈ ((freshOwnRule p bs i j b (tStart b) (tStop b)).message hτ m f la (hd b)).sentIn
          Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun b => (freshOwnRule p bs i j b (tStart b) (tStop b)).message hτ m f la (hd b))
    (fun b₁ b₂ hne t => freshOwnRule_disjoint_message hτ la p bs i j hd hne t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

/-- **Exogenous episode-loss event on link `i → j` at true time `s`:** active forward outage or
storm-coupled burst loss (independent of packet-numbered `dropped` and `pktJitter`). -/
def EpisodeLossAt {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) : Prop :=
  0 < GenerativeWorld.backlog (d.outage i j) (d.released i j s)
    ∨ ((0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        ∨ 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s))
      ∧ 0 < GenerativeWorld.backlog (d.stormLoss i j) (d.leaves i s))

/-- `d.lost f i j s q` splits cleanly into exogenous `EpisodeLossAt` or packet-level `d.dropped`. -/
theorem lost_iff_episodeLoss_or_dropped {m : Told H R} (f : Member m) (d : Draw H R)
    (i j : H) (s : Time) (q : ℕ) :
    d.lost f i j s q ↔ EpisodeLossAt f d i j s ∨ d.dropped i j q = true := by
  unfold Draw.lost EpisodeLossAt; tauto

/-- **Deterministic Branch 1 delivery on `adaptiveCodedSolution` (`own_symbol_held_or_bad`):**
if block `b`'s fresh own symbol is emitted at handover `n`, and block `b` is not held by `j` at
`tDead`, then at the handover time `t` and packet number `q`, either exogenous `EpisodeLossAt`
holds, or `d.dropped = true`, or `tDead < d.observed f cfg.sender j t q`. -/
theorem own_symbol_held_or_bad [DecidableEq H] {m : Told H R} {f : Member m}
    {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {d : Draw H R} {w : World H R} {la : ℕ+}
    {j : H} {b n l : ℕ} {s : H × Msg H R ℝ × CodedSend} {tDead : Time}
    (hs : w.sender = cfg.sender) (hfirst : ∀ b', w.source.first b' = b' * cfg.capBlock)
    (hdel : ∀ i' j' t q, w.network.deliver i' j' t q = d.delivery f i' j' t q)
    (hpass : ∀ T : Time, ∃ n', T < (adaptiveCodedSolution cfg p).eventTime w la n')
    (hsend : (sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)[l]? = some s)
    (hj : s.1 = j)
    (hcont : s.2.2 = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)))
    (hmiss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    let t := (adaptiveCodedSolution cfg p).eventTime w la n
    let q := numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n l
    EpisodeLossAt f d cfg.sender j t ∨ d.dropped cfg.sender j q = true
      ∨ tDead < d.observed f cfg.sender j t q := by
  intro t q
  by_contra hnot
  push Not at hnot
  obtain ⟨hep, hdrop, hobs⟩ := hnot
  have hnlost : ¬ d.lost f cfg.sender j t q := by
    rw [lost_iff_episodeLoss_or_dropped]; exact fun h => h.elim hep hdrop
  obtain ⟨n', q', msg, he, hq', ht', hdest, hcont'⟩ :=
    symbol_arrives hs hfirst hdel hpass hsend hj hcont hnlost
  exact hmiss (held_of_own_symbol he hq' hdest hcont' (ht'.trans_le hobs))

end SendRulesAndBranch1

/-! ## Section 2 — Deterministic Paced Oldest-First ARQ Drain -/

section PacedArqDrain

variable {H : Type} {R : ℕ}

private theorem pairwise_le_insertSortedNat (a : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (insertSortedNat a l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hpw => by
    unfold insertSortedNat
    split_ifs with h
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, hpw⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact h
      · exact h.trans ((List.pairwise_cons.1 hpw).1 y hy')
    · obtain ⟨hxh, hpw'⟩ := List.pairwise_cons.1 hpw
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, pairwise_le_insertSortedNat a hpw'⟩
      rcases mem_insertSortedNat.1 hy with rfl | hy'
      · omega
      · exact hxh y hy'

private theorem pairwise_le_sortNat : ∀ (l : List ℕ), (sortNat l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | a :: l => pairwise_le_insertSortedNat a (pairwise_le_sortNat l)

/-- `retransmissionQueue st origin missing = sortNat missing.dedup` is strictly increasing. -/
theorem pairwise_lt_retransmissionQueue (st : HostState H R ℝ) (origin : H) (missing : List ℕ) :
    (retransmissionQueue st origin missing).Pairwise (· < ·) := by
  unfold retransmissionQueue
  have hle := pairwise_le_sortNat missing.dedup
  have hnd := nodup_sortNat (List.nodup_dedup missing)
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- Block sequence number carried by a sender audio candidate. -/
def retxSeqOf (a : H × Msg H R ℝ × ℕ × ℕ) : ℕ :=
  match a.2.1 with
  | .audio seq _ _ _ _ _ => seq
  | _ => 0

private theorem foldl_retransmissionStep_blocks [DecidableEq H] (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ), q.Nodup →
      ∀ (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        (acc.1.map retxSeqOf).Nodup →
        (∀ x ∈ acc.1, x.1 = origin ∧ x.2.1.lane = .audioRetx
          ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
          ∧ retxSeqOf x ∉ q) →
        let out := q.foldl (retransmissionStep cfg p st origin now) acc
        (out.1.map retxSeqOf).Nodup
          ∧ (∀ x ∈ out.1, x.1 = origin ∧ x.2.1.lane = .audioRetx
              ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ)))
          ∧ (∀ s ∈ out.1.map retxSeqOf, s ∈ acc.1.map retxSeqOf ∨ s ∈ q)
  | [], _, acc, hnd, hall =>
      ⟨hnd, fun x hx => ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1⟩,
        fun _ hs => Or.inl hs⟩
  | s :: q, hqnd, acc, hnd, hall => by
    obtain ⟨hsq, hqnd'⟩ := List.nodup_cons.1 hqnd
    rw [List.foldl_cons]
    have hstep_inv :
        ((retransmissionStep cfg p st origin now acc s).1.map retxSeqOf).Nodup
        ∧ (∀ x ∈ (retransmissionStep cfg p st origin now acc s).1,
            x.1 = origin ∧ x.2.1.lane = .audioRetx
            ∧ x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))
            ∧ retxSeqOf x ∉ q)
        ∧ (∀ u ∈ (retransmissionStep cfg p st origin now acc s).1.map retxSeqOf,
            u ∈ acc.1.map retxSeqOf ∨ u = s) := by
      unfold retransmissionStep
      split_ifs with hc
      · cases hfind : st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
        | none =>
          exact ⟨hnd, fun x hx => ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1,
              fun hm => (hall x hx).2.2.2 (List.mem_cons_of_mem s hm)⟩,
            fun _ hu => Or.inl hu⟩
        | some e =>
          have he1 : e.1 = s := by
            have h := List.find?_some hfind
            simp only [decide_eq_true_eq] at h
            exact h.1
          have hnot_acc : s ∉ acc.1.map retxSeqOf := fun hm => by
            obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hm
            exact (hall x hx).2.2.2 (hxs ▸ List.mem_cons_self)
          refine ⟨?_, ?_, ?_⟩
          · rw [List.map_append, List.map_singleton]
            dsimp only [retxSeqOf]
            rw [he1]
            exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun u hu v hv => by
              rw [List.mem_singleton.1 hv]; exact fun hEq => hnot_acc (hEq ▸ hu)⟩
          · intro x hx
            rcases List.mem_append.1 hx with h1 | h1
            · exact ⟨(hall x h1).1, (hall x h1).2.1, (hall x h1).2.2.1,
                fun hm => (hall x h1).2.2.2 (List.mem_cons_of_mem s hm)⟩
            · rw [List.mem_singleton.1 h1]
              exact ⟨rfl, rfl, by simp [retxSeqOf], by simpa [retxSeqOf, he1] using hsq⟩
          · intro u hu
            rw [List.map_append, List.map_singleton, retxSeqOf, he1] at hu
            rcases List.mem_append.1 hu with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_singleton.1 h1)
      · exact ⟨hnd, fun x hx => ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1,
            fun hm => (hall x hx).2.2.2 (List.mem_cons_of_mem s hm)⟩,
          fun _ hu => Or.inl hu⟩
    obtain ⟨r1, r2, r3⟩ := foldl_retransmissionStep_blocks cfg p st origin now q hqnd' _
      hstep_inv.1 hstep_inv.2.1
    refine ⟨r1, r2, fun u hu => ?_⟩
    rcases r3 u hu with h1 | h1
    · rcases hstep_inv.2.2 u h1 with h2 | rfl
      · exact Or.inl h2
      · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem s h1)

/-- **Oldest-first ARQ dichotomy (`retx_sent_or_older_batch`):** when `cfg.sender` handles a
sender-paced feedback from `origin` listing `b`, where `b` is fresh in cache, off cooldown, and
`.audioRetx` has deterministic room for a full batch (`LaneRoom.always_hasRoom_audioRetx`), EITHER:
1. `cfg.sender` sends `b`'s systematic symbol in `stepHost.sends`, OR
2. `cfg.sender` sends a full batch of `p.arqBatchCap` distinct older blocks `S : Finset ℕ` such
   that every `s ∈ S` satisfies `s < b`, `s ∈ missing`, and `s`'s systematic symbol appears in
   `stepHost.sends`. -/
theorem retx_sent_or_older_batch [DecidableEq H] {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {st : HostState H R ℝ} {now : ℝ} {origin : H} {epoch : ℕ} {missing : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {brought : List ℕ} {stamp : ℝ} {b : ℕ}
    (hb : b ∈ missing)
    (hcache : ∃ e ∈ st.cache, e.1 = b ∧ now - e.2.2.1 ≤ p.maxLat)
    (hcool : onRetxCooldown p.retxCooldown (st.lastRetx origin) now b = false)
    (hpaced : arqPaced p st origin now = true)
    (hroom : HasRoom cfg p st.log now .audioRetx origin p.arqBatchCap
      (p.arqBatchCap * cfg.capBlock)) :
    (∃ msg, (origin, msg, some (b / (p.fecK : ℕ), b % (p.fecK : ℕ)))
        ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
          ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).2.sends)
      ∨ ∃ S : Finset ℕ, S.card = p.arqBatchCap
        ∧ (∀ s ∈ S, s < b ∧ s ∈ missing
            ∧ ∃ msg, (origin, msg, some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))
                ∈ (stepHost Nat.floor Int.floor cfg p cfg.sender st
                  ⟨now, .received origin (.feedback epoch missing stats)
                    brought stamp⟩).2.sends) := by
  by_cases hlt : answersBefore cfg p st origin now missing b < p.arqBatchCap
  · left
    have hroom' : HasRoom cfg p st.log now .audioRetx origin
        (answersBefore cfg p st origin now missing b + 1)
        ((answersBefore cfg p st origin now missing b + 1) * cfg.capBlock) :=
      ⟨(Nat.add_le_add_left hlt _).trans hroom.1,
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt) _).trans hroom.2⟩
    exact retransmission_sent hb hcache hcool hpaced hlt hroom'
  · right
    set q := retransmissionQueue st origin missing with hq
    set pref := q.take (q.idxOf b) with hpref
    set step := retransmissionStep cfg p st origin now with hstep
    set acc := pref.foldl step ([], st.lastRetx origin) with hacc
    have hbq : b ∈ q := by rw [hq, retransmissionQueue, mem_sortNat, List.mem_dedup]; exact hb
    have hpw : q.Pairwise (· < ·) := pairwise_lt_retransmissionQueue st origin missing
    have hidx_lt : q.idxOf b < q.length := List.idxOf_lt_length_iff.2 hbq
    have hpref_lt : ∀ s ∈ pref, s < b := fun s hs => by
      obtain ⟨i, hi, his⟩ := List.mem_take_iff_getElem.1 hs
      have hi' : i < q.idxOf b := lt_of_lt_of_le hi (min_le_left _ _)
      have hget := List.pairwise_iff_getElem.1 hpw i (q.idxOf b) (hi'.trans hidx_lt) hidx_lt hi'
      rwa [his, List.getElem_idxOf hidx_lt] at hget
    have hpref_nd : pref.Nodup := (List.take_sublist _ _).nodup (nodup_sortNat (List.nodup_dedup _))
    have hspec := foldl_retransmissionStep_spec cfg p st origin now pref ([], st.lastRetx origin)
      (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
    have hlen_eq : acc.1.length = p.arqBatchCap :=
      le_antisymm hspec.1 (not_lt.1 hlt)
    obtain ⟨hnd, hall_x, hsub_pref⟩ := foldl_retransmissionStep_blocks cfg p st origin now pref
      hpref_nd ([], st.lastRetx origin) List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
    set st0 := if st.ticking then st else { st with epochStart := now } with hst0
    set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
    have hq1 : retransmissionQueue st1 origin missing = q := by rw [hst1, hst0]; split_ifs <;> rfl
    have hstep1 : retransmissionStep cfg p st1 origin now = step := by
      rw [hst1, hst0]; split_ifs <;> rfl
    have hlr1 : st1.lastRetx origin = st.lastRetx origin := by rw [hst1, hst0]; split_ifs <;> rfl
    have hp1 : arqPaced p st1 origin now = true := by rw [hst1, hst0]; split_ifs <;> exact hpaced
    have haudio : (handlerOutcome cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
        = (q.foldl step ([], st.lastRetx origin)).1 := by
      unfold handlerOutcome stepReceived; dsimp only
      rw [ite_eq_left rfl, receiveFeedback_audio cfg p origin st1 now epoch missing stats, hp1]
      simp only [↓reduceIte, hq1, hstep1, hlr1]
    obtain ⟨Ltail, hLtail, -⟩ := foldl_retransmissionStep_append cfg p st origin now
      (q.drop (q.idxOf b)) acc
    have haudio_split : (handlerOutcome cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
        = acc.1 ++ Ltail := by
      rw [haudio]
      conv_lhs => rw [← List.take_append_drop (q.idxOf b) q, List.foldl_append]
      exact hLtail
    set S : Finset ℕ := (acc.1.map retxSeqOf).toFinset
    refine ⟨S, ?_, fun s hs => ?_⟩
    · rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen_eq]
    · have hs_mem : s ∈ acc.1.map retxSeqOf := List.mem_toFinset.1 hs
      have hs_pref : s ∈ pref := (hsub_pref s hs_mem).resolve_left List.not_mem_nil
      have hs_q : s ∈ q := (List.take_sublist _ _).subset hs_pref
      have hs_miss : s ∈ missing := by
        rw [hq, retransmissionQueue, mem_sortNat, List.mem_dedup] at hs_q; exact hs_q
      refine ⟨hpref_lt s hs_pref, hs_miss, ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs_mem
      obtain ⟨hx_org, hx_lane, hx_sym⟩ := hall_x x hx
      set o := handlerOutcome cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩ with ho
      set g : H × Msg H R ℝ × ℕ × ℕ → H × Msg H R ℝ × Option (ℕ × ℕ) :=
        fun a => (a.1, a.2.1, some a.2.2) with hg
      have hctrl : o.ctrl = [] := by
        rw [ho]; unfold handlerOutcome stepReceived; simp only [↓reduceIte]
      have hcands : handlerCands cfg cfg.sender o = acc.1.map g ++ Ltail.map g := by
        rw [handlerCands, ite_eq_left rfl, hctrl, List.map_nil, List.append_nil, haudio_split,
          List.map_append]
      have hgx : g x = (origin, x.2.1, some (retxSeqOf x / (p.fecK : ℕ),
          retxSeqOf x % (p.fecK : ℕ))) := by
        dsimp only [g]; rw [hx_org, hx_sym]
      refine ⟨x.2.1, ?_⟩
      rw [← hgx]
      change g x ∈ ((handlerCands cfg cfg.sender o).foldl
        (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) (o.state.log, [])).2
      rw [hcands, List.foldl_append, show o.state.log = st.log from handlerOutcome_log cfg p
        cfg.sender st _]
      refine foldl_gateStep_mem _ _ (foldl_gateStep_mem_of_room _ _
        (List.mem_map.2 ⟨x, hx, rfl⟩) ?_ ?_)
      · refine (Nat.add_le_add_left (List.length_filter_le _ _) _).trans ?_
        rw [List.length_map, hlen_eq, show (g x).2.1.lane = .audioRetx from hx_lane,
          show (g x).1 = origin from hx_org]
        exact hroom.1
      · rw [show (g x).2.1.lane = .audioRetx from hx_lane, show (g x).1 = origin from hx_org]
        refine (Nat.add_le_add_left ?_ _).trans hroom.2
        refine (List.sum_le_length_nsmul _ cfg.capBlock fun z hz => ?_).trans ?_
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
          simp [hg, sendCost]
        · rw [smul_eq_mul, List.length_map]
          exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
            (by rw [List.length_map, hlen_eq]))

/-- **All `m` pairwise-disjoint clean ARQ batches force `B * m ≤ U.card`:**
if `S : Fin m → Finset ℕ` are `m` pairwise disjoint subsets of a finite set `U` each of cardinality
`B`, then `B * m ≤ U.card`. -/
theorem card_ge_mul_of_disjoint_batches {m B : ℕ} {U : Finset ℕ} {S : Fin m → Finset ℕ}
    (hcard : ∀ i, (S i).card = B) (hsub : ∀ i, S i ⊆ U)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    B * m ≤ U.card := by
  have h1 : (Finset.univ.biUnion S).card = ∑ i : Fin m, (S i).card :=
    Finset.card_biUnion fun i _ j _ hij => hdisj hij
  have h2 : Finset.univ.biUnion S ⊆ U := Finset.biUnion_subset.2 fun i _ => hsub i
  have h3 : ∑ i : Fin m, (S i).card = B * m := by simp [hcard, mul_comm]
  exact h3 ▸ h1 ▸ Finset.card_le_card h2

/-- **Sharp `answersBefore` upper bound (`answersBefore_le_card_older_missing`):**
the number of blocks scheduled before `b` in `retransmissionQueue` is at most the number of
distinct blocks `s < b` in `missing`. -/
theorem answersBefore_le_card_older_missing [DecidableEq H] {cfg : ToldConfig H R ℝ}
    {p : ProtocolParams ℝ} {st : HostState H R ℝ} {origin : H} {now : ℝ} {missing : List ℕ}
    {b : ℕ} (hb : b ∈ missing) :
    answersBefore cfg p st origin now missing b
      ≤ (missing.toFinset.filter (· < b)).card := by
  set q := retransmissionQueue st origin missing with hq
  obtain ⟨L, hL, hlen⟩ := foldl_retransmissionStep_append cfg p st origin now
    (q.take (q.idxOf b)) ([], st.lastRetx origin)
  have hbq : b ∈ q := by rw [hq, retransmissionQueue, mem_sortNat, List.mem_dedup]; exact hb
  have hpw : q.Pairwise (· < ·) := pairwise_lt_retransmissionQueue st origin missing
  have hidx_lt : q.idxOf b < q.length := List.idxOf_lt_length_iff.2 hbq
  have hnd : (q.take (q.idxOf b)).Nodup :=
    (List.take_sublist _ _).nodup (nodup_sortNat (List.nodup_dedup _))
  have hsub : (q.take (q.idxOf b)).toFinset ⊆ missing.toFinset.filter (· < b) := by
    intro s hs
    have hsp : s ∈ q.take (q.idxOf b) := List.mem_toFinset.1 hs
    have hsq : s ∈ q := (List.take_sublist _ _).subset hsp
    have hsm : s ∈ missing := by
      rw [hq, retransmissionQueue, mem_sortNat, List.mem_dedup] at hsq; exact hsq
    obtain ⟨i, hi, his⟩ := List.mem_take_iff_getElem.1 hsp
    have hi' : i < q.idxOf b := lt_of_lt_of_le hi (min_le_left _ _)
    have hlt := List.pairwise_iff_getElem.1 hpw i (q.idxOf b) (hi'.trans hidx_lt) hidx_lt hi'
    rw [his, List.getElem_idxOf hidx_lt] at hlt
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hsm, hlt⟩
  have hcard : (q.take (q.idxOf b)).length ≤ (missing.toFinset.filter (· < b)).card := by
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_card hsub
  have hfl : ((q.take (q.idxOf b)).filter fun s => decide (s ∈ st.cache.map Prod.fst)).length
      ≤ (q.take (q.idxOf b)).length := List.length_filter_le _ _
  unfold answersBefore
  rw [← hq, hL, List.nil_append]
  exact hlen.trans (hfl.trans hcard)

end PacedArqDrain

/-! ## Section 3 — Sub-Product Feedback/Retx Bounds, Deterministic Room, and `CanAnswer` -/

section ArqClosure

variable {H : Type} {R : ℕ}

theorem retxBlockRule_disjoint_message [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m}
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ b, (retxBlockRule p bs i j b (tStart b) (tStop b)).Decided)
    {b₁ b₂ : ℕ} (hne : b₁ ≠ b₂) (t : ℕ ×ₗ ℕ) :
    Disjoint
      (((retxBlockRule p bs i j b₁ (tStart b₁) (tStop b₁)).message hτ m f la (hd b₁)).isAt t)
      (((retxBlockRule p bs i j b₂ (tStart b₂) (tStop b₂)).message hτ m f la (hd b₂)).isAt t) :=
  SendRule.disjoint_message hτ (hd b₁) (hd b₂)
    (Or.inr (Or.inr (Or.inl (disjoint_retxBlockContent hne)))) t

/-- **Multi-tick sub-product bound for `.feedback` packet events**
(`measure_feedbackTick_subproduct_le`). -/
theorem measure_feedbackTick_subproduct_le [Finite H] [DecidableEq H] [Countable H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (j i : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ k, (feedbackTickRule j i (tStart k) (tStop k)).Decided)
    (hsep : ∀ k₁ k₂, k₁ ≠ k₂ →
      (∀ d, tStop k₁ d ≤ tStart k₂ d) ∨ ∀ d, tStop k₂ d ≤ tStart k₁ d)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (j, i) A ≤ q)
    (U : Finset ℕ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ k ∈ U,
        D ω ∈ ((feedbackTickRule j i (tStart k) (tStop k)).message hτ m f la (hd k)).sentIn
          Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun k => (feedbackTickRule j i (tStart k) (tStop k)).message hτ m f la (hd k))
    (fun k₁ k₂ hne t => feedbackTickRule_disjoint_message hτ la j i hd (hsep k₁ k₂ hne) t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

/-- **Multi-block sub-product bound for `.audioRetx` packet events**
(`measure_retxBlock_subproduct_le`). -/
theorem measure_retxBlock_subproduct_le [Finite H] [DecidableEq H] [Countable H]
    [MeasurableSpace H] [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ b, (retxBlockRule p bs i j b (tStart b) (tStop b)).Decided)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (i, j) A ≤ q)
    (U : Finset ℕ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ b ∈ U,
        D ω ∈ ((retxBlockRule p bs i j b (tStart b) (tStop b)).message hτ m f la (hd b)).sentIn
          Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun b => (retxBlockRule p bs i j b (tStart b) (tStop b)).message hτ m f la (hd b))
    (fun b₁ b₂ hne t => retxBlockRule_disjoint_message hτ la p bs i j hd hne t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

/-- **Generic `.audioRetx` budget verification for `deriveProtocolParams`:**
whenever `2 < p.pingMsgs` and `maxRetxBursts ≤ min p.retxMsgs (p.retxFrames / cfg.capBlock)`,
`paramsOfTold` satisfies both message and frame room hypotheses of
`LaneRoom.always_hasRoom_audioRetx`. -/
theorem deriveProtocolParams_audioRetx_room (cfg : ToldConfig H R ℝ) (la : ℕ+)
    (w : ObjectiveWeights ℝ) (u adaptTime : ℝ) (hwin : 0 < cfg.rateBound)
    (hping : 2 < (deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime).pingMsgs)
    (hfit : (4 * ((deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime).pingMsgs - 2)) / 3
        + 1
      ≤ min (deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime).retxMsgs
          ((deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime).retxFrames
            / cfg.capBlock)) :
    let hp := deriveProtocolParams Nat.floor Real.sqrt cfg la w u adaptTime
    (Nat.floor (cfg.rateBound / (3 * hp.tick / 4)) + 1) * hp.arqBatchCap ≤ hp.retxMsgs
      ∧ (Nat.floor (cfg.rateBound / (3 * hp.tick / 4)) + 1) * hp.arqBatchCap * cfg.capBlock
          ≤ hp.retxFrames := by
  intro hp
  have hping' : 2 < hp.pingMsgs := hping
  have htick_eq : hp.tick = cfg.rateBound / ((hp.pingMsgs - 2 : ℕ) : ℝ) := by
    have h := hping'
    dsimp only [hp, deriveProtocolParams] at h ⊢
    exact ite_eq_left h
  have hpm_pos : (0 : ℝ) < ((hp.pingMsgs - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < hp.pingMsgs - 2 by omega)
  have hdiv : cfg.rateBound / (3 * hp.tick / 4)
      = ((4 * (hp.pingMsgs - 2) : ℕ) : ℝ) / (3 : ℝ) := by
    rw [htick_eq]
    push_cast
    field_simp [hwin.ne', hpm_pos.ne']
  have hfl : Nat.floor (cfg.rateBound / (3 * hp.tick / 4)) = (4 * (hp.pingMsgs - 2)) / 3 := by
    rw [hdiv, Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (4 * (hp.pingMsgs - 2)) 3
    · rw [div_lt_iff₀ (by norm_num)]
      have hlt : 4 * (hp.pingMsgs - 2) < ((4 * (hp.pingMsgs - 2)) / 3 + 1) * 3 := by omega
      exact_mod_cast hlt
  set B : ℕ := (4 * (hp.pingMsgs - 2)) / 3 + 1 with hB
  have hBpos : 0 < B := Nat.succ_pos _
  have hcap_eq : hp.arqBatchCap = min hp.retxMsgs (hp.retxFrames / cfg.capBlock) / B := by
    have hdiv_ge : 1 ≤ min hp.retxMsgs (hp.retxFrames / cfg.capBlock) / B :=
      (Nat.le_div_iff_mul_le hBpos).2 (by simpa [hp, hB] using hfit)
    dsimp only [hp, deriveProtocolParams] at hdiv_ge ⊢
    exact max_eq_right hdiv_ge
  rw [hfl, ← hB, hcap_eq]
  have hmul_le : B * (min hp.retxMsgs (hp.retxFrames / cfg.capBlock) / B)
      ≤ min hp.retxMsgs (hp.retxFrames / cfg.capBlock) := Nat.mul_div_le _ _
  refine ⟨hmul_le.trans (min_le_left _ _), ?_⟩
  have hfr_div : B * (min hp.retxMsgs (hp.retxFrames / cfg.capBlock) / B)
      ≤ hp.retxFrames / cfg.capBlock := hmul_le.trans (min_le_right _ _)
  exact (Nat.mul_le_mul_right cfg.capBlock hfr_div).trans (Nat.div_mul_le_self _ _)

/-- **Deterministic `CanAnswer` when fewer than `arqBatchCap` older blocks are missing**
(`canAnswer_of_older_lt_batch`): replaces the vacuous `p.cacheCap ≤ p.arqBatchCap` hypothesis of
`AlgorithmArqLate.canAnswer_of_room` with the real paced oldest-first batch capacity `arqBatchCap`
and `LaneRoom.always_hasRoom_audioRetx`. -/
theorem canAnswer_of_older_lt_batch [DecidableEq H] {m : Told H R} {f : Member m}
    {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}
    {j : H} {b : ℕ} {pl : AttemptPlan H R cfg.sender j}
    (htick : 0 < p.tick) (hwin : 0 ≤ cfg.rateBound)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hlast : ∀ a, 1 ≤ a → a < pl.attempts → pl.bound (2 * a + 1) d ≤ readyAtM f (b + p.cacheCap) d)
    (hregular : ∀ a, 1 ≤ a → a < pl.attempts → ∀ n epoch missing stats cs brought stamp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback epoch missing stats, cs) brought stamp) → b ∈ missing →
      pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
      (adaptiveCodedSolution cfg p).eventTime w la n < pl.bound (2 * a + 1) d →
      let now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      let st := hostAt cfg p w la n cfg.sender
      (missing.toFinset.filter (· < b)).card < p.arqBatchCap
        ∧ arqPaced p st j now = true
        ∧ (∀ e ∈ st.cache, e.1 = b → now - e.2.2.1 ≤ p.maxLat)
        ∧ (onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false
          ∨ ∃ n' < n, pl.bound (2 * a) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
            ∧ ∃ msg, (j, msg, .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
                (b % (p.fecK : ℕ))) ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender)) :
    CanAnswer f cfg p b pl w la d := by
  intro a ha hlt
  refine ⟨hlast a ha hlt, fun n epoch missing stats cs brought stamp hat hb hlo hhi e he heb => ?_⟩
  obtain ⟨holder, hpaced, hfresh, hcool⟩ := hregular a ha hlt n epoch missing stats cs brought stamp
    hat hb hlo hhi
  have hab : answersBefore cfg p (hostAt cfg p w la n cfg.sender) j
      ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) missing b
      < p.arqBatchCap :=
    (answersBefore_le_card_older_missing hb).trans_lt holder
  exact ⟨hfresh e he heb, hab, hpaced,
    always_hasRoom_audioRetx cfg p htick hwin w la j n _ hpaced hab hmsg hfr, hcool⟩

end ArqClosure

/-! ## Section 4 — Exogenous Causal Lower Bound Directly on `adaptiveCodedSolution` -/

section ExogenousCausalLower

variable {H : Type} {R : ℕ}

/-- **Unit-slope backlog monotonicity (`add_backlog_le_add_backlog`):** for any monotone `X` with
bounded backlog at `t' ≥ t`, `t + backlog X t ≤ t' + backlog X t'`. -/
theorem add_backlog_le_add_backlog {X : Time → ℝ} (hmono : Monotone X) {t t' : Time}
    (htt' : t ≤ t') (hbdd : BddAbove {x | ∃ s ≤ t', x = X t' - X s - (t' - s)}) :
    t + GenerativeWorld.backlog X t ≤ t' + GenerativeWorld.backlog X t' := by
  have hle : GenerativeWorld.backlog X t ≤ GenerativeWorld.backlog X t' + (t' - t) := by
    refine csSup_le ⟨0, t, le_rfl, by simp⟩ ?_
    rintro x ⟨s, hs, rfl⟩
    have h1 : X t' - X s - (t' - s) ≤ GenerativeWorld.backlog X t' :=
      le_csSup hbdd ⟨s, hs.trans htt', rfl⟩
    have h2 : X t ≤ X t' := hmono htt'
    linarith
  linarith

/-- **Sub-unit coupled backlog monotonicity (`add_mul_backlog_le`):** for `0 ≤ c ≤ 1` and monotone
`X` bounded at `t' ≥ t`, `t + c * backlog X t ≤ t' + c * backlog X t'`. -/
theorem add_mul_backlog_le {X : Time → ℝ} (hmono : Monotone X) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {t t' : Time} (htt' : t ≤ t')
    (hbdd : BddAbove {x | ∃ s ≤ t', x = X t' - X s - (t' - s)}) :
    t + c * GenerativeWorld.backlog X t ≤ t' + c * GenerativeWorld.backlog X t' := by
  have h1 := add_backlog_le_add_backlog hmono htt' hbdd
  nlinarith

/-- **Outage persistence (`outage_active_or_ge`):** if `t' < t + backlog X t` for `t ≤ t'`, then
`0 < backlog X t'`. -/
theorem outage_active_or_ge {X : Time → ℝ} (hmono : Monotone X) {t t' : Time} (htt' : t ≤ t')
    (hbdd : BddAbove {x | ∃ s ≤ t', x = X t' - X s - (t' - s)})
    (hdead : t' < t + GenerativeWorld.backlog X t) :
    0 < GenerativeWorld.backlog X t' := by
  have h1 := add_backlog_le_add_backlog hmono htt' hbdd
  linarith

/-- **100% Exogenous single-link causal lateness event (`CausalLateExog`):** holds whenever at the
causal send time `t₀` of block `b`, the forward `released` time, forward `outage` clearing time,
coupled `mediumStorm` clearing time (when `stormCoupling ≤ 1`), or coupled `channelStorm` clearing
time (when `channelCoupling ≤ 1`) already exceeds `tDead`. Independent of all packet draws
(`d.dropped`, `d.pktJitter`) and of all algorithm levels. -/
def CausalLateExog {m : Told H R} (f : Member m) (d : Draw H R) (i j : H)
    (t₀ tDead : Time) : Prop :=
  tDead < d.released i j t₀ + d.split i j * f.roundTrip i j
    ∨ tDead < d.released i j t₀ + GenerativeWorld.backlog (d.outage i j) (d.released i j t₀)
        + d.split i j * f.roundTrip i j
    ∨ (f.stormCoupling i j ≤ 1
        ∧ tDead < d.leaves i t₀
            + f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i t₀)
            + d.split i j * f.roundTrip i j)
    ∨ (f.channelCoupling i j ≤ 1
        ∧ tDead < d.leaves i t₀
            + f.channelCoupling i j
                * GenerativeWorld.backlog d.channelStorm (d.channelTime f i t₀)
            + d.split i j * f.roundTrip i j)

/-- `CausalLateExog` is invariant under `maskDraw` (zero dependence on `dropped` or `pktJitter`). -/
theorem causalLateExog_maskDraw [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    {t₀ tDead : Draw H R → Time}
    (ht₀ : ∀ c d, t₀ (maskDraw c d) = t₀ d) (hdead : ∀ c d, tDead (maskDraw c d) = tDead d)
    (c : H × H → ℕ) (d : Draw H R) :
    CausalLateExog f (maskDraw c d) i j (t₀ (maskDraw c d)) (tDead (maskDraw c d))
      ↔ CausalLateExog f d i j (t₀ d) (tDead d) := by
  rw [ht₀, hdead]; rfl

/-- **Every packet sent at `s ≥ t₀` is blocked by `CausalLateExog`:** either lost (`d.lost`) or
observed strictly after `tDead`. -/
theorem causalLateExog_blocks_all_sends {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) {i j : H} {t₀ tDead s : Time} (hs : t₀ ≤ s) (q : ℕ)
    (hbt_h : BddAbove {x | ∃ u ≤ s, x = d.hostPaused i s - d.hostPaused i u - (s - u)})
    (hbt_l : BddAbove {x | ∃ u ≤ d.leaves i s,
      x = d.linkPaused i j (d.leaves i s) - d.linkPaused i j u - (d.leaves i s - u)})
    (hbt_o : BddAbove {x | ∃ u ≤ d.released i j s,
      x = d.outage i j (d.released i j s) - d.outage i j u - (d.released i j s - u)})
    (hbt_m : BddAbove {x | ∃ u ≤ d.leaves i s,
      x = d.mediumStorm i (d.leaves i s) - d.mediumStorm i u - (d.leaves i s - u)})
    (hbt_c : BddAbove {x | ∃ u ≤ d.channelTime f i s,
      x = d.channelStorm (d.channelTime f i s) - d.channelStorm u - (d.channelTime f i s - u)})
    (hlate : CausalLateExog f d i j t₀ tDead) :
    d.lost f i j s q ∨ tDead < d.observed f i j s q := by
  have hlv : d.leaves i t₀ ≤ d.leaves i s :=
    add_backlog_le_add_backlog (hd.hostPaused_monotone i) hs hbt_h
  have hrel : d.released i j t₀ ≤ d.released i j s :=
    add_backlog_le_add_backlog (hd.linkPaused_monotone i j) hlv hbt_l
  have hsb_nn : 0 ≤ GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) := backlog_nonneg _ _
  have hcb_nn : 0 ≤ GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) :=
    backlog_nonneg _ _
  have hsc_nn : 0 ≤ f.stormCoupling i j := f.stormCoupling_nonneg i j
  have hcc_nn : 0 ≤ f.channelCoupling i j := f.channelCoupling_nonneg i j
  have hjs_nn : 0 ≤ 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
      then f.stormJitterFactor i j else 0)
    + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
      then f.channelJitterFactor i j else 0) := by
    have h1 : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0 := by
      split_ifs; exacts [f.stormJitterFactor_nonneg i j, le_rfl]
    have h2 : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0 := by
      split_ifs; exacts [f.channelJitterFactor_nonneg i j, le_rfl]
    linarith
  have htx_nn : 0 ≤ d.txJitter i (d.leaves i s) := hd.txJitterLevel_nonneg i _
  have hjit_nn : 0 ≤ d.jitter i j (d.released i j s) := hd.jitterLevel_nonneg i j _
  have hpkt_nn : 0 ≤ d.pktJitter i j q := hd.pktJitter_nonneg i j q
  have hrx_nn : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := hd.rxJitterLevel_nonneg j _
  have hhp_nn : 0 ≤ GenerativeWorld.backlog (d.hostPaused j) (d.reaches f i j s q) :=
    backlog_nonneg _ _
  have hobs_ge : d.released i j s
      + f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
      + f.channelCoupling i j * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
      + d.split i j * f.roundTrip i j ≤ d.observed f i j s q := by
    have h1 : d.arrivesAtRx f i j s q ≤ d.reaches f i j s q := by
      unfold Draw.reaches; linarith
    have h2 : d.reaches f i j s q ≤ d.observed f i j s q := by
      unfold Draw.observed; linarith
    have h3 : d.released i j s
        + f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        + f.channelCoupling i j * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        + d.split i j * f.roundTrip i j ≤ d.arrivesAtRx f i j s q := by
      unfold Draw.arrivesAtRx
      dsimp only
      have hjm : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
          then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) :=
        mul_nonneg hjs_nn hjit_nn
      linarith
    exact h3.trans (h1.trans h2)
  have hlp_nn : 0 ≤ GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s) := backlog_nonneg _ _
  rcases hlate with h1 | h2 | ⟨hsc1, h3⟩ | ⟨hcc1, h4⟩
  · right
    have hsm : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) :=
      mul_nonneg hsc_nn hsb_nn
    have hcm : 0 ≤ f.channelCoupling i j
        * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) := mul_nonneg hcc_nn hcb_nn
    linarith
  · by_cases hlt : d.released i j s < d.released i j t₀
        + GenerativeWorld.backlog (d.outage i j) (d.released i j t₀)
    · left
      unfold Draw.lost
      exact Or.inl (outage_active_or_ge (hd.outage_monotone i j) hrel hbt_o hlt)
    · right
      push Not at hlt
      have hsm : 0 ≤ f.stormCoupling i j
          * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) := mul_nonneg hsc_nn hsb_nn
      have hcm : 0 ≤ f.channelCoupling i j
          * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) := mul_nonneg hcc_nn hcb_nn
      linarith
  · right
    have hmono_m := add_mul_backlog_le (hd.mediumStorm_monotone i) hsc_nn hsc1 hlv hbt_m
    have hcm : 0 ≤ f.channelCoupling i j
        * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) := mul_nonneg hcc_nn hcb_nn
    have hrel_eq : d.released i j s = d.leaves i s
        + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s) := rfl
    linarith
  · right
    have hct_le : d.channelTime f i t₀ ≤ d.channelTime f i s := by
      unfold Draw.channelTime; linarith
    have hmono_c := add_mul_backlog_le hd.channelStorm_monotone hcc_nn hcc1 hct_le hbt_c
    have hsub_c : d.leaves i t₀
          + f.channelCoupling i j * GenerativeWorld.backlog d.channelStorm (d.channelTime f i t₀)
        ≤ d.leaves i s
          + f.channelCoupling i j
              * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) := by
      have hct0 : d.channelTime f i t₀
          = d.leaves i t₀ + d.split i m.sender * f.roundTrip i m.sender := rfl
      have hcts : d.channelTime f i s
          = d.leaves i s + d.split i m.sender * f.roundTrip i m.sender := rfl
      linarith
    have hsm : 0 ≤ f.stormCoupling i j
        * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) := mul_nonneg hsc_nn hsb_nn
    have hrel_eq : d.released i j s = d.leaves i s
        + GenerativeWorld.backlog (d.linkPaused i j) (d.leaves i s) := rfl
    linarith

/-- In `adaptiveCodedSolution`, no host other than `cfg.sender` ever emits a coded audio symbol
(every non-sender send has `.raw ∅`, zero peer-to-peer audio relaying). -/
theorem algo_nonSender_sends_empty [DecidableEq H] {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {n : ℕ} {h : H} (hh : h ≠ cfg.sender)
    {s : H × Msg H R ℝ × CodedSend}
    (hsend : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h) :
    s.2.2 = .raw ∅ := by
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hsend)
  rw [sendsAt_adaptive cfg p w la hat] at hsend
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hsend
  rcases List.mem_append.1 (mem_handlerCands_of_mem_sends hc) with h1 | h1
  · obtain ⟨a, ha, -⟩ := List.mem_map.1 h1
    rw [ite_eq_right hh] at ha
    exact absurd ha List.not_mem_nil
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h1
    rfl

end ExogenousCausalLower

end Unisono.Solutions.Adaptive
