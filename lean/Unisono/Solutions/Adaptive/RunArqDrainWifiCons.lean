/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWifiDet
public import Unisono.Solutions.Adaptive.RunDeliveryBound

/-!
# Wi-Fi / Hybrid / Asymmetric ARQ Conservation & Reverse-Kill Reductions

Deterministic conservation layer connecting `RunArqDrainWifiDet` and `RunArqDrainCons`
(`arq_backFwd_conservation`) to the probabilistic MGF engine in `RunArqDrainRun`:

* **Section 1 — Slot-indexed `ChosenMessage`s for older retransmissions (`retxOlderContent`,
  `SendRule.slotMessage`, `retxOlderWindow_firstAt`, `retxBlockWindow_unique_firstAt`):**
  selects the `l`-th retransmission (`l < p.arqBatchCap`) of any block `s < b` in a
  `3 * p.tick / 4`-wide sender-clock window, pairwise disjoint from `handoverRule`,
  `retxBlockRule b`, `gridFbRule`, and across all `(q, l)`.
* **Section 2 — Weight-1 and weight-2 reverse-kill decompositions (`X_rev3`, `GoodRevStorm`,
  `GoodRevPkt`, `rev_kill_cases_w1`):** maps every earlier feedback arrival `n ∈ B_rev` in
  `(read(m_z) - 3*tick/4, read(m_z)]` into weight-1 episode activity (`hp0`, `X_rev3`, `hpj`)
  or `T_rev_pos` (`[z_lo - 3, z_hi)`) under `GoodRevStorm ∧ GoodRevPkt`.
* **Section 3 — Exact parity-overtake identity & `U_init` deterministic cap:** proves
  `nextGrid (s - r) = nextGrid s - 1`, unique parity block per tick, and decomposes `|U|` into
  `U_init`, `U_normal_ep`, `U_po_ep`, `U_dev`, and exact per-tick `∑_q I_q + max_q I_q`.
* **Section 4 — Master conservation inequalities (`wifi_arq_conservation_w1` and
  `wifi_arq_conservation_w2`):** produces the exact real-valued busy-period conservation bounds
  for both `0 ≤ k_busy < K_max` (weight-1 reverse episodes) and `k_busy ≥ K_max` (weight-2
  reverse episodes without `GoodRevStorm`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Slot-Indexed `ChosenMessage`s & Older Retransmission Rules -/

section SlotChosenMessage

variable {H : Type} {R : ℕ}

/-- Content predicate matching any `.audioRetx` systematic symbol of a block `s < b`. -/
def retxOlderContent (p : ProtocolParams ℝ) (bs b : ℕ) : Set (Msg H R ℝ × CodedSend) :=
  {x | ∃ s < b, x ∈ retxBlockContent (H := H) (R := R) p bs s}

theorem measurableSet_retxOlderContent [MeasurableSpace H] {R : ℕ} (p : ProtocolParams ℝ)
    (bs b : ℕ) :
    MeasurableSet (retxOlderContent (H := H) (R := R) p bs b) := by
  have heq : retxOlderContent (H := H) (R := R) p bs b
      = ⋃ s : Fin b, retxBlockContent (H := H) (R := R) p bs s.1 := by
    ext x; simp only [retxOlderContent, Set.mem_ofPred_eq, Set.mem_iUnion, Fin.exists_iff]
    exact exists_congr fun _ => exists_prop.symm
  rw [heq]
  exact MeasurableSet.iUnion fun s => measurableSet_retxBlockContent p bs s.1

theorem disjoint_freshOwn_retxOlder (p : ProtocolParams ℝ) (bs s b : ℕ) :
    Disjoint (freshOwnContent (H := H) (R := R) p bs s)
      (retxOlderContent (H := H) (R := R) p bs b) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨s', -, hx₂'⟩ := hx₂
  exact Set.disjoint_left.1 (disjoint_freshOwn_retxBlock p bs s s') hx₁ hx₂'

theorem disjoint_retxBlock_retxOlder (p : ProtocolParams ℝ) (bs b : ℕ) :
    Disjoint (retxBlockContent (H := H) (R := R) p bs b)
      (retxOlderContent (H := H) (R := R) p bs b) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨s', hs', hx₂'⟩ := hx₂
  exact Set.disjoint_left.1 (disjoint_retxBlockContent (ne_of_gt hs')) hx₁ hx₂'

theorem disjoint_feedback_retxOlder (p : ProtocolParams ℝ) (bs b : ℕ) :
    Disjoint (feedbackContent (H := H) (R := R))
      (retxOlderContent (H := H) (R := R) p bs b) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨_, _, _, h1⟩ := hx₁
  obtain ⟨_, -, ⟨_, _, _, _, h2⟩, -⟩ := hx₂
  exact absurd (h1.symm.trans h2) nofun

/-- `SendRule` selecting an `.audioRetx` systematic symbol of any block `s < b` in
`[tStart d, tStop d)`. -/
def retxOlderRule (p : ProtocolParams ℝ) (bs : ℕ) (i j : H) (b : ℕ)
    (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := i
  dest := j
  content := retxOlderContent p bs b
  start := tStart
  stop := tStop

theorem retxOlderRule_decided [MeasurableSpace H] {R : ℕ} (p : ProtocolParams ℝ) (bs : ℕ) (i j : H)
    (b : ℕ) {tStart tStop : Draw H R → ℝ}
    (h1 : Measurable tStart) (h2 : Measurable tStop)
    (hm1 : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hm2 : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (retxOlderRule (H := H) (R := R) p bs i j b tStart tStop).Decided :=
  ⟨measurableSet_retxOlderContent p bs b, h1, h2, hm1, hm2⟩

section SlotRule

variable {Msg : Type} [DecidableEq H]

/-- Draws for which position `t = (n, l)` satisfies rule `x` specifically at emission slot `slot`.
-/
def SendRule.slotHit (x : SendRule H R Msg) (slot : ℕ) (τ : CodedSolution H R Msg) (m : Told H R)
    (f : Member m) (la : ℕ+) (t : ℕ ×ₗ ℕ) : Set (Draw H R) :=
  if (ofLex t).2 = slot then x.hit τ m f la t else ∅

/-- Draws for which position `t` is the first hit of rule `x` at emission slot `slot`. -/
def SendRule.slotFirstAt (x : SendRule H R Msg) (slot : ℕ) (τ : CodedSolution H R Msg)
    (m : Told H R) (f : Member m) (la : ℕ+) (t : ℕ ×ₗ ℕ) : Set (Draw H R) :=
  x.slotHit slot τ m f la t ∩ ⋂ t' : {t' // t' < t}, (x.slotHit slot τ m f la t'.1)ᶜ

open Classical in
/-- Packet number chosen by rule `x` at emission slot `slot` (`0` when no message hits). -/
def SendRule.slotNumber (x : SendRule H R Msg) (slot : ℕ) (τ : CodedSolution H R Msg)
    (m : Told H R) (f : Member m) (la : ℕ+) (d : Draw H R) : ℕ :=
  if h : ∃ t, d ∈ x.slotFirstAt slot τ m f la t then
    sentBefore τ m f la h.choose d (x.host, x.dest)
  else 0

theorem SendRule.slotNumber_eq {x : SendRule H R Msg} {slot : ℕ} {τ : CodedSolution H R Msg}
    {m : Told H R} {f : Member m} {la : ℕ+} {d : Draw H R} {t : ℕ ×ₗ ℕ}
    (ht : d ∈ x.slotFirstAt slot τ m f la t) :
    x.slotNumber slot τ m f la d = sentBefore τ m f la t d (x.host, x.dest) := by
  have h : ∃ t, d ∈ x.slotFirstAt slot τ m f la t := ⟨t, ht⟩
  have hu : h.choose = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact Set.mem_iInter.1 ht.2 ⟨_, h1⟩ h.choose_spec.1
    · exact Set.mem_iInter.1 h.choose_spec.2 ⟨_, h1⟩ ht.1
  unfold SendRule.slotNumber
  rw [dite_eq_left h, hu]

variable [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg]

theorem SendRule.knownAt_slotHit {τ : CodedSolution H R Msg} {m : Told H R} {f : Member m}
    {la : ℕ+} (hτ : CodedMeasurableSolution τ) {x : SendRule H R Msg} (hx : x.Decided)
    (slot : ℕ) (t : ℕ ×ₗ ℕ) :
    KnownAt (sentBefore τ m f la t) (x.slotHit slot τ m f la t) := by
  unfold SendRule.slotHit
  split_ifs
  · exact x.knownAt_hit hτ hx t
  · exact KnownAt.of_mem_iff (knownAt_sentBefore τ m f la t) MeasurableSet.empty
      (fun _ _ _ => Iff.rfl)

/-- The `ChosenMessage` selecting the first message matching `x` at emission slot `slot`. -/
def SendRule.slotMessage {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (m : Told H R) (f : Member m) (la : ℕ+) (x : SendRule H R Msg) (hx : x.Decided)
    (slot : ℕ) : ChosenMessage (sentBefore τ m f la) where
  link := (x.host, x.dest)
  isAt t := x.slotFirstAt slot τ m f la t
  known t := by
    have : Countable {t' : ℕ ×ₗ ℕ // t' < t} :=
      inferInstanceAs (Countable {t' : ℕ × ℕ // toLex t' < t})
    refine KnownAt.inter (knownAt_sentBefore τ m f la t) (x.knownAt_slotHit hτ hx slot t)
      (KnownAt.iInter (knownAt_sentBefore τ m f la t) fun t' =>
        KnownAt.compl (knownAt_sentBefore τ m f la t) ?_)
    exact KnownAt.mono (fun d => sentBefore_mono d t'.2.le) (knownAt_sentBefore τ m f la _)
      (knownAt_sentBefore τ m f la t) (x.knownAt_slotHit hτ hx slot t'.1)
  unique t t' hne := by
    refine Set.disjoint_left.2 fun d hd hd' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.mem_iInter.1 hd'.2 ⟨t, h⟩ hd.1
    · exact Set.mem_iInter.1 hd.2 ⟨t', h⟩ hd'.1
  next t t' htt d hd := by
    have hhit : d ∈ x.hit τ m f la t := by
      have h1 := hd.1; unfold SendRule.slotHit at h1
      split_ifs at h1 with hs
      · exact h1
      · exact absurd h1 (Set.notMem_empty d)
    obtain ⟨⟨s, ⟨hs₁, -⟩, hs⟩, -⟩ := hhit
    have hnext : toLex ((ofLex t).1, (ofLex t).2 + 1) ≤ t' := by
      rw [Prod.Lex.le_iff]
      rcases (Prod.Lex.lt_iff).1 htt with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
    refine lt_of_lt_of_le ?_ (sentBefore_mono d hnext (x.host, x.dest))
    simp only [sentBefore, ofLex_toLex]
    rw [countTo_succ hs hs₁]
    omega

theorem SendRule.slotMessage_isAt_subset_hit {τ : CodedSolution H R Msg} {m : Told H R}
    {f : Member m} {la : ℕ+} (hτ : CodedMeasurableSolution τ) {x : SendRule H R Msg}
    (hx : x.Decided) (slot : ℕ) (t : ℕ ×ₗ ℕ) :
    (x.slotMessage hτ m f la hx slot).isAt t ⊆ x.hit τ m f la t := fun d hd => by
  have h1 := hd.1; unfold SendRule.slotHit at h1
  split_ifs at h1 with hs
  · exact h1
  · exact absurd h1 (Set.notMem_empty d)

theorem SendRule.disjoint_slotMessage_slot {τ : CodedSolution H R Msg} {m : Told H R}
    {f : Member m} {la : ℕ+} (hτ : CodedMeasurableSolution τ) {x y : SendRule H R Msg}
    (hx : x.Decided) (hy : y.Decided) {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) (t : ℕ ×ₗ ℕ) :
    Disjoint ((x.slotMessage hτ m f la hx s₁).isAt t)
      ((y.slotMessage hτ m f la hy s₂).isAt t) := by
  refine Set.disjoint_left.2 fun d hd₁ hd₂ => ?_
  have h1 := hd₁.1; have h2 := hd₂.1
  unfold SendRule.slotHit at h1 h2
  by_cases hs1 : (ofLex t).2 = s₁
  · have hs2 : (ofLex t).2 ≠ s₂ := fun h => hne (hs1.symm.trans h)
    rw [ite_eq_right hs2] at h2; exact h2
  · rw [ite_eq_right hs1] at h1; exact h1

omit [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg] in
theorem SendRule.disjoint_hit {τ : CodedSolution H R Msg} {m : Told H R} {f : Member m}
    {la : ℕ+} {x y : SendRule H R Msg}
    (h : x.host ≠ y.host ∨ x.dest ≠ y.dest ∨ Disjoint x.content y.content
      ∨ x.host = y.host ∧ ((∀ d, x.stop d ≤ y.start d) ∨ ∀ d, y.stop d ≤ x.start d))
    (t : ℕ ×ₗ ℕ) :
    Disjoint (x.hit τ m f la t) (y.hit τ m f la t) := by
  refine Set.disjoint_left.2 fun d hd hd' => ?_
  obtain ⟨⟨s, ⟨hs₁, hs₂⟩, hs⟩, hr₁, hr₂⟩ := hd
  obtain ⟨⟨s', ⟨hs₁', hs₂'⟩, hs'⟩, hr₁', hr₂'⟩ := hd'
  have hne : emitted τ m f la (ofLex t).1 x.host d ≠ [] := fun h0 => by simp [h0] at hs
  have hne' : emitted τ m f la (ofLex t).1 y.host d ≠ [] := fun h0 => by simp [h0] at hs'
  have hhost := (emitted_step τ m f la (ofLex t).1 d).2 _ _ hne hne'
  rw [hhost, hs'] at hs
  obtain rfl := Option.some.inj hs
  rcases h with h | h | h | ⟨-, h | h⟩
  · exact h hhost
  · exact h (hs₁.symm.trans hs₁')
  · exact Set.disjoint_left.1 h hs₂ hs₂'
  · rw [← hhost] at hr₁'; linarith [h d]
  · rw [← hhost] at hr₂'; linarith [h d]

theorem SendRule.disjoint_slotMessage_message {τ : CodedSolution H R Msg} {m : Told H R}
    {f : Member m} {la : ℕ+} (hτ : CodedMeasurableSolution τ) {x y : SendRule H R Msg}
    (hx : x.Decided) (hy : y.Decided) (slot : ℕ)
    (h : x.host ≠ y.host ∨ x.dest ≠ y.dest ∨ Disjoint x.content y.content
      ∨ x.host = y.host ∧ ((∀ d, x.stop d ≤ y.start d) ∨ ∀ d, y.stop d ≤ x.start d))
    (t : ℕ ×ₗ ℕ) :
    Disjoint ((x.slotMessage hτ m f la hx slot).isAt t) ((y.message hτ m f la hy).isAt t) :=
  (SendRule.disjoint_hit h t).mono
    (x.slotMessage_isAt_subset_hit hτ hx slot t) Set.inter_subset_left

theorem SendRule.disjoint_slotMessage_slotMessage {τ : CodedSolution H R Msg} {m : Told H R}
    {f : Member m} {la : ℕ+} (hτ : CodedMeasurableSolution τ) {x y : SendRule H R Msg}
    (hx : x.Decided) (hy : y.Decided) (s₁ s₂ : ℕ)
    (h : s₁ ≠ s₂ ∨ x.host ≠ y.host ∨ x.dest ≠ y.dest ∨ Disjoint x.content y.content
      ∨ x.host = y.host ∧ ((∀ d, x.stop d ≤ y.start d) ∨ ∀ d, y.stop d ≤ x.start d))
    (t : ℕ ×ₗ ℕ) :
    Disjoint ((x.slotMessage hτ m f la hx s₁).isAt t)
      ((y.slotMessage hτ m f la hy s₂).isAt t) := by
  rcases h with hne | hrest
  · exact SendRule.disjoint_slotMessage_slot hτ hx hy hne t
  · exact (SendRule.disjoint_hit hrest t).mono (x.slotMessage_isAt_subset_hit hτ hx s₁ t)
      (y.slotMessage_isAt_subset_hit hτ hy s₂ t)

end SlotRule

section RetxWindowSpacing

variable [DecidableEq H]

private theorem log_mem_of_gate_sends (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hwin : 0 ≤ cfg.rateBound) (now : ℝ) (j : H)
    (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ)))
    (c : H × Msg H R ℝ × Option (ℕ × ℕ))
    (hnot : c ∉ acc.2) (hmem : c ∈ (cands.foldl
      (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) acc).2)
    (hc1 : c.1 = j) (hcl : c.2.1.lane = .audioRetx) :
    ∃ y ∈ (cands.foldl (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now)
      acc).1 .audioRetx j, y.1 = now := by
  have hkeep : ∀ (l : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (a : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ)))
      (y : ℝ × ℕ), y ∈ a.1 .audioRetx j → now - y.1 ≤ cfg.rateBound →
      y ∈ (l.foldl (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) a).1
        .audioRetx j := by
    intro l
    induction l with
    | nil => intro a y hy _; exact hy
    | cons x xs ih =>
      intro a y hy hny; rw [List.foldl_cons]; refine ih _ y ?_ hny
      unfold gateStep; dsimp only; split_ifs
      · dsimp only
        by_cases hL : x.2.1.lane = .audioRetx
        · by_cases hJ : x.1 = j
          · rw [hL, hJ, Function.update_self, Function.update_self]
            exact List.mem_append_left _ (List.mem_filter.2 ⟨hy, decide_eq_true hny⟩)
          · rw [hL, Function.update_self, Function.update_of_ne (Ne.symm hJ)]; exact hy
        · rw [Function.update_of_ne (Ne.symm hL)]; exact hy
      · dsimp only
        by_cases hL : x.2.1.lane = .audioRetx
        · by_cases hJ : x.1 = j
          · rw [hL, hJ, Function.update_self, Function.update_self]
            exact List.mem_filter.2 ⟨hy, decide_eq_true hny⟩
          · rw [hL, Function.update_self, Function.update_of_ne (Ne.symm hJ)]; exact hy
        · rw [Function.update_of_ne (Ne.symm hL)]; exact hy
  induction cands generalizing acc with
  | nil => exact absurd hmem hnot
  | cons x xs ih =>
    rw [List.foldl_cons] at hmem ⊢
    set acc' := gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now acc x
    by_cases hcx : c ∈ acc'.2
    · have hx_eq : c = x := by
        dsimp only [acc', gateStep] at hcx
        split_ifs at hcx
        · rcases List.mem_append.1 hcx with h1 | h1
          · exact absurd h1 hnot
          · exact List.mem_singleton.1 h1
        · exact absurd hcx hnot
      subst hx_eq
      have hadded : (now, sendCost cfg c.2.2) ∈ acc'.1 .audioRetx j := by
        dsimp only [acc', gateStep] at hcx ⊢
        split_ifs at hcx ⊢
        · dsimp only; rw [hcl, hc1, Function.update_self, Function.update_self]
          exact List.mem_append_right _ List.mem_cons_self
        · exact absurd hcx hnot
      exact ⟨(now, sendCost cfg c.2.2), hkeep xs acc' _ hadded (by linarith), rfl⟩
    · exact ih acc' hcx hmem

private theorem audioRetx_log_persists (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (j : H) (y : ℝ × ℕ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (hy : y ∈ (hostAt cfg p w la n₁ cfg.sender).log .audioRetx j)
    (hwin : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂) - y.1
      ≤ cfg.rateBound) :
    y ∈ (hostAt cfg p w la n₂ cfg.sender).log .audioRetx j := by
  induction n₂, hle using Nat.le_induction with
  | base => exact hy
  | succ m hm ih =>
    have hmono : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)
        ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m + 1)) :=
      (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono _ w la (Nat.le_succ m))
    have ihm := ih (by linarith)
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la m
    have hviews : ((adaptiveCodedSolution cfg p).states w la (m + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la m).views h
          (((adaptiveCodedSolution cfg p).states w la m).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la m), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      set st := hostAt cfg p w la m cfg.sender
      set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)
      have hlog_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st ⟨now, toObs obs⟩).1.log
          = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st
              ⟨now, toObs obs⟩)).foldl
            (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) (st.log, [])).1 := by
        rw [show (stepHost Nat.floor Int.floor cfg p cfg.sender st ⟨now, toObs obs⟩).1.log
          = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st
              ⟨now, toObs obs⟩)).foldl
            (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now)
            ((handlerOutcome cfg p cfg.sender st ⟨now, toObs obs⟩).state.log, [])).1 from by
              cases obs <;> rfl]
        rw [handlerOutcome_log]
      rw [hlog_eq]
      have hkeep : ∀ (l : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
          (a : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))),
          y ∈ a.1 .audioRetx j →
          y ∈ (l.foldl (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now) a).1
            .audioRetx j := by
        intro l; induction l with
        | nil => intro a h0; exact h0
        | cons x xs ihs =>
          intro a h0; rw [List.foldl_cons]; refine ihs _ ?_
          unfold gateStep; dsimp only; split_ifs
          · dsimp only
            by_cases hL : x.2.1.lane = .audioRetx
            · by_cases hJ : x.1 = j
              · rw [hL, hJ, Function.update_self, Function.update_self]
                exact List.mem_append_left _ (List.mem_filter.2 ⟨h0, decide_eq_true (by linarith)⟩)
              · rw [hL, Function.update_self, Function.update_of_ne (Ne.symm hJ)]; exact h0
            · rw [Function.update_of_ne (Ne.symm hL)]; exact h0
          · dsimp only
            by_cases hL : x.2.1.lane = .audioRetx
            · by_cases hJ : x.1 = j
              · rw [hL, hJ, Function.update_self, Function.update_self]
                exact List.mem_filter.2 ⟨h0, decide_eq_true (by linarith)⟩
              · rw [hL, Function.update_self, Function.update_of_ne (Ne.symm hJ)]; exact h0
            · rw [Function.update_of_ne (Ne.symm hL)]; exact h0
      exact hkeep _ _ ihm
    · have hnot : ¬ ∃ o, HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender o := by
        rintro ⟨o, ho⟩
        have hlen := congrArg List.length ho
        rw [hviews, Function.update_of_ne (Ne.symm hh), List.length_append,
          List.length_singleton] at hlen
        omega
      rwa [hostAt_succ_of_not cfg p w la m cfg.sender hnot]

/-- **Strict pacing separation of `.audioRetx` sends (`retx_send_imp_paced_spacing`):**
any two distinct steps `n₁ < n₂` at which `cfg.sender` emits an `.audioRetx` message to `j`
satisfy `read(n₁) + 3 * p.tick / 4 ≤ read(n₂)`. -/
theorem retx_send_imp_paced_spacing (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound) (w : World H R) (la : ℕ+)
    (hs : w.sender = cfg.sender)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    {j : H} {n₁ n₂ s₁ s₂ : ℕ} {msg₁ msg₂ : Msg H R ℝ} (hlt : n₁ < n₂)
    (h1 : (j, msg₁, codedSendOf p.fecK cfg.capBlock
        (some (s₁ / (p.fecK : ℕ), s₁ % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n₁ cfg.sender)
    (hl1 : msg₁.lane = .audioRetx)
    (h2 : (j, msg₂, codedSendOf p.fecK cfg.capBlock
        (some (s₂ / (p.fecK : ℕ), s₂ % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n₂ cfg.sender)
    (hl2 : msg₂.lane = .audioRetx) :
    (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁) + 3 * p.tick / 4
      ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂) := by
  have hwin : 0 ≤ cfg.rateBound := by linarith
  -- At step `n₁`, sending `msg₁` inserts an entry with timestamp `now₁` into `log .audioRetx j`.
  obtain ⟨obs₁, hat₁⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem h1)
  have h1' := h1
  rw [sendsAt_adaptive cfg p w la hat₁] at h1'
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := List.mem_map.1 h1'
  set st₁ := hostAt cfg p w la n₁ cfg.sender
  set now₁ := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁)
  have hlog₁ : ∃ y ∈ (hostAt cfg p w la (n₁ + 1) cfg.sender).log .audioRetx j, y.1 = now₁ := by
    rw [hostAt_succ cfg p w la hat₁]
    have hlog_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st₁ ⟨now₁, toObs obs₁⟩).1.log
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st₁
            ⟨now₁, toObs obs₁⟩)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now₁) (st₁.log, [])).1 := by
      rw [show (stepHost Nat.floor Int.floor cfg p cfg.sender st₁ ⟨now₁, toObs obs₁⟩).1.log
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st₁
            ⟨now₁, toObs obs₁⟩)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now₁)
          ((handlerOutcome cfg p cfg.sender st₁ ⟨now₁, toObs obs₁⟩).state.log, [])).1 from by
            cases obs₁ <;> rfl]
      rw [handlerOutcome_log]
    have hsnd_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st₁ ⟨now₁, toObs obs₁⟩).2.sends
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st₁
            ⟨now₁, toObs obs₁⟩)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now₁) (st₁.log, [])).2 := by
      rw [show (stepHost Nat.floor Int.floor cfg p cfg.sender st₁ ⟨now₁, toObs obs₁⟩).2.sends
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st₁
            ⟨now₁, toObs obs₁⟩)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound now₁)
          ((handlerOutcome cfg p cfg.sender st₁ ⟨now₁, toObs obs₁⟩).state.log, [])).2 from by
            cases obs₁ <;> rfl]
      rw [handlerOutcome_log]
    rw [hlog_eq]
    rw [hsnd_eq] at hc₁_mem
    exact log_mem_of_gate_sends cfg p hwin now₁ j _ (st₁.log, []) c₁ List.not_mem_nil hc₁_mem
      (congrArg Prod.fst hc₁_eq) (by rw [congrArg (fun z => z.2.1) hc₁_eq]; exact hl1)
  obtain ⟨y, hy₁, hy_t⟩ := hlog₁
  -- At step `n₂`, sending `msg₂` occurs on a `.received j (.feedback ...)` step with `arqPaced`.
  obtain ⟨⟨ep₂, miss₂, stats₂, cs₂, br₂, stp₂, hat₂, -⟩, -, -⟩ :=
    retx_send_imp_feedback cfg p w la hs hpass h2 hl2
  set now₂ := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂)
  have hpaced₂ : arqPaced p (hostAt cfg p w la n₂ cfg.sender) j now₂ = true := by
    by_contra hnp
    have hfalse : arqPaced p (hostAt cfg p w la n₂ cfg.sender) j now₂ = false :=
      Bool.eq_false_iff.2 hnp
    have h2' := h2
    rw [sendsAt_adaptive cfg p w la hat₂] at h2'
    obtain ⟨c₂, hc₂_mem, -⟩ := List.mem_map.1 h2'
    have hcand := mem_handlerCands_of_mem_sends hc₂_mem
    set st₂ := hostAt cfg p w la n₂ cfg.sender
    set st0 := if st₂.ticking then st₂ else { st₂ with epochStart := now₂ }
    set st1 : HostState H R ℝ :=
      { st0 with held := addHeld p.cacheCap st0.held (br₂.sort (· ≤ ·)) }
    have hp1 : arqPaced p st1 j now₂ = false := by
      dsimp only [st1, st0]; split_ifs <;> exact hfalse
    have haud_nil : (handlerOutcome cfg p cfg.sender st₂
        ⟨now₂, toObs (.received j (.feedback ep₂ miss₂ stats₂, cs₂) br₂ stp₂)⟩).audio = [] := by
      unfold handlerOutcome stepReceived; dsimp only [toObs]
      rw [ite_eq_left rfl, receiveFeedback_audio cfg p j st1 now₂ ep₂ miss₂ stats₂, hp1]
      simp
    have hctrl_nil : (handlerOutcome cfg p cfg.sender st₂
        ⟨now₂, toObs (.received j (.feedback ep₂ miss₂ stats₂, cs₂) br₂ stp₂)⟩).ctrl = [] := by
      unfold handlerOutcome stepReceived; dsimp only [toObs]; rw [ite_eq_left rfl]
    unfold handlerCands at hcand
    rw [ite_eq_left rfl, haud_nil, hctrl_nil] at hcand
    exact absurd hcand List.not_mem_nil
  by_cases hfar : cfg.rateBound < now₂ - now₁
  · linarith
  · have hy₂ := audioRetx_log_persists cfg p w la j y (Nat.succ_le_of_lt hlt) hy₁ (by linarith)
    have hok := of_decide_eq_true (List.all_eq_true.1 hpaced₂ y hy₂)
    linarith

/-- At any `.received j (.feedback ...)` step on `cfg.sender`, the total number of emitted messages
is at most `p.arqBatchCap`. -/
theorem feedback_sendsAt_length_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {j : H} {n ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
      (.received j (.feedback ep miss stats, cs) br stp)) :
    (sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender).length ≤ p.arqBatchCap := by
  rw [sendsAt_adaptive cfg p w la hat, List.length_map]
  set st := hostAt cfg p w la n cfg.sender
  set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  set e : HostEvent H R ℝ := ⟨now, toObs (.received j (.feedback ep miss stats, cs) br stp)⟩
  have hsub : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).2.sends.Sublist
      (handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)) := by
    have heq : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).2.sends
        = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)).foldl
          (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          ((handlerOutcome cfg p cfg.sender st e).state.log, [])).2 := rfl
    rw [heq]
    have haux : ∀ (cands : List (H × Msg H R ℝ × Option (ℕ × ℕ)))
        (acc : (Lane → H → List (ℝ × ℕ)) × List (H × Msg H R ℝ × Option (ℕ × ℕ))),
        (cands.foldl (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
          acc).2.Sublist (acc.2 ++ cands) := by
      intro cands; induction cands with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; rw [List.foldl_cons]
        have h1 := ih (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading acc x)
        rcases gateStep_snd (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading acc x
          with h2 | h2
        · rwa [h2, List.append_assoc] at h1
        · rw [h2] at h1
          exact h1.trans (List.Sublist.append_left (List.sublist_cons_self x xs) acc.2)
    simpa only [List.nil_append] using haux
      (handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e))
      ((handlerOutcome cfg p cfg.sender st e).state.log, [])
  refine hsub.length_le.trans ?_
  have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
    dsimp only [e, toObs, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
  unfold handlerCands
  rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil, List.length_map]
  set st0 := if st.ticking then st else { st with epochStart := now }
  set st1 : HostState H R ℝ :=
    { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
  have haud : (handlerOutcome cfg p cfg.sender st e).audio
      = if arqPaced p st1 j now then
          ((retransmissionQueue st1 j miss).foldl
            (retransmissionStep cfg p st1 j now) ([], st1.lastRetx j)).1
        else [] := by
    dsimp only [e, toObs, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
    exact receiveFeedback_audio cfg p j st1 now ep miss stats
  rw [haud]; split_ifs
  · have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        acc.1.length ≤ p.arqBatchCap →
        (q.foldl (retransmissionStep cfg p st1 j now) acc).1.length ≤ p.arqBatchCap := by
      intro q; induction q with
      | nil => intro acc h; exact h
      | cons u qs ih =>
        intro acc h; rw [List.foldl_cons]; refine ih _ ?_
        unfold retransmissionStep; split_ifs with hc
        · cases st1.cache.find? _ with
          | none => exact h
          | some _ => simp only [List.length_append, List.length_singleton]; omega
        · exact h
    exact haux _ _ (Nat.zero_le _)
  · exact Nat.zero_le _

/-- **Unique first-hit for `retxOlderRule.slotMessage` (`retxOlderWindow_firstAt`):**
inside any sender-clock window `[tStart d, tStop d)` of width `≤ 3 * p.tick / 4`, if step `n` emits
an `.audioRetx` systematic symbol of `s < b` to `j` at slot `l`, then `l < p.arqBatchCap`,
`toLex (n, l)` is the unique `slotFirstAt` of `retxOlderRule`, and its `slotNumber` equals
`numberAt m.sender j n l`. -/
theorem retxOlderWindow_firstAt [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ (ToldConfig.ofTold m).rateBound)
    {j : H} {b s n l : ℕ} {msg : Msg H R ℝ} {tStart tStop : Draw H R → ℝ}
    (hm1 : Measurable tStart) (hm2 : Measurable tStop)
    (hi1 : ∀ c d', tStart (maskDraw c d') = tStart d')
    (hi2 : ∀ c d', tStop (maskDraw c d') = tStop d')
    (hwidth : tStop d - tStart d ≤ 3 * p.tick / 4)
    (hs_lt : s < b)
    (hget : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))))
    (hlane : msg.lane = .audioRetx)
    (hr_lo : tStart d ≤ (w.clock m.sender).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
    (hr_hi : (w.clock m.sender).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n) < tStop d) :
    let cfg := ToldConfig.ofTold m
    let r := retxOlderRule p cfg.capBlock m.sender j b tStart tStop
    l < p.arqBatchCap
      ∧ d ∈ r.slotFirstAt l (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ r.slotNumber l (adaptiveCodedSolution cfg p) m f la d
        = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  intro cfg r
  have hσ := adaptiveCodedSolution_codedMeasurable cfg p
  have hx := retxOlderRule_decided p cfg.capBlock m.sender j b hm1 hm2 hi1 hi2
  have hmem := List.mem_of_getElem? hget
  obtain ⟨⟨ep, miss, stats, cs, br, stp, hat, -⟩, -, hcont_s⟩ :=
    retx_send_imp_feedback cfg p w la hR.sender hR.passes hmem hlane
  have hl_lt : l < p.arqBatchCap := by
    have hlt_len : l < (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender).length :=
      (List.getElem?_eq_some_iff.1 hget).1
    exact lt_of_lt_of_le hlt_len (feedback_sendsAt_length_le cfg p w la hat)
  set t₀ : Time := d.timeOf f m.sender (tStart d)
  set t₁ : Time := d.timeOf f m.sender (tStop d)
  have h0 : r.start d = (w.clock m.sender).read t₀ := by
    change tStart d = (w.clock m.sender).read t₀
    rw [hR.clock, hR.regular.reading_timeOf]
  have h1 : r.stop d = (w.clock m.sender).read t₁ := by
    change tStop d = (w.clock m.sender).read t₁
    rw [hR.clock, hR.regular.reading_timeOf]
  have hhit_iff := r.mem_hit_iff hR.states h0 h1
  have hsent_nl : SentIn (adaptiveCodedSolution cfg p) w la m.sender j
      (retxOlderContent p cfg.capBlock b) t₀ t₁ n l := by
    refine ⟨⟨_, hget, rfl, ⟨s, hs_lt, hcont_s⟩⟩, ?_, ?_⟩
    · refine ((w.clock m.sender).strictMono.le_iff_le).1 ?_; rw [← h0]; exact hr_lo
    · refine ((w.clock m.sender).strictMono.lt_iff_lt).1 ?_; rw [← h1]; exact hr_hi
  have hhit_nl : d ∈ r.slotHit l (adaptiveCodedSolution cfg p) m f la (toLex (n, l)) := by
    unfold SendRule.slotHit; simp only [ofLex_toLex, ↓reduceIte]
    exact (hhit_iff n l).2 hsent_nl
  have hfat : d ∈ r.slotFirstAt l (adaptiveCodedSolution cfg p) m f la (toLex (n, l)) := by
    refine ⟨hhit_nl, Set.mem_iInter.2 fun ⟨t', ht'⟩ hhit' => ?_⟩
    unfold SendRule.slotHit at hhit'
    split_ifs at hhit' with hslot'
    · have hsent' := (hhit_iff (ofLex t').1 (ofLex t').2).1 hhit'
      have hn'_lt : (ofLex t').1 < n := by
        dsimp only at hslot'
        rcases (Prod.Lex.lt_iff).1 ht' with hlt_n | ⟨-, hlt_l⟩
        · exact hlt_n
        · simp only [ofLex_toLex] at hlt_l; omega
      obtain ⟨⟨⟨dst', msg', cs'⟩, hget', hdst', ⟨s', -, ⟨⟨_, _, _, _, hmsg'⟩, hcs'⟩⟩⟩, ht0', ht1'⟩
        := hsent'
      dsimp only at hdst' hmsg' hcs'
      subst hdst'; subst hcs'
      have hlane' : msg'.lane = .audioRetx := by rw [hmsg']; rfl
      have hsp := retx_send_imp_paced_spacing cfg p htick hpace_win w la hR.sender hR.passes
        hn'_lt (List.mem_of_getElem? hget') hlane' hmem hlane
      have hr0' : tStart d ≤ (w.clock cfg.sender).read
          ((adaptiveCodedSolution cfg p).eventTime w la (ofLex t').1) := by
        have := (w.clock m.sender).strictMono.monotone ht0'
        rw [← h0] at this; exact this
      have hr_hi' : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          < tStop d := hr_hi
      linarith
    · exact absurd hhit' (Set.notMem_empty d)
  exact ⟨hl_lt, hfat,
    (SendRule.slotNumber_eq hfat).trans (sentBefore_eq_numberAt hR.states n l m.sender j)⟩

/-- **Unique first-hit for `retxBlockRule b` in a `p.retxCooldown`-wide sender-clock window
(`retxBlockWindow_unique_firstAt`):** under `hcap_big`, at most one step `n` in `[tStart d,
tStop d)` (width `≤ p.retxCooldown`) can retransmit block `b`, so `retxWindowRule_firstAt`
returns `n₀ = n`. -/
theorem retxBlockWindow_unique_firstAt [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ (ToldConfig.ofTold m).rateBound)
    (hmsg : (Nat.floor ((ToldConfig.ofTold m).rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap
      ≤ p.retxMsgs)
    (hfr : (Nat.floor ((ToldConfig.ofTold m).rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap
      * (ToldConfig.ofTold m).capBlock ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    {j : H} {b n : ℕ} {msg : Msg H R ℝ} {tStart tStop : Draw H R → ℝ}
    (hm1 : Measurable tStart) (hm2 : Measurable tStop)
    (hi1 : ∀ c d', tStart (maskDraw c d') = tStart d')
    (hi2 : ∀ c d', tStop (maskDraw c d') = tStop d')
    (hwidth : tStop d - tStart d ≤ p.retxCooldown)
    (hsend : (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
        (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)
    (hlane : msg.lane = .audioRetx)
    (hr_lo : tStart d ≤ (w.clock m.sender).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
    (hr_hi : (w.clock m.sender).read
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n) < tStop d) :
    let cfg := ToldConfig.ofTold m
    let r := retxBlockRule p cfg.capBlock m.sender j b tStart tStop
    ∃ l, (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]?
        = some (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∧ d ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ r.number (adaptiveCodedSolution cfg p) m f la d
        = numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l := by
  intro cfg r
  obtain ⟨n₀, hn₀_le, l₀, msg₀, hget₀, hlane₀, hr0_lo, hr0_hi, hfat₀, hnum₀⟩ :=
    retxWindowRule_firstAt hR hm1 hm2 hi1 hi2 hsend hlane hr_lo hr_hi
  have hn_eq : n₀ = n := by
    by_contra hne
    have hlt : n₀ < n := lt_of_le_of_ne hn₀_le hne
    obtain ⟨⟨ep₀, miss₀, stats₀, cs₀, br₀, stp₀, hat₀, -⟩, -, -⟩ :=
      retx_send_imp_feedback cfg p w la hR.sender hR.passes (List.mem_of_getElem? hget₀) hlane₀
    obtain ⟨⟨ep, miss, stats, cs, br, stp, hat, -⟩, -, -⟩ :=
      retx_send_imp_feedback cfg p w la hR.sender hR.passes hsend hlane
    have hcd_n : onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true := by
      -- Extract `a₀` from `audio` at step `n₀`, then apply `onRetxCooldown_preserved_of_paced`!
      have h0_mem : (j, msg₀, codedSendOf p.fecK cfg.capBlock
          (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n₀ cfg.sender :=
        List.mem_of_getElem? hget₀
      rw [sendsAt_adaptive cfg p w la hat₀] at h0_mem
      obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.1 h0_mem
      have hcand₀ := mem_handlerCands_of_mem_sends hc₀_mem
      set st₀ := hostAt cfg p w la n₀ cfg.sender
      set now₀ := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₀)
      set e₀ : HostEvent H R ℝ :=
        ⟨now₀, .received j (.feedback ep₀ miss₀ stats₀) (br₀.sort (· ≤ ·)) stp₀⟩
      have hctrl₀ : (handlerOutcome cfg p cfg.sender st₀ e₀).ctrl = [] := by
        dsimp only [e₀, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
      dsimp only [toObs] at hcand₀
      change c₀ ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st₀ e₀) at hcand₀
      unfold handlerCands at hcand₀
      rw [ite_eq_left rfl, hctrl₀, List.map_nil, List.append_nil] at hcand₀
      obtain ⟨a₀, ha₀_aud, ha₀_eq⟩ := List.mem_map.1 hcand₀
      set st0_0 := if st₀.ticking then st₀ else { st₀ with epochStart := now₀ }
      set st1_0 : HostState H R ℝ :=
        { st0_0 with held := addHeld p.cacheCap st0_0.held (br₀.sort (· ≤ ·)) }
      have haud_eq : (handlerOutcome cfg p cfg.sender st₀ e₀).audio
          = if arqPaced p st1_0 j now₀ then
              ((retransmissionQueue st1_0 j miss₀).foldl
                (retransmissionStep cfg p st1_0 j now₀) ([], st1_0.lastRetx j)).1
            else [] := by
        dsimp only [e₀, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
        exact receiveFeedback_audio cfg p j st1_0 now₀ ep₀ miss₀ stats₀
      have hp0_true : arqPaced p st₀ j now₀ = true := by
        by_contra hnp
        have hfalse : arqPaced p st₀ j now₀ = false := Bool.eq_false_iff.2 hnp
        have hp1 : arqPaced p st1_0 j now₀ = false := by
          dsimp only [st1_0, st0_0]; split_ifs <;> exact hfalse
        rw [haud_eq, hp1] at ha₀_aud; simp at ha₀_aud
      have hseq₀ : retxSeqOf a₀ = b := by
        have hcs_eq : codedSendOf p.fecK cfg.capBlock (some a₀.2.2)
            = codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))) := by
          have := congrArg (fun z => z.2.2) hc₀_eq; rwa [← ha₀_eq] at this
        have hpair : a₀.2.2 = (b / (p.fecK : ℕ), b % (p.fecK : ℕ)) := by
          unfold codedSendOf at hcs_eq
          have hinj := CodedSend.fec.inj hcs_eq
          exact Prod.ext (congrArg (fun g => g.groupId) hinj.1) hinj.2
        have hp1 : arqPaced p st1_0 j now₀ = true := by
          dsimp only [st1_0, st0_0]; split_ifs <;> exact hp0_true
        have ha₀' := ha₀_aud; rw [haud_eq, hp1] at ha₀'; simp only [↓reduceIte] at ha₀'
        have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            (∀ x ∈ acc.1, x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))) →
            ∀ x ∈ (q.foldl (retransmissionStep cfg p st1_0 j now₀) acc).1,
              x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ)) := by
          intro q; induction q with
          | nil => intro acc h; exact h
          | cons u qs ih =>
            intro acc h x hx; rw [List.foldl_cons] at hx; refine ih _ (fun y hy => ?_) x hx
            unfold retransmissionStep at hy; split_ifs at hy
            · cases hfd : st1_0.cache.find? _ with
              | none => rw [hfd] at hy; exact h y hy
              | some ce =>
                rw [hfd] at hy
                rcases List.mem_append.1 hy with h1 | h1
                · exact h y h1
                · rw [List.mem_singleton.1 h1]; simp [retxSeqOf]
            · exact h y hy
        have hdm := haux _ _ (fun _ h => absurd h List.not_mem_nil) a₀ ha₀'
        rw [hdm] at hpair
        have h1 : retxSeqOf a₀ / (p.fecK : ℕ) = b / (p.fecK : ℕ) := congrArg Prod.fst hpair
        have h2 : retxSeqOf a₀ % (p.fecK : ℕ) = b % (p.fecK : ℕ) := congrArg Prod.snd hpair
        have h3 := Nat.div_add_mod (retxSeqOf a₀) (p.fecK : ℕ)
        have h4 := Nat.div_add_mod b (p.fecK : ℕ)
        rw [← h3, ← h4, h1, h2]
      have hr0_lo' : tStart d ≤ now₀ := hr0_lo
      have hr_hi' : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          < tStop d := hr_hi
      exact onRetxCooldown_preserved_of_paced cfg p htick hpace_win w la j hmsg hfr hcap_big
        hlt hat₀ hp0_true (List.mem_map.2 ⟨a₀, ha₀_aud, hseq₀⟩) (by linarith)
    -- Contradiction: at step `n`, `b` is on cooldown so `retransmissionStep` cannot emit `b`!
    have hn_mem : (j, msg, codedSendOf p.fecK cfg.capBlock
        (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := hsend
    rw [sendsAt_adaptive cfg p w la hat] at hn_mem
    obtain ⟨cn, hcn_mem, hcn_eq⟩ := List.mem_map.1 hn_mem
    have hcandn := mem_handlerCands_of_mem_sends hcn_mem
    set stn := hostAt cfg p w la n cfg.sender
    set nown := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    set en : HostEvent H R ℝ := ⟨nown, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩
    have hctrln : (handlerOutcome cfg p cfg.sender stn en).ctrl = [] := by
      dsimp only [en, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
    dsimp only [toObs] at hcandn
    change cn ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender stn en) at hcandn
    unfold handlerCands at hcandn
    rw [ite_eq_left rfl, hctrln, List.map_nil, List.append_nil] at hcandn
    obtain ⟨an, han_aud, han_eq⟩ := List.mem_map.1 hcandn
    set st0n := if stn.ticking then stn else { stn with epochStart := nown }
    set st1n : HostState H R ℝ :=
      { st0n with held := addHeld p.cacheCap st0n.held (br.sort (· ≤ ·)) }
    have hlrn : st1n.lastRetx j = stn.lastRetx j := by dsimp only [st1n, st0n]; split_ifs <;> rfl
    have haudn : (handlerOutcome cfg p cfg.sender stn en).audio
        = if arqPaced p st1n j nown then
            ((retransmissionQueue st1n j miss).foldl
              (retransmissionStep cfg p st1n j nown) ([], st1n.lastRetx j)).1
          else [] := by
      dsimp only [en, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
      exact receiveFeedback_audio cfg p j st1n nown ep miss stats
    rw [haudn] at han_aud
    split_ifs at han_aud with hpn
    · have hseqn : retxSeqOf an = b := by
        have hcs_eq : codedSendOf p.fecK cfg.capBlock (some an.2.2)
            = codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))) := by
          have := congrArg (fun z => z.2.2) hcn_eq; rwa [← han_eq] at this
        have hpair : an.2.2 = (b / (p.fecK : ℕ), b % (p.fecK : ℕ)) := by
          unfold codedSendOf at hcs_eq
          have hinj := CodedSend.fec.inj hcs_eq
          exact Prod.ext (congrArg (fun g => g.groupId) hinj.1) hinj.2
        have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            (∀ x ∈ acc.1, x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))) →
            ∀ x ∈ (q.foldl (retransmissionStep cfg p st1n j nown) acc).1,
              x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ)) := by
          intro q; induction q with
          | nil => intro acc h; exact h
          | cons u qs ih =>
            intro acc h x hx; rw [List.foldl_cons] at hx; refine ih _ (fun y hy => ?_) x hx
            unfold retransmissionStep at hy; split_ifs at hy
            · cases hfd : st1n.cache.find? _ with
              | none => rw [hfd] at hy; exact h y hy
              | some ce =>
                rw [hfd] at hy
                rcases List.mem_append.1 hy with h1 | h1
                · exact h y h1
                · rw [List.mem_singleton.1 h1]; simp [retxSeqOf]
            · exact h y hy
        have hdm := haux _ _ (fun _ h => absurd h List.not_mem_nil) an han_aud
        rw [hdm] at hpair
        have h1 : retxSeqOf an / (p.fecK : ℕ) = b / (p.fecK : ℕ) := congrArg Prod.fst hpair
        have h2 : retxSeqOf an % (p.fecK : ℕ) = b % (p.fecK : ℕ) := congrArg Prod.snd hpair
        have h3 := Nat.div_add_mod (retxSeqOf an) (p.fecK : ℕ)
        have h4 := Nat.div_add_mod b (p.fecK : ℕ)
        rw [← h3, ← h4, h1, h2]
      have hinvn := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr n
      obtain ⟨ts, -, hts_m, hts_l, -⟩ := hinvn.exists_ts
      have hp_stn : arqPaced p stn j nown = true := by
        dsimp only [st1n, st0n] at hpn; split_ifs at hpn <;> exact hpn
      have hle_n : ∀ x ∈ stn.lastRetx j, x.2 ≤ nown := fun x hx => by
        rcases hts_l x.2 (hts_m x hx) with ⟨y, hy, hy1⟩ | hold
        · have := of_decide_eq_true (List.all_eq_true.1 hp_stn y hy); linarith
        · linarith
      have hcool_n := card_onCooldown_le_of_paced htick hinvn hle_n
      have hnot_cd := (foldl_retransmissionStep_audio_props cfg p st1n j nown hcap_big
        (hlrn ▸ hcool_n) (retransmissionQueue st1n j miss) ([], st1n.lastRetx j)
        (nodup_sortNat (List.nodup_dedup _)) (Nat.zero_le _)
        (hlrn ▸ hinvn.nodup_keys) (hlrn ▸ hinvn.mono_time)
        (fun x hx => hle_n x (hlrn ▸ hx)) (fun _ h => Or.inl h)
        (by
          dsimp only
          rw [hlrn, List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun x hx hdec => by
            have hxeq : x.2 = nown := of_decide_eq_true hdec
            rcases hts_l x.2 (hts_m x hx) with ⟨y, hy, hy1⟩ | hold
            · have := of_decide_eq_true (List.all_eq_true.1 hp_stn y hy); linarith
            · linarith)]
          exact Nat.zero_le _)
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => h) an han_aud).1
      rw [hseqn, hlrn, hcd_n] at hnot_cd
      exact Bool.noConfusion hnot_cd
    · exact absurd han_aud List.not_mem_nil
  subst hn_eq
  refine ⟨l₀, ?_, hfat₀, hnum₀⟩
  obtain ⟨⟨ep, miss, stats, cs, br, stp, hat, -⟩, -, -⟩ :=
    retx_send_imp_feedback cfg p w la hR.sender hR.passes hsend hlane
  have h1 : (j, msg₀, codedSendOf p.fecK cfg.capBlock
      (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n₀ cfg.sender := List.mem_of_getElem? hget₀
  have h2 : (j, msg, codedSendOf p.fecK cfg.capBlock
      (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n₀ cfg.sender := hsend
  rw [sendsAt_adaptive cfg p w la hat] at h1 h2
  obtain ⟨c1, hc1, heq1⟩ := List.mem_map.1 h1
  obtain ⟨c2, hc2, heq2⟩ := List.mem_map.1 h2
  set st := hostAt cfg p w la n₀ cfg.sender
  set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₀)
  set e : HostEvent H R ℝ := ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩
  have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
    dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
  have ha1 : c1 ∈ (handlerOutcome cfg p cfg.sender st e).audio.map
      fun a => (a.1, a.2.1, some a.2.2) := by
    have h0 := mem_handlerCands_of_mem_sends hc1
    dsimp only [toObs] at h0
    change c1 ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e) at h0
    unfold handlerCands at h0; rwa [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at h0
  have ha2 : c2 ∈ (handlerOutcome cfg p cfg.sender st e).audio.map
      fun a => (a.1, a.2.1, some a.2.2) := by
    have h0 := mem_handlerCands_of_mem_sends hc2
    dsimp only [toObs] at h0
    change c2 ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e) at h0
    unfold handlerCands at h0; rwa [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at h0
  obtain ⟨a1, ha1', rfl⟩ := List.mem_map.1 ha1
  obtain ⟨a2, ha2', rfl⟩ := List.mem_map.1 ha2
  -- Show `a1 = a2` using `q.Nodup` on `retransmissionStep`!
  set st0 := if st.ticking then st else { st with epochStart := now }
  set st1 : HostState H R ℝ :=
    { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
  have haud_eq : (handlerOutcome cfg p cfg.sender st e).audio
      = if arqPaced p st1 j now then
          ((retransmissionQueue st1 j miss).foldl
            (retransmissionStep cfg p st1 j now) ([], st1.lastRetx j)).1
        else [] := by
    dsimp only [e, handlerOutcome, stepReceived]; rw [ite_eq_left rfl]
    exact receiveFeedback_audio cfg p j st1 now ep miss stats
  rw [haud_eq] at ha1' ha2'
  split_ifs at ha1' ha2' with hp
  · have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        q.Nodup →
        (∀ x ∈ acc.1, ∀ y ∈ acc.1, x.2.2 = y.2.2 → x = y) →
        (∀ u ∈ q, ∀ x ∈ acc.1, x.2.2 ≠ (u / (p.fecK : ℕ), u % (p.fecK : ℕ))) →
        (∀ x ∈ acc.1, x.2.2 = (retxSeqOf x / (p.fecK : ℕ), retxSeqOf x % (p.fecK : ℕ))) →
        ∀ x ∈ (q.foldl (retransmissionStep cfg p st1 j now) acc).1,
        ∀ y ∈ (q.foldl (retransmissionStep cfg p st1 j now) acc).1,
        x.2.2 = y.2.2 → x = y := by
      intro q; induction q with
      | nil => intro acc _ h _ _; exact h
      | cons u qs ih =>
        intro acc hnd huniq hdisj hdm
        obtain ⟨huq, hndq⟩ := List.nodup_cons.1 hnd
        rw [List.foldl_cons]
        refine ih _ hndq ?_ ?_ ?_
        · unfold retransmissionStep; split_ifs
          · cases hfd : st1.cache.find? _ with
            | none => exact huniq
            | some ce =>
              have hdec := List.find?_some hfd
              have hce1 : ce.1 = u := (of_decide_eq_true hdec).1
              intro x hx y hy hxy
              rcases List.mem_append.1 hx with hx1 | hx1 <;>
                rcases List.mem_append.1 hy with hy1 | hy1
              · exact huniq x hx1 y hy1 hxy
              · rw [List.mem_singleton.1 hy1] at hxy
                exact absurd (by simpa [hce1] using hxy) (hdisj u List.mem_cons_self x hx1)
              · rw [List.mem_singleton.1 hx1] at hxy
                exact absurd (by simpa [hce1] using hxy.symm) (hdisj u List.mem_cons_self y hy1)
              · rw [List.mem_singleton.1 hx1, List.mem_singleton.1 hy1]
          · exact huniq
        · intro v hv x hx
          unfold retransmissionStep at hx; split_ifs at hx
          · cases hfd : st1.cache.find? _ with
            | none => rw [hfd] at hx; exact hdisj v (List.mem_cons_of_mem u hv) x hx
            | some ce =>
              rw [hfd] at hx
              have hdec := List.find?_some hfd
              have hce1 : ce.1 = u := (of_decide_eq_true hdec).1
              rcases List.mem_append.1 hx with h1 | h1
              · exact hdisj v (List.mem_cons_of_mem u hv) x h1
              · rw [List.mem_singleton.1 h1]; intro heq
                have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                dsimp only at h1 h2; rw [hce1] at h1 h2
                have h3 := Nat.div_add_mod u (p.fecK : ℕ)
                have h4 := Nat.div_add_mod v (p.fecK : ℕ)
                have huv : u = v := by rw [← h3, ← h4, h1, h2]
                exact huq (huv ▸ hv)
          · exact hdisj v (List.mem_cons_of_mem u hv) x hx
        · intro x hx
          unfold retransmissionStep at hx; split_ifs at hx
          · cases hfd : st1.cache.find? _ with
            | none => rw [hfd] at hx; exact hdm x hx
            | some ce =>
              rw [hfd] at hx
              rcases List.mem_append.1 hx with h1 | h1
              · exact hdm x h1
              · rw [List.mem_singleton.1 h1]; simp [retxSeqOf]
          · exact hdm x hx
    have ha12_sym : a1.2.2 = a2.2.2 := by
      have hcs1 : codedSendOf p.fecK cfg.capBlock (some a1.2.2)
          = codedSendOf p.fecK cfg.capBlock (some a2.2.2) :=
        (congrArg (fun z => z.2.2) heq1).trans (congrArg (fun z => z.2.2) heq2).symm
      unfold codedSendOf at hcs1
      have hinj := CodedSend.fec.inj hcs1
      exact Prod.ext (congrArg (fun g => g.groupId) hinj.1) hinj.2
    have ha_eq := haux _ ([], st1.lastRetx j) (nodup_sortNat (List.nodup_dedup _))
      (fun _ h => absurd h List.not_mem_nil) (fun _ _ _ h => absurd h List.not_mem_nil)
      (fun _ h => absurd h List.not_mem_nil) a1 ha1' a2 ha2' ha12_sym
    have hmsg_eq : msg₀ = msg := by
      have h1' : a1.2.1 = msg₀ := congrArg (fun z => z.2.1) heq1
      have h2' : a2.2.1 = msg := congrArg (fun z => z.2.1) heq2
      rw [← h1', ← h2', ha_eq]
    rwa [← hmsg_eq]
  · exact absurd ha1' List.not_mem_nil

end RetxWindowSpacing

end SlotChosenMessage

/-! ## Section 2 — `X_rev3`, `GoodRevStorm`, `GoodRevPkt`, and Weight-1 Reverse Kill -/

section ReverseKill

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- **Backlog window-presence helper (`exists_backlogM_pos_in_Icc_of_add_gt`):**
for any monotone `X`, if `0 < backlogM X t_a`, `t_a ≤ R_cut`, and `L_cut < t_a + backlogM X t_a`,
then `X` has positive backlog at some point `t ∈ [L_cut, R_cut]`. -/
theorem exists_backlogM_pos_in_Icc_of_add_gt {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : GenerativeWorld.Tame X)
    {t_a L_cut R_cut : Time} (hpos : 0 < backlogM X t_a) (hLR : L_cut ≤ R_cut) (hR : t_a ≤ R_cut)
    (hgt : L_cut < t_a + backlogM X t_a) :
    ∃ t, L_cut ≤ t ∧ t ≤ R_cut ∧ 0 < backlogM X t := by
  by_cases hL : L_cut ≤ t_a
  · exact ⟨t_a, hL, hR, hpos⟩
  · push Not at hL
    have hsub := backlogM_sub_le hmono hright htame hL.le
    exact ⟨L_cut, le_rfl, hLR, by linarith⟩

/-- Combined reverse link-pause + medium-storm + shifted channel-storm process on `(j, m.sender)`.
-/
def X_rev3 {m : Told H R} (f : Member m) (j : H) (d : Draw H R) (t : Time) : ℝ :=
  d.linkPaused j m.sender t + d.mediumStorm j t
    + d.channelStorm (t + splitPart d j m.sender * f.roundTrip j m.sender)

theorem X_rev3_mono {m : Told H R} {f : Member m} {j : H} {d : Draw H R} (hsh : d.Shaped f) :
    Monotone (X_rev3 f j d) := fun t₁ t₂ hle => by
  unfold X_rev3
  have h1 := hsh.linkPaused_monotone j m.sender hle
  have h2 := hsh.mediumStorm_monotone j hle
  have h3 := hsh.channelStorm_monotone (by linarith :
    t₁ + splitPart d j m.sender * f.roundTrip j m.sender
      ≤ t₂ + splitPart d j m.sender * f.roundTrip j m.sender)
  linarith

private theorem continuousWithinAt_shift {X : Time → ℝ} {c : ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) :
    ContinuousWithinAt (fun u => X (u + c)) (Set.Ici t) t := by
  have hc : ContinuousWithinAt (fun u : Time => u + c) (Set.Ici t) t :=
    (continuous_id.add continuous_const).continuousWithinAt
  exact ContinuousWithinAt.comp (g := X) (f := fun u : Time => u + c) (hright (t + c)) hc
    (fun u hu => Set.mem_Ici.2 (by linarith [Set.mem_Ici.1 hu]))

theorem X_rev3_right {m : Told H R} {f : Member m} {j : H} {d : Draw H R} (hsh : d.Shaped f)
    (t : Time) : ContinuousWithinAt (X_rev3 f j d) (Set.Ici t) t :=
  ((hsh.linkPaused_right j m.sender t).add (hsh.mediumStorm_right j t)).add
    (continuousWithinAt_shift hsh.channelStorm_right t)

theorem backlogM_shift_eq {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (c : ℝ) (t : Time) :
    backlogM (fun u => X (u + c)) t = backlogM X (t + c) := by
  rw [backlogM_eq_iSup (continuousWithinAt_shift hright), backlogM_eq_iSup hright]
  congr 1; ext q
  have : t + c - (q : ℝ) = (t - (q : ℝ)) + c := by ring
  rw [this]

/-- Sum of the three reverse episode backlogs at `lv` is bounded by `backlogM (X_rev3 f j d) lv`. -/
theorem sum_rev3_backlogM_le {m : Told H R} {f : Member m} {j : H} {d : Draw H R}
    (hsh : d.Shaped f) (hj : j ≠ m.sender) (lv : Time)
    (hbdd : BddAbove {x | ∃ s ≤ lv, x = X_rev3 f j d lv - X_rev3 f j d s - (lv - s)}) :
    backlogM (d.linkPaused j m.sender) lv + backlogM (d.mediumStorm j) lv
        + backlogM d.channelStorm (lv + d.split j m.sender * f.roundTrip j m.sender)
      ≤ backlogM (X_rev3 f j d) lv := by
  rw [← splitPart_eq_split hsh hj, ← backlogM_shift_eq hsh.channelStorm_right _ lv]
  set c_r := splitPart d j m.sender * f.roundTrip j m.sender
  let Xf : Fin 3 → Time → ℝ := fun
    | ⟨0, _⟩ => d.linkPaused j m.sender
    | ⟨1, _⟩ => d.mediumStorm j
    | ⟨2, _⟩ => fun u => d.channelStorm (u + c_r)
  have hmono : ∀ a : Fin 3, Monotone (Xf a) := fun a => by
    fin_cases a
    · exact hsh.linkPaused_monotone j m.sender
    · exact hsh.mediumStorm_monotone j
    · exact fun t₁ t₂ hle => hsh.channelStorm_monotone (by linarith)
  have hright : ∀ a : Fin 3, ∀ t, ContinuousWithinAt (Xf a) (Set.Ici t) t := fun a t => by
    fin_cases a
    · exact hsh.linkPaused_right j m.sender t
    · exact hsh.mediumStorm_right j t
    · exact continuousWithinAt_shift hsh.channelStorm_right t
  have hsum_eq : (fun u => ∑ a : Fin 3, Xf a u) = X_rev3 f j d := by
    funext u; simp only [Fin.sum_univ_three, Xf, X_rev3, c_r]
  have hbdd' : BddAbove {x | ∃ s ≤ lv,
      x = (∑ a : Fin 3, Xf a lv) - (∑ a : Fin 3, Xf a s) - (lv - s)} := by
    convert hbdd using 2
    ext x; simp only [Fin.sum_univ_three, Xf, X_rev3, c_r]
  have hle := sum_backlogM_le hmono hright lv hbdd'
  rw [hsum_eq] at hle
  simpa only [Fin.sum_univ_three, Xf] using hle

/-- Real-time pacing window `t34 := exp(tol) * (3 * p.tick / 4)`. -/
def t34 (m : Told H R) (p : ProtocolParams ℝ) : ℝ :=
  Real.exp m.clockTolerance * (3 * p.tick / 4)

/-- Real-time block duration upper bound `blkHi := exp(tol) * (bs / rate)`. -/
def blkHi (m : Told H R) : ℝ :=
  Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate)

/-- Real-time `(bs + 1)`-frame duration upper bound used by `blockCountAtM_pred_bounds`. -/
def blkHi1 (m : Told H R) : ℝ :=
  Real.exp m.clockTolerance * (((m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate)

/-- Conservation tuning parameters extending `WifiArqPlan` for the Wi-Fi / hybrid / asymmetric
reverse-kill and parity-overtake reductions. -/
structure WifiConsParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) where
  /-- Clean reverse jitter budget `B_rev_pos` (`pl.D_rev = rtt_r + B_rev_pos`). -/
  B_rev_pos : ℝ
  hB_rev_pos : 0 ≤ B_rev_pos
  hD_rev_eq : pl.D_rev = f.roundTrip j m.sender + B_rev_pos
  /-- `GoodRevStorm` caps on reverse `txJitter`, `jitter`, `rxJitter` and `GoodRevPkt` cap. -/
  D_tx_st : ℝ
  D_own_st : ℝ
  D_rx_st : ℝ
  D_pkt_st : ℝ
  hD_tx_st : 0 ≤ D_tx_st
  hD_own_st : 0 ≤ D_own_st
  hD_rx_st : 0 ≤ D_rx_st
  hD_pkt_st : 0 ≤ D_pkt_st
  /-- Reverse episode jitter+rtt envelope `B_st`. -/
  B_st : ℝ
  hB_st_ge :
    f.roundTrip j m.sender + D_tx_st
      + (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender) * D_own_st
      + D_rx_st + D_pkt_st ≤ B_st
  /-- Clean `GoodRevStorm ∧ GoodRevPkt` reverse flights cannot span 4 ticks. -/
  hrev_storm_cap :
    f.roundTrip j m.sender + D_tx_st + D_own_st + D_rx_st + D_pkt_st + t34 m p
      < 4 * pl.tickLo
  /-- Reverse storm and channel couplings are at most `1`. -/
  hms_le : f.stormCoupling j m.sender ≤ 1
  hcs_le : f.channelCoupling j m.sender ≤ 1
  /-- Packet-jitter budget for `E_b_jit` retransmissions of block `b`. -/
  D_pkt_b : ℝ
  hD_pkt_b : 0 ≤ D_pkt_b
  hD_pkt_b_le : D_pkt_b ≤ pl.D_red_b
  /-- `(fecK - 1) * blkHi < tickLo` ensures `nextGrid (s - r) = nextGrid s - 1` for parity
  overtakes. -/
  hfec_blk_lt_tick : (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * blkHi m < pl.tickLo
  /-- `rtt_f ≤ D_trig` ensures `nextGrid s ≤ z0 - 1` for every `s < b`. -/
  hrtt_f_le_trig : f.roundTrip m.sender j ≤ pl.D_trig
  /-- `τ_can ≤ blkLo` ensures clean handovers finish before `u_{nextGrid s}` and stay kept. -/
  hτ_le_blkLo : pl.τ_can ≤ pl.blkLo
  /-- `τ_can < (captureBuffer - 1) * blkLo` ensures clean handovers are kept in capture buffer. -/
  hτ_lt_capBuf : pl.τ_can < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo

omit [DecidableEq H] in
theorem WifiConsParams.B_st_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) : 0 ≤ cp.B_st := by
  have h1 : 0 ≤ f.roundTrip j m.sender := (f.roundTrip_pos j m.sender).le
  have h2 : 0 ≤ 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender := by
    linarith [f.stormJitterFactor_nonneg j m.sender, f.channelJitterFactor_nonneg j m.sender]
  have h3 := mul_nonneg h2 cp.hD_own_st
  linarith [cp.hB_st_ge, cp.hD_tx_st, cp.hD_rx_st, cp.hD_pkt_st]

/-- Global cap on reverse redrawn jitters (`tx_j`, `own_r`, `rx_0`) over `[t_lo, t_hi]`. -/
def GoodRevStorm {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (t_lo t_hi : Time)
    (d : Draw H R) : Prop :=
  (∀ t, t_lo ≤ t → t ≤ t_hi → d.txJitter j t ≤ cp.D_tx_st)
    ∧ (∀ t, t_lo ≤ t → t ≤ t_hi → d.jitter j m.sender t ≤ cp.D_own_st)
    ∧ (∀ t, t_lo ≤ t → t ≤ t_hi → d.rxJitter m.sender t ≤ cp.D_rx_st)

/-- Global cap on reverse feedback `pktJitter` across grid offsets `k ∈ [k_lo, k_hi)`. -/
def GoodRevPkt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (la : ℕ+) (b : ℕ) (k_lo k_hi : ℤ)
    (d : Draw H R) : Prop :=
  ∀ k : ℤ, k_lo ≤ k → k < k_hi →
    d.pktJitter j m.sender
      ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + k)).number
        (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d) ≤ cp.D_pkt_st

/-- **Weight-1 reverse-kill decomposition (`rev_kill_cases_w1`):**
under `GoodRevStorm` on `[u_{z_lo - K_prev}, t_end]` and `GoodRevPkt` on `[-k_busy - K_prev, K_L)`,
any delivered reverse feedback from tick `z' ∈ [z_lo - K_prev, z)` landing in
`(u_z - t34, u_z + D_rev]` (`u_z + D_rev ≤ t_end`) that fails clean delivery
(`¬ (RevEpFree u_{z'} ∧ obs ≤ u_{z'} + D_rev)`) triggers EITHER:
1. `hp0` active in `[u_z - t34, u_z + D_rev]` (weight 1 at `z`),
2. `X_rev3` active in `[u_z - t34 - B_st, u_z + D_rev]` (weight 1 at `z`),
3. `hpj` active in `[u_z - t34 - B_st, u_z]` (weight 1 at `z`), OR
4. `z' ∈ [z_lo - 3, z_0 + K_L)` with `RevEpFree u_{z'}` and reverse jitter exceeding `B_rev_pos`.
-/
theorem rev_kill_cases_w1 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    {la : ℕ+} {b k_busy K_prev : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    {t_end : Time}
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(k_busy : ℤ) - (K_prev : ℤ)) d) t_end d)
    (hpkt : GoodRevPkt cp la b (-(k_busy : ℤ) - (K_prev : ℤ)) (pl.K_L : ℤ) d)
    {k : ℤ} (hk_lo : -(k_busy : ℤ) ≤ k) (hk_hi : k < (pl.K_L : ℤ))
    (hu_end : pl.gridTime b k d + pl.D_rev ≤ t_end)
    {z' : ℤ} (hz'_lo : pl.z0 b d - (k_busy : ℤ) - (K_prev : ℤ) ≤ z')
    (hz'_lt : z' < pl.z0 b d + k)
    (hnlost : ¬ d.lost f j m.sender (d.timeOf f j ((z' : ℝ) * p.tick))
      ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (z' - pl.z0 b d))).number
        (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d))
    (hobs_gt : pl.gridTime b k d - t34 m p
      < d.observed f j m.sender (d.timeOf f j ((z' : ℝ) * p.tick))
          ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (z' - pl.z0 b d))).number
            (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d))
    (hobs_le : d.observed f j m.sender (d.timeOf f j ((z' : ℝ) * p.tick))
        ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (z' - pl.z0 b d))).number
          (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)
      ≤ pl.gridTime b k d + pl.D_rev)
    (hbad : ¬ (RevEpFree f j d (d.timeOf f j ((z' : ℝ) * p.tick))
      ∧ d.observed f j m.sender (d.timeOf f j ((z' : ℝ) * p.tick))
          ((gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (z' - pl.z0 b d))).number
            (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d)
        ≤ d.timeOf f j ((z' : ℝ) * p.tick) + pl.D_rev)) :
    let uz := pl.gridTime b k d
    let uz' := d.timeOf f j ((z' : ℝ) * p.tick)
    let q' := (gridFbRule (m := m) p j (fun d' => pl.z0 b d' + (z' - pl.z0 b d))).number
      (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la d
    (∃ t, uz - t34 m p ≤ t ∧ t ≤ uz + pl.D_rev ∧ 0 < backlogM (d.hostPaused m.sender) t)
      ∨ (∃ t, uz - t34 m p - cp.B_st ≤ t ∧ t ≤ uz + pl.D_rev ∧ 0 < backlogM (X_rev3 f j d) t)
      ∨ (∃ t, uz - t34 m p - cp.B_st ≤ t ∧ t ≤ uz ∧ 0 < backlogM (d.hostPaused j) t)
      ∨ (pl.z0 b d - (k_busy : ℤ) - 3 ≤ z' ∧ z' < pl.z0 b d + (pl.K_L : ℤ)
          ∧ RevEpFree f j d uz'
          ∧ ∃ t_rx, uz' ≤ t_rx ∧ t_rx ≤ uz' + pl.D_rev
              ∧ cp.B_rev_pos < d.txJitter j uz' + d.jitter j m.sender uz'
                  + d.pktJitter j m.sender q' + d.rxJitter m.sender t_rx) := by
  intro uz uz' q'
  have ht34_nn : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos _).le (by linarith)
  have hBst_nn : 0 ≤ cp.B_st := cp.B_st_nonneg
  have htk0 : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
  set lv := d.leaves j uz'
  set rel := d.released j m.sender uz'
  set arr := d.arrivesAtRx f j m.sender uz' q'
  set rch := d.reaches f j m.sender uz' q'
  set obs := d.observed f j m.sender uz' q'
  have huz_eq : uz = d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) := by
    dsimp only [uz, WifiArqPlan.gridTime]; exact Draw.timeOfM_eq hd j _
  have hgrid_step : ∀ a c : ℤ, a ≤ c →
      ((c - a : ℤ) : ℝ) * pl.tickLo
        ≤ d.timeOf f j ((c : ℝ) * p.tick) - d.timeOf f j ((a : ℝ) * p.tick) := by
    intro a c hac
    have h1 := (pl.gridTime_diff_bounds htick hd b (k₁ := a - pl.z0 b d)
      (k₂ := c - pl.z0 b d) (by omega)).1
    unfold WifiArqPlan.gridTime at h1
    rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd] at h1
    have h1' : pl.z0 b d + (a - pl.z0 b d) = a := by ring
    have h2' : pl.z0 b d + (c - pl.z0 b d) = c := by ring
    have h3' : c - pl.z0 b d - (a - pl.z0 b d) = c - a := by ring
    rw [h1', h2', h3'] at h1; exact h1
  have hlo_le_uz' : pl.gridTime b (-(k_busy : ℤ) - (K_prev : ℤ)) d ≤ uz' := by
    unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
    have h1 := hgrid_step (pl.z0 b d + (-(k_busy : ℤ) - (K_prev : ℤ))) z' (by omega)
    have hnn : (0 : ℝ) ≤ ((z' - (pl.z0 b d + (-(k_busy : ℤ) - (K_prev : ℤ))) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ z' - (pl.z0 b d + (-(k_busy : ℤ) - (K_prev : ℤ))))
    nlinarith
  have huz'_lt_uz : uz' < uz := by
    rw [huz_eq]
    have h1 := hgrid_step z' (pl.z0 b d + k) (by omega)
    have hpos : (1 : ℝ) ≤ ((pl.z0 b d + k - z' : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ pl.z0 b d + k - z')
    nlinarith
  -- Monotone chain `uz' ≤ lv ≤ rel ≤ arr ≤ rch ≤ obs ≤ uz + D_rev ≤ t_end`.
  have h_lv : uz' ≤ lv := by
    dsimp only [lv, Draw.leaves]
    linarith [backlog_nonneg (d.hostPaused j) uz']
  have h_rel : lv ≤ rel := by
    dsimp only [rel, Draw.released]
    linarith [backlog_nonneg (d.linkPaused j m.sender) lv]
  have h_arr : rel ≤ arr := by
    dsimp only [arr, Draw.arrivesAtRx]
    have hsb := mul_nonneg (f.stormCoupling_nonneg j m.sender) (backlog_nonneg (d.mediumStorm j) lv)
    have hchb := mul_nonneg (f.channelCoupling_nonneg j m.sender)
      (backlog_nonneg d.channelStorm (d.channelTime f j uz'))
    have htx : 0 ≤ d.txJitter j lv := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have hjs : 0 ≤ 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv
        then f.stormJitterFactor j m.sender else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
        then f.channelJitterFactor j m.sender else 0) := by
      have h1 : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv
          then f.stormJitterFactor j m.sender else 0 := by
        split_ifs <;> [exact f.stormJitterFactor_nonneg j m.sender; exact le_rfl]
      have h2 : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
          then f.channelJitterFactor j m.sender else 0 := by
        split_ifs <;> [exact f.channelJitterFactor_nonneg j m.sender; exact le_rfl]
      linarith
    have hown : 0 ≤ d.jitter j m.sender rel := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hown_m := mul_nonneg hjs hown
    have hpkt0 := hd.pktJitter_nonneg j m.sender q'
    linarith
  have h_rch : arr ≤ rch := by
    dsimp only [rch, Draw.reaches]
    have hrx0 : 0 ≤ d.rxJitter m.sender arr := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    linarith
  have h_obs : rch ≤ obs := by
    dsimp only [obs, Draw.observed]; linarith [backlog_nonneg (d.hostPaused m.sender) rch]
  have hobs_eq : obs = rch + backlogM (d.hostPaused m.sender) rch := by
    dsimp only [obs, Draw.observed]
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
  -- Case 1: `hp0` is active at `rch`.
  by_cases hhp0 : 0 < backlogM (d.hostPaused m.sender) rch
  · left
    exact exists_backlogM_pos_in_Icc_of_add_gt (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) hhp0
      (by linarith [pl.hD_rev]) (h_obs.trans hobs_le) (by linarith)
  · have hhp0_z : backlogM (d.hostPaused m.sender) rch = 0 :=
      le_antisymm (not_lt.1 hhp0) (backlogM_nonneg (hsh.hostPaused_right m.sender) rch)
    have hobs_rch : obs = rch := by rw [hobs_eq, hhp0_z, add_zero]
    -- Apply `GoodRevStorm` and `GoodRevPkt` (since `u_{z_lo - K_prev} ≤ lv ≤ rel ≤ arr ≤ t_end`).
    have htx_le : d.txJitter j lv ≤ cp.D_tx_st :=
      hstorm.1 lv (hlo_le_uz'.trans h_lv) (h_rel.trans (h_arr.trans (h_rch.trans (h_obs.trans
        (hobs_le.trans hu_end)))))
    have hown_le : d.jitter j m.sender rel ≤ cp.D_own_st :=
      hstorm.2.1 rel (hlo_le_uz'.trans (h_lv.trans h_rel))
        (h_arr.trans (h_rch.trans (h_obs.trans (hobs_le.trans hu_end))))
    have hrx_le : d.rxJitter m.sender arr ≤ cp.D_rx_st :=
      hstorm.2.2 arr (hlo_le_uz'.trans (h_lv.trans (h_rel.trans h_arr)))
        (h_rch.trans (h_obs.trans (hobs_le.trans hu_end)))
    have hpkt_le : d.pktJitter j m.sender q' ≤ cp.D_pkt_st :=
      hpkt (z' - pl.z0 b d) (by omega) (by omega)
    -- Bound `obs = rch ≤ lv + backlogM (X_rev3 f j d) lv + cp.B_st`.
    have hlp_eq : rel = lv + backlogM (d.linkPaused j m.sender) lv := by
      dsimp only [rel, Draw.released]
      rw [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender)]
    have hms_eq : GenerativeWorld.backlog (d.mediumStorm j) lv
        = backlogM (d.mediumStorm j) lv :=
      backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j) lv
    have hcs_eq : GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
        = backlogM d.channelStorm (lv + d.split j m.sender * f.roundTrip j m.sender) := by
      unfold Draw.channelTime
      exact backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right _
    have hrev3_le : backlogM (d.linkPaused j m.sender) lv + backlogM (d.mediumStorm j) lv
        + backlogM d.channelStorm (lv + d.split j m.sender * f.roundTrip j m.sender)
        ≤ backlogM (X_rev3 f j d) lv :=
      sum_rev3_backlogM_le hsh hj lv (htame3.bddAbove (X_rev3_mono hsh) lv)
    have hjs_le : 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv
        then f.stormJitterFactor j m.sender else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
        then f.channelJitterFactor j m.sender else 0)
        ≤ 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender := by
      have h1 : (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv
          then f.stormJitterFactor j m.sender else 0) ≤ f.stormJitterFactor j m.sender := by
        split_ifs <;> [exact le_rfl; exact f.stormJitterFactor_nonneg j m.sender]
      have h2 : (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
          then f.channelJitterFactor j m.sender else 0) ≤ f.channelJitterFactor j m.sender := by
        split_ifs <;> [exact le_rfl; exact f.channelJitterFactor_nonneg j m.sender]
      linarith
    have hown_nn : 0 ≤ d.jitter j m.sender rel := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    have hown_sc : (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv
        then f.stormJitterFactor j m.sender else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
        then f.channelJitterFactor j m.sender else 0)) * d.jitter j m.sender rel
        ≤ (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender) * cp.D_own_st :=
      mul_le_mul hjs_le hown_le hown_nn (by
        linarith [f.stormJitterFactor_nonneg j m.sender, f.channelJitterFactor_nonneg j m.sender])
    have hsp_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip j m.sender := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem j m.sender).2.le
        (f.roundTrip_pos j m.sender).le
      linarith
    have hsb_le : f.stormCoupling j m.sender * backlogM (d.mediumStorm j) lv
        ≤ backlogM (d.mediumStorm j) lv := by
      have := mul_le_mul_of_nonneg_right cp.hms_le (backlogM_nonneg (hsh.mediumStorm_right j) lv)
      linarith
    have hchb_le : f.channelCoupling j m.sender
        * backlogM d.channelStorm (lv + d.split j m.sender * f.roundTrip j m.sender)
        ≤ backlogM d.channelStorm (lv + d.split j m.sender * f.roundTrip j m.sender) := by
      have := mul_le_mul_of_nonneg_right cp.hcs_le
        (backlogM_nonneg hsh.channelStorm_right
          (lv + d.split j m.sender * f.roundTrip j m.sender))
      linarith
    have hobs_ub : obs ≤ lv + backlogM (X_rev3 f j d) lv + cp.B_st := by
      have h1 : obs = arr + d.rxJitter m.sender arr := by rw [hobs_rch]; rfl
      have h2 : arr = rel + f.stormCoupling j m.sender * backlogM (d.mediumStorm j) lv
          + f.channelCoupling j m.sender
              * backlogM d.channelStorm (lv + d.split j m.sender * f.roundTrip j m.sender)
          + d.txJitter j lv + d.split j m.sender * f.roundTrip j m.sender
          + (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv
              then f.stormJitterFactor j m.sender else 0)
            + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uz')
              then f.channelJitterFactor j m.sender else 0)) * d.jitter j m.sender rel
          + d.pktJitter j m.sender q' := by
        dsimp only [arr, Draw.arrivesAtRx]; rw [hms_eq, hcs_eq]
      linarith [cp.hB_st_ge]
    -- Case 2: `X_rev3` is active at `lv`.
    by_cases hrev3 : 0 < backlogM (X_rev3 f j d) lv
    · right; left
      exact exists_backlogM_pos_in_Icc_of_add_gt (X_rev3_mono hsh) (X_rev3_right hsh) htame3
        hrev3 (by linarith [pl.hD_rev]) (h_rel.trans (h_arr.trans (h_rch.trans
          (h_obs.trans hobs_le)))) (by linarith)
    · have hrev3_z : backlogM (X_rev3 f j d) lv = 0 :=
        le_antisymm (not_lt.1 hrev3) (backlogM_nonneg (X_rev3_right hsh) lv)
      have hlv_eq : lv = uz' + backlogM (d.hostPaused j) uz' := by
        dsimp only [lv, Draw.leaves]
        rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      -- Case 3: `hpj` is active at `uz'`.
      by_cases hhpj : 0 < backlogM (d.hostPaused j) uz'
      · right; right; left
        exact exists_backlogM_pos_in_Icc_of_add_gt (hsh.hostPaused_monotone j)
          (hsh.hostPaused_right j) (hd.hostPaused_tame j) hhpj
          (by linarith) huz'_lt_uz.le (by linarith)
      · -- Case 4: ALL reverse episodes vanish at `uz'`, so `RevEpFree f j d uz'` holds!
        right; right; right
        have hhpj_z : backlogM (d.hostPaused j) uz' = 0 :=
          le_antisymm (not_lt.1 hhpj) (backlogM_nonneg (hsh.hostPaused_right j) uz')
        have hlv_uz' : lv = uz' := by rw [hlv_eq, hhpj_z, add_zero]
        have hlp_z : backlogM (d.linkPaused j m.sender) uz' = 0 := by
          rw [← hlv_uz']
          have h1 := backlogM_nonneg (hsh.linkPaused_right j m.sender) lv
          have h2 := backlogM_nonneg (hsh.mediumStorm_right j) lv
          have h3 := backlogM_nonneg hsh.channelStorm_right
            (lv + d.split j m.sender * f.roundTrip j m.sender)
          linarith
        have hms_z : backlogM (d.mediumStorm j) uz' = 0 := by
          rw [← hlv_uz']
          have h1 := backlogM_nonneg (hsh.linkPaused_right j m.sender) lv
          have h2 := backlogM_nonneg (hsh.mediumStorm_right j) lv
          have h3 := backlogM_nonneg hsh.channelStorm_right
            (lv + d.split j m.sender * f.roundTrip j m.sender)
          linarith
        have hcs_z : backlogM d.channelStorm
            (uz' + d.split j m.sender * f.roundTrip j m.sender) = 0 := by
          rw [← hlv_uz']
          have h1 := backlogM_nonneg (hsh.linkPaused_right j m.sender) lv
          have h2 := backlogM_nonneg (hsh.mediumStorm_right j) lv
          have h3 := backlogM_nonneg hsh.channelStorm_right
            (lv + d.split j m.sender * f.roundTrip j m.sender)
          linarith
        have hrel_uz' : rel = uz' := by rw [hlp_eq, hlv_uz', hlp_z, add_zero]
        have hout_z : backlogM (d.outage j m.sender) uz' = 0 := by
          have hout_nn := backlogM_nonneg (hsh.outage_right j m.sender) uz'
          by_contra hne
          have hpos : 0 < backlogM (d.outage j m.sender) uz' := lt_of_le_of_ne hout_nn (Ne.symm hne)
          apply hnlost
          unfold Draw.lost
          left
          rw [show d.released j m.sender uz' = uz' from hrel_uz',
            backlog_eq_backlogM (hsh.outage_monotone j m.sender) (hsh.outage_right j m.sender)]
          exact hpos
        have hfree : RevEpFree f j d uz' := ⟨hhpj_z, hlp_z, hms_z, hout_z, hcs_z⟩
        obtain ⟨-, -, -, harr_clean, hrch_clean⟩ := rev_clean_delivery hsh hfree q'
        have hobs_gt_D : uz' + pl.D_rev < obs := by
          by_contra hle; push Not at hle; exact hbad ⟨hfree, hle⟩
        -- Since `GoodRevStorm ∧ GoodRevPkt` hold and `obs > uz - t34 ≥ u_{z_lo} - t34`,
        -- `uz_lo - uz' < 4 * tickLo`, so `z_lo - 3 ≤ z'`.
        have hz'_ge : pl.z0 b d - (k_busy : ℤ) - 3 ≤ z' := by
          by_contra hlt4; push Not at hlt4
          have hstep4 := hgrid_step z' (pl.z0 b d + k) (by omega)
          have h4 : (4 : ℝ) ≤ ((pl.z0 b d + k - z' : ℤ) : ℝ) := by
            exact_mod_cast (by omega : (4 : ℤ) ≤ pl.z0 b d + k - z')
          have hobs_clean : obs ≤ uz' + f.roundTrip j m.sender + cp.D_tx_st + cp.D_own_st
              + cp.D_rx_st + cp.D_pkt_st := by
            have h1 : obs = arr + d.rxJitter m.sender arr := by rw [hobs_rch]; rfl
            have h2 : arr = uz' + d.txJitter j uz' + d.split j m.sender * f.roundTrip j m.sender
                + d.jitter j m.sender uz' + d.pktJitter j m.sender q' := harr_clean
            rw [hlv_uz'] at htx_le; rw [hrel_uz'] at hown_le
            linarith [hsp_le]
          have hobs_gt' : d.timeOf f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) - t34 m p < obs := by
            rwa [← huz_eq]
          have : 4 * pl.tickLo ≤ ((pl.z0 b d + k - z' : ℤ) : ℝ) * pl.tickLo :=
            mul_le_mul_of_nonneg_right h4 htk0.le
          linarith [cp.hrev_storm_cap]
        refine ⟨hz'_ge, by omega, hfree, ?_⟩
        by_cases harr_le : arr ≤ uz' + pl.D_rev
        · refine ⟨arr, h_lv.trans (h_rel.trans h_arr), harr_le, ?_⟩
          have h1 : obs = arr + d.rxJitter m.sender arr := by rw [hobs_rch]; rfl
          linarith [cp.hD_rev_eq, harr_clean, hsp_le]
        · push Not at harr_le
          refine ⟨uz', le_rfl, by linarith [pl.hD_rev], ?_⟩
          have hrx0 : 0 ≤ d.rxJitter m.sender uz' := by
            unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
          linarith [cp.hD_rev_eq, harr_clean, hsp_le]

end ReverseKill

/-! ## Section 3 — Exact Parity-Overtake Identity, `U_init` Cap & Forward Failure Split -/

section UDecomposition

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Monotonicity of `pl.nextGrid s d` in `s`. -/
theorem nextGrid_mono {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender) {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    pl.nextGrid s₁ d ≤ pl.nextGrid s₂ d := by
  have h1 := (pl.nextGrid_bracket htick hj hd hsh s₁).1
  have h2 := (pl.nextGrid_bracket htick hj hd hsh s₂).2
  have hcap_le : d.captureAt f ((s₁ + 2) * m.devBlockSize none - 1)
      ≤ d.captureAt f ((s₂ + 2) * m.devBlockSize none - 1) := by
    have hsm : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm.le_iff_le.1 ?_
    rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    have hle_n : (s₁ + 2) * m.devBlockSize none - 1 ≤ (s₂ + 2) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hle 2)) 1
    have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le
    linarith
  have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hlt : d.timeOf f j (((pl.nextGrid s₁ d - 1 : ℤ) : ℝ) * p.tick)
      < d.timeOf f j ((pl.nextGrid s₂ d : ℝ) * p.tick) := by linarith
  have hr := hsm_j hlt
  rw [hd.reading_timeOf, hd.reading_timeOf] at hr
  have hz_lt : (pl.nextGrid s₁ d - 1 : ℤ) < pl.nextGrid s₂ d := by
    have : ((pl.nextGrid s₁ d - 1 : ℤ) : ℝ) < (pl.nextGrid s₂ d : ℝ) := by nlinarith
    exact_mod_cast this
  omega

/-- Every block `s < b` satisfies `pl.nextGrid s d ≤ pl.z0 b d - 1` when `rtt_f ≤ D_trig`. -/
theorem nextGrid_le_z0_sub_one {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (htick : 0 < p.tick)
    (hj : j ≠ m.sender) {b : ℕ} {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    {s : ℕ} (hs : s < b) :
    pl.nextGrid s d ≤ pl.z0 b d - 1 := by
  have hsm : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hcap_le : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
      ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
    have hsm_d : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm_d.le_iff_le.1 ?_
    rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    have hle_n : (s + 2) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
      have : (s + 2) * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le]
  have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ pl.D_trig := by
    have h1 := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
      (f.roundTrip_pos m.sender j).le
    linarith [cp.hrtt_f_le_trig]
  have hu_ge : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
      ≤ d.timeOf f j (((pl.z0 b d - 1 : ℤ) : ℝ) * p.tick) := by
    refine hsm.le_iff_le.1 ?_
    rw [hd.reading_timeOf]
    unfold WifiArqPlan.z0
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    have hfl := Int.lt_floor_add_one
      (d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick)
    push_cast
    have hmul := (div_lt_iff₀ htick).1 (show d.reading f j
        (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
        < (⌊d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick⌋
          : ℝ) + 1 by linarith)
    linarith
  have hlt := (pl.nextGrid_bracket htick hj hd hsh s).1
  have hr := hsm (lt_of_lt_of_le hlt (by linarith :
    d.captureAt f ((s + 2) * m.devBlockSize none - 1) + d.split m.sender j * f.roundTrip m.sender j
      ≤ d.timeOf f j (((pl.z0 b d - 1 : ℤ) : ℝ) * p.tick)))
  rw [hd.reading_timeOf, hd.reading_timeOf] at hr
  have hz_lt : pl.nextGrid s d - 1 < pl.z0 b d - 1 := by
    have : ((pl.nextGrid s d - 1 : ℤ) : ℝ) < ((pl.z0 b d - 1 : ℤ) : ℝ) := by nlinarith
    exact_mod_cast this
  omega

/-- **Exact parity-overtake grid identity (`nextGrid_sub_r_eq_pred`):**
under `(fecK - 1) * blkHi < tickLo`, whenever `capAt(s) + split * rtt ≤ u_{nextGrid s - 1}` and
`1 ≤ r < fecK` (`r ≤ s`), block `s - r` satisfies `nextGrid (s - r) d = nextGrid s d - 1`. -/
theorem nextGrid_sub_r_eq_pred {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (htick : 0 < p.tick)
    (hj : j ≠ m.sender) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    {s r : ℕ} (hr1 : 1 ≤ r) (hrk : r < (p.fecK : ℕ)) (hrs : r ≤ s)
    (hcap_le : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
      + d.split m.sender j * f.roundTrip m.sender j
      ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)) :
    pl.nextGrid (s - r) d = pl.nextGrid s d - 1 := by
  have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hle_pred : pl.nextGrid (s - r) d ≤ pl.nextGrid s d - 1 := by
    have hbr := (pl.nextGrid_bracket htick hj hd hsh (s - r)).1
    have hcap_sr : d.captureAt f ((s - r + 2) * m.devBlockSize none - 1)
        ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) := by
      have hsm_d : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      refine hsm_d.le_iff_le.1 ?_
      rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      have hle_n : (s - r + 2) * m.devBlockSize none - 1 ≤ (s + 1) * m.devBlockSize none - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le]
    have hr := hsm_j (lt_of_lt_of_le hbr (by linarith :
      d.captureAt f ((s - r + 2) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)))
    rw [hd.reading_timeOf, hd.reading_timeOf] at hr
    have hz : pl.nextGrid (s - r) d - 1 < pl.nextGrid s d - 1 := by
      have : ((pl.nextGrid (s - r) d - 1 : ℤ) : ℝ) < ((pl.nextGrid s d - 1 : ℤ) : ℝ) := by
        nlinarith
      exact_mod_cast this
    omega
  have hge_pred : pl.nextGrid s d - 1 ≤ pl.nextGrid (s - r) d := by
    have hbr_s := (pl.nextGrid_bracket htick hj hd hsh s).1
    have hbr_sr := (pl.nextGrid_bracket htick hj hd hsh (s - r)).2
    have hdiff_cap := (captureAt_blockEnd_diff_bounds hd (s₁ := s - r + 1) (s₂ := s + 1)
      (by omega)).2
    have hsub_eq : s + 1 - (s - r + 1) = r := by omega
    rw [hsub_eq] at hdiff_cap
    have hsr_add : s - r + 1 + 1 = s - r + 2 := by omega
    rw [hsr_add] at hdiff_cap
    have hstep_j : pl.tickLo
        ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
          - d.timeOf f j (((pl.nextGrid s d - 2 : ℤ) : ℝ) * p.tick) := by
      have hle_t : d.timeOf f j (((pl.nextGrid s d - 2 : ℤ) : ℝ) * p.tick)
          ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
        refine hsm_j.le_iff_le.1 ?_
        rw [hd.reading_timeOf, hd.reading_timeOf]; push_cast; linarith
      obtain ⟨_, hhi⟩ := WifiArqPlan.hostClock_diff_bounds (f := f) hd j hle_t
      rw [hd.reading_timeOf, hd.reading_timeOf] at hhi
      have hsub : ((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick
          - ((pl.nextGrid s d - 2 : ℤ) : ℝ) * p.tick = p.tick := by push_cast; ring
      rw [hsub] at hhi
      have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsc := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-m.clockTolerance)).le
      rw [← mul_assoc, hexp, one_mul] at hsc; exact hsc
    have hr_le : (r : ℝ) * blkHi m ≤ (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * blkHi m := by
      have hblk_nn : 0 ≤ blkHi m :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ (p.fecK : ℕ) - 1)) hblk_nn
    have hdiff_cap' : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
        - d.captureAt f ((s - r + 2) * m.devBlockSize none - 1) ≤ (r : ℝ) * blkHi m := by
      have hmul : (r : ℝ) * blkHi m
          = Real.exp m.clockTolerance * ((r : ℝ) * (m.devBlockSize none : ℝ) / m.rate) := by
        unfold blkHi; ring
      simpa [hmul] using hdiff_cap
    have hlt_t : d.timeOf f j (((pl.nextGrid s d - 2 : ℤ) : ℝ) * p.tick)
        < d.timeOf f j ((pl.nextGrid (s - r) d : ℝ) * p.tick) := by
      linarith [cp.hfec_blk_lt_tick]
    have hr := hsm_j hlt_t
    rw [hd.reading_timeOf, hd.reading_timeOf] at hr
    have hz : pl.nextGrid s d - 2 < pl.nextGrid (s - r) d := by
      have : ((pl.nextGrid s d - 2 : ℤ) : ℝ) < (pl.nextGrid (s - r) d : ℝ) := by nlinarith
      exact_mod_cast this
    omega
  omega

/-- **Unique parity-overtake block per tick (`parity_unique_per_tick`):**
at most one block `s : ℕ` can satisfy `capAt(s) + split * rtt ≤ u_z < capAt(s + 1) + split * rtt`
(i.e. `nextGrid s = z + 1` and `capAt(s) + split * rtt ≤ u_z`). -/
theorem parity_unique_per_tick {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) {z : ℤ} {s₁ s₂ : ℕ}
    (h1_g : pl.nextGrid s₁ d = z + 1)
    (h1_c : d.captureAt f ((s₁ + 1) * m.devBlockSize none - 1)
      + d.split m.sender j * f.roundTrip m.sender j ≤ d.timeOf f j ((z : ℝ) * p.tick))
    (h2_g : pl.nextGrid s₂ d = z + 1)
    (h2_c : d.captureAt f ((s₂ + 1) * m.devBlockSize none - 1)
      + d.split m.sender j * f.roundTrip m.sender j ≤ d.timeOf f j ((z : ℝ) * p.tick)) :
    s₁ = s₂ := by
  by_contra hne
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this h2_g h2_c h1_g h1_c (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hbr := (pl.nextGrid_bracket htick hj hd hsh s₁).1
  rw [h1_g, add_sub_cancel_right] at hbr
  have hcap_le : d.captureAt f ((s₁ + 2) * m.devBlockSize none - 1)
      ≤ d.captureAt f ((s₂ + 1) * m.devBlockSize none - 1) := by
    have hsm_d : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm_d.le_iff_le.1 ?_
    rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    have hle_n : (s₁ + 2) * m.devBlockSize none - 1 ≤ (s₂ + 1) * m.devBlockSize none - 1 :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le]
  linarith

/-- Trigger-lead block-count cap `N_trig_init := ⌊(D_trig + blkHi1) / blkLo⌋`. -/
def N_trig_init {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) : ℕ :=
  Nat.floor ((pl.D_trig + blkHi1 m) / pl.blkLo)

/-- **Deterministic bound on pre-busy-period `U_init` blocks (`U_pre_boundary_card_le`):**
for any finset `S` of kept blocks `s` satisfying `nextGrid s ≤ z_prev` and
`(sTrig_prev ≤ s ∨ u_{z_prev} ≤ handed s)`, `S.card ≤ N_trig_init pl + (m.captureBuffer - 1)`. -/
theorem U_pre_boundary_card_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    {w : World H R} {b : ℕ} {d : Draw H R} (hB : Builds m f d w) (hd : d.Regular f)
    (hsh : d.Shaped f) {k_prev : ℤ} {S : Finset ℕ}
    (hS_kept : ∀ s ∈ S, w.source.kept s = true)
    (hS_grid : ∀ s ∈ S, pl.nextGrid s d ≤ pl.z0 b d + k_prev)
    (hS_hold : ∀ s ∈ S, pl.sTrig b k_prev d ≤ s ∨ pl.gridTime b k_prev d ≤ w.source.handed s) :
    S.card ≤ N_trig_init pl + (m.captureBuffer - 1) := by
  classical
  have hblk_pos : 0 < pl.blkLo :=
    mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
  have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hsm_d : StrictMono (d.deviceReading f none) :=
    clockAdvance_strictMono (hd.device_continuous none)
  set uprev : Time := pl.gridTime b k_prev d
  have huprev_eq : uprev = d.timeOf f j (((pl.z0 b d + k_prev : ℤ) : ℝ) * p.tick) := by
    dsimp only [uprev, WifiArqPlan.gridTime]; exact Draw.timeOfM_eq hd j _
  have hcap_le_uprev : ∀ s ∈ S, d.captureAt f ((s + 2) * m.devBlockSize none - 1) ≤ uprev := by
    intro s hs
    have hbr := (pl.nextGrid_bracket htick hj hd hsh s).2
    have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have hle_t : d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick) ≤ uprev := by
      rw [huprev_eq]; refine hsm_j.le_iff_le.1 ?_
      rw [hd.reading_timeOf, hd.reading_timeOf]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_grid s hs) htick.le
    linarith
  let S₁ := S.filter fun s => pl.sTrig b k_prev d ≤ s
  let S₂ := S.filter fun s => uprev ≤ w.source.handed s
  have hsub : S ⊆ S₁ ∪ S₂ := fun s hs => by
    rcases hS_hold s hs with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, h2⟩)
  -- Bound `S₁.card ≤ N_trig_init pl`:
  have hS1_le : S₁.card ≤ N_trig_init pl := by
    set st := pl.sTrig b k_prev d
    have huprev_ub : uprev ≤ d.captureAt f ((st + 1) * m.devBlockSize none - 1)
        + pl.D_trig + blkHi1 m := by
      have hst_eq : st = blockCountAtM f d (uprev - pl.D_trig) - 1 := rfl
      by_cases hpos : 1 ≤ blockCountAtM f d (uprev - pl.D_trig)
      · have hb := (blockCountAtM_pred_bounds hd hpos).2
        rw [← hst_eq] at hb
        unfold blkHi1; linarith
      · have hbc0 : blockCountAtM f d (uprev - pl.D_trig) = 0 := by omega
        have hst0 : st = 0 := by omega
        rw [hst0, zero_add, one_mul]
        set t0 := d.timeOf f m.sender f.captureStart
        set bs := m.devBlockSize none
        have hbs : (0 : ℝ) < (bs : ℝ) := by exact_mod_cast m.devBlockSize_pos none
        set φ := (d.deviceReading f none (uprev - pl.D_trig) - d.deviceReading f none t0)
          * m.rate / (bs : ℝ)
        have hfl0 : Nat.floor φ = 0 := by
          have : blockCountAtM f d (uprev - pl.D_trig) = Nat.floor φ := by
            unfold blockCountAtM
            rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
          omega
        have hφ_lt1 : φ < 1 := by
          by_contra hge; push Not at hge
          have : 1 ≤ Nat.floor φ := Nat.le_floor (by simpa using hge)
          omega
        have hdr_lt : d.deviceReading f none (uprev - pl.D_trig)
            < d.deviceReading f none (d.captureAt f bs) := by
          rw [deviceReading_captureAt hd]
          have h1 := (div_lt_iff₀ hbs).1 hφ_lt1
          have h2 : d.deviceReading f none (uprev - pl.D_trig) - d.deviceReading f none t0
              < (bs : ℝ) / m.rate := by
            exact (lt_div_iff₀ m.rate_pos).2 (by linarith)
          linarith
        have hu_lt : uprev - pl.D_trig < d.captureAt f bs := hsm_d.lt_iff_lt.1 hdr_lt
        have hcap_le : d.captureAt f (bs - 1) ≤ d.captureAt f bs := by
          refine hsm_d.le_iff_le.1 ?_
          rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
          have : ((bs - 1 : ℕ) : ℝ) / m.rate ≤ (bs : ℝ) / m.rate :=
            div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le bs 1)) m.rate_pos.le
          linarith
        have hdiff := (deviceReading_diff_bounds hd none hcap_le).1
        rw [deviceReading_captureAt hd, deviceReading_captureAt hd] at hdiff
        have h1bs : 1 ≤ bs := m.devBlockSize_pos none
        have hsub_dr : ((bs : ℝ) / m.rate) - (((bs - 1 : ℕ) : ℝ) / m.rate) = 1 / m.rate := by
          rw [← sub_div, Nat.cast_sub h1bs, Nat.cast_one]; ring
        have hdiff' : Real.exp (-m.clockTolerance) * (d.captureAt f bs - d.captureAt f (bs - 1))
            ≤ 1 / m.rate := by linarith
        have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hsc := mul_le_mul_of_nonneg_left hdiff' (Real.exp_pos m.clockTolerance).le
        rw [← mul_assoc, hexp, one_mul] at hsc
        have h1_le_bs1 : (1 : ℝ) / m.rate ≤ ((bs + 1 : ℕ) : ℝ) / m.rate :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ bs + 1)) m.rate_pos.le
        have hsc2 := mul_le_mul_of_nonneg_left h1_le_bs1 (Real.exp_pos m.clockTolerance).le
        unfold blkHi1; linarith
    have hsub_ico : S₁ ⊆ Finset.Ico st (st + N_trig_init pl) := by
      intro s hs
      have hge : st ≤ s := (Finset.mem_filter.1 hs).2
      have hcap_s := hcap_le_uprev s (Finset.mem_filter.1 hs).1
      have hdiff := (captureAt_blockEnd_diff_bounds hd (s₁ := st) (s₂ := s + 1) (by omega)).1
      have hmul : ((s + 1 - st : ℕ) : ℝ) * pl.blkLo
          = Real.exp (-m.clockTolerance)
            * (((s + 1 - st : ℕ) : ℝ) * (m.devBlockSize none : ℝ) / m.rate) := by
        unfold WifiArqPlan.blkLo; ring
      rw [← hmul] at hdiff
      have hle_div : ((s + 1 - st : ℕ) : ℝ) ≤ (pl.D_trig + blkHi1 m) / pl.blkLo :=
        (le_div_iff₀ hblk_pos).2 (by linarith)
      have hle_nat : s + 1 - st ≤ N_trig_init pl := Nat.le_floor hle_div
      exact Finset.mem_Ico.2 ⟨hge, by omega⟩
    exact (Finset.card_le_card hsub_ico).trans (by rw [Nat.card_Ico]; omega)
  -- Bound `S₂.card ≤ m.captureBuffer - 1`:
  have hS2_le : S₂.card ≤ m.captureBuffer - 1 := by
    by_cases hne : S₂.Nonempty
    · let s_min := S₂.min' hne
      have hsmin_mem : s_min ∈ S₂ := Finset.min'_mem S₂ hne
      have hsmin_S : s_min ∈ S := (Finset.mem_filter.1 hsmin_mem).1
      have hsmin_hand : uprev ≤ w.source.handed s_min := (Finset.mem_filter.1 hsmin_mem).2
      have hkept_min := (hB.toDevices.capture_kept s_min).1 (hS_kept s_min hsmin_S)
      rw [hB.toDevices.capture_first, devices_capture_eq_captureAt hB.toDevices hd] at hkept_min
      have hsub_ico : S₂ ⊆ Finset.Ico s_min (s_min + (m.captureBuffer - 1)) := by
        intro s hs
        have hge : s_min ≤ s := Finset.min'_le S₂ s hs
        have hcap_s := hcap_le_uprev s (Finset.mem_filter.1 hs).1
        have hlt_cap : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
            < d.captureAt f ((s_min + m.captureBuffer) * m.devBlockSize none) := by linarith
        have hr := hsm_d hlt_cap
        rw [deviceReading_captureAt hd, deviceReading_captureAt hd] at hr
        have hlt_n : (s + 2) * m.devBlockSize none - 1
            < (s_min + m.captureBuffer) * m.devBlockSize none := by
          have hdiv_lt : (((s + 2) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
              < (((s_min + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
            linarith
          have : (((s + 2) * m.devBlockSize none - 1 : ℕ) : ℝ)
              < (((s_min + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) :=
            (div_lt_div_iff_of_pos_right m.rate_pos).1 hdiv_lt
          exact_mod_cast this
        have hbs := m.devBlockSize_pos none
        have hlt_s : s < s_min + (m.captureBuffer - 1) := by
          by_contra hge2; push Not at hge2
          have hcb := m.captureBuffer_pos
          have h1 : s_min + m.captureBuffer ≤ s + 1 := by omega
          have h2 : (s_min + m.captureBuffer) * m.devBlockSize none
              ≤ (s + 1) * m.devBlockSize none := Nat.mul_le_mul_right _ h1
          have h3 : (s + 1) * m.devBlockSize none ≤ (s + 2) * m.devBlockSize none - 1 := by
            have hmul : (s + 2) * m.devBlockSize none
                = (s + 1) * m.devBlockSize none + m.devBlockSize none := by ring
            omega
          omega
        exact Finset.mem_Ico.2 ⟨hge, hlt_s⟩
      exact (Finset.card_le_card hsub_ico).trans (by rw [Nat.card_Ico]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS1_le hS2_le))

/-- **Unified forward block-delivery failure split (`block_fail_cases`):**
for any block `s` and deadline `t_dead` with `t_lo ≤ capAt(s)` and `capAt(s) + τ_can ≤ t_dead`,
under the deterministic `.audioFresh` lane-room inequalities of `canSend_of_kept`, any block `s`
that fails delivery before `t_dead` triggers at least one of:
1. capture device-jitter excess `capAt(s) + τ_can < readyAtM f s d`,
2. a forward episode `¬ FwdEpFree f j d (readyAtM f s d)` at
   `readyAtM f s d ∈ [capAt(s), capAt(s) + τ_can]`,
3. a receiver host pause `hpj` active in `[t_dead - pl.Δ, t_dead]`, OR
4. `d.dropped` or forward redrawn + packet jitter reaching
   `t_dead - (capAt(s) + τ_can + split * rtt)` within `[t_lo, t_dead]`. -/
theorem block_fail_cases [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl)
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hB : Builds m f d w) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup)
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {N_fr : ℕ}
    (hmsg_fr : (m.captureBuffer + N_fr)
      + p.fecParities * ((m.captureBuffer + N_fr) / (p.fecK : ℕ) + 1)
      + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr_fr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames)
    (hN_fr : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N_fr + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {s : ℕ} {t_lo t_dead : Time}
    (hlo : t_lo ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1))
    (hdead : d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can ≤ t_dead)
    (hfail : ¬ CanSend (ToldConfig.ofTold m) p w la j s
      ∨ d.lost f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
      ∨ t_dead ≤ d.observed f m.sender j (w.source.handed s) (handoverNumber f p la j s d)) :
    let cap := d.captureAt f ((s + 1) * m.devBlockSize none - 1)
    let q := handoverNumber f p la j s d
    (cap + pl.τ_can < readyAtM f s d)
      ∨ (cap ≤ readyAtM f s d ∧ readyAtM f s d ≤ cap + pl.τ_can
          ∧ ¬ FwdEpFree f j d (readyAtM f s d))
      ∨ (∃ t, t_dead - pl.Δ ≤ t ∧ t ≤ t_dead ∧ 0 < backlogM (d.hostPaused j) t)
      ∨ (d.dropped m.sender j q = true
          ∨ ∃ t_tx t_own t_rx,
              t_lo ≤ t_tx ∧ t_tx ≤ t_dead
              ∧ t_lo ≤ t_own ∧ t_own ≤ t_dead
              ∧ t_lo ≤ t_rx ∧ t_rx ≤ t_dead
              ∧ t_dead - (cap + pl.τ_can + d.split m.sender j * f.roundTrip m.sender j)
                  ≤ d.txJitter m.sender t_tx + d.jitter m.sender j t_own
                    + d.rxJitter j t_rx + d.pktJitter m.sender j q) := by
  intro cap q
  have hd := hR.regular
  have hsh := hR.shaped
  have hcap_le_rd : cap ≤ readyAtM f s d := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  by_cases hdev : cap + pl.τ_can < readyAtM f s d
  · exact Or.inl hdev
  · push Not at hdev
    by_cases hfep : FwdEpFree f j d (readyAtM f s d)
    · -- Under `FwdEpFree` at `readyAtM f s d`, `hp0` vanishes so `handed s = readyAtM f s d`,
      -- block `s` is kept in capture buffer, hence `CanSend` holds deterministically!
      have hhand_eq : w.source.handed s = readyAtM f s d := by
        rw [handed_eq_handedAtM hB hex hd hsh s]
        change readyAtM f s d + backlogM (d.hostPaused m.sender) (readyAtM f s d) = readyAtM f s d
        rw [hfep.1, add_zero]
      have hkept : w.source.kept s = true := by
        rw [hB.toDevices.capture_kept s, hB.toDevices.capture_first,
          devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
        have hcb := m.captureBuffer_pos
        have hbs := m.devBlockSize_pos none
        have h1 : (s + 1) * m.devBlockSize none - 1 < (s + m.captureBuffer) * m.devBlockSize none
            := by
          have : (s + 1) * m.devBlockSize none ≤ (s + m.captureBuffer) * m.devBlockSize none :=
            Nat.mul_le_mul_right _ (by omega)
          have hpos : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s) hbs
          omega
        have hdev_diff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
          (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
        have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
            ≤ (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
              - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
          rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
          refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
          have hmul : (m.captureBuffer - 1) * m.devBlockSize none
              = (s + m.captureBuffer) * m.devBlockSize none - (s + 1) * m.devBlockSize none := by
            rw [← Nat.sub_mul]; congr 1; omega
          omega
        have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
        have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
            = Real.exp (-m.clockTolerance)
              * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
          unfold WifiArqPlan.blkLo; ring
        have hcap_lt : cap + pl.τ_can < d.captureAt f ((s + m.captureBuffer) * m.devBlockSize none)
            := by
          unfold cap Draw.captureAt at *
          linarith [cp.hτ_lt_capBuf]
        linarith
      have hcan : CanSend (ToldConfig.ofTold m) p w la j s :=
        canSend_of_kept hB hex hd hsh p hnodup la j hkept hmsg_fr hfr_fr hN_fr
      obtain ⟨-, -, hlost_iff, harr_clean, hrch_clean⟩ := fwd_clean_delivery hsh hfep q
      rcases hfail with hncan | hlost | hobs_ge
      · exact absurd hcan hncan
      · right; right; right; left
        rw [hhand_eq] at hlost; exact hlost_iff.1 hlost
      · rw [hhand_eq] at hobs_ge
        set rd := readyAtM f s d
        set arr := d.arrivesAtRx f m.sender j rd q
        set rch := d.reaches f m.sender j rd q
        by_cases hrch_lt : rch < t_dead
        · -- `rch < t_dead ≤ obs = rch + backlogM hpj rch` → `hpj` active in `[t_dead - Δ, t_dead]`!
          right; right; left
          have hobs_eq : d.observed f m.sender j rd q = rch + backlogM (d.hostPaused j) rch := by
            unfold Draw.observed
            rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
          have hpos_hpj : 0 < backlogM (d.hostPaused j) rch := by linarith
          exact exists_backlogM_pos_in_Icc_of_add_gt (hsh.hostPaused_monotone j)
            (hsh.hostPaused_right j) (hd.hostPaused_tame j) hpos_hpj
            (by linarith [pl.hΔ_pos]) hrch_lt.le (by linarith [pl.hΔ_pos])
        · -- `t_dead ≤ rch`: pure forward redrawn + packet jitter!
          push Not at hrch_lt
          right; right; right; right
          have hrd_lo : t_lo ≤ rd := hlo.trans hcap_le_rd
          have hrd_hi : rd ≤ t_dead := hdev.trans hdead
          have htx0 : 0 ≤ d.txJitter m.sender rd := by
            unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
          have hown0 : 0 ≤ d.jitter m.sender j rd := by
            unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
          have harr_ge : rd ≤ arr := by
            rw [harr_clean]
            linarith [mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le,
              hd.pktJitter_nonneg m.sender j q]
          by_cases harr_le : arr ≤ t_dead
          · refine ⟨rd, rd, arr, hrd_lo, hrd_hi, hrd_lo, hrd_hi, hrd_lo.trans harr_ge, harr_le, ?_⟩
            linarith [harr_clean, hrch_clean]
          · push Not at harr_le
            refine ⟨rd, rd, t_dead, hrd_lo, hrd_hi, hrd_lo, hrd_hi, hrd_lo.trans hrd_hi, le_rfl, ?_⟩
            have hrx0 : 0 ≤ d.rxJitter j t_dead := by
              unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
            linarith [harr_clean]
    · exact Or.inr (Or.inl ⟨hcap_le_rd, hdev, hfep⟩)

end UDecomposition

end Unisono.Solutions.Adaptive
