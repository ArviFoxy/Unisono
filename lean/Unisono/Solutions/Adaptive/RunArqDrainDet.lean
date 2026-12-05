/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrain
public import Unisono.Solutions.Adaptive.RunArqDeliveryBound
public import Unisono.Solutions.Adaptive.LaneRoom

/-!
# Deterministic Paced-ARQ Conservation & `ChosenMessage` Slot Primitives

Supplies the deterministic and `ChosenMessages` infrastructure for `RunArqDrainRun`:

* **Section 1 — Backlog Subadditivity & Scaled-Storm Clearing Identities:**
  - `backlog_add_le`: `backlog X t + backlog Y t ≤ backlog (X + Y) t` for monotone `X, Y`.
  - `backlog_scaled_shift_le`: for `0 ≤ c < 1` and `s ≤ t`,
    `s + backlog A s + c * backlog C s ≤ t + (1 - c) * backlog (A / (1 - c)) t + c * backlog C t`,
    preventing reverse-link storm reordering past clean clearing times without degrading the
    dominant exponent.
* **Section 2 — Combinatorial Conservation & Paced-ARQ Batch/Cooldown Structure:**
  - `arq_burst_conservation`: `B * R.card ≤ c_dup * U.card + W.card` for `B`-sized bursts into
    pool `U` with wasted pairs `W` and per-block non-wasted multiplicity cap `c_dup`.
  - `retx_emitted_lt_batch_implies_cooldown`: at any `arqPaced = true` feedback step on
    `cfg.sender`, emitting `< p.arqBatchCap` blocks implies every non-emitted fresh missing block
    was on `retxCooldown`.
  - `exists_paced_retx_in_window`: whenever `arqPaced = false` at a feedback arrival on
    `cfg.sender`, an earlier `.audioRetx` burst fired within sender-clock distance `< 3 * tick / 4`.
  - `card_spaced_timestamps_le`: at most `c` timestamps spaced by `≥ δ` fit in `[lo, lo + D]`.
* **Section 3 — `SendRuleAtSlot` & `retxSlotMessage` (`ChosenMessages`):**
  - `retxAnyContent`: measurable content predicate for any `.audioRetx` retransmission symbol.
  - `SendRuleAtSlot`: restricts `SendRule.hit` to a fixed emission slot `(ofLex t).2 = slot`,
    yielding pairwise disjoint `ChosenMessage`s across `(window, slot)` pairs and sub-product
    probability bounds (`measure_retxSlot_subproduct_le`). -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Backlog Subadditivity & Scaled-Storm Clearing Identities -/

section BacklogIdentities

/-- **Backlog subadditivity (`backlog_add_le`):** for monotone `X, Y` with bounded sum backlog at
`t`, `backlog X t + backlog Y t ≤ backlog (fun u => X u + Y u) t`. -/
theorem backlog_add_le {X Y : Time → ℝ} (hX : Monotone X) (hY : Monotone Y) {t : Time}
    (hbdd : BddAbove {x | ∃ s ≤ t, x = (X t + Y t) - (X s + Y s) - (t - s)}) :
    GenerativeWorld.backlog X t + GenerativeWorld.backlog Y t
      ≤ GenerativeWorld.backlog (fun u => X u + Y u) t := by
  have hneX : {x | ∃ s ≤ t, x = X t - X s - (t - s)}.Nonempty := ⟨0, t, le_rfl, by simp⟩
  have hneY : {x | ∃ s ≤ t, x = Y t - Y s - (t - s)}.Nonempty := ⟨0, t, le_rfl, by simp⟩
  have hpair : ∀ a ≤ t, ∀ b ≤ t,
      (X t - X a - (t - a)) + (Y t - Y b - (t - b))
        ≤ GenerativeWorld.backlog (fun u => X u + Y u) t := by
    intro a ha b hb
    let c := min a b
    have hc : c ≤ t := le_trans (min_le_left a b) ha
    have hXa : X c ≤ X a := hX (min_le_left a b)
    have hYb : Y c ≤ Y b := hY (min_le_right a b)
    have htc : t - c ≤ (t - a) + (t - b) := by
      rcases le_total a b with hab | hba
      · rw [show c = a from min_eq_left hab]; linarith
      · rw [show c = b from min_eq_right hba]; linarith
    have hsup : (X t + Y t) - (X c + Y c) - (t - c)
        ≤ GenerativeWorld.backlog (fun u => X u + Y u) t :=
      le_csSup hbdd ⟨c, hc, rfl⟩
    linarith
  have h1 : ∀ a ≤ t,
      (X t - X a - (t - a)) + GenerativeWorld.backlog Y t
        ≤ GenerativeWorld.backlog (fun u => X u + Y u) t := by
    intro a ha
    have hYle : GenerativeWorld.backlog Y t
        ≤ GenerativeWorld.backlog (fun u => X u + Y u) t - (X t - X a - (t - a)) := by
      refine csSup_le hneY ?_
      rintro y ⟨b, hb, rfl⟩
      linarith [hpair a ha b hb]
    linarith
  have hXle : GenerativeWorld.backlog X t
      ≤ GenerativeWorld.backlog (fun u => X u + Y u) t - GenerativeWorld.backlog Y t := by
    refine csSup_le hneX ?_
    rintro x ⟨a, ha, rfl⟩
    linarith [h1 a ha]
  linarith

/-- **Scaled-storm clearing identity (`backlog_scaled_shift_le`):** for monotone `A, C`,
`0 ≤ c < 1`, and `s ≤ t`,
`s + backlog A s + c * backlog C s ≤ t + (1 - c) * backlog (fun u => A u / (1 - c)) t
  + c * backlog C t`.
Eliminates cross-process storm reordering past `t` while preserving `C`'s exact coupling scale
`c` (e.g. `c = 1/5` for `clusteredWifi` `channelStorm`). -/
theorem backlog_scaled_shift_le {A C : Time → ℝ} (hA : Monotone A) (hC : Monotone C)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {s t : Time} (hst : s ≤ t)
    (hbA : BddAbove {x | ∃ a ≤ t, x = A t / (1 - c) - A a / (1 - c) - (t - a)})
    (hbC : BddAbove {x | ∃ b ≤ t, x = C t - C b - (t - b)}) :
    s + GenerativeWorld.backlog A s + c * GenerativeWorld.backlog C s
      ≤ t + (1 - c) * GenerativeWorld.backlog (fun u => A u / (1 - c)) t
          + c * GenerativeWorld.backlog C t := by
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  have hneA : {x | ∃ a ≤ s, x = A s - A a - (s - a)}.Nonempty := ⟨0, s, le_rfl, by simp⟩
  have hneC : {x | ∃ b ≤ s, x = C s - C b - (s - b)}.Nonempty := ⟨0, s, le_rfl, by simp⟩
  set R : ℝ := t + (1 - c) * GenerativeWorld.backlog (fun u => A u / (1 - c)) t
      + c * GenerativeWorld.backlog C t with hR
  have hpair : ∀ a ≤ s, ∀ b ≤ s,
      s + (A s - A a - (s - a)) + c * (C s - C b - (s - b)) ≤ R := by
    intro a ha b hb
    have hAt : A s ≤ A t := hA hst
    have hCt : C s ≤ C t := hC hst
    have hsupA : A t / (1 - c) - A a / (1 - c) - (t - a)
        ≤ GenerativeWorld.backlog (fun u => A u / (1 - c)) t :=
      le_csSup hbA ⟨a, ha.trans hst, rfl⟩
    have hsupA' : A t - A a - (1 - c) * (t - a)
        ≤ (1 - c) * GenerativeWorld.backlog (fun u => A u / (1 - c)) t := by
      have hmul := mul_le_mul_of_nonneg_left hsupA h1c.le
      have hlhs : (1 - c) * (A t / (1 - c) - A a / (1 - c) - (t - a))
          = A t - A a - (1 - c) * (t - a) := by
        field_simp [h1c.ne']
      linarith
    have hsupC : C t - C b - (t - b) ≤ GenerativeWorld.backlog C t :=
      le_csSup hbC ⟨b, hb.trans hst, rfl⟩
    have hsupC' : c * (C t - C b - (t - b)) ≤ c * GenerativeWorld.backlog C t :=
      mul_le_mul_of_nonneg_left hsupC hc0
    have hcsa : 0 ≤ c * (s - a) := mul_nonneg hc0 (sub_nonneg.2 ha)
    have hident : s + (A s - A a - (s - a)) + c * (C s - C b - (s - b))
        = t + (A s - A a - (1 - c) * (t - a)) + c * (C s - C b - (t - b)) - c * (s - a) := by
      ring
    rw [hident, hR]
    nlinarith
  have h1 : ∀ a ≤ s, s + (A s - A a - (s - a)) + c * GenerativeWorld.backlog C s ≤ R := by
    intro a ha
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · simp only [zero_mul, add_zero]
      have h0 := hpair a ha s le_rfl
      simpa using h0
    · have hCle : GenerativeWorld.backlog C s ≤ (R - s - (A s - A a - (s - a))) / c := by
        refine csSup_le hneC ?_
        rintro y ⟨b, hb, rfl⟩
        rw [le_div_iff₀ hcpos]
        linarith [hpair a ha b hb]
      have := (le_div_iff₀ hcpos).1 hCle
      linarith
  have hAle : GenerativeWorld.backlog A s ≤ R - s - c * GenerativeWorld.backlog C s := by
    refine csSup_le hneA ?_
    rintro x ⟨a, ha, rfl⟩
    linarith [h1 a ha]
  linarith

end BacklogIdentities

/-! ## Section 2 — Combinatorial Conservation & Paced-ARQ Batch/Cooldown Structure -/

section ConservationAndPacing

/-- **Paced-ARQ combinatorial conservation (`arq_burst_conservation`):**
if each burst `r ∈ R_good` emits a set `S r ⊆ U` of `B` distinct blocks, and each block `s ∈ U`
appears non-wasted (`(r, s) ∉ W`) in at most `c_dup` bursts `r ∈ R_good`, then
`B * R_good.card ≤ c_dup * U.card + W.card`. -/
theorem arq_burst_conservation {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {R_good : Finset ι} {U : Finset α} {S : ι → Finset α} {W : Finset (ι × α)} {B c_dup : ℕ}
    (hcard : ∀ r ∈ R_good, (S r).card = B)
    (hsub : ∀ r ∈ R_good, S r ⊆ U)
    (hdup : ∀ s ∈ U, (R_good.filter fun r => s ∈ S r ∧ (r, s) ∉ W).card ≤ c_dup) :
    B * R_good.card ≤ c_dup * U.card + W.card := by
  let P : Finset (ι × α) := R_good.biUnion fun r => (S r).image fun s => (r, s)
  have hP_card : P.card = B * R_good.card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ r ∈ R_good, ((S r).image fun s => (r, s)).card = B := fun r hr => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hcard r hr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.2 fun x hx₁ hx₂ => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hx₂
      exact hne (Prod.mk.inj heq).1.symm
  let P_good := P \ W
  let P_bad := P ∩ W
  have hsplit : P.card = P_good.card + P_bad.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x hx1 hx2 =>
      (Finset.mem_sdiff.1 hx1).2 (Finset.mem_inter.1 hx2).2), Finset.sdiff_union_inter]
  have hbad_le : P_bad.card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
  have hgood_le : P_good.card ≤ c_dup * U.card := by
    have hcov : P_good ⊆ U.biUnion fun s =>
        (R_good.filter fun r => s ∈ S r ∧ (r, s) ∉ W).image fun r => (r, s) := by
      intro x hx
      obtain ⟨hxP, hxW⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.1 hxP
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hxr
      refine Finset.mem_biUnion.2 ⟨s, hsub r hr hs, Finset.mem_image.2 ⟨r, ?_, rfl⟩⟩
      exact Finset.mem_filter.2 ⟨hr, hs, hxW⟩
    calc P_good.card
        ≤ (U.biUnion fun s =>
            (R_good.filter fun r => s ∈ S r ∧ (r, s) ∉ W).image fun r => (r, s)).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ s ∈ U, ((R_good.filter fun r => s ∈ S r ∧ (r, s) ∉ W).image fun r => (r, s)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ U, c_dup := Finset.sum_le_sum fun s hs => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          exact hdup s hs
      _ = c_dup * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Spaced timestamps bound (`card_spaced_timestamps_le`):** if a finite set `T : Finset ℝ` lies
in `[lo, lo + D]` with `0 < δ`, `D < c * δ`, and every two distinct elements of `T` differ by
at least `δ`, then `T.card ≤ c`. -/
theorem card_spaced_timestamps_le {T : Finset ℝ} {lo D δ : ℝ} {c : ℕ} (hδ : 0 < δ)
    (hD : D < (c : ℝ) * δ)
    (hmem : ∀ t ∈ T, lo ≤ t ∧ t ≤ lo + D)
    (hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ < t₂ → δ ≤ t₂ - t₁) :
    T.card ≤ c := by
  let L := T.sort (· ≤ ·)
  have hlen : L.length = T.card := Finset.length_sort _
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict : L.Pairwise (fun a b => a + δ ≤ b) := by
    refine (hsorted.and hnd).imp_of_mem fun {a b} ha hb ⟨hle, hne⟩ => ?_
    have ha' : a ∈ T := (Finset.mem_sort _).1 ha
    have hb' : b ∈ T := (Finset.mem_sort _).1 hb
    linarith [hsep a ha' b hb' (lt_of_le_of_ne hle hne)]
  have hspan : ∀ (l : List ℝ), l.Pairwise (fun a b => a + δ ≤ b) →
      ∀ (a : ℝ), (∀ x ∈ l, a ≤ x ∧ x ≤ lo + D) →
      l ≠ [] → ((l.length - 1 : ℕ) : ℝ) * δ ≤ (lo + D) - a := by
    intro l
    induction l with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons x xs ih =>
      intro hpw a hax _
      cases xs with
      | nil =>
        simp only [List.length_singleton, Nat.sub_self, CharP.cast_eq_zero, zero_mul]
        have hx := hax x List.mem_cons_self
        linarith
      | cons y ys =>
        obtain ⟨hxy, hpw'⟩ := List.pairwise_cons.1 hpw
        have hx := hax x List.mem_cons_self
        have hrec := ih hpw' (x + δ) (fun z hz =>
          ⟨hxy z hz, (hax z (List.mem_cons_of_mem x hz)).2⟩) (List.cons_ne_nil y ys)
        simp only [List.length_cons, Nat.add_sub_cancel] at hrec ⊢
        push_cast at hrec ⊢
        linarith
  by_cases hne : L = []
  · rw [← hlen, hne, List.length_nil]; exact Nat.zero_le c
  · have hsp := hspan L hstrict lo (fun x hx => hmem x ((Finset.mem_sort _).1 hx)) hne
    rw [hlen] at hsp
    have hlt : ((T.card - 1 : ℕ) : ℝ) * δ < (c : ℝ) * δ := by linarith
    have hnat : T.card - 1 < c := by
      exact_mod_cast (mul_lt_mul_iff_left₀ hδ).1 hlt
    have hpos : 0 < T.card := by
      rw [← hlen]; exact List.length_pos_iff.2 hne
    omega

variable {H : Type} {R : ℕ} [DecidableEq H]

private theorem foldl_retransmissionStep_eq_of_ge (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      p.arqBatchCap ≤ acc.1.length →
      (q.foldl (retransmissionStep cfg p st origin now) acc).1 = acc.1
  | [], _, _ => rfl
  | s :: q, acc, hge => by
    rw [List.foldl_cons]
    have hs : retransmissionStep cfg p st origin now acc s = acc := by
      unfold retransmissionStep
      rw [ite_eq_right fun h => absurd h.1 (not_lt.2 hge)]
    rw [hs]
    exact foldl_retransmissionStep_eq_of_ge cfg p st origin now q acc hge

private theorem foldl_retransmissionStep_full_or_cooldown (cfg : ToldConfig H R ℝ)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (origin : H) (now : ℝ) :
    ∀ (q : List ℕ), q.Nodup →
      ∀ (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        acc.1.length ≤ p.arqBatchCap →
        let out := q.foldl (retransmissionStep cfg p st origin now) acc
        out.1.length = p.arqBatchCap
          ∨ ∀ s ∈ q, (∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) →
              s ∈ out.1.map retxSeqOf
                ∨ onRetxCooldown p.retxCooldown acc.2 now s = true
  | [], _, acc, _ => Or.inr fun _ h => absurd h List.not_mem_nil
  | s :: q, hnd, acc, hacc_le => by
    obtain ⟨hsq, hndq⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons]
    by_cases hlen_acc : acc.1.length < p.arqBatchCap
    · have hstep_le : (retransmissionStep cfg p st origin now acc s).1.length ≤ p.arqBatchCap := by
        unfold retransmissionStep
        split_ifs
        · cases st.cache.find? _ with
          | none => exact hacc_le
          | some _ => simp only [List.length_append, List.length_singleton]; omega
        · exact hacc_le
      rcases foldl_retransmissionStep_full_or_cooldown cfg p st origin now q hndq
          (retransmissionStep cfg p st origin now acc s) hstep_le with hfull | hall
      · exact Or.inl hfull
      · right
        intro u hu hfresh
        rcases List.mem_cons.1 hu with rfl | huq
        · by_cases hcool : onRetxCooldown p.retxCooldown acc.2 now u = true
          · exact Or.inr hcool
          · left
            have hcf : onRetxCooldown p.retxCooldown acc.2 now u = false :=
              Bool.eq_false_iff.2 hcool
            have hcond : acc.1.length < p.arqBatchCap
                ∧ (!onRetxCooldown p.retxCooldown acc.2 now u) = true := ⟨hlen_acc, by simp [hcf]⟩
            obtain ⟨e, he, he1, he2⟩ := hfresh
            have hfind_ne : (st.cache.find? fun x => decide (x.1 = u ∧ now - x.2.2.1 ≤ p.maxLat))
                ≠ none := by
              rw [ne_eq, List.find?_eq_none]
              push Not
              exact ⟨e, he, by simp [he1, he2]⟩
            cases hf : st.cache.find? (fun x => decide (x.1 = u ∧ now - x.2.2.1 ≤ p.maxLat)) with
            | none => exact absurd hf hfind_ne
            | some x =>
              have hx1 : x.1 = u := by
                have := List.find?_some hf; simp only [decide_eq_true_eq] at this; exact this.1
              obtain ⟨L, hL, -⟩ := foldl_retransmissionStep_append cfg p st origin now q
                (retransmissionStep cfg p st origin now acc u)
              rw [hL, List.map_append]
              refine List.mem_append_left _ ?_
              unfold retransmissionStep
              rw [ite_eq_left hcond, hf, List.map_append, List.map_singleton]
              exact List.mem_append_right _ (by simp [retxSeqOf, hx1])
        · rcases hall u huq hfresh with hmem | hcool'
          · exact Or.inl hmem
          · right
            have hne : s ≠ u := fun h => hsq (h ▸ huq)
            by_contra hnc
            have hcf : onRetxCooldown p.retxCooldown acc.2 now u = false :=
              Bool.eq_false_iff.2 hnc
            have hcf' := onRetxCooldown_retransmissionStep_of_ne cfg p st origin now acc hne hcf
            rw [hcf'] at hcool'
            exact Bool.noConfusion hcool'
    · left
      have hge : p.arqBatchCap ≤ acc.1.length := not_lt.1 hlen_acc
      rw [← List.foldl_cons,
        foldl_retransmissionStep_eq_of_ge cfg p st origin now (s :: q) acc hge]
      exact le_antisymm hacc_le hge

/-- **Non-full batch implies all remaining fresh missing blocks are on cooldown**
(`retx_emitted_lt_batch_implies_cooldown`): when `cfg.sender` handles a `.feedback` from `origin`
with `arqPaced = true`, if fewer than `p.arqBatchCap` audio symbols are produced, then every fresh
block `s ∈ missing` was either emitted or already on `retxCooldown`. -/
theorem retx_emitted_lt_batch_implies_cooldown (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) (epoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × SpeakerStats)) (brought : List ℕ) (stamp : ℝ)
    (hpaced : arqPaced p st origin now = true)
    (hlt : (handlerOutcome cfg p cfg.sender st
      ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio.length
        < p.arqBatchCap) :
    ∀ s ∈ missing, (∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) →
      s ∈ (handlerOutcome cfg p cfg.sender st
        ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio.map retxSeqOf
      ∨ onRetxCooldown p.retxCooldown (st.lastRetx origin) now s = true := by
  set st0 := if st.ticking then st else { st with epochStart := now } with hst0
  set st1 : HostState H R ℝ := { st0 with held := addHeld p.cacheCap st0.held brought } with hst1
  have hp1 : arqPaced p st1 origin now = true := by rw [hst1, hst0]; split_ifs <;> exact hpaced
  have hstep1 : retransmissionStep cfg p st1 origin now = retransmissionStep cfg p st origin now :=
    by rw [hst1, hst0]; split_ifs <;> rfl
  have hlr1 : st1.lastRetx origin = st.lastRetx origin := by rw [hst1, hst0]; split_ifs <;> rfl
  have hq1 : retransmissionQueue st1 origin missing = retransmissionQueue st origin missing := rfl
  have haudio : (handlerOutcome cfg p cfg.sender st
      ⟨now, .received origin (.feedback epoch missing stats) brought stamp⟩).audio
      = ((retransmissionQueue st origin missing).foldl
          (retransmissionStep cfg p st origin now) ([], st.lastRetx origin)).1 := by
    unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
    rw [receiveFeedback_audio cfg p origin st1 now epoch missing stats, hp1]
    simp only [↓reduceIte, hq1, hstep1, hlr1]
  rw [haudio] at hlt ⊢
  rcases foldl_retransmissionStep_full_or_cooldown cfg p st origin now
      (retransmissionQueue st origin missing) (nodup_sortNat (List.nodup_dedup _))
      ([], st.lastRetx origin) (Nat.zero_le _) with hfull | hall
  · omega
  · intro s hs hfresh
    have hsq : s ∈ retransmissionQueue st origin missing := by
      rw [retransmissionQueue, mem_sortNat, List.mem_dedup]; exact hs
    exact hall s hsq hfresh

private theorem cands_no_audioRetx_ne_fb (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    (hne : ∀ orig ep miss stats br stp, e.obs ≠ .received orig (.feedback ep miss stats) br stp) :
    ∀ c ∈ handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e),
      c.2.1.lane ≠ .audioRetx := by
  intro c hc
  unfold handlerCands at hc
  rcases List.mem_append.1 hc with hm | hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [ite_eq_left rfl] at ha
    unfold handlerOutcome at ha; dsimp only at ha
    generalize (if st.ticking = true then st else { st with epochStart := e.reading }) = st0 at ha
    cases ho : e.obs with
    | handed frames rep =>
      rw [ho] at ha; dsimp only at ha
      obtain ⟨dst, -, ha'⟩ := List.mem_flatMap.1
        (show a ∈ cfg.remotes.flatMap (handedSymbols cfg p st0 e.reading frames rep) from ha)
      unfold handedSymbols at ha'; dsimp only at ha'
      split_ifs at ha'
      · exact absurd ha' List.not_mem_nil
      · rcases List.mem_cons.1 ha' with rfl | h1
        · exact nofun
        · obtain ⟨idx, -, rfl⟩ := List.mem_map.1 h1; exact nofun
      · rw [List.mem_singleton.1 ha']; exact nofun
    | asked _ _ _ => rw [ho] at ha; exact absurd ha List.not_mem_nil
    | timer =>
      rw [ho] at ha; unfold stepTimer at ha; dsimp only at ha
      rw [ite_eq_left rfl] at ha; exact absurd ha List.not_mem_nil
    | received orig contents br stamp =>
      rw [ho] at ha; dsimp only at ha
      cases contents with
      | feedback ep miss stats => exact absurd ho (hne orig ep miss stats br stamp)
      | ping _ | pong _ _ _ | sync _ => exact absurd ha List.not_mem_nil
      | edgeReport _ _ =>
        unfold stepReceived at ha; dsimp only at ha
        split_ifs at ha <;> exact absurd ha List.not_mem_nil
      | audio _ _ _ _ _ _ =>
        unfold stepReceived at ha; dsimp only at ha
        split_ifs at ha <;> exact absurd ha List.not_mem_nil
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold handlerOutcome at hx; dsimp only at hx
    generalize (if st.ticking then st else { st with epochStart := e.reading }) = st0 at hx
    cases ho : e.obs with
    | handed _ _ | asked _ _ _ => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | timer =>
      rw [ho] at hx; unfold stepTimer at hx; dsimp only at hx; rw [ite_eq_left rfl] at hx
      rcases List.mem_append.1 hx with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
        · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h1; exact nofun
      · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h1
        obtain ⟨y', -, rfl⟩ := Option.map_eq_some_iff.1 hd; exact nofun
    | received orig contents br stamp =>
      rw [ho] at hx; unfold stepReceived at hx
      cases contents with
      | ping _ => exact absurd hx List.not_mem_nil
      | pong _ _ _ =>
        unfold receivePong at hx; dsimp only at hx; simp only [↓reduceIte] at hx
        split at hx
        · dsimp only at hx; split_ifs at hx
          · rw [List.mem_singleton.1 hx]; exact nofun
          · exact absurd hx List.not_mem_nil
        · exact absurd hx List.not_mem_nil
      | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> exact absurd hx List.not_mem_nil
      | sync _ => exact absurd hx List.not_mem_nil
      | audio _ _ _ _ _ _ =>
        dsimp only at hx; simp only [↓reduceIte] at hx; exact absurd hx List.not_mem_nil
      | feedback ep miss stats => exact absurd ho (hne orig ep miss stats br stamp)

private theorem log_audioRetx_mem_imp_step (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (j : H) (x : ℝ × ℕ) :
    ∀ n, x ∈ (hostAt cfg p w la n cfg.sender).log .audioRetx j →
      ∃ n' < n, ∃ epoch missing stats cs brought stamp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n' cfg.sender
          (.received j (.feedback epoch missing stats, cs) brought stamp)
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n') = x.1
        ∧ arqPaced p (hostAt cfg p w la n' cfg.sender) j x.1 = true
  | 0, hx => absurd hx List.not_mem_nil
  | n + 1, hx => by
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat] at hx
      set st := hostAt cfg p w la n cfg.sender with hst
      set e : HostEvent H R ℝ := ⟨(w.clock cfg.sender).read
        ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩ with he_def
      have hsub := gate_log_sublist_of_cands (laneBudget cfg p) (sendCost cfg) cfg.rateBound
        e.reading .audioRetx j (handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e))
        ((handlerOutcome cfg p cfg.sender st e).state.log, [])
      rw [handlerOutcome_log cfg p cfg.sender] at hsub
      have hstep_log : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.log .audioRetx j
          = ((handlerCands cfg cfg.sender (handlerOutcome cfg p cfg.sender st e)).foldl
            (gateStep (laneBudget cfg p) (sendCost cfg) cfg.rateBound e.reading)
            ((handlerOutcome cfg p cfg.sender st e).state.log, [])).1 .audioRetx j := by
        rcases e with ⟨now, obs'⟩; cases obs' <;> rfl
      rw [hstep_log, handlerOutcome_log cfg p cfg.sender] at hx
      rcases List.mem_append.1 (hsub.subset hx) with hold | hnew
      · obtain ⟨n', hn', rest⟩ := log_audioRetx_mem_imp_step cfg p w la j x n hold
        exact ⟨n', hn'.trans (Nat.lt_succ_self n), rest⟩
      · obtain ⟨c, hc, hcx⟩ := List.mem_map.1 hnew
        have hc_filt := List.mem_filter.1 hc
        have hlane : c.2.1.lane = .audioRetx ∧ c.1 = j := of_decide_eq_true hc_filt.2
        have hx1 : e.reading = x.1 := congrArg Prod.fst hcx
        cases obs with
        | handed _ _ | asked _ _ _ | timer =>
          exfalso
          exact cands_no_audioRetx_ne_fb cfg p st e (fun _ _ _ _ _ _ h => nomatch h) c
            hc_filt.1 hlane.1
        | received orig cont br stamp =>
          rcases cont with ⟨msg, cs⟩
          cases msg with
          | ping _ | pong _ _ _ | edgeReport _ _ | sync _ | audio _ _ _ _ _ _ =>
            exfalso
            exact cands_no_audioRetx_ne_fb cfg p st e (fun _ _ _ _ _ _ h => nomatch h) c
              hc_filt.1 hlane.1
          | feedback epoch missing stats =>
            have hctrl : (handlerOutcome cfg p cfg.sender st e).ctrl = [] := by
              unfold handlerOutcome stepReceived; dsimp only [e, toObs]; rw [ite_eq_left rfl]
            have haudio : (handlerOutcome cfg p cfg.sender st e).audio =
                if arqPaced p st orig e.reading then
                  ((retransmissionQueue st orig missing).foldl
                    (retransmissionStep cfg p st orig e.reading) ([], st.lastRetx orig)).1
                else [] := by
              set st0 := if st.ticking then st else { st with epochStart := e.reading }
              set st1 : HostState H R ℝ :=
                { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
              have h1 : arqPaced p st1 orig e.reading = arqPaced p st orig e.reading := by
                simp only [st1, st0, arqPaced]; split_ifs <;> rfl
              have h2 : retransmissionStep cfg p st1 orig e.reading
                  = retransmissionStep cfg p st orig e.reading := by
                simp only [st1, st0]; split_ifs <;> rfl
              have h3 : st1.lastRetx orig = st.lastRetx orig := by
                simp only [st1, st0]; split_ifs <;> rfl
              unfold handlerOutcome stepReceived; dsimp only [e, toObs]
              rw [ite_eq_left rfl,
                receiveFeedback_audio cfg p orig st1 e.reading epoch missing stats, h1, h2, h3]
              rfl
            have hcmem : c ∈ (handlerOutcome cfg p cfg.sender st e).audio.map
                fun a => (a.1, a.2.1, some a.2.2) := by
              unfold handlerCands at hc_filt
              rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hc_filt
              exact hc_filt.1
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcmem
            rw [haudio] at ha
            by_cases hp : arqPaced p st orig e.reading = true
            · rw [ite_eq_left hp] at ha
              have hdst : a.1 = orig := by
                have haux : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                    (∀ z ∈ acc.1, z.1 = orig) →
                    ∀ z ∈ (q.foldl (retransmissionStep cfg p st orig e.reading) acc).1,
                      z.1 = orig := by
                  intro q; induction q with
                  | nil => intro _ h; exact h
                  | cons s q ihq =>
                    intro acc hacc z hz; rw [List.foldl_cons] at hz
                    refine ihq _ (fun w hw => ?_) z hz
                    unfold retransmissionStep at hw
                    split_ifs at hw
                    · split at hw
                      · rcases List.mem_append.1 hw with h1 | h1
                        · exact hacc w h1
                        · rw [List.mem_singleton.1 h1]
                      · exact hacc w hw
                    · exact hacc w hw
                exact haux _ ([], st.lastRetx orig) (fun _ h => absurd h List.not_mem_nil) a ha
              have hoj : orig = j := hdst.symm.trans hlane.2
              subst hoj
              exact ⟨n, Nat.lt_succ_self n, epoch, missing, stats, cs, br, stamp, hat, hx1,
                hx1 ▸ hp⟩
            · rw [ite_eq_right hp] at ha; exact absurd ha List.not_mem_nil
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
      rw [hsame] at hx
      obtain ⟨n', hn', rest⟩ := log_audioRetx_mem_imp_step cfg p w la j x n hx
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), rest⟩

/-- **Sender-pacing dichotomy (`exists_paced_retx_in_window`):**
at any feedback step `n` on `cfg.sender` from `j`, either `arqPaced = true` at `n`, or there is an
earlier feedback step `n' < n` from `j` with `arqPaced = true` whose sender clock reading lies in
`(now_n - 3 * p.tick / 4, now_n]`. -/
theorem exists_paced_retx_in_window (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (j : H) (n : ℕ)
    (hmono : ∀ n' ≤ n, (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
      ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) :
    let now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
    arqPaced p (hostAt cfg p w la n cfg.sender) j now = true
      ∨ ∃ n' < n, ∃ epoch missing stats cs brought stamp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n' cfg.sender
            (.received j (.feedback epoch missing stats, cs) brought stamp)
          ∧ let now' := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
            now - 3 * p.tick / 4 < now' ∧ now' ≤ now
            ∧ arqPaced p (hostAt cfg p w la n' cfg.sender) j now' = true := by
  intro now
  by_cases hp : arqPaced p (hostAt cfg p w la n cfg.sender) j now = true
  · exact Or.inl hp
  · right
    have hfalse : ((hostAt cfg p w la n cfg.sender).log .audioRetx j).all
        (fun x => decide (3 * p.tick / 4 ≤ now - x.1)) = false := Bool.eq_false_iff.2 hp
    obtain ⟨x, hx, hnot⟩ := List.all_eq_false.1 hfalse
    have hlt : now - x.1 < 3 * p.tick / 4 :=
      not_le.1 (of_decide_eq_false (Bool.eq_false_iff.2 hnot))
    obtain ⟨n', hn', ep, miss, stats, cs, br, stp, hat, hread, hp'⟩ :=
      log_audioRetx_mem_imp_step cfg p w la j x n hx
    exact ⟨n', hn', ep, miss, stats, cs, br, stp, hat, by linarith, hmono n' hn'.le, hread ▸ hp'⟩

end ConservationAndPacing

/-! ## Section 3 — `SendRuleAtSlot` & `retxSlotMessage` (`ChosenMessages`) -/

section RetxSlotMessages

variable {H : Type} {R : ℕ}

/-- Measurable content predicate selecting ANY `.audioRetx` retransmission symbol (`fresh = false`)
carrying an FEC symbol. -/
def retxAnyContent : Set (Msg H R ℝ × CodedSend) :=
  {x | (∃ seq first capRead tgt info, x.1 = Msg.audio seq first capRead tgt false info)
    ∧ ∃ g idx, x.2 = .fec g idx}

theorem measurableSet_retxAnyContent [MeasurableSpace H] :
    MeasurableSet (retxAnyContent (H := H) (R := R)) := by
  let A : Set (ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ) := {t | t.2.2.2.2.1 = false}
  have hA : MeasurableSet A :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))) (measurableSet_singleton false)
  have h1 : {x : Msg H R ℝ × CodedSend |
        ∃ seq first capRead tgt info, x.1 = Msg.audio seq first capRead tgt false info}
      = (Msg.embed ∘ Prod.fst) ⁻¹'
          (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inr '' (Sum.inl '' A))))) := by
    ext ⟨m, cs⟩; cases m <;> simp [Msg.embed, A]
  have hm1 : MeasurableSet {x : Msg H R ℝ × CodedSend |
      ∃ seq first capRead tgt info, x.1 = Msg.audio seq first capRead tgt false info} := by
    rw [h1]
    exact ((comap_measurable Msg.embed).comp measurable_fst)
      hA.inl_image.inr_image.inr_image.inr_image.inr_image
  have hm2 : MeasurableSet {x : Msg H R ℝ × CodedSend | ∃ g idx, x.2 = .fec g idx} :=
    measurable_snd (t := {cs : CodedSend | ∃ g idx, cs = .fec g idx}) MeasurableSet.of_discrete
  exact hm1.inter hm2

theorem disjoint_freshOwn_retxAny (p : ProtocolParams ℝ) (bs b : ℕ) :
    Disjoint (freshOwnContent (H := H) (R := R) p bs b) (retxAnyContent (H := H) (R := R)) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
  obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hx₁
  obtain ⟨⟨_, _, _, _, _, h2⟩, -⟩ := hx₂
  rw [h1] at h2; injection h2 with _ _ _ _ hf; exact Bool.noConfusion hf

/-- `SendRule` selecting `.audioRetx` symbols sent from `i` to `j` in `[tStart, tStop)`. -/
def retxAnyRule (i j : H) (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := i
  dest := j
  content := retxAnyContent
  start := tStart
  stop := tStop

theorem retxAnyRule_decided [MeasurableSpace H] (i j : H) {tStart tStop : Draw H R → ℝ}
    (h1 : Measurable tStart) (h2 : Measurable tStop)
    (hm1 : ∀ c d, tStart (maskDraw c d) = tStart d)
    (hm2 : ∀ c d, tStop (maskDraw c d) = tStop d) :
    (retxAnyRule (R := R) i j tStart tStop).Decided :=
  ⟨measurableSet_retxAnyContent, h1, h2, hm1, hm2⟩

/-- Slot-pinned hit set: `x.hit` restricted to list index `(ofLex t).2 = slot`. -/
def SendRule.hitAtSlot [DecidableEq H] {Msg : Type} (x : SendRule H R Msg)
    (τ : CodedSolution H R Msg) (m : Told H R) (f : Member m) (la : ℕ+) (slot : ℕ)
    (t : ℕ ×ₗ ℕ) : Set (Draw H R) :=
  if (ofLex t).2 = slot then x.hit τ m f la t else ∅

theorem SendRule.knownAt_hitAtSlot [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {Msg : Type} [MeasurableSpace Msg]
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ) {m : Told H R} {f : Member m}
    {la : ℕ+} {x : SendRule H R Msg} (hx : x.Decided) (slot : ℕ) (t : ℕ ×ₗ ℕ) :
    KnownAt (sentBefore τ m f la t) (x.hitAtSlot τ m f la slot t) := by
  unfold SendRule.hitAtSlot
  split_ifs
  · exact x.knownAt_hit hτ hx t
  · exact ⟨MeasurableSet.empty, fun c d => by simp⟩

/-- **Slot-pinned `ChosenMessage` (`SendRule.messageAtSlot`):** the first position `t` with
`(ofLex t).2 = slot` satisfying `x.hit`. Distinct `slot`s are automatically disjoint even within the
same step and same clock window. -/
def SendRule.messageAtSlot [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {Msg : Type} [MeasurableSpace Msg]
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ) (m : Told H R) (f : Member m)
    (la : ℕ+) (x : SendRule H R Msg) (hx : x.Decided) (slot : ℕ) :
    ChosenMessage (sentBefore τ m f la) where
  link := (x.host, x.dest)
  isAt t := x.hitAtSlot τ m f la slot t ∩ ⋂ t' : {t' // t' < t}, (x.hitAtSlot τ m f la slot t'.1)ᶜ
  known t := by
    have : Countable {t' : ℕ ×ₗ ℕ // t' < t} :=
      inferInstanceAs (Countable {t' : ℕ × ℕ // toLex t' < t})
    refine KnownAt.inter (knownAt_sentBefore τ m f la t) (x.knownAt_hitAtSlot hτ hx slot t)
      (KnownAt.iInter (knownAt_sentBefore τ m f la t) fun t' =>
        KnownAt.compl (knownAt_sentBefore τ m f la t) ?_)
    exact KnownAt.mono (fun d => sentBefore_mono d t'.2.le) (knownAt_sentBefore τ m f la _)
      (knownAt_sentBefore τ m f la t) (x.knownAt_hitAtSlot hτ hx slot t'.1)
  unique t t' hne := by
    refine Set.disjoint_left.2 fun d hd hd' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.mem_iInter.1 hd'.2 ⟨t, h⟩ hd.1
    · exact Set.mem_iInter.1 hd.2 ⟨t', h⟩ hd'.1
  next t t' htt d hd := by
    have hslot : (ofLex t).2 = slot := by
      by_contra hne
      have := hd.1; simp [SendRule.hitAtSlot, hne] at this
    have hhit : d ∈ x.hit τ m f la t := by
      have := hd.1; rwa [SendRule.hitAtSlot, ite_eq_left hslot] at this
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

theorem SendRule.disjoint_messageAtSlot [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {Msg : Type} [MeasurableSpace Msg]
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ) {m : Told H R} {f : Member m}
    {la : ℕ+} {x y : SendRule H R Msg} (hx : x.Decided) (hy : y.Decided) {s₁ s₂ : ℕ}
    (h : s₁ ≠ s₂ ∨ x.host ≠ y.host ∨ x.dest ≠ y.dest ∨ Disjoint x.content y.content
      ∨ x.host = y.host ∧ ((∀ d, x.stop d ≤ y.start d) ∨ ∀ d, y.stop d ≤ x.start d))
    (t : ℕ ×ₗ ℕ) :
    Disjoint ((x.messageAtSlot hτ m f la hx s₁).isAt t)
      ((y.messageAtSlot hτ m f la hy s₂).isAt t) := by
  refine Set.disjoint_left.2 fun d hd hd' => ?_
  have hs1 : (ofLex t).2 = s₁ := by
    by_contra hne; have := hd.1; simp [SendRule.hitAtSlot, hne] at this
  have hs2 : (ofLex t).2 = s₂ := by
    by_contra hne; have := hd'.1; simp [SendRule.hitAtSlot, hne] at this
  rcases h with hsne | hrest
  · exact hsne (hs1.symm.trans hs2)
  · have hh1 : d ∈ x.hit τ m f la t := by
      have := hd.1; rwa [SendRule.hitAtSlot, ite_eq_left hs1] at this
    have hh2 : d ∈ y.hit τ m f la t := by
      have := hd'.1; rwa [SendRule.hitAtSlot, ite_eq_left hs2] at this
    obtain ⟨⟨s, ⟨hs₁, hs₂⟩, hs⟩, hr₁, hr₂⟩ := hh1
    obtain ⟨⟨s', ⟨hs₁', hs₂'⟩, hs'⟩, hr₁', hr₂'⟩ := hh2
    have hne : emitted τ m f la (ofLex t).1 x.host d ≠ [] := fun h => by simp [h] at hs
    have hne' : emitted τ m f la (ofLex t).1 y.host d ≠ [] := fun h => by simp [h] at hs'
    have hhost := (emitted_step τ m f la (ofLex t).1 d).2 _ _ hne hne'
    rw [hhost, hs'] at hs
    obtain rfl := Option.some.inj hs
    rcases hrest with h | h | h | ⟨-, h | h⟩
    · exact h hhost
    · exact h (hs₁.symm.trans hs₁')
    · exact Set.disjoint_left.1 h hs₂ hs₂'
    · rw [← hhost] at hr₁'; linarith [h d]
    · rw [← hhost] at hr₂'; linarith [h d]

/-- **Multi-`(window, slot)` sub-product bound for `.audioRetx` packet events**
(`measure_retxSlot_subproduct_le`): for any family of pairwise-disjoint clock windows
`[tStart r, tStop r)` on `i`, the slot-pinned `.audioRetx` sends indexed by `(r, slot) : ℕ × ℕ`
obey the exact `ChosenMessages` sub-product bound `P(F) * q ^ U.card`. -/
theorem measure_retxSlot_subproduct_le [Finite H] [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (i j : H) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ r, (retxAnyRule (R := R) i j (tStart r) (tStop r)).Decided)
    (hsep : ∀ r₁ r₂, r₁ ≠ r₂ →
      (∀ d, tStop r₁ d ≤ tStart r₂ d) ∨ ∀ d, tStop r₂ d ≤ tStart r₁ d)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (i, j) A ≤ q)
    (U : Finset (ℕ × ℕ)) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ p ∈ U,
        D ω ∈ ((retxAnyRule i j (tStart p.1) (tStop p.1)).messageAtSlot hτ m f la
          (hd p.1) p.2).sentIn Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun p : ℕ × ℕ => (retxAnyRule i j (tStart p.1) (tStop p.1)).messageAtSlot hτ m f la
      (hd p.1) p.2)
    (fun p₁ p₂ hne t => by
      by_cases hs : p₁.2 = p₂.2
      · have hr : p₁.1 ≠ p₂.1 := fun h => hne (Prod.ext h hs)
        exact SendRule.disjoint_messageAtSlot hτ (hd p₁.1) (hd p₂.1)
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hsep p₁.1 p₂.1 hr⟩)))) t
      · exact SendRule.disjoint_messageAtSlot hτ (hd p₁.1) (hd p₂.1) (Or.inl hs) t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

end RetxSlotMessages

end Unisono.Solutions.Adaptive
