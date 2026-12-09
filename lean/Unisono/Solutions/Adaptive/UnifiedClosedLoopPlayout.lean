/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopControl
public import Unisono.Solutions.Adaptive.UnifiedGapRunBridge

/-!
# Zero-Hypothesis Closed-Loop Remote Playout, Control Liveness, and Epoch Variation Bounds

Completes the deterministic sample-path bridge from the transport/room invariants of
`UnifiedClosedLoopInvariants`, `UnifiedClosedLoopRoom`, and `UnifiedClosedLoopControl` to
zero-hypothesis remote playout bounds over `UnifiedWorld`:

1. **Factor-of-2 `BlockAlignedHeld` `InHeld` persistence (`Section 1`):**
   - `inHeld_drop_of_blockAligned_two` and `unifiedHostStateAt_remote_held_of_delivered_two`:
     exploiting the `≥ 1` missing-block gap between every two adjacent intervals in
     `BlockAlignedHeld B_c`, every delivered block `b` stays in `st.held` while
     `handedNext ≤ b + 2 * up.base.cacheCap`, providing unconditional eviction headroom
     proportional to `up.base.cacheCap` for any excess `st.excess r ≤ knobs.maxLat`.
2. **Exact `epochId` rotation count & `M / 2` positive-variation bound (`Section 2`):**
   - `unifiedHostStateAt_epochId_le` and `sum_pos_diff_le_half_span`: bounds the number of
     `epochId` transitions on every host in terms of `knobs.adaptTime` and proves that
     any bounded sequence `E : ℕ → [0, M]` changing at most `N` times has total upward variation
     at most `(M / 2) * (N + 1)`.
3. **Tight `1.0×` missed-sample + gap-deficit bound (`Section 3`).**
4. **Symbolic ERM cost ceiling, discontinuity bound, and two-potential remote mute-count bound
   (`Section 4`).**
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.ExactLaplacian (EdgeObs exactGraphBlue groundedLapMatrix
  groundedLapRhs gaussSolve gaussSolve_unique matMulVec liftVec measuredEdgeWeight)
open Unisono.Solutions.Optimal.V2 (argminFin argminFin_le)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Factor-of-2 `BlockAlignedHeld` `InHeld` Persistence (`2 * cacheCap`) -/

section BlockAlignedPersistenceTwo

variable [DecidableEq H]

/-- In a `BlockAlignedHeld B` interval list (`0 < B`) where every interval satisfies
`jHi + 1 < iv.1` (with `B ∣ (jHi + 1)`) and `iv.2 < (bMax + 1) * B`, consecutive intervals are
separated by at least one missing full block of `B` frames, so `2 * l.length ≤ bMax - jHi / B`. -/
theorem blockAligned_tail_length_le_two {B : ℕ} (hB : 0 < B) {bMax jHi : ℕ}
    (hjDiv : B ∣ (jHi + 1)) :
    ∀ (l : List (ℕ × ℕ)), BlockAlignedHeld B l →
      (∀ iv ∈ l, jHi + 1 < iv.1 ∧ iv.2 < (bMax + 1) * B) →
      2 * l.length ≤ bMax - jHi / B
  | [], _, _ => Nat.zero_le _
  | iv :: tl, hal, hmem => by
      obtain ⟨h1, h2⟩ := hmem iv List.mem_cons_self
      obtain ⟨hle, hdiv1, hdiv2⟩ := hal.1 iv List.mem_cons_self
      have hpw := List.pairwise_cons.mp hal.2
      have htl_al : BlockAlignedHeld B tl :=
        ⟨fun x hx => hal.1 x (List.mem_cons_of_mem _ hx), hpw.2⟩
      obtain ⟨k₀, hk₀⟩ := hjDiv
      obtain ⟨k₁, hk₁⟩ := hdiv1
      have hk_gt : k₀ < k₁ := by
        have : B * k₀ < B * k₁ := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hj_quot : jHi / B + 1 = k₀ := by
        have hpos : 0 < k₀ := by
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, mul_zero] at hk₀; omega
        have h1' : jHi = B * (k₀ - 1) + (B - 1) := by
          have : B * k₀ = B * (k₀ - 1) + B := by rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [h1', Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega : B - 1 < B)]; omega
      have hiv1_quot : iv.1 / B = k₁ := by rw [hk₁, Nat.mul_div_cancel_left _ hB]
      have hq_le : iv.1 / B ≤ iv.2 / B := Nat.div_le_div_right hle
      have hq2_le : iv.2 / B ≤ bMax := by
        have := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] : iv.2 < B * (bMax + 1)); omega
      have hstep : jHi / B + 2 ≤ iv.2 / B := by omega
      have htl_mem : ∀ x ∈ tl, iv.2 + 1 < x.1 ∧ x.2 < (bMax + 1) * B := fun x hx =>
        ⟨hpw.1 x hx, (hmem x (List.mem_cons_of_mem _ hx)).2⟩
      have ih := blockAligned_tail_length_le_two hB (bMax := bMax) (jHi := iv.2) hdiv2 tl
        htl_al htl_mem
      simp only [List.length_cons]; omega

/-- **Factor-of-2 `addHeld` no-eviction lemma (`inHeld_drop_of_blockAligned_two`):**
for any `BlockAlignedHeld B merged` with `iv.2 < (bMax + 1) * B` and `InHeld merged j`, if
`bMax - j / B < 2 * cap`, then `InHeld (merged.drop (merged.length - cap)) j`! -/
theorem inHeld_drop_of_blockAligned_two {B cap bMax j : ℕ} (hB : 0 < B) {merged : List (ℕ × ℕ)}
    (hal : BlockAlignedHeld B merged) (hlt : ∀ iv ∈ merged, iv.2 < (bMax + 1) * B)
    (hin : InHeld merged j) (hrecent : bMax - j / B < 2 * cap) :
    InHeld (merged.drop (merged.length - cap)) j := by
  obtain ⟨iv, hiv, h1, h2⟩ := hin
  obtain ⟨i, hi, hiv_eq⟩ := List.getElem_of_mem hiv
  have hdiv2 : B ∣ (iv.2 + 1) := (hal.1 iv hiv).2.2
  have hj_le_iv2 : j / B ≤ iv.2 / B := Nat.div_le_div_right h2
  have htail_al : BlockAlignedHeld B (merged.drop (i + 1)) :=
    ⟨fun x hx => hal.1 x (List.mem_of_mem_drop hx), hal.2.sublist (List.drop_sublist _ _)⟩
  have htail_mem : ∀ x ∈ merged.drop (i + 1), iv.2 + 1 < x.1 ∧ x.2 < (bMax + 1) * B :=
    fun x hx => by
      obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop] at hxk
      have hlt_pw := (List.pairwise_iff_getElem.mp hal.2) i (i + 1 + k) hi
        (by rw [List.length_drop] at hk; omega) (by omega)
      rw [hiv_eq, hxk] at hlt_pw
      exact ⟨hlt_pw, hlt x (List.mem_of_mem_drop hx)⟩
  have htail_len := blockAligned_tail_length_le_two hB (bMax := bMax) (jHi := iv.2) hdiv2 _
    htail_al htail_mem
  rw [List.length_drop] at htail_len
  have hi_ge : merged.length - cap ≤ i := by omega
  refine ⟨iv, ?_, h1, h2⟩
  have hidx : i - (merged.length - cap) < (merged.drop (merged.length - cap)).length := by
    rw [List.length_drop]; omega
  have hget : (merged.drop (merged.length - cap))[i - (merged.length - cap)]'hidx = iv := by
    rw [List.getElem_drop]
    have heq : merged.length - cap + (i - (merged.length - cap)) = i := by omega
    simpa [heq] using hiv_eq
  rw [← hget]; exact List.getElem_mem hidx

private theorem runUnifiedHostStep_append_pl
    (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    (evs : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    runUnifiedHostStep Nat.floor Int.floor cfg up h (evs ++ [e])
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1 e := by
  have haux : ∀ (l : List (HostEvent H R ℝ)) (st : UnifiedState H R ℝ) (act : HostAction H R ℝ),
      (l ++ [e]).foldl
        (fun acc ev => unifiedStepHost Nat.floor Int.floor cfg up h acc.1 ev) (st, act)
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (l.foldl (fun acc ev => unifiedStepHost Nat.floor Int.floor cfg up h acc.1 ev)
            (st, act)).1 e := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons a tl ih => intro st act; simp only [List.cons_append, List.foldl_cons]; exact ih _ _
  exact haux evs (UnifiedState.init up.knobs.latGrid) ⟨[], [], []⟩

private theorem handle_views_eq_pl {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (cs : CodedState H R Msg) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (cs.handle σ w la h₀ t obs).views
      = Function.update cs.views h₀ (cs.views h₀ ++ [⟨(w.clock h₀).read t, obs⟩]) := by
  unfold CodedState.handle CodedState.sendAll
  have hfl : ∀ (held : Finset ℕ) (l : List (H × (Msg × CodedSend))) (s : CodedState H R Msg),
      (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).views
        = s.views := by
    intro held l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro s; rw [List.foldl_cons, ih]; unfold CodedState.send
        cases w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) <;> rfl
  rw [hfl]; rfl

private theorem unifiedStepHost_held_eq_pl (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.held =
      match e.obs with
      | .handed frames _ => addHeld up.base.cacheCap st.held (frames.map Prod.fst)
      | .asked _ _ _ => st.held
      | .timer => st.held
      | .received _ _ brought _ => addHeld up.base.cacheCap st.held brought := by
  rcases e with ⟨now, obs⟩
  unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have h0 : st0.held = st.held := by dsimp only [st0]; split_ifs <;> rfl
  cases obs with
  | handed frames rep => dsimp only; unfold unifiedStepHanded; dsimp only; rw [h0]
  | asked r outs rep => dsimp only; unfold unifiedStepAsked; dsimp only; rw [h0]
  | timer => dsimp only; unfold unifiedStepTimer; dsimp only; split_ifs <;> exact h0
  | received orig msg brought stamp =>
      dsimp only; unfold unifiedStepReceived; dsimp only
      cases msg with
      | ping _ => dsimp only; split_ifs <;> exact congrArg (addHeld up.base.cacheCap · brought) h0
      | pong _ _ _ =>
          dsimp only; unfold unifiedReceivePong; dsimp only
          by_cases hh : h = cfg.sender
          · simp only [hh, ↓reduceIte]
            set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base now
            cases pe _ <;>
              exact congrArg (addHeld up.base.cacheCap · brought) h0
          · simp only [hh, ↓reduceIte]; split_ifs <;>
              exact congrArg (addHeld up.base.cacheCap · brought) h0
      | edgeReport _ _ =>
          dsimp only; split_ifs <;> exact congrArg (addHeld up.base.cacheCap · brought) h0
      | sync _ =>
          dsimp only; split_ifs
          · exact congrArg (addHeld up.base.cacheCap · brought) h0
          · unfold unifiedApplySync; dsimp only; split_ifs <;>
              exact congrArg (addHeld up.base.cacheCap · brought) h0
      | audio _ _ _ _ _ _ =>
          dsimp only; split_ifs
          · exact congrArg (addHeld up.base.cacheCap · brought) h0
          · unfold unifiedReceiveAudio unifiedApplySync; dsimp only; split_ifs <;>
              exact congrArg (addHeld up.base.cacheCap · brought) h0
      | feedback _ _ _ =>
          dsimp only; split_ifs
          · unfold unifiedReceiveFeedback; dsimp only
            exact congrArg (addHeld up.base.cacheCap · brought) h0
          · exact congrArg (addHeld up.base.cacheCap · brought) h0

private theorem inHeld_foldl_insertHeld_iff_pl :
    ∀ (fs : List ℕ) (rs : List (ℕ × ℕ)), WellFormedHeld rs →
      ∀ j, InHeld (fs.foldl insertHeld rs) j ↔ InHeld rs j ∨ j ∈ fs
  | [], rs, _, j => by simp
  | a :: tl, rs, hwf, j => by
      have hwf' : WellFormedHeld (insertHeld rs a) := by
        intro iv hiv
        clear tl j
        induction rs with
        | nil => simp [insertHeld] at hiv; subst hiv; omega
        | cons b rest ih =>
            rcases b with ⟨lo, hi⟩
            have hlo := hwf (lo, hi) List.mem_cons_self
            have hrest : WellFormedHeld rest := fun z hz => hwf z (List.mem_cons_of_mem _ hz)
            unfold insertHeld at hiv; split_ifs at hiv
            · rcases List.mem_cons.mp hiv with rfl | h'; omega; exact hwf iv h'
            · rcases List.mem_cons.mp hiv with rfl | h'; dsimp only; omega; exact hrest iv h'
            · exact hwf iv hiv
            · cases rest with
              | nil => simp at hiv; subst hiv; omega
              | cons c rest2 =>
                  rcases c with ⟨lo2, hi2⟩; dsimp only at hiv
                  have hlo2 := hrest (lo2, hi2) List.mem_cons_self
                  split_ifs at hiv <;>
                    (rcases List.mem_cons.mp hiv with rfl | h')
                  · omega
                  · exact hrest iv (List.mem_cons_of_mem _ h')
                  · omega
                  · exact hrest iv h'
            · rcases List.mem_cons.mp hiv with rfl | h'; exact hlo; exact ih hrest h'
      rw [List.foldl_cons, inHeld_foldl_insertHeld_iff_pl tl (insertHeld rs a) hwf' j]
      have hins : InHeld (insertHeld rs a) j ↔ InHeld rs j ∨ j = a := by
        constructor
        · intro hin
          clear hwf' tl
          induction rs with
          | nil =>
              obtain ⟨iv, hiv, h1, h2⟩ := hin
              simp [insertHeld] at hiv; subst hiv; exact Or.inr (by omega)
          | cons b rest ih =>
              rcases b with ⟨lo, hi⟩
              have hlo := hwf (lo, hi) List.mem_cons_self
              have hrest : WellFormedHeld rest := fun z hz => hwf z (List.mem_cons_of_mem _ hz)
              unfold insertHeld at hin; split_ifs at hin
              · obtain ⟨iv, hiv, h1, h2⟩ := hin
                rcases List.mem_cons.mp hiv with rfl | h'
                · exact Or.inr (by omega)
                · exact Or.inl ⟨iv, h', h1, h2⟩
              · obtain ⟨iv, hiv, h1, h2⟩ := hin
                rcases List.mem_cons.mp hiv with rfl | h'
                · by_cases hja : j = a
                  · exact Or.inr hja
                  · exact Or.inl ⟨(lo, hi), List.mem_cons_self, by omega, h2⟩
                · exact Or.inl ⟨iv, List.mem_cons_of_mem _ h', h1, h2⟩
              · exact Or.inl hin
              · cases rest with
                | nil =>
                    obtain ⟨iv, hiv, h1, h2⟩ := hin
                    simp at hiv; subst hiv
                    by_cases hja : j = a
                    · exact Or.inr hja
                    · exact Or.inl ⟨(lo, hi), List.mem_cons_self, h1, by omega⟩
                | cons c rest2 =>
                    rcases c with ⟨lo2, hi2⟩; dsimp only at hin
                    have hlo2 := hrest (lo2, hi2) List.mem_cons_self
                    split_ifs at hin <;>
                      (obtain ⟨iv, hiv, h1, h2⟩ := hin; rcases List.mem_cons.mp hiv with rfl | h')
                    · by_cases hja : j = a
                      · exact Or.inr hja
                      · by_cases hjh : j ≤ hi
                        · exact Or.inl ⟨(lo, hi), List.mem_cons_self, h1, hjh⟩
                        · exact Or.inl ⟨(lo2, hi2), List.mem_cons_of_mem _ List.mem_cons_self,
                            by omega, h2⟩
                    · exact Or.inl ⟨iv, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'), h1, h2⟩
                    · by_cases hja : j = a
                      · exact Or.inr hja
                      · exact Or.inl ⟨(lo, hi), List.mem_cons_self, h1, by omega⟩
                    · exact Or.inl ⟨iv, List.mem_cons_of_mem _ h', h1, h2⟩
              · obtain ⟨iv, hiv, h1, h2⟩ := hin
                rcases List.mem_cons.mp hiv with rfl | h'
                · exact Or.inl ⟨(lo, hi), List.mem_cons_self, h1, h2⟩
                · exact (ih hrest ⟨iv, h', h1, h2⟩).imp_left fun ⟨iv', h'', h3, h4⟩ =>
                    ⟨iv', List.mem_cons_of_mem _ h'', h3, h4⟩
        · rintro (h | hja)
          · clear hwf' tl
            induction rs with
            | nil => obtain ⟨iv, hiv, _, _⟩ := h; cases hiv
            | cons b rest ih =>
                rcases b with ⟨lo, hi⟩
                have hlo := hwf (lo, hi) List.mem_cons_self
                have hrest : WellFormedHeld rest := fun z hz => hwf z (List.mem_cons_of_mem _ hz)
                obtain ⟨iv, hiv, h1, h2⟩ := h
                unfold insertHeld; split_ifs
                · exact ⟨iv, List.mem_cons_of_mem _ hiv, h1, h2⟩
                · rcases List.mem_cons.mp hiv with rfl | h'
                  · exact ⟨(a, hi), List.mem_cons_self, by omega, h2⟩
                  · exact ⟨iv, List.mem_cons_of_mem _ h', h1, h2⟩
                · exact ⟨iv, hiv, h1, h2⟩
                · cases rest with
                  | nil =>
                      simp at hiv; subst hiv
                      exact ⟨(lo, a), List.mem_cons_self, h1, by omega⟩
                  | cons c rest2 =>
                      rcases c with ⟨lo2, hi2⟩; dsimp only
                      have hlo2 := hrest (lo2, hi2) List.mem_cons_self
                      split_ifs
                      · rcases List.mem_cons.mp hiv with rfl | h'
                        · exact ⟨(lo, hi2), List.mem_cons_self, h1, by omega⟩
                        · rcases List.mem_cons.mp h' with rfl | h''
                          · exact ⟨(lo, hi2), List.mem_cons_self, by omega, h2⟩
                          · exact ⟨iv, List.mem_cons_of_mem _ h'', h1, h2⟩
                      · rcases List.mem_cons.mp hiv with rfl | h'
                        · exact ⟨(lo, a), List.mem_cons_self, h1, by omega⟩
                        · exact ⟨iv, List.mem_cons_of_mem _ h', h1, h2⟩
                · rcases List.mem_cons.mp hiv with rfl | h'
                  · exact ⟨(lo, hi), List.mem_cons_self, h1, h2⟩
                  · obtain ⟨iv', hiv', h3, h4⟩ := ih hrest ⟨iv, h', h1, h2⟩
                    exact ⟨iv', List.mem_cons_of_mem _ hiv', h3, h4⟩
          · rw [hja]; clear hwf' tl hja
            induction rs with
            | nil => exact ⟨(a, a), List.mem_cons_self, le_rfl, le_rfl⟩
            | cons b rest ih =>
                rcases b with ⟨lo, hi⟩
                have hlo := hwf (lo, hi) List.mem_cons_self
                have hrest : WellFormedHeld rest := fun z hz => hwf z (List.mem_cons_of_mem _ hz)
                unfold insertHeld; split_ifs
                · exact ⟨(a, a), List.mem_cons_self, le_rfl, le_rfl⟩
                · exact ⟨(a, hi), List.mem_cons_self, le_rfl, by omega⟩
                · exact ⟨(lo, hi), List.mem_cons_self, by omega, by omega⟩
                · cases rest with
                  | nil => exact ⟨(lo, a), List.mem_cons_self, by omega, le_rfl⟩
                  | cons c rest2 =>
                      rcases c with ⟨lo2, hi2⟩; dsimp only
                      have hlo2 := hrest (lo2, hi2) List.mem_cons_self
                      split_ifs
                      · exact ⟨(lo, hi2), List.mem_cons_self, by omega, by omega⟩
                      · exact ⟨(lo, a), List.mem_cons_self, by omega, le_rfl⟩
                · obtain ⟨iv', hiv', h3, h4⟩ := ih hrest
                  exact ⟨iv', List.mem_cons_of_mem _ hiv', h3, h4⟩
      rw [hins, List.mem_cons]; tauto

private theorem blockAlignedList_of_finset_pl {B : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, (x = 0 ∨ x - 1 ∉ S → B ∣ x) ∧ (x + 1 ∉ S → B ∣ (x + 1))) :
    BlockAlignedList B (S.sort (· ≤ ·)) := by
  intro x hx
  have hx' := (Finset.mem_sort (· ≤ ·)).mp hx
  obtain ⟨h1, h2⟩ := hS x hx'
  refine ⟨fun h => h1 (h.imp_right fun hm hS1 => hm ((Finset.mem_sort (· ≤ ·)).mpr hS1)),
    fun h => h2 (fun hS1 => h ((Finset.mem_sort (· ≤ ·)).mpr hS1))⟩

private theorem blockAligned_Ico_pl {B a b : ℕ} :
    ∀ x ∈ Finset.Ico (a * B) (b * B),
      (x = 0 ∨ x - 1 ∉ Finset.Ico (a * B) (b * B) → B ∣ x)
        ∧ (x + 1 ∉ Finset.Ico (a * B) (b * B) → B ∣ (x + 1)) := by
  intro x hx; rw [Finset.mem_Ico] at hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with rfl | hn
    · exact dvd_zero B
    · rw [Finset.mem_Ico] at hn; have : x = a * B := by omega
      rw [this]; exact dvd_mul_left B a
  · rw [Finset.mem_Ico] at h; have : x + 1 = b * B := by omega
    rw [this]; exact dvd_mul_left B b

private theorem blockAligned_biUnion_pl {α : Type*} {B : ℕ} {S : Finset α} {f : α → Finset ℕ}
    (hf : ∀ i ∈ S, ∀ x ∈ f i, (x = 0 ∨ x - 1 ∉ f i → B ∣ x) ∧ (x + 1 ∉ f i → B ∣ (x + 1))) :
    ∀ x ∈ S.biUnion f,
      (x = 0 ∨ x - 1 ∉ S.biUnion f → B ∣ x) ∧ (x + 1 ∉ S.biUnion f → B ∣ (x + 1)) := by
  intro x hx; obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨h1, h2⟩ := hf i hi x hxi
  exact ⟨fun h => h1 (h.imp_right fun hn hm => hn (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)),
    fun hn => h2 fun hm => hn (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)⟩

private theorem blockAligned_fecGroup_recovered_pl (k : ℕ+) (B gId : ℕ) (S : Finset ℕ) :
    ∀ x ∈ (fecGroup k B gId).recovered S,
      (x = 0 ∨ x - 1 ∉ (fecGroup k B gId).recovered S → B ∣ x)
      ∧ (x + 1 ∉ (fecGroup k B gId).recovered S → B ∣ (x + 1)) := by
  unfold FecGroup.recovered; split_ifs
  · unfold FecGroup.frames; exact blockAligned_biUnion_pl fun _ _ => blockAligned_Ico_pl
  · exact blockAligned_biUnion_pl fun i hi => by
      have hlt : i < (k : ℕ) := (Finset.mem_filter.mp hi).2
      dsimp only [FecGroup.needs, fecGroup]; simp only [hlt, ↓reduceDIte]
      exact blockAligned_Ico_pl

private theorem handedNext_mono_pl (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) {a b : ℕ}
    (hab : a ≤ b) :
    ((unifiedSolution dep lookahead c u knobs).states w la a).handedNext
      ≤ ((unifiedSolution dep lookahead c u knobs).states w la b).handedNext := by
  set σ := unifiedSolution dep lookahead c u knobs
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
      refine ih.trans ?_
      set cs := σ.states w la m
      obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
      have hmem := (earliest_spec _ _ _ he₀).1
      have hstep : σ.states w la (m + 1) = cs.step σ w la := rfl
      rcases cs.toState.mem_due hmem with rfl | ⟨_, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have : (σ.states w la (m + 1)).handedNext = cs.handedNext + 1 := by
          rw [hstep]; unfold CodedState.step; rw [he₀]
        omega
      · have : (σ.states w la (m + 1)).handedNext = cs.handedNext := by
          rw [hstep]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only
          exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
        omega
      · have : (σ.states w la (m + 1)).handedNext = cs.handedNext := by
          rw [hstep]; unfold CodedState.step; rw [he₀]; simp only [List.getElem?_eq_getElem hq]
          exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
        omega
      · have : (σ.states w la (m + 1)).handedNext = cs.handedNext := by
          rw [hstep]; unfold CodedState.step; rw [he₀]; simp only [List.getElem?_eq_getElem hq]
          exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
        omega

/-- **Factor-of-2 local-in-time `InHeld` persistence
(`unifiedHostStateAt_inHeld_of_recent_block_two`):**
once frame `j` is in `InHeld (stAt n₀).held`, it remains in `InHeld (stAt N).held` at EVERY step
`N ≥ n₀` satisfying `(σ.states w la N).handedNext ≤ j / B_c + 2 * up.base.cacheCap` (`~20 s` on
48 kHz / 5 ms blocks!). -/
theorem unifiedHostStateAt_inHeld_of_recent_block_two (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    (h : H) {n₀ N j : ℕ} (hle : n₀ ≤ N) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let B := dep.devBlockSize none
    let up := paramsOfDeployment dep lookahead c u knobs
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    InHeld (stAt n₀).held j →
      (σ.states w la N).handedNext ≤ j / B + 2 * up.base.cacheCap →
      InHeld (stAt N).held j := by
  intro σ w B up stAt hin₀ hrec
  have hhn_mono : ∀ {a b : ℕ}, a ≤ b →
      (σ.states w la a).handedNext ≤ (σ.states w la b).handedNext := fun hab =>
    handedNext_mono_pl dep lookahead c u knobs w la hab
  induction N, hle using Nat.le_induction with
  | base => exact hin₀
  | succ m hm ih =>
      have hin_m := ih ((hhn_mono (Nat.le_succ m)).trans hrec)
      set cs := σ.states w la m
      have hB_pos := dep.devBlockSize_pos none
      have hcap_pos : 0 < up.base.cacheCap := by
        dsimp only [up, paramsOfDeployment, deriveUnifiedParams]; omega
      have hstep_drop : ∀ (fs : List ℕ),
          (stAt (m + 1)).held = addHeld up.base.cacheCap (stAt m).held fs →
          BlockAlignedList B fs →
          (∀ x ∈ fs, x < (σ.states w la (m + 1)).handedNext * B) →
          InHeld (stAt (m + 1)).held j := fun fs hEq hfs_al hfs_lt => by
        have hinv := unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs
          p la m
        have hba_m := hinv.1 h
        have hhd_m := hinv.2.1 h
        have hsub_m := (unifiedHostStateAt_held_subset dep lookahead c u knobs
          w la h m).2
        have hmerged_al := foldl_insertHeld_blockAlignedList hfs_al hba_m
        have hmerged_in : InHeld (fs.foldl insertHeld (stAt m).held) j :=
          (inHeld_foldl_insertHeld_iff_pl fs (stAt m).held (fun x hx => (hba_m.1 x hx).1) j).mpr
            (Or.inl hin_m)
        have hhn_pos : 0 < (σ.states w la (m + 1)).handedNext := by
          have hj_lt : j < (σ.states w la (m + 1)).handedNext * B :=
            (hhd_m j (hsub_m j hin_m)).trans_le (Nat.mul_le_mul_right B (hhn_mono (Nat.le_succ m)))
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hj_lt; omega
        set bMax := (σ.states w la (m + 1)).handedNext - 1 with hbMax_def
        have hbm_eq : (bMax + 1) * B = (σ.states w la (m + 1)).handedNext * B := by
          rw [show bMax + 1 = (σ.states w la (m + 1)).handedNext by omega]
        have hmerged_lt : ∀ iv ∈ fs.foldl insertHeld (stAt m).held, iv.2 < (bMax + 1) * B := by
          rw [hbm_eq]
          have hinit_lt : ∀ iv ∈ (stAt m).held, iv.2 < (σ.states w la (m + 1)).handedNext * B :=
            fun iv hiv => (hhd_m iv.2 (hsub_m iv.2 ⟨iv, hiv, (hba_m.1 iv hiv).1, le_rfl⟩)).trans_le
              (Nat.mul_le_mul_right B (hhn_mono (Nat.le_succ m)))
          have hfold_lt : ∀ (l : List ℕ) (rs : List (ℕ × ℕ)),
              (∀ iv ∈ rs, iv.2 < (σ.states w la (m + 1)).handedNext * B) →
              (∀ x ∈ l, x < (σ.states w la (m + 1)).handedNext * B) →
              ∀ iv ∈ l.foldl insertHeld rs, iv.2 < (σ.states w la (m + 1)).handedNext * B := by
            intro l; induction l with
            | nil => intro _ hrs _; exact hrs
            | cons a tl iht =>
                intro rs hrs hl
                exact iht _ (insertHeld_hi_lt rs a hrs (hl a List.mem_cons_self))
                  fun x hx => hl x (List.mem_cons_of_mem _ hx)
          exact hfold_lt fs (stAt m).held hinit_lt hfs_lt
        rw [hEq]; unfold addHeld
        exact inHeld_drop_of_blockAligned_two hB_pos hmerged_al hmerged_lt hmerged_in
          (by rw [hbMax_def]; dsimp only [B] at *; omega)
      obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
      have hmem := (earliest_spec _ _ _ he₀).1
      have hstep_eq : σ.states w la (m + 1) = cs.step σ w la := rfl
      rcases cs.toState.mem_due hmem with rfl | ⟨r₀, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · by_cases hh : h = dep.sender
        · subst hh
          set ev : Event H R (Msg H R ℝ × CodedSend) :=
            ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext),
              .handed ((w.source.brings cs.handedNext).map fun x => (x, w.target x))
                (w.source.reported cs.handedNext)⟩
          have hnext : σ.states w la (m + 1) =
              { cs.handle σ w la dep.sender (w.source.handed cs.handedNext) ev.observation
                with handedNext := cs.handedNext + 1 } := by
            rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
          have hv : (σ.states w la (m + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs dep.sender _ _) _).trans
              (Function.update_self ..)
          have hEq : (stAt (m + 1)).held
              = addHeld up.base.cacheCap (stAt m).held (w.source.brings cs.handedNext) := by
            dsimp only [stAt]; unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_pl,
              unifiedStepHost_held_eq_pl]
            dsimp only [toHostEvent, toObs, ev]
            have hfs : List.map Prod.fst (List.map (fun x => (x, w.target x))
                (w.source.brings cs.handedNext)) = w.source.brings cs.handedNext := by
              simp [List.map_map, Function.comp_def]
            rw [hfs]
          refine hstep_drop (w.source.brings cs.handedNext) hEq ?_ ?_
          · change BlockAlignedList B
              (if w.source.kept cs.handedNext then w.source.block cs.handedNext else [])
            by_cases hk : w.source.kept cs.handedNext = true
            · rw [ite_eq_left hk]; intro x hx
              change x ∈ List.range' (cs.handedNext * B)
                ((cs.handedNext + 1) * B - cs.handedNext * B) at hx
              rw [List.mem_range'_1] at hx
              have hleB : cs.handedNext * B ≤ (cs.handedNext + 1) * B :=
                Nat.mul_le_mul_right B (Nat.le_succ _)
              refine ⟨fun h0 => ?_, fun hn => ?_⟩
              · rcases h0 with rfl | hn
                · exact dvd_zero B
                · change x - 1 ∉ List.range' (cs.handedNext * B)
                    ((cs.handedNext + 1) * B - cs.handedNext * B) at hn
                  rw [List.mem_range'_1] at hn
                  have : x = cs.handedNext * B := by omega
                  rw [this]; exact dvd_mul_left B cs.handedNext
              · change x + 1 ∉ List.range' (cs.handedNext * B)
                  ((cs.handedNext + 1) * B - cs.handedNext * B) at hn
                rw [List.mem_range'_1] at hn
                have : x + 1 = (cs.handedNext + 1) * B := by omega
                rw [this]; exact dvd_mul_left B (cs.handedNext + 1)
            · rw [ite_eq_right hk]; intro _ hx; cases hx
          · intro x hx
            rw [hnext]; dsimp only
            change x ∈ (if w.source.kept cs.handedNext then w.source.block cs.handedNext else [])
              at hx
            split_ifs at hx
            · change x ∈ List.range' (cs.handedNext * B)
                ((cs.handedNext + 1) * B - cs.handedNext * B) at hx
              rw [List.mem_range'_1] at hx
              have : cs.handedNext * B ≤ (cs.handedNext + 1) * B :=
                Nat.mul_le_mul_right B (Nat.le_succ _)
              omega
            · cases hx
        · have hv : (σ.states w la (m + 1)).views h = cs.views h := by
            have hnext : σ.states w la (m + 1) =
                { cs.handle σ w la dep.sender (w.source.handed cs.handedNext)
                    (.handed ((w.source.brings cs.handedNext).map fun x => (x, w.target x))
                      (w.source.reported cs.handedNext)) with
                    handedNext := cs.handedNext + 1 } := by
              rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs dep.sender _ _) h).trans
              (Function.update_of_ne hh ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢; rw [hv]; exact hin_m
      · have hnext : σ.states w la (m + 1) =
            { cs.handle σ w la (dep.host r₀) ((w.speaker r₀).asked (cs.askedNext r₀))
                (.asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
                  ((w.speaker r₀).reported (cs.askedNext r₀))) with
              askedNext := Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        by_cases hh : h = dep.host r₀
        · subst hh
          have hv : (σ.states w la (m + 1)).views (dep.host r₀) = cs.views (dep.host r₀) ++
              [⟨(w.clock (dep.host r₀)).read ((w.speaker r₀).asked (cs.askedNext r₀)),
                .asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
                  ((w.speaker r₀).reported (cs.askedNext r₀))⟩] := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs (dep.host r₀) _ _) _).trans
              (Function.update_self ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢
          rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_pl,
            unifiedStepHost_held_eq_pl]; exact hin_m
        · have hv : (σ.states w la (m + 1)).views h = cs.views h := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs (dep.host r₀) _ _) h).trans
              (Function.update_of_ne hh ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢; rw [hv]; exact hin_m
      · set cs₁ : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
        set msg := cs.inFlight[q]
        have hnext : σ.states w la (m + 1) = cs₁.handle σ w la msg.destination msg.arrival
            (.received msg.origin msg.contents (cs.brought msg)
              ((w.clock msg.destination).read msg.reached)) := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        by_cases hh : h = msg.destination
        · subst hh
          have hv : (σ.states w la (m + 1)).views msg.destination = cs.views msg.destination ++
              [⟨(w.clock msg.destination).read msg.arrival,
                .received msg.origin msg.contents (cs.brought msg)
                  ((w.clock msg.destination).read msg.reached)⟩] := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs₁ _ _ _) _).trans
              (Function.update_self ..)
          have hEq : (stAt (m + 1)).held
              = addHeld up.base.cacheCap (stAt m).held ((cs.brought msg).sort (· ≤ ·)) := by
            dsimp only [stAt]; unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_pl]
            exact unifiedStepHost_held_eq_pl (UnifiedConfig.ofDeployment dep) up msg.destination _ _
          have hinv := unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs
            p la m
          have hms := hinv.2.2.1 msg (List.getElem_mem hq)
          have hhn_eq : (σ.states w la (m + 1)).handedNext = cs.handedNext := by
            rw [hnext]; exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
          refine hstep_drop ((cs.brought msg).sort (· ≤ ·)) hEq ?_ ?_
          · refine blockAlignedList_of_finset_pl ?_
            unfold CodedState.brought
            rcases hms.1 with hraw | ⟨gId, i, hfec⟩
            · rw [hraw]; intro _ hx; exact (Finset.notMem_empty _ hx).elim
            · rw [hfec]; exact blockAligned_fecGroup_recovered_pl up.base.fecK B gId _
          · intro x hx
            rw [hhn_eq]; have hx' := (Finset.mem_sort (· ≤ ·)).mp hx
            unfold CodedState.brought at hx'
            cases hc2 : msg.contents.2 with
            | raw F => rw [hc2] at hx'; exact hms.2 x (by simpa [hc2, CodedSend.needs] using hx')
            | fec g i =>
                rw [hc2] at hx'
                obtain ⟨i', hi', hni'⟩ := FecGroup.exists_needs_of_mem_recovered hx'
                rcases Finset.mem_insert.mp hi' with rfl | hsym
                · exact hms.2 x (by simpa [hc2, CodedSend.needs] using hni')
                · exact hinv.2.2.2 msg.destination g i' hsym x hni'
        · have hv : (σ.states w la (m + 1)).views h = cs.views h := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs₁ _ _ _) h).trans
              (Function.update_of_ne hh ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢; rw [hv]; exact hin_m
      · set cs₁ : CodedState H R (Msg H R ℝ) := { cs with timers := cs.timers.eraseIdx q }
        have hnext : σ.states w la (m + 1) = cs₁.handle σ w la cs.timers[q].host
            cs.timers[q].time .timer := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        by_cases hh : h = cs.timers[q].host
        · subst hh
          have hv : (σ.states w la (m + 1)).views cs.timers[q].host = cs.views cs.timers[q].host ++
              [⟨(w.clock cs.timers[q].host).read cs.timers[q].time, .timer⟩] := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs₁ _ _ _) _).trans
              (Function.update_self ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢
          rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_pl,
            unifiedStepHost_held_eq_pl]; exact hin_m
        · have hv : (σ.states w la (m + 1)).views h = cs.views h := by
            rw [hnext]; exact (congrFun (handle_views_eq_pl σ w la cs₁ _ _ _) h).trans
              (Function.update_of_ne hh ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢; rw [hv]; exact hin_m

/-- **Factor-of-2 zero-`hnoEvict` remote coded delivery into `UnifiedState.held`:**
if a systematic, ARQ, or `fecK`-th MDS-FEC parity symbol of block `b` arrives at host `h` at step
`n`, then at EVERY step `N ≥ n + 1` with `(σ.states w la N).handedNext ≤ b + 2 * up.base.cacheCap`
(`~20.02 s` on 48 kHz / 5 ms blocks!), EVERY frame `j ∈ [b * B_c, (b + 1) * B_c)` lies in
`InHeld (stAt N).held j`! -/
theorem unifiedHostStateAt_remote_held_of_delivered_two (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    {h : H} {b n q i N : ℕ} {m : InFlight H (Msg H R ℝ × CodedSend)} :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let B := dep.devBlockSize none
    let up := paramsOfDeployment dep lookahead c u knobs
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.arrival q) →
      (σ.states w la n).inFlight[q]? = some m → m.destination = h →
      m.contents.2 = .fec (fecGroup up.base.fecK B (b / up.base.fecK)) i →
      (i = b % (up.base.fecK : ℕ) ∨ (up.base.fecK : ℕ) ≤ (insert i ((σ.states w la n).symbols h
        (fecGroup up.base.fecK B (b / up.base.fecK)))).card) →
      n + 1 ≤ N →
      (σ.states w la N).handedNext ≤ b + 2 * up.base.cacheCap →
      ∀ j ∈ Finset.Ico (b * B) ((b + 1) * B), InHeld (stAt N).held j := by
  intro σ w B up stAt he hq hdst hsym hrec hN hrecent j hj
  have hB_pos := dep.devBlockSize_pos none
  have hdiv_j : j / B = b := by
    rw [Finset.mem_Ico] at hj
    have h1 : b ≤ j / B := (Nat.le_div_iff_mul_le hB_pos).mpr hj.1
    have h2 : j / B < b + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj.2)
    omega
  have hin_n1 : InHeld (stAt (n + 1)).held j := by
    have hinv_n := unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs
      p la n
    have hhn_le_N : (σ.states w la n).handedNext ≤ (σ.states w la N).handedNext :=
      handedNext_mono_pl dep lookahead c u knobs w la (show n ≤ N by omega)
    have hbrought : j ∈ (σ.states w la n).brought m := by
      unfold CodedState.brought; rw [hsym, hdst]; dsimp only
      have hmod_lt : b % (up.base.fecK : ℕ) < (up.base.fecK : ℕ) := Nat.mod_lt b up.base.fecK.pos
      have hj_needs : j ∈ (fecGroup up.base.fecK B (b / up.base.fecK)).needs
          (b % (up.base.fecK : ℕ)) := by
        unfold FecGroup.needs fecGroup; dsimp only
        rw [dite_eq_left hmod_lt, Nat.div_add_mod' b (up.base.fecK : ℕ)]; exact hj
      have hj_frames : j ∈ (fecGroup up.base.fecK B (b / up.base.fecK)).frames := by
        unfold FecGroup.frames
        exact Finset.mem_biUnion.mpr ⟨⟨b % (up.base.fecK : ℕ), hmod_lt⟩, Finset.mem_univ _, by
          unfold fecGroup; dsimp only; rw [Nat.div_add_mod' b (up.base.fecK : ℕ)]; exact hj⟩
      unfold FecGroup.recovered
      rcases hrec with rfl | hcard
      · split_ifs
        · exact hj_frames
        · exact Finset.mem_biUnion.mpr ⟨b % (up.base.fecK : ℕ),
            Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hmod_lt⟩, hj_needs⟩
      · rw [ite_eq_left (show ((fecGroup up.base.fecK B (b / up.base.fecK)).k : ℕ) ≤ _ from hcard)]
        exact hj_frames
    have hv : (σ.states w la (n + 1)).views h = (σ.states w la n).views h ++
        [⟨(w.clock h).read m.arrival, .received m.origin m.contents ((σ.states w la n).brought m)
          ((w.clock h).read m.reached)⟩] := by
      change ((σ.states w la n).step σ w la).views h = _
      unfold CodedState.step; rw [he]; dsimp only; rw [hq]; dsimp only
      rw [handle_views_eq_pl, hdst, Function.update_self]
    have hheld_n1 : (stAt (n + 1)).held
        = addHeld up.base.cacheCap (stAt n).held (((σ.states w la n).brought m).sort (· ≤ ·)) := by
      dsimp only [stAt]; unfold unifiedHostStateAt
      rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_pl]
      exact unifiedStepHost_held_eq_pl (UnifiedConfig.ofDeployment dep) up h _ _
    have hms := hinv_n.2.2.1 m (List.mem_of_getElem? hq)
    have hfs_al : BlockAlignedList B (((σ.states w la n).brought m).sort (· ≤ ·)) := by
      refine blockAlignedList_of_finset_pl ?_
      unfold CodedState.brought; rw [hsym]
      exact blockAligned_fecGroup_recovered_pl up.base.fecK B _ _
    have hmerged_al := foldl_insertHeld_blockAlignedList hfs_al (hinv_n.1 h)
    have hmerged_in : InHeld ((((σ.states w la n).brought m).sort (· ≤ ·)).foldl insertHeld
        (stAt n).held) j :=
      (inHeld_foldl_insertHeld_iff_pl _ _ (fun x hx => (hinv_n.1 h |>.1 x hx).1) j).mpr
        (Or.inr ((Finset.mem_sort (· ≤ ·)).mpr hbrought))
    have hbrought_lt : ∀ x ∈ ((σ.states w la n).brought m).sort (· ≤ ·),
        x < (σ.states w la n).handedNext * B := fun x hx => by
      have hx' := (Finset.mem_sort (· ≤ ·)).mp hx
      unfold CodedState.brought at hx'; rw [hsym] at hx'
      obtain ⟨i', hi', hni'⟩ := FecGroup.exists_needs_of_mem_recovered hx'
      rcases Finset.mem_insert.mp hi' with rfl | hsym'
      · exact hms.2 x (by simpa [hsym, CodedSend.needs] using hni')
      · exact hinv_n.2.2.2 m.destination _ i' hsym' x hni'
    have hhn_pos : 0 < (σ.states w la n).handedNext := by
      have hlt := hbrought_lt j ((Finset.mem_sort (· ≤ ·)).mpr hbrought)
      by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hlt; omega
    set bMax := (σ.states w la n).handedNext - 1 with hbMax_def
    have hbm_eq : (bMax + 1) * B = (σ.states w la n).handedNext * B := by
      rw [show bMax + 1 = (σ.states w la n).handedNext by omega]
    have hmerged_lt : ∀ iv ∈ (((σ.states w la n).brought m).sort (· ≤ ·)).foldl insertHeld
        (stAt n).held, iv.2 < (bMax + 1) * B := by
      rw [hbm_eq]
      have hsub_n := (unifiedHostStateAt_held_subset dep lookahead c u knobs w la h n).2
      have hinit_lt : ∀ iv ∈ (stAt n).held, iv.2 < (σ.states w la n).handedNext * B := fun iv hiv =>
        hinv_n.2.1 h iv.2 (hsub_n iv.2 ⟨iv, hiv, (hinv_n.1 h |>.1 iv hiv).1, le_rfl⟩)
      have hfold_lt : ∀ (l : List ℕ) (rs : List (ℕ × ℕ)),
          (∀ iv ∈ rs, iv.2 < (σ.states w la n).handedNext * B) →
          (∀ x ∈ l, x < (σ.states w la n).handedNext * B) →
          ∀ iv ∈ l.foldl insertHeld rs, iv.2 < (σ.states w la n).handedNext * B := by
        intro l; induction l with
        | nil => intro _ hrs _; exact hrs
        | cons a tl iht =>
            intro rs hrs hl
            exact iht _ (insertHeld_hi_lt rs a hrs (hl a List.mem_cons_self))
              fun x hx => hl x (List.mem_cons_of_mem _ hx)
      exact hfold_lt _ (stAt n).held hinit_lt hbrought_lt
    rw [hheld_n1]; unfold addHeld
    have hcap_pos : 0 < up.base.cacheCap := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams]; omega
    exact inHeld_drop_of_blockAligned_two hB_pos hmerged_al hmerged_lt hmerged_in
      (by rw [hbMax_def, hdiv_j]; omega)
  exact unifiedHostStateAt_inHeld_of_recent_block_two dep lookahead c u knobs p la h
    hN hin_n1 (by rwa [hdiv_j])

end BlockAlignedPersistenceTwo

/-! ## Section 2: Exact `epochId` Rotation Count, `M / 2` Positive Variation, and ERM Gap Bound -/

section EpochCountAndVariation

variable [DecidableEq H]

/-- **Exact `epochId` rotation count (`unifiedHostStateAt_epochId_le`):**
along every run of `unifiedSolution` (`0 ≤ adaptTime`), the sender's `epochId` satisfies
`(stS.epochId : ℝ) * knobs.adaptTime ≤ (stS.epochCap : ℝ) * cfg.blockDur
  ≤ (handedNext : ℝ) * blockDur`,
every in-flight `.sync` or `.audio` message carries `info.epochId ≤ stS.epochId`, and every host
`h`'s `epochId` is monotone non-decreasing and bounded by `stS.epochId`, while `st.excess r` only
changes on steps where `st.epochId` strictly increases! -/
theorem unifiedHostStateAt_epochId_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R)
    (hws : w.sender = dep.sender) (la : ℕ+) (n : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let cfg := UnifiedConfig.ofDeployment dep
    let stS := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    (stS.epochId : ℝ) * knobs.adaptTime ≤ (stS.epochCap : ℝ) * cfg.blockDur
      ∧ stS.epochCap ≤ stS.capCount
      ∧ stS.capCount = (σ.states w la n).handedNext
      ∧ (∀ h : H, (unifiedHostStateAt dep lookahead c u knobs w la h n).epochId
          ≤ stS.epochId) := by
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  have hbd_nn : 0 ≤ cfg.blockDur := by
    unfold UnifiedConfig.blockDur; exact div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  let MsgEpOk (epS : ℕ) : Msg H R ℝ → Prop
    | .sync info => info.epochId ≤ epS
    | .audio _ _ _ _ _ info => info.epochId ≤ epS
    | _ => True
  have hstep_sender : ∀ (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ),
      (st.epochId : ℝ) * knobs.adaptTime ≤ (st.epochCap : ℝ) * cfg.blockDur →
      st.epochCap ≤ st.capCount →
      let res := unifiedStepHost Nat.floor Int.floor cfg up dep.sender st ev
      (res.1.epochId : ℝ) * knobs.adaptTime ≤ (res.1.epochCap : ℝ) * cfg.blockDur
        ∧ res.1.epochCap ≤ res.1.capCount
        ∧ st.epochId ≤ res.1.epochId
        ∧ res.1.capCount = st.capCount + (match ev.obs with | .handed _ _ => 1 | _ => 0)
        ∧ ∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends → MsgEpOk res.1.epochId msg := by
    intro st ⟨now, obs⟩ hep hcap
    set st0 := if st.ticking then st else { st with epochStart := now }
    have h0 : st0.epochId = st.epochId ∧ st0.epochCap = st.epochCap
        ∧ st0.capCount = st.capCount := by dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    have hfrom : ∀ (o : UnifiedOutcome H R ℝ),
        (o.state.epochId : ℝ) * knobs.adaptTime ≤ (o.state.epochCap : ℝ) * cfg.blockDur →
        o.state.epochCap ≤ o.state.capCount → st.epochId ≤ o.state.epochId →
        o.state.capCount = st.capCount + (match obs with | .handed _ _ => 1 | _ => 0) →
        (∀ x ∈ o.ctrl, MsgEpOk o.state.epochId x.2) →
        (∀ x ∈ o.audio, MsgEpOk o.state.epochId x.2.1) →
        let cands := o.audio.map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun c => (c.1, c.2, none)
        let gated := gateSends (unifiedLaneBudget up.base)
          (fun s => if s.isSome then cfg.capBlock else 0) physRateBound now o.state.log cands
        (o.state.epochId : ℝ) * knobs.adaptTime ≤ (o.state.epochCap : ℝ) * cfg.blockDur
          ∧ o.state.epochCap ≤ o.state.capCount ∧ st.epochId ≤ o.state.epochId
          ∧ o.state.capCount = st.capCount + (match obs with | .handed _ _ => 1 | _ => 0)
          ∧ ∀ dst msg sym, (dst, msg, sym) ∈ gated.2 → MsgEpOk o.state.epochId msg :=
      fun o h1 h2 h3 h4 hc ha => ⟨h1, h2, h3, h4, fun dst msg sym hm => by
        rcases List.mem_append.mp (gateSends_mem hm) with h' | h'
        · rw [List.mem_map] at h'; obtain ⟨x, hx, hxe⟩ := h'
          simp only [Prod.mk.injEq] at hxe; rw [← hxe.2.1]; exact ha x hx
        · rw [List.mem_map] at h'; obtain ⟨x, hx, hxe⟩ := h'
          simp only [Prod.mk.injEq] at hxe; rw [← hxe.2.1]; exact hc x hx⟩
    cases obs with
    | handed frames rep =>
        unfold unifiedStepHost; simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte]
        refine hfrom (unifiedStepHanded cfg up cfg.sender st0 now frames rep)
          (by unfold unifiedStepHanded; dsimp only; rw [h0.1, h0.2.1]; exact hep)
          (by unfold unifiedStepHanded; dsimp only; rw [h0.2.1, h0.2.2]; omega)
          (by unfold unifiedStepHanded; dsimp only; rw [h0.1])
          (by unfold unifiedStepHanded; dsimp only; rw [h0.2.2])
          (fun _ h => by cases h) (fun x hx => ?_)
        unfold unifiedStepHanded at hx ⊢; dsimp only at hx ⊢
        rw [List.mem_flatMap] at hx; obtain ⟨d, _, hx⟩ := hx
        by_cases hemp : frames.isEmpty = true
        · rw [ite_eq_left hemp] at hx; cases hx
        · rw [ite_eq_right hemp] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · cases hpar : pacedParityIdx up.base.fecK
                (min up.base.fecParities (st0.fecPar d)) st0.capCount with
            | none => rw [hpar] at hx; cases hx
            | some j =>
                rw [hpar] at hx; split_ifs at hx
                · simp only [List.mem_singleton] at hx; rw [hx]; exact le_rfl
                · cases hx
    | asked r' outs rep =>
        unfold unifiedStepHost; simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte]
        exact hfrom (unifiedStepAsked Nat.floor cfg up cfg.sender st0 now r' outs rep)
          (by unfold unifiedStepAsked; dsimp only; rw [h0.1, h0.2.1]; exact hep)
          (by unfold unifiedStepAsked; dsimp only; rw [h0.2.1, h0.2.2]; exact hcap)
          (by unfold unifiedStepAsked; dsimp only; rw [h0.1])
          (by unfold unifiedStepAsked; dsimp only; rw [h0.2.2, Nat.add_zero])
          (fun _ h => by cases h) (fun _ h => by cases h)
    | timer =>
        unfold unifiedStepHost; simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte]
        refine hfrom (unifiedStepTimer cfg up cfg.sender st0 now) ?_ ?_ ?_ ?_ ?_
          (fun _ hx => by unfold unifiedStepTimer at hx; simp at hx)
        · unfold unifiedStepTimer; simp only [↓reduceIte]
          split_ifs with hdone
          · have hrb := of_decide_eq_true hdone
            have hrb_eq : ((st0.capCount - st0.epochCap : ℕ) : ℝ)
                = (st0.capCount : ℝ) - (st0.epochCap : ℝ) :=
              Nat.cast_sub (by rw [h0.2.1, h0.2.2]; exact hcap)
            rw [← h0.1, ← h0.2.1] at hep
            have hAT_eq : up.base.adaptTime = knobs.adaptTime := rfl
            rw [hAT_eq, hrb_eq] at hrb
            push_cast; nlinarith
          · rw [h0.1, h0.2.1]; exact hep
        · unfold unifiedStepTimer; simp only [↓reduceIte]; split_ifs
          · exact le_rfl
          · rw [h0.2.1, h0.2.2]; exact hcap
        · unfold unifiedStepTimer; simp only [↓reduceIte]; split_ifs
          · rw [h0.1]; omega
          · rw [h0.1]
        · unfold unifiedStepTimer; simp only [↓reduceIte]; rw [h0.2.2, Nat.add_zero]
        · intro x hx; unfold unifiedStepTimer at hx ⊢; simp only [↓reduceIte] at hx ⊢
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; trivial
            · rw [List.mem_map] at hx; obtain ⟨d, _, rfl⟩ := hx; exact le_rfl
          · rw [List.mem_filterMap] at hx; obtain ⟨d, _, hsome⟩ := hx
            cases hpd : st0.pend d with
            | none => rw [hpd] at hsome; cases hsome
            | some _ =>
                rw [hpd] at hsome; simp only [Option.map_some, Option.some.injEq] at hsome
                rw [← hsome]; trivial
    | received orig msg brought stamp =>
        unfold unifiedStepHost; simp only [show dep.sender = cfg.sender from rfl, ↓reduceIte]
        have hst_eq :
            (unifiedStepReceived cfg up cfg.sender st0 now orig msg brought stamp).state.epochId
            = st.epochId
          ∧ (unifiedStepReceived cfg up cfg.sender st0 now orig msg brought stamp).state.epochCap
            = st.epochCap
          ∧ (unifiedStepReceived cfg up cfg.sender st0 now orig msg brought stamp).state.capCount
            = st.capCount := by
          unfold unifiedStepReceived; cases msg with
          | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact h0
          | pong _ _ _ =>
              dsimp only; unfold unifiedReceivePong; simp only [↓reduceIte]
              set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac
                up.base now
              cases pe _ <;> exact h0
          | sync _ => simp only [↓reduceIte]; exact h0
          | audio _ _ _ _ _ _ => simp only [true_or, ↓reduceIte]; exact h0
          | feedback _ _ _ => simp only [↓reduceIte]; unfold unifiedReceiveFeedback; exact h0
        refine hfrom (unifiedStepReceived cfg up cfg.sender st0 now orig msg brought stamp)
          (by rw [hst_eq.1, hst_eq.2.1]; exact hep)
          (by rw [hst_eq.2.1, hst_eq.2.2]; exact hcap)
          (by rw [hst_eq.1]) (by rw [hst_eq.2.2, Nat.add_zero]) ?_ ?_
        · intro x hx; rw [hst_eq.1]; unfold unifiedStepReceived at hx
          cases msg with
          | ping _ | sync _ => cases hx
          | feedback _ _ _ => simp only [↓reduceIte] at hx; cases hx
          | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> cases hx
          | audio _ _ _ _ _ _ => simp at hx
          | pong _ _ _ =>
              dsimp only at hx; unfold unifiedReceivePong at hx; simp only [↓reduceIte] at hx
              cases he : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac up.base now _ with
              | none => rw [he] at hx; cases hx
              | some e =>
                  rw [he] at hx; dsimp only at hx; split_ifs at hx
                  · simp only [List.mem_singleton] at hx; rw [hx]; exact h0.1.le
                  · cases hx
        · intro x hx; rw [hst_eq.1]; unfold unifiedStepReceived at hx
          cases msg with
          | ping _ | pong _ _ _ | sync _ => cases hx
          | edgeReport _ _ => dsimp only at hx; split_ifs at hx <;> cases hx
          | audio _ _ _ _ _ _ => simp at hx
          | feedback fbEpoch missing stats =>
              simp only [↓reduceIte] at hx
              have hfb : ∀ (st' : UnifiedState H R ℝ), st'.epochId = st.epochId →
                  ∀ y ∈ (unifiedReceiveFeedback cfg up.knobs up.base orig st' now fbEpoch
                    missing stats).2,
                    MsgEpOk st.epochId y.2.1 := by
                intro st' he' y hy; unfold unifiedReceiveFeedback at hy; dsimp only at hy
                have hfg : ∀ (step : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) → ℕ →
                      List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                    (∀ acc s, (∀ z ∈ acc.1, MsgEpOk st.epochId z.2.1) →
                      ∀ z ∈ (step acc s).1, MsgEpOk st.epochId z.2.1) →
                    ∀ (qAll : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
                      (∀ z ∈ acc.1, MsgEpOk st.epochId z.2.1) →
                      ∀ z ∈ (qAll.foldl step acc).1, MsgEpOk st.epochId z.2.1 := by
                  intro step hstep qAll; induction qAll with
                  | nil => intro acc hacc; exact hacc
                  | cons b bs ihb => intro acc hacc; exact ihb _ (hstep acc b hacc)
                by_cases hpaced : ((st'.log .audioRetx orig).all fun z =>
                    decide (up.knobs.retxPace ≤ now - z.1)) = true
                · rw [ite_eq_left hpaced] at hy
                  refine hfg _ (fun acc s hacc z hz => ?_) _ _ (fun _ h => by cases h) y hy
                  by_cases hcond : acc.1.length < up.base.arqBatchCap
                      ∧ (!onRetxCooldown up.base.retxCooldown acc.2 now s) = true
                  · rw [ite_eq_left hcond] at hz
                    cases hfd : st'.cache.find? fun e =>
                        decide (e.1 = s ∧ now - e.2.2.1 ≤ up.base.maxLat) with
                    | none => rw [hfd] at hz; exact hacc z hz
                    | some v =>
                        rw [hfd] at hz; rcases List.mem_append.mp hz with h1 | h2
                        · exact hacc z h1
                        · simp only [List.mem_singleton] at h2; rw [h2]; exact he'.le
                  · rw [ite_eq_right hcond] at hz; exact hacc z hz
                · rw [ite_eq_right hpaced] at hy; cases hy
              exact hfb _ h0.1 x hx
  have hstep_rem : ∀ (h : H), h ≠ dep.sender → ∀ (epS : ℕ) (st : UnifiedState H R ℝ)
      (ev : HostEvent H R ℝ),
      st.epochId ≤ epS →
      (∀ orig msg br stp, ev.obs = .received orig msg br stp → MsgEpOk epS msg) →
      let res := unifiedStepHost Nat.floor Int.floor cfg up h st ev
      res.1.epochId ≤ epS
        ∧ ∀ dst msg sym, (dst, msg, sym) ∈ res.2.sends → MsgEpOk epS msg := by
    intro h hh epS st ⟨now, obs⟩ hep hmsg
    set st0 := if st.ticking then st else { st with epochStart := now }
    have h0 : st0.epochId = st.epochId := by dsimp only [st0]; split_ifs <;> rfl
    have hfrom : ∀ (o : UnifiedOutcome H R ℝ),
        o.state.epochId ≤ epS → (∀ x ∈ o.ctrl, MsgEpOk epS x.2) →
        let audio := if h = cfg.sender then o.audio else []
        let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun c => (c.1, c.2, none)
        let gated := gateSends (unifiedLaneBudget up.base)
          (fun s => if s.isSome then cfg.capBlock else 0) physRateBound now o.state.log cands
        o.state.epochId ≤ epS
          ∧ ∀ dst msg sym, (dst, msg, sym) ∈ gated.2 → MsgEpOk epS msg := fun o ho hc =>
      ⟨ho, fun dst msg sym hm => by
        rcases List.mem_append.mp (gateSends_mem hm) with h' | h'
        · rw [List.mem_map] at h'; obtain ⟨x, hx, _⟩ := h'
          simp [show h ≠ cfg.sender from hh] at hx
        · rw [List.mem_map] at h'; obtain ⟨x, hx, hxe⟩ := h'
          simp only [Prod.mk.injEq] at hxe; rw [← hxe.2.1]; exact hc x hx⟩
    cases obs with
    | handed frames rep =>
        unfold unifiedStepHost; dsimp only
        exact hfrom _ (by unfold unifiedStepHanded; dsimp only; rw [h0]; exact hep)
          (fun _ h => by cases h)
    | asked r' outs rep =>
        unfold unifiedStepHost; dsimp only
        exact hfrom _ (by unfold unifiedStepAsked; dsimp only; rw [h0]; exact hep)
          (fun _ h => by cases h)
    | timer =>
        unfold unifiedStepHost; dsimp only
        refine hfrom (unifiedStepTimer cfg up h st0 now)
          (by unfold unifiedStepTimer; simp only [show h ≠ cfg.sender from hh, ↓reduceIte];
              rw [h0]; exact hep)
          (fun x hx => ?_)
        unfold unifiedStepTimer at hx; simp only [show h ≠ cfg.sender from hh, ↓reduceIte] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; trivial
            · split_ifs at hx
              · rw [List.mem_filterMap] at hx; obtain ⟨d, _, hs⟩ := hx
                by_cases hd : d = cfg.sender
                · simp only [hd, ↓reduceIte] at hs; cases hs
                · simp only [hd, ↓reduceIte] at hs
                  cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                    up.knobs.slopePenFrac up.base now (st0.probes d) with
                  | none => rw [hpe] at hs; cases hs
                  | some e =>
                      rw [hpe] at hs; simp only [Option.map_some, Option.some.injEq] at hs
                      rw [← hs]; trivial
              · cases hx
          · split_ifs at hx
            · cases hx
            · simp only [List.mem_singleton] at hx; rw [hx]; trivial
        · rw [List.mem_filterMap] at hx; obtain ⟨d, _, hs⟩ := hx
          cases hpd : st0.pend d with
          | none => rw [hpd] at hs; cases hs
          | some _ =>
              rw [hpd] at hs; simp only [Option.map_some, Option.some.injEq] at hs
              rw [← hs]; trivial
    | received orig msg brought stamp =>
        have hm := hmsg orig msg brought stamp rfl
        unfold unifiedStepHost; dsimp only
        refine hfrom (unifiedStepReceived cfg up h st0 now orig msg brought stamp) ?_ ?_
        · unfold unifiedStepReceived; cases msg with
          | ping _ => dsimp only; split_ifs <;> (rw [h0]; exact hep)
          | pong _ _ _ =>
              dsimp only; unfold unifiedReceivePong
              simp only [show h ≠ cfg.sender from hh, ↓reduceIte]
              split_ifs <;> (rw [h0]; exact hep)
          | edgeReport _ _ =>
              simp only [show h ≠ cfg.sender from hh, false_and, ↓reduceIte]; rw [h0]; exact hep
          | sync info =>
              simp only [show h ≠ cfg.sender from hh, ↓reduceIte]
              unfold unifiedApplySync; dsimp only; split_ifs <;>
                first | exact hm | (rw [h0]; exact hep)
          | audio _ _ _ _ _ info =>
              simp only [show h ≠ cfg.sender from hh, false_or]
              split_ifs
              · rw [h0]; exact hep
              · unfold unifiedReceiveAudio unifiedApplySync; dsimp only
                split_ifs <;> first | exact hm | (rw [h0]; exact hep)
          | feedback _ _ _ =>
              simp only [show h ≠ cfg.sender from hh, ↓reduceIte]; rw [h0]; exact hep
        · intro x hx; unfold unifiedStepReceived at hx; cases msg with
          | ping _ | sync _ => cases hx
          | pong _ _ _ =>
              dsimp only at hx; unfold unifiedReceivePong at hx
              simp only [show h ≠ cfg.sender from hh, ↓reduceIte] at hx; cases hx
          | edgeReport _ _ | feedback _ _ _ =>
              simp only [show h ≠ cfg.sender from hh, false_and, ↓reduceIte] at hx; cases hx
          | audio _ _ _ _ _ _ =>
              dsimp only at hx; split_ifs at hx
              · cases hx
              · unfold unifiedReceiveAudio at hx; dsimp only at hx
                split_ifs at hx <;>
                  first | (simp only [List.mem_singleton] at hx; rw [hx]; trivial) | cases hx
  have hmsg_mono : ∀ {a b : ℕ} {m : Msg H R ℝ}, a ≤ b → MsgEpOk a m → MsgEpOk b m :=
    fun {_ _ m} hab hm => by cases m <;> first | exact le_trans hm hab | trivial
  have hhandle : ∀ (cs cs0 : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg H R ℝ × CodedSend)),
      cs0.views = cs.views →
      let stAt0 := fun h' => (runUnifiedHostStep Nat.floor Int.floor cfg up h'
        ((cs.views h').map toHostEvent)).1
      let stS0 := stAt0 dep.sender
      (stS0.epochId : ℝ) * knobs.adaptTime ≤ (stS0.epochCap : ℝ) * cfg.blockDur →
      stS0.epochCap ≤ stS0.capCount → stS0.capCount = cs.handedNext →
      (∀ h', (stAt0 h').epochId ≤ stS0.epochId) →
      (∀ m ∈ cs0.inFlight, MsgEpOk stS0.epochId m.contents.1) →
      (∀ orig msg br stp, obs = .received orig msg br stp → MsgEpOk stS0.epochId msg.1) →
      let cs' := cs0.handle σ w la h₀ t obs
      let stAt' := fun h' => (runUnifiedHostStep Nat.floor Int.floor cfg up h'
        ((cs'.views h').map toHostEvent)).1
      let stS' := stAt' dep.sender
      (stS'.epochId : ℝ) * knobs.adaptTime ≤ (stS'.epochCap : ℝ) * cfg.blockDur
        ∧ stS'.epochCap ≤ stS'.capCount
        ∧ stS'.capCount = cs.handedNext
            + (if h₀ = dep.sender then match obs with | .handed _ _ => 1 | _ => 0 else 0)
        ∧ (∀ h', (stAt' h').epochId ≤ stS'.epochId)
        ∧ (∀ m ∈ cs'.inFlight, MsgEpOk stS'.epochId m.contents.1) := by
    intro cs cs0 h₀ t obs hv0 stAt0 stS0 hep0 hcap0 hcc0 hrem0 hfl0 hobs cs' stAt' stS'
    have hv_eq := handle_views_eq_pl σ w la cs0 h₀ t obs
    set now := (w.clock h₀).read t
    set ev : HostEvent H R ℝ := toHostEvent ⟨now, obs⟩
    have hev_msg : ∀ orig msg br stp, ev.obs = .received orig msg br stp →
        MsgEpOk stS0.epochId msg := by
      intro orig msg br stp hrec; dsimp only [ev] at hrec
      cases hobs_eq : obs with
      | received o' m' b' s' =>
          rw [hobs_eq] at hrec; simp only [toHostEvent, toObs, Obs.received.injEq] at hrec
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hrec; exact hobs _ _ _ _ hobs_eq
      | handed _ _ | asked _ _ _ | timer => rw [hobs_eq] at hrec; simp [toHostEvent, toObs] at hrec
    have hfl_push : ∀ (ep' : ℕ), stS0.epochId ≤ ep' →
        (∀ dst msg sym, (dst, msg, sym) ∈
          (unifiedStepHost Nat.floor Int.floor cfg up h₀ (stAt0 h₀) ev).2.sends →
          MsgEpOk ep' msg) →
        ∀ m ∈ cs'.inFlight, MsgEpOk ep' m.contents.1 := by
      intro ep' hle hs
      unfold cs' CodedState.handle CodedState.sendAll
      have hfold : ∀ (held : Finset ℕ) (l : List (H × (Msg H R ℝ × CodedSend)))
          (s : CodedState H R (Msg H R ℝ)),
          (∀ m ∈ s.inFlight, MsgEpOk ep' m.contents.1) →
          (∀ x ∈ l, MsgEpOk ep' x.2.1) →
          ∀ m ∈ (l.foldl (fun s' x => s'.send w h₀ t x.1 x.2.1 (x.2.2.authorize held)) s).inFlight,
            MsgEpOk ep' m.contents.1 := by
        intro held l; induction l with
        | nil => intro s hs' _; exact hs'
        | cons a tl ih =>
            intro s hs' hl m hm
            refine ih _ (fun m' hm' => ?_) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hm
            unfold CodedState.send at hm'; dsimp only at hm'
            cases hd : w.network.deliver h₀ a.1 t (s.sentCount h₀ a.1) with
            | none => rw [hd] at hm'; exact hs' m' hm'
            | some tArr =>
                rw [hd] at hm'; simp only [List.mem_append, List.mem_singleton] at hm'
                exact hm'.elim (hs' m') (fun heq => heq ▸ hl a List.mem_cons_self)
      refine hfold _ _ _ (fun m hm => hmsg_mono hle (hfl0 m hm)) fun x hx => ?_
      rw [hv0] at hx
      change x ∈ ((runUnifiedHostStep Nat.floor Int.floor cfg up h₀
        ((cs.views h₀ ++ [Event.mk now obs]).map toHostEvent)).2.toCodedAction up.base.fecK
        cfg.capBlock).sends at hx
      rw [List.map_append, List.map_singleton, runUnifiedHostStep_append_pl] at hx
      simp only [HostAction.toCodedAction, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx; exact hs y.1 y.2.1 y.2.2 hy
    by_cases hh : h₀ = dep.sender
    · subst hh
      have hstS' : stS' = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender stS0 ev).1 := by
        dsimp only [stS', stAt', cs']; rw [congrFun hv_eq dep.sender, hv0, Function.update_self,
          List.map_append, List.map_singleton, runUnifiedHostStep_append_pl]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hstep_sender stS0 ev hep0 hcap0
      have hobs_m : ∀ (o : Observation H R (Msg H R ℝ × CodedSend)),
          (match (toHostEvent ⟨now, o⟩).obs with | .handed _ _ => 1 | _ => 0)
            = (match o with | .handed _ _ => 1 | _ => 0) := fun o => by cases o <;> rfl
      refine ⟨hstS' ▸ h1, hstS' ▸ h2, ?_, fun h' => ?_, ?_⟩
      · rw [hstS', h4, hcc0]; simp only [ev, hobs_m obs, ↓reduceIte]
      · by_cases h's : h' = dep.sender
        · subst h's; exact le_rfl
        · have hst_h' : stAt' h' = stAt0 h' := by
            dsimp only [stAt', cs']; rw [congrFun hv_eq h', hv0, Function.update_of_ne h's]
          rw [hst_h', hstS']; exact (hrem0 h').trans h3
      · rw [hstS']; exact hfl_push _ h3 h5
    · have hstS' : stS' = stS0 := by
        dsimp only [stS', stAt', cs']; rw [congrFun hv_eq dep.sender, hv0,
          Function.update_of_ne (Ne.symm hh)]
      obtain ⟨h1, h2⟩ := hstep_rem h₀ hh stS0.epochId (stAt0 h₀) ev (hrem0 h₀) hev_msg
      refine ⟨hstS' ▸ hep0, hstS' ▸ hcap0, by rw [hstS', hcc0, ite_eq_right hh, Nat.add_zero],
        fun h' => ?_, ?_⟩
      · rw [hstS']
        by_cases h'0 : h' = h₀
        · subst h'0
          have hst_h' :
              stAt' h' = (unifiedStepHost Nat.floor Int.floor cfg up h' (stAt0 h') ev).1 := by
            dsimp only [stAt', cs']; rw [congrFun hv_eq h', hv0, Function.update_self,
              List.map_append, List.map_singleton, runUnifiedHostStep_append_pl]
          rw [hst_h']; exact h1
        · have hst_h' : stAt' h' = stAt0 h' := by
            dsimp only [stAt', cs']; rw [congrFun hv_eq h', hv0, Function.update_of_ne h'0]
          rw [hst_h']; exact hrem0 h'
      · rw [hstS']; exact hfl_push _ le_rfl h2
  have hall : ∀ k,
      let stS := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
      (stS.epochId : ℝ) * knobs.adaptTime ≤ (stS.epochCap : ℝ) * cfg.blockDur
        ∧ stS.epochCap ≤ stS.capCount ∧ stS.capCount = (σ.states w la k).handedNext
        ∧ (∀ h : H, (unifiedHostStateAt dep lookahead c u knobs w la h k).epochId
            ≤ stS.epochId)
        ∧ (∀ m ∈ (σ.states w la k).inFlight, MsgEpOk stS.epochId m.contents.1) := by
    intro k; induction k with
    | zero =>
        refine ⟨by simp [unifiedHostStateAt, runUnifiedHostStep, UnifiedState.init,
          CodedSolution.states, CodedState.start, State.start], le_rfl, rfl, fun _ => le_rfl,
          fun m hm => by simp [CodedSolution.states, CodedState.start, State.start] at hm⟩
    | succ k ih =>
        obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih
        set cs := σ.states w la k
        have hstep_goal :
            let cs' := cs.step σ w la
            let stAt' := fun h' => (runUnifiedHostStep Nat.floor Int.floor cfg up h'
              ((cs'.views h').map toHostEvent)).1
            let stS' := stAt' dep.sender
            (stS'.epochId : ℝ) * knobs.adaptTime ≤ (stS'.epochCap : ℝ) * cfg.blockDur
              ∧ stS'.epochCap ≤ stS'.capCount ∧ stS'.capCount = cs'.handedNext
              ∧ (∀ h : H, (stAt' h).epochId ≤ stS'.epochId)
              ∧ (∀ m ∈ cs'.inFlight, MsgEpOk stS'.epochId m.contents.1) := by
          unfold CodedState.step
          cases he : earliest (cs.toState.key w) cs.toState.due with
          | none => exact ⟨ih1, ih2, ih3, ih4, ih5⟩
          | some ev0 =>
              cases ev0 with
              | handed b =>
                  dsimp only
                  have hb : b = cs.handedNext := by
                    rcases cs.toState.mem_due (earliest_spec _ _ _ he).1 with
                      h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h; rfl
                  subst hb
                  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                    .handed ((w.source.brings cs.handedNext).map fun m => (m, w.target m))
                      (w.source.reported cs.handedNext)
                  have hres := hhandle cs cs w.sender (w.source.handed cs.handedNext) obs
                    rfl ih1 ih2 ih3 ih4 ih5 (fun _ _ _ _ h => by dsimp only [obs] at h; cases h)
                  simpa [obs, hws] using hres
              | asked r' b =>
                  dsimp only
                  set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                    .asked r' ((w.speaker r').block b) ((w.speaker r').reported b)
                  have hres := hhandle cs cs (w.host r') ((w.speaker r').asked b) obs
                    rfl ih1 ih2 ih3 ih4 ih5 (fun _ _ _ _ h => by dsimp only [obs] at h; cases h)
                  have hhn : (cs.handle σ w la (w.host r') ((w.speaker r').asked b) obs).handedNext
                      = cs.handedNext := (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
                  simpa [obs, hhn] using hres
              | timer q =>
                  dsimp only
                  cases htm : cs.timers[q]? with
                  | none => exact ⟨ih1, ih2, ih3, ih4, ih5⟩
                  | some tm =>
                      have hres := hhandle cs { cs with timers := cs.timers.eraseIdx q }
                        tm.host tm.time .timer rfl ih1 ih2 ih3 ih4 ih5
                        (fun _ _ _ _ h => by cases h)
                      have hhn : ({ cs with timers := cs.timers.eraseIdx q }.handle σ w la tm.host
                          tm.time .timer).handedNext = cs.handedNext :=
                        (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
                      simpa [hhn] using hres
              | arrival q =>
                  dsimp only
                  cases hq : cs.inFlight[q]? with
                  | none => exact ⟨ih1, ih2, ih3, ih4, ih5⟩
                  | some m =>
                      have hm_in : m ∈ cs.inFlight := List.mem_of_getElem? hq
                      set obs : Observation H R (Msg H R ℝ × CodedSend) :=
                        .received m.origin m.contents (cs.brought m)
                          ((w.clock m.destination).read m.reached)
                      have hres := hhandle cs { cs with inFlight := cs.inFlight.eraseIdx q }
                        m.destination m.arrival obs
                        rfl ih1 ih2 ih3 ih4 (fun m' hm' => ih5 m' (List.mem_of_mem_eraseIdx hm'))
                        (fun _ _ _ _ heq => by
                          dsimp only [obs] at heq; cases heq; exact ih5 m hm_in)
                      have hhn : ({ cs with inFlight := cs.inFlight.eraseIdx q }.handle σ w la
                          m.destination m.arrival obs).handedNext = cs.handedNext :=
                        (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
                      simpa [obs, hhn] using hres
        exact hstep_goal
  exact ⟨(hall n).1, (hall n).2.1, (hall n).2.2.1, (hall n).2.2.2.1⟩

/-- **Exact `epochId` monotonicity & `excess` constancy within an epoch:**
on every host `h`, `st.epochId` is monotone non-decreasing along the run, and whenever
`(st h n₁).epochId = (st h n₂).epochId` (`n₁ ≤ n₂`), `(st h n₁).excess = (st h n₂).excess`! -/
theorem unifiedHostStateAt_epochId_mono_and_excess_const (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    (∀ n₁ n₂, n₁ ≤ n₂ → (stAt n₁).epochId ≤ (stAt n₂).epochId)
      ∧ (∀ n₁ n₂, n₁ ≤ n₂ → (stAt n₁).epochId = (stAt n₂).epochId →
          (stAt n₁).excess = (stAt n₂).excess) := by
  intro stAt
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  have hstep : ∀ (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ),
      let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1
      st.epochId ≤ st'.epochId ∧ (st.epochId = st'.epochId → st.excess = st'.excess) := by
    intro st ⟨now, obs⟩
    have happly : ∀ (s0 : UnifiedState H R ℝ) (info : SyncInfo R ℝ),
        s0.epochId = st.epochId → s0.excess = st.excess →
        st.epochId ≤ (unifiedApplySync up.knobs.latGrid s0 info).epochId
          ∧ (st.epochId = (unifiedApplySync up.knobs.latGrid s0 info).epochId
              → st.excess = (unifiedApplySync up.knobs.latGrid s0 info).excess) := by
      intro s0 info he hx; unfold unifiedApplySync; dsimp only
      by_cases hgt : s0.epochId < info.epochId
      · simp only [hgt, ↓reduceIte]
        split_ifs <;> (dsimp only; exact ⟨by omega, fun hEq => by omega⟩)
      · simp only [hgt, ↓reduceIte]; split_ifs <;>
          (dsimp only; exact ⟨by omega, fun _ => hx.symm⟩)
    have hcore : ∀ (st0 : UnifiedState H R ℝ),
        st0.epochId = st.epochId → st0.excess = st.excess →
        let out := match obs with
          | .handed frames rep => unifiedStepHanded cfg up h st0 now frames rep
          | .asked r' outs rep => unifiedStepAsked Nat.floor cfg up h st0 now r' outs rep
          | .received orig msg brought stamp =>
              unifiedStepReceived cfg up h st0 now orig msg brought stamp
          | .timer => unifiedStepTimer cfg up h st0 now
        st.epochId ≤ out.state.epochId
          ∧ (st.epochId = out.state.epochId → st.excess = out.state.excess) := by
      intro st0 h0e h0x
      cases obs with
      | handed frames rep =>
          dsimp only; unfold unifiedStepHanded; dsimp only; rw [h0e, h0x]
          exact ⟨le_rfl, fun _ => rfl⟩
      | asked r' outs rep =>
          dsimp only; unfold unifiedStepAsked; dsimp only; rw [h0e, h0x]
          exact ⟨le_rfl, fun _ => rfl⟩
      | received orig msg brought stamp =>
          dsimp only; unfold unifiedStepReceived; cases msg with
          | ping _ | edgeReport _ _ =>
              dsimp only; split_ifs <;> (dsimp only; rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩)
          | pong _ _ _ =>
              dsimp only; unfold unifiedReceivePong; dsimp only
              by_cases hh : h = cfg.sender
              · simp only [hh, ↓reduceIte]
                set pe := unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                  up.knobs.slopePenFrac up.base now
                cases pe _ <;>
                  (dsimp only; rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩)
              · simp only [hh, ↓reduceIte]
                split_ifs <;> (dsimp only; rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩)
          | sync info =>
              dsimp only; split_ifs
              · rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩
              · exact happly _ info h0e h0x
          | audio _ _ _ _ _ info =>
              dsimp only; split_ifs
              · rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩
              · unfold unifiedReceiveAudio; dsimp only; exact happly _ info h0e h0x
          | feedback _ _ _ =>
              dsimp only; split_ifs
              · unfold unifiedReceiveFeedback; dsimp only
                rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩
              · rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩
      | timer =>
          dsimp only; unfold unifiedStepTimer; dsimp only
          by_cases hh : h = cfg.sender
          · simp only [hh, ↓reduceIte]; split_ifs with hdone
            · refine ⟨by rw [h0e]; omega, fun hEq => by rw [h0e] at hEq; omega⟩
            · rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩
          · simp only [hh, ↓reduceIte]; rw [h0e, h0x]; exact ⟨le_rfl, fun _ => rfl⟩
    have hres := hcore (if st.ticking then st else { st with epochStart := now })
      (by split_ifs <;> rfl) (by split_ifs <;> rfl)
    unfold unifiedStepHost; dsimp +zetaHave only
    cases obs <;> exact hres
  have hsucc : ∀ n, (stAt n).epochId ≤ (stAt (n + 1)).epochId
      ∧ ((stAt n).epochId = (stAt (n + 1)).epochId → (stAt n).excess = (stAt (n + 1)).excess) := by
    intro n
    have hvc : (σ.states w la (n + 1)).views h = (σ.states w la n).views h
        ∨ ∃ ev, (σ.states w la (n + 1)).views h = (σ.states w la n).views h ++ [ev] := by
      set cs := σ.states w la n
      have hcase : ∀ (cs0 : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
          (obs : Observation H R (Msg H R ℝ × CodedSend)),
          cs0.views = cs.views →
          (cs0.handle σ w la h₀ t obs).views h = cs.views h
            ∨ ∃ ev, (cs0.handle σ w la h₀ t obs).views h = cs.views h ++ [ev] := by
        intro cs0 h₀ t obs hv0
        rw [congrFun (handle_views_eq_pl σ w la cs0 h₀ t obs) h, hv0]
        by_cases hh : h = h₀
        · subst hh; exact Or.inr ⟨_, Function.update_self ..⟩
        · exact Or.inl (Function.update_of_ne hh ..)
      change (cs.step σ w la).views h = cs.views h
        ∨ ∃ ev, (cs.step σ w la).views h = cs.views h ++ [ev]
      unfold CodedState.step
      cases earliest (cs.toState.key w) cs.toState.due with
      | none => exact Or.inl rfl
      | some ev0 =>
          cases ev0 with
          | handed b => dsimp only; exact hcase cs w.sender (w.source.handed b) _ rfl
          | asked r' b => dsimp only; exact hcase cs (w.host r') ((w.speaker r').asked b) _ rfl
          | timer q =>
              dsimp only; cases htm : cs.timers[q]? with
              | none => exact Or.inl rfl
              | some tm =>
                  exact hcase { cs with timers := cs.timers.eraseIdx q } tm.host tm.time .timer rfl
          | arrival q =>
              dsimp only; cases hq : cs.inFlight[q]? with
              | none => exact Or.inl rfl
              | some m =>
                  exact hcase { cs with inFlight := cs.inFlight.eraseIdx q } m.destination
                    m.arrival (.received m.origin m.contents (cs.brought m)
                      ((w.clock m.destination).read m.reached)) rfl
    rcases hvc with hsame | ⟨ev, happ⟩
    · have hEq : stAt (n + 1) = stAt n := by
        dsimp only [stAt]; unfold unifiedHostStateAt; rw [hsame]
      rw [hEq]; exact ⟨le_rfl, fun _ => rfl⟩
    · have hEq : stAt (n + 1) = (unifiedStepHost Nat.floor Int.floor cfg up h (stAt n)
          (toHostEvent ev)).1 := by
        dsimp only [stAt]; unfold unifiedHostStateAt
        rw [happ, List.map_append, List.map_singleton, runUnifiedHostStep_append_pl]
      rw [hEq]; exact hstep (stAt n) (toHostEvent ev)
  have hmono : ∀ n₁ n₂, n₁ ≤ n₂ → (stAt n₁).epochId ≤ (stAt n₂).epochId := fun n₁ n₂ hle => by
    induction n₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (hsucc m).1
  refine ⟨hmono, fun n₁ n₂ hle hEq => ?_⟩
  induction n₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      have hmid : (stAt n₁).epochId = (stAt m).epochId := by
        have h1 := hmono n₁ m hm; have h2 := (hsucc m).1; omega
      exact (ih hmid).trans ((hsucc m).2 (hmid.symm.trans hEq))

/-- **Factor-of-2 positive-variation bound (`sum_pos_diff_le_half_span`):**
for ANY sequence `E : ℕ → ℝ` bounded in `[0, M]` (`0 ≤ M`) that changes at most `N` times on
`Finset.range K`, the total upward variation satisfies
`∑ i ∈ Finset.range K, max 0 (E (i + 1) - E i) ≤ (M / 2) * ((N : ℝ) + 1)`! -/
theorem sum_pos_diff_le_half_span {E : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ i, 0 ≤ E i ∧ E i ≤ M) (K : ℕ) :
    let chg := ((Finset.range K).filter fun i => E (i + 1) ≠ E i).card
    (∑ i ∈ Finset.range K, max 0 (E (i + 1) - E i)) ≤ (M / 2) * ((chg : ℝ) + 1) := by
  intro chg
  have htel : (∑ i ∈ Finset.range K, max 0 (E (i + 1) - E i))
      - (∑ i ∈ Finset.range K, max 0 (E i - E (i + 1))) = E K - E 0 := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i, max 0 (E (i + 1) - E i) - max 0 (E i - E (i + 1)) = E (i + 1) - E i := by
      intro i; by_cases h : E i ≤ E (i + 1)
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [hpt]; exact Finset.sum_range_sub E K
  have hsum_abs : (∑ i ∈ Finset.range K, max 0 (E (i + 1) - E i))
      + (∑ i ∈ Finset.range K, max 0 (E i - E (i + 1))) ≤ M * (chg : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i ∈ Finset.range K,
        max 0 (E (i + 1) - E i) + max 0 (E i - E (i + 1))
          ≤ if E (i + 1) ≠ E i then M else 0 := by
      intro i _
      by_cases hne : E (i + 1) ≠ E i
      · rw [ite_eq_left hne]
        have h1 := hbd i; have h2 := hbd (i + 1)
        by_cases hle : E i ≤ E (i + 1)
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · rw [ite_eq_right hne]; push Not at hne; rw [hne, sub_self, max_self, add_zero]
    calc _ ≤ ∑ i ∈ Finset.range K, (if E (i + 1) ≠ E i then M else 0) := Finset.sum_le_sum hpt
      _ = M * (chg : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
            mul_comm]
  have hEK : E K - E 0 ≤ M := by linarith [(hbd K).2, (hbd 0).1]
  linarith

/-- **Per-speaker zero-assumption empirical ERM gap bound
(`chooseWindowExcess_ge_of_empirical_gap`):**
for ANY speaker `r : Fin R` and ANY two grid indices `j_lo < j_hi`, if the empirical tail drop
`(aboveTab[j_lo] - aboveTab[j_hi]) / total ≥ Δq` beats the worst-case sync + linear + tracking
cost of moving speaker `r` up to `j_hi`, then `chooseWindowExcess` MUST select at least
`G ⟨j_lo + 1, _⟩` for speaker `r` — independent of all other speakers and `mStar`! -/
theorem chooseWindowExcess_ge_of_empirical_gap (latGrid : ℕ+) (p : ProtocolParams ℝ)
    (hM : 0 ≤ p.maxLat) (htrk : 0 ≤ p.weights.tracking) (hlat : 0 ≤ p.weights.latency)
    (hsync : 0 ≤ p.weights.sync) (hmis : 0 ≤ p.weights.missed)
    (hdisc : 0 ≤ p.weights.discontinuities) (tgtLat : ℝ)
    (winStats : Fin R → SpeakerStats) (r : Fin R) (j_lo j_hi : Fin ((latGrid : ℕ) + 1))
    (hlt : j_lo.val < j_hi.val) (htot : 0 < (winStats r).total) {Δq : ℝ}
    (hgap : Δq ≤ ((((suffixStrictSums (winStats r).counts).getD j_lo.val 0 : ℕ) : ℝ)
        - (((suffixStrictSums (winStats r).counts).getD j_hi.val 0 : ℕ) : ℝ))
      / ((winStats r).total : ℝ))
    (hdom : p.weights.sync * p.maxLat ^ 2
        + unifiedExcessLinearWeight p tgtLat * unifiedLatencyGrid latGrid p.maxLat j_hi
        + p.weights.tracking * (unifiedLatencyGrid latGrid p.maxLat j_hi) ^ 2
      < (p.weights.missed + p.weights.discontinuities) * Δq) :
    unifiedLatencyGrid latGrid p.maxLat ⟨j_lo.val + 1, by omega⟩
      ≤ chooseWindowExcess latGrid p tgtLat winStats r := by
  set G := unifiedLatencyGrid latGrid p.maxLat
  set aboveTab := fun r' => suffixStrictSums (winStats r').counts
  set cost := excessLevelCostFromTab latGrid p tgtLat winStats aboveTab
  have hG_nn : ∀ j, 0 ≤ G j := unifiedLatencyGrid_nonneg latGrid hM
  have hG_le_M : ∀ j, G j ≤ p.maxLat := fun j => unifiedLatencyGrid_le_maxLat latGrid hM j
  have hlin_nn : 0 ≤ unifiedExcessLinearWeight p tgtLat := by
    unfold unifiedExcessLinearWeight; split_ifs; exact hlat; exact le_max_left _ _
  have habove_anti : ∀ (a b : ℕ), a ≤ b →
      (aboveTab r).getD b 0 ≤ (aboveTab r).getD a 0 := by
    intro a b hab
    have haux : ∀ (l : List ℕ) (i j : ℕ), i ≤ j →
        (suffixStrictSums l).getD j 0 ≤ (suffixStrictSums l).getD i 0 := by
      intro l
      have hrec : ∀ (xs : List ℕ), ∀ i j, i ≤ j →
          (suffixStrictSums xs).getD j 0 ≤ (suffixStrictSums xs).getD i 0 := by
        intro xs; induction xs with
        | nil => intro i j _; simp [suffixStrictSums]
        | cons x rest ih =>
            have hcons : ∀ (k : ℕ), (suffixStrictSums (x :: rest)).getD k 0
                = if k = 0 then rest.sum else (suffixStrictSums rest).getD (k - 1) 0 := by
              intro k
              unfold suffixStrictSums
              -- `suffixStrictSums` accumulates strict suffix sums from the right.
              have hfold : ∀ (ys : List ℕ) (acc : ℕ) (res : List ℕ),
                  (ys.foldr (fun c (p : ℕ × List ℕ) => (p.1 + c, p.1 :: p.2)) (acc, res)).2
                    = (ys.foldr (fun c (p : ℕ × List ℕ) => (p.1 + c, p.1 :: p.2)) (0, [])).2.map
                        (· + acc) ++ res
                  ∧ (ys.foldr (fun c (p : ℕ × List ℕ) => (p.1 + c, p.1 :: p.2)) (acc, res)).1
                    = ys.sum + acc := by
                intro ys; induction ys with
                | nil => intro acc res; simp
                | cons y tl ihy =>
                    intro acc res
                    have h1 := ihy acc res
                    have h2 := ihy 0 []
                    simp only [List.foldr_cons, List.sum_cons]
                    rw [h1.1, h1.2, h2.1, h2.2, List.map_cons, List.cons_append, Nat.add_zero]
                    exact ⟨by ring_nf, by omega⟩
              have h1 := hfold rest 0 []
              simp only [List.foldr_cons, h1.2, Nat.add_zero]
              cases k with
              | zero => simp
              | succ k' => simp
            intro i j hij
            rw [hcons i, hcons j]
            split_ifs with hj hi
            · exact le_rfl
            · omega
            · -- `i = 0`, `j > 0`: show `(suffixStrictSums rest).getD (j - 1) 0 ≤ rest.sum`.
              have hle_sum : ∀ (ys : List ℕ) (m : ℕ), (suffixStrictSums ys).getD m 0 ≤ ys.sum := by
                intro ys; induction ys with
                | nil => intro _; simp [suffixStrictSums]
                | cons y tl iht =>
                    intro m
                    have hfold1 : ∀ (l : List ℕ),
                        (l.foldr (fun c (p : ℕ × List ℕ) => (p.1 + c, p.1 :: p.2)) (0, [])).1
                          = l.sum := by
                      intro l; induction l with
                      | nil => simp
                      | cons z zs ihz =>
                          simp only [List.foldr_cons, List.sum_cons]; omega
                    unfold suffixStrictSums; simp only [List.foldr_cons, hfold1 tl]
                    cases m with
                    | zero => simp [List.sum_cons]
                    | succ m' =>
                        simp only [List.getD_cons_succ, List.sum_cons]
                        exact (iht m').trans (by omega)
              exact hle_sum rest (j - 1)
            · exact ih (i - 1) (j - 1) (by omega)
      exact hrec l
    exact haux (winStats r).counts a b hab
  have hstep_contra : ∀ (m jStar : Fin ((latGrid : ℕ) + 1)),
      cost r m jStar ≤ cost r m j_hi →
      G ⟨j_lo.val + 1, by omega⟩ ≤ G jStar := by
    intro m jStar hmin
    by_contra hltG
    have hj_le : jStar.val ≤ j_lo.val := by
      by_contra hgt
      exact hltG (unifiedLatencyGrid_mono latGrid hM (a := ⟨j_lo.val + 1, by omega⟩) (b := jStar)
        (show j_lo.val + 1 ≤ jStar.val by omega))
    have hab := habove_anti jStar.val j_lo.val hj_le
    have htot_ne : (winStats r).total ≠ 0 := htot.ne'
    have htot_pos : (0 : ℝ) < ((winStats r).total : ℝ) := Nat.cast_pos.mpr htot
    unfold cost excessLevelCostFromTab at hmin; dsimp only at hmin
    rw [ite_eq_right htot_ne, ite_eq_right htot_ne] at hmin
    have hsync_hi : p.weights.sync * (G j_hi - G m) ^ 2 ≤ p.weights.sync * p.maxLat ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hsync
      have h1 := hG_nn j_hi; have h2 := hG_le_M j_hi
      have h3 := hG_nn m; have h4 := hG_le_M m
      nlinarith
    have hlo_nn : 0 ≤ p.weights.sync * (G jStar - G m) ^ 2
        + (unifiedExcessLinearWeight p tgtLat * G jStar + p.weights.tracking * (G jStar) ^ 2) :=
      add_nonneg (mul_nonneg hsync (sq_nonneg _))
        (add_nonneg (mul_nonneg hlin_nn (hG_nn jStar)) (mul_nonneg htrk (sq_nonneg _)))
    have hdiff_rate : Δq ≤ (((winStats r).unrecovered + (aboveTab r).getD jStar.val 0 : ℕ) : ℝ)
          / ((winStats r).total : ℝ)
        - (((winStats r).unrecovered + (aboveTab r).getD j_hi.val 0 : ℕ) : ℝ)
          / ((winStats r).total : ℝ) := by
      have hab_r : (((aboveTab r).getD j_lo.val 0 : ℕ) : ℝ)
          ≤ (((aboveTab r).getD jStar.val 0 : ℕ) : ℝ) := by exact_mod_cast hab
      refine hgap.trans ?_
      rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ htot_pos.le
      push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_rate (add_nonneg hmis hdisc)
    linarith
  unfold chooseWindowExcess
  split_ifs with hsync0
  · exact hstep_contra 0 (argminFin (cost r 0)) (argminFin_le (cost r 0) j_hi)
  · set mStar := argminFin fun m => ∑ r' : Fin R, cost r' m (argminFin (cost r' m))
    exact hstep_contra mStar (argminFin (cost r mStar)) (argminFin_le (cost r mStar) j_hi)

/-- **Top-of-grid ERM forcing corollary (`chooseWindowExcess_ge_of_above_tail`):**
instantiates `chooseWindowExcess_ge_of_empirical_gap` at `j_hi = Fin.last latGrid` (where
`(suffixStrictSums counts).getD latGrid 0 = 0` for any normalized `counts.length = latGrid + 1`),
showing symbolically how `c.sync`, `c.latency`, `c.tracking`, `c.missed`, `c.discontinuities`,
`p.maxLat`, and `latGrid` control ERM's lower envelope. -/
theorem chooseWindowExcess_ge_of_above_tail (latGrid : ℕ+) (p : ProtocolParams ℝ)
    (hM : 0 ≤ p.maxLat) (htrk : 0 ≤ p.weights.tracking) (hlat : 0 ≤ p.weights.latency)
    (hsync : 0 ≤ p.weights.sync) (hmis : 0 ≤ p.weights.missed)
    (hdisc : 0 ≤ p.weights.discontinuities) (tgtLat : ℝ)
    (winStats : Fin R → SpeakerStats) (r : Fin R)
    (hlen : (winStats r).counts.length = (latGrid : ℕ) + 1)
    (j_lo : Fin ((latGrid : ℕ) + 1)) (hlt : j_lo.val < (latGrid : ℕ))
    (htot : 0 < (winStats r).total) {Δq : ℝ}
    (hgap : Δq ≤ (((suffixStrictSums (winStats r).counts).getD j_lo.val 0 : ℕ) : ℝ)
      / ((winStats r).total : ℝ))
    (hdom : p.weights.sync * p.maxLat ^ 2
        + unifiedExcessLinearWeight p tgtLat * p.maxLat
        + p.weights.tracking * p.maxLat ^ 2
      < (p.weights.missed + p.weights.discontinuities) * Δq) :
    unifiedLatencyGrid latGrid p.maxLat ⟨j_lo.val + 1, by omega⟩
      ≤ chooseWindowExcess latGrid p tgtLat winStats r := by
  have hlast_zero : (suffixStrictSums (winStats r).counts).getD (latGrid : ℕ) 0 = 0 := by
    have haux : ∀ (l : List ℕ) (k : ℕ), l.length = k + 1 →
        (suffixStrictSums l).getD k 0 = 0 := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons x rest ih =>
          intro k hk
          cases k with
          | zero =>
              have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hk)
              subst hr; rfl
          | succ k' =>
              have hlen_r : rest.length = k' + 1 := by simpa using hk
              have hstep : ∀ (xs : List ℕ),
                  (suffixStrictSums (x :: xs)).getD (k' + 1) 0
                    = (suffixStrictSums xs).getD k' 0 := by
                intro xs; unfold suffixStrictSums; simp [List.foldr_cons]
              rw [hstep rest]; exact ih k' hlen_r
    exact haux (winStats r).counts (latGrid : ℕ) hlen
  have hG_last : unifiedLatencyGrid latGrid p.maxLat (Fin.last (latGrid : ℕ)) = p.maxLat :=
    unifiedLatencyGrid_last latGrid p.maxLat
  refine chooseWindowExcess_ge_of_empirical_gap latGrid p hM htrk hlat hsync hmis hdisc tgtLat
    winStats r j_lo (Fin.last (latGrid : ℕ)) (by simpa using hlt) htot (Δq := Δq) ?_ ?_
  · simp only [Fin.val_last, hlast_zero, Nat.cast_zero, sub_zero]; exact hgap
  · rw [hG_last]; exact hdom

end EpochCountAndVariation

/-! ## Section 3: Exact `1.0×` Muted + Resume-Gap-Deficit Missed-Sample Bound -/

section TightOneTimesMissed

/-- Per-sample resume-gap playout deficit: on a resume sample `k` after a nonempty mute gap
(`j + 1 < k`, where `j` is the latest played sample `< k`), records `max 0 ((k - j) - (y - x))`,
measuring how many frames playback fell behind real time across the mute gap. -/
def gapDeficitAt (plays : ℕ → Option ℝ) (k : ℕ) : ℝ := by
  classical
  exact match plays k with
  | none => 0
  | some y =>
      if ∃ i < k, (plays i).isSome then
        let j := Nat.findGreatest (fun i => (plays i).isSome) (k - 1)
        if j + 1 < k then
          match plays j with
          | some x => max 0 (((k - j : ℕ) : ℝ) - (y - x))
          | none => 0
        else 0
      else 0

theorem gapDeficitAt_nonneg (plays : ℕ → Option ℝ) (k : ℕ) : 0 ≤ gapDeficitAt plays k := by
  unfold gapDeficitAt
  cases plays k with
  | none => exact le_rfl
  | some y =>
      dsimp only; split_ifs
      · cases plays (Nat.findGreatest (fun i => (plays i).isSome) (k - 1)) with
        | none => exact le_rfl
        | some x => exact le_max_left _ _
      · exact le_rfl
      · exact le_rfl

private theorem missedAt_resume_le_sub_add_deficit {plays : ℕ → Option ℝ} {j k : ℕ} {x y : ℝ}
    (hjk : j + 1 < k) (hstep : 1 ≤ y - x)
    (hfg : Nat.findGreatest (fun i => (plays i).isSome) (k - 1) = j)
    (hx : plays j = some x) (hy : plays k = some y) :
    (missedAt plays k : ℝ)
      ≤ (y - x) - ((k - j : ℕ) : ℝ) + gapDeficitAt plays k := by
  have hex : ∃ i < k, (plays i).isSome := ⟨j, by omega, by simp [hx]⟩
  have hdef : gapDeficitAt plays k = max 0 (((k - j : ℕ) : ℝ) - (y - x)) := by
    unfold gapDeficitAt; rw [hy]; dsimp only
    rw [ite_eq_left hex, hfg, ite_eq_left hjk, hx]
  have hb0 : ⌊1 - (y - x)⌋.toNat = 0 :=
    Int.toNat_eq_zero.mpr (Int.floor_le_iff.mpr (by norm_num; linarith))
  unfold missedAt; rw [hy]; dsimp only; rw [ite_eq_left hex, hfg, hx]; dsimp only
  rw [hb0, add_zero, hdef]
  have hgap_cast : ((k - 1 - j : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by
    exact_mod_cast (show k - 1 - j + 1 = k - j by omega)
  by_cases hp : 0 ≤ ⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)
  · have hcast : ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℝ)
        = (⌊y - x - 1⌋ : ℝ) - ((k - 1 - j : ℕ) : ℝ) := by
      have h := Int.toNat_of_nonneg hp
      have hc : (((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat : ℤ) : ℝ)
          = ((⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)) : ℝ) := by exact_mod_cast h
      simpa only [Int.cast_natCast, Int.cast_sub] using hc
    rw [hcast]
    have hfl : (⌊y - x - 1⌋ : ℝ) ≤ y - x - 1 := Int.floor_le _
    linarith [le_max_left (0 : ℝ) (((k - j : ℕ) : ℝ) - (y - x))]
  · have hf0 : (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat = 0 :=
      Int.toNat_eq_zero.mpr (by omega)
    rw [hf0, Nat.cast_zero]
    linarith [le_max_right (0 : ℝ) (((k - j : ℕ) : ℝ) - (y - x))]

private theorem missedAt_cont_zero_pl {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    {k : ℕ} {x y : ℝ} (hpos : 0 < k) (hx : plays (k - 1) = some x) (hy : plays k = some y)
    (hadj : |y - x - 1| ≤ u) :
    missedAt plays k = 0 := by
  have hex : ∃ i < k, (plays i).isSome := ⟨k - 1, by omega, by simp [hx]⟩
  have hfg : Nat.findGreatest (fun i => (plays i).isSome) (k - 1) = k - 1 :=
    le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl (by simp [hx]))
  unfold missedAt; rw [hy]; dsimp only; rw [ite_eq_left hex, hfg, hx]; dsimp only
  have hab := abs_le.mp hadj
  have h1 : ⌊y - x - 1⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
  have h2 : ⌊1 - (y - x)⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
  rw [Nat.sub_self, Nat.cast_zero, sub_zero, Int.toNat_eq_zero.mpr h1, Int.toNat_eq_zero.mpr h2]

private theorem monotone_sum_missedAt_pot_one_plus_gap {plays : ℕ → Option ℝ} {u : ℝ}
    (_hu0 : 0 ≤ u) (hu1 : u < 1)
    (hadj : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hgap : ∀ j k x y, j + 1 < k → plays j = some x → plays k = some y →
      (∀ i, j < i → i < k → plays i = none) → 1 ≤ y - x) :
    ∀ K : ℕ,
      let Nnone : ℕ := ((Finset.range K).filter fun k => plays k = none).card
      (∀ k < K, plays k = none) ∧ (∑ k ∈ Finset.range K, (missedAt plays k : ℝ)) = (Nnone : ℝ)
      ∨ ∃ (k₁ kₘ : ℕ) (x₁ xₘ : ℝ) (Ncont : ℕ),
          k₁ ≤ kₘ ∧ kₘ < K ∧ plays k₁ = some x₁ ∧ plays kₘ = some xₘ
          ∧ (∀ j, kₘ < j → j < K → plays j = none)
          ∧ Ncont ≤ K
          ∧ (∑ k ∈ Finset.range K, (missedAt plays k : ℝ))
              ≤ (Nnone : ℝ) + (xₘ - x₁) - ((kₘ - k₁ : ℕ) : ℝ) + u * (Ncont : ℝ)
                + ∑ k ∈ Finset.range K, gapDeficitAt plays k := by
  intro K; induction K with
  | zero => left; exact ⟨fun _ h => by omega, by simp⟩
  | succ K ih =>
      have hcard_none : ((Finset.range (K + 1)).filter fun k => plays k = none).card
          = ((Finset.range K).filter fun k => plays k = none).card
            + if plays K = none then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hK : plays K = none
        · rw [ite_eq_left hK, ite_eq_left hK, Finset.card_insert_of_notMem (by simp)]
        · rw [ite_eq_right hK, ite_eq_right hK, Nat.add_zero]
      have hsum_m : (∑ k ∈ Finset.range (K + 1), (missedAt plays k : ℝ))
          = (∑ k ∈ Finset.range K, (missedAt plays k : ℝ)) + (missedAt plays K : ℝ) :=
        Finset.sum_range_succ _ K
      have hsum_d : (∑ k ∈ Finset.range (K + 1), gapDeficitAt plays k)
          = (∑ k ∈ Finset.range K, gapDeficitAt plays k) + gapDeficitAt plays K :=
        Finset.sum_range_succ _ K
      rcases ih with ⟨hall, hsum⟩ | ⟨k₁, kₘ, x₁, xₘ, Ncont, h1m, hmK, hx1, hxm, htail, hNc, hpot⟩
      · cases hK : plays K with
        | none =>
            left; refine ⟨fun k hk => ?_, ?_⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · exact hall k hlt
              · exact hK
            · rw [hsum_m, hsum, hcard_none, ite_eq_left hK]
              have hmK1 : missedAt plays K = 1 := by unfold missedAt; rw [hK]
              rw [hmK1]; push_cast; ring
        | some y =>
            right; refine ⟨K, K, y, y, 0, le_rfl, Nat.lt_succ_self K, hK, hK,
              fun _ h1 h2 => by omega, Nat.zero_le _, ?_⟩
            have hmK0 : missedAt plays K = 0 := by
              unfold missedAt; rw [hK]; dsimp only
              have hno : ¬ ∃ i < K, (plays i).isSome := fun ⟨i, hi, hs⟩ => by
                rw [hall i hi] at hs; simp at hs
              rw [ite_eq_right hno]
            have hdef_nn : 0 ≤ ∑ k ∈ Finset.range (K + 1), gapDeficitAt plays k :=
              Finset.sum_nonneg fun k _ => gapDeficitAt_nonneg plays k
            rw [hsum_m, hsum, hmK0, hcard_none, ite_eq_right (by rw [hK]; simp), Nat.sub_self]
            simp only [Nat.cast_zero, add_zero, sub_self, mul_zero]
            linarith
      · cases hK : plays K with
        | none =>
            right; refine ⟨k₁, kₘ, x₁, xₘ, Ncont, h1m, by omega, hx1, hxm, fun j h1 h2 => ?_,
              by omega, ?_⟩
            · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
              · exact htail j h1 hlt
              · exact hK
            · have hmK1 : missedAt plays K = 1 := by unfold missedAt; rw [hK]
              have hdefK : gapDeficitAt plays K = 0 := by unfold gapDeficitAt; rw [hK]
              rw [hsum_m, hmK1, hsum_d, hdefK, hcard_none, ite_eq_left hK]
              push_cast; linarith
        | some y =>
            right
            have hfg : Nat.findGreatest (fun i => (plays i).isSome) (K - 1) = kₘ := by
              refine le_antisymm ?_ (Nat.le_findGreatest (by omega) (by simp [hxm]))
              by_contra hgt; push Not at hgt
              have hle := Nat.findGreatest_le (P := fun i => (plays i).isSome) (K - 1)
              have hsp : (plays (Nat.findGreatest (fun i => (plays i).isSome) (K - 1))).isSome :=
                Nat.findGreatest_spec (P := fun i => (plays i).isSome) (m := kₘ) (n := K - 1)
                  (by omega) (by simp [hxm])
              rw [htail _ hgt (by omega)] at hsp; simp at hsp
            have hKdiff : ((K - k₁ : ℕ) : ℝ) = ((kₘ - k₁ : ℕ) : ℝ) + ((K - kₘ : ℕ) : ℝ) := by
              exact_mod_cast (show K - k₁ = (kₘ - k₁) + (K - kₘ) by omega)
            by_cases hcont : kₘ + 1 = K
            · refine ⟨k₁, K, x₁, y, Ncont + 1, by omega, Nat.lt_succ_self K, hx1, hK,
                fun _ h1 h2 => by omega, by omega, ?_⟩
              have hadjK : |y - xₘ - 1| ≤ u := by
                have hxm' : plays kₘ = some xₘ := hxm
                have hK' : plays (kₘ + 1) = some y := hcont ▸ hK
                exact hadj kₘ xₘ y hxm' hK'
              have hmK0 : missedAt plays K = 0 :=
                missedAt_cont_zero_pl hu1 (by omega) (by rwa [show K - 1 = kₘ by omega]) hK hadjK
              have hdefK_nn : 0 ≤ gapDeficitAt plays K := gapDeficitAt_nonneg plays K
              have hKm1 : ((K - kₘ : ℕ) : ℝ) = 1 := by
                exact_mod_cast (show K - kₘ = 1 by omega)
              rw [hsum_m, hmK0, hsum_d, hcard_none, ite_eq_right (by rw [hK]; simp),
                hKdiff, hKm1]
              have hab := (abs_le.mp hadjK).1
              push_cast; linarith
            · have hjk : kₘ + 1 < K := by omega
              have hstep : 1 ≤ y - xₘ := hgap kₘ K xₘ y hjk hxm hK htail
              have hmK_le := missedAt_resume_le_sub_add_deficit hjk hstep hfg hxm hK
              refine ⟨k₁, K, x₁, y, Ncont, by omega, Nat.lt_succ_self K, hx1, hK,
                fun _ h1 h2 => by omega, by omega, ?_⟩
              rw [hsum_m, hsum_d, hcard_none, ite_eq_right (by rw [hK]; simp), hKdiff]
              push_cast; linarith

/-- **Exact `1.0×` muted + `gapDeficitAt` missed-sample bound for `unifiedSolution`:**
cuts the mute-rate multiplier in `unifiedSolution_sum_missedAt_le_tight` from `2.0×` down to the
exact physical minimum `1.0×`, isolating the remaining gap-resume penalty into the explicit
measurable deficit `∑ k < K, gapDeficitAt (plays r) k`. -/
theorem unifiedSolution_sum_missedAt_le_one_plus_gap [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {knobs : UnifiedKnobs ℝ}
    (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R) (K : ℕ) :
    let w := unifiedWorld dep p
    let plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
    let L := unifiedHardLatencyCap dep lookahead c u knobs
    (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
        + (((Finset.range K).filter fun k => plays r k = none).card : ℝ)
        + ∑ k ∈ Finset.range K, gapDeficitAt (plays r) k
        + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) := by
  set w := unifiedWorld dep p
  set plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
  set L := unifiedHardLatencyCap dep lookahead c u knobs
  set Nnone := ((Finset.range K).filter fun k => plays r k = none).card
  have hu1 : u < 1 := by linarith
  have hL_pos := unifiedHardLatencyCap_pos dep lookahead c u hk
  have hterm_nn : 0 ≤ dep.rate * Real.exp maxClockLogRate
      * (L + Real.exp maxClockLogRate / dep.rate) :=
    mul_nonneg (mul_nonneg dep.rate_pos.le (Real.exp_pos _).le)
      (add_nonneg hL_pos.le (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))
  have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hpot_all := monotone_sum_missedAt_pot_one_plus_gap (plays := plays r) hu0 hu1
    (fun k x y hx hy => unifiedSolution_adj_step dep lookahead c hu0 knobs w lookahead r hx hy)
    (fun j k x y hjk hx hy _ => by
      have := unifiedSolution_plays_gap_step dep lookahead c hu0 hu knobs w lookahead r
        (by omega) hx hy
      linarith) K
  rcases hpot_all with ⟨_, hsum⟩ | ⟨k₁, kₘ, x₁, xₘ, Ncont, h1m, hmK, hx1, hxm, _, hNc, hpot⟩
  · have h1 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hdef_nn : 0 ≤ ∑ k ∈ Finset.range K, gapDeficitAt (plays r) k :=
      Finset.sum_nonneg fun k _ => gapDeficitAt_nonneg (plays r) k
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) ≤ _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) = (Nnone : ℝ) at hsum
    linarith
  · obtain ⟨hx1_nn, _, _, hlag1⟩ :=
      unifiedSolution_played_sample_lag_bounds dep lookahead c u hk p r hx1
    obtain ⟨_, hlagm_lo, _, _⟩ :=
      unifiedSolution_played_sample_lag_bounds dep lookahead c u hk p r hxm
    have hx1m : x₁ ≤ xₘ := by
      rcases h1m.eq_or_lt with rfl | hlt
      · rw [hx1] at hxm; cases hxm; exact le_rfl
      · exact unifiedSolution_plays_mono dep lookahead c hu0 (le_of_lt hu1) knobs w
          lookahead r hlt hx1 hxm
    have hcap_lo := (unifiedWorld_captured_sub_bounds dep p hx1_nn hx1m).1
    have hout_hi := (unifiedWorld_out_sub_bounds dep p r h1m).2
    have hcap_le : w.captured xₘ - w.captured x₁
        ≤ Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate)
          + (L + Real.exp maxClockLogRate / dep.rate) := by linarith
    have hmul := mul_le_mul_of_nonneg_left (hcap_lo.trans hcap_le)
      (mul_nonneg dep.rate_pos.le (Real.exp_pos maxClockLogRate).le)
    have hlhs : dep.rate * Real.exp maxClockLogRate
        * (Real.exp (-maxClockLogRate) * ((xₘ - x₁) / dep.rate)) = xₘ - x₁ := by
      have hex : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp (-maxClockLogRate) * ((xₘ - x₁) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
            * (dep.rate * ((xₘ - x₁) / dep.rate)) := by ring
        _ = 1 * (xₘ - x₁) := by rw [hex, mul_div_cancel₀ _ dep.rate_pos.ne']
        _ = xₘ - x₁ := one_mul _
    have hrhs_t1 : dep.rate * Real.exp maxClockLogRate
        * (Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate))
        = Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ)) := by
      have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
          = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
      calc dep.rate * Real.exp maxClockLogRate
            * (Real.exp maxClockLogRate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate))
          = (Real.exp maxClockLogRate * Real.exp maxClockLogRate)
            * (dep.rate * (((kₘ : ℝ) - (k₁ : ℝ)) / dep.rate)) := by ring
        _ = Real.exp (2 * maxClockLogRate) * ((kₘ : ℝ) - (k₁ : ℝ)) := by
            rw [he2, mul_div_cancel₀ _ dep.rate_pos.ne']
    have hxm_x1 : xₘ - x₁ - ((kₘ - k₁ : ℕ) : ℝ)
        ≤ (Real.exp (2 * maxClockLogRate) - 1) * (K : ℝ)
          + dep.rate * Real.exp maxClockLogRate * (L + Real.exp maxClockLogRate / dep.rate) := by
      have hsub_eq : ((kₘ - k₁ : ℕ) : ℝ) = (kₘ : ℝ) - (k₁ : ℝ) := Nat.cast_sub h1m
      have hkm_le : (kₘ : ℝ) - (k₁ : ℝ) ≤ (K : ℝ) := by
        have : (kₘ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK.le
        have : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
        linarith
      have h1 : (Real.exp (2 * maxClockLogRate) - 1) * ((kₘ : ℝ) - (k₁ : ℝ))
          ≤ (Real.exp (2 * maxClockLogRate) - 1) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hkm_le (by linarith)
      rw [hlhs, mul_add, hrhs_t1] at hmul
      rw [hsub_eq]; linarith
    have hNc_r : u * (Ncont : ℝ) ≤ u * (K : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hNc) hu0
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ)) ≤ _
    change (∑ k ∈ Finset.range K, (missedAt (plays r) k : ℝ))
      ≤ (Nnone : ℝ) + (xₘ - x₁) - ((kₘ - k₁ : ℕ) : ℝ) + u * (Ncont : ℝ)
        + ∑ k ∈ Finset.range K, gapDeficitAt (plays r) k at hpot
    linarith

end TightOneTimesMissed


/-! ## Section 4: Coupled ERM Cost Ceiling, Discontinuity-to-Mute, and Remote Mute Partition -/

section PlayoutAndErmBridges

variable [DecidableEq H]

private theorem varFin_le_mean_sq_sub {R : ℕ} (hR : 0 < R) (f : Fin R → ℝ) (c₀ : ℝ) :
    varFin f ≤ (∑ r : Fin R, (f r - c₀) ^ 2) / (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold varFin meanFin
  refine div_le_div_of_nonneg_right ?_ hR_pos.le
  set μ := (∑ r : Fin R, f r) / (R : ℝ)
  have hsum_eq : ∑ r : Fin R, (f r - c₀) ^ 2
      = (∑ r : Fin R, (f r - μ) ^ 2) + (R : ℝ) * (μ - c₀) ^ 2 := by
    have hpt : ∀ r : Fin R, (f r - c₀) ^ 2
        = (f r - μ) ^ 2 + 2 * (μ - c₀) * (f r - μ) + (μ - c₀) ^ 2 := fun r => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ r : Fin R, (f r - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [μ]; field_simp [hR_pos.ne']; ring
    rw [hzero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hnn : 0 ≤ (R : ℝ) * (μ - c₀) ^ 2 := mul_nonneg hR_pos.le (sq_nonneg _)
  linarith

/-- **Exact parametric coupled ERM cost ceiling (`chooseWindowExcess_cost_le_of_level`):**
for ANY `latGrid : ℕ+`, ANY nonnegative weights `p.weights`, ANY `winStats`, and ANY reference grid
level `j₀ : Fin (latGrid + 1)`, the coupled excess vector `e := chooseWindowExcess ...` satisfies:
`p.weights.sync * varFin e + linW * mean e + p.weights.tracking * mean (e ^ 2)`
`≤ linW * G j₀ + p.weights.tracking * (G j₀) ^ 2`
`  + (p.weights.missed + p.weights.discontinuities) * mean_r empMissRate(winStats r, j₀)`. -/
theorem chooseWindowExcess_cost_le_of_level (latGrid : ℕ+) (p : ProtocolParams ℝ)
    (hR : 0 < R) (hsync : 0 ≤ p.weights.sync) (hmis : 0 ≤ p.weights.missed)
    (hdisc : 0 ≤ p.weights.discontinuities) (tgtLat : ℝ)
    (winStats : Fin R → SpeakerStats) (j₀ : Fin ((latGrid : ℕ) + 1)) :
    let G := unifiedLatencyGrid latGrid p.maxLat
    let e := chooseWindowExcess latGrid p tgtLat winStats
    let linW := unifiedExcessLinearWeight p tgtLat
    let rate := fun r =>
      if (winStats r).total = 0 then (0 : ℝ)
      else (((winStats r).unrecovered
        + (suffixStrictSums (winStats r).counts).getD j₀.val 0 : ℕ) : ℝ)
        / ((winStats r).total : ℝ)
    p.weights.sync * varFin e
      + linW * ((∑ r : Fin R, e r) / (R : ℝ))
      + p.weights.tracking * ((∑ r : Fin R, (e r) ^ 2) / (R : ℝ))
      ≤ linW * G j₀ + p.weights.tracking * (G j₀) ^ 2
        + (p.weights.missed + p.weights.discontinuities) * ((∑ r : Fin R, rate r) / (R : ℝ)) := by
  intro G e linW rate
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set aboveTab := fun r' => suffixStrictSums (winStats r').counts
  set cost := excessLevelCostFromTab latGrid p tgtLat winStats aboveTab
  have hrate_nn : ∀ r j, 0 ≤ (if (winStats r).total = 0 then (0 : ℝ)
      else (((winStats r).unrecovered + (aboveTab r).getD j 0 : ℕ) : ℝ)
        / ((winStats r).total : ℝ)) := fun r j => by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcost_ge : ∀ (r : Fin R) (m j : Fin ((latGrid : ℕ) + 1)),
      p.weights.sync * (G j - G m) ^ 2 + (linW * G j + p.weights.tracking * (G j) ^ 2)
        ≤ cost r m j := fun r m j => by
    unfold cost excessLevelCostFromTab; dsimp only
    have hpen : 0 ≤ (p.weights.missed + p.weights.discontinuities) *
        (if (winStats r).total = 0 then (0 : ℝ)
         else (((winStats r).unrecovered + (aboveTab r).getD j.val 0 : ℕ) : ℝ)
           / ((winStats r).total : ℝ)) :=
      mul_nonneg (add_nonneg hmis hdisc) (hrate_nn r j.val)
    linarith
  have hcost_j0 : ∀ r : Fin R, cost r j₀ j₀
      = linW * G j₀ + p.weights.tracking * (G j₀) ^ 2
        + (p.weights.missed + p.weights.discontinuities) * rate r := fun r => by
    unfold cost excessLevelCostFromTab; dsimp only [G, linW, rate, aboveTab]
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
  have hsum_le : ∃ m₀ : Fin ((latGrid : ℕ) + 1),
      ∑ r : Fin R, (p.weights.sync * (e r - G m₀) ^ 2
          + (linW * e r + p.weights.tracking * (e r) ^ 2))
        ≤ (R : ℝ) * (linW * G j₀ + p.weights.tracking * (G j₀) ^ 2)
          + (p.weights.missed + p.weights.discontinuities) * ∑ r : Fin R, rate r := by
    by_cases hsync0 : p.weights.sync = 0
    · refine ⟨0, ?_⟩
      have he_eq : ∀ r, e r = G (argminFin (cost r 0)) := fun r => by
        dsimp only [e]; unfold chooseWindowExcess; rw [ite_eq_left hsync0]
      have h1 : ∀ r : Fin R, p.weights.sync * (e r - G 0) ^ 2
            + (linW * e r + p.weights.tracking * (e r) ^ 2)
          ≤ linW * G j₀ + p.weights.tracking * (G j₀) ^ 2
            + (p.weights.missed + p.weights.discontinuities) * rate r := fun r => by
        rw [he_eq r]
        calc p.weights.sync * (G (argminFin (cost r 0)) - G 0) ^ 2
              + (linW * G (argminFin (cost r 0))
                + p.weights.tracking * (G (argminFin (cost r 0))) ^ 2)
            ≤ cost r 0 (argminFin (cost r 0)) := hcost_ge r 0 _
          _ ≤ cost r 0 j₀ := argminFin_le (cost r 0) j₀
          _ = linW * G j₀ + p.weights.tracking * (G j₀) ^ 2
                + (p.weights.missed + p.weights.discontinuities) * rate r := by
                unfold cost excessLevelCostFromTab; dsimp only [G, linW, rate, aboveTab]
                rw [hsync0, zero_mul, zero_add]
      calc ∑ r : Fin R, _
          ≤ ∑ r : Fin R, (linW * G j₀ + p.weights.tracking * (G j₀) ^ 2
              + (p.weights.missed + p.weights.discontinuities) * rate r) :=
            Finset.sum_le_sum fun r _ => h1 r
        _ = (R : ℝ) * (linW * G j₀ + p.weights.tracking * (G j₀) ^ 2)
              + (p.weights.missed + p.weights.discontinuities) * ∑ r : Fin R, rate r := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    · set fM : Fin ((latGrid : ℕ) + 1) → ℝ := fun m =>
        ∑ r' : Fin R, cost r' m (argminFin (cost r' m))
      set mStar := argminFin fM
      refine ⟨mStar, ?_⟩
      have he_eq : ∀ r, e r = G (argminFin (cost r mStar)) := fun r => by
        dsimp only [e]; unfold chooseWindowExcess; rw [ite_eq_right hsync0]; rfl
      calc ∑ r : Fin R, (p.weights.sync * (e r - G mStar) ^ 2
              + (linW * e r + p.weights.tracking * (e r) ^ 2))
          ≤ ∑ r : Fin R, cost r mStar (argminFin (cost r mStar)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [he_eq r]; exact hcost_ge r mStar _
        _ = fM mStar := rfl
        _ ≤ fM j₀ := argminFin_le fM j₀
        _ ≤ ∑ r : Fin R, cost r j₀ j₀ := Finset.sum_le_sum fun r _ => argminFin_le (cost r j₀) j₀
        _ = (R : ℝ) * (linW * G j₀ + p.weights.tracking * (G j₀) ^ 2)
              + (p.weights.missed + p.weights.discontinuities) * ∑ r : Fin R, rate r := by
            simp_rw [hcost_j0]
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
  obtain ⟨m₀, hm₀⟩ := hsum_le
  have hvar := mul_le_mul_of_nonneg_left (varFin_le_mean_sq_sub hR e (G m₀)) hsync
  have hdiv := div_le_div_of_nonneg_right hm₀ hR_pos.le
  have hlhs : (∑ r : Fin R, (p.weights.sync * (e r - G m₀) ^ 2
        + (linW * e r + p.weights.tracking * (e r) ^ 2))) / (R : ℝ)
      = p.weights.sync * ((∑ r : Fin R, (e r - G m₀) ^ 2) / (R : ℝ))
        + linW * ((∑ r : Fin R, e r) / (R : ℝ))
        + p.weights.tracking * ((∑ r : Fin R, (e r) ^ 2) / (R : ℝ)) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hR_pos.ne']; ring
  have hrhs : ((R : ℝ) * (linW * G j₀ + p.weights.tracking * (G j₀) ^ 2)
        + (p.weights.missed + p.weights.discontinuities) * ∑ r : Fin R, rate r) / (R : ℝ)
      = linW * G j₀ + p.weights.tracking * (G j₀) ^ 2
        + (p.weights.missed + p.weights.discontinuities) * ((∑ r : Fin R, rate r) / (R : ℝ)) := by
    field_simp [hR_pos.ne']
  rw [hlhs, hrhs] at hdiv
  linarith

/-- **Discontinuity-to-mute bound for arbitrary finite `H`:**
because `unifiedSolution` satisfies `|y - x - 1| ≤ u < 1` on every consecutively played pair,
`discontinuityAt (plays r) k = 1` implies `plays r (k + 1) = none`! -/
theorem unifiedSolution_discontinuityAt_le_next_none (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (knobs : UnifiedKnobs ℝ)
    (w : World H R) (r : Fin R) (k : ℕ) :
    let plays := (unifiedSolution dep lookahead c u knobs).plays w lookahead
    discontinuityAt (plays r) k ≤ if plays r (k + 1) = none then 1 else 0 := by
  intro plays
  unfold discontinuityAt
  cases hk : plays r k with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
      split_ifs <;> omega
  | some x =>
      cases hk1 : plays r (k + 1) with
      | none => rw [ite_eq_left rfl]; split_ifs <;> omega
      | some y =>
          have hadj := unifiedSolution_adj_step dep lookahead c hu0 knobs w lookahead r hk hk1
          have hab := abs_le.mp hadj
          have hcont : PlaysContinuously (plays r) k :=
            ⟨x, y, hk, hk1, by linarith, by linarith⟩
          simp only [Option.isSome_some, true_and, hcont, not_true_eq_false, ↓reduceIte,
            reduceCtorEq, le_refl]

private def grMuted (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : Prop :=
  (A k).1 ≠ some (k, (A k).2.1)

private def grXLast (X : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  match (A k).1 with | none => X k | some (_, x) => x

private def grCand (h g u : ℝ) (tgt : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) : ℕ → ℝ
  | 0 => max 0 (tgt 0)
  | j + 1 => (gapCand h g u (tgt (j + 1)) (j + 1) (A j)).1

private theorem grCand_succ (h g u : ℝ) (tgt : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (j : ℕ) :
    grCand h g u tgt A (j + 1) = (gapCand h g u (tgt (j + 1)) (j + 1) (A j)).1 := rfl

private theorem sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private theorem gapRun_muted_pos_eq {h g u : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u G tgt A) (k : ℕ)
    (hmut : grMuted A (k + 1)) : (A (k + 1)).1 = (A k).1 := by
  have hst := hr.succ k
  unfold gapStep at hst
  split_ifs at hst
  · exfalso; apply hmut; rw [hst]
  · rw [hst]

private theorem gapRun_cand_step_of_some {h g u : ℝ} (hu : 0 ≤ u)
    {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (_hr : GapRun h g u G tgt A) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    |grCand h g u tgt A (k + 1) - x - 1| ≤ u := by
  rw [grCand_succ]; unfold gapCand; rw [hk]; dsimp only
  rw [ite_eq_left rfl]
  unfold Unisono.Solutions.Optimal.V2.playStep Unisono.Solutions.Optimal.V2.clampPace; dsimp only
  rw [show x + 1 + max (-u) (min u ((A k).2.2 + (h * (tgt (k + 1) - x) - g * (A k).2.2))) - x - 1
      = max (-u) (min u ((A k).2.2 + (h * (tgt (k + 1) - x) - g * (A k).2.2))) by ring]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem gapRun_xlast_of_played {h g u : ℝ} (hu : 0 ≤ u)
    {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    (A k).2.1 = x := (hr.inv hu k k x hk).2.1

private theorem gapRun_mhi_gt {h g u E_est R_tube : ℝ} (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est)
    (hR : E_est + 1 + u < R_tube)
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) {EstOk TubeOk : ℕ → Prop}
    (hEst : ∀ k, EstOk k → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hTube : ∀ k, TubeOk k → ∀ x, |x - X k| ≤ R_tube → G k x = true)
    {k : ℕ} (hk_pos : 0 < k) (hEk : EstOk k) (hTk : TubeOk k) (hmk : grMuted A k)
    (hnot_lo : ¬ (¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube)) :
    X k - E_est < grXLast X A k + 1 + u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmut_step := gapRun_muted_pos_eq hr j hmk
  have hgd_false : G (j + 1) (grCand h g u tgt A (j + 1)) = false := by
    have hst := hr.succ j; unfold gapStep at hst; rw [← grCand_succ] at hst
    by_cases hg : G (j + 1) (grCand h g u tgt A (j + 1)) = true
    · rw [ite_eq_left hg] at hst; exfalso; apply hmk; rw [hst]; rfl
    · exact Bool.eq_false_iff.mpr hg
  have hfar : R_tube < |grCand h g u tgt A (j + 1) - X (j + 1)| := by
    by_contra hle; push Not at hle
    have := hTube (j + 1) hTk _ hle; rw [this] at hgd_false; cases hgd_false
  cases hAj : (A j).1 with
  | none =>
      exfalso
      have hc : grCand h g u tgt A (j + 1) = tgt (j + 1) := by
        rw [grCand_succ]; unfold gapCand; rw [hAj]; exact max_eq_right (hEst (j + 1) hEk).1
      rw [hc] at hfar; have := (hEst (j + 1) hEk).2; linarith
  | some px =>
      rcases px with ⟨k', x'⟩
      have hxL : grXLast X A (j + 1) = x' := by unfold grXLast; rw [hmut_step, hAj]
      rw [hxL]
      by_cases hcont : k' = j
      · rw [hcont] at hAj
        have hnm : ¬ grMuted A j := fun hm =>
          hm (by rw [hAj, gapRun_xlast_of_played hu0 hr hAj])
        have hge_lo : X (j + 1) - R_tube ≤ grCand h g u tgt A (j + 1) := by
          by_contra hlt; push Not at hlt; exact hnot_lo ⟨hnm, hlt⟩
        have hhi : X (j + 1) + R_tube < grCand h g u tgt A (j + 1) := by
          rcases lt_or_ge (grCand h g u tgt A (j + 1) - X (j + 1)) 0 with hn | hp
          · rw [abs_of_neg hn] at hfar; linarith
          · rw [abs_of_nonneg hp] at hfar; linarith
        have hab := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAj)).2
        linarith
      · have hc : grCand h g u tgt A (j + 1) = max (x' + 1 + u) (tgt (j + 1)) := by
          rw [grCand_succ]; unfold gapCand; rw [hAj]; dsimp only
          rw [ite_eq_right (show j + 1 ≠ k' + 1 by omega), max_eq_right (hEst (j + 1) hEk).1]
        have hne_tgt : grCand h g u tgt A (j + 1) ≠ tgt (j + 1) := fun heq => by
          rw [heq] at hfar; have := (hEst (j + 1) hEk).2; linarith
        have hlt_x : tgt (j + 1) < x' + 1 + u := by
          by_contra hge; push Not at hge
          exact hne_tgt (hc.trans (max_eq_right hge))
        have := (abs_le.mp (hEst (j + 1) hEk).2).1
        linarith

private theorem gapRun_exists_gapS {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} {k : ℕ}
    (hk : grMuted A k) :
    ∃ s ≤ k, (∀ j, s ≤ j → j ≤ k → grMuted A j) ∧ (s = 0 ∨ ¬ grMuted A (s - 1)) := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun j h1 h2 => by rwa [show j = 0 by omega], Or.inl rfl⟩
  | succ m ih =>
      by_cases hm : grMuted A m
      · obtain ⟨s, hs, hall, hst⟩ := ih hm
        refine ⟨s, by omega, fun j h1 h2 => ?_, hst⟩
        rcases Nat.le_or_eq_of_le_succ h2 with hle | rfl
        · exact hall j h1 hle
        · exact hk
      · exact ⟨m + 1, le_rfl, fun j h1 h2 => by rwa [show j = m + 1 by omega],
          Or.inr (by simpa using hm)⟩

open Classical in
private theorem gapRun_resTgt_card_le {h g u E_est R_tube δ_X : ℝ}
    (hu0 : 0 ≤ u) (hδ0 : 0 ≤ δ_X) (hRE_pos : 0 < R_tube - E_est)
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) (EstOk TubeOk : ℕ → Prop)
    (hEst : ∀ k, EstOk k → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hTube : ∀ k, TubeOk k → ∀ x, |x - X k| ≤ R_tube → G k x = true) (K : ℕ) :
    let Good := fun k => EstOk k ∧ TubeOk k
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let Mlo := (Finset.range K).filter fun k =>
      0 < k ∧ Good k ∧ grMuted A k ∧ ¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube
    let Mhi := (Finset.range K).filter fun k =>
      0 < k ∧ Good k ∧ grMuted A k ∧ ¬ (¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube)
    let ResTgt := (Finset.range K).filter fun k =>
      grMuted A k ∧ ¬ grMuted A (k + 1) ∧ EstOk (k + 1) ∧ grXLast X A k + 1 + u ≤ tgt (k + 1)
    let NbadStart := ((Finset.range K).filter fun s =>
      grMuted A s ∧ ¬ Good s ∧ (s = 0 ∨ ¬ grMuted A (s - 1))).card
    let NbadEntry := ((Finset.range K).filter fun j =>
      ¬ Good j ∧ (j = 0 ∨ Good (j - 1))).card
    let Njump := ((Finset.range K).filter Jump).card
    (ResTgt.card : ℝ) ≤ (NbadStart : ℝ) + (NbadEntry : ℝ) + 1 + (Njump : ℝ) + (Mlo.card : ℝ)
      + (1 + δ_X) / (R_tube - E_est) * (Mhi.card : ℝ) := by
  intro Good Jump Mlo Mhi ResTgt NbadStart NbadEntry Njump
  let gapS : ℕ → ℕ := fun k =>
    if hm : grMuted A k then (gapRun_exists_gapS hm).choose else 0
  have hgapS : ∀ k ∈ ResTgt, gapS k ≤ k ∧ (∀ j, gapS k ≤ j → j ≤ k → grMuted A j)
      ∧ (gapS k = 0 ∨ ¬ grMuted A (gapS k - 1)) := fun k hk => by
    have hm := (Finset.mem_filter.mp hk).2.1
    dsimp only [gapS]; rw [dite_eq_left hm]; exact (gapRun_exists_gapS hm).choose_spec
  have hdisj : ∀ k₁ ∈ ResTgt, ∀ k₂ ∈ ResTgt, k₁ ≠ k₂ →
      Disjoint (Finset.Icc (gapS k₁) k₁) (Finset.Icc (gapS k₂) k₂) := by
    intro k₁ h1 k₂ h2 hne
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Finset.mem_filter.mp h1).2.2.1 ((hgapS k₂ h2).2.1 (k₁ + 1) (by omega) (by omega))
    · exact (Finset.mem_filter.mp h2).2.2.1 ((hgapS k₁ h1).2.1 (k₂ + 1) (by omega) (by omega))
  set R0 := ResTgt.filter fun k => gapS k = 0
  set Rbad := ResTgt.filter fun k => gapS k ≠ 0 ∧ ∃ j ∈ Finset.Icc (gapS k) k, ¬ Good j
  set Rlo := ResTgt.filter fun k =>
    gapS k ≠ 0 ∧ (∀ j ∈ Finset.Icc (gapS k) k, Good j)
      ∧ grCand h g u tgt A (gapS k) < X (gapS k) - R_tube
  set Rjump := ResTgt.filter fun k =>
    gapS k ≠ 0 ∧ (∀ j ∈ Finset.Icc (gapS k) k, Good j)
      ∧ ¬ (grCand h g u tgt A (gapS k) < X (gapS k) - R_tube)
      ∧ ∃ j ∈ Finset.Icc (gapS k) k, Jump j
  set Rhi := ResTgt.filter fun k =>
    gapS k ≠ 0 ∧ (∀ j ∈ Finset.Icc (gapS k) k, Good j)
      ∧ ¬ (grCand h g u tgt A (gapS k) < X (gapS k) - R_tube)
      ∧ ∀ j ∈ Finset.Icc (gapS k) k, ¬ Jump j
  have hR_cover : ResTgt.card ≤ R0.card + Rbad.card + Rlo.card + Rjump.card + Rhi.card := by
    have hsub : ResTgt ⊆ R0 ∪ Rbad ∪ Rlo ∪ Rjump ∪ Rhi := by
      intro k hk
      simp only [Finset.mem_union, R0, Rbad, Rlo, Rjump, Rhi, Finset.mem_filter]
      by_cases h0 : gapS k = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hk, h0⟩)))
      · by_cases hb : ∃ j ∈ Finset.Icc (gapS k) k, ¬ Good j
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hk, h0, hb⟩)))
        · push Not at hb
          by_cases hlo : grCand h g u tgt A (gapS k) < X (gapS k) - R_tube
          · exact Or.inl (Or.inl (Or.inr ⟨hk, h0, hb, hlo⟩))
          · by_cases hj : ∃ j ∈ Finset.Icc (gapS k) k, Jump j
            · exact Or.inl (Or.inr ⟨hk, h0, hb, hlo, hj⟩)
            · push Not at hj; exact Or.inr ⟨hk, h0, hb, hlo, hj⟩
    calc ResTgt.card ≤ (R0 ∪ Rbad ∪ Rlo ∪ Rjump ∪ Rhi).card := Finset.card_le_card hsub
      _ ≤ (R0 ∪ Rbad ∪ Rlo ∪ Rjump).card + Rhi.card := Finset.card_union_le _ _
      _ ≤ (R0 ∪ Rbad ∪ Rlo).card + Rjump.card + Rhi.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (R0 ∪ Rbad).card + Rlo.card + Rjump.card + Rhi.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ R0.card + Rbad.card + Rlo.card + Rjump.card + Rhi.card :=
          Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
  have hR0 : R0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    by_contra hne
    have hd := hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
    exact Finset.disjoint_left.mp hd
      (Finset.mem_Icc.mpr ⟨by rw [(Finset.mem_filter.mp ha).2], Nat.zero_le _⟩)
      (Finset.mem_Icc.mpr ⟨by rw [(Finset.mem_filter.mp hb).2], Nat.zero_le _⟩)
  have hRbad : Rbad.card ≤ NbadStart + NbadEntry := by
    let pickB : ℕ → ℕ := fun k =>
      if h : ∃ j, j ∈ Finset.Icc (gapS k) k ∧ ¬ Good j then Nat.find h else 0
    have hmem : ∀ k ∈ Rbad,
        pickB k ∈ ((Finset.range K).filter fun s =>
            grMuted A s ∧ ¬ Good s ∧ (s = 0 ∨ ¬ grMuted A (s - 1)))
          ∪ ((Finset.range K).filter fun j => ¬ Good j ∧ (j = 0 ∨ Good (j - 1))) := by
      intro k hk
      obtain ⟨hkR, _, j0, hj0, hng0⟩ := Finset.mem_filter.mp hk
      have hex : ∃ j, j ∈ Finset.Icc (gapS k) k ∧ ¬ Good j := ⟨j0, hj0, hng0⟩
      have hsp := Nat.find_spec hex
      have hmin : ∀ m, m < Nat.find hex → ¬ (m ∈ Finset.Icc (gapS k) k ∧ ¬ Good m) :=
        fun m hm => Nat.find_min hex hm
      dsimp only [pickB]; rw [dite_eq_left hex]
      set j := Nat.find hex
      have hjs := Finset.mem_Icc.mp hsp.1
      have hj_lt : j < K := lt_of_le_of_lt hjs.2 (Finset.mem_range.mp (Finset.mem_filter.mp hkR).1)
      rw [Finset.mem_union]
      by_cases hjeq : j = gapS k
      · left; rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hj_lt, (hgapS k hkR).2.1 j hjs.1 hjs.2, hsp.2, hjeq ▸ (hgapS k hkR).2.2⟩
      · right; rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hj_lt, hsp.2, Or.inr ?_⟩
        by_contra hng'
        exact hmin (j - 1) (by omega) ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hng'⟩
    have hinj : Set.InjOn pickB (Rbad : Set ℕ) := by
      intro a ha b hb heq; by_contra hne
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      obtain ⟨ja, hja, hnga⟩ := ha'.2.2; obtain ⟨jb, hjb, hngb⟩ := hb'.2.2
      have hexa : ∃ j, j ∈ Finset.Icc (gapS a) a ∧ ¬ Good j := ⟨ja, hja, hnga⟩
      have hexb : ∃ j, j ∈ Finset.Icc (gapS b) b ∧ ¬ Good j := ⟨jb, hjb, hngb⟩
      have hpa : pickB a ∈ Finset.Icc (gapS a) a := by
        dsimp only [pickB]; rw [dite_eq_left hexa]; exact (Nat.find_spec hexa).1
      have hpb : pickB b ∈ Finset.Icc (gapS b) b := by
        dsimp only [pickB]; rw [dite_eq_left hexb]; exact (Nat.find_spec hexb).1
      exact Finset.disjoint_left.mp (hdisj a ha'.1 b hb'.1 hne) hpa (heq ▸ hpb)
    exact (Finset.card_le_card_of_injOn pickB hmem hinj).trans (Finset.card_union_le _ _)
  have hRlo : Rlo.card ≤ Mlo.card := by
    refine Finset.card_le_card_of_injOn gapS (fun k hk => ?_) (fun a ha b hb heq => ?_)
    · obtain ⟨hkR, hne0, hgood, hlo⟩ := Finset.mem_filter.mp hk
      have hsp := hgapS k hkR
      have hs_lt : gapS k < K := lt_of_le_of_lt hsp.1
        (Finset.mem_range.mp (Finset.mem_filter.mp hkR).1)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨hs_lt, Nat.pos_of_ne_zero hne0, hgood (gapS k) (Finset.mem_Icc.mpr ⟨le_rfl, hsp.1⟩),
        hsp.2.1 (gapS k) le_rfl hsp.1, hsp.2.2.resolve_left hne0, hlo⟩
    · by_contra hne
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      exact Finset.disjoint_left.mp (hdisj a ha'.1 b hb'.1 hne)
        (Finset.mem_Icc.mpr ⟨le_rfl, (hgapS a ha'.1).1⟩)
        (heq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, (hgapS b hb'.1).1⟩)
  have hRjump : Rjump.card ≤ Njump := by
    let pickJ : ℕ → ℕ := fun k =>
      if h : ∃ j, j ∈ Finset.Icc (gapS k) k ∧ Jump j then Nat.find h else 0
    refine Finset.card_le_card_of_injOn pickJ (fun k hk => ?_) (fun a ha b hb heq => ?_)
    · obtain ⟨hkR, _, _, _, j0, hj0, hJ0⟩ := Finset.mem_filter.mp hk
      have hex : ∃ j, j ∈ Finset.Icc (gapS k) k ∧ Jump j := ⟨j0, hj0, hJ0⟩
      have hsp := Nat.find_spec hex
      dsimp only [pickJ]; rw [dite_eq_left hex, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (Finset.mem_Icc.mp hsp.1).2
        (Finset.mem_range.mp (Finset.mem_filter.mp hkR).1), hsp.2⟩
    · by_contra hne
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      obtain ⟨ja, hja, hJa⟩ := ha'.2.2.2.2; obtain ⟨jb, hjb, hJb⟩ := hb'.2.2.2.2
      have hexa : ∃ j, j ∈ Finset.Icc (gapS a) a ∧ Jump j := ⟨ja, hja, hJa⟩
      have hexb : ∃ j, j ∈ Finset.Icc (gapS b) b ∧ Jump j := ⟨jb, hjb, hJb⟩
      have h1 : pickJ a ∈ Finset.Icc (gapS a) a := by
        dsimp only [pickJ]; rw [dite_eq_left hexa]; exact (Nat.find_spec hexa).1
      have h2 : pickJ b ∈ Finset.Icc (gapS b) b := by
        dsimp only [pickJ]; rw [dite_eq_left hexb]; exact (Nat.find_spec hexb).1
      exact Finset.disjoint_left.mp (hdisj a ha'.1 b hb'.1 hne) h1 (heq ▸ h2)
  have hRhi : (Rhi.card : ℝ) ≤ (1 + δ_X) / (R_tube - E_est) * (Mhi.card : ℝ) := by
    have hsub_bi : Rhi.biUnion (fun k => Finset.Icc (gapS k) k) ⊆ Mhi := by
      intro j hj; rw [Finset.mem_biUnion] at hj; obtain ⟨k, hk, hj_icc⟩ := hj
      obtain ⟨hkR, hne0, hgood, hnot_lo, _⟩ := Finset.mem_filter.mp hk
      have hsp := hgapS k hkR; have hj_m := Finset.mem_Icc.mp hj_icc
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_le_of_lt hj_m.2 (Finset.mem_range.mp (Finset.mem_filter.mp hkR).1),
        by omega, hgood j hj_icc, hsp.2.1 j hj_m.1 hj_m.2, ?_⟩
      intro ⟨hnm, hlt⟩
      by_cases hjeq : j = gapS k
      · rw [hjeq] at hlt; exact hnot_lo hlt
      · exact hnm (hsp.2.1 (j - 1) (by omega) (by omega))
    have hcard_each : ∀ k ∈ Rhi,
        R_tube - E_est ≤ (((Finset.Icc (gapS k) k).card : ℕ) : ℝ) * (1 + δ_X) := by
      intro k hk; obtain ⟨hkR, hne0, hgood, hnot_lo, hnoJ⟩ := Finset.mem_filter.mp hk
      have hsp := hgapS k hkR; set s := gapS k
      obtain ⟨s0, hs_eq⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
      have hAs0 : (A s0).1 = some (s0, (A s0).2.1) := by
        have hnm := hsp.2.2.resolve_left hne0; rw [hs_eq] at hnm
        dsimp only [grMuted] at hnm; push Not at hnm; exact hnm
      have hxL_eq : ∀ j, s0 ≤ j → j ≤ k → (A j).1 = some (s0, (A s0).2.1) := fun j h1 h2 => by
        induction j, h1 using Nat.le_induction with
        | base => exact hAs0
        | succ m hm ih =>
            rw [gapRun_muted_pos_eq hr m (hsp.2.1 (m + 1) (by omega) h2)]; exact ih (by omega)
      have hxL_k : grXLast X A k = (A s0).2.1 := by
        unfold grXLast; rw [hxL_eq k (by omega) le_rfl]
      have hs_mut : grMuted A (s0 + 1) := by rw [← hs_eq]; exact hsp.2.1 s le_rfl hsp.1
      have hgd_f : G (s0 + 1) (grCand h g u tgt A (s0 + 1)) = false := by
        have hst := hr.succ s0; unfold gapStep at hst; rw [← grCand_succ] at hst
        by_cases hg : G (s0 + 1) (grCand h g u tgt A (s0 + 1)) = true
        · rw [ite_eq_left hg] at hst; exfalso; apply hs_mut; rw [hst]; rfl
        · exact Bool.eq_false_iff.mpr hg
      have hGs : Good (s0 + 1) := by
        rw [← hs_eq]; exact hgood s (Finset.mem_Icc.mpr ⟨le_rfl, hsp.1⟩)
      have hfar : R_tube < |grCand h g u tgt A (s0 + 1) - X (s0 + 1)| := by
        by_contra hle; push Not at hle
        have := hTube (s0 + 1) hGs.2 _ hle; rw [this] at hgd_f; cases hgd_f
      have hge_s : X (s0 + 1) - R_tube ≤ grCand h g u tgt A (s0 + 1) := by
        by_contra hlt; push Not at hlt; rw [← hs_eq] at hlt; exact hnot_lo hlt
      have hhi_s : X (s0 + 1) + R_tube < grCand h g u tgt A (s0 + 1) := by
        rcases lt_or_ge (grCand h g u tgt A (s0 + 1) - X (s0 + 1)) 0 with hn | hp
        · rw [abs_of_neg hn] at hfar; linarith
        · rw [abs_of_nonneg hp] at hfar; linarith
      have hstep_s := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAs0)).2
      have hx_lo : X s + R_tube - 1 - u < (A s0).2.1 := by rw [hs_eq]; linarith
      have hkR_sp := (Finset.mem_filter.mp hkR).2
      have htgt_hi := (abs_le.mp (hEst (k + 1) hkR_sp.2.2.1).2).2
      have hx_hi : (A s0).2.1 + 1 + u ≤ X (k + 1) + E_est := by
        rw [← hxL_k]; linarith [hkR_sp.2.2.2]
      have hX_diff : X (k + 1) - X s ≤ ((k + 1 - s : ℕ) : ℝ) * (1 + δ_X) := by
        rw [← sum_Ico_succ_sub X (show s ≤ k + 1 by omega)]
        have hbd : ∀ j ∈ Finset.Ico s (k + 1), X (j + 1) - X j ≤ 1 + δ_X := fun j hj => by
          have hj' := Finset.mem_Ico.mp hj
          have hnj := hnoJ j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
          dsimp only [Jump] at hnj; push Not at hnj; linarith [(abs_le.mp hnj).2]
        exact (Finset.sum_le_sum hbd).trans (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
      rw [show (Finset.Icc s k).card = k + 1 - s by rw [Nat.card_Icc]]; linarith
    have hsum_disj : ∑ k ∈ Rhi, (((Finset.Icc (gapS k) k).card : ℕ) : ℝ) ≤ (Mhi.card : ℝ) := by
      have hpw : (Rhi : Set ℕ).PairwiseDisjoint (fun k => Finset.Icc (gapS k) k) :=
        fun a ha b hb hne =>
        hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
      have hnat : ∑ k ∈ Rhi, (Finset.Icc (gapS k) k).card ≤ Mhi.card := by
        rw [← Finset.card_biUnion hpw]; exact Finset.card_le_card hsub_bi
      exact_mod_cast hnat
    have hmul : (R_tube - E_est) * (Rhi.card : ℝ) ≤ (Mhi.card : ℝ) * (1 + δ_X) :=
      calc (R_tube - E_est) * (Rhi.card : ℝ)
          = ∑ _k ∈ Rhi, (R_tube - E_est) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ Rhi, (((Finset.Icc (gapS k) k).card : ℕ) : ℝ) * (1 + δ_X) :=
            Finset.sum_le_sum hcard_each
        _ = (∑ k ∈ Rhi, (((Finset.Icc (gapS k) k).card : ℕ) : ℝ)) * (1 + δ_X) := by
            rw [← Finset.sum_mul]
        _ ≤ (Mhi.card : ℝ) * (1 + δ_X) := mul_le_mul_of_nonneg_right hsum_disj (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ hRE_pos]; linarith
  have h1 : (ResTgt.card : ℝ) ≤ (R0.card : ℝ) + (Rbad.card : ℝ) + (Rlo.card : ℝ)
      + (Rjump.card : ℝ) + (Rhi.card : ℝ) := by exact_mod_cast hR_cover
  have h2 : (R0.card : ℝ) ≤ 1 := by exact_mod_cast hR0
  have h3 : (Rbad.card : ℝ) ≤ (NbadStart : ℝ) + (NbadEntry : ℝ) := by exact_mod_cast hRbad
  have h4 : (Rlo.card : ℝ) ≤ (Mlo.card : ℝ) := by exact_mod_cast hRlo
  have h5 : (Rjump.card : ℝ) ≤ (Njump : ℝ) := by exact_mod_cast hRjump
  linarith

open Classical in
private theorem gapRun_D_bound_le {h g u E_est R_tube δ_X M_bad : ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ1 : δ_X < 1) (hM0 : 0 ≤ M_bad)
    (hR : E_est + 1 + u < R_tube)
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) (EstOk TubeOk : ℕ → Prop)
    (hEst : ∀ k, EstOk k → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hTube : ∀ k, TubeOk k → ∀ x, |x - X k| ≤ R_tube → G k x = true)
    (hBadPos : ∀ k, ¬ EstOk k → ∀ y, (A k).1 = some (k, y) → |y - X k| ≤ M_bad) (K : ℕ) :
    let Good := fun k => EstOk k ∧ TubeOk k
    let Mhi := (Finset.range K).filter fun k =>
      0 < k ∧ Good k ∧ grMuted A k ∧ ¬ (¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube)
    let ResTgt := (Finset.range K).filter fun k =>
      grMuted A k ∧ ¬ grMuted A (k + 1) ∧ EstOk (k + 1) ∧ grXLast X A k + 1 + u ≤ tgt (k + 1)
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    (1 - δ_X) * (Mhi.card : ℝ)
      ≤ max 0 (grXLast X A 0 + (1 + u) + E_est - X 0)
        + (u + 2 * δ_X) * (K : ℝ) + sumJumpDown
        + (1 + u + 2 * E_est) * (ResTgt.card : ℝ)
        + (M_bad + 1 + u + E_est) * (NbadEstRes : ℝ) := by
  intro Good Mhi ResTgt NbadEstRes sumJumpDown
  set D : ℕ → ℝ := fun k => max 0 (grXLast X A k + (1 + u) + E_est - X k)
  have hD_step : ∀ k ∈ Finset.range K,
      (if k + 1 ∈ Mhi then 1 - δ_X else 0)
        ≤ D k - D (k + 1) + (u + 2 * δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k))
          + (if k ∈ ResTgt then 1 + u + 2 * E_est else 0)
          + (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
              then M_bad + 1 + u + E_est else 0) := by
    intro k hk
    have hjd_nn : 0 ≤ max 0 ((1 - δ_X) - (X (k + 1) - X k)) := le_max_left _ _
    have hrt_nn : 0 ≤ (if k ∈ ResTgt then 1 + u + 2 * E_est else 0) := by split_ifs <;> linarith
    have hbe_nn : 0 ≤ (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
        then M_bad + 1 + u + E_est else 0) := by split_ifs <;> linarith
    have hDk_ge0 : 0 ≤ D k := le_max_left _ _
    have hDk_ge1 : grXLast X A k + (1 + u) + E_est - X k ≤ D k := le_max_right _ _
    have hX_lb : 1 - δ_X - max 0 ((1 - δ_X) - (X (k + 1) - X k)) ≤ X (k + 1) - X k := by
      linarith [le_max_right (0 : ℝ) ((1 - δ_X) - (X (k + 1) - X k))]
    by_cases hmk1 : grMuted A (k + 1)
    · cases hAk : (A k).1 with
      | none =>
          have hA1n : (A (k + 1)).1 = none := (gapRun_muted_pos_eq hr k hmk1).trans hAk
          have hnot_hi : k + 1 ∉ Mhi := by
            intro hhi1
            have hhi_m := (Finset.mem_filter.mp hhi1).2
            have hc : grCand h g u tgt A (k + 1) = tgt (k + 1) := by
              rw [grCand_succ]; unfold gapCand; rw [hAk]
              exact max_eq_right (hEst (k + 1) hhi_m.2.1.1).1
            have hg : G (k + 1) (grCand h g u tgt A (k + 1)) = true := by
              rw [hc]
              exact hTube (k + 1) hhi_m.2.1.2 _ ((hEst (k + 1) hhi_m.2.1.1).2.trans (by linarith))
            have hst := hr.succ k; unfold gapStep at hst; rw [← grCand_succ, ite_eq_left hg] at hst
            exact hmk1 (by rw [hst]; rfl)
          rw [ite_eq_right hnot_hi]
          have hDk_eq : D k = max 0 ((1 + u) + E_est) := by
            dsimp only [D, grXLast]; rw [hAk]; ring_nf
          have hDk1_eq : D (k + 1) = max 0 ((1 + u) + E_est) := by
            dsimp only [D, grXLast]; rw [hA1n]; ring_nf
          linarith
      | some px =>
          have hx_eq : grXLast X A (k + 1) = grXLast X A k := by
            unfold grXLast; rw [gapRun_muted_pos_eq hr k hmk1, hAk]
          by_cases hhi1 : k + 1 ∈ Mhi
          · rw [ite_eq_left hhi1]
            have hhi_m := (Finset.mem_filter.mp hhi1).2
            have hgt := gapRun_mhi_gt hu0 hE0 hR hr hEst hTube hhi_m.1 hhi_m.2.1.1 hhi_m.2.1.2
              hhi_m.2.2.1 hhi_m.2.2.2
            have hDk1 : D (k + 1) = grXLast X A k + (1 + u) + E_est - X (k + 1) := by
              dsimp only [D]; rw [max_eq_right (by linarith), hx_eq]
            rw [hDk1]; linarith
          · rw [ite_eq_right hhi1]
            have hDk1_le : D (k + 1) ≤ D k + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
              dsimp only [D]; rw [hx_eq]; exact max_le (by linarith) (by linarith)
            linarith
    · have hnot_hi : k + 1 ∉ Mhi := fun hm => hmk1 (Finset.mem_filter.mp hm).2.2.2.1
      rw [ite_eq_right hnot_hi]
      have hA1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1) := by
        dsimp only [grMuted] at hmk1; push Not at hmk1; exact hmk1
      have hx1 : grXLast X A (k + 1) = (A (k + 1)).2.1 := by unfold grXLast; rw [hA1]
      have hcand1 : (A (k + 1)).2.1 = grCand h g u tgt A (k + 1) := by
        have hst := hr.succ k; unfold gapStep at hst
        split_ifs at hst
        · rw [hst]; rfl
        · exfalso; rw [hst] at hA1
          have := (hr.inv hu0 k (k + 1) (A k).2.1 hA1).1; omega
      by_cases hmk : grMuted A k
      · by_cases hle_x : (A (k + 1)).2.1 ≤ grXLast X A k + 1 + u
        · have hDk1_le : D (k + 1)
              ≤ D k + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
            dsimp only [D]; rw [hx1]; exact max_le (by linarith) (by linarith)
          linarith
        · push Not at hle_x
          have htgt_ge : grXLast X A k + 1 + u < max 0 (tgt (k + 1)) := by
            rw [hcand1, grCand_succ] at hle_x; unfold gapCand at hle_x
            cases hAk : (A k).1 with
            | none => rw [hAk] at hle_x; exact hle_x
            | some px =>
                rcases px with ⟨k', x'⟩
                have hne : k + 1 ≠ k' + 1 := fun he => hmk (by
                  have : k' = k := by omega
                  subst this; rw [hAk, gapRun_xlast_of_played hu0 hr hAk])
                rw [hAk] at hle_x; dsimp only at hle_x; rw [ite_eq_right hne] at hle_x
                have hx' : grXLast X A k = x' := by unfold grXLast; rw [hAk]
                rw [hx']; by_contra hle; push Not at hle; rw [max_eq_left hle] at hle_x; linarith
          have hA1_eq : (A (k + 1)).2.1 = max 0 (tgt (k + 1)) := by
            rw [hcand1, grCand_succ]; unfold gapCand
            cases hAk : (A k).1 with
            | none => rfl
            | some px =>
                rcases px with ⟨k', x'⟩
                have hne : k + 1 ≠ k' + 1 := fun he => hmk (by
                  have : k' = k := by omega
                  subst this; rw [hAk, gapRun_xlast_of_played hu0 hr hAk])
                dsimp only; rw [ite_eq_right hne]
                have hx' : grXLast X A k = x' := by unfold grXLast; rw [hAk]
                rw [← hx']; exact max_eq_right htgt_ge.le
          by_cases hEk1 : EstOk (k + 1)
          · have ht0 := (hEst (k + 1) hEk1).1
            have hk_rt : k ∈ ResTgt := Finset.mem_filter.mpr
              ⟨hk, hmk, hmk1, hEk1, by rw [max_eq_right ht0] at htgt_ge; exact htgt_ge.le⟩
            rw [ite_eq_left hk_rt]
            have hDk1_le : D (k + 1) ≤ 1 + u + 2 * E_est := by
              dsimp only [D]; rw [hx1, hA1_eq, max_eq_right ht0]
              have := (abs_le.mp (hEst (k + 1) hEk1).2).2
              exact max_le (by linarith) (by linarith)
            linarith
          · have hnot_rt : k ∉ ResTgt := fun h => hEk1 (Finset.mem_filter.mp h).2.2.2.1
            rw [ite_eq_right hnot_rt, ite_eq_left ⟨hEk1, hmk, hmk1⟩]
            have hbp := (abs_le.mp (hBadPos (k + 1) hEk1 (A (k + 1)).2.1 hA1)).2
            have hDk1_le : D (k + 1) ≤ M_bad + 1 + u + E_est := by
              dsimp only [D]; rw [hx1]; exact max_le (by linarith) (by linarith)
            linarith
      · have hAk : (A k).1 = some (k, (A k).2.1) := by
          dsimp only [grMuted] at hmk; push Not at hmk; exact hmk
        have hxk : grXLast X A k = (A k).2.1 := by unfold grXLast; rw [hAk]
        have hstep := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAk)).2
        have hDk1_le : D (k + 1) ≤ D k + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
          dsimp only [D]; rw [hx1, hcand1]; exact max_le (by linarith) (by linarith)
        linarith
  have hsum := Finset.sum_le_sum hD_step
  have hMhi_sub : (Mhi.card : ℝ) * (1 - δ_X)
      ≤ ∑ k ∈ Finset.range K, (if k + 1 ∈ Mhi then 1 - δ_X else 0) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have hcard_eq : Mhi.card ≤ ((Finset.range K).filter fun k => k + 1 ∈ Mhi).card :=
      Finset.card_le_card_of_injOn (fun k => k - 1) (fun k hk => by
        have hk' := Finset.mem_filter.mp hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; dsimp only
        exact ⟨by have := Finset.mem_range.mp hk'.1; omega,
          by rwa [show k - 1 + 1 = k by omega]⟩)
        (fun a ha b hb he => by
          dsimp only at he
          have := (Finset.mem_filter.mp ha).2.1; have := (Finset.mem_filter.mp hb).2.1; omega)
    exact_mod_cast hcard_eq
  have htel : ∑ k ∈ Finset.range K, (D k - D (k + 1)) = D 0 - D K := by
    have := Finset.sum_range_sub (fun k => -D k) K; simp only [neg_sub_neg] at this; exact this
  have hDK_nn : 0 ≤ D K := le_max_left _ _
  have hrt_sum : ∑ k ∈ Finset.range K, (if k ∈ ResTgt then 1 + u + 2 * E_est else 0)
      = (ResTgt.card : ℝ) * (1 + u + 2 * E_est) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    have hfe : ((Finset.range K).filter fun k => k ∈ ResTgt) = ResTgt := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    rw [hfe]
  have hbe_sum : ∑ k ∈ Finset.range K, (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
        then M_bad + 1 + u + E_est else 0)
      = (NbadEstRes : ℝ) * (M_bad + 1 + u + E_est) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.sum_add_distrib] at hsum
  simp only [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrt_sum, hbe_sum] at hsum
  linarith

open Classical in
private theorem gapRun_Ldef_bound_le {h g u E_est R_tube δ_X M_bad : ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_bad)
    (hR : E_est + 2 * (1 + u) + δ_X < R_tube)
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) (EstOk TubeOk : ℕ → Prop)
    (hEst : ∀ k, EstOk k → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hTube : ∀ k, TubeOk k → ∀ x, |x - X k| ≤ R_tube → G k x = true)
    (hBadPos : ∀ k, ¬ EstOk k → ∀ y, (A k).1 = some (k, y) → |y - X k| ≤ M_bad) (K : ℕ) :
    let Good := fun k => EstOk k ∧ TubeOk k
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let Mlo := (Finset.range K).filter fun k =>
      0 < k ∧ Good k ∧ grMuted A k ∧ ¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube
    let Mlo' := Mlo.filter fun k => Good (k + 1) ∧ ¬ Jump k
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    (R_tube - E_est - 1 - u) * (Mlo'.card : ℝ)
      ≤ max 0 (X 0 - grXLast X A 0) + (u + δ_X) * (K : ℝ) + sumJumpUp
        + (1 + δ_X) * ((((Finset.range K).filter (grMuted A)).card + 1 : ℕ) : ℝ)
        + E_est + M_bad * (NbadEstRes : ℝ) := by
  intro Good Jump Mlo Mlo' NbadEstRes sumJumpUp
  set Ldef : ℕ → ℝ := fun k => max 0 (X k - grXLast X A k)
  have hFirstPlay_le : ((Finset.range K).filter fun k =>
      (A k).1 = none ∧ ¬ grMuted A (k + 1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      have hmono : ∀ m n, m ≤ n → (A m).1 ≠ none → (A n).1 ≠ none := fun m n hle => by
        induction n, hle using Nat.le_induction with
        | base => exact id
        | succ d _ ih =>
            intro hne0; have hst := hr.succ d; unfold gapStep at hst
            split_ifs at hst
            · rw [hst]; simp
            · rw [hst]; exact ih hne0
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hne1 : (A (a + 1)).1 ≠ none := by
          have := ha'.2.2; dsimp only [grMuted] at this; push Not at this; rw [this]; simp
        exact hmono (a + 1) b (by omega) hne1 hb'.2.1
      · have hne1 : (A (b + 1)).1 ≠ none := by
          have := hb'.2.2; dsimp only [grMuted] at this; push Not at this; rw [this]; simp
        exact hmono (b + 1) a (by omega) hne1 ha'.2.1
  have hLdef_step : ∀ k ∈ Finset.range K,
      (if k ∈ Mlo' then R_tube - E_est - 1 - u else 0)
        ≤ Ldef k - Ldef (k + 1) + (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
          + (if grMuted A (k + 1) then 1 + δ_X else 0)
          + (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0)
          + (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) then M_bad else 0) := by
    intro k _
    have hju_nn : 0 ≤ max 0 ((X (k + 1) - X k) - (1 + δ_X)) := le_max_left _ _
    have hm_nn : 0 ≤ (if grMuted A (k + 1) then 1 + δ_X else 0) := by split_ifs <;> linarith
    have hf_nn : 0 ≤ (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0) := by
      split_ifs <;> linarith
    have hb_nn : 0 ≤ (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
        then M_bad else 0) := by split_ifs <;> linarith
    have hX_ub : X (k + 1) - X k ≤ 1 + δ_X + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
      linarith [le_max_right (0 : ℝ) ((X (k + 1) - X k) - (1 + δ_X))]
    by_cases hmlo : k ∈ Mlo'
    · rw [ite_eq_left hmlo]
      obtain ⟨hk_lo, ⟨hEk1, hTk1⟩, hnoJ⟩ := Finset.mem_filter.mp hmlo
      obtain ⟨_, hk_pos, _, hmk, hnm_prev, hcand_lo⟩ := Finset.mem_filter.mp hk_lo
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hAj : (A j).1 = some (j, (A j).2.1) := by
        dsimp only [grMuted] at hnm_prev; push Not at hnm_prev; exact hnm_prev
      have hmut_step := gapRun_muted_pos_eq hr j hmk
      have hxL : grXLast X A (j + 1) = (A j).2.1 := by unfold grXLast; rw [hmut_step, hAj]
      have hstep_j := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAj)).1
      have hLdef_k : R_tube - 1 - u ≤ Ldef (j + 1) := by
        dsimp only [Ldef]; rw [hxL]; exact le_trans (by linarith) (le_max_right _ _)
      have hX_step : 1 - δ_X ≤ X (j + 2) - X (j + 1) := by
        dsimp only [Jump] at hnoJ; push Not at hnoJ; linarith [(abs_le.mp hnoJ).1]
      have hcand2 : (gapCand h g u (tgt (j + 2)) (j + 2) (A (j + 1))).1 = tgt (j + 2) := by
        unfold gapCand; rw [hmut_step, hAj]; dsimp only
        rw [ite_eq_right (by omega : j + 2 ≠ j + 1), max_eq_right (hEst (j + 2) hEk1).1]
        have ht_lo := (abs_le.mp (hEst (j + 2) hEk1).2).1
        exact max_eq_right (by linarith)
      have hgd2 : G (j + 2) (gapCand h g u (tgt (j + 2)) (j + 2) (A (j + 1))).1 = true := by
        rw [hcand2]; exact hTube (j + 2) hTk1 _ ((hEst (j + 2) hEk1).2.trans (by linarith))
      have hA2 : (A (j + 2)).1 = some (j + 2, tgt (j + 2)) := by
        have hst := hr.succ (j + 1); unfold gapStep at hst; rw [ite_eq_left hgd2] at hst
        rw [hst, hcand2]
      have hLdef_k1 : Ldef (j + 2) ≤ E_est := by
        dsimp only [Ldef, grXLast]; rw [hA2]
        exact max_le hE0 (by linarith [(abs_le.mp (hEst (j + 2) hEk1).2).1])
      linarith
    · rw [ite_eq_right hmlo]
      have hLk_nn : 0 ≤ Ldef k := le_max_left _ _
      have hLk_ge : X k - grXLast X A k ≤ Ldef k := le_max_right _ _
      by_cases hmk1 : grMuted A (k + 1)
      · rw [ite_eq_left hmk1]
        cases hAk : (A k).1 with
        | none =>
            have hA1n : (A (k + 1)).1 = none := (gapRun_muted_pos_eq hr k hmk1).trans hAk
            have hLk1 : Ldef (k + 1) = 0 := by dsimp only [Ldef, grXLast]; rw [hA1n]; simp
            rw [hAk] at hf_nn; linarith
        | some px =>
            have hx_eq : grXLast X A (k + 1) = grXLast X A k := by
              unfold grXLast; rw [gapRun_muted_pos_eq hr k hmk1, hAk]
            have hLk1 : Ldef (k + 1)
                ≤ Ldef k + (1 + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
              dsimp only [Ldef]; rw [hx_eq]; exact max_le (by linarith) (by linarith)
            rw [hAk] at hf_nn; linarith
      · rw [ite_eq_right hmk1]
        have hA1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1) := by
          dsimp only [grMuted] at hmk1; push Not at hmk1; exact hmk1
        have hx1 : grXLast X A (k + 1) = (A (k + 1)).2.1 := by unfold grXLast; rw [hA1]
        have hcand1 : (A (k + 1)).2.1 = grCand h g u tgt A (k + 1) := by
          have hst := hr.succ k; unfold gapStep at hst
          split_ifs at hst
          · rw [hst]; rfl
          · exfalso; rw [hst] at hA1
            have := (hr.inv hu0 k (k + 1) (A k).2.1 hA1).1; omega
        cases hAk : (A k).1 with
        | none =>
            have hmk : grMuted A k := by unfold grMuted; rw [hAk]; simp
            rw [ite_eq_left ⟨rfl, hmk1⟩]
            by_cases hEk1 : EstOk (k + 1)
            · have hLk1 : Ldef (k + 1) ≤ E_est := by
                dsimp only [Ldef]; rw [hx1, hcand1, grCand_succ]; unfold gapCand; rw [hAk]
                rw [max_eq_right (hEst (k + 1) hEk1).1]
                exact max_le hE0 (by linarith [(abs_le.mp (hEst (k + 1) hEk1).2).1])
              linarith
            · have hbe : ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) := ⟨hEk1, hmk, hmk1⟩
              have hbp := (abs_le.mp (hBadPos (k + 1) hEk1 (A (k + 1)).2.1 hA1)).1
              have hLk1 : Ldef (k + 1) ≤ M_bad := by
                dsimp only [Ldef]; rw [hx1]; exact max_le hM0 (by linarith)
              rw [ite_eq_left hbe]
              linarith
        | some px =>
            rcases px with ⟨k', x'⟩
            rw [ite_eq_right (by simp)]
            have hxk : grXLast X A k = x' := by unfold grXLast; rw [hAk]
            have hx_adv : x' + 1 - u ≤ (A (k + 1)).2.1 := by
              by_cases hcont : k' = k
              · rw [hcont] at hAk
                have := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAk)).1; linarith
              · rw [hcand1, grCand_succ]; unfold gapCand; rw [hAk]; dsimp only
                rw [ite_eq_right (by omega : k + 1 ≠ k' + 1)]
                exact le_trans (by linarith) (le_max_left _ _)
            have hLk1 : Ldef (k + 1)
                ≤ Ldef k + (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
              dsimp only [Ldef]; rw [hx1]; exact max_le (by linarith) (by linarith)
            linarith
  have hsum := Finset.sum_le_sum hLdef_step
  have hMlo'_sum : ∑ k ∈ Finset.range K, (if k ∈ Mlo' then R_tube - E_est - 1 - u else 0)
      = (Mlo'.card : ℝ) * (R_tube - E_est - 1 - u) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    have hfe : ((Finset.range K).filter fun k => k ∈ Mlo') = Mlo' := by
      rw [Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))]
    rw [hfe]
  have htel : ∑ k ∈ Finset.range K, (Ldef k - Ldef (k + 1)) = Ldef 0 - Ldef K := by
    have := Finset.sum_range_sub (fun k => -Ldef k) K; simp only [neg_sub_neg] at this; exact this
  have hLK_nn : 0 ≤ Ldef K := le_max_left _ _
  have hmut_sum : ∑ k ∈ Finset.range K, (if grMuted A (k + 1) then 1 + δ_X else 0)
      ≤ (1 + δ_X) * ((((Finset.range K).filter (grMuted A)).card + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hsub : ((Finset.range K).filter fun k => grMuted A (k + 1))
        ⊆ ((Finset.range K).filter fun k => k + 1 < K ∧ grMuted A (k + 1)) ∪ {K - 1} := by
      intro k hk; rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      have hk' := Finset.mem_filter.mp hk; have hkr := Finset.mem_range.mp hk'.1
      by_cases hlt : k + 1 < K
      · exact Or.inl ⟨hk'.1, hlt, hk'.2⟩
      · exact Or.inr (by omega)
    have hinj : ((Finset.range K).filter fun k => k + 1 < K ∧ grMuted A (k + 1)).card
        ≤ ((Finset.range K).filter (grMuted A)).card :=
      Finset.card_le_card_of_injOn (fun k => k + 1) (fun k hk => by
        have hk' := Finset.mem_filter.mp hk
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; exact ⟨hk'.2.1, hk'.2.2⟩)
        (fun _ _ _ _ h => by dsimp only at h; omega)
    have hnat : ((Finset.range K).filter fun k => grMuted A (k + 1)).card
        ≤ ((Finset.range K).filter (grMuted A)).card + 1 :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp; omega))
    exact_mod_cast hnat
  have hfp_sum : ∑ k ∈ Finset.range K, (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0)
      ≤ E_est := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    have h1 : (((Finset.range K).filter fun k => (A k).1 = none ∧ ¬ grMuted A (k + 1)).card : ℝ)
        ≤ 1 := by exact_mod_cast hFirstPlay_le
    nlinarith
  have hbe_sum : ∑ k ∈ Finset.range K,
        (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) then M_bad else 0)
      = (NbadEstRes : ℝ) * M_bad := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.sum_add_distrib] at hsum
  simp only [hMlo'_sum, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hbe_sum] at hsum
  linarith

private theorem gapRun_solve_2x2 {u E_est R_tube δ_X M_bad α Nmut Nbad NbadStart NbadEntry
    NbadEstRes Njump Mlo Mlo' Mhi ResTgt K sumJumpDown sumJumpUp D0 L0 : ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ8 : δ_X < 1 / 8) (hM0 : 0 ≤ M_bad)
    (hα0 : 0 < α) (hα6 : α ≤ 1 / 6)
    (hNbad : 0 ≤ Nbad) (hNbs : 0 ≤ NbadStart) (hNbe : 0 ≤ NbadEntry)
    (hNber : 0 ≤ NbadEstRes) (hNj : 0 ≤ Njump)
    (_hMlo0 : 0 ≤ Mlo) (hMlo'0 : 0 ≤ Mlo') (hMhi0 : 0 ≤ Mhi) (hK0 : 0 ≤ K)
    (hsjd0 : 0 ≤ sumJumpDown) (hsju0 : 0 ≤ sumJumpUp) (hD0 : 0 ≤ D0) (hL0 : 0 ≤ L0)
    (hR_ge : 1 + u + 2 * E_est ≤ α * (R_tube - E_est - 1 - u))
    (hpart : Nmut ≤ 1 + Nbad + Mlo + Mhi)
    (hMlo_sp : Mlo ≤ Mlo' + NbadEntry + 1 + Njump)
    (hResTgt : ResTgt ≤ NbadStart + NbadEntry + 1 + Njump + Mlo
      + (1 + δ_X) / (R_tube - E_est) * Mhi)
    (hD : (1 - δ_X) * Mhi ≤ D0 + (u + 2 * δ_X) * K + sumJumpDown
      + (1 + u + 2 * E_est) * ResTgt + (M_bad + 1 + u + E_est) * NbadEstRes)
    (hL : (R_tube - E_est - 1 - u) * Mlo' ≤ L0 + (u + δ_X) * K + sumJumpUp
      + (1 + δ_X) * (Nmut + 1) + E_est + M_bad * NbadEstRes) :
    Nmut ≤ (1 + 6 * α) * Nbad
      + 3 * (1 + u + 2 * E_est) * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
      + (2 + 6 * α) * (NbadEntry + 3 + Njump)
      + 3 * (M_bad + 1 + u + E_est + 2 * α * M_bad) * NbadEstRes
      + 3 * (u + 2 * δ_X + 2 * α * (u + δ_X)) * K
      + 3 * (sumJumpDown + 2 * α * sumJumpUp)
      + 3 * (D0 + L0) + 6 * α * E_est := by
  set C_g : ℝ := 1 + u + 2 * E_est
  have hCg_pos : 1 ≤ C_g := by dsimp only [C_g]; linarith only [hu0, hE0]
  have hR_lb : 6 * C_g ≤ R_tube - E_est - 1 - u := by nlinarith only [hR_ge, hα0, hα6, hCg_pos]
  have hRE_pos : 0 < R_tube - E_est := by linarith only [hR_lb, hCg_pos, hu0]
  have hcoef1 : C_g * ((1 + δ_X) / (R_tube - E_est)) ≤ (9 / 8) * α := by
    rw [mul_div_assoc', div_le_iff₀ hRE_pos]
    have h1 : C_g ≤ α * (R_tube - E_est) := by nlinarith only [hR_ge, hα0, hu0]
    nlinarith only [h1, hδ8, hCg_pos, hα0, hRE_pos]
  set B_L : ℝ := L0 + (u + δ_X) * K + sumJumpUp
    + (9 / 8) * (Nbad + NbadEntry + 3 + Njump) + E_est + M_bad * NbadEstRes
  have hBL_nn : 0 ≤ B_L := by dsimp only [B_L]; positivity
  have hMlo'_elim : C_g * Mlo' ≤ (5 / 4) * α * B_L + (45 / 32) * α * Mhi := by
    have h1 : C_g * Mlo' ≤ α * ((R_tube - E_est - 1 - u) * Mlo') := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hR_ge hMlo'0
    have h2 : (1 + δ_X) * (Nmut + 1)
        ≤ (9 / 8) * (Nbad + NbadEntry + 3 + Njump + Mlo' + Mhi) := by
      have hmut_le : Nmut + 1 ≤ Nbad + NbadEntry + 3 + Njump + Mlo' + Mhi := by
        linarith only [hpart, hMlo_sp]
      have hnn : 0 ≤ Nbad + NbadEntry + 3 + Njump + Mlo' + Mhi := by
        linarith only [hNbad, hNbe, hNj, hMlo'0, hMhi0]
      nlinarith only [hmut_le, hnn, hδ0, hδ8]
    have h3 : (R_tube - E_est - 1 - u) * Mlo' ≤ B_L + (9 / 8) * Mlo' + (9 / 8) * Mhi := by
      dsimp only [B_L]; linarith only [hL, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 hα0.le
    have h5 : (9 / 8) * α * Mlo' ≤ (1 / 5) * (C_g * Mlo') := by
      have : Mlo' ≤ C_g * Mlo' := by nlinarith only [hCg_pos, hMlo'0]
      nlinarith only [this, hα0, hα6, hMlo'0]
    linarith only [h1, h4, h5]
  have hMlo'_le : Mlo' ≤ (5 / 4) * α * B_L + (45 / 32) * α * Mhi :=
    (show Mlo' ≤ C_g * Mlo' by nlinarith only [hCg_pos, hMlo'0]).trans hMlo'_elim
  have hMhi_le : Mhi ≤ (9 / 4) * (D0 + (u + 2 * δ_X) * K + sumJumpDown
      + C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
      + (5 / 4) * α * B_L + (M_bad + 1 + u + E_est) * NbadEstRes) := by
    have h_res : C_g * ResTgt ≤ C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
        + C_g * Mlo' + (9 / 8) * α * Mhi := by
      have hm := mul_le_mul_of_nonneg_left hResTgt (by linarith only [hCg_pos] : 0 ≤ C_g)
      have h1 : C_g * ((1 + δ_X) / (R_tube - E_est) * Mhi) ≤ (9 / 8) * α * Mhi := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef1 hMhi0
      have h2 := mul_le_mul_of_nonneg_left hMlo_sp (by linarith only [hCg_pos] : 0 ≤ C_g)
      linarith only [hm, h1, h2]
    have h_lhs : (7 / 8) * Mhi ≤ (1 - δ_X) * Mhi := by nlinarith only [hδ8, hMhi0]
    have h_cm : (9 / 8) * α * Mhi + (45 / 32) * α * Mhi ≤ (27 / 64) * Mhi := by
      nlinarith only [hα6, hMhi0]
    have hRhs_nn : 0 ≤ D0 + (u + 2 * δ_X) * K + sumJumpDown
        + C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
        + (5 / 4) * α * B_L + (M_bad + 1 + u + E_est) * NbadEstRes := by positivity
    linarith only [hD, h_res, hMlo'_elim, h_lhs, h_cm, hRhs_nn]
  have hcomb_mhi : Mhi + (45 / 32) * α * Mhi ≤ (5 / 4) * Mhi := by nlinarith only [hα6, hMhi0]
  have h_all : (5 / 4) * α * B_L + (5 / 4) * Mhi
      ≤ 3 * (D0 + (u + 2 * δ_X) * K + sumJumpDown
          + C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
          + (M_bad + 1 + u + E_est) * NbadEstRes) + 5 * α * B_L := by
    have h1 := mul_le_mul_of_nonneg_left hMhi_le (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have hnn : 0 ≤ D0 + (u + 2 * δ_X) * K + sumJumpDown
        + C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
        + (M_bad + 1 + u + E_est) * NbadEstRes := by positivity
    nlinarith only [h1, hnn, mul_nonneg hα0.le hBL_nn]
  have h5aBL : 5 * α * B_L
      ≤ 3 * L0 + 6 * α * (u + δ_X) * K + 6 * α * sumJumpUp
        + 6 * α * (Nbad + NbadEntry + 3 + Njump) + 6 * α * E_est
        + 6 * α * M_bad * NbadEstRes := by
    have h1 : 5 * α * L0 ≤ 3 * L0 := by nlinarith only [hα6, hL0]
    have h2 : 5 * α * ((u + δ_X) * K) ≤ 6 * α * (u + δ_X) * K := by
      have hnn : 0 ≤ (u + δ_X) * K := by nlinarith only [hu0, hδ0, hK0]
      nlinarith only [hα0, hnn]
    have h3 : 5 * α * sumJumpUp ≤ 6 * α * sumJumpUp := by nlinarith only [hα0, hsju0]
    have h4 : 5 * α * (9 / 8 * (Nbad + NbadEntry + 3 + Njump))
        ≤ 6 * α * (Nbad + NbadEntry + 3 + Njump) := by nlinarith only [hα0, hNbad, hNbe, hNj]
    have h5 : 5 * α * E_est ≤ 6 * α * E_est := by nlinarith only [hα0, hE0]
    have h6 : 5 * α * (M_bad * NbadEstRes) ≤ 6 * α * M_bad * NbadEstRes := by
      have hnn : 0 ≤ M_bad * NbadEstRes := mul_nonneg hM0 hNber
      nlinarith only [hα0, hnn]
    dsimp only [B_L]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add]
    linarith only [h1, h2, h3, h4, h5, h6]
  have hgoal_eq : (1 + 6 * α) * Nbad
        + 3 * C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
        + (2 + 6 * α) * (NbadEntry + 3 + Njump)
        + 3 * (M_bad + 1 + u + E_est + 2 * α * M_bad) * NbadEstRes
        + 3 * (u + 2 * δ_X + 2 * α * (u + δ_X)) * K
        + 3 * (sumJumpDown + 2 * α * sumJumpUp)
        + 3 * (D0 + L0) + 6 * α * E_est
      = Nbad + 6 * α * (Nbad + NbadEntry + 3 + Njump)
        + 2 * (NbadEntry + 3 + Njump)
        + 3 * (D0 + (u + 2 * δ_X) * K + sumJumpDown
            + C_g * (NbadStart + 2 * NbadEntry + 2 + 2 * Njump)
            + (M_bad + 1 + u + E_est) * NbadEstRes)
        + 3 * L0 + 6 * α * (u + δ_X) * K + 6 * α * sumJumpUp
        + 6 * α * E_est + 6 * α * M_bad * NbadEstRes := by ring
  rw [hgoal_eq]
  linarith only [hpart, hMlo_sp, hMlo'_le, hcomb_mhi, h_all, h5aBL, hNbe, hNj]

open Classical in
/-- **General symbolic two-potential `GapRun` mute-count bound (`gapRun_mute_count_le`):**
for ANY `GapRun h g u G tgt A` (`0 ≤ u`), ANY reference trajectory `X : ℕ → ℝ`, ANY tube ratio
`α ∈ (0, 1 / 6]` (`1 + u + 2 * E_est ≤ α * (R_tube - E_est - 1 - u)`), and ANY per-sample
predicates `EstOk`, `TubeOk : ℕ → Prop`, bounds `#{k < K : muted k}` symbolically with
`(1 + 6 * α) * Nbad`, ZERO `1 / (u - δ)` factor, ZERO `4 / B_s` factor, and ZERO LQR assumptions! -/
theorem gapRun_mute_count_le {h g u E_est R_tube δ_X M_bad α : ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ8 : δ_X < 1 / 8) (hM0 : 0 ≤ M_bad)
    (hα0 : 0 < α) (hα6 : α ≤ 1 / 6)
    (hR_ge : 1 + u + 2 * E_est ≤ α * (R_tube - E_est - 1 - u))
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A)
    (EstOk TubeOk : ℕ → Prop)
    (hEst : ∀ k, EstOk k → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hTube : ∀ k, TubeOk k → ∀ x, |x - X k| ≤ R_tube → G k x = true)
    (hBadPos : ∀ k, ¬ EstOk k → ∀ y, (A k).1 = some (k, y) → |y - X k| ≤ M_bad)
    (K : ℕ) :
    let Good := fun k => EstOk k ∧ TubeOk k
    let muted := fun k => (A k).1 ≠ some (k, (A k).2.1)
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let Nbad := ((Finset.range K).filter fun k => ¬ Good k).card
    let NbadStart := ((Finset.range K).filter fun s =>
      muted s ∧ ¬ Good s ∧ (s = 0 ∨ ¬ muted (s - 1))).card
    let NbadEntry := ((Finset.range K).filter fun j =>
      ¬ Good j ∧ (j = 0 ∨ Good (j - 1))).card
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstOk (k + 1) ∧ muted k ∧ ¬ muted (k + 1)).card
    let Njump := ((Finset.range K).filter Jump).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    let x0 := match (A 0).1 with | none => X 0 | some (_, x) => x
    let initPen := max 0 (x0 + (1 + u) + E_est - X 0) + max 0 (X 0 - x0)
    (((Finset.range K).filter muted).card : ℝ)
      ≤ (1 + 6 * α) * (Nbad : ℝ)
        + 3 * (1 + u + 2 * E_est) * ((NbadStart + 2 * NbadEntry + 2 + 2 * Njump : ℕ) : ℝ)
        + (2 + 6 * α) * ((NbadEntry + 3 + Njump : ℕ) : ℝ)
        + 3 * (M_bad + 1 + u + E_est + 2 * α * M_bad) * (NbadEstRes : ℝ)
        + 3 * (u + 2 * δ_X + 2 * α * (u + δ_X)) * (K : ℝ)
        + 3 * (sumJumpDown + 2 * α * sumJumpUp)
        + 3 * initPen + 6 * α * E_est := by
  intro Good muted Jump Nbad NbadStart NbadEntry NbadEstRes Njump sumJumpDown sumJumpUp x0 initPen
  have hR_lb : 6 * (1 + u + 2 * E_est) ≤ R_tube - E_est - 1 - u := by nlinarith
  have hRE_pos : 0 < R_tube - E_est := by linarith
  let Mlo := (Finset.range K).filter fun k =>
    0 < k ∧ Good k ∧ grMuted A k ∧ ¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube
  let Mhi := (Finset.range K).filter fun k =>
    0 < k ∧ Good k ∧ grMuted A k ∧ ¬ (¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube)
  let Mlo' := Mlo.filter fun k => Good (k + 1) ∧ ¬ Jump k
  let ResTgt := (Finset.range K).filter fun k =>
    grMuted A k ∧ ¬ grMuted A (k + 1) ∧ EstOk (k + 1) ∧ grXLast X A k + 1 + u ≤ tgt (k + 1)
  have hpart : ((Finset.range K).filter (grMuted A)).card ≤ 1 + Nbad + Mlo.card + Mhi.card := by
    have hsub : (Finset.range K).filter (grMuted A)
        ⊆ ({0} ∪ ((Finset.range K).filter fun k => ¬ Good k)) ∪ Mlo ∪ Mhi := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range,
        Mlo, Mhi]
      by_cases h0 : k = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      · by_cases hg : Good k
        · by_cases hlo : ¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube
          · exact Or.inl (Or.inr ⟨hk.1, Nat.pos_of_ne_zero h0, hg, hk.2, hlo.1, hlo.2⟩)
          · exact Or.inr ⟨hk.1, Nat.pos_of_ne_zero h0, hg, hk.2, hlo⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hk.1, hg⟩))
    have hu1 := Finset.card_union_le (({0} ∪ ((Finset.range K).filter fun k => ¬ Good k)) ∪ Mlo) Mhi
    have hu2 := Finset.card_union_le ({0} ∪ ((Finset.range K).filter fun k => ¬ Good k)) Mlo
    have hu3 := Finset.card_union_le ({0} : Finset ℕ) ((Finset.range K).filter fun k => ¬ Good k)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hu3; omega
  have hMlo_split : Mlo.card ≤ Mlo'.card + (NbadEntry + 1) + Njump := by
    have hsub : Mlo ⊆ Mlo' ∪ ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1))
        ∪ ((Finset.range K).filter Jump) := by
      intro k hk; simp only [Finset.mem_union, Mlo', Finset.mem_filter]
      have hk' := Finset.mem_filter.mp hk
      by_cases hg1 : Good (k + 1)
      · by_cases hj : Jump k
        · exact Or.inr ⟨hk'.1, hj⟩
        · exact Or.inl (Or.inl ⟨hk, hg1, hj⟩)
      · exact Or.inl (Or.inr ⟨hk'.1, hk'.2.2.1, hg1⟩)
    have hbe : ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1)).card ≤ NbadEntry + 1 := by
      have hs2 : ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1))
          ⊆ ((Finset.range K).filter fun k => k + 1 < K ∧ Good k ∧ ¬ Good (k + 1)) ∪ {K - 1} := by
        intro k hk; rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        have hk' := Finset.mem_filter.mp hk; have hkr := Finset.mem_range.mp hk'.1
        by_cases hlt : k + 1 < K
        · exact Or.inl ⟨hk'.1, hlt, hk'.2⟩
        · exact Or.inr (by omega)
      have hinj : ((Finset.range K).filter fun k => k + 1 < K ∧ Good k ∧ ¬ Good (k + 1)).card
          ≤ NbadEntry :=
        Finset.card_le_card_of_injOn (fun k => k + 1) (fun k hk => by
          have hk' := Finset.mem_filter.mp hk
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          exact ⟨hk'.2.1, hk'.2.2.2, Or.inr (by simpa using hk'.2.2.1)⟩)
          (fun _ _ _ _ h => by dsimp only at h; omega)
      exact (Finset.card_le_card hs2).trans ((Finset.card_union_le _ _).trans (by simp; omega))
    have hu1 := Finset.card_union_le
      (Mlo' ∪ ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1)))
      ((Finset.range K).filter Jump)
    have hu2 := Finset.card_union_le Mlo' ((Finset.range K).filter fun k => Good k ∧ ¬ Good (k + 1))
    have hle := Finset.card_le_card hsub; omega
  have hNbs_eq : ((Finset.range K).filter fun s =>
        grMuted A s ∧ ¬ Good s ∧ (s = 0 ∨ ¬ grMuted A (s - 1))).card = NbadStart := by
    congr 1; ext s; simp [muted, grMuted]
  have hNber_eq : ((Finset.range K).filter fun k =>
        ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card = NbadEstRes := by
    congr 1; ext k; simp [muted, grMuted]
  have hResTgt : (ResTgt.card : ℝ)
      ≤ (NbadStart : ℝ) + (NbadEntry : ℝ) + 1 + (Njump : ℝ) + (Mlo.card : ℝ)
        + (1 + δ_X) / (R_tube - E_est) * (Mhi.card : ℝ) := by
    have h := gapRun_resTgt_card_le hu0 hδ0 hRE_pos hr EstOk TubeOk hEst hTube K
    dsimp only at h; rw [hNbs_eq] at h; exact h
  have hD : (1 - δ_X) * (Mhi.card : ℝ)
      ≤ max 0 (x0 + (1 + u) + E_est - X 0)
        + (u + 2 * δ_X) * (K : ℝ) + sumJumpDown
        + (1 + u + 2 * E_est) * (ResTgt.card : ℝ)
        + (M_bad + 1 + u + E_est) * (NbadEstRes : ℝ) := by
    have h := gapRun_D_bound_le hu0 hE0 hδ0 (by linarith) hM0 (by linarith) hr EstOk TubeOk
      hEst hTube hBadPos K
    dsimp only at h; rw [hNber_eq] at h; exact h
  have hL_raw := gapRun_Ldef_bound_le hu0 hE0 hδ0 hM0 (by linarith) hr EstOk TubeOk
    hEst hTube hBadPos K
  have hpart_r : (((Finset.range K).filter (grMuted A)).card : ℝ)
      ≤ 1 + (Nbad : ℝ) + (Mlo.card : ℝ) + (Mhi.card : ℝ) := by exact_mod_cast hpart
  have hMlo_r : (Mlo.card : ℝ) ≤ (Mlo'.card : ℝ) + (NbadEntry : ℝ) + 1 + (Njump : ℝ) := by
    have : (Mlo.card : ℝ) ≤ ((Mlo'.card + (NbadEntry + 1) + Njump : ℕ) : ℝ) := by
      exact_mod_cast hMlo_split
    push_cast at this; linarith
  have hL_r : (R_tube - E_est - 1 - u) * (Mlo'.card : ℝ)
      ≤ max 0 (X 0 - x0) + (u + δ_X) * (K : ℝ) + sumJumpUp
        + (1 + δ_X) * ((((Finset.range K).filter (grMuted A)).card : ℝ) + 1)
        + E_est + M_bad * (NbadEstRes : ℝ) := by
    dsimp only at hL_raw; rw [hNber_eq, Nat.cast_add, Nat.cast_one] at hL_raw; exact hL_raw
  have hmut_eq : (Finset.range K).filter muted = (Finset.range K).filter (grMuted A) := by
    ext k; simp [muted, grMuted]
  have hcast1 : ((NbadStart + 2 * NbadEntry + 2 + 2 * Njump : ℕ) : ℝ)
      = (NbadStart : ℝ) + 2 * (NbadEntry : ℝ) + 2 + 2 * (Njump : ℝ) := by push_cast; ring
  have hcast2 : ((NbadEntry + 3 + Njump : ℕ) : ℝ) = (NbadEntry : ℝ) + 3 + (Njump : ℝ) := by
    push_cast; ring
  rw [hmut_eq, hcast1, hcast2]
  exact gapRun_solve_2x2 hu0 hE0 hδ0 hδ8 hM0 hα0 hα6
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    hR_ge hpart_r hMlo_r hResTgt hD hL_r

open Classical in
/-- **Zero-hypothesis symbolic remote mute-count bound for `unifiedSolution`
(`unifiedSolution_remote_mute_count_le`):** instantiates `gapRun_mute_count_le` on the exact
closed-loop `GapRun` of ANY speaker `r : Fin R` (local or remote) on ANY finite deployment
`dep : Deployment H R`, bounding `#{k < K : σ.plays w lookahead r k = none}` by the `GapRun`
two-potential mute bound plus the speaker deadline-xrun count. -/
theorem unifiedSolution_remote_mute_count_le (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u E_est R_tube δ_X M_bad α : ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ8 : δ_X < 1 / 8) (hM0 : 0 ≤ M_bad)
    (hα0 : 0 < α) (hα6 : α ≤ 1 / 6)
    (hR_ge : 1 + u + 2 * E_est ≤ α * (R_tube - E_est - 1 - u))
    (knobs : UnifiedKnobs ℝ) (w : World H R) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u knobs
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)))
    (X : ℕ → ℝ) (EstOk TubeOk : ℕ → Prop)
    (hEst : ∀ k, EstOk k →
      let tgt := unifiedStepAskedTargetAt dep lookahead c u knobs w lookahead r (n k) (B k) k
      0 ≤ tgt ∧ |tgt - X k| ≤ E_est)
    (hTube : ∀ k, TubeOk k →
      let st := unifiedHostStateAt dep lookahead c u knobs w lookahead (w.host r) (n k)
      let now := (w.clock (w.host r)).read ((w.speaker r).asked (B k))
      ∀ x, |x - X k| ≤ R_tube →
        unifiedAskedGuard dep lookahead c u knobs (w.host r) st now x = true)
    (hBadPos : ∀ k, ¬ EstOk k → ∀ y,
      (unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n k) (B k) k).1
        = some (k, y) → |y - X k| ≤ M_bad)
    (K : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let A := fun k => unifiedStepAskedPost dep lookahead c u knobs w lookahead r (n k) (B k) k
    let Good := fun k => EstOk k ∧ TubeOk k
    let muted := fun k => (A k).1 ≠ some (k, (A k).2.1)
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let Nbad := ((Finset.range K).filter fun k => ¬ Good k).card
    let NbadStart := ((Finset.range K).filter fun s =>
      muted s ∧ ¬ Good s ∧ (s = 0 ∨ ¬ muted (s - 1))).card
    let NbadEntry := ((Finset.range K).filter fun j =>
      ¬ Good j ∧ (j = 0 ∨ Good (j - 1))).card
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstOk (k + 1) ∧ muted k ∧ ¬ muted (k + 1)).card
    let Njump := ((Finset.range K).filter Jump).card
    let Nxrun :=
      ((Finset.range K).filter fun k => ¬ ((w.speaker r).asked (B k) < (w.speaker r).out k)).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    let x0 := match (A 0).1 with | none => X 0 | some (_, x) => x
    let initPen := max 0 (x0 + (1 + u) + E_est - X 0) + max 0 (X 0 - x0)
    (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
      ≤ (Nxrun : ℝ) + (1 + 6 * α) * (Nbad : ℝ)
        + 3 * (1 + u + 2 * E_est) * ((NbadStart + 2 * NbadEntry + 2 + 2 * Njump : ℕ) : ℝ)
        + (2 + 6 * α) * ((NbadEntry + 3 + Njump : ℕ) : ℝ)
        + 3 * (M_bad + 1 + u + E_est + 2 * α * M_bad) * (NbadEstRes : ℝ)
        + 3 * (u + 2 * δ_X + 2 * α * (u + δ_X)) * (K : ℝ)
        + 3 * (sumJumpDown + 2 * α * sumJumpUp)
        + 3 * initPen + 6 * α * E_est := by
  intro σ A Good muted Jump Nbad NbadStart NbadEntry NbadEstRes Njump Nxrun
    sumJumpDown sumJumpUp x0 initPen
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u knobs w lookahead r hreq
  have hsub : (Finset.range K).filter (fun k => σ.plays w lookahead r k = none)
      ⊆ ((Finset.range K).filter fun k => ¬ ((w.speaker r).asked (B k) < (w.speaker r).out k))
        ∪ ((Finset.range K).filter muted) := by
    intro k hk
    obtain ⟨hkr, hnone⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases htime : (w.speaker r).asked (B k) < (w.speaker r).out k
    · right
      refine ⟨hkr, fun hnm => ?_⟩
      have hiff := (unifiedStepAskedPost_fst_eq_iff dep lookahead c hu0 knobs w lookahead
        hreq (k := k) (x := (A k).2.1)).1 hnm
      rw [unifiedSolution_plays_eq_of_asked dep lookahead c u knobs w
        (hreq k).1 (hreq k).2.1 (hreq k).2.2, ite_eq_left ⟨htime, hiff.1⟩] at hnone
      cases hnone
    · exact Or.inl ⟨hkr, htime⟩
  have hcard_nat : ((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card
      ≤ Nxrun + ((Finset.range K).filter muted).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard_r : (((Finset.range K).filter fun k => σ.plays w lookahead r k = none).card : ℝ)
      ≤ (Nxrun : ℝ) + (((Finset.range K).filter muted).card : ℝ) := by exact_mod_cast hcard_nat
  have hgr := gapRun_mute_count_le hu0 hE0 hδ0 hδ8 hM0 hα0 hα6 hR_ge hrun EstOk TubeOk
    hEst hTube hBadPos K
  linarith only [hcard_r, hgr]

end PlayoutAndErmBridges
