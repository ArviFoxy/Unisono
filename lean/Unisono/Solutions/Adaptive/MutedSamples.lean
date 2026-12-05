/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LateRecordsPaid

/-!
# The samples that are not played, counted by the records that are late at their own level

A sample that a speaker does not play is charged either to a record of a capture block that is
late at the level of the record, or to one of a list of other causes. This file bounds the number
of samples that one such record is charged with. It holds in every run of the adaptive algorithm,
in every world with the devices of a member.

* `card_filter_le_of_fibers`: samples that are each related to one of finitely many causes, where
  two samples of the same cause are fewer than `F` apart, number at most `F` for each cause.
* `MutedOther`: the other causes for which a sample is not played: the request of its playback
  block is handled after the sample leaves; its host is not ready; its position is negative or
  fails the age check; a frame near its position has left the cache; or the block of such a frame
  is unresolved (`Unresolved`).
* `muted_other_or_late`: a sample that is not played has one of the other causes, or the host has
  made a record, late at the level of the record, of the block of a frame within the lookahead of
  the position of the sample.
* `card_muted_le`: in a set of samples, those not played number at most those with another cause
  or far from a reference position, plus `⌊(capBlock - 1 + 2 lookahead + 2 ρ) / α⌋ + 1` for each
  record that is late at its own level, when the reference positions of the samples that are not
  far advance by at least `α` per sample.

What this file does not show: how many samples have another cause or are far from the reference,
and what the samples cost.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport

/-! ## Counting by causes -/

/-- **Samples counted by their causes** (`card_filter_le_of_fibers`). If every sample of `I` that
is muted and not bad is related to a cause of `C`, and two such samples related to the same cause
are fewer than `F` apart, the muted samples of `I` number at most the bad ones plus `F` for each
cause. -/
theorem card_filter_le_of_fibers {ι : Type*} [DecidableEq ι] (I : Finset ℕ) (muted bad : ℕ → Prop)
    [DecidablePred muted] [DecidablePred bad] (C : Finset ι) (F : ℕ) (rel : ℕ → ι → Prop)
    (hcover : ∀ k ∈ I, muted k → ¬ bad k → ∃ c ∈ C, rel k c)
    (hfib : ∀ c ∈ C, ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≤ k₂ → muted k₁ → ¬ bad k₁ → rel k₁ c →
      muted k₂ → ¬ bad k₂ → rel k₂ c → k₂ - k₁ < F) :
    (I.filter muted).card ≤ (I.filter bad).card + F * C.card := by
  classical
  let fiber : ι → Finset ℕ := fun c => I.filter fun k => muted k ∧ ¬ bad k ∧ rel k c
  have hsub : I.filter muted ⊆ I.filter bad ∪ C.biUnion fiber := by
    intro k hk
    obtain ⟨hkI, hm⟩ := Finset.mem_filter.1 hk
    by_cases hb : bad k
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hkI, hb⟩)
    · obtain ⟨c, hc, hrel⟩ := hcover k hkI hm hb
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hkI, hm, hb, hrel⟩⟩)
  have hfiber : ∀ c ∈ C, (fiber c).card ≤ F := by
    intro c hc
    by_cases hne : (fiber c).Nonempty
    · have h1 := Finset.min'_mem _ hne
      have h2 := Finset.max'_mem _ hne
      have h12 : (fiber c).min' hne ≤ (fiber c).max' hne := Finset.min'_le _ _ h2
      have hs : fiber c ⊆ Finset.Icc ((fiber c).min' hne) ((fiber c).max' hne) := fun k hk =>
        Finset.mem_Icc.2 ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
      have hcard := Finset.card_le_card hs
      rw [Nat.card_Icc] at hcard
      obtain ⟨hi1, hm1, hb1, hr1⟩ := Finset.mem_filter.1 h1
      obtain ⟨hi2, hm2, hb2, hr2⟩ := Finset.mem_filter.1 h2
      have := hfib c hc _ hi1 _ hi2 h12 hm1 hb1 hr1 hm2 hb2 hr2
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le _
  calc (I.filter muted).card
      ≤ (I.filter bad ∪ C.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ (I.filter bad).card + (C.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ (I.filter bad).card + ∑ c ∈ C, (fiber c).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (I.filter bad).card + C.card * F :=
        Nat.add_le_add_left (Finset.sum_le_card_nsmul C _ F hfiber) _
    _ = (I.filter bad).card + F * C.card := by rw [Nat.mul_comm]

/-! ## The causes for which a sample is not played -/

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-- **The causes, other than a late record, for which sample `k` of playback block `b` of speaker
`r` is not played**, when the request of the block is handled at step `n`, seen before step `N`:
the request is handled after the sample leaves; the host is not ready; the position of the sample
is negative or fails the age check; or a frame within the lookahead of the position has left the
cache of the host, or is of a block that is unresolved. -/
def MutedOther (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (b n k N : ℕ) : Prop :=
  (w.speaker r).out k ≤ (w.speaker r).asked b
    ∨ (w.host r ≠ m.sender
      ∧ (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) n).ready = false)
    ∨ (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k).1 < 0
    ∨ ageBounded (ToldConfig.ofTold m).rate (ToldConfig.ofTold m).capBlock la
        (paramsOfTold m la c u adaptTime).maxLat
        (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (w.host r) n).capRef
        (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k).1
        = false
    ∨ ∃ j : ℕ, |(j : ℝ) - (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
          w la r n b k).1| < (la : ℕ)
        ∧ ((∃ m' ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held
              (w.host r),
            j + 2 * (paramsOfTold m la c u adaptTime).cacheCap * (ToldConfig.ofTold m).capBlock
              ≤ m')
          ∨ Unresolved (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
            (j / (ToldConfig.ofTold m).capBlock) N)

omit [DecidableEq H] in
/-- The length of a capture block of the algorithm is that of the member. -/
theorem ofTold_capBlock (m : Told H R) : (ToldConfig.ofTold m).capBlock = m.devBlockSize none :=
  max_eq_right (m.devBlockSize_pos none)

omit [DecidableEq H] in
/-- The padding of the recorded delays is positive. -/
theorem ofTold_estDelayPad_pos (m : Told H R) : 0 < estDelayPad (ToldConfig.ofTold m) := by
  have hcb : (0 : ℝ) < ((ToldConfig.ofTold m).capBlock : ℝ) := by
    rw [ofTold_capBlock]
    exact_mod_cast m.devBlockSize_pos none
  have hdur : (0 : ℝ) < (ToldConfig.ofTold m).blockDur := div_pos hcb m.rate_pos
  exact lt_min (by positivity) (by norm_num)

/-- **A sample that is not played has another cause, or is charged to a record that is late at
its own level** (`muted_other_or_late`): the record is of the block of a frame within the
lookahead of the position of the sample that the host does not hold. -/
theorem muted_other_or_late (hw : Devices m f d w) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {r : Fin R} {b n k N : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.due)
      = some (.asked r b))
    (hmute : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none)
    (hN : n + 1 ≤ N) :
    MutedOther m w la c u adaptTime r b n k N
      ∨ ∃ x ∈ netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la N r,
        blockLateAt x.level
            (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r) = true
          ∧ ∃ j : ℕ, j / (ToldConfig.ofTold m).capBlock = x.block
            ∧ |(j : ℝ) - (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
              w la r n b k).1| < (la : ℕ)
            ∧ j ∉ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held
              (w.host r) := by
  have hcb : 0 < (ToldConfig.ofTold m).capBlock := by
    rw [ofTold_capBlock]
    exact m.devBlockSize_pos none
  have hhost : w.host r = (ToldConfig.ofTold m).host r := congrFun hw.host_eq r
  have hfirst : ∀ b', w.source.first b' = b' * (ToldConfig.ofTold m).capBlock := fun b' => by
    rw [ofTold_capBlock]
    exact hw.capture_first b'
  rcases muted_implies_not_ready_or_block_missing hw la c u adaptTime hk hb he hmute with
    h1 | h2 | h3 | h4 | ⟨j, hj, hjh | hov⟩
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (Or.inl h2))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · cases hage : ageBounded (ToldConfig.ofTold m).rate (ToldConfig.ofTold m).capBlock la
        (paramsOfTold m la c u adaptTime).maxLat
        (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (w.host r) n).capRef
        (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k).1
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hage))))
    · rcases missing_block_recorded (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (ofTold_estDelayPad_pos m) hcb hhost hw.sender_eq hfirst hk he hage hj hjh hN with
        ⟨x, hx, hxb, hlate⟩ | hun
      · exact Or.inr ⟨x, hx, hlate, j, hxb.symm, hj, hjh⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr hun⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl hov⟩))))

open Classical in
/-- **The samples that are not played, counted** (`card_muted_le`). Let every sample `k` of a set
`I` of samples of speaker `r` be of the playback block `B k`, whose request is handled at step
`n k` before step `N`. Let the samples that are not `far` have a position within `ρ` of a
reference position `xref k`, and let the reference positions of the samples that are not far
advance by at least `α > 0` per sample. Then the samples of `I` that are not played number at most
those with another cause (`MutedOther`) or far, plus `⌊(capBlock - 1 + 2 lookahead + 2 ρ) / α⌋ + 1`
for each record made before step `N` that is late at its own level. -/
theorem card_muted_le (hw : Devices m f d w) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {r : Fin R} (I : Finset ℕ) (B n : ℕ → ℕ) {N : ℕ}
    (hreq : ∀ k ∈ I, k ∈ (w.speaker r).block (B k)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).askedNext r = B k
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n k)).toState.due)
        = some (.asked r (B k))
      ∧ n k + 1 ≤ N)
    (far : ℕ → Prop) (xref : ℕ → ℝ) {α ρ : ℝ} (hα : 0 < α)
    (hnear : ∀ k ∈ I, ¬ far k →
      |(stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k) (B k)
        k).1 - xref k| < ρ)
    (hslope : ∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≤ k₂ → ¬ far k₁ → ¬ far k₂ →
      α * ((k₂ - k₁ : ℕ) : ℝ) ≤ xref k₂ - xref k₁) :
    (I.filter fun k => (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none).card
      ≤ (I.filter fun k => MutedOther m w la c u adaptTime r (B k) (n k) k N ∨ far k).card
        + (⌊((((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α⌋₊ + 1)
          * ((netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la N r).filter
              fun x => blockLateAt x.level
                (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length := by
  classical
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m la c u adaptTime with hp
  have hcb : 0 < cfg.capBlock := by
    rw [hcfg, ofTold_capBlock]
    exact m.devBlockSize_pos none
  set lateList := (netList cfg p w la N r).filter fun x =>
    blockLateAt x.level (x.outcome cfg p r) with hlateList
  set C : Finset ℕ := (lateList.map BlockRec.block).toFinset with hC
  have hCcard : C.card ≤ lateList.length :=
    (List.toFinset_card_le _).trans_eq (List.length_map _)
  refine (card_filter_le_of_fibers I _ _ C _
    (fun k s => ∃ j : ℕ, j / cfg.capBlock = s
      ∧ |(j : ℝ) - xref k| < ((la : ℕ) : ℝ) + ρ) ?_ ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCcard) _)
  · intro k hk hmute hbad
    obtain ⟨hkb, hbk, hek, hnk⟩ := hreq k hk
    rcases muted_other_or_late hw la c u adaptTime hkb hbk hek hmute hnk with
      hoth | ⟨x, hx, hl, j, hj, hjc, -⟩
    · exact absurd (Or.inl hoth) hbad
    · refine ⟨x.block, ?_, j, hj, ?_⟩
      · rw [hC, List.mem_toFinset]
        exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, hl⟩, rfl⟩
      · have hfar : ¬ far k := fun h => hbad (Or.inr h)
        have h1 := hnear k hk hfar
        have h2 := abs_sub_lt_iff.1 hjc
        have h3 := abs_sub_lt_iff.1 h1
        rw [abs_sub_lt_iff]
        constructor <;> linarith
  · rintro s - k₁ hk₁ k₂ hk₂ h12 - hb₁ ⟨j₁, hj₁, hd₁⟩ - hb₂ ⟨j₂, hj₂, hd₂⟩
    have hf₁ : ¬ far k₁ := fun h => hb₁ (Or.inr h)
    have hf₂ : ¬ far k₂ := fun h => hb₂ (Or.inr h)
    have hsl := hslope k₁ hk₁ k₂ hk₂ h12 hf₁ hf₂
    have hjj : (j₂ : ℝ) - (j₁ : ℝ) ≤ ((cfg.capBlock - 1 : ℕ) : ℝ) := by
      have hm1 := Nat.div_add_mod' j₁ cfg.capBlock
      have hm2 := Nat.div_add_mod' j₂ cfg.capBlock
      have hl2 := Nat.mod_lt j₂ hcb
      have hnat : j₂ ≤ j₁ + (cfg.capBlock - 1) := by
        rw [hj₁] at hm1
        rw [hj₂] at hm2
        omega
      have hcast : (j₂ : ℝ) ≤ (j₁ : ℝ) + ((cfg.capBlock - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hx : xref k₂ - xref k₁ < ((cfg.capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ := by
      linarith [(abs_lt.1 hd₁).2, (abs_lt.1 hd₂).1]
    have hlt : ((k₂ - k₁ : ℕ) : ℝ)
        < (((cfg.capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α :=
      (lt_div_iff₀' hα).2 (hsl.trans_lt hx)
    exact Nat.lt_succ_of_le (Nat.le_floor hlt.le)

end Run

end Unisono.Solutions.Adaptive
