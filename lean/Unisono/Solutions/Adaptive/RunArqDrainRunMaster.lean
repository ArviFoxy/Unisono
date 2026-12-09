-- SPDX-License-Identifier: MPL-2.0
module

public import Unisono.Solutions.Adaptive.RunArqDrainRunSplit

/-!
# Piece-1 Master Window & Deterministic Split (`piece1_det_split`)

Completes the deterministic layer of the unconditional Wi-Fi / hybrid / clustered-Wi-Fi
block-delivery theorem (`RunArqDrainRun`):

* **Section 1 (`ChWindowBound`):** bounds any unrolled `Q_ch` window `w_ch` plus `p1PostChTerm`
  by `p1.chSum` (`p1_chWindow_le_chSum`), split cleanly across the handover (`preTrig` +
  `nonTrigSlot`), `olderSlot`, `retxB`, and 3-tier reverse-feedback (`zMsg`) families.
* **Section 2 (`MasterDetSplit`):** combines `p1_post_split`, `QAlive = QLoss + QDelay`,
  `QLoss = QRem + QInFlight`, `QInFlight ≤ B`, `QRem 0 ≤ QRem (-2) + 5`,
  `qDelay_z0_card_le_three_age`, `p1_pre_qRem_le`, `realLindley_unroll`, and
  `p1_chWindow_le_chSum` into `piece1_det_split`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `Q_ch` Window Bound (`p1_chWindow_le_chSum`) -/

section ChWindowBound

variable {H : Type} {R : ℕ} [DecidableEq H]

omit [DecidableEq H] in
private theorem qPreSlackCount_mono {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    qPreSlackCount pl n₁ ≤ qPreSlackCount pl n₂ := by
  unfold qPreSlackCount
  have htk : 0 ≤ pl.tickHi := mul_nonneg (Real.exp_pos _).le htick.le
  have hn : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.2 hle
  have hle_r : Real.exp m.clockTolerance * ((n₁ : ℝ) * pl.tickHi + W_cd_pre m p) / (3 * p.tick / 4)
      ≤ Real.exp m.clockTolerance * ((n₂ : ℝ) * pl.tickHi + W_cd_pre m p) / (3 * p.tick / 4) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le) (by linarith)
  exact Nat.add_le_add_right (Nat.ceil_mono hle_r) 1

open Classical in
/-- Helper 1: bounds pre-`0` `preTrig` dirty penalties (`B`) plus pre-`0` `QLoss \ QLoss`
handover packet/drop counts (`1`) across `Ico (K_eff - m_hi) K_eff` by the `.inl` (`B + 1`) and
`.inr (.inl _)` (`1`) `xMsg` sums. -/
private theorem p1_chWin_handover_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b m_hi nPreQ : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) (hm_le : m_hi ≤ p1.K_eff) :
    (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      ((if h : n < p1.K_start then
          if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
              (p1.xSet nPreQ (.inl ⟨n, h⟩))
          then (p.arqBatchCap : ℝ) else 0
        else 0)
        + (((QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
              (-(p1.K_start : ℤ) + (n : ℤ) + 1)
            \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
              (-(p1.K_start : ℤ) + (n : ℤ))).filter fun s =>
            p1.q_skip ≤ pl.slotOf s d
              ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                  ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
              ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                  (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card : ℝ)))
      ≤ (∑ k : Fin p1.K_start,
            if d ∈ (p1.xMsg la b nPreQ (.inl k)).sentIn Set.univ (p1.xSet nPreQ (.inl k))
            then p1.xWt m_hi nPreQ (.inl k) else 0)
        + ∑ p' : Fin (p1.K_start + p1.M_trig + 1) × Fin 5,
            if d ∈ (p1.xMsg la b nPreQ (.inr (.inl p'))).sentIn Set.univ
                (p1.xSet nPreQ (.inr (.inl p')))
            then p1.xWt m_hi nPreQ (.inr (.inl p')) else 0 := by
  by_cases hm0 : m_hi = 0
  · subst hm0
    have hI : Finset.Ico (p1.K_eff - 0) p1.K_eff = ∅ := by simp
    rw [hI, Finset.sum_empty]
    refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (Finset.sum_nonneg fun p' _ => ?_)
    · split_ifs <;> [exact p1.xWt_nonneg 0 nPreQ (.inl k); exact le_rfl]
    · split_ifs <;> [exact p1.xWt_nonneg 0 nPreQ (.inr (.inl p')); exact le_rfl]
  let A_U : Set (ℝ × Bool) := {z | z.2 = true ∨ p1.d_pkt_U ≤ z.1}
  let badS : ℕ → Finset ℕ := fun n =>
    (QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
        (-(p1.K_start : ℤ) + (n : ℤ) + 1)
      \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
        (-(p1.K_start : ℤ) + (n : ℤ))).filter fun s =>
      p1.q_skip ≤ pl.slotOf s d
        ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
            ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
        ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
            (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t
  let isPre : ℕ → Prop := fun s =>
    ∃ k₀ ∈ Finset.Ico (-(p1.K_start : ℤ)) 0, preTrigOpt pl b p1.K_start k₀ d = some s
  -- Split each `badS n` into `isPre` (at most 1 block: `pl.sTrig b k d`) and `¬ isPre`.
  have hpre_card : ∀ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      (((badS n).filter isPre).card : ℝ)
        ≤ if h : n < p1.K_start then
            if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
                (p1.xSet nPreQ (.inl ⟨n, h⟩))
            then 1 else 0
          else 0 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
    have hn_lt : n < p1.K_start := by have := p1.K_eff_add_two; omega
    rw [dite_eq_left hn_lt]
    set k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
    by_cases hne : ((badS n).filter isPre).Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      have huniq : ∀ s ∈ (badS n).filter isPre, s = pl.sTrig b k d
          ∧ preTrigOpt pl b p1.K_start k d = some s := by
        intro s hs
        obtain ⟨hs_bad, k₀, hk₀, hopt⟩ := Finset.mem_filter.1 hs
        obtain ⟨hsD, -, -, -⟩ := Finset.mem_filter.1 hs_bad
        obtain ⟨hs_lt, hst_lo, hst_hi, -⟩ := (qLoss_dirty_step pl su.htick hd k).2 s hsD
        have hopt' := hopt; unfold preTrigOpt at hopt'; split_ifs at hopt' with hc
        have hs_eq : pl.sTrig b k₀ d = s := Option.some.inj hopt'
        have hle_k : k₀ ≤ k := by
          by_contra hgt; push Not at hgt
          have := sTrig_mono pl su.htick (b := b) hd (by omega : k + 1 ≤ k₀)
          omega
        have hge_k : k ≤ k₀ := by
          by_contra hlt; push Not at hlt
          have := sTrig_strictMono_of_pos pl su.htick hd hlt hc.1
          omega
        have heq : k₀ = k := le_antisymm hle_k hge_k
        subst heq; exact ⟨hs_eq.symm, hopt⟩
      have hsub : (badS n).filter isPre ⊆ {pl.sTrig b k d} := fun s hs =>
        Finset.mem_singleton.2 (huniq s hs).1
      have hcard1 : ((badS n).filter isPre).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      obtain ⟨hs0_eq, hopt0⟩ := huniq s₀ hs₀
      obtain ⟨-, -, hbad0, t₀, hfat0⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hs₀).1
      have hsent0 : d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, hn_lt⟩)).sentIn Set.univ
          (p1.xSet nPreQ (.inl ⟨n, hn_lt⟩)) :=
        handoverOfOptMessage_sentIn (measurable_preTrigOpt pl b p1.K_start k)
          (preTrigOpt_maskDraw pl b p1.K_start k) hopt0 hfat0 (by
            change d.dropped m.sender j _ = true ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j _
            exact hbad0)
      rw [ite_eq_left hsent0]; exact_mod_cast hcard1
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]
      split_ifs <;> norm_num
  -- Bound the `.inl` side: sum of `(B + 1)` indicators over `Ico (K_eff - m_hi) K_eff`.
  have hinl_le : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        if h : n < p1.K_start then
          if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
              (p1.xSet nPreQ (.inl ⟨n, h⟩))
          then (p.arqBatchCap + 1 : ℝ) else 0
        else 0)
      ≤ ∑ k : Fin p1.K_start,
          if d ∈ (p1.xMsg la b nPreQ (.inl k)).sentIn Set.univ (p1.xSet nPreQ (.inl k))
          then p1.xWt m_hi nPreQ (.inl k) else 0 := by
    let g : Fin p1.K_start → ℝ := fun k =>
      if d ∈ (p1.xMsg la b nPreQ (.inl k)).sentIn Set.univ (p1.xSet nPreQ (.inl k))
      then p1.xWt m_hi nPreQ (.inl k) else 0
    have hg_nn : ∀ k, 0 ≤ g k := fun k => by
      dsimp only [g]; split_ifs
      · exact p1.xWt_nonneg m_hi nPreQ (.inl k)
      · exact le_rfl
    have heq : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
          if h : n < p1.K_start then
            if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
                (p1.xSet nPreQ (.inl ⟨n, h⟩))
            then (p.arqBatchCap + 1 : ℝ) else 0
          else 0)
        = ∑ k ∈ (Finset.univ : Finset (Fin p1.K_start)).filter
            (fun k => p1.K_eff - m_hi ≤ k.1 ∧ k.1 < p1.K_eff), g k := by
      refine Finset.sum_bij (fun n hn => ⟨n, by
          have := (Finset.mem_Ico.1 hn).2; have := p1.K_eff_add_two; omega⟩)
        (fun n hn => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ico.1 hn⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun k hk => ⟨k.1, Finset.mem_Ico.2 (Finset.mem_filter.1 hk).2, Fin.ext rfl⟩)
        (fun n hn => ?_)
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
      have hn_lt : n < p1.K_start := by have := p1.K_eff_add_two; omega
      rw [dite_eq_left hn_lt]; dsimp only [g, Piece1Spec.xWt]
      by_cases hs : d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, hn_lt⟩)).sentIn Set.univ
          (p1.xSet nPreQ (.inl ⟨n, hn_lt⟩))
      · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_right hm0, ite_eq_left ⟨hn1, hn2⟩]
      · rw [ite_eq_right hs, ite_eq_right hs]
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg hg_nn
  -- Bound the `.inr (.inl _)` side: inject all `(n, s)` with `s ∈ (badS n).filter (¬ isPre)`
  -- into `Fin (K_start + M_trig + 1) × Fin 5`.
  let S_nontrig := (Finset.Ico (p1.K_eff - m_hi) p1.K_eff).biUnion fun n =>
    (badS n).filter fun s => ¬ isPre s
  have hdisj_bad : Set.PairwiseDisjoint (Finset.Ico (p1.K_eff - m_hi) p1.K_eff : Set ℕ)
      (fun n => (badS n).filter fun s => ¬ isPre s) := by
    intro n₁ hn₁ n₂ hn₂ hne
    refine Finset.disjoint_left.2 fun s hs1 hs2 => ?_
    have h1 := (qLoss_dirty_step pl su.htick hd (-(p1.K_start : ℤ) + (n₁ : ℤ))).2 s
      (Finset.mem_filter.1 (Finset.mem_filter.1 hs1).1).1
    have h2 := (qLoss_dirty_step pl su.htick hd (-(p1.K_start : ℤ) + (n₂ : ℤ))).2 s
      (Finset.mem_filter.1 (Finset.mem_filter.1 hs2).1).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := sTrig_mono pl su.htick (b := b) hd
        (by omega : -(p1.K_start : ℤ) + (n₁ : ℤ) + 1 ≤ -(p1.K_start : ℤ) + (n₂ : ℤ))
      omega
    · have := sTrig_mono pl su.htick (b := b) hd
        (by omega : -(p1.K_start : ℤ) + (n₂ : ℤ) + 1 ≤ -(p1.K_start : ℤ) + (n₁ : ℤ))
      omega
  have hcard_union : ∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        ((badS n).filter fun s => ¬ isPre s).card = S_nontrig.card :=
    (Finset.card_biUnion hdisj_bad).symm
  let goodSlot : Finset (Fin (p1.K_start + p1.M_trig + 1) × Fin 5) :=
    Finset.univ.filter fun p' =>
      p1.q_skip ≤ p'.2.1 ∧ p1.K_eff - m_hi ≤ p'.1.1
        ∧ d ∈ (p1.xMsg la b nPreQ (.inr (.inl p'))).sentIn Set.univ
            (p1.xSet nPreQ (.inr (.inl p')))
  have hinj_nt : S_nontrig.card ≤ goodSlot.card := by
    let φ : ℕ → Fin (p1.K_start + p1.M_trig + 1) × Fin 5 := fun s =>
      let ks : ℤ := pl.nextGrid s d - pl.z0 b d
      let kIdx : ℕ := (ks + (p1.K_start : ℤ) + (p1.M_trig : ℤ) + 1).toNat
      (⟨min kIdx (p1.K_start + p1.M_trig), by omega⟩,
        ⟨min (pl.slotOf s d) 4, by omega⟩)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro s hs
      obtain ⟨n, hn, hs_n⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
      obtain ⟨hs_bad, hnot_pre⟩ := Finset.mem_filter.1 hs_n
      obtain ⟨hsD, hslot_ge, hbad_pkt, t_f, hfat⟩ := Finset.mem_filter.1 hs_bad
      set k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
      obtain ⟨hs_lt, hst_lo, hst_hi, -⟩ := (qLoss_dirty_step pl su.htick hd k).2 s hsD
      obtain ⟨hng_lo, hng_hi⟩ :=
        nextGrid_bounds_of_sTrig_Ico pl su hd hsh p1.hblk_trig hst_lo hst_hi
      set ks : ℤ := pl.nextGrid s d - pl.z0 b d
      have hM := p1.hM_trig; have hKe := p1.K_eff_add_two
      have hk_lo : p1.K_eff - m_hi ≤ (ks + (p1.K_start : ℤ) + (p1.M_trig : ℤ) + 1).toNat := by
        dsimp only [ks, k] at hng_lo ⊢; omega
      have hk_hi : (ks + (p1.K_start : ℤ) + (p1.M_trig : ℤ) + 1).toNat
          ≤ p1.K_start + p1.M_trig := by
        dsimp only [ks, k] at hng_hi ⊢; omega
      have hsl_lt : pl.slotOf s d < 5 := (pl.slotOf_props su.htick su.hj hd hsh).1 s
      have hkz_eq : -(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + ((φ s).1.1 : ℤ) = ks := by
        dsimp only [φ]; rw [Nat.min_eq_left hk_hi]
        have hnn : 0 ≤ ks + (p1.K_start : ℤ) + (p1.M_trig : ℤ) + 1 := by
          dsimp only [ks, k] at hng_lo ⊢; omega
        omega
      have hq_eq : (φ s).2.1 = pl.slotOf s d := by dsimp only [φ]; omega
      have hsb : slotBlockOpt pl b (-(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + ((φ s).1.1 : ℤ))
          (φ s).2 d = some s := by
        rw [hkz_eq]
        exact slotBlockOpt_eq_some_of_regular pl su.htick su.hj hd hsh hs_lt
          (by dsimp only [ks]; ring) hq_eq.symm
      have hnt : nonTrigSlotOpt pl b p1.K_start
          (-(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + ((φ s).1.1 : ℤ)) (φ s).2 d = some s := by
        rcases slotBlockOpt_eq_nonTrig_or_preTrig pl (K_start := p1.K_start) hsb with h1 | h2
        · exact h1
        · exact absurd h2 hnot_pre
      have hsent : d ∈ (p1.xMsg la b nPreQ (.inr (.inl (φ s)))).sentIn Set.univ
          (p1.xSet nPreQ (.inr (.inl (φ s)))) := by
        have hset_eq : p1.xSet nPreQ (.inr (.inl (φ s))) = A_U := by
          dsimp only [Piece1Spec.xSet]; rw [hq_eq]; exact ite_eq_left hslot_ge
        rw [hset_eq]
        exact handoverOfOptMessage_sentIn (measurable_nonTrigSlotOpt pl b p1.K_start _ _)
          (nonTrigSlotOpt_maskDraw pl b p1.K_start _ _) hnt hfat (by
            change d.dropped m.sender j _ = true ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j _
            exact hbad_pkt)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hq_eq], ?_, hsent⟩
      dsimp only [φ]; rwa [Nat.min_eq_left hk_hi]
    · intro s₁ hs₁ s₂ hs₂ hφ
      have hnt_of : ∀ s ∈ S_nontrig, nonTrigSlotOpt pl b p1.K_start
          (-(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + ((φ s).1.1 : ℤ)) (φ s).2 d = some s := by
        intro s hs
        obtain ⟨n, hn, hs_n⟩ := Finset.mem_biUnion.1 hs
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
        obtain ⟨hs_bad, hnot_pre⟩ := Finset.mem_filter.1 hs_n
        obtain ⟨hsD, -, -, -⟩ := Finset.mem_filter.1 hs_bad
        set k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
        obtain ⟨hs_lt, hst_lo, hst_hi, -⟩ := (qLoss_dirty_step pl su.htick hd k).2 s hsD
        obtain ⟨hng_lo, hng_hi⟩ :=
          nextGrid_bounds_of_sTrig_Ico pl su hd hsh p1.hblk_trig hst_lo hst_hi
        set ks : ℤ := pl.nextGrid s d - pl.z0 b d
        have hM := p1.hM_trig; have hKe := p1.K_eff_add_two
        have hk_hi : (ks + (p1.K_start : ℤ) + (p1.M_trig : ℤ) + 1).toNat
            ≤ p1.K_start + p1.M_trig := by
          dsimp only [ks, k] at hng_hi ⊢; omega
        have hsl_lt : pl.slotOf s d < 5 := (pl.slotOf_props su.htick su.hj hd hsh).1 s
        have hkz_eq : -(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + ((φ s).1.1 : ℤ) = ks := by
          dsimp only [φ]; rw [Nat.min_eq_left hk_hi]
          have hnn : 0 ≤ ks + (p1.K_start : ℤ) + (p1.M_trig : ℤ) + 1 := by
            dsimp only [ks, k] at hng_lo ⊢; omega
          omega
        have hq_eq : (φ s).2.1 = pl.slotOf s d := by dsimp only [φ]; omega
        have hsb : slotBlockOpt pl b (-(p1.K_start : ℤ) - (p1.M_trig : ℤ) - 1 + ((φ s).1.1 : ℤ))
            (φ s).2 d = some s := by
          rw [hkz_eq]
          exact slotBlockOpt_eq_some_of_regular pl su.htick su.hj hd hsh hs_lt
            (by dsimp only [ks]; ring) hq_eq.symm
        rcases slotBlockOpt_eq_nonTrig_or_preTrig pl (K_start := p1.K_start) hsb with h1 | h2
        · exact h1
        · exact absurd h2 hnot_pre
      have h1 := hnt_of s₁ hs₁
      have h2 := hnt_of s₂ hs₂
      rw [hφ] at h1
      exact Option.some.inj (h1.symm.trans h2)
  have hslot_le : (goodSlot.card : ℝ)
      ≤ ∑ p' : Fin (p1.K_start + p1.M_trig + 1) × Fin 5,
          if d ∈ (p1.xMsg la b nPreQ (.inr (.inl p'))).sentIn Set.univ
              (p1.xSet nPreQ (.inr (.inl p')))
          then p1.xWt m_hi nPreQ (.inr (.inl p')) else 0 := by
    have heq : (goodSlot.card : ℝ)
        = ∑ p' ∈ goodSlot,
            if d ∈ (p1.xMsg la b nPreQ (.inr (.inl p'))).sentIn Set.univ
                (p1.xSet nPreQ (.inr (.inl p')))
            then p1.xWt m_hi nPreQ (.inr (.inl p')) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p' hp' => ?_
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp'
      rw [ite_eq_left h3]; dsimp only [Piece1Spec.xWt]
      rw [ite_eq_right hm0, ite_eq_left ⟨h1, h2⟩, Nat.cast_one]
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun p' => by
      split_ifs <;> [exact p1.xWt_nonneg m_hi nPreQ (.inr (.inl p')); exact le_rfl]
  -- Combine per-tick `badS = (badS.filter isPre) ∪ (badS.filter ¬isPre)`!
  have hsplit_sum : ∀ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      ((if h : n < p1.K_start then
          if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
              (p1.xSet nPreQ (.inl ⟨n, h⟩))
          then (p.arqBatchCap : ℝ) else 0
        else 0) + ((badS n).card : ℝ))
      ≤ (if h : n < p1.K_start then
            if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
                (p1.xSet nPreQ (.inl ⟨n, h⟩))
            then (p.arqBatchCap + 1 : ℝ) else 0
          else 0)
        + (((badS n).filter fun s => ¬ isPre s).card : ℝ) := by
    intro n hn
    have hcard_eq : ((badS n).card : ℝ)
        = (((badS n).filter isPre).card : ℝ)
          + (((badS n).filter fun s => ¬ isPre s).card : ℝ) := by
      have hnat : ((badS n).filter isPre).card + ((badS n).filter fun s => ¬ isPre s).card
          = (badS n).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
        congr 1; ext s; by_cases h : isPre s <;> simp [h]
      exact_mod_cast hnat.symm
    have hp := hpre_card n hn
    have hn_lt : n < p1.K_start := by
      have := (Finset.mem_Ico.1 hn).2; have := p1.K_eff_add_two; omega
    rw [dite_eq_left hn_lt] at hp ⊢
    split_ifs at hp ⊢ <;> linarith
  have htot := Finset.sum_le_sum hsplit_sum
  simp only [Finset.sum_add_distrib] at htot ⊢
  have hnt_r : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        (((badS n).filter fun s => ¬ isPre s).card : ℝ)) ≤ (goodSlot.card : ℝ) := by
    rw [← Nat.cast_sum, hcard_union]; exact_mod_cast hinj_nt
  linarith only [htot, hinl_le, hnt_r, hslot_le]

open Classical in
/-- Helper 2: bounds pre-`0` + post-`0` `olderSlot` packet/drop counts across
`Ico (K_eff - m_hi) K_eff` and `Ico 0 (qPostCount pl)` by the `.inr (.inr (.inl _))` `xMsg` sum. -/
private theorem p1_chWin_older_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {la : ℕ+} {b m_hi : ℕ} {d : Draw H R} (hd : d.Regular f) :
    let nPreQ := if m_hi = 0 then 0 else qPreSlackCount pl (m_hi + 2)
    (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
      ((∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
          (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
            ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
          ((Finset.range p.arqBatchCap).filter fun l =>
            olderSent pl la b q l d
              ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                  ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card : ℕ)
        : ℝ))
      + ((∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
          ((Finset.range p.arqBatchCap).filter fun l =>
            olderSent pl la b q l d
              ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                  ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card : ℕ)
        : ℝ)
      ≤ ∑ ql : Fin (nPreQ + qPostCount pl) × Fin p.arqBatchCap,
          if d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inl ql)))).sentIn Set.univ
              (p1.xSet nPreQ (.inr (.inr (.inl ql))))
          then p1.xWt m_hi nPreQ (.inr (.inr (.inl ql))) else 0 := by
  intro nPreQ
  let preInd : ℤ → ℕ → Prop := fun q l =>
    olderSent pl la b q l d
      ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
          ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j (olderNum pl la b q l d))
  let postInd : ℤ → ℕ → Prop := fun q l =>
    olderSent pl la b q l d
      ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
          ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j (olderNum pl la b q l d))
  have hpre_le : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
        ((∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
            (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
            ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card : ℕ) : ℝ))
      ≤ ∑ q_idx : Fin nPreQ, ∑ l : Fin p.arqBatchCap,
          let qz : ℤ := -(nPreQ : ℤ) + (q_idx.1 : ℤ)
          if preInd qz l.1 then (p1.M_w_pre : ℝ) else 0 := by
    by_cases hm0 : m_hi = 0
    · subst hm0; simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    have hnPre_eq : nPreQ = qPreSlackCount pl (m_hi + 2) := ite_eq_right hm0
    have hstep_sub : ∀ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
        (∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
            (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
            ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card)
          ≤ ∑ q ∈ Finset.Ico (-(nPreQ : ℤ)) 0,
              if pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                  ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev
              then ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card else 0 := by
      intro n hn k
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset fun q hq => ?_
      obtain ⟨hqI, hov⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.1 hqI
      have hkn : (-k).toNat ≤ m_hi + 2 := by
        have := (Finset.mem_Ico.1 hn).1; have := p1.K_eff_add_two; dsimp only [k]; omega
      have hqm := qPreSlackCount_mono pl su.htick hkn
      rw [← hnPre_eq] at hqm
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hq2⟩, hov⟩
    have hsum_nat : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
          let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
          ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
              (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
              ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card)
        ≤ ∑ q ∈ Finset.Ico (-(nPreQ : ℤ)) 0,
            p1.M_w_pre * ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card := by
      refine (Finset.sum_le_sum hstep_sub).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      have hbij : ((Finset.Ico (p1.K_eff - m_hi) p1.K_eff).filter fun (n : ℕ) =>
            pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d - W_cd_pre m p - t34 m p
                ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b (-(p1.K_start : ℤ) + (n : ℤ)) d + pl.D_rev).card
          ≤ ((Finset.Ico (-(p1.K_start : ℤ) + ((p1.K_eff - m_hi : ℕ) : ℤ))
              (-(p1.K_start : ℤ) + (p1.K_eff : ℤ))).filter fun k =>
            pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
              ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev).card :=
        Finset.card_le_card_of_injOn (fun n : ℕ => -(p1.K_start : ℤ) + (n : ℤ))
          (fun n hn => by
            obtain ⟨hnI, hov⟩ := Finset.mem_filter.1 hn
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hnI
            exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by dsimp only; omega,
              by dsimp only; omega⟩, hov⟩)
          (fun _ _ _ _ h => by dsimp only at h; omega)
      exact hbij.trans (pre_window_tick_overlap_le p1 su.htick hd)
    have hsum_r : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
          let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
          ((∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
              (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
              ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card : ℕ) : ℝ))
        ≤ ∑ q ∈ Finset.Ico (-(nPreQ : ℤ)) 0,
            (p1.M_w_pre : ℝ)
              * (((Finset.range p.arqBatchCap).filter fun l => preInd q l).card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).2 hsum_nat
      rw [Nat.cast_sum, Nat.cast_sum] at h
      simp only [Nat.cast_mul] at h; exact h
    refine hsum_r.trans_eq ?_
    refine Finset.sum_bij (fun q hq => ⟨(q + (nPreQ : ℤ)).toNat, by
        have := Finset.mem_Ico.1 hq; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ h => by
        have h1 := (Finset.mem_Ico.1 hq₁).1; have h2 := (Finset.mem_Ico.1 hq₂).1
        have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (fun q_idx _ => ⟨-(nPreQ : ℤ) + (q_idx.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun q hq => ?_)
    have hq_eq : -(nPreQ : ℤ) + ((q + (nPreQ : ℤ)).toNat : ℤ) = q := by
      have := (Finset.mem_Ico.1 hq).1; omega
    dsimp only; rw [hq_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard_l : ((Finset.range p.arqBatchCap).filter fun l => preInd q l).card
        = ((Finset.univ : Finset (Fin p.arqBatchCap)).filter fun l => preInd q l.1).card :=
      Finset.card_bij (fun l hl => ⟨l, Finset.mem_range.1 (Finset.mem_filter.1 hl).1⟩)
        (fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hl).2⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun l hl => ⟨l.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 l.2,
          (Finset.mem_filter.1 hl).2⟩, Fin.ext rfl⟩)
    exact_mod_cast hcard_l
  have hpost_eq : ((∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
        ((Finset.range p.arqBatchCap).filter fun l => postInd q l).card : ℕ) : ℝ)
      = ∑ q_idx : Fin (qPostCount pl), ∑ l : Fin p.arqBatchCap,
          if postInd (q_idx.1 : ℤ) l.1 then (1 : ℝ) else 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun q hq => ⟨q.toNat, by have := Finset.mem_Ico.1 hq; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ h => by
        have h1 := (Finset.mem_Ico.1 hq₁).1; have h2 := (Finset.mem_Ico.1 hq₂).1
        have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (fun q_idx _ => ⟨(q_idx.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun q hq => ?_)
    have hq_eq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (Finset.mem_Ico.1 hq).1
    dsimp only; rw [hq_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hcard_l : ((Finset.range p.arqBatchCap).filter fun l => postInd q l).card
        = ((Finset.univ : Finset (Fin p.arqBatchCap)).filter fun l => postInd q l.1).card :=
      Finset.card_bij (fun l hl => ⟨l, Finset.mem_range.1 (Finset.mem_filter.1 hl).1⟩)
        (fun l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hl).2⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun l hl => ⟨l.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 l.2,
          (Finset.mem_filter.1 hl).2⟩, Fin.ext rfl⟩)
    exact_mod_cast hcard_l
  -- Split RHS `Fin (nPreQ + qPostCount pl) × Fin B` into `Fin nPreQ` + `Fin (qPostCount pl)`.
  rw [Fintype.sum_prod_type, Fin.sum_univ_add]
  have hL_le : (∑ q_idx : Fin nPreQ, ∑ l : Fin p.arqBatchCap,
        if preInd (-(nPreQ : ℤ) + (q_idx.1 : ℤ)) l.1 then (p1.M_w_pre : ℝ) else 0)
      ≤ ∑ q_idx : Fin nPreQ, ∑ l : Fin p.arqBatchCap,
          if d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inl (Fin.castAdd _ q_idx, l))))).sentIn
              Set.univ (p1.xSet nPreQ (.inr (.inr (.inl (Fin.castAdd _ q_idx, l)))))
          then p1.xWt m_hi nPreQ (.inr (.inr (.inl (Fin.castAdd _ q_idx, l)))) else 0 := by
    refine Finset.sum_le_sum fun q_idx _ => Finset.sum_le_sum fun l _ => ?_
    have hlt : (Fin.castAdd (qPostCount pl) q_idx).1 < nPreQ := q_idx.2
    have hxS : p1.xSet nPreQ (.inr (.inr (.inl (Fin.castAdd (qPostCount pl) q_idx, l))))
        = {z : ℝ × Bool | z.2 = true ∨ p1.d_pkt_pipe ≤ z.1} := by
      dsimp only [Piece1Spec.xSet]; exact ite_eq_left hlt
    have hxW : p1.xWt m_hi nPreQ (.inr (.inr (.inl (Fin.castAdd (qPostCount pl) q_idx, l))))
        = (p1.M_w_pre : ℝ) := by
      dsimp only [Piece1Spec.xWt]; exact ite_eq_left hlt
    rw [hxS, hxW]
    by_cases hp : preInd (-(nPreQ : ℤ) + (q_idx.1 : ℤ)) l.1
    · rw [ite_eq_left hp]
      obtain ⟨⟨t, hfat⟩, hbad⟩ := hp
      have hsent : d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inl (Fin.castAdd _ q_idx, l))))).sentIn
          Set.univ {z : ℝ × Bool | z.2 = true ∨ p1.d_pkt_pipe ≤ z.1} :=
        sendRule_slotSentIn_of_slotFirstAt
          (retxOlderRule_decided p (ToldConfig.ofTold m).capBlock m.sender j b
            (measurable_wStart pl b _) (measurable_wStop pl b _)
            (wStart_maskDraw pl b _) (wStop_maskDraw pl b _)) hfat (by
          change d.dropped m.sender j _ = true ∨ p1.d_pkt_pipe ≤ d.pktJitter m.sender j _
          exact hbad)
      rw [ite_eq_left hsent]
    · rw [ite_eq_right hp]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  have hR_le : (∑ q_idx : Fin (qPostCount pl), ∑ l : Fin p.arqBatchCap,
        if postInd (q_idx.1 : ℤ) l.1 then (1 : ℝ) else 0)
      ≤ ∑ q_idx : Fin (qPostCount pl), ∑ l : Fin p.arqBatchCap,
          if d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inl (Fin.natAdd nPreQ q_idx, l))))).sentIn
              Set.univ (p1.xSet nPreQ (.inr (.inr (.inl (Fin.natAdd nPreQ q_idx, l)))))
          then p1.xWt m_hi nPreQ (.inr (.inr (.inl (Fin.natAdd nPreQ q_idx, l)))) else 0 := by
    refine Finset.sum_le_sum fun q_idx _ => Finset.sum_le_sum fun l _ => ?_
    have hge : ¬ (Fin.natAdd nPreQ q_idx).1 < nPreQ := by simp
    have hxS : p1.xSet nPreQ (.inr (.inr (.inl (Fin.natAdd nPreQ q_idx, l))))
        = {z : ℝ × Bool | z.2 = true ∨ p1.d_pkt_post ≤ z.1} := by
      dsimp only [Piece1Spec.xSet]; exact ite_eq_right hge
    have hxW : p1.xWt m_hi nPreQ (.inr (.inr (.inl (Fin.natAdd nPreQ q_idx, l)))) = 1 := by
      dsimp only [Piece1Spec.xWt]; exact ite_eq_right hge
    rw [hxS, hxW]
    have hqz : -(nPreQ : ℤ) + ((Fin.natAdd nPreQ q_idx).1 : ℤ) = (q_idx.1 : ℤ) := by
      simp only [Fin.val_natAdd, Nat.cast_add]; ring
    by_cases hp : postInd (q_idx.1 : ℤ) l.1
    · rw [ite_eq_left hp]
      obtain ⟨⟨t, hfat⟩, hbad⟩ := hp
      have hsent : d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inl (Fin.natAdd nPreQ q_idx, l))))).sentIn
          Set.univ {z : ℝ × Bool | z.2 = true ∨ p1.d_pkt_post ≤ z.1} := by
        rw [← hqz] at hfat hbad
        dsimp only [Piece1Spec.xMsg]
        exact sendRule_slotSentIn_of_slotFirstAt _ hfat (by
          change d.dropped m.sender j _ = true ∨ p1.d_pkt_post ≤ d.pktJitter m.sender j _
          exact hbad)
      rw [ite_eq_left hsent]
    · rw [ite_eq_right hp]; split_ifs <;> norm_num
  linarith only [hpre_le, hpost_eq, hL_le, hR_le]

open Classical in
/-- Helper 3: bounds the post-`0` `EvEbJit` (`cdMult * B`) count by the `.inr (.inr (.inr _))`
`xMsg` sum. -/
private theorem p1_chWin_retxB_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {la : ℕ+} {b m_hi nPreQ : ℕ} {d : Draw H R} :
    ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ)
        * (((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card : ℝ)
      ≤ ∑ c : Fin (N_cd pl),
          if d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inr c)))).sentIn Set.univ
              (p1.xSet nPreQ (.inr (.inr (.inr c))))
          then p1.xWt m_hi nPreQ (.inr (.inr (.inr c))) else 0 := by
  have heq : ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ)
        * (((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card : ℝ)
      = ∑ c : Fin (N_cd pl), if EvEbJit cp la b c.1 d
          then ((p1.cdMult * p.arqBatchCap : ℕ) : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard_c : ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
        = ((Finset.univ : Finset (Fin (N_cd pl))).filter fun c => EvEbJit cp la b c.1 d).card :=
      Finset.card_bij (fun c hc => ⟨c, Finset.mem_range.1 (Finset.mem_filter.1 hc).1⟩)
        (fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun c hc => ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 c.2,
          (Finset.mem_filter.1 hc).2⟩, Fin.ext rfl⟩)
    exact_mod_cast hcard_c
  rw [heq]
  refine Finset.sum_le_sum fun c _ => ?_
  dsimp only [Piece1Spec.xWt]
  by_cases heb : EvEbJit cp la b c.1 d
  · rw [ite_eq_left heb]
    obtain ⟨⟨t, hfat⟩, hbad⟩ := heb
    have hsent : d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inr c)))).sentIn Set.univ
        (p1.xSet nPreQ (.inr (.inr (.inr c)))) := by
      dsimp only [Piece1Spec.xMsg, Piece1Spec.xSet]
      exact sendRule_sentIn_of_firstAt _ hfat (by
        change d.dropped m.sender j _ = true ∨ cp.D_pkt_b ≤ d.pktJitter m.sender j _
        rcases hbad with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2.le)
    rw [ite_eq_left hsent]
  · rw [ite_eq_right heb]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

open Classical in
/-- Helper 4: bounds pre-`0` + post-`0` reverse-feedback (`EvRevDrop`, `EvRevDiff`, `EvRevPos`)
contributions across `Ico (K_eff - m_hi) K_eff` and `T_post` by the 3-tier `zMsg` sum. -/
private theorem p1_chWin_rev_le [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f)
    {nBlk_ch : ℕ} {blkHi_ch : Fin nBlk_ch → ℕ} (w_ch : ChWin nBlk_ch)
    (hm_le : chWinHi p1.K_eff blkHi_ch w_ch ≤ p1.K_eff) :
    let m_hi := chWinHi p1.K_eff blkHi_ch w_ch
    let k_lo := chWinFbLo p1.K_eff blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L blkHi_ch w_ch
    let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
    (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
      (if EvRevDrop pl la b k d then (p.arqBatchCap : ℝ) else 0)
        + (if EvRevDiff pl la b (k - 1) d
              ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                  ≤ revDiffAB pl b k d + d.pktJitter j m.sender (fbNum pl la b (k - 1) d)
            then (p.arqBatchCap : ℝ) else 0)
        + (if ∃ k' ∈ Finset.Ico (k - 3) (k + 1), EvRevPos cp la b k' d
              ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                    (d.jitter j m.sender (pl.gridTime b k' d)))
                  ≤ d.pktJitter j m.sender (fbNum pl la b k' d)
            then (p.arqBatchCap : ℝ) else 0))
      + (p.arqBatchCap : ℝ)
          * (((Finset.range pl.K_L).filter fun r : ℕ => EvRevDrop pl la b (r : ℤ) d).card : ℝ)
      + (p.arqBatchCap : ℝ) * (((Finset.range pl.K_L).filter fun r : ℕ =>
          EvRevDiff pl la b ((r : ℤ) - 1) d
            ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                ≤ revDiffAB pl b (r : ℤ) d
                  + d.pktJitter j m.sender (fbNum pl la b ((r : ℤ) - 1) d)).card : ℝ)
      + (2 * p.arqBatchCap : ℝ) * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
          EvRevPos cp la b k d
            ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                  (d.jitter j m.sender (pl.gridTime b k d)))
                ≤ d.pktJitter j m.sender (fbNum pl la b k d)).card : ℝ)
      ≤ ∑ k : Fin M_d,
          if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
              {u : ℝ × Bool | p1.revPosThr (p1.revPosIdx b k_lo k d) ≤ u.1}
          then a₃
          else if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ {u : ℝ × Bool | u.2 = true}
          then (2 * p.arqBatchCap : ℝ)
          else if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
              {u : ℝ × Bool | max 0 (p1.revDiffThr b k_lo k d) ≤ u.1}
          then (p.arqBatchCap : ℝ) else 0 := by
  intro m_hi k_lo M_d a₃
  have hB_nn : (0 : ℝ) ≤ (p.arqBatchCap : ℝ) := Nat.cast_nonneg _
  have hk_end : k_lo + (M_d : ℤ) = (pl.K_L : ℤ) := by
    cases w_ch <;> dsimp only [k_lo, M_d, chWinFbLo, chWinFbCount] <;> omega
  have hk_le_m3 : k_lo ≤ -3 := by
    cases w_ch <;> dsimp only [k_lo, chWinFbLo] <;> omega
  have hk_le_pre : m_hi ≠ 0 → k_lo ≤ -5 - (m_hi : ℤ) := by
    intro hne; cases w_ch with
    | none => exact absurd rfl hne
    | some _ => dsimp only [k_lo, m_hi, chWinFbLo, chWinHi]; omega
  -- Helper predicates indexed by `z : ℤ`.
  let P_drop : ℤ → Prop := fun z => EvRevDrop pl la b z d
  let P_diff : ℤ → Prop := fun z => EvRevDiff pl la b z d
    ∧ pl.tickLo - t34 m p - p1.d_rx_diff
        ≤ revDiffAB pl b (z + 1) d + d.pktJitter j m.sender (fbNum pl la b z d)
  let P_pos : ℤ → Prop := fun z => EvRevPos cp la b z d
    ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR (d.jitter j m.sender (pl.gridTime b z d)))
        ≤ d.pktJitter j m.sender (fbNum pl la b z d)
  -- Per-`z` implications into `zMsg.sentIn`.
  have himp_drop : ∀ k : Fin M_d, P_drop (k_lo + (k.1 : ℤ)) →
      d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ {u : ℝ × Bool | u.2 = true} := by
    intro k ⟨⟨t, hfat⟩, hdrop⟩
    exact sendRule_sentIn_of_firstAt _ hfat hdrop
  have himp_diff : ∀ k : Fin M_d, P_diff (k_lo + (k.1 : ℤ)) →
      d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
        {u : ℝ × Bool | max 0 (p1.revDiffThr b k_lo k d) ≤ u.1} := by
    intro k ⟨⟨⟨t, hfat⟩, _⟩, hineq⟩
    refine sendRule_sentIn_of_firstAt _ hfat ?_
    change max 0 (p1.revDiffThr b k_lo k d) ≤ d.pktJitter j m.sender (fbNum pl la b _ d)
    have hnn := hd.pktJitter_nonneg j m.sender (fbNum pl la b (k_lo + (k.1 : ℤ)) d)
    unfold Piece1Spec.revDiffThr
    exact max_le hnn (by linarith)
  have himp_pos : ∀ k : Fin M_d, P_pos (k_lo + (k.1 : ℤ)) →
      d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
        {u : ℝ × Bool | p1.revPosThr (p1.revPosIdx b k_lo k d) ≤ u.1} := by
    intro k ⟨⟨⟨t, hfat⟩, _⟩, hineq⟩
    have hidx : p1.revPosIdx b k_lo k d
        = revPos3Idx p1.y1_ownR p1.y2_ownR
            (d.jitter j m.sender (pl.gridTime b (k_lo + (k.1 : ℤ)) d)) := by
      unfold Piece1Spec.revPosIdx redrawnM Draw.jitter redrawn
      rw [valueAfter_eq (hsh.jitterCount_right j m.sender _)]
    rw [hidx]
    exact sendRule_sentIn_of_firstAt _ hfat hineq
  -- Bound each of the 3 indicator families as a sum over `k : Fin M_d`.
  have hdrop_tot : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        if P_drop (-(p1.K_start : ℤ) + (n : ℤ)) then (p.arqBatchCap : ℝ) else 0)
      + (p.arqBatchCap : ℝ) * (((Finset.range pl.K_L).filter fun r : ℕ => P_drop (r : ℤ)).card : ℝ)
      ≤ ∑ k : Fin M_d, if P_drop (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0 := by
    have h1 : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
          if P_drop (-(p1.K_start : ℤ) + (n : ℤ)) then (p.arqBatchCap : ℝ) else 0)
        = ∑ k ∈ (Finset.univ : Finset (Fin M_d)).filter
            (fun k => k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(m_hi : ℤ) - 2) (-2)),
            if P_drop (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0 := by
      by_cases hm0 : m_hi = 0
      · rw [hm0]; simp
      have hkl := hk_le_pre hm0; have hKe := p1.K_eff_add_two
      refine Finset.sum_bij (fun n hn => ⟨(-(p1.K_start : ℤ) + (n : ℤ) - k_lo).toNat, by
          have := Finset.mem_Ico.1 hn; omega⟩)
        (fun n hn => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          dsimp only; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        (fun n₁ hn₁ n₂ hn₂ h => by
          have := (Finset.mem_Ico.1 hn₁).1; have := (Finset.mem_Ico.1 hn₂).1
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).2
          exact ⟨(k_lo + (k.1 : ℤ) + (p1.K_start : ℤ)).toNat,
            Finset.mem_Ico.2 ⟨by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩)
        (fun n hn => by
          have := (Finset.mem_Ico.1 hn).1
          have heq : k_lo + ((-(p1.K_start : ℤ) + (n : ℤ) - k_lo).toNat : ℤ)
              = -(p1.K_start : ℤ) + (n : ℤ) := by omega
          dsimp only; rw [heq])
    have h2 : (p.arqBatchCap : ℝ)
          * (((Finset.range pl.K_L).filter fun r : ℕ => P_drop (r : ℤ)).card : ℝ)
        = ∑ k ∈ (Finset.univ : Finset (Fin M_d)).filter (fun k => 0 ≤ k_lo + (k.1 : ℤ)),
            if P_drop (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_d : ((Finset.range pl.K_L).filter fun r : ℕ => P_drop (r : ℤ)).card
          = (((Finset.univ : Finset (Fin M_d)).filter fun k => 0 ≤ k_lo + (k.1 : ℤ)).filter
              fun k => P_drop (k_lo + (k.1 : ℤ))).card :=
        Finset.card_bij (fun r hr => ⟨((r : ℤ) - k_lo).toNat, by
            have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega⟩)
          (fun r hr => by
            have hrr := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
            have hp := (Finset.mem_filter.1 hr).2
            have heq : k_lo + (((r : ℤ) - k_lo).toNat : ℤ) = (r : ℤ) := by omega
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only; omega
            · dsimp only; rwa [heq])
          (fun r₁ hr₁ r₂ hr₂ h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (fun k hk => by
            obtain ⟨hk1, hp⟩ := Finset.mem_filter.1 hk
            have h0 := (Finset.mem_filter.1 hk1).2
            exact ⟨(k_lo + (k.1 : ℤ)).toNat, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
              by rwa [Int.toNat_of_nonneg h0]⟩, Fin.ext (by dsimp only; omega)⟩)
      exact_mod_cast hcard_d
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin M_d)).filter fun k =>
          k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(m_hi : ℤ) - 2) (-2))
        ((Finset.univ : Finset (Fin M_d)).filter fun k => 0 ≤ k_lo + (k.1 : ℤ)) :=
      Finset.disjoint_left.2 fun k h1 h2 => by
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h1).2).2
        have := (Finset.mem_filter.1 h2).2; omega
    rw [h1, h2, ← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun k => by split_ifs <;> linarith
  have hdiff_tot : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        if P_diff (-(p1.K_start : ℤ) + (n : ℤ) - 1) then (p.arqBatchCap : ℝ) else 0)
      + (p.arqBatchCap : ℝ)
          * (((Finset.range pl.K_L).filter fun r : ℕ => P_diff ((r : ℤ) - 1)).card : ℝ)
      ≤ ∑ k : Fin M_d, if P_diff (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0 := by
    have h1 : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
          if P_diff (-(p1.K_start : ℤ) + (n : ℤ) - 1) then (p.arqBatchCap : ℝ) else 0)
        = ∑ k ∈ (Finset.univ : Finset (Fin M_d)).filter
            (fun k => k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(m_hi : ℤ) - 3) (-3)),
            if P_diff (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0 := by
      by_cases hm0 : m_hi = 0
      · rw [hm0]; simp
      have hkl := hk_le_pre hm0; have hKe := p1.K_eff_add_two
      refine Finset.sum_bij (fun n hn => ⟨(-(p1.K_start : ℤ) + (n : ℤ) - 1 - k_lo).toNat, by
          have := Finset.mem_Ico.1 hn; omega⟩)
        (fun n hn => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          dsimp only; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        (fun n₁ hn₁ n₂ hn₂ h => by
          have := (Finset.mem_Ico.1 hn₁).1; have := (Finset.mem_Ico.1 hn₂).1
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).2
          exact ⟨(k_lo + (k.1 : ℤ) + 1 + (p1.K_start : ℤ)).toNat,
            Finset.mem_Ico.2 ⟨by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩)
        (fun n hn => by
          have := (Finset.mem_Ico.1 hn).1
          have heq : k_lo + ((-(p1.K_start : ℤ) + (n : ℤ) - 1 - k_lo).toNat : ℤ)
              = -(p1.K_start : ℤ) + (n : ℤ) - 1 := by omega
          dsimp only; rw [heq])
    have h2 : (p.arqBatchCap : ℝ)
          * (((Finset.range pl.K_L).filter fun r : ℕ => P_diff ((r : ℤ) - 1)).card : ℝ)
        = ∑ k ∈ (Finset.univ : Finset (Fin M_d)).filter
            (fun k => -1 ≤ k_lo + (k.1 : ℤ) ∧ k_lo + (k.1 : ℤ) < (pl.K_L : ℤ) - 1),
            if P_diff (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_df : ((Finset.range pl.K_L).filter fun r : ℕ => P_diff ((r : ℤ) - 1)).card
          = (((Finset.univ : Finset (Fin M_d)).filter fun k =>
              -1 ≤ k_lo + (k.1 : ℤ) ∧ k_lo + (k.1 : ℤ) < (pl.K_L : ℤ) - 1).filter
              fun k => P_diff (k_lo + (k.1 : ℤ))).card :=
        Finset.card_bij (fun r hr => ⟨((r : ℤ) - 1 - k_lo).toNat, by
            have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega⟩)
          (fun r hr => by
            have hrr := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
            have hp := (Finset.mem_filter.1 hr).2
            have heq : k_lo + (((r : ℤ) - 1 - k_lo).toNat : ℤ) = (r : ℤ) - 1 := by omega
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only; omega
            · dsimp only; rwa [heq])
          (fun r₁ hr₁ r₂ hr₂ h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (fun k hk => by
            obtain ⟨hk1, hp⟩ := Finset.mem_filter.1 hk
            obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hk1).2
            exact ⟨(k_lo + (k.1 : ℤ) + 1).toNat, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
              by have heq : ((k_lo + (k.1 : ℤ) + 1).toNat : ℤ) - 1 = k_lo + (k.1 : ℤ) := by omega
                 rwa [heq]⟩, Fin.ext (by dsimp only; omega)⟩)
      exact_mod_cast hcard_df
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin M_d)).filter fun k =>
          k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(m_hi : ℤ) - 3) (-3))
        ((Finset.univ : Finset (Fin M_d)).filter fun k =>
          -1 ≤ k_lo + (k.1 : ℤ) ∧ k_lo + (k.1 : ℤ) < (pl.K_L : ℤ) - 1) :=
      Finset.disjoint_left.2 fun k h1 h2 => by
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h1).2).2
        have := (Finset.mem_filter.1 h2).2.1; omega
    rw [h1, h2, ← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun k => by split_ifs <;> linarith
  have hpos_tot : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        if ∃ k' ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
              (-(p1.K_start : ℤ) + (n : ℤ) + 1), P_pos k'
        then (p.arqBatchCap : ℝ) else 0)
      + (2 * p.arqBatchCap : ℝ)
          * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter P_pos).card : ℝ)
      ≤ ∑ k : Fin M_d,
          if P_pos (k_lo + (k.1 : ℤ))
          then (if m_hi = 0 then (2 * p.arqBatchCap : ℝ) else (4 * p.arqBatchCap : ℝ))
          else 0 := by
    have hpost_pos : (2 * p.arqBatchCap : ℝ)
          * (((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter P_pos).card : ℝ)
        = ∑ k : Fin M_d, if -3 ≤ k_lo + (k.1 : ℤ) ∧ P_pos (k_lo + (k.1 : ℤ))
            then (2 * p.arqBatchCap : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_p : ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter P_pos).card
          = ((Finset.univ : Finset (Fin M_d)).filter fun k =>
              -3 ≤ k_lo + (k.1 : ℤ) ∧ P_pos (k_lo + (k.1 : ℤ))).card :=
        Finset.card_bij (fun z hz => ⟨(z - k_lo).toNat, by
            have := Finset.mem_Ico.1 (Finset.mem_filter.1 hz).1; omega⟩)
          (fun z hz => by
            obtain ⟨hzI, hp⟩ := Finset.mem_filter.1 hz
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hzI
            have heq : k_lo + ((z - k_lo).toNat : ℤ) = z := by omega
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; rw [heq]; exact ⟨h1, hp⟩⟩)
          (fun z₁ hz₁ z₂ hz₂ h => by
            have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hz₁).1).1
            have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hz₂).1).1
            have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (fun k hk => by
            obtain ⟨h1, hp⟩ := (Finset.mem_filter.1 hk).2
            exact ⟨k_lo + (k.1 : ℤ), Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, by omega⟩, hp⟩,
              Fin.ext (by dsimp only; omega)⟩)
      exact_mod_cast hcard_p
    by_cases hm0 : m_hi = 0
    · rw [hm0, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_add, hpost_pos]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ite_eq_left rfl]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · linarith
      · exact le_rfl
    · have hkl := hk_le_pre hm0; have hKe := p1.K_eff_add_two
      have hpre_pos : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
            if ∃ k' ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
                  (-(p1.K_start : ℤ) + (n : ℤ) + 1), P_pos k'
            then (p.arqBatchCap : ℝ) else 0)
          ≤ ∑ k : Fin M_d,
              if P_pos (k_lo + (k.1 : ℤ)) then
                (if k_lo + (k.1 : ℤ) < -3 then (4 * p.arqBatchCap : ℝ)
                 else if k_lo + (k.1 : ℤ) = -3 then (p.arqBatchCap : ℝ) else 0)
              else 0 := by
        have hpt : ∀ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
            (if ∃ k' ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
                  (-(p1.K_start : ℤ) + (n : ℤ) + 1), P_pos k'
              then (p.arqBatchCap : ℝ) else 0)
            ≤ ∑ k : Fin M_d,
                if k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
                      (-(p1.K_start : ℤ) + (n : ℤ) + 1) ∧ P_pos (k_lo + (k.1 : ℤ))
                then (p.arqBatchCap : ℝ) else 0 := by
          intro n hn
          by_cases hex : ∃ k' ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
              (-(p1.K_start : ℤ) + (n : ℤ) + 1), P_pos k'
          · rw [ite_eq_left hex]
            obtain ⟨k', hk', hp'⟩ := hex
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
            obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hk'
            let kf : Fin M_d := ⟨(k' - k_lo).toNat, by omega⟩
            have hkf : k_lo + (kf.1 : ℤ) = k' := by dsimp only [kf]; omega
            have hsingle := Finset.single_le_sum (f := fun k : Fin M_d =>
                if k_lo + (k.1 : ℤ) ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
                      (-(p1.K_start : ℤ) + (n : ℤ) + 1) ∧ P_pos (k_lo + (k.1 : ℤ))
                then (p.arqBatchCap : ℝ) else 0)
              (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ kf)
            rwa [hkf, ite_eq_left ⟨hk', hp'⟩] at hsingle
          · rw [ite_eq_right hex]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hp : P_pos (k_lo + (k.1 : ℤ))
        · rw [ite_eq_left hp]
          set z : ℤ := k_lo + (k.1 : ℤ)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          let F_k := (Finset.Ico (p1.K_eff - m_hi) p1.K_eff).filter fun (n : ℕ) =>
            z ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3) (-(p1.K_start : ℤ) + (n : ℤ) + 1)
              ∧ P_pos z
          change (F_k.card : ℝ) * (p.arqBatchCap : ℝ) ≤ _
          by_cases hlt3 : z < -3
          · rw [ite_eq_left hlt3]
            have hsub : F_k ⊆ Finset.Ico (z + (p1.K_start : ℤ)).toNat
                ((z + (p1.K_start : ℤ)).toNat + 4) := fun n hn => by
              obtain ⟨hnI, hzI, -⟩ := Finset.mem_filter.1 hn
              obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hzI
              have := (Finset.mem_Ico.1 hnI).1
              exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
            have hc4 : F_k.card ≤ 4 :=
              (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            have hc4r : (F_k.card : ℝ) ≤ 4 := by exact_mod_cast hc4
            nlinarith
          · rw [ite_eq_right hlt3]
            by_cases heq3 : z = -3
            · rw [ite_eq_left heq3]
              have hsub : F_k ⊆ {p1.K_eff - 1} := fun n hn => by
                obtain ⟨hnI, hzI, -⟩ := Finset.mem_filter.1 hn
                obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hnI
                obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hzI
                exact Finset.mem_singleton.2 (by omega)
              have hc1 : F_k.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
              have hc1r : (F_k.card : ℝ) ≤ 1 := by exact_mod_cast hc1
              nlinarith
            · rw [ite_eq_right heq3]
              have hemp : F_k = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun n hn => by
                obtain ⟨hnI, hzI, -⟩ := Finset.mem_filter.1 hn
                obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hnI
                obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hzI
                omega
              rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
        · rw [ite_eq_right hp]
          exact Finset.sum_nonpos fun n _ => by rw [ite_eq_right (fun h => hp h.2)]
      rw [hpost_pos]
      refine (add_le_add hpre_pos le_rfl).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ite_eq_right hm0]
      by_cases hp : P_pos (k_lo + (k.1 : ℤ))
      · rw [ite_eq_left hp, ite_eq_left hp]
        by_cases hlt3 : k_lo + (k.1 : ℤ) < -3
        · rw [ite_eq_left hlt3, ite_eq_right (by omega)]; linarith
        · rw [ite_eq_right hlt3,
            ite_eq_left (show -3 ≤ k_lo + (k.1 : ℤ) ∧ P_pos (k_lo + (k.1 : ℤ)) from ⟨by omega, hp⟩)]
          split_ifs <;> linarith
      · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right (fun h => hp h.2), add_zero]
  -- Pointwise 3-tier combination on every `k : Fin M_d`!
  have hcomb : ∀ k : Fin M_d,
      (if P_drop (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0)
        + (if P_diff (k_lo + (k.1 : ℤ)) then (p.arqBatchCap : ℝ) else 0)
        + (if P_pos (k_lo + (k.1 : ℤ))
            then (if m_hi = 0 then (2 * p.arqBatchCap : ℝ) else (4 * p.arqBatchCap : ℝ))
            else 0)
      ≤ if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
            {u : ℝ × Bool | p1.revPosThr (p1.revPosIdx b k_lo k d) ≤ u.1}
        then a₃
        else if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ {u : ℝ × Bool | u.2 = true}
        then (2 * p.arqBatchCap : ℝ)
        else if d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
            {u : ℝ × Bool | max 0 (p1.revDiffThr b k_lo k d) ≤ u.1}
        then (p.arqBatchCap : ℝ) else 0 := by
    intro k
    by_cases h3 : d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
        {u : ℝ × Bool | p1.revPosThr (p1.revPosIdx b k_lo k d) ≤ u.1}
    · rw [ite_eq_left h3]; dsimp only [a₃]; split_ifs <;> linarith
    · rw [ite_eq_right h3]
      have hnp : ¬ P_pos (k_lo + (k.1 : ℤ)) := fun hp => h3 (himp_pos k hp)
      rw [ite_eq_right hnp, add_zero]
      by_cases h2 : d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ {u : ℝ × Bool | u.2 = true}
      · rw [ite_eq_left h2]; split_ifs <;> linarith
      · rw [ite_eq_right h2]
        have hnd : ¬ P_drop (k_lo + (k.1 : ℤ)) := fun hd' => h2 (himp_drop k hd')
        rw [ite_eq_right hnd, zero_add]
        by_cases h1 : d ∈ (p1.zMsg la b k_lo M_d k).sentIn Set.univ
            {u : ℝ × Bool | max 0 (p1.revDiffThr b k_lo k d) ≤ u.1}
        · rw [ite_eq_left h1]; split_ifs <;> linarith
        · rw [ite_eq_right h1]
          have hnf : ¬ P_diff (k_lo + (k.1 : ℤ)) := fun hf => h1 (himp_diff k hf)
          rw [ite_eq_right hnf]
  have hsum_comb := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin M_d))) => hcomb k
  simp only [Finset.sum_add_distrib] at hsum_comb
  have hpre_split : (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
        let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
        (if EvRevDrop pl la b k d then (p.arqBatchCap : ℝ) else 0)
          + (if EvRevDiff pl la b (k - 1) d
                ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                    ≤ revDiffAB pl b k d + d.pktJitter j m.sender (fbNum pl la b (k - 1) d)
              then (p.arqBatchCap : ℝ) else 0)
          + (if ∃ k' ∈ Finset.Ico (k - 3) (k + 1), EvRevPos cp la b k' d
                ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                      (d.jitter j m.sender (pl.gridTime b k' d)))
                    ≤ d.pktJitter j m.sender (fbNum pl la b k' d)
              then (p.arqBatchCap : ℝ) else 0))
      = (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
            if P_drop (-(p1.K_start : ℤ) + (n : ℤ)) then (p.arqBatchCap : ℝ) else 0)
        + (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
            if P_diff (-(p1.K_start : ℤ) + (n : ℤ) - 1) then (p.arqBatchCap : ℝ) else 0)
        + (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
            if ∃ k' ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
                  (-(p1.K_start : ℤ) + (n : ℤ) + 1), P_pos k'
            then (p.arqBatchCap : ℝ) else 0) := by
    simp only [Finset.sum_add_distrib, P_drop, P_diff, P_pos, sub_add_cancel]
  have hdiff_post_eq : ((Finset.range pl.K_L).filter fun r : ℕ =>
        EvRevDiff pl la b ((r : ℤ) - 1) d
          ∧ pl.tickLo - t34 m p - p1.d_rx_diff
              ≤ revDiffAB pl b (r : ℤ) d
                + d.pktJitter j m.sender (fbNum pl la b ((r : ℤ) - 1) d))
      = (Finset.range pl.K_L).filter fun r : ℕ => P_diff ((r : ℤ) - 1) := by
    ext r; simp only [Finset.mem_filter, P_diff, sub_add_cancel]
  rw [hpre_split, hdiff_post_eq]
  linarith only [hdrop_tot, hdiff_tot, hpos_tot, hsum_comb]

open Classical in
/-- **Master `Q_ch` window bound (`p1_chWindow_le_chSum`):**
for any unrolled `Q_ch` window `w_ch : ChWin nBlk_ch` (`m_hi ≤ K_eff`), the pre-`0` `Q_ch`
window sum plus `p1PostChTerm` is bounded pointwise by `p1.chSum`. -/
theorem p1_chWindow_le_chSum [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f)
    {nBlk_ch : ℕ} {blkHi_ch : Fin nBlk_ch → ℕ} (w_ch : ChWin nBlk_ch)
    (hm_le : chWinHi p1.K_eff blkHi_ch w_ch ≤ p1.K_eff) :
    let m_hi := chWinHi p1.K_eff blkHi_ch w_ch
    let nPreQ := if m_hi = 0 then 0 else qPreSlackCount pl (m_hi + 2)
    let k_lo := chWinFbLo p1.K_eff blkHi_ch w_ch
    let M_d := chWinFbCount p1.K_eff pl.K_L blkHi_ch w_ch
    let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
    (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      ((if p1CleanCh p1 la b n d then (0 : ℝ) else (p.arqBatchCap : ℝ)) + p1XCh p1 w la b n d))
      + p1PostChTerm p1 la b d
      ≤ p1.chSum la b m_hi nPreQ k_lo M_d a₃ d := by
  intro m_hi nPreQ k_lo M_d a₃
  have hB_nn : (0 : ℝ) ≤ (p.arqBatchCap : ℝ) := Nat.cast_nonneg _
  have hclean_pt : ∀ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
      (if p1CleanCh p1 la b n d then (0 : ℝ) else (p.arqBatchCap : ℝ))
      ≤ (if h : n < p1.K_start then
            if d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, h⟩)).sentIn Set.univ
                (p1.xSet nPreQ (.inl ⟨n, h⟩))
            then (p.arqBatchCap : ℝ) else 0
          else 0)
        + (let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
          (if EvRevDrop pl la b k d then (p.arqBatchCap : ℝ) else 0)
          + (if EvRevDiff pl la b (k - 1) d
                ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                    ≤ revDiffAB pl b k d + d.pktJitter j m.sender (fbNum pl la b (k - 1) d)
              then (p.arqBatchCap : ℝ) else 0)
          + (if ∃ k' ∈ Finset.Ico (k - 3) (k + 1), EvRevPos cp la b k' d
                ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                      (d.jitter j m.sender (pl.gridTime b k' d)))
                    ≤ d.pktJitter j m.sender (fbNum pl la b k' d)
              then (p.arqBatchCap : ℝ) else 0)) := by
    intro n hn
    have hn_lt : n < p1.K_start := by
      have := (Finset.mem_Ico.1 hn).2; have := p1.K_eff_add_two; omega
    rw [dite_eq_left hn_lt]; dsimp only
    by_cases hcl : p1CleanCh p1 la b n d
    · rw [ite_eq_left hcl]
      exact add_nonneg (by split_ifs <;> linarith)
        (add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
          (by split_ifs <;> linarith))
    · rw [ite_eq_right hcl]
      by_cases h1 : d ∈ (p1.xMsg la b nPreQ (.inl ⟨n, hn_lt⟩)).sentIn Set.univ
          (p1.xSet nPreQ (.inl ⟨n, hn_lt⟩))
      · rw [ite_eq_left h1]
        exact le_add_of_nonneg_right
          (add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
            (by split_ifs <;> linarith))
      · rw [ite_eq_right h1, zero_add]
        by_cases h2 : EvRevDrop pl la b (-(p1.K_start : ℤ) + (n : ℤ)) d
        · rw [ite_eq_left h2]
          exact le_add_of_nonneg_right (by split_ifs <;> linarith) |> fun h =>
            (le_add_of_nonneg_right (by split_ifs <;> linarith)).trans h
        · rw [ite_eq_right h2, zero_add]
          by_cases h3 : EvRevDiff pl la b (-(p1.K_start : ℤ) + (n : ℤ) - 1) d
              ∧ pl.tickLo - t34 m p - p1.d_rx_diff
                  ≤ revDiffAB pl b (-(p1.K_start : ℤ) + (n : ℤ)) d
                    + d.pktJitter j m.sender (fbNum pl la b (-(p1.K_start : ℤ) + (n : ℤ) - 1) d)
          · rw [ite_eq_left h3]
            exact le_add_of_nonneg_right (by split_ifs <;> linarith)
          · rw [ite_eq_right h3, zero_add]
            by_cases h4 : ∃ k' ∈ Finset.Ico (-(p1.K_start : ℤ) + (n : ℤ) - 3)
                  (-(p1.K_start : ℤ) + (n : ℤ) + 1), EvRevPos cp la b k' d
                ∧ p1.revPosThr (revPos3Idx p1.y1_ownR p1.y2_ownR
                      (d.jitter j m.sender (pl.gridTime b k' d)))
                    ≤ d.pktJitter j m.sender (fbNum pl la b k' d)
            · rw [ite_eq_left h4]
            · exfalso; apply hcl
              refine ⟨fun _ => h1, h2, h3, fun k' hk' hp' => h4 ⟨k', hk', hp'⟩⟩
  have hH := p1_chWin_handover_le p1 su (w := w) (la := la) (b := b) (nPreQ := nPreQ) hd hsh hm_le
  have hO := p1_chWin_older_le p1 su (la := la) (b := b) (m_hi := m_hi) hd
  have hR := p1_chWin_retxB_le p1 (la := la) (b := b) (m_hi := m_hi) (nPreQ := nPreQ) (d := d)
  have hZ := p1_chWin_rev_le p1 (la := la) (b := b) hd hsh w_ch hm_le
  have hX_split : ∑ u : P1XIdx p1 nPreQ,
        (if d ∈ (p1.xMsg la b nPreQ u).sentIn Set.univ (p1.xSet nPreQ u)
         then p1.xWt m_hi nPreQ u else 0)
      = (∑ k : Fin p1.K_start,
            if d ∈ (p1.xMsg la b nPreQ (.inl k)).sentIn Set.univ (p1.xSet nPreQ (.inl k))
            then p1.xWt m_hi nPreQ (.inl k) else 0)
        + (∑ p' : Fin (p1.K_start + p1.M_trig + 1) × Fin 5,
            if d ∈ (p1.xMsg la b nPreQ (.inr (.inl p'))).sentIn Set.univ
                (p1.xSet nPreQ (.inr (.inl p')))
            then p1.xWt m_hi nPreQ (.inr (.inl p')) else 0)
        + (∑ ql : Fin (nPreQ + qPostCount pl) × Fin p.arqBatchCap,
            if d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inl ql)))).sentIn Set.univ
                (p1.xSet nPreQ (.inr (.inr (.inl ql))))
            then p1.xWt m_hi nPreQ (.inr (.inr (.inl ql))) else 0)
        + ∑ c : Fin (N_cd pl),
            if d ∈ (p1.xMsg la b nPreQ (.inr (.inr (.inr c)))).sentIn Set.univ
                (p1.xSet nPreQ (.inr (.inr (.inr c))))
            then p1.xWt m_hi nPreQ (.inr (.inr (.inr c))) else 0 := by
    simp only [Fintype.sum_sum_type]; ring
  have hsum_cl := Finset.sum_le_sum hclean_pt
  have hsum_xch : ∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff, p1XCh p1 w la b n d
      = (∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
          (((QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
                (-(p1.K_start : ℤ) + (n : ℤ) + 1)
              \ QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d
                (-(p1.K_start : ℤ) + (n : ℤ))).filter fun s =>
              p1.q_skip ≤ pl.slotOf s d
                ∧ (d.dropped m.sender j (handoverNumber f p la j s d) = true
                    ∨ p1.d_pkt_U ≤ d.pktJitter m.sender j (handoverNumber f p la j s d))
                ∧ ∃ t, d ∈ (handoverRule f p j s).firstAt
                    (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t).card : ℝ))
        + ∑ n ∈ Finset.Ico (p1.K_eff - m_hi) p1.K_eff,
            let k : ℤ := -(p1.K_start : ℤ) + (n : ℤ)
            ((∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
                (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
                  ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
                ((Finset.range p.arqBatchCap).filter fun l =>
                  olderSent pl la b q l d
                    ∧ (d.dropped m.sender j (olderNum pl la b q l d) = true
                        ∨ p1.d_pkt_pipe
                            ≤ d.pktJitter m.sender j (olderNum pl la b q l d))).card : ℕ) : ℝ) := by
    unfold p1XCh; rw [Finset.sum_add_distrib]
  unfold Piece1Spec.chSum p1PostChTerm
  rw [Finset.sum_add_distrib, hsum_xch, hX_split]
  rw [Finset.sum_add_distrib] at hsum_cl hH
  dsimp only [m_hi, nPreQ, k_lo, M_d, a₃] at hH hO hR hZ hsum_cl ⊢
  linarith only [hsum_cl, hH, hO, hR, hZ]

end ChWindowBound

/-! ## Section 2 — Master Deterministic Inequality (`piece1_det_split`) -/

section MasterDetSplit

variable {H : Type} {R : ℕ} [DecidableEq H]

open Classical in
/-- **Master Piece-1 deterministic inequality (`piece1_det_split`):**
under `¬ blockHeldAt b`, `GoodPiece0Jit`, `GoodPiece1Calm`, `GoodRedBSlack`, `Piece1Tame`, and
`hp1 = 0` on `[u_0 - pl.Δ, u_0]`, there exists a `Q_ch` window `w_ch : ChWin nBlk_ch` such that
`B * K_L + chWinDrift w_ch - detConst ≤ ∑ epCoordZ + ∑ jitSubZ + chSum w_ch`. -/
theorem piece1_det_split [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (ht : Piece1Tame p1 d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hkept_b : w.source.brings b ≠ [])
    (hgood0 : GoodPiece0Jit ps w la b d)
    (hcalm1 : GoodPiece1Calm sp ps la b p1.K_qloss p1.M_trig d)
    (hgood_red : GoodRedBSlack cp b d)
    (hhp1_0 : ∀ t, pl.gridTime b 0 d - pl.Δ ≤ t → t ≤ pl.gridTime b 0 d →
      backlogM (d.hostPaused j) t = 0)
    {nBlk_ch : ℕ} {blkLo_ch blkHi_ch : Fin nBlk_ch → ℕ}
    (hblk_hi : ∀ i, blkHi_ch i ≤ p1.K_eff)
    (hblk_cov : ∀ m', 1 ≤ m' → m' ≤ p1.K_eff →
      ∃ i : Fin nBlk_ch, blkLo_ch i ≤ m' ∧ m' ≤ blkHi_ch i) :
    ∃ w_ch : ChWin nBlk_ch,
      let m_hi := chWinHi p1.K_eff blkHi_ch w_ch
      let nPreQ := if m_hi = 0 then 0 else qPreSlackCount pl (m_hi + 2)
      let k_lo := chWinFbLo p1.K_eff blkHi_ch w_ch
      let M_d := chWinFbCount p1.K_eff pl.K_L blkHi_ch w_ch
      let a₃ : ℝ := if m_hi = 0 then (4 * p.arqBatchCap : ℝ) else (6 * p.arqBatchCap : ℝ)
      (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
          + chWinDrift p1.K_eff p1.c_ch p1.A_ch blkLo_ch w_ch - p1.detConst
        ≤ (∑ i : Fin 9, p1.epCoordZ i b d)
          + (∑ q : Fin 10, p1.jitSubZ q b d)
          + p1.chSum la b m_hi nPreQ k_lo M_d a₃ d := by
  have hd := hR.regular; have hsh := hR.shaped
  -- 1. Post-`0` conservation + pre-`0` `QRem(-2)` decoupling.
  have hpost := p1_post_split p1 su hB hR ht hnot_held hkept_b hgood0 hcalm1 hgood_red
  have hpre := p1_pre_qRem_le p1 su hB hR ht hgood0 hcalm1
  -- 2. Split `QAlive(z0) = QRem(0) + QInFlight(0) + QDelay(0)` and bound each piece.
  have hqa := QAlive_card_eq_QLoss_add_QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d 0
  rw [add_zero] at hqa
  have hql := QLoss_card_eq_QRem_add_QInFlight pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d 0
  have hqif := QInFlight_card_le_batch pl su hR (W_cut := sp.W_cut) (W_rx := sp.W_rx)
    (W_own_lp := sp.W_own_lp) (b := b) (K_start := p1.K_qloss) p1.hD_rev_lt_t34 0
  have hqrem := qRem_zero_le_qRem_neg_two_add_five pl su.htick hR (W_cut := sp.W_cut)
    (W_rx := sp.W_rx) (W_own_lp := sp.W_own_lp) (b := b) (K_start := p1.K_qloss)
  have hrd_b0 : readyAtM f b d ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can := by
    have h := hgood0.2.1; rwa [Draw.captureAtM_eq hd] at h
  have hqdel := qDelay_z0_card_le_three_age sp cp su hB hR p1.hcms p1.hcch p1.hW_cut_z0
    p1.hτ_le_blk hrd_b0 hcalm1.1 hhp1_0
  have hcs_age : pureDelayAgeCard pl b d.channelStorm ((1 / 2 : ℝ) * f.roundTrip m.sender m.sender)
        (readyAtM f b d) d
      ≤ pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d := by
    by_cases hα : 0 < p1.α_cs
    · have hs1 : 1 ≤ 1 / p1.α_cs := (one_le_div hα).2 p1.α_cs_le_one
      have heq : p1.epPath 4 d = fun t => (1 / p1.α_cs) * d.channelStorm t := by
        unfold Piece1Spec.epPath; exact ite_eq_left hα
      rw [heq]
      exact pureDelayAgeCard_le_scale pl hsh.channelStorm_monotone hsh.channelStorm_right
        ht.tame_cs hs1 (ht.tame_cs_s hα) _ _ d
    · have h0 : p1.α_cs = 0 := le_antisymm (not_lt.1 hα) p1.hα_cs_nn
      have hflat : d.channelStorm = fun _ => 0 := funext (ht.flat_cs h0)
      have heq : p1.epPath 4 d = fun _ => 0 := by unfold Piece1Spec.epPath; exact ite_eq_right hα
      rw [hflat, heq]; rfl
  have hqa_r : ((QAlive pl w la b d (pl.z0 b d)).card : ℝ)
      ≤ ((QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-2)).card : ℝ)
        + (p.arqBatchCap : ℝ) + 5
        + pureDelayAgeCard pl b (p1.epPath 2 d) 0 (readyAtM f b d) d
        + pureDelayAgeCard pl b (p1.epPath 3 d) 0 (readyAtM f b d) d
        + pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d := by
    have hnat : (QAlive pl w la b d (pl.z0 b d)).card
        ≤ (QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d (-2)).card
          + p.arqBatchCap + 5
          + (QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b p1.K_qloss d 0).card := by omega
    have hr := Nat.cast_le (α := ℝ).2 hnat
    simp only [Nat.cast_add, Nat.cast_ofNat] at hr
    have hep2 : p1.epPath 2 d = d.linkPaused m.sender j := rfl
    have hep3 : p1.epPath 3 d = d.mediumStorm m.sender := rfl
    rw [hep2, hep3]
    linarith only [hr, hqdel, hcs_age]
  -- 3. Combine pre + D_age + post into `∑ epCoordZ` and `∑ jitSubZ`.
  have hep_sum : (∑ i : Fin 9,
        let cl := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d)
        realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) cl
          (fun n => if cl n then 0 else p1.epStepArr i) p1.K_start)
      + (pureDelayAgeCard pl b (p1.epPath 2 d) 0 (readyAtM f b d) d
        + pureDelayAgeCard pl b (p1.epPath 3 d) 0 (readyAtM f b d) d
        + pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d)
      + (∑ i : Fin 9,
        let cl := cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d)
        (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
          fun n => ¬ cl n).card : ℝ))
      = ∑ i : Fin 9, p1.epCoordZ i b d := by
    have hdage : pureDelayAgeCard pl b (p1.epPath 2 d) 0 (readyAtM f b d) d
          + pureDelayAgeCard pl b (p1.epPath 3 d) 0 (readyAtM f b d) d
          + pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d
        = ∑ i : Fin 9, match i with
            | ⟨2, _⟩ => pureDelayAgeCard pl b (p1.epPath 2 d) 0 (readyAtM f b d) d
            | ⟨3, _⟩ => pureDelayAgeCard pl b (p1.epPath 3 d) 0 (readyAtM f b d) d
            | ⟨4, _⟩ => pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d
            | _ => (0 : ℝ) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change _ = 0 + (0 + (pureDelayAgeCard pl b (p1.epPath 2 d) 0 (readyAtM f b d) d
        + (pureDelayAgeCard pl b (p1.epPath 3 d) 0 (readyAtM f b d) d
        + (pureDelayAgeCard pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d) d
        + (0 + (0 + (0 + (0 + 0))))))))
      ring
    rw [hdage, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Piece1Spec.epCoordZ; rfl
  have hjit_sum : (∑ q : Fin 10,
        let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
          (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
        let cl : ℕ → Prop := fun n => ¬ hit n
        let N_q := if q.1 ∈ ({7, 8, 9} : Finset ℕ) then p1.K_start - 3 else p1.K_start
        realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
          (fun n => if cl n then 0 else p1.jitStepArr q) N_q)
      + (∑ q : Fin 10,
        let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
          (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
        match q with
        | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => 0
        | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => p1.jitPostWt q
            * (((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter hit).card : ℝ)
        | ⟨6, _⟩ => p1.jitPostWt q
            * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter hit).card : ℝ)
        | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => p1.jitPostWt q
            * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter hit).card : ℝ))
      = ∑ q : Fin 10, p1.jitSubZ q b d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    fin_cases q <;> simp [Piece1Spec.jitSubZ]
  have hpre_post : (p.arqBatchCap : ℝ) * (pl.K_L : ℝ) - p1.detConst
      ≤ (∑ i : Fin 9, p1.epCoordZ i b d) + (∑ q : Fin 10, p1.jitSubZ q b d)
        + realLindley p1.A_ch p1.c_ch (p.arqBatchCap : ℝ)
            (fun n => p1CleanCh p1 la b n d) (fun n => p1XCh p1 w la b n d) p1.K_eff
        + p1PostChTerm p1 la b d := by
    unfold Piece1Spec.detConst
    dsimp only at hpost hpre hep_sum hjit_sum
    have hpost' : (p.arqBatchCap : ℝ) * (pl.K_L : ℝ)
        ≤ ((QAlive pl w la b d (pl.z0 b d)).card : ℝ)
          + (∑ i : Fin 9, (p.arqBatchCap : ℝ)
              * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter fun n =>
                  ¬ cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) n).card : ℝ))
          + (∑ q : Fin 10,
              let hit := redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
                (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
              match q with
              | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => 0
              | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => p1.jitPostWt q
                  * (((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter hit).card : ℝ)
              | ⟨6, _⟩ => p1.jitPostWt q
                  * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter hit).card : ℝ)
              | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => p1.jitPostWt q
                  * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter hit).card : ℝ))
          + p1PostChTerm p1 la b d := hpost
    linarith only [hpost', hpre, hqa_r, hep_sum, hjit_sum]
  -- 4. Unroll `Q_ch` via `realLindley_unroll` and apply `p1_chWindow_le_chSum`!
  have hXch_nn : ∀ n, 0 ≤ p1XCh p1 w la b n d := fun n => by
    unfold p1XCh; exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases realLindley_unroll p1.hA_ch_nn p1.hc_ch_nn p1.c_ch_le_B
      (fun n => p1CleanCh p1 la b n d) hXch_nn p1.K_eff with
    hQ0 | hfull | ⟨m', hm1, hm_le, hwin⟩
  · refine ⟨none, ?_⟩
    have hch := p1_chWindow_le_chSum p1 su (w := w) (la := la) (b := b) (blkHi_ch := blkHi_ch)
      hd hsh (none : ChWin nBlk_ch) (Nat.zero_le _)
    dsimp only [chWinHi, chWinDrift] at hch ⊢
    rw [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_add] at hch
    linarith only [hpre_post, hQ0, hch]
  · refine ⟨some none, ?_⟩
    have hch := p1_chWindow_le_chSum p1 su (w := w) (la := la) (b := b) (blkHi_ch := blkHi_ch)
      hd hsh (some none : ChWin nBlk_ch) le_rfl
    dsimp only [chWinHi, chWinDrift] at hch ⊢
    rw [Nat.sub_self, Nat.Ico_zero_eq_range] at hch
    dsimp only at hfull
    linarith only [hpre_post, hfull, hch]
  · obtain ⟨i_b, hlo_b, hhi_b⟩ := hblk_cov m' hm1 hm_le
    refine ⟨some (some i_b), ?_⟩
    have hch := p1_chWindow_le_chSum p1 su (w := w) (la := la) (b := b) hd hsh
      (some (some i_b) : ChWin nBlk_ch) (hblk_hi i_b)
    dsimp only [chWinHi, chWinDrift] at hch ⊢
    have hdrift : ((blkLo_ch i_b - 1 : ℕ) : ℝ) * p1.c_ch ≤ ((m' - 1 : ℕ) : ℝ) * p1.c_ch :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : blkLo_ch i_b - 1 ≤ m' - 1))
        p1.hc_ch_nn
    have hsub_Ico : Finset.Ico (p1.K_eff - m') p1.K_eff
        ⊆ Finset.Ico (p1.K_eff - blkHi_ch i_b) p1.K_eff :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    have hsum_mono : (∑ n ∈ Finset.Ico (p1.K_eff - m') p1.K_eff,
          ((if p1CleanCh p1 la b n d then (0 : ℝ) else (p.arqBatchCap : ℝ)) + p1XCh p1 w la b n d))
        ≤ ∑ n ∈ Finset.Ico (p1.K_eff - blkHi_ch i_b) p1.K_eff,
          ((if p1CleanCh p1 la b n d then (0 : ℝ) else (p.arqBatchCap : ℝ))
            + p1XCh p1 w la b n d) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun n _ _ =>
        add_nonneg (by split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]) (hXch_nn n)
    dsimp only at hwin
    linarith only [hpre_post, hwin, hdrift, hsum_mono, hch]

end MasterDetSplit

end Unisono.Solutions.Adaptive
