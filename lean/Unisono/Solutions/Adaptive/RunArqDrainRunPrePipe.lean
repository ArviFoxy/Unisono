/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPostCons

/-!
# Pipelined Pre-`0` `QInFlight`/`QRem` Step & Deterministic `q_skip` Channel

Eliminates the `T_pre` 4-way union-bound bottleneck at `tick = 50 ms, B = 9` without changing
`Algorithm.lean` or any upstream module:

* **Section 1 — Pipelined `QInFlight` / `QRem` & `qRem_one_step_pipe`:**
  defines `QInFlight k ⊆ QLoss k` (blocks emitted cleanly in `[u_{k-1}, u_{k-1} + D_rev]` arriving
  `< u_{k+1}`) and `QRem k := QLoss k \ QInFlight k`, proves `(QInFlight k).card ≤ p.arqBatchCap`,
  `QInFlight k` is disjoint from `QLoss (k + 1)` and on cooldown at `m_k`, and proves the 1-tick
  pipelined Lindley step `qRem_one_step_pipe` with unified forward jitter threshold `D_fwd_pipe`.
* **Section 2 — Deterministic `q_skip` Channel (`Q_low`):**
  partitions `QLoss (k + 1) \ QLoss k` by `slotOf s < q_skip` vs `q_skip ≤ slotOf s` and proves
  the deterministic bound `realLindley 0 q_skip B (fun _ => True) qLowArr K_eff ≤ q_skip * M`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Pipelined `QInFlight` / `QRem` & `qRem_one_step_pipe` -/

section PipePreStep

variable {H : Type} {R : ℕ} [DecidableEq H]

open Classical in
/-- Older pre-`0` loss blocks `s ∈ QLoss k` that were already emitted in a paced `.feedback` batch
during `[u_{k-1}, u_{k-1} + pl.D_rev]` and arrive cleanly strictly before `u_{k+1}`. -/
def QInFlight {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+) (W_cut W_rx W_own_lp : ℝ)
    (b K_start : ℕ) (d : Draw H R) (k : ℤ) : Finset ℕ :=
  let cfg := ToldConfig.ofTold m
  (QLoss pl w la W_cut W_rx W_own_lp b K_start d k).filter fun s =>
    ∃ n₁ ep miss stats cs br stp l msg,
      pl.gridTime b (k - 1) d ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n₁ ≤ pl.gridTime b (k - 1) d + pl.D_rev
      ∧ HandlesAt (adaptiveCodedSolution cfg p) w la n₁ cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
      ∧ arqPaced p (hostAt cfg p w la n₁ cfg.sender) j
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁)) = true
      ∧ s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n₁ cfg.sender)
          ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁),
            .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n₁ cfg.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n₁)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n₁ l)
      ∧ d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n₁)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n₁ l)
          < pl.gridTime b (k + 1) d

open Classical in
/-- Remaining un-emitted pre-`0` loss queue `QRem k := QLoss k \ QInFlight k`. -/
def QRem {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+) (W_cut W_rx W_own_lp : ℝ)
    (b K_start : ℕ) (d : Draw H R) (k : ℤ) : Finset ℕ :=
  QLoss pl w la W_cut W_rx W_own_lp b K_start d k
    \ QInFlight pl w la W_cut W_rx W_own_lp b K_start d k

open Classical in
theorem QLoss_card_eq_QRem_add_QInFlight {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+)
    (W_cut W_rx W_own_lp : ℝ) (b K_start : ℕ) (d : Draw H R) (k : ℤ) :
    (QLoss pl w la W_cut W_rx W_own_lp b K_start d k).card
      = (QRem pl w la W_cut W_rx W_own_lp b K_start d k).card
        + (QInFlight pl w la W_cut W_rx W_own_lp b K_start d k).card := by
  have hsub : QInFlight pl w la W_cut W_rx W_own_lp b K_start d k
      ⊆ QLoss pl w la W_cut W_rx W_own_lp b K_start d k := Finset.filter_subset _ _
  have := Finset.card_sdiff_add_card_eq_card hsub
  dsimp only [QRem]; omega

/-- Helper: `retx_clean_arrives_before` (same proof as in `RunArqDrainRunPiece1Pre`). -/
private theorem retx_clean_arrives_before_pipe [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {n l s : ℕ} {msg : Msg H R ℝ}
    (hget : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))))
    (hnlost : ¬ d.lost f m.sender j
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l))
    {t_dead : Time}
    (hobs_lt : d.observed f m.sender j
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l) < t_dead) :
    let cfg := ToldConfig.ofTold m
    ∃ n_a, (adaptiveCodedSolution cfg p).eventTime w la n_a < t_dead
      ∧ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
          ⊆ ((adaptiveCodedSolution cfg p).states w la (n_a + 1)).held j := by
  let cfg := ToldConfig.ofTold m
  have hdel : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
      (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j)
      = some (d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)) := by
    rw [hR.deliver]; unfold Draw.delivery
    have hnl' : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
        (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j) := hnlost
    simp only [hnl', ↓reduceIte]; rfl
  obtain ⟨msg_in, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
  have hneeds : (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))).needs (s % (p.fecK : ℕ))
      ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender :=
    symbol_needs_held cfg p w la hR.sender hR.first n (List.mem_of_getElem? hget)
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ)))
      (s % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))) (s % (p.fecK : ℕ)) := by
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
    p.fecK cfg.capBlock s n_a q_a msg_in (s % (p.fecK : ℕ)) he_a hq_a
    (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
  rw [hmsg_dest] at hsub
  exact ⟨n_a, by linarith, hsub⟩

/-- Every block in `QInFlight k` arrives strictly before `u_{k + 1}`, hence leaves `QLoss (k + 1)`.
-/
theorem QInFlight_not_mem_QLoss_succ [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {k : ℤ} {s : ℕ}
    (hs : s ∈ QInFlight pl w la W_cut W_rx W_own_lp b K_start d k) :
    s ∉ QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1) := by
  classical
  intro hs1
  obtain ⟨-, n₁, ep, miss, stats, cs, br, stp, l, msg, -, -, -, -, -, hget, -, hnlost, hobs⟩ :=
    Finset.mem_filter.1 hs
  obtain ⟨n_a, hna_lt, hsub⟩ := retx_clean_arrives_before_pipe hR hget hnlost hobs
  have hnh1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hs1).1).2.2.1
  exact hnh1 fun x hx => ⟨n_a, hna_lt, hsub hx⟩

/-- Every entry into `QRem (k + 1)` that was not in `QRem k` is an entry into `QLoss (k + 1)` that
was not in `QLoss k`. -/
theorem QRem_sdiff_subset_QLoss [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (k : ℤ) :
    QRem pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
        \ QRem pl w la W_cut W_rx W_own_lp b K_start d k
      ⊆ QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
        \ QLoss pl w la W_cut W_rx W_own_lp b K_start d k := by
  classical
  intro s hs
  obtain ⟨hs1, hns0⟩ := Finset.mem_sdiff.1 hs
  have hsL1 : s ∈ QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1) :=
    (Finset.mem_sdiff.1 hs1).1
  refine Finset.mem_sdiff.2 ⟨hsL1, fun hsL0 => ?_⟩
  have hnotF : s ∉ QInFlight pl w la W_cut W_rx W_own_lp b K_start d k :=
    fun hF => QInFlight_not_mem_QLoss_succ pl hR hF hsL1
  exact hns0 (Finset.mem_sdiff.2 ⟨hsL0, hnotF⟩)

/-- Every block in `QInFlight k` is deterministically on cooldown at any step `m_k` in
`[u_k, u_k + pl.D_rev]`, provided `exp(tol) * (tickHi + D_rev) ≤ retxCooldown`. -/
theorem QInFlight_onRetxCooldown {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hD_rev_lt_tickLo : pl.D_rev < pl.tickLo)
    (hcd_pipe : Real.exp m.clockTolerance * (pl.tickHi + pl.D_rev) ≤ p.retxCooldown)
    {k : ℤ} {m_k : ℕ}
    (hm_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)
    (hm_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + pl.D_rev)
    {s : ℕ} (hs : s ∈ QInFlight pl w la W_cut W_rx W_own_lp b K_start d k) :
    onRetxCooldown p.retxCooldown
      ((hostAt (ToldConfig.ofTold m) p w la m_k m.sender).lastRetx j)
      ((w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
      s = true := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  obtain ⟨-, n₁, ep, miss, stats, cs, br, stp, l, msg, hn1_lo, hn1_hi, hat₁, hpaced₁, hemit₁,
    -, -, -, -⟩ := Finset.mem_filter.1 hs
  have hstep := pl.gridTime_diff_bounds su.htick hd b (k₁ := k - 1) (k₂ := k) (by omega)
  have h1z : ((k - (k - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [h1z, one_mul] at hstep
  have ht_lt : (adaptiveCodedSolution cfg p).eventTime w la n₁
      < (adaptiveCodedSolution cfg p).eventTime w la m_k := by linarith
  have hn_lt : n₁ < m_k := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith
  have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht_lt.le).2
  rw [← hR.clock, ← hR.clock] at hclk
  have hdt_real : (adaptiveCodedSolution cfg p).eventTime w la m_k
      - (adaptiveCodedSolution cfg p).eventTime w la n₁ ≤ pl.tickHi + pl.D_rev := by linarith
  have hdt_read : (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k)
      - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁)
      ≤ p.retxCooldown :=
    hclk.trans ((mul_le_mul_of_nonneg_left hdt_real (Real.exp_pos _).le).trans hcd_pipe)
  exact onRetxCooldown_preserved_of_paced cfg p su.htick su.hpace_win w la j
    su.hmsg_retx su.hfr_retx su.hcap_big hn_lt hat₁ hpaced₁ hemit₁ hdt_read

/-- **Deterministic batch cap on `QInFlight k` (`QInFlight_card_le_batch`):**
since `pl.D_rev < exp(-tol) * (3 * tick / 4)`, at most one paced `.audioRetx` step can fire in
`[u_{k - 1}, u_{k - 1} + pl.D_rev]`, so `(QInFlight k).card ≤ p.arqBatchCap`. -/
theorem QInFlight_card_le_batch {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hD_rev_lt_t34 : pl.D_rev < Real.exp (-m.clockTolerance) * (3 * p.tick / 4)) (k : ℤ) :
    (QInFlight pl w la W_cut W_rx W_own_lp b K_start d k).card ≤ p.arqBatchCap := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  set QF := QInFlight pl w la W_cut W_rx W_own_lp b K_start d k
  by_cases hne : QF.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨-, n₀, ep₀, miss₀, stats₀, cs₀, br₀, stp₀, l₀, msg₀, hn0_lo, hn0_hi, hat₀, hpaced₀,
      -, hget₀, hlane₀, -, -⟩ := Finset.mem_filter.1 hs₀
    have huniq : ∀ s ∈ QF, ∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n₀ cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
        ∧ s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n₀ cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₀),
              .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
        := by
      intro s hs
      obtain ⟨-, n₁, ep₁, miss₁, stats₁, cs₁, br₁, stp₁, l₁, msg₁, hn1_lo, hn1_hi, hat₁, hpaced₁,
        hemit₁, hget₁, hlane₁, -, -⟩ := Finset.mem_filter.1 hs
      have hsame : n₁ = n₀ := by
        by_contra hne_n
        have hsep : ∀ {a b_s s_a s_b : ℕ} {msg_a msg_b : Msg H R ℝ}, a < b_s →
            (j, msg_a, codedSendOf p.fecK cfg.capBlock
                (some (s_a / (p.fecK : ℕ), s_a % (p.fecK : ℕ))))
              ∈ sendsAt (adaptiveCodedSolution cfg p) w la a cfg.sender →
            msg_a.lane = .audioRetx →
            (j, msg_b, codedSendOf p.fecK cfg.capBlock
                (some (s_b / (p.fecK : ℕ), s_b % (p.fecK : ℕ))))
              ∈ sendsAt (adaptiveCodedSolution cfg p) w la b_s cfg.sender →
            msg_b.lane = .audioRetx →
            Real.exp (-m.clockTolerance) * (3 * p.tick / 4)
              ≤ (adaptiveCodedSolution cfg p).eventTime w la b_s
                - (adaptiveCodedSolution cfg p).eventTime w la a := fun {a b_s _ _ _ _} hab
            hsa hla hsb hlb => by
          have hdt_r := retx_send_imp_paced_spacing cfg p su.htick su.hpace_win w la hR.sender
            hR.passes hab hsa hla hsb hlb
          change (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la a)
              + 3 * p.tick / 4
            ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la b_s) at hdt_r
          have hmono_t := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hab.le
          have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hmono_t).2
          rw [← hR.clock, ← hR.clock] at hclk
          have hmul := mul_le_mul_of_nonneg_left
            (show 3 * p.tick / 4 ≤ Real.exp m.clockTolerance
                * ((adaptiveCodedSolution cfg p).eventTime w la b_s
                    - (adaptiveCodedSolution cfg p).eventTime w la a) by
              linarith only [hdt_r, hclk])
            (Real.exp_pos (-m.clockTolerance)).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
          exact hmul
        rcases lt_or_gt_of_ne hne_n with hlt | hgt
        · have := hsep hlt (List.mem_of_getElem? hget₁) hlane₁ (List.mem_of_getElem? hget₀) hlane₀
          linarith
        · have := hsep hgt (List.mem_of_getElem? hget₀) hlane₀ (List.mem_of_getElem? hget₁) hlane₁
          linarith
      subst hsame
      exact ⟨ep₁, miss₁, stats₁, cs₁, br₁, stp₁, hat₁, hemit₁⟩
    set st₀ := hostAt cfg p w la n₀ cfg.sender
    set now₀ := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₀)
    set aud₀ := (handlerOutcome cfg p cfg.sender st₀
      ⟨now₀, .received j (.feedback ep₀ miss₀ stats₀) (br₀.sort (· ≤ ·)) stp₀⟩).audio
    have hsub : QF ⊆ (aud₀.map retxSeqOf).toFinset := by
      intro s hs
      obtain ⟨ep₁, miss₁, stats₁, cs₁, br₁, stp₁, hat₁, hemit₁⟩ := huniq s hs
      have hlist := List.append_cancel_left (hat₀.symm.trans hat₁)
      have hpair_eq := (List.cons.inj hlist).1
      cases hpair_eq
      exact List.mem_toFinset.2 hemit₁
    have haud_len : aud₀.length ≤ p.arqBatchCap := by
      have hspec := foldl_retransmissionStep_spec cfg p st₀ j now₀
        (retransmissionQueue st₀ j miss₀) ([], st₀.lastRetx j) (Nat.zero_le _)
        (fun _ h => absurd h List.not_mem_nil)
      set st_a := if st₀.ticking then st₀ else { st₀ with epochStart := now₀ }
      set st_b : HostState H R ℝ :=
        { st_a with held := addHeld p.cacheCap st_a.held (br₀.sort (· ≤ ·)) }
      have hp1 : arqPaced p st_b j now₀ = true := by
        dsimp only [st_b, st_a]; split_ifs <;> exact hpaced₀
      have hlr1 : st_b.lastRetx j = st₀.lastRetx j := by dsimp only [st_b, st_a]; split_ifs <;> rfl
      have hstep1 : retransmissionStep cfg p st_b j now₀ = retransmissionStep cfg p st₀ j now₀ := by
        dsimp only [st_b, st_a]; split_ifs <;> rfl
      have hq1 : retransmissionQueue st_b j miss₀ = retransmissionQueue st₀ j miss₀ := by
        dsimp only [st_b, st_a]; split_ifs <;> rfl
      have heq_a : aud₀ = ((retransmissionQueue st₀ j miss₀).foldl
          (retransmissionStep cfg p st₀ j now₀) ([], st₀.lastRetx j)).1 := by
        dsimp only [aud₀]; unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
        rw [receiveFeedback_audio, hp1, ite_eq_left rfl, hq1, hstep1, hlr1]
      rw [heq_a]; exact hspec.1
    calc QF.card ≤ (aud₀.map retxSeqOf).toFinset.card := Finset.card_le_card hsub
      _ ≤ (aud₀.map retxSeqOf).length := List.toFinset_card_le _
      _ = aud₀.length := List.length_map _
      _ ≤ p.arqBatchCap := haud_len
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

/-- Unified pipelined pre-`0` older-retransmission drop or forward jitter excess (`> D_fwd_pipe`).
-/
def EvWPipe {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (D_fwd_pipe : ℝ) (la : ℕ+) (b : ℕ) (q : ℤ) (l : ℕ)
    (d : Draw H R) : Prop :=
  let qnum := olderNum pl la b q l d
  olderSent pl la b q l d ∧
  (d.dropped m.sender j qnum = true
    ∨ ∃ t_tx t_own t_rx,
        tWLo pl b q d ≤ t_tx ∧ t_tx ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_own ∧ t_own ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_rx ∧ t_rx ≤ tWHi pl b q d + f.roundTrip m.sender j + D_fwd_pipe
        ∧ D_fwd_pipe < d.txJitter m.sender t_tx + d.jitter m.sender j t_own
            + d.rxJitter j t_rx + d.pktJitter m.sender j qnum)

open Classical in
/-- Helper: injects any set `U` of blocks `< b` with failing `.audioRetx` witnesses in
`[u_k - W_cd_pre, u_k + pl.D_rev]` into `(q, l)` with `EvWPipe pl D_fwd_pipe`. -/
private theorem pipe_wc_inject_card_le [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hD_rev_lt_tickLo : pl.D_rev < pl.tickLo) {D_fwd_pipe : ℝ} {k : ℤ} (hk_lt0 : k < 0)
    {U : Finset ℕ} (hU_lt : ∀ s ∈ U, s < b)
    (hfail_spec : ∀ s ∈ U, ∃ n l msg,
      pl.gridTime b k d - W_cd_pre m p
          ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
          ≤ pl.gridTime b k d + pl.D_rev
      ∧ (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.dropped m.sender j
            (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l) = true
          ∨ ∃ t_rx,
              (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n ≤ t_rx
              ∧ t_rx ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
                  + f.roundTrip m.sender j + D_fwd_pipe
              ∧ D_fwd_pipe
                  < d.txJitter m.sender
                      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
                    + d.jitter m.sender j
                      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
                    + d.rxJitter j t_rx
                    + d.pktJitter m.sender j
                        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
                          m.sender j n l))) :
    U.card ≤ ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter (fun q =>
        pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
      ((Finset.range p.arqBatchCap).filter fun l => EvWPipe pl D_fwd_pipe la b q l d).card := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  set uk := pl.gridTime b k d
  set δ : ℝ := 3 * p.tick / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [su.htick]
  let nOf : ℕ → ℕ := fun s => if h : s ∈ U then (hfail_spec s h).choose else 0
  let lOf : ℕ → ℕ := fun s => if h : s ∈ U then (hfail_spec s h).choose_spec.choose else 0
  let qOf : ℕ → ℤ := fun n =>
    ⌊((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        - d.readingAtM f m.sender (pl.gridTime b 0 d)) / δ⌋
  let φ : ℕ → ℤ × ℕ := fun s => (qOf (nOf s), lOf s)
  let Qset := (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter fun q =>
    uk - W_cd_pre m p - t34 m p ≤ tWHi pl b q d ∧ tWLo pl b q d ≤ uk + pl.D_rev
  have hslot_spec : ∀ s (hs : s ∈ U),
      let n := nOf s; let l := lOf s; let q := qOf n
      q ∈ Qset ∧ l < p.arqBatchCap
      ∧ d ∈ (retxOlderRule p cfg.capBlock m.sender j b (wStart pl b q)
          (wStop pl b q)).slotFirstAt l (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ EvWPipe pl D_fwd_pipe la b q l d := by
    intro s hs n l q
    have hn_eq : n = (hfail_spec s hs).choose := dite_eq_left hs
    have hl_eq : l = (hfail_spec s hs).choose_spec.choose := dite_eq_left hs
    obtain ⟨msg, hlo_n, hhi_n, hget, hlane, hbad⟩ := (hfail_spec s hs).choose_spec.choose_spec
    have hlo_n' : uk - W_cd_pre m p ≤ (adaptiveCodedSolution cfg p).eventTime w la n := by
      rw [hn_eq]; exact hlo_n
    have hhi_n' : (adaptiveCodedSolution cfg p).eventTime w la n ≤ uk + pl.D_rev := by
      rw [hn_eq]; exact hhi_n
    have hget' : (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]? =
        some (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))) := by
      rw [hn_eq, hl_eq]; exact hget
    have hbad' : d.dropped m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l) = true
        ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la n ≤ t_rx
            ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la n
                + f.roundTrip m.sender j + D_fwd_pipe
            ∧ D_fwd_pipe
                < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la n)
                + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
                + d.rxJitter j t_rx
                + d.pktJitter m.sender j
                    (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l) := by
      rw [hn_eq, hl_eq]; exact hbad
    clear hlo_n hhi_n hget hbad
    rename' hlo_n' => hlo_n, hhi_n' => hhi_n, hget' => hget, hbad' => hbad
    have hs_lt : s < b := hU_lt s hs
    set tn := (adaptiveCodedSolution cfg p).eventTime w la n
    set r_ref := d.readingAtM f m.sender (pl.gridTime b 0 d)
    set r_n := (w.clock m.sender).read tn
    have hr_ref_eq : r_ref = (w.clock m.sender).read (pl.gridTime b 0 d) := by
      dsimp only [r_ref]; rw [hR.clock, Draw.readingAtM_eq hd]
    have hq_lo : wStart pl b q d ≤ r_n := by
      unfold wStart
      have := (le_div_iff₀ hδ_pos).1 (Int.floor_le ((r_n - r_ref) / δ))
      dsimp only [r_ref, r_n, q, qOf, δ] at *; linarith
    have hq_hi : r_n < wStop pl b q d := by
      unfold wStop
      have := (div_lt_iff₀ hδ_pos).1 (Int.lt_floor_add_one ((r_n - r_ref) / δ))
      dsimp only [r_ref, r_n, q, qOf, δ] at *; push_cast; linarith
    have htn_lt_u0 : tn < pl.gridTime b 0 d := by
      have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := 0) hk_lt0.le).1
      have h1 : (1 : ℝ) ≤ ((0 - k : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ 0 - k)
      have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick
      dsimp only [uk] at hhi_n
      nlinarith only [hstep, h1, htk, hhi_n, hD_rev_lt_tickLo]
    have hq_lt0 : q < 0 := by
      have hlt_r : r_n - r_ref < 0 := by
        rw [hr_ref_eq]; exact sub_neg.2 ((w.clock m.sender).strictMono htn_lt_u0)
      exact Int.floor_lt.2 (by simpa using div_neg_of_neg_of_pos hlt_r hδ_pos)
    have hq_ge : -(qPreSlackCount pl (-k).toNat : ℤ) ≤ q := by
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn_lt_u0.le).2
      rw [← hR.clock, ← hR.clock] at hclk
      have hstep_hi := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := 0) hk_lt0.le).2
      have hsub_eq : ((0 - k : ℤ) : ℝ) = ((-k).toNat : ℝ) := by
        have : 0 - k = ((-k).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hsub_eq] at hstep_hi
      have hdt_le : pl.gridTime b 0 d - tn ≤ ((-k).toNat : ℝ) * pl.tickHi + W_cd_pre m p := by
        linarith
      have hdr_le : r_ref - r_n
          ≤ Real.exp m.clockTolerance * (((-k).toNat : ℝ) * pl.tickHi + W_cd_pre m p) := by
        rw [hr_ref_eq]
        exact hclk.trans (mul_le_mul_of_nonneg_left hdt_le (Real.exp_pos _).le)
      have hdiv := div_le_div_of_nonneg_right hdr_le hδ_pos.le
      have hceil := Nat.le_ceil
        (Real.exp m.clockTolerance * (((-k).toNat : ℝ) * pl.tickHi + W_cd_pre m p) / δ)
      have hfl := Int.lt_floor_add_one ((r_n - r_ref) / δ)
      have hneg_div : (r_ref - r_n) / δ = -((r_n - r_ref) / δ) := by ring
      have hge_r : -((qPreSlackCount pl (-k).toNat : ℤ) : ℝ) < (q : ℝ) + 1 := by
        unfold qPreSlackCount; dsimp only [q, qOf, δ] at *; push_cast; linarith [hneg_div]
      have : -(qPreSlackCount pl (-k).toNat : ℤ) < q + 1 := by exact_mod_cast hge_r
      omega
    have hwidth : wStop pl b q d - wStart pl b q d ≤ 3 * p.tick / 4 := by
      unfold wStop wStart; push_cast; linarith
    obtain ⟨hl_lt, hfat, hnum⟩ := retxOlderWindow_firstAt hR su.htick su.hpace_win
      (measurable_wStart pl b q) (measurable_wStop pl b q)
      (wStart_maskDraw pl b q) (wStop_maskDraw pl b q) hwidth hs_lt hget hlane hq_lo hq_hi
    have hsm_0 : StrictMono (d.reading f m.sender) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have htn_ge_lo : tWLo pl b q d ≤ tn := by
      unfold tWLo; rw [Draw.timeOfM_eq hd]; refine hsm_0.le_iff_le.1 ?_
      rw [hd.reading_timeOf, ← hR.clock]; exact hq_lo
    have htn_le_hi : tn ≤ tWHi pl b q d := by
      unfold tWHi; rw [Draw.timeOfM_eq hd]; refine hsm_0.le_iff_le.1 ?_
      rw [hd.reading_timeOf, ← hR.clock]; exact hq_hi.le
    have ht34_nn : 0 ≤ t34 m p :=
      mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hq_ge, hq_lt0⟩,
        by linarith only [hlo_n, htn_le_hi, ht34_nn], by linarith only [hhi_n, htn_ge_lo]⟩,
      hl_lt, hfat, ⟨toLex (n, l), hfat⟩, ?_⟩
    rw [← hnum] at hbad
    rcases hbad with hdrop | ⟨t_rx, hrx1, hrx2, hsum⟩
    · exact Or.inl hdrop
    · exact Or.inr ⟨tn, tn, t_rx, htn_ge_lo, htn_le_hi, htn_ge_lo, htn_le_hi,
        htn_ge_lo.trans hrx1, by linarith only [htn_le_hi, hrx2], hsum⟩
  have hφ_inj : Set.InjOn φ (U : Set ℕ) := fun s₁ hs₁ s₂ hs₂ heq => by
    have hs₁' : s₁ ∈ U := Finset.mem_coe.1 hs₁
    have hs₂' : s₂ ∈ U := Finset.mem_coe.1 hs₂
    have hq_eq : qOf (nOf s₁) = qOf (nOf s₂) := congrArg Prod.fst heq
    have hl_eq : lOf s₁ = lOf s₂ := congrArg Prod.snd heq
    obtain ⟨-, -, hfat1, -⟩ := hslot_spec s₁ hs₁'
    obtain ⟨-, -, hfat2, -⟩ := hslot_spec s₂ hs₂'
    rw [hq_eq, hl_eq] at hfat1
    have hlex : toLex (nOf s₁, lOf s₂) = toLex (nOf s₂, lOf s₂) := by
      rcases lt_trichotomy (toLex (nOf s₁, lOf s₂)) (toLex (nOf s₂, lOf s₂)) with hlt | h | hgt
      · exact absurd hfat1.1 (Set.mem_iInter.1 hfat2.2 ⟨_, hlt⟩)
      · exact h
      · exact absurd hfat2.1 (Set.mem_iInter.1 hfat1.2 ⟨_, hgt⟩)
    have hn_eq : nOf s₁ = nOf s₂ := congrArg (fun z => (ofLex z).1) hlex
    have h1 : (sendsAt (adaptiveCodedSolution cfg p) w la (nOf s₁) m.sender)[lOf s₁]? =
        some (j, (hfail_spec s₁ hs₁').choose_spec.choose_spec.choose,
          codedSendOf p.fecK cfg.capBlock (some (s₁ / (p.fecK : ℕ), s₁ % (p.fecK : ℕ)))) := by
      rw [show nOf s₁ = (hfail_spec s₁ hs₁').choose from dite_eq_left hs₁',
          show lOf s₁ = (hfail_spec s₁ hs₁').choose_spec.choose from dite_eq_left hs₁']
      exact (hfail_spec s₁ hs₁').choose_spec.choose_spec.choose_spec.2.2.1
    have h2 : (sendsAt (adaptiveCodedSolution cfg p) w la (nOf s₂) m.sender)[lOf s₂]? =
        some (j, (hfail_spec s₂ hs₂').choose_spec.choose_spec.choose,
          codedSendOf p.fecK cfg.capBlock (some (s₂ / (p.fecK : ℕ), s₂ % (p.fecK : ℕ)))) := by
      rw [show nOf s₂ = (hfail_spec s₂ hs₂').choose from dite_eq_left hs₂',
          show lOf s₂ = (hfail_spec s₂ hs₂').choose_spec.choose from dite_eq_left hs₂']
      exact (hfail_spec s₂ hs₂').choose_spec.choose_spec.choose_spec.2.2.1
    rw [hn_eq, hl_eq, h2] at h1
    have hcs := congrArg (fun z => z.2.2) (Option.some.inj h1)
    unfold codedSendOf at hcs
    have hpair := CodedSend.fec.inj hcs
    have hd1 := congrArg (fun g : FecGroup => g.groupId) hpair.1
    have hdiv := Nat.div_add_mod s₁ (p.fecK : ℕ)
    have hdiv2 := Nat.div_add_mod s₂ (p.fecK : ℕ)
    dsimp only [fecGroup] at hd1
    rw [← hdiv, ← hdiv2, ← hd1, ← hpair.2]
  let target := Qset.biUnion fun q =>
    ((Finset.range p.arqBatchCap).filter fun l => EvWPipe pl D_fwd_pipe la b q l d).image
      fun l => (q, l)
  have hsub : U.image φ ⊆ target := by
    intro y hy; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hqm, hlt, -, hev⟩ := hslot_spec s hs
    exact Finset.mem_biUnion.2 ⟨qOf (nOf s), hqm,
      Finset.mem_image.2 ⟨lOf s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hev⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injOn hφ_inj]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

open Classical in
/-- **Pipelined clean-tick `QRem` Lindley step (`qRem_lindley_step_pipe`):**
uses `QInFlight`/`QRem` so `W_emit` gets deadline `min u_{k+2} (u_k + D_rev + D_fwd)` (`~62 ms`
forward jitter slack on Wi-Fi!) and `C_hit` gets deadline `min u_{k+1} (u_k + D_rev + D_fwd)`
(`~49.5 ms` slack!), with ZERO `EvRevJitPre` when `sp.D_rev_jit_pre = cp.B_rev_pos`. -/
theorem qRem_lindley_step_pipe [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (hcd_pipe : Real.exp m.clockTolerance * (pl.tickHi + pl.D_rev) ≤ p.retxCooldown)
    {D_fwd_pipe : ℝ} (hD_pipe_nn : 0 ≤ D_fwd_pipe)
    (hpipe_emit_1 : pl.D_rev + f.roundTrip m.sender j + D_fwd_pipe < 2 * pl.tickLo)
    (hpipe_emit_2 : f.roundTrip m.sender j + D_fwd_pipe < pl.D_fwd)
    (hpipe_cool_1 : pl.D_rev + f.roundTrip m.sender j + D_fwd_pipe
      < pl.tickLo + Real.exp (-m.clockTolerance) * (3 * p.tick / 4))
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    {k : ℤ} (hk_lt0 : k < 0)
    (hclean : IsCleanTickPreSlack sp cp la b k d)
    {n_fb m_k ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hmiss_eq : miss = (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hcan_tr : CanSend (ToldConfig.ofTold m) p w la j (pl.sTrig b k d))
    (hnlost_tr : ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
      (handoverNumber f p la j (pl.sTrig b k d) d))
    (harr_tr : d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
      (handoverNumber f p la j (pl.sTrig b k d) d) < pl.gridTime b k d)
    (hat : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m_k m.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hm_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)
    (hm_hi_rev : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + pl.D_rev)
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la m_k m.sender) j
      ((w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
        = true) :
    let Rk := QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Rk1 := QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let W_k := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter (fun q =>
        pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
      ((Finset.range p.arqBatchCap).filter fun l => EvWPipe pl D_fwd_pipe la b q l d).card
    Rk1.card ≤ (Rk.card - p.arqBatchCap) + (Qk1 \ Qk).card + W_k := by
  classical
  intro Rk Rk1 Qk Qk1 W_k
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hAk_eq : QAlive pl w la b d (pl.z0 b d + k) = Qk :=
    QAlive_eq_QLoss_of_cleanPre sp cp su hB hR htame_ms0 htame_cs hcms hcch hblk_trig hτ_trig
      hjit hk_lt0.le hclean
  set Ak := QAlive pl w la b d (pl.z0 b d + k)
  set Ak1 := QAlive pl w la b d (pl.z0 b d + k + 1)
  have hQk1_sub : Qk1 ⊆ Ak1 := fun s hs => by
    have := (Finset.mem_filter.1 hs).1
    rwa [show pl.z0 b d + (k + 1) = pl.z0 b d + k + 1 by ring] at this
  have hRk_sub_Qk : Rk ⊆ Qk := Finset.sdiff_subset
  have hRk1_sub_Qk1 : Rk1 ⊆ Qk1 := Finset.sdiff_subset
  set uk := pl.gridTime b k d
  set uk1 := pl.gridTime b (k + 1) d
  set uk2 := pl.gridTime b (k + 2) d
  set tm := (adaptiveCodedSolution cfg p).eventTime w la m_k
  set st := hostAt cfg p w la m_k cfg.sender
  set now := (w.clock cfg.sender).read tm
  have huk_step1 : pl.tickLo ≤ uk1 - uk := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 1) (by omega)).1
    have hsub : (((k + 1) - k : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul] at h1; exact h1
  have huk_step2 : 2 * pl.tickLo ≤ uk2 - uk := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 2) (by omega)).1
    have hsub : (((k + 2) - k : ℤ) : ℝ) = 2 := by push_cast; ring
    rw [hsub] at h1; exact h1
  have huk1_eq : d.timeOfM f j (((pl.z0 b d + k + 1 : ℤ) : ℝ) * p.tick) = uk1 := by
    dsimp only [uk1]; unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
  have htm_lt_uk1 : tm < uk1 := by linarith [sp.hD_rev_lt_tickLo]
  -- 1. Trigger `sTrig b k d` arrives before `n_fb`, giving `rxMax(n_fb) = some M_fb`.
  obtain ⟨n_s, l_s, _, _, _, _, -, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem hcan_tr
  have hdel_s : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
          (handoverNumber f p la j (pl.sTrig b k d) d)) := by
    rw [ht_s, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j (pl.sTrig b k d) d := hnum_s.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_tr, ↓reduceIte]
  obtain ⟨msg_s, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_s hdel_s
  have hauth_s : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ)))
      (pl.sTrig b k d % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ)))
          (pl.sTrig b k d % (p.fecK : ℕ)) := by
    have hneeds : (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ))).needs
        (pl.sTrig b k d % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget_s)
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth_s] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hna_lt_fb : n_a < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith
  obtain ⟨br_a, stp_a, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest, hmsg_cont] at hat_a
  have hst_br : pl.sTrig b k d * cfg.capBlock ∈ br_a :=
    hbr_a p.fecK cfg.capBlock (pl.sTrig b k d) hcb_pos (by rw [hmsg_cont])
  obtain ⟨M_fb, hM_fb, hM_ge⟩ :=
    (receiver_not_missing_of_brought cfg p w la su.hj hcb_pos hat_a hst_br n_fb hna_lt_fb).1
  -- 2. Apply `retx_batch_ge_min_offCooldown` with `b' := min b (pl.sTrig b k d)` → `S ⊆ Rk`!
  set b' : ℕ := min b (pl.sTrig b k d)
  let elig : Finset ℕ := miss.toFinset.filter fun s => s < b' ∧
    ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
  let offElig : Finset ℕ := elig.filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
  have hRk_inter_sub_elig : Rk1 ∩ Rk ⊆ elig := by
    intro s hs
    obtain ⟨hsR1, hsR0⟩ := Finset.mem_inter.1 hs
    have hs1 : s ∈ Ak1 := hQk1_sub (hRk1_sub_Qk1 hsR1)
    have hs0 : s ∈ Ak := hAk_eq.symm ▸ (hRk_sub_Qk hsR0)
    obtain ⟨hrng, hst_s, -, -, -⟩ := Finset.mem_filter.1 hs0
    obtain ⟨-, -, hnh1, hrx1, ⟨n_f, hnf_ge, e, he_mem, he1, hlat_f⟩⟩ := Finset.mem_filter.1 hs1
    have hs_lt : s < b := Finset.mem_range.1 hrng
    have hk_sub : pl.z0 b d + k - pl.z0 b d = k := by ring
    rw [hk_sub] at hst_s
    have hfb_lt_uk1 : (adaptiveCodedSolution cfg p).eventTime w la n_fb < uk1 := by
      rw [hfb_time]; linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick]
    have hM_lt : M_fb < s + (p.cacheCap - 1) :=
      hrx1 n_fb (by rw [huk1_eq]; exact hfb_lt_uk1) M_fb hM_fb
    have hnh_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := fun hsub => by
      refine hnh1 fun x hx => ⟨n_fb, by rw [huk1_eq]; exact hfb_lt_uk1, ?_⟩
      exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j
        (Nat.le_succ n_fb) (hsub hx)
    have hs_miss_fb : s ∈ (hostAt cfg p w la n_fb j).missing :=
      mem_missing_of_not_held cfg p w la n_fb su.hj (Nat.sub_le _ _)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) hM_fb (by omega) hM_lt hnh_fb
    have hm_le_nf : m_k ≤ n_f := by
      by_contra hgt; push Not at hgt
      have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hgt.le
      rw [huk1_eq] at hnf_ge; linarith
    have hhand_lt_tm : w.source.handed s < tm := by
      have h1 : w.source.handed s ≤ w.source.handed (pl.sTrig b k d) := by
        rw [hR.handed s, hR.handed (pl.sTrig b k d)]
        exact backlogM_add_mono (hsh.hostPaused_monotone m.sender)
          (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) (fifoMax_mono _ hst_s.le)
      have h2 := observed_ge_split hd m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d)
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      linarith
    have he_mk : e ∈ st.cache :=
      mem_sender_cache_earlier_of_mem cfg p w la hR.sender hm_le_nf hhand_lt_tm he_mem he1
    have hread_le : now ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_f)
        := (w.clock m.sender).strictMono.monotone
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hm_le_nf)
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (hmiss_eq.symm ▸ hs_miss_fb),
      lt_min hs_lt hst_s, ⟨e, he_mk, he1, by linarith⟩⟩
  obtain ⟨S, hS_ge, hS_le, hS_spec⟩ := retx_batch_ge_min_offCooldown cfg p su.htick su.hpace_win
    w la su.hmsg_retx su.hfr_retx su.hcap_big (b := b') hat hpaced
  have hS_sub_Rk : S ⊆ Rk := by
    intro s hs
    obtain ⟨hs_lt_b', hs_miss, hs_cache, -, hcool_f, -⟩ := hS_spec s hs
    have hs_lt_b : s < b := lt_of_lt_of_le hs_lt_b' (min_le_left _ _)
    have hs_lt_st : s < pl.sTrig b k d := lt_of_lt_of_le hs_lt_b' (min_le_right _ _)
    have hs_miss_fb : s ∈ (hostAt cfg p w la n_fb j).missing := hmiss_eq ▸ hs_miss
    have hnot_held_fb := mem_missing_imp_not_held_step cfg p w la hR.sender hcb_pos su.hj n_fb
      hs_miss_fb
    obtain ⟨M', hM', -, hM'_lt⟩ := missing_within_nonSender cfg p w la su.hj n_fb s hs_miss_fb
    have huk_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = uk := rfl
    have hs_Ak : s ∈ Ak := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_lt_b,
        by rwa [show pl.z0 b d + k - pl.z0 b d = k by ring], ?_, ?_,
        ⟨m_k, by rw [huk_eq]; exact hm_lo, hs_cache⟩⟩
      · intro hheld
        refine hnot_held_fb fun x hx => ?_
        obtain ⟨n', ht', hh'⟩ := hheld x hx
        have hlt_fb : n' < n_fb := by
          by_contra hge
          have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
          rw [hfb_time] at this; rw [huk_eq] at ht'; linarith
        exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j
          (Nat.succ_le_of_lt hlt_fb) hh'
      · intro n' hn' M₀ hM₀
        have hlt_fb : n' < n_fb := by
          by_contra hge
          have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
          rw [hfb_time] at this; rw [huk_eq] at hn'; linarith
        obtain ⟨M₂, hM₂, hle_M⟩ := rxMax_mono_nonSender cfg p w la su.hj hlt_fb.le hM₀
        rw [hM'] at hM₂; cases hM₂; omega
    have hs_Qk : s ∈ Qk := hAk_eq ▸ hs_Ak
    refine Finset.mem_sdiff.2 ⟨hs_Qk, fun hsF => ?_⟩
    have hcool_t := QInFlight_onRetxCooldown pl su hR sp.hD_rev_lt_tickLo hcd_pipe
      hm_lo hm_hi_rev hsF
    have hcool_f' : onRetxCooldown p.retxCooldown
        ((hostAt (ToldConfig.ofTold m) p w la m_k m.sender).lastRetx j)
        ((w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
        s = false := hcool_f
    rw [hcool_f'] at hcool_t; cases hcool_t
  set t_dead_emit := min uk2 (uk + pl.D_rev + pl.D_fwd)
  set t_dead_cool := min uk1 (uk + pl.D_rev + pl.D_fwd)
  let W_emit : Finset ℕ := S.filter fun s =>
    ∃ l msg, (sendsAt (adaptiveCodedSolution cfg p) w la m_k m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.lost f m.sender j tm (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
          ∨ t_dead_emit ≤ d.observed f m.sender j tm
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l))
  let C_hit : Finset ℕ := (Rk1 ∩ Rk).filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true
  -- Every `s ∈ S \ W_emit` leaves `Rk1`: either arrives `< u_{k+1}` (leaves `Qk1`), or enters
  -- `QInFlight (k + 1)` (hence leaves `Rk1`)!
  have hS_clean_not_R1 : ∀ s ∈ S \ W_emit, s ∉ Rk1 := by
    intro s hs hsR1
    obtain ⟨hsS, hs_notW⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨-, -, -, hemit_s, -, msg, hsend⟩ := hS_spec s hsS
    obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
    have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
    have hnot_fail : ¬ (d.lost f m.sender j tm
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        ∨ t_dead_emit ≤ d.observed f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)) := fun hf =>
      hs_notW (Finset.mem_filter.2 ⟨hsS, l, msg, hget, hlane, hf⟩)
    push Not at hnot_fail
    have hobs_lt2 : d.observed f m.sender j tm
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) < uk2 :=
      lt_of_lt_of_le hnot_fail.2 (min_le_left _ _)
    have hsF1 : s ∈ QInFlight pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1) := by
      refine Finset.mem_filter.2 ⟨hRk1_sub_Qk1 hsR1, m_k, ep, miss, stats, cs, br, stp, l, msg, ?_⟩
      have hk1 : (k + 1) - 1 = k := by ring
      have hk2 : (k + 1) + 1 = k + 2 := by ring
      rw [hk1, hk2]
      exact ⟨hm_lo, hm_hi_rev, hat, hpaced, hemit_s, hget, hlane, hnot_fail.1, hobs_lt2⟩
    exact (Finset.mem_sdiff.1 hsR1).2 hsF1
  -- 3. Pure `Finset.card` zero-remainder step: `(Rk1 ∩ Rk).card ≤ (Rk.card - B) + W_emit + C_hit`!
  have hcard_inter : (Rk1 ∩ Rk).card ≤ (Rk.card - p.arqBatchCap) + W_emit.card + C_hit.card := by
    let E_off : Finset ℕ := (Rk1 ∩ Rk).filter fun s =>
      onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
    have hpart : (Rk1 ∩ Rk).card = E_off.card + C_hit.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Rk1 ∩ Rk)
        (p := fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true)
      have h2 : ((Rk1 ∩ Rk).filter fun s =>
          ¬ onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true) = E_off := by
        ext s; simp only [Finset.mem_filter, E_off, Bool.not_eq_true]
      rw [h2] at h1; dsimp only [C_hit]; omega
    have hE_sub_off : E_off ⊆ offElig := fun s hs =>
      Finset.mem_filter.2 ⟨hRk_inter_sub_elig (Finset.mem_filter.1 hs).1,
        (Finset.mem_filter.1 hs).2⟩
    have hS_sub_off : S ⊆ offElig := fun s hs => by
      obtain ⟨hlt, hsm, hsc, -, hcool, -⟩ := hS_spec s hs
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hsm, hlt, hsc⟩, hcool⟩
    by_cases hoff_lt : offElig.card < p.arqBatchCap
    · have hS_eq : S = offElig :=
        Finset.eq_of_subset_of_card_le hS_sub_off
          (by rw [min_eq_right hoff_lt.le] at hS_ge; exact hS_ge)
      have hE_sub_W : E_off ⊆ W_emit := fun s hs => by
        by_contra hnW
        exact hS_clean_not_R1 s (Finset.mem_sdiff.2 ⟨hS_eq ▸ hE_sub_off hs, hnW⟩)
          (Finset.mem_inter.1 (Finset.mem_filter.1 hs).1).1
      have := Finset.card_le_card hE_sub_W; omega
    · push Not at hoff_lt
      have hS_eq_B : S.card = p.arqBatchCap := by rw [min_eq_left hoff_lt] at hS_ge; omega
      have hdisj : Disjoint (Rk1 ∩ Rk) (S \ W_emit) := Finset.disjoint_left.2 fun s hs1 hs2 =>
        hS_clean_not_R1 s hs2 (Finset.mem_inter.1 hs1).1
      have hunion_sub : (Rk1 ∩ Rk) ∪ (S \ W_emit) ⊆ Rk := by
        intro s hs; rcases Finset.mem_union.1 hs with h1 | h1
        · exact (Finset.mem_inter.1 h1).2
        · exact hS_sub_Rk (Finset.mem_sdiff.1 h1).1
      have hcu := Finset.card_union_of_disjoint hdisj
      have hcle := Finset.card_le_card hunion_sub
      have hSW : S.card ≤ (S \ W_emit).card + W_emit.card := by
        have hsub : S ⊆ (S \ W_emit) ∪ W_emit := fun s hs => by
          by_cases h : s ∈ W_emit
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hs, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
  -- 4. Map `W_emit ∪ C_hit` injectively into `(q, l)` with `EvWPipe pl D_fwd_pipe`.
  have hdisj_WC : Disjoint W_emit C_hit := Finset.disjoint_left.2 fun s hW hC => by
    have hcool_f := (hS_spec s (Finset.mem_filter.1 hW).1).2.2.2.2.1
    have hcool_t := (Finset.mem_filter.1 hC).2
    rw [hcool_f] at hcool_t; cases hcool_t
  have hfail_spec : ∀ s ∈ W_emit ∪ C_hit, ∃ n_s ≤ m_k, ∃ l msg,
      uk - W_cd_pre m p ≤ (adaptiveCodedSolution cfg p).eventTime w la n_s
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_s ≤ uk + pl.D_rev
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.dropped m.sender j
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l) = true
          ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la n_s ≤ t_rx
              ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la n_s
                  + f.roundTrip m.sender j + D_fwd_pipe
              ∧ D_fwd_pipe
                  < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_s)
                    + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
                    + d.rxJitter j t_rx
                    + d.pktJitter m.sender j
                        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l)) := by
    intro s hs
    have hW_pre_nn : 0 ≤ W_pre_lo sp :=
      le_trans sp.hW_cut_nn (le_trans (le_max_right _ _) (le_max_left _ _))
    have hcd_nn : 0 ≤ W_cd_pre m p := mul_nonneg (Real.exp_pos _).le su.hcd_pos.le
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
    have hsp0 := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have hΔ_le : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    rcases Finset.mem_union.1 hs with hW | hC
    · obtain ⟨-, l, msg, hget, hlane, hfail⟩ := Finset.mem_filter.1 hW
      have hfep_m : FwdEpFree f j d tm := hclean.1 tm (by linarith) hm_hi_rev
      have htdead_gt : tm + d.split m.sender j * f.roundTrip m.sender j + D_fwd_pipe
          < t_dead_emit := lt_min (by linarith) (by linarith)
      have htd_ge : uk ≤ t_dead_emit := le_min
        (by linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick])
        (by linarith [pl.hD_rev, pl.hD_fwd])
      have hhpj_m : ∀ x, t_dead_emit - pl.Δ ≤ x → x ≤ t_dead_emit →
          backlogM (d.hostPaused j) x = 0 := fun x hx1 hx2 =>
        hclean.2.2.2.1 x (by linarith) (hx2.trans (min_le_right _ _))
      obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep_m
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
      refine ⟨m_k, le_rfl, l, msg, by linarith, hm_hi_rev, hget, hlane, ?_⟩
      by_cases hdrop : d.dropped m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) = true
      · exact Or.inl hdrop
      · right
        have hnlost : ¬ d.lost f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) := by
          rw [hlost_iff]; exact hdrop
        have hobs_ge := hfail.resolve_left hnlost
        have hrch_ge : t_dead_emit ≤ d.reaches f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) := by
          by_contra hlt; push Not at hlt
          have hobs_eq : d.observed f m.sender j tm
                (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
              = d.reaches f m.sender j tm
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
                + backlogM (d.hostPaused j) (d.reaches f m.sender j tm
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)) := by
            unfold Draw.observed
            rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
          obtain ⟨x, hx1, hx2, hpx⟩ := exists_backlogM_pos_in_Icc_of_add_gt
            (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
            (L_cut := t_dead_emit - pl.Δ) (R_cut := t_dead_emit) (by linarith)
            (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
          linarith [hhpj_m x hx1 hx2]
        set arr := d.arrivesAtRx f m.sender j tm
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        have htx0 : 0 ≤ d.txJitter m.sender tm := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown0 : 0 ≤ d.jitter m.sender j tm := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have hpkt0 := hd.pktJitter_nonneg m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        by_cases harr_le : arr ≤ tm + f.roundTrip m.sender j + D_fwd_pipe
        · exact ⟨arr, by linarith [harr_eq], harr_le,
            by dsimp only [arr] at *; linarith [harr_eq, hrch_eq]⟩
        · push Not at harr_le
          have hrx0 : 0 ≤ d.rxJitter j tm := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          exact ⟨tm, le_rfl, by linarith [(f.roundTrip_pos m.sender j).le],
            by dsimp only [arr] at *; linarith [harr_eq]⟩
    · -- `s ∈ C_hit`: trace on-cooldown paced retx `n' < m_k`; use `s ∈ QAlive(k + 1)` for `uk1`!
      obtain ⟨hsI, hcd_s⟩ := Finset.mem_filter.1 hC
      obtain ⟨e, he_mem, he_dec⟩ := List.any_eq_true.1 hcd_s
      obtain ⟨he1, hcd_dt⟩ := of_decide_eq_true he_dec
      rcases e with ⟨es, et⟩; dsimp only at he1 hcd_dt; subst es
      have hwin : 0 ≤ cfg.rateBound := by linarith [su.htick, su.hpace_win]
      have hinv := hostAt_lastRetx_inv cfg p su.htick su.hpace_win w la j su.hmsg_retx
        su.hfr_retx m_k
      obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
      have het_pace : et + 3 * p.tick / 4 ≤ (w.clock m.sender).read tm := by
        rcases hts_log et (hts_mem (s, et) he_mem) with ⟨y, hy, rfl⟩ | hold
        · have h1 := of_decide_eq_true (List.all_eq_true.1 (by exact hpaced) y hy)
          linarith
        · change et + cfg.rateBound < (w.clock m.sender).read tm at hold
          linarith [su.hpace_win]
      obtain ⟨n', hn'_lt, ep', miss', stats', cs', br', stp', hat', ht', -, A, _, L', haud,
        hlen, hlane_a⟩ :=
        mem_lastRetx_imp (cfg := cfg) (p := p) (w := w) (la := la) j s et m_k he_mem
      have hpaced' : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = true := by
        by_contra hnp
        have hpf := Bool.eq_false_iff.2 hnp
        have hnil : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio = [] := by
          unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
          set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then
            hostAt cfg p w la n' cfg.sender
            else { hostAt cfg p w la n' cfg.sender with epochStart := et }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j et = false := by
            have : st1.log .audioRetx j = (hostAt cfg p w la n' cfg.sender).log .audioRetx j := by
              dsimp only [st1, st0]; split_ifs <;> rfl
            unfold arqPaced; rw [this]; exact hpf
          rw [receiveFeedback_audio, hp1]; rfl
        rw [hnil] at haud; exact absurd (congrArg List.length haud) (by simp)
      have hlen_lt : A.length + 1 ≤ p.arqBatchCap := by
        have hspec := foldl_retransmissionStep_spec cfg p (hostAt cfg p w la n' cfg.sender) j et
          (retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss')
          ([], (hostAt cfg p w la n' cfg.sender).lastRetx j) (Nat.zero_le _)
          (fun _ h => absurd h List.not_mem_nil)
        have haud_len : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio.length
            ≤ p.arqBatchCap := by
          set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then
            hostAt cfg p w la n' cfg.sender
            else { hostAt cfg p w la n' cfg.sender with epochStart := et }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j et = true := by
            dsimp only [st1, st0]; split_ifs <;> exact hpaced'
          have hlr1 : st1.lastRetx j = (hostAt cfg p w la n' cfg.sender).lastRetx j := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hstep1 : retransmissionStep cfg p st1 j et
              = retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hq1 : retransmissionQueue st1 j miss'
              = retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss' := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have heq_a : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
              ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio
              = ((retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss').foldl
                  (retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et)
                  ([], (hostAt cfg p w la n' cfg.sender).lastRetx j)).1 := by
            unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
            rw [receiveFeedback_audio, hp1, ite_eq_left rfl, hq1, hstep1, hlr1]
          rw [heq_a]; exact hspec.1
        rw [haud] at haud_len
        simp only [List.length_append, List.length_singleton] at haud_len; omega
      have hroom_sub : HasRoom cfg p (hostAt cfg p w la n' cfg.sender).log et .audioRetx j
          (answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' s + 1)
          ((answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' s + 1)
            * cfg.capBlock) := by
        rw [← hlen]
        exact always_hasRoom_audioRetx cfg p su.htick hwin w la j n' et hpaced' hlen_lt
          su.hmsg_retx su.hfr_retx
      obtain ⟨msg', hsend_step⟩ := retransmission_sent_of_answer_audio haud hlen hlane_a hroom_sub
      have hsend' : (j, msg', codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender := by
        rw [sendsAt_adaptive cfg p w la hat']
        refine List.mem_map.2 ⟨(j, msg', some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))), ?_, rfl⟩
        have hto : toObs (.received (R := R) j (.feedback ep' miss' stats', cs') br' stp')
            = .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp' := rfl
        rwa [ht', hto]
      have hlane' := feedback_send_imp_audioRetx cfg p w la hat' hsend'
      obtain ⟨l, hget'⟩ := List.mem_iff_getElem?.1 hsend'
      set tn' := (adaptiveCodedSolution cfg p).eventTime w la n'
      have htn'_le_tm := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'_lt.le
      have hclk_lo := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn'_le_tm).1
      rw [← hR.clock, ← hR.clock] at hclk_lo
      have ht'_eq : (w.clock m.sender).read tn' = et := ht'
      have hdt_real_cd : tm - tn' ≤ W_cd_pre m p := by
        have hcd_le : (w.clock m.sender).read tm - (w.clock m.sender).read tn'
            ≤ p.retxCooldown := by
          rw [ht'_eq]; exact hcd_dt
        have hmul := mul_le_mul_of_nonneg_left (hclk_lo.trans hcd_le)
          (Real.exp_pos m.clockTolerance).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      have hclk_hi := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn'_le_tm).2
      rw [← hR.clock, ← hR.clock] at hclk_hi
      have hdt_real_lo : Real.exp (-m.clockTolerance) * (3 * p.tick / 4) ≤ tm - tn' := by
        have hpace_le : 3 * p.tick / 4
            ≤ (w.clock m.sender).read tm - (w.clock m.sender).read tn' := by
          rw [ht'_eq]; linarith [het_pace]
        have hmul := mul_le_mul_of_nonneg_left (hpace_le.trans hclk_hi)
          (Real.exp_pos (-m.clockTolerance)).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      have hfep_n' : FwdEpFree f j d tn' :=
        hclean.1 tn' (by have : W_cd_pre m p ≤ W_pre_lo sp := le_max_right _ _; linarith)
          (by linarith)
      have htd_ge : uk ≤ t_dead_cool := le_min
        (by linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick])
        (by linarith [pl.hD_rev, pl.hD_fwd])
      have hhpj_cool : ∀ x, t_dead_cool - pl.Δ ≤ x → x ≤ t_dead_cool →
          backlogM (d.hostPaused j) x = 0 := fun x hx1 hx2 =>
        hclean.2.2.2.1 x (by linarith) (hx2.trans (min_le_right _ _))
      have hfail_n' : d.lost f m.sender j tn'
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
          ∨ t_dead_cool ≤ d.observed f m.sender j tn'
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
        by_contra hok; push Not at hok
        have hlt_uk1 : d.observed f m.sender j tn'
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) < uk1 :=
          lt_of_lt_of_le hok.2 (min_le_left _ _)
        obtain ⟨n_a', hna'_lt, hsub_a'⟩ := retx_clean_arrives_before_pipe hR hget' hok.1 hlt_uk1
        have hsA1 := hQk1_sub (hRk1_sub_Qk1 (Finset.mem_inter.1 hsI).1)
        exact (Finset.mem_filter.1 hsA1).2.2.1 fun x hx =>
          ⟨n_a', by rw [huk1_eq]; exact hna'_lt, hsub_a' hx⟩
      have hslack_n' : tn' + d.split m.sender j * f.roundTrip m.sender j + D_fwd_pipe
          < t_dead_cool := lt_min (by linarith) (by linarith)
      obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep_n'
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
      refine ⟨n', hn'_lt.le, l, msg', by linarith, by linarith, hget', hlane', ?_⟩
      by_cases hdrop : d.dropped m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) = true
      · exact Or.inl hdrop
      · right
        have hnlost : ¬ d.lost f m.sender j tn'
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
          rw [hlost_iff]; exact hdrop
        have hobs_ge := hfail_n'.resolve_left hnlost
        have hrch_ge : t_dead_cool ≤ d.reaches f m.sender j tn'
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
          by_contra hlt; push Not at hlt
          have hobs_eq : d.observed f m.sender j tn'
                (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
              = d.reaches f m.sender j tn'
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
                + backlogM (d.hostPaused j) (d.reaches f m.sender j tn'
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)) := by
            unfold Draw.observed
            rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
          obtain ⟨x, hx1, hx2, hpx⟩ := exists_backlogM_pos_in_Icc_of_add_gt
            (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
            (L_cut := t_dead_cool - pl.Δ) (R_cut := t_dead_cool) (by linarith)
            (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
          linarith [hhpj_cool x hx1 hx2]
        set arr := d.arrivesAtRx f m.sender j tn'
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
        have htx0 : 0 ≤ d.txJitter m.sender tn' := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown0 : 0 ≤ d.jitter m.sender j tn' := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have hpkt0 := hd.pktJitter_nonneg m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
        by_cases harr_le : arr ≤ tn' + f.roundTrip m.sender j + D_fwd_pipe
        · exact ⟨arr, by linarith [harr_eq], harr_le,
            by dsimp only [arr] at *; linarith [harr_eq, hrch_eq]⟩
        · push Not at harr_le
          have hrx0 : 0 ≤ d.rxJitter j tn' := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          exact ⟨tn', le_rfl, by linarith [(f.roundTrip_pos m.sender j).le],
            by dsimp only [arr] at *; linarith [harr_eq]⟩
  -- 5. Inject `W_emit ∪ C_hit` into `(q, l)` via `pipe_wc_inject_card_le`.
  have hWC_lt : ∀ s ∈ W_emit ∪ C_hit, s < b := fun s hs => by
    rcases Finset.mem_union.1 hs with hW | hC
    · exact Finset.mem_range.1
        (Finset.mem_filter.1 (hAk_eq.symm ▸
          (hRk_sub_Qk (hS_sub_Rk (Finset.mem_filter.1 hW).1)))).1
    · exact Finset.mem_range.1
        (Finset.mem_filter.1 (hAk_eq.symm ▸
          (hRk_sub_Qk (Finset.mem_inter.1 (Finset.mem_filter.1 hC).1).2))).1
  have hWC_le : W_emit.card + C_hit.card ≤ W_k := by
    rw [← Finset.card_union_of_disjoint hdisj_WC]
    refine pipe_wc_inject_card_le su hR sp.hD_rev_lt_tickLo hk_lt0 hWC_lt fun s hs => ?_
    obtain ⟨n_s, -, l, msg, rest⟩ := hfail_spec s hs
    exact ⟨n_s, l, msg, rest⟩
  have hRk1_split : Rk1.card = (Rk1 ∩ Rk).card + (Rk1 \ Rk).card := by
    have := Finset.card_sdiff_add_card_inter Rk1 Rk; omega
  have hsdiff_le : (Rk1 \ Rk).card ≤ (Qk1 \ Qk).card :=
    Finset.card_le_card (QRem_sdiff_subset_QLoss pl hR k)
  omega

open Classical in
/-- **Unified pipelined pre-`0` step (`qRem_one_step_pipe`):**
for EVERY tick `k ∈ [-K_start, 0)` (clean or dirty, empty or nonempty), gives the real-Lindley
step on `QRem` with `EvWPipe` and zero `+ B` penalty when `blockCountAtM (u_k - D_trig) = 0`. -/
theorem qRem_one_step_pipe [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b K_start K_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (ht34_le_cd : 3 * p.tick / 4 ≤ p.retxCooldown)
    (hcd_pipe : Real.exp m.clockTolerance * (pl.tickHi + pl.D_rev) ≤ p.retxCooldown)
    {D_fwd_pipe : ℝ} (hD_pipe_nn : 0 ≤ D_fwd_pipe)
    (hpipe_emit_1 : pl.D_rev + f.roundTrip m.sender j + D_fwd_pipe < 2 * pl.tickLo)
    (hpipe_emit_2 : f.roundTrip m.sender j + D_fwd_pipe < pl.D_fwd)
    (hpipe_cool_1 : pl.D_rev + f.roundTrip m.sender j + D_fwd_pipe
      < pl.tickLo + Real.exp (-m.clockTolerance) * (3 * p.tick / 4))
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(K_start : ℤ) - (K_prev : ℤ)) d)
      (pl.tCap b d + L) d)
    (hpkt : GoodRevPkt cp la b (-(K_start : ℤ) - (K_prev : ℤ)) (pl.K_L : ℤ) d)
    (hno_anc : NoAncientRev pl la b K_start K_prev d)
    {k : ℤ} (hk_lo : -(K_start : ℤ) ≤ k) (hk_lt0 : k < 0) :
    let Rk := QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Rk1 := QRem pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let W_k := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
        (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
          ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
        ((Finset.range p.arqBatchCap).filter fun l => EvWPipe pl D_fwd_pipe la b q l d).card
    (Rk1.card : ℝ) ≤ max 0 ((Rk.card : ℝ) - (p.arqBatchCap : ℝ))
      + ((Qk1 \ Qk).card : ℝ) + (W_k : ℝ)
      + (if (1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) →
              IsCleanTickPreSlack sp cp la b k d
                ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d)
          then (0 : ℝ) else (p.arqBatchCap : ℝ)) := by
  intro Rk Rk1 Qk Qk1 W_k
  have hsdiff_le : (Rk1 \ Rk).card ≤ (Qk1 \ Qk).card :=
    Finset.card_le_card (QRem_sdiff_subset_QLoss pl hR k)
  have hdirty_nat : Rk1.card ≤ Rk.card + (Qk1 \ Qk).card := by
    have h1 := Finset.card_sdiff_add_card_inter Rk1 Rk
    have h2 : (Rk1 ∩ Rk).card ≤ Rk.card := Finset.card_le_card Finset.inter_subset_right
    omega
  by_cases hbc : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)
  · by_cases hgood : IsCleanTickPreSlack sp cp la b k d
        ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d
    · rw [ite_eq_left (fun _ => hgood), add_zero]
      by_cases hQ_pos : 0 < (QAlive pl w la b d (pl.z0 b d + k + 1)
          ∩ QAlive pl w la b d (pl.z0 b d + k)).card
      · rcases cleanPre_emits_paced_or_revPos sp cp su hB hR htame3 ht34_le_cd hstorm hpkt
            hno_anc hk_lo hk_lt0 hQ_pos hgood.1 with ⟨k', hk', hrev⟩ |
            ⟨n_fb, m_k, ep, miss, stats, cs, br, stp, hfb_t, hmiss_eq, hcan_tr, hnlost_tr,
              harr_tr, hat, hm_lo, -, hm_hi_rev, hpaced⟩
        · exact absurd hrev (hgood.2 k' hk')
        · have hstep := qRem_lindley_step_pipe sp cp su hB hR htame_ms0 htame_cs hcms hcch
            hblk_trig hτ_trig hcd_pipe hD_pipe_nn hpipe_emit_1 hpipe_emit_2 hpipe_cool_1
            hjit hk_lt0 hgood.1 hfb_t hmiss_eq hcan_tr hnlost_tr harr_tr hat
            hm_lo hm_hi_rev hpaced
          have hsub_cast : ((Rk.card - p.arqBatchCap : ℕ) : ℝ)
              = max 0 ((Rk.card : ℝ) - (p.arqBatchCap : ℝ)) := by
            by_cases hle : p.arqBatchCap ≤ Rk.card
            · rw [Nat.cast_sub hle, max_eq_right (by linarith [Nat.cast_le (α := ℝ).2 hle])]
            · push Not at hle
              rw [Nat.sub_eq_zero_of_le hle.le, Nat.cast_zero,
                max_eq_left (by linarith [Nat.cast_lt (α := ℝ).2 hle])]
          have hstep_r : (Rk1.card : ℝ)
              ≤ ((Rk.card - p.arqBatchCap : ℕ) : ℝ) + ((Qk1 \ Qk).card : ℝ) + (W_k : ℝ) := by
            exact_mod_cast hstep
          linarith
      · push Not at hQ_pos
        have hzero_I : (QAlive pl w la b d (pl.z0 b d + k + 1)
            ∩ QAlive pl w la b d (pl.z0 b d + k)).card = 0 := by omega
        have hinter0 : (Rk1 ∩ Rk).card = 0 := by
          have hsub : Rk1 ∩ Rk ⊆ QAlive pl w la b d (pl.z0 b d + k + 1)
              ∩ QAlive pl w la b d (pl.z0 b d + k) := fun s hs => by
            obtain ⟨h1, h0⟩ := Finset.mem_inter.1 hs
            refine Finset.mem_inter.2 ⟨?_, (Finset.mem_filter.1 (Finset.mem_sdiff.1 h0).1).1⟩
            have h1a := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h1).1).1
            rwa [show pl.z0 b d + (k + 1) = pl.z0 b d + k + 1 by ring] at h1a
          have := Finset.card_le_card hsub; omega
        have hsplit := Finset.card_sdiff_add_card_inter Rk1 Rk
        have hRk1_le : Rk1.card ≤ (Qk1 \ Qk).card := by omega
        have h1 : (Rk1.card : ℝ) ≤ ((Qk1 \ Qk).card : ℝ) := by exact_mod_cast hRk1_le
        have h2 : 0 ≤ max 0 ((Rk.card : ℝ) - (p.arqBatchCap : ℝ)) := le_max_left _ _
        have h3 : (0 : ℝ) ≤ (W_k : ℝ) := Nat.cast_nonneg _
        linarith
    · rw [ite_eq_right (fun f => hgood (f hbc))]
      have h1 : (Rk1.card : ℝ) ≤ (Rk.card : ℝ) + ((Qk1 \ Qk).card : ℝ) := by
        exact_mod_cast hdirty_nat
      have h2 : (Rk.card : ℝ) - (p.arqBatchCap : ℝ)
          ≤ max 0 ((Rk.card : ℝ) - (p.arqBatchCap : ℝ)) := le_max_right _ _
      have h3 : (0 : ℝ) ≤ (W_k : ℝ) := Nat.cast_nonneg _
      linarith
  · have hbc0 : blockCountAtM f d (pl.gridTime b k d - pl.D_trig) = 0 := by omega
    have hst0 : pl.sTrig b k d = 0 := by unfold WifiArqPlan.sTrig; omega
    have hAk0 : QAlive pl w la b d (pl.z0 b d + k) = ∅ :=
      QAlive_empty_of_sTrig_zero pl (by rwa [show pl.z0 b d + k - pl.z0 b d = k by ring])
    have hRk0 : Rk = ∅ := by
      dsimp only [Rk, QRem, QLoss]; rw [hAk0]; simp
    have hRk_card : Rk.card = 0 := by rw [hRk0, Finset.card_empty]
    have h1 : (Rk1.card : ℝ) ≤ ((Qk1 \ Qk).card : ℝ) := by
      have : Rk1.card ≤ (Qk1 \ Qk).card := by omega
      exact_mod_cast this
    have h2 : 0 ≤ max 0 ((Rk.card : ℝ) - (p.arqBatchCap : ℝ)) := le_max_left _ _
    have h3 : (0 : ℝ) ≤ (W_k : ℝ) := Nat.cast_nonneg _
    have h4 : 0 ≤ if (1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) →
          IsCleanTickPreSlack sp cp la b k d
            ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d)
        then (0 : ℝ) else (p.arqBatchCap : ℝ) := by split_ifs <;> positivity
    linarith

end PipePreStep

/-! ## Section 2 — Deterministic `q_skip` Channel (`Q_low`) -/

section DeterministicQSkip

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Deterministic upper bound on the number of ticks `nextGrid s` can lag behind `z_0 + k` when
`sTrig k ≤ s < sTrig (k + 1)`: `M_trig_lo := ⌈(D_trig + blkHi1) / tickLo⌉ + 1`. -/
def trigLagTicks {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) : ℕ :=
  Nat.ceil ((pl.D_trig + blkHi1 m) / pl.tickLo) + 1

/-- Every block `s` with `sTrig k ≤ s < sTrig (k + 1)` has
`z_0 + k - trigLagTicks ≤ nextGrid s ≤ z_0 + k + 1`. -/
theorem nextGrid_bounds_of_sTrig_Ico {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {b : ℕ} {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    {k : ℤ} {s : ℕ} (hs_lo : pl.sTrig b k d ≤ s) (hs_hi : s < pl.sTrig b (k + 1) d) :
    pl.z0 b d + k - (trigLagTicks pl : ℤ) ≤ pl.nextGrid s d
      ∧ pl.nextGrid s d ≤ pl.z0 b d + k + 1 := by
  have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hsm_d : StrictMono (d.deviceReading f none) :=
    clockAdvance_strictMono (hd.device_continuous none)
  have hsp_nn : 0 ≤ splitPart d m.sender j * f.roundTrip m.sender j := by
    rw [splitPart_eq_split hsh su.hj.symm]
    exact mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
  have hsp_le : splitPart d m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
    rw [splitPart_eq_split hsh su.hj.symm]
    nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
  constructor
  · -- Lower bound: `u_k - D_trig - blkHi1 ≤ cap((s+2)*bs - 1) + sp*rtt`, so
    -- `u_{k - trigLagTicks} ≤ cap((s+2)*bs - 1) + sp*rtt`.
    have hlow_t : pl.gridTime b (k - (trigLagTicks pl : ℤ)) d
        ≤ d.captureAt f ((s + 2) * m.devBlockSize none - 1)
          + splitPart d m.sender j * f.roundTrip m.sender j := by
      have hstep := (pl.gridTime_diff_bounds su.htick hd b
        (k₁ := k - (trigLagTicks pl : ℤ)) (k₂ := k) (by omega)).1
      have hsub : ((k - (k - (trigLagTicks pl : ℤ)) : ℤ) : ℝ) = (trigLagTicks pl : ℝ) := by
        push_cast; ring
      rw [hsub] at hstep
      have htk_pos : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
      have hlag : pl.D_trig + blkHi1 m ≤ (trigLagTicks pl : ℝ) * pl.tickLo := by
        have hceil := Nat.le_ceil ((pl.D_trig + blkHi1 m) / pl.tickLo)
        have h1 := (div_le_iff₀ htk_pos).1 hceil
        unfold trigLagTicks; push_cast; nlinarith
      by_cases hbc_pos : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)
      · have hpred := (blockCountAtM_pred_bounds hd hbc_pos).2
        have hcap_mono : d.captureAt f ((pl.sTrig b k d + 1) * m.devBlockSize none - 1)
            ≤ d.captureAt f ((s + 2) * m.devBlockSize none - 1) := by
          refine hsm_d.le_iff_le.1 ?_
          rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
          have hidx : (pl.sTrig b k d + 1) * m.devBlockSize none - 1
              ≤ (s + 2) * m.devBlockSize none - 1 :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
          linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
        unfold WifiArqPlan.sTrig at hcap_mono
        have hsimp : blockCountAtM f d (pl.gridTime b k d - pl.D_trig) - 1 + 1
            = blockCountAtM f d (pl.gridTime b k d - pl.D_trig) := by omega
        rw [hsimp] at hcap_mono hpred
        unfold blkHi1 at hlag
        linarith
      · have hbc0 : blockCountAtM f d (pl.gridTime b k d - pl.D_trig) = 0 := by omega
        have hlt_cap0 : pl.gridTime b k d - pl.D_trig
            < d.captureAt f (1 * m.devBlockSize none) := by
          by_contra hge; push Not at hge
          have hdr := hsm_d.monotone hge
          rw [deviceReading_captureAt hd] at hdr
          have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by
            exact_mod_cast m.devBlockSize_pos none
          have h1 : (1 : ℝ) ≤ (d.deviceReading f none (pl.gridTime b k d - pl.D_trig)
              - d.deviceReading f none (d.timeOf f m.sender f.captureStart)) * m.rate
              / (m.devBlockSize none : ℝ) := by
            rw [le_div_iff₀ hbs, one_mul]
            have := (div_le_iff₀ m.rate_pos).1 (show ((1 * m.devBlockSize none : ℕ) : ℝ) / m.rate
                ≤ d.deviceReading f none (pl.gridTime b k d - pl.D_trig)
                  - d.deviceReading f none (d.timeOf f m.sender f.captureStart) by linarith)
            push_cast at this; linarith
          have hfl : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) := by
            unfold blockCountAtM
            rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
            exact Nat.le_floor (by simpa using h1)
          omega
        have hcap_mono : d.captureAt f (1 * m.devBlockSize none)
            ≤ d.captureAt f ((s + 2) * m.devBlockSize none - 1) := by
          refine hsm_d.le_iff_le.1 ?_
          rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
          have hbs := m.devBlockSize_pos none
          have hidx : 1 * m.devBlockSize none ≤ (s + 2) * m.devBlockSize none - 1 := by
            have h2 : 2 * m.devBlockSize none ≤ (s + 2) * m.devBlockSize none :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
        have hblk_nn : 0 ≤ blkHi1 m :=
          mul_nonneg (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le)
        linarith
    have hread_le := hsm_j.monotone hlow_t
    have hread_grid : d.reading f j (pl.gridTime b (k - (trigLagTicks pl : ℤ)) d)
        = (((pl.z0 b d + k - (trigLagTicks pl : ℤ) : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime
      rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
      congr 1; push_cast; ring
    rw [hread_grid] at hread_le
    unfold WifiArqPlan.nextGrid
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    exact Int.le_ceil_iff.2 (by
      have h1 : (((pl.z0 b d + k - (trigLagTicks pl : ℤ) : ℤ) : ℝ))
          ≤ d.reading f j (d.captureAt f ((s + 2) * m.devBlockSize none - 1)
              + splitPart d m.sender j * f.roundTrip m.sender j) / p.tick :=
        (le_div_iff₀ su.htick).2 hread_le
      push_cast at h1 ⊢; linarith)
  · -- Upper bound: `s < sTrig(k + 1)` gives `cap((s+1)*bs - 1) ≤ u_{k+1} - D_trig`, so
    -- `cap((s+2)*bs - 1) + sp*rtt ≤ u_{k+1}`.
    have hbc_ge : 1 ≤ blockCountAtM f d (pl.gridTime b (k + 1) d - pl.D_trig) := by
      unfold WifiArqPlan.sTrig at hs_hi; omega
    have hpred := (blockCountAtM_pred_bounds hd hbc_ge).1
    have hcap_le : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        ≤ pl.gridTime b (k + 1) d - pl.D_trig := by
      refine le_trans (hsm_d.le_iff_le.1 ?_) hpred
      rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      have hidx : (s + 1) * m.devBlockSize none - 1
          ≤ (blockCountAtM f d (pl.gridTime b (k + 1) d - pl.D_trig) - 1 + 1)
              * m.devBlockSize none - 1 :=
        Nat.sub_le_sub_right
          (Nat.mul_le_mul_right _ (by unfold WifiArqPlan.sTrig at hs_hi; omega)) 1
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
    have hs1 : s + 1 - s = 1 := by omega
    rw [hs1, Nat.cast_one, one_mul] at hcd
    have h2 : s + 1 + 1 = s + 2 := by omega
    rw [h2] at hcd
    have hle_u : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
        + splitPart d m.sender j * f.roundTrip m.sender j ≤ pl.gridTime b (k + 1) d := by
      unfold blkHi at hblk_trig; linarith
    unfold WifiArqPlan.nextGrid
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    refine Int.ceil_le.2 ((div_le_iff₀ su.htick).2 ?_)
    have hread_u : d.reading f j (pl.gridTime b (k + 1) d)
        = (((pl.z0 b d + k + 1 : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime
      rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
      congr 1; push_cast; ring
    rw [← hread_u]; exact hsm_j.monotone hle_u

/-- **Deterministic bound on the `q_skip` low-slot Lindley channel (`realLindley_qLow_le`):**
over ANY horizon `K_eff`, if `qLowArr n` counts blocks in `QLoss(k_n + 1) \ QLoss(k_n)` with
`slotOf s < q_skip` (`k_n = -K_eff + n`), then for `c_low := (q_skip : ℝ) ≤ B`,
`realLindley 0 (q_skip : ℝ) B (fun _ => True) qLowArr K_eff ≤ q_skip * (trigLagTicks pl + 2)`. -/
theorem realLindley_qLow_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start K_eff q_skip : ℕ}
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    {B : ℝ} (hq_le_B : (q_skip : ℝ) ≤ B) :
    let qLowArr : ℕ → ℝ := fun n =>
      let k : ℤ := -(K_eff : ℤ) + (n : ℤ)
      (((QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
          \ QLoss pl w la W_cut W_rx W_own_lp b K_start d k).filter
            fun s => pl.slotOf s d < q_skip).card : ℝ)
    realLindley 0 (q_skip : ℝ) B (fun _ => True) qLowArr K_eff
      ≤ (q_skip : ℝ) * ((trigLagTicks pl + 2 : ℕ) : ℝ) := by
  classical
  intro qLowArr
  have hXnn : ∀ n, 0 ≤ qLowArr n := fun n => Nat.cast_nonneg _
  have hsum_ico : ∀ a c : ℕ, a ≤ c →
      ∑ n ∈ Finset.Ico a c, qLowArr n
        ≤ (q_skip : ℝ) * (((c - a) + trigLagTicks pl + 1 : ℕ) : ℝ) := by
    intro a c hac
    let Sset : ℕ → Finset ℕ := fun n =>
      let k : ℤ := -(K_eff : ℤ) + (n : ℤ)
      (QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
        \ QLoss pl w la W_cut W_rx W_own_lp b K_start d k).filter fun s => pl.slotOf s d < q_skip
    have hdisj : Set.PairwiseDisjoint (Finset.Ico a c : Set ℕ) Sset := by
      intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.2 fun s hs1 hs2 => ?_
      have h1 := Finset.mem_sdiff.1 (Finset.mem_filter.1 hs1).1
      have h2 := Finset.mem_sdiff.1 (Finset.mem_filter.1 hs2).1
      have hA1 := (Finset.mem_filter.1 h1.1).1
      have hA2 := (Finset.mem_filter.1 h2.1).1
      have hloss := (Finset.mem_filter.1 h1.1).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid : s ∈ QAlive pl w la b d (pl.z0 b d + (-(K_eff : ℤ) + (n₂ : ℤ))) :=
          QAlive_interval pl su.htick hd (z₁ := pl.z0 b d + (-(K_eff : ℤ) + (n₁ : ℤ) + 1))
            (z₂ := pl.z0 b d + (-(K_eff : ℤ) + (n₂ : ℤ)))
            (z₃ := pl.z0 b d + (-(K_eff : ℤ) + (n₂ : ℤ) + 1))
            (by omega) (by omega) hA1 hA2
        exact h2.2 (Finset.mem_filter.2 ⟨hmid, hloss⟩)
      · have hmid : s ∈ QAlive pl w la b d (pl.z0 b d + (-(K_eff : ℤ) + (n₁ : ℤ))) :=
          QAlive_interval pl su.htick hd (z₁ := pl.z0 b d + (-(K_eff : ℤ) + (n₂ : ℤ) + 1))
            (z₂ := pl.z0 b d + (-(K_eff : ℤ) + (n₁ : ℤ)))
            (z₃ := pl.z0 b d + (-(K_eff : ℤ) + (n₁ : ℤ) + 1))
            (by omega) (by omega) hA2 hA1
        exact h1.2 (Finset.mem_filter.2 ⟨hmid, hloss⟩)
    let U := (Finset.Ico a c).biUnion Sset
    have hsum_eq : ∑ n ∈ Finset.Ico a c, (Sset n).card = U.card :=
      (Finset.card_biUnion fun n₁ hn₁ n₂ hn₂ hne => hdisj hn₁ hn₂ hne).symm
    -- Inject `U` into `Ico (z_0 - K_eff + a - trigLagTicks) (z_0 - K_eff + c + 1) × range q_skip`!
    let kLo : ℤ := pl.z0 b d + (-(K_eff : ℤ) + (a : ℤ)) - (trigLagTicks pl : ℤ)
    let kHi : ℤ := pl.z0 b d + (-(K_eff : ℤ) + (c : ℤ)) + 1
    let target := Finset.Ico kLo kHi ×ˢ Finset.range q_skip
    let g : ℕ → ℤ × ℕ := fun s => (pl.nextGrid s d, pl.slotOf s d)
    have hsub : U.image g ⊆ target := by
      intro y hy
      obtain ⟨s, hsU, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n, hn, hsSn⟩ := Finset.mem_biUnion.1 hsU
      obtain ⟨hsDiff, hslot⟩ := Finset.mem_filter.1 hsSn
      have hst := (qLoss_dirty_step pl su.htick hd (-(K_eff : ℤ) + (n : ℤ))).2 s hsDiff
      have hng := nextGrid_bounds_of_sTrig_Ico pl su hd hsh hblk_trig hst.2.1 hst.2.2.1
      have ha_le : (a : ℤ) ≤ (n : ℤ) := by exact_mod_cast (Finset.mem_Ico.1 hn).1
      have hn_lt : (n : ℤ) + 1 ≤ (c : ℤ) := by exact_mod_cast (Finset.mem_Ico.1 hn).2
      exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨by dsimp only [kLo, g]; omega,
        by dsimp only [kHi, g]; omega⟩, Finset.mem_range.2 hslot⟩
    have hinj : Set.InjOn g (U : Set ℕ) := fun s₁ _ s₂ _ heq => by
      have hng : pl.nextGrid s₁ d = pl.nextGrid s₂ d := congrArg Prod.fst heq
      have hsl : pl.slotOf s₁ d = pl.slotOf s₂ d := congrArg Prod.snd heq
      have hprop := (pl.slotOf_props su.htick su.hj hd hsh).2.1
      rcases lt_trichotomy s₁ s₂ with hlt | h | hgt
      · have := hprop s₁ s₂ hlt hng; omega
      · exact h
      · have := hprop s₂ s₁ hgt hng.symm; omega
    have hU_le : U.card ≤ q_skip * ((c - a) + trigLagTicks pl + 1) := by
      calc U.card = (U.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ target.card := Finset.card_le_card hsub
        _ = (Finset.Ico kLo kHi).card * (Finset.range q_skip).card := Finset.card_product _ _
        _ = (kHi - kLo).toNat * q_skip := by rw [Int.card_Ico, Finset.card_range]
        _ = q_skip * ((c - a) + trigLagTicks pl + 1) := by
            have : (kHi - kLo).toNat = (c - a) + trigLagTicks pl + 1 := by
              dsimp only [kLo, kHi]; omega
            rw [this, mul_comm]
    have hsum_cast : ∑ n ∈ Finset.Ico a c, qLowArr n = (U.card : ℝ) := by
      rw [← hsum_eq, Nat.cast_sum]
    rw [hsum_cast]
    exact_mod_cast hU_le
  rcases realLindley_unroll (A₀ := 0) le_rfl (Nat.cast_nonneg q_skip) hq_le_B (fun _ => True)
      hXnn K_eff with h0 | hfull | ⟨m_s, hm1, hmle, hpart⟩
  · rw [h0]; positivity
  · dsimp only at hfull
    simp only [↓reduceIte, zero_add, ← Nat.Ico_zero_eq_range] at hfull
    have hb := hsum_ico 0 K_eff (Nat.zero_le _)
    rw [Nat.sub_zero] at hb
    have : (((K_eff + trigLagTicks pl + 1 : ℕ) : ℝ))
        = (K_eff : ℝ) + ((trigLagTicks pl + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this] at hb
    have h2 : ((trigLagTicks pl + 1 : ℕ) : ℝ) ≤ ((trigLagTicks pl + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) q_skip]
  · dsimp only at hpart
    simp only [↓reduceIte, zero_add] at hpart
    have hb := hsum_ico (K_eff - m_s) K_eff (Nat.sub_le _ _)
    have hsub : K_eff - (K_eff - m_s) = m_s := by omega
    rw [hsub] at hb
    have hcast : ((m_s + trigLagTicks pl + 1 : ℕ) : ℝ)
        = ((m_s - 1 : ℕ) : ℝ) + ((trigLagTicks pl + 2 : ℕ) : ℝ) := by
      have : m_s + trigLagTicks pl + 1 = (m_s - 1) + (trigLagTicks pl + 2) := by omega
      rw [this]; push_cast; ring
    rw [hcast] at hb
    nlinarith [Nat.cast_nonneg (α := ℝ) q_skip]

end DeterministicQSkip

end Unisono.Solutions.Adaptive

/-! ## Section 3 — Exact I.I.D. Difference Decomposition for `EvRevDiff` & Centered Peeling -/
