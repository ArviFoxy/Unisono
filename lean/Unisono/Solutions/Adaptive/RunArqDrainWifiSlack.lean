/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWifiLossU
public import Unisono.Solutions.Adaptive.RunArqDrainWifiMaster

/-!
# Slack Wi-Fi ARQ Conservation, `QAlive` Lindley Recursion, and Piece-0 Checkpoints

Upgrades the deterministic Wi-Fi / hybrid / asymmetric conservation layer with four exact
structural improvements:

* **Section 1 — `QAlive`, exact complementarity, and Piece-0 checkpoints:**
  defines `QAlive pl w la b d z` (older blocks `s < b` alive before `u_z` and still fresh in the
  sender's cache at some step `≥ u_z`), proves `{z | s ∈ QAlive z}` is a contiguous interval of
  `ℤ`, and proves exact complementarity at `z_0`: when `(QAlive z_0).card < p.arqBatchCap`
  (**Piece 0**), every post-`b` paced feedback step with `b ∈ miss` either emits `b` or has `b`
  on cooldown, forcing every checkpoint `j < m` to fail `Loss_j ∨ Del_j`.
* **Section 2 — Slack parameters and clean-tick predicates:**
  separates `T_pre` (`IsCleanTickPreSlack`, with `W_cd_pre = exp(tol) * p.retxCooldown` and
  `rtt + D_rev_jit_pre + D_fwd_jit_pre < t34_lo`) from `T_post` (`IsCleanTickPostSlack`, with
  **zero `W_cd`** on delay episodes, **zero per-tick `sTrig` checks**, and forward delay slack
  `D_f` on `linkPaused` and delay-only `mediumStorm`).
* **Section 3 — Exact 1-step Lindley recursion on `QAlive` (`qAlive_lindley_step`):**
  for every pre-`0` tick `k < 0`, proves
  `A(k + 1) ≤ (A(k) - C(k)) + U_step(k) + W_emit(k) + onCool_Q(k)`,
  eliminating any `Q_th` initial offset or `k_busy = 0` gap.
* **Section 4 — Slack `T_post` conservation (`wifi_post_conservation_slack`):**
  combines `arq_backFwd_conservation` on `[k_start, K_L)` with `U := QAlive z_0`, `D_f` slack on
  `lpF`/`ms0`, zero `W_cd` on delay episodes (via `backlogM_add_mono`), and `EvRevPos` over
  `Ico (k_start - 3) K_L` (zero `+ 3 * B` boundary slack).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `QAlive`, Exact Complementarity, and Piece-0 Checkpoints -/

section QAliveAndPiece0

variable {H : Type} {R : ℕ} [DecidableEq H]

open Classical in
/-- Older blocks `s < b` alive strictly before receiver grid time `u_z` that remain fresh in
`m.sender`'s cache at some step `n_f` with `eventTime n_f ≥ u_z`. Using strict `< u_z` avoids all
equal-timestamp tie-breaking edge cases while maintaining exact complementarity at `z_0` and
exact 1-step Lindley monotonicity across `z - 1 → z`. -/
def QAlive {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R)
    (z : ℤ) : Finset ℕ := by
  classical
  let cfg := ToldConfig.ofTold m
  let uz := d.timeOfM f j ((z : ℝ) * p.tick)
  exact (Finset.range b).filter fun s =>
    s < pl.sTrig b (z - pl.z0 b d) d
    ∧ (¬ ∀ x ∈ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock),
          ∃ n', (adaptiveCodedSolution cfg p).eventTime w la n' < uz
            ∧ x ∈ ((adaptiveCodedSolution cfg p).states w la (n' + 1)).held j)
    ∧ (∀ n, (adaptiveCodedSolution cfg p).eventTime w la n < uz →
          ∀ M, (hostAt cfg p w la n j).rxMax = some M → M < s + (p.cacheCap - 1))
    ∧ (∃ n_f, uz ≤ (adaptiveCodedSolution cfg p).eventTime w la n_f
          ∧ ∃ e ∈ (hostAt cfg p w la n_f m.sender).cache,
              e.1 = s
              ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_f)
                  - e.2.2.1 ≤ p.maxLat)

omit [DecidableEq H] in
/-- Monotonicity of `pl.sTrig b k d` in `k : ℤ`. -/
theorem sTrig_mono {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) :
    pl.sTrig b k₁ d ≤ pl.sTrig b k₂ d := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_cases hpos : 1 ≤ blockCountAtM f d (pl.gridTime b k₁ d - pl.D_trig)
    · exact (sTrig_strictMono_of_pos pl htick hd hlt hpos).le
    · have h0 : blockCountAtM f d (pl.gridTime b k₁ d - pl.D_trig) = 0 := by omega
      unfold WifiArqPlan.sTrig; rw [h0]; exact Nat.zero_le _

/-- Interval property of `QAlive`: if `z₁ ≤ z₂ ≤ z₃` and `s ∈ QAlive z₁ ∩ QAlive z₃`, then
`s ∈ QAlive z₂`. Consequently, the entry sets `QAlive(z) \ QAlive(z - 1)` are pairwise disjoint
across all `z : ℤ`. -/
theorem QAlive_interval {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hd : d.Regular f) {z₁ z₂ z₃ : ℤ} (h12 : z₁ ≤ z₂) (h23 : z₂ ≤ z₃)
    {s : ℕ} (hs1 : s ∈ QAlive pl w la b d z₁) (hs3 : s ∈ QAlive pl w la b d z₃) :
    s ∈ QAlive pl w la b d z₂ := by
  classical
  obtain ⟨hrng, hst1, -, -, -⟩ := Finset.mem_filter.1 hs1
  obtain ⟨-, -, hnh3, hrx3, ⟨n_f, hnf_ge, e, he_mem, he1, hlat⟩⟩ := Finset.mem_filter.1 hs3
  have hu23 : d.timeOfM f j ((z₂ : ℝ) * p.tick) ≤ d.timeOfM f j ((z₃ : ℝ) * p.tick) := by
    have hstep := (pl.gridTime_diff_bounds htick hd b
      (k₁ := z₂ - pl.z0 b d) (k₂ := z₃ - pl.z0 b d) (by omega)).1
    have hnn : 0 ≤ (((z₃ - pl.z0 b d) - (z₂ - pl.z0 b d) : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (z₃ - pl.z0 b d) - (z₂ - pl.z0 b d)))
        (mul_pos (Real.exp_pos _) htick).le
    have heq2 : pl.gridTime b (z₂ - pl.z0 b d) d = d.timeOfM f j ((z₂ : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
    have heq3 : pl.gridTime b (z₃ - pl.z0 b d) d = d.timeOfM f j ((z₃ : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
    linarith
  refine Finset.mem_filter.2 ⟨hrng, lt_of_lt_of_le hst1 (sTrig_mono pl htick hd (by omega)), ?_, ?_,
    ⟨n_f, hu23.trans hnf_ge, e, he_mem, he1, hlat⟩⟩
  · intro hheld2
    refine hnh3 fun x hx => ?_
    obtain ⟨n', ht', hh'⟩ := hheld2 x hx
    exact ⟨n', lt_of_lt_of_le ht' hu23, hh'⟩
  · exact fun n hn M hM => hrx3 n (lt_of_lt_of_le hn hu23) M hM

/-- `QAlive` is empty whenever `pl.sTrig b (z - pl.z0 b d) d = 0`. -/
theorem QAlive_empty_of_sTrig_zero {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    {z : ℤ} (h0 : pl.sTrig b (z - pl.z0 b d) d = 0) :
    QAlive pl w la b d z = ∅ := by
  classical
  ext s; simp only [QAlive, Finset.mem_filter, Finset.notMem_empty, iff_false]
  intro h; have := h.2.1; rw [h0] at this; omega

/-- Every block `s < b` in `miss` at a post-`b` timer step `n_fb` (`eventTime n_fb = u_k`, `k ≥ 0`)
that is fresh in `m.sender`'s cache at some step `n` with `u_k ≤ eventTime n` belongs to
`QAlive pl w la b d (pl.z0 b d)`. -/
theorem mem_QAlive_z0_of_post_elig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+}
    {b : ℕ} {d : Draw H R} (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {k : ℤ} (hk0 : 0 ≤ k)
    {n_fb n s : ℕ} (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hn_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (hs_lt : s < b) (hs_miss : s ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hs_cache : ∃ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache,
      e.1 = s
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - e.2.2.1 ≤ p.maxLat) :
    s ∈ QAlive pl w la b d (pl.z0 b d) := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hu0_eq : d.timeOfM f j ((pl.z0 b d : ℝ) * p.tick) = pl.gridTime b 0 d := by
    unfold WifiArqPlan.gridTime; simp
  have hu0_le : pl.gridTime b 0 d ≤ pl.gridTime b k d := by
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := 0) (k₂ := k) hk0).1
    have hnn : 0 ≤ ((k - 0 : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 0))
        (mul_pos (Real.exp_pos _) su.htick).le
    linarith
  have hst0 : b < pl.sTrig b 0 d := (sTrig_gt_b_of_ge_neg_one pl su.htick hd (by omega)).2
  have hnot_held_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j :=
    mem_missing_imp_not_held_step cfg p w la hR.sender hcb_pos su.hj n_fb hs_miss
  obtain ⟨M_fb, hM_fb, -, hM_lt⟩ := missing_within_nonSender cfg p w la su.hj n_fb s hs_miss
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_lt, ?_, ?_, ?_,
    ⟨n, by rw [hu0_eq]; exact hu0_le.trans hn_lo, hs_cache⟩⟩
  · rw [sub_self]; exact lt_trans hs_lt hst0
  · intro hheld0
    refine hnot_held_fb fun x hx => ?_
    obtain ⟨n', ht', hh'⟩ := hheld0 x hx
    have hlt_fb : n' < n_fb := by
      by_contra hge
      have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      rw [hu0_eq] at ht'; rw [hfb_time] at h1; linarith
    exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j
      (Nat.succ_le_of_lt hlt_fb) hh'
  · intro n' hn' M' hM'
    have hlt_fb : n' < n_fb := by
      by_contra hge
      have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      rw [hu0_eq] at hn'; rw [hfb_time] at h1; linarith
    obtain ⟨M₂, hM₂, hle_M⟩ := rxMax_mono_nonSender cfg p w la su.hj hlt_fb.le hM'
    rw [hM_fb] at hM₂; cases hM₂; omega

/-- Helper: `answersBefore` counts only distinct elements `s < b` in `miss` that are fresh in
`st.cache`, so `answersBefore ≤ elig.card`. -/
theorem answersBefore_le_elig_card (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (origin : H) (now : ℝ) (miss : List ℕ) (b : ℕ) (hb : b ∈ miss) :
    let elig : Finset ℕ := miss.toFinset.filter fun s => s < b ∧
      ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
    answersBefore cfg p st origin now miss b ≤ elig.card := by
  classical
  intro elig
  set q := retransmissionQueue st origin miss
  set pref := q.take (q.idxOf b)
  have hq_nd : q.Nodup := nodup_sortNat (List.nodup_dedup miss)
  have hq_pw : q.Pairwise (· < ·) := pairwise_lt_retransmissionQueue st origin miss
  have hnd : pref.Nodup := (List.take_sublist _ _).nodup hq_nd
  have hb_mem : b ∈ q := by
    change b ∈ sortNat miss.dedup; rwa [mem_sortNat, List.mem_dedup]
  have hpref_lt : ∀ s ∈ pref, s < b := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have hi_idx : i < q.idxOf b := by
      have hlen : pref.length = min (q.idxOf b) q.length := List.length_take
      omega
    have hi_q : i < q.length := by
      have hlen : pref.length = min (q.idxOf b) q.length := List.length_take
      omega
    have hget_eq : pref[i] = q[i] := List.getElem_take
    rw [hget_eq]
    have hidx_lt : q.idxOf b < q.length := List.idxOf_lt_length_of_mem hb_mem
    have hb_eq : q[q.idxOf b] = b := List.getElem_idxOf hidx_lt
    rw [← hb_eq]
    exact List.pairwise_iff_getElem.1 hq_pw i (q.idxOf b) hi_q hidx_lt hi_idx
  have hfold : ∀ (l : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
      (l.foldl (retransmissionStep cfg p st origin now) acc).1.length
        ≤ acc.1.length + (l.filter fun s =>
            decide (∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons u l ih =>
      intro acc
      rw [List.foldl_cons, List.filter_cons]
      have h1 := ih (retransmissionStep cfg p st origin now acc u)
      set acc' := retransmissionStep cfg p st origin now acc u with hacc'
      have hstep_le : acc'.1.length
          ≤ acc.1.length + (if decide (∃ e ∈ st.cache, e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat)
              then 1 else 0) := by
        rw [hacc']; unfold retransmissionStep
        by_cases hc : acc.1.length < p.arqBatchCap
            ∧ (!onRetxCooldown p.retxCooldown acc.2 now u) = true
        · rw [ite_eq_left hc]
          cases hfind : st.cache.find? fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) with
          | none => split_ifs <;> simp
          | some e =>
            have hdec := List.find?_some hfind
            obtain ⟨he1, hlat⟩ := of_decide_eq_true hdec
            have hmem := List.mem_of_find?_eq_some hfind
            have htrue : decide (∃ e ∈ st.cache, e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) = true :=
              decide_eq_true ⟨e, hmem, he1, hlat⟩
            rw [htrue]; simp
        · rw [ite_eq_right hc]; split_ifs <;> omega
      by_cases hdu : decide (∃ e ∈ st.cache, e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) = true
      · simp only [hdu, ↓reduceIte, List.length_cons] at hstep_le ⊢; omega
      · have hdu' : decide (∃ e ∈ st.cache, e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat) = false :=
          Bool.eq_false_iff.2 hdu
        simp only [hdu', Bool.false_eq_true, ↓reduceIte] at hstep_le ⊢; omega
  have h1 := hfold pref ([], st.lastRetx origin)
  have hcard : (pref.filter fun s =>
      decide (∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).length ≤ elig.card := by
    have hnd_f : (pref.filter fun s =>
        decide (∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat)).Nodup :=
      List.filter_sublist.nodup hnd
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨hsp, hdec⟩ := List.mem_filter.1 (List.mem_toFinset.1 hs)
    have hsq : s ∈ q := (List.take_sublist _ _).subset hsp
    have hsm : s ∈ miss := by
      rwa [show q = sortNat miss.dedup from rfl, mem_sortNat, List.mem_dedup] at hsq
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hsm, hpref_lt s hsp, of_decide_eq_true hdec⟩
  unfold answersBefore
  change (pref.foldl (retransmissionStep cfg p st origin now) ([], st.lastRetx origin)).1.length
    ≤ elig.card
  rw [List.length_nil, zero_add] at h1
  exact h1.trans hcard

/-- **Piece-0 core emission step (`post_emits_b_or_onCooldown_of_QAlive_lt`):**
when `(QAlive pl w la b d (pl.z0 b d)).card < p.arqBatchCap`, at ANY post-`b` paced feedback step
`n` handling `miss = (hostAt ... n_fb j).missing` (`eventTime n_fb = u_k`, `k ≥ 0`,
`u_k ≤ eventTime n`) with `b ∈ miss` and `b` fresh in `cache`, EITHER `b` is emitted at step `n` OR `b` is already on
`retxCooldown` at step `n`. -/
theorem post_emits_b_or_onCooldown_of_QAlive_lt {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hQ_lt : (QAlive pl w la b d (pl.z0 b d)).card < p.arqBatchCap)
    {k : ℤ} (hk0 : 0 ≤ k) {n_fb n ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hn_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (hmiss_eq : miss = (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hat : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la n m.sender) j
      ((w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
        = true)
    (hb_miss : b ∈ miss)
    (hb_cache : ∃ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache,
      e.1 = b
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - e.2.2.1 ≤ p.maxLat) :
    let cfg := ToldConfig.ofTold m
    onRetxCooldown p.retxCooldown ((hostAt cfg p w la n cfg.sender).lastRetx j)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) b = true
      ∨ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
  classical
  let cfg := ToldConfig.ofTold m
  set st := hostAt cfg p w la n cfg.sender
  set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  by_cases hcd : onRetxCooldown p.retxCooldown (st.lastRetx j) now b = true
  · exact Or.inl hcd
  · right
    have hcool_f : onRetxCooldown p.retxCooldown (st.lastRetx j) now b = false :=
      Bool.eq_false_iff.2 hcd
    let elig : Finset ℕ := miss.toFinset.filter fun s => s < b ∧
      ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
    have helig_sub : elig ⊆ QAlive pl w la b d (pl.z0 b d) := by
      intro s hs
      obtain ⟨hsm, hs_lt, hs_cache⟩ := Finset.mem_filter.1 hs
      exact mem_QAlive_z0_of_post_elig pl su hR hk0 hfb_time hn_lo hs_lt
        (hmiss_eq ▸ List.mem_toFinset.1 hsm) hs_cache
    have hans_lt : answersBefore cfg p st j now miss b < p.arqBatchCap :=
      lt_of_le_of_lt ((answersBefore_le_elig_card cfg p st j now miss b hb_miss).trans
        (Finset.card_le_card helig_sub)) hQ_lt
    have hwin : 0 ≤ cfg.rateBound := by linarith [su.htick, su.hpace_win]
    have hroom := always_hasRoom_audioRetx cfg p su.htick hwin w la j n now hpaced le_rfl
      su.hmsg_retx su.hfr_retx
    have hroom' : HasRoom cfg p st.log now .audioRetx j
        (answersBefore cfg p st j now miss b + 1)
        ((answersBefore cfg p st j now miss b + 1) * cfg.capBlock) :=
      ⟨(Nat.add_le_add_left hans_lt _).trans hroom.1,
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hans_lt) _).trans hroom.2⟩
    obtain ⟨msg, hsend⟩ := retransmission_sent (brought := br.sort (· ≤ ·)) (stamp := stp)
      hb_miss hb_cache hcool_f hpaced hans_lt hroom'
    refine ⟨msg, ?_⟩
    change (j, msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n m.sender
    rw [sendsAt_adaptive cfg p w la hat]
    exact List.mem_map.2 ⟨_, hsend, rfl⟩

/-- **Piece-0 single ARQ checkpoint failure (`piece0_checkpoint_fails`):**
under `(QAlive z_0).card < p.arqBatchCap` and `¬ blockHeldAt b (tCap b + L)`, at ANY post-`b`
tick `k ≥ 0` (`k < pl.K_L`) where a trigger `s_t > b` arrived before `u_k`, feedback at `u_k`
was not lost and arrived at step `m_k` within `[u_k, u_k + pl.D_rev]`, and `m_k` is paced
(`arqPaced = true`), there exists a retransmission step `n_b ≤ m_k` of block `b` with
`u_k - exp(tol) * p.retxCooldown ≤ eventTime n_b ≤ u_k + pl.D_rev` whose `.audioRetx` packet
either is **lost** (`d.lost`) or arrives **strictly after** `pl.tCap b d + L`. -/
theorem piece0_checkpoint_fails [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (su : WifiRunSetup m f p j) {w : World H R}
    {la : ℕ+} {b : ℕ} {d : Draw H R} (hB : Builds m f d w)
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hkept_b : w.source.brings b ≠ [])
    (horig_b : CaptureOrigin m w p.devWin pl.e_orig b)
    (hQ_lt : (QAlive pl w la b d (pl.z0 b d)).card < p.arqBatchCap)
    {k : ℤ} (hk0 : 0 ≤ k) (hk_hi : k < (pl.K_L : ℤ))
    (hb_hand : w.source.handed b < pl.gridTime b k d)
    {n_fb m_k ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hm_lo : pl.gridTime b k d
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)
    (hm_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + pl.D_rev)
    (hmiss_eq : miss = (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hb_miss : b ∈ miss)
    (hat : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m_k m.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la m_k m.sender) j
      ((w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
        = true) :
    let cfg := ToldConfig.ofTold m
    ∃ n_b ≤ m_k, ∃ l msg,
      pl.gridTime b k d - Real.exp m.clockTolerance * p.retxCooldown
        ≤ (adaptiveCodedSolution cfg p).eventTime w la n_b
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_b ≤ pl.gridTime b k d + pl.D_rev
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_b)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_b l)
          ∨ pl.tCap b d + L < d.observed f m.sender j
              ((adaptiveCodedSolution cfg p).eventTime w la n_b)
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_b l)) := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hfit := gridTime_post_fit pl su.htick (b := b) hd hk_hi
  have hm_le_L : (adaptiveCodedSolution cfg p).eventTime w la m_k ≤ pl.tCap b d + L := by
    linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
  have hb_cache := b_mem_cache_fresh_at pl su.hcap hB hR hkept_b horig_b (n := m_k)
    (lt_of_lt_of_le hb_hand hm_lo) hm_le_L
  have hex_nb : ∃ n_b ≤ m_k, ∃ msg,
      (j, msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender
      ∧ msg.lane = .audioRetx
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k)
          - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown := by
    rcases post_emits_b_or_onCooldown_of_QAlive_lt pl su hR hQ_lt hk0 hfb_time hm_lo hmiss_eq
      hat hpaced hb_miss hb_cache with hcd | ⟨msg, hsend⟩
    · obtain ⟨n_b, hnb_lt, msg, hsend, hlane, hdt⟩ := onRetxCooldown_imp_retx_sent su hcd
      exact ⟨n_b, hnb_lt.le, msg, hsend, hlane, hdt⟩
    · exact ⟨m_k, le_rfl, msg, hsend, feedback_send_imp_audioRetx cfg p w la hat hsend,
        by linarith [su.hcd_pos]⟩
  obtain ⟨n_b, hnb_le, msg, hsend, hlane, hdt_r⟩ := hex_nb
  obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
  have hnb_mono := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_le
  have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hnb_mono).1
  rw [← hR.clock, ← hR.clock] at hclk
  have hdt_real : (adaptiveCodedSolution cfg p).eventTime w la m_k
      - (adaptiveCodedSolution cfg p).eventTime w la n_b
      ≤ Real.exp m.clockTolerance * p.retxCooldown := by
    have hmul := mul_le_mul_of_nonneg_left (hclk.trans hdt_r) (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  refine ⟨n_b, hnb_le, l, msg, by linarith, by linarith, hget, hlane, ?_⟩
  by_cases hlost : d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_b)
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_b l)
  · exact Or.inl hlost
  · right
    by_contra hle; push Not at hle
    have hdel : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_b)
        (((adaptiveCodedSolution cfg p).states w la n_b).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender) l j)
        = some (d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_b)
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_b l)) := by
      rw [hR.deliver]; unfold Draw.delivery
      have hnl' : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          (((adaptiveCodedSolution cfg p).states w la n_b).sentCount m.sender j
            + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender) l j) := hlost
      simp only [hnl', ↓reduceIte]; rfl
    obtain ⟨msg_in, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
      inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
    have hneeds : (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))).needs (b % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_b + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n_b (List.mem_of_getElem? hget)
    have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
        (b % (p.fecK : ℕ))).authorize
        (((adaptiveCodedSolution cfg p).states w la (n_b + 1)).held m.sender)
        = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)) := by
      unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
    dsimp only at hmsg_cont; dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
    obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
      inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
    have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
      p.fecK cfg.capBlock b n_a q_a msg_in (b % (p.fecK : ℕ)) he_a hq_a
      (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
    rw [hmsg_dest] at hsub
    refine hnot_held fun x hx => ⟨n_a, by linarith, ?_⟩
    rw [← capBlock_ofTold m] at hx; exact hsub hx

/-- Pure finite-checkpoint dichotomy: if every checkpoint `j < m` fails `Loss j ∨ Del j`, then
either every checkpoint fails `Loss`, or there is a first checkpoint `k < m` that fails `Del`
while all earlier checkpoints `j < k` fail `Loss`. -/
theorem all_or_first_del {m : ℕ} {Loss Del : ℕ → Prop}
    (h : ∀ j < m, Loss j ∨ Del j) :
    (∀ j < m, Loss j) ∨ ∃ k < m, (∀ j < k, Loss j) ∧ Del k := by
  induction m with
  | zero => exact Or.inl fun _ hj => absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    rcases ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) with hall | ⟨k, hk, hpre, hdel⟩
    · rcases h m (Nat.lt_succ_self m) with hLm | hDm
      · exact Or.inl fun j hj =>
          (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hall j) (fun heq => heq ▸ hLm)
      · exact Or.inr ⟨m, Nat.lt_succ_self m, hall, hDm⟩
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hpre, hdel⟩

end QAliveAndPiece0

/-! ## Section 2 — Slack Parameters and Clean-Tick Predicates (`T_pre` vs `T_post`) -/

section SlackPredicates

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Slack timing parameters for the upgraded Wi-Fi conservation layer:
* `D_f`: forward delay slack absorbed by `lpF` and delay-only `ms0` on `T_post` (`0 ≤ D_f`).
* `D_rev_jit_pre`, `D_fwd_jit_pre`: jitter budgets on `T_pre` satisfying
  `rtt + D_rev_jit_pre + D_fwd_jit_pre < exp(-tol) * (3 * tick / 4)` so every clean older
  retransmission sent before `m_k` arrives strictly before `u_k` (via `d.split_swap`).
* `W_cut`, `W_rx`, `W_own_lp`: loss-only `U` parameters for `block_lossOnly_at_clean_tick`. -/
structure WifiSlackParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) where
  D_f : ℝ
  hD_f_nn : 0 ≤ D_f
  hD_f_le_D_fwd : D_f + f.roundTrip m.sender j ≤ pl.D_fwd
  hKL_fit_slack :
    Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate) + pl.D_trig
      + ((pl.K_L + 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick)
      + pl.D_rev + D_f + f.roundTrip m.sender j + pl.D_red_b + pl.D_hpj_b ≤ L
  D_rev_jit_pre : ℝ
  hD_rev_jit_nn : 0 ≤ D_rev_jit_pre
  D_fwd_jit_pre : ℝ
  hD_fwd_jit_nn : 0 ≤ D_fwd_jit_pre
  hpre_rtt_fit :
    f.roundTrip m.sender j + D_rev_jit_pre + D_fwd_jit_pre
      < Real.exp (-m.clockTolerance) * (3 * p.tick / 4)
  hD_fwd_pre_le : f.roundTrip m.sender j + D_fwd_jit_pre < pl.D_fwd
  hD_rev_lt_tickLo : pl.D_rev < pl.tickLo
  W_cut : ℝ
  hW_cut_nn : 0 ≤ W_cut
  hpo_fit : ((p.fecK : ℕ) : ℝ) * blkHi m + f.roundTrip m.sender j ≤ W_cut
  W_rx : ℝ
  hW_rx_nn : 0 ≤ W_rx
  W_own_lp : ℝ
  hW_own_lp_nn : 0 ≤ W_own_lp

/-- Exact real-time cooldown lookback `W_cd_pre := exp(tol) * p.retxCooldown` on `T_pre`. -/
def W_cd_pre (m : Told H R) (p : ProtocolParams ℝ) : ℝ :=
  Real.exp m.clockTolerance * p.retxCooldown

/-- Pre-`0` forward episode lookback `max (max (D_trig + blkHi1) W_cut) W_cd_pre`. -/
def W_pre_lo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) : ℝ :=
  max (max (pl.D_trig + blkHi1 m) sp.W_cut) (W_cd_pre m p)

/-- Reverse feedback jitter excess on `T_pre` (`obs(u_k) > u_k + split(j→0)*rtt + D_rev_jit_pre`).
-/
def EvRevJitPre {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (la : ℕ+) (b : ℕ) (k : ℤ)
    (d : Draw H R) : Prop :=
  fbSent pl la b k d ∧
  ∃ t_rx, pl.gridTime b k d ≤ t_rx ∧ t_rx ≤ pl.gridTime b k d + pl.D_rev
    ∧ sp.D_rev_jit_pre < d.txJitter j (pl.gridTime b k d)
        + d.jitter j m.sender (pl.gridTime b k d)
        + d.pktJitter j m.sender (fbNum pl la b k d) + d.rxJitter m.sender t_rx

/-- Per-(window, slot) older-retransmission drop or forward jitter excess on `T_pre`
(`> D_fwd_jit_pre`). -/
def EvWJitPre {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (la : ℕ+) (b : ℕ) (q : ℤ) (l : ℕ)
    (d : Draw H R) : Prop :=
  let qnum := olderNum pl la b q l d
  d.dropped m.sender j qnum = true
    ∨ ∃ t_tx t_own t_rx,
        tWLo pl b q d ≤ t_tx ∧ t_tx ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_own ∧ t_own ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_rx ∧ t_rx ≤ tWHi pl b q d + f.roundTrip m.sender j + sp.D_fwd_jit_pre
        ∧ sp.D_fwd_jit_pre < d.txJitter m.sender t_tx + d.jitter m.sender j t_own
            + d.rxJitter j t_rx + d.pktJitter m.sender j qnum

/-- Per-(window, slot) older-retransmission drop or forward jitter excess on `T_post`
with forward delay slack `sp.D_f` (`lpF ≤ D_f` or delay-only `ms0 ≤ D_f`, single-storm jitter
scaling `jScaleSingle f j`). -/
def EvWJitPost {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (la : ℕ+) (b : ℕ) (q : ℤ) (l : ℕ)
    (d : Draw H R) : Prop :=
  let qnum := olderNum pl la b q l d
  olderSent pl la b q l d ∧
  (d.dropped m.sender j qnum = true
    ∨ ∃ t_tx t_own t_rx,
        tWLo pl b q d ≤ t_tx ∧ t_tx ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ t_own ∧ t_own ≤ tWHi pl b q d + sp.D_f
        ∧ tWLo pl b q d ≤ t_rx ∧ t_rx ≤ tWHi pl b q d + pl.D_fwd
        ∧ pl.D_fwd - sp.D_f - f.roundTrip m.sender j
            < d.txJitter m.sender t_tx + jScaleSingle f j * d.jitter m.sender j t_own
              + d.rxJitter j t_rx + d.pktJitter m.sender j qnum)

/-- Storm-scaled global redrawn-jitter cap on `[tCap b, tCap b + L]` for `E_b` under slack `D_f`. -/
def GoodRedBSlack {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (cp : WifiConsParams pl) (b : ℕ) (d : Draw H R) : Prop :=
  let jsc_max := 1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j
  ∀ t₁ t₂ t₃, pl.tCap b d ≤ t₁ → t₁ ≤ pl.tCap b d + L →
    pl.tCap b d ≤ t₂ → t₂ ≤ pl.tCap b d + L →
    pl.tCap b d ≤ t₃ → t₃ ≤ pl.tCap b d + L →
    d.txJitter m.sender t₁ + jsc_max * d.jitter m.sender j t₂
      + d.rxJitter j t₃ + cp.D_pkt_b ≤ pl.D_red_b

/-- Pre-`0` clean tick predicate (`IsCleanTickPreSlack`): uses exact `W_pre_lo` (`W_cd_pre =
exp(tol)*p.retxCooldown`, no `3*tick/4` extra) plus `¬ EvRevJitPre` so every on-cooldown older
retransmission in `[t_{m_k} - W_cd_pre, t_{m_k} - t34_lo]` fails purely by `EvWJitPre`. -/
def IsCleanTickPreSlack {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  let uk := pl.gridTime b k d
  (∀ t, uk - W_pre_lo sp ≤ t → t ≤ uk + pl.D_rev → FwdEpFree f j d t)
    ∧ (∀ t, uk - max (W_pre_lo sp + f.roundTrip m.sender j) (t34 m p + cp.B_st) ≤ t →
        t ≤ uk + pl.D_rev + f.roundTrip m.sender m.sender → backlogM (X_rev3 f j d) t = 0)
    ∧ backlogM (d.outage j m.sender) uk = 0
    ∧ (∀ t, uk - max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) ≤ t →
        t ≤ uk + pl.D_rev + pl.D_fwd → backlogM (d.hostPaused j) t = 0)
    ∧ ¬ EvTrigDev pl b k d ∧ ¬ EvTrigJit pl la b k d
    ∧ ¬ EvRevDrop pl la b k d ∧ ¬ EvRevPos cp la b k d
    ∧ ¬ EvRevDiff pl la b (k - 1) d ∧ ¬ EvRevJitPre sp la b k d

/-- Post-`0` slack clean tick predicate (`IsCleanTickPostSlack`):
* **ZERO `W_cd`** on delay episodes (`lpF`, `ms0`, `cs`, `hp0`, `lpR`, `msj`, `hpj`, `outR`)!
* **ZERO per-tick `sTrig`** (`EvTrigDev`, `EvTrigJit`) checks!
* **Forward delay slack `sp.D_f`** on `lpF` and delay-only `ms0`!
* Only `outF` and storm-gated `(ms0 ∨ cs) ∧ slF` use `[u_k - W_cd, u_k + D_rev + D_f]` so `E_b`
  maps 100% into `EvEbJit` via `backlogM_add_mono`. -/
def IsCleanTickPostSlack {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (la : ℕ+) (b : ℕ) (k : ℤ) (d : Draw H R) : Prop :=
  let uk := pl.gridTime b k d
  let c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
  (∀ t, uk - t34 m p ≤ t → t ≤ uk + pl.D_rev → backlogM (d.hostPaused m.sender) t = 0)
    ∧ (∀ t, uk - W_cd m p ≤ t → t ≤ uk + pl.D_rev + sp.D_f →
        backlogM (d.outage m.sender j) t = 0)
    ∧ (∀ t, uk - W_cd m p ≤ t → t ≤ uk + pl.D_rev →
        (0 < backlogM (d.mediumStorm m.sender) t ∨ 0 < backlogM d.channelStorm (t + c0)) →
        backlogM (d.stormLoss m.sender j) t = 0)
    ∧ (∀ t, uk - W_cd m p ≤ t → t ≤ uk + pl.D_rev →
        ¬ (0 < backlogM (d.linkPaused m.sender j) t ∧ 0 < backlogM (d.mediumStorm m.sender) t)
        ∧ ¬ (0 < backlogM (d.linkPaused m.sender j) t ∧ 0 < backlogM d.channelStorm (t + c0))
        ∧ ¬ (0 < backlogM (d.mediumStorm m.sender) t ∧ 0 < backlogM d.channelStorm (t + c0)))
    ∧ (∀ t, uk ≤ t → t ≤ uk + pl.D_rev → backlogM (d.linkPaused m.sender j) t ≤ sp.D_f)
    ∧ (∀ t, uk ≤ t → t ≤ uk + pl.D_rev → backlogM (d.mediumStorm m.sender) t ≤ sp.D_f)
    ∧ (∀ t, uk - (t34 m p + cp.B_st) ≤ t →
        t ≤ uk + pl.D_rev + f.roundTrip m.sender m.sender → backlogM (X_rev3 f j d) t = 0)
    ∧ backlogM (d.outage j m.sender) uk = 0
    ∧ (∀ t, uk - max pl.Δ (t34 m p + cp.B_st) ≤ t →
        t ≤ uk + pl.D_rev + pl.D_fwd → backlogM (d.hostPaused j) t = 0)
    ∧ ¬ EvRevDrop pl la b k d ∧ ¬ EvRevPos cp la b k d ∧ ¬ EvRevDiff pl la b (k - 1) d

end SlackPredicates

/-! ## Section 3 — Exact 1-Step Lindley Recursion on `QAlive` -/

section QAliveLindley

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Exact discrete Lindley queue recursion `W 0 = 0`, `W (n + 1) = (W n - C n) + X n` in `ℕ`. -/
def lindleyQ (C X : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (lindleyQ C X n - C n) + X n

/-- Monotone comparison with `lindleyQ`: any `A : ℕ → ℕ` with `A 0 = 0` and
`∀ n < N, A (n + 1) ≤ (A n - C n) + X n` satisfies `A N ≤ lindleyQ C X N`. -/
theorem nat_lindley_le_queue {A C X : ℕ → ℕ} {N : ℕ}
    (h0 : A 0 = 0) (hstep : ∀ n < N, A (n + 1) ≤ (A n - C n) + X n) :
    A N ≤ lindleyQ C X N := by
  induction N with
  | zero => simp [lindleyQ, h0]
  | succ m ih =>
    have h1 := ih (fun n hn => hstep n (Nat.lt_succ_of_lt hn))
    have h2 := hstep m (Nat.lt_succ_self m)
    dsimp only [lindleyQ]
    omega

/-- Pure `ℕ` Lindley unrolling: if `A 0 = 0` and `∀ n < N, A (n + 1) ≤ (A n - C n) + X n`,
then either `A N = 0`, or there exists `k ∈ [1, N]` with
`A N + ∑_{i ∈ [N - k + 1, N)} C i ≤ ∑_{i ∈ [N - k, N)} X i`. -/
theorem nat_lindley_unroll {A C X : ℕ → ℕ} {N : ℕ}
    (h0 : A 0 = 0) (hstep : ∀ n < N, A (n + 1) ≤ (A n - C n) + X n) :
    A N = 0 ∨ ∃ k, 1 ≤ k ∧ k ≤ N ∧
      A N + (∑ i ∈ Finset.Ico (N - k + 1) N, C i) ≤ ∑ i ∈ Finset.Ico (N - k) N, X i := by
  induction N with
  | zero => exact Or.inl h0
  | succ m ih =>
    by_cases hAm1 : A (m + 1) = 0
    · exact Or.inl hAm1
    · right
      have hm := hstep m (Nat.lt_succ_self m)
      by_cases hlt : A m ≤ C m
      · have hsub0 : A m - C m = 0 := Nat.sub_eq_zero_of_le hlt
        rw [hsub0, zero_add] at hm
        refine ⟨1, le_rfl, Nat.succ_pos m, ?_⟩
        have hI1 : Finset.Ico (m + 1 - 1 + 1) (m + 1) = ∅ := by
          have : m + 1 - 1 + 1 = m + 1 := by omega
          rw [this, Finset.Ico_self]
        have hI2 : Finset.Ico (m + 1 - 1) (m + 1) = {m} := by
          have : m + 1 - 1 = m := by omega
          rw [this, Nat.Ico_succ_singleton]
        rw [hI1, hI2, Finset.sum_empty, Finset.sum_singleton, add_zero]
        exact hm
      · push Not at hlt
        rcases ih (fun n hn => hstep n (Nat.lt_succ_of_lt hn)) with hAm0 | ⟨k, hk1, hkm, hsum⟩
        · omega
        · refine ⟨k + 1, by omega, by omega, ?_⟩
          have hsub_eq : m + 1 - (k + 1) = m - k := by omega
          rw [hsub_eq]
          have hI_C : ∑ i ∈ Finset.Ico (m - k + 1) (m + 1), C i
              = (∑ i ∈ Finset.Ico (m - k + 1) m, C i) + C m := by
            have h1 := Finset.sum_Ico_consecutive C (by omega : m - k + 1 ≤ m) (Nat.le_succ m)
            rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
            exact h1.symm
          have hI_X : ∑ i ∈ Finset.Ico (m - k) (m + 1), X i
              = (∑ i ∈ Finset.Ico (m - k) m, X i) + X m := by
            have h1 := Finset.sum_Ico_consecutive X (by omega : m - k ≤ m) (Nat.le_succ m)
            rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
            exact h1.symm
          rw [hI_C, hI_X]
          omega

/-- Helper: under `FwdEpFree f j d t`, `backlogM (d.hostPaused j) = 0` on `[t, t + Δ_hi]`,
and `¬ (d.lost ∨ t + split(0→j)*rtt + D_fwd_jit < d.observed)`, the `.audioRetx` packet sent at
step `n` (`eventTime n = t`) is delivered strictly before `t_dead` whenever
`t + split(0→j)*rtt + D_fwd_jit < t_dead`. -/
private theorem retx_clean_arrives_before [Countable H] {m : Told H R} {f : Member m}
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
  dsimp only at hmsg_cont; dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
    p.fecK cfg.capBlock s n_a q_a msg_in (s % (p.fecK : ℕ)) he_a hq_a
    (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
  rw [hmsg_dest] at hsub
  exact ⟨n_a, by linarith, hsub⟩

omit [DecidableEq H] in
/-- Helper: if `FwdEpFree f j d t`, `backlogM (d.hostPaused j) = 0` on `[t_lo, t_hi]` with
`t ≤ t_hi` and `t_lo + Δ ≤ t_hi` (for `t_dead ≤ t_hi`), and `¬ d.lost ∧ obs < t_dead` fails with
`t + split(0→j)*rtt + D_fwd_jit < t_dead`, then `d.dropped = true` or clean forward jitter exceeds
`D_fwd_jit`. -/
private theorem pre_retx_fail_imp_drop_or_jit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) {t t_dead : Time} {qnum : ℕ}
    (hfep : FwdEpFree f j d t)
    (hhpj : ∀ x, t_dead - pl.Δ ≤ x → x ≤ t_dead → backlogM (d.hostPaused j) x = 0)
    (hslack : t + d.split m.sender j * f.roundTrip m.sender j + sp.D_fwd_jit_pre < t_dead)
    (hfail : d.lost f m.sender j t qnum ∨ t_dead ≤ d.observed f m.sender j t qnum) :
    d.dropped m.sender j qnum = true
      ∨ ∃ t_rx, t ≤ t_rx ∧ t_rx ≤ t + f.roundTrip m.sender j + sp.D_fwd_jit_pre
          ∧ sp.D_fwd_jit_pre < d.txJitter m.sender t + d.jitter m.sender j t
              + d.rxJitter j t_rx + d.pktJitter m.sender j qnum := by
  obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep qnum
  by_cases hdrop : d.dropped m.sender j qnum = true
  · exact Or.inl hdrop
  · right
    have hnlost : ¬ d.lost f m.sender j t qnum := by rw [hlost_iff]; exact hdrop
    have hobs_ge : t_dead ≤ d.observed f m.sender j t qnum := hfail.resolve_left hnlost
    have hrch_ge : t_dead ≤ d.reaches f m.sender j t qnum := by
      by_contra hlt; push Not at hlt
      have hobs_eq : d.observed f m.sender j t qnum
          = d.reaches f m.sender j t qnum
            + backlogM (d.hostPaused j) (d.reaches f m.sender j t qnum) := by
        unfold Draw.observed
        rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      have hpos : 0 < backlogM (d.hostPaused j) (d.reaches f m.sender j t qnum) := by linarith
      obtain ⟨x, hx1, hx2, hpx⟩ := exists_backlogM_pos_in_Icc_of_add_gt
        (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
        (L_cut := t_dead - pl.Δ) (R_cut := t_dead) hpos
        (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
      linarith [hhpj x hx1 hx2]
    set arr := d.arrivesAtRx f m.sender j t qnum
    have htx0 : 0 ≤ d.txJitter m.sender t := by
      unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
    have hown0 : 0 ≤ d.jitter m.sender j t := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    have hpkt0 := hd.pktJitter_nonneg m.sender j qnum
    have hsp0 := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    have harr_ge : t ≤ arr := by linarith [harr_eq]
    by_cases harr_le : arr ≤ t + f.roundTrip m.sender j + sp.D_fwd_jit_pre
    · exact ⟨arr, harr_ge, harr_le, by dsimp only [arr] at *; linarith [harr_eq, hrch_eq]⟩
    · push Not at harr_le
      have hrx0 : 0 ≤ d.rxJitter j t := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
      exact ⟨t, le_rfl, by linarith [(f.roundTrip_pos m.sender j).le, sp.hD_fwd_jit_nn],
        by dsimp only [arr] at *; linarith [harr_eq]⟩

/-- Helper: paced cooldown trace returning `n' < n` with BOTH `≤ p.retxCooldown` AND
`≥ 3 * p.tick / 4` sender-clock separation when `arqPaced = true` at step `n`. -/
private theorem onRetxCooldown_imp_retx_sent_paced {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+}
    {n s : ℕ}
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la n m.sender) j
      ((w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)) = true)
    (hcd : onRetxCooldown p.retxCooldown
        ((hostAt (ToldConfig.ofTold m) p w la n m.sender).lastRetx j)
        ((w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)) s = true) :
    let cfg := ToldConfig.ofTold m
    ∃ n' < n, ∃ msg,
      (j, msg, codedSendOf p.fecK cfg.capBlock (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender
      ∧ msg.lane = .audioRetx
      ∧ 3 * p.tick / 4 ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
      ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
          ≤ p.retxCooldown := by
  let cfg := ToldConfig.ofTold m
  have hwin : 0 ≤ cfg.rateBound := by linarith [su.htick, su.hpace_win]
  obtain ⟨e, he_mem, he_dec⟩ := List.any_eq_true.1 hcd
  obtain ⟨he1, hcd_dt⟩ := of_decide_eq_true he_dec
  rcases e with ⟨es, et⟩; dsimp only at he1 hcd_dt; subst es
  have hinv := hostAt_lastRetx_inv cfg p su.htick su.hpace_win w la j su.hmsg_retx su.hfr_retx n
  obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
  have het_pace : et + 3 * p.tick / 4
      ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) := by
    rcases hts_log et (hts_mem (s, et) he_mem) with ⟨y, hy, rfl⟩ | hold
    · have h1 : 3 * p.tick / 4
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) - y.1 :=
        of_decide_eq_true (List.all_eq_true.1 hpaced y hy)
      linarith
    · linarith [su.hpace_win]
  obtain ⟨n', hn', ep', miss', stats', cs', br', stp', hat', ht', -, A, msg, L', haud, hlen,
    hlane⟩ := mem_lastRetx_imp (cfg := cfg) (p := p) (w := w) (la := la) j s et n he_mem
  have hpaced' : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = true := by
    by_contra hnp
    have hpf : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = false := Bool.eq_false_iff.2 hnp
    have hnil : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
        ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio = [] := by
      unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
      set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then hostAt cfg p w la n' cfg.sender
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
      set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then hostAt cfg p w la n' cfg.sender
        else { hostAt cfg p w la n' cfg.sender with epochStart := et }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
      have hp1 : arqPaced p st1 j et = true := by dsimp only [st1, st0]; split_ifs <;> exact hpaced'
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
    rw [haud] at haud_len; simp only [List.length_append, List.length_singleton] at haud_len; omega
  have hroom_sub : HasRoom cfg p (hostAt cfg p w la n' cfg.sender).log et .audioRetx j
      (answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' s + 1)
      ((answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' s + 1)
        * cfg.capBlock) := by
    rw [← hlen]
    exact always_hasRoom_audioRetx cfg p su.htick hwin w la j n' et hpaced' hlen_lt su.hmsg_retx
      su.hfr_retx
  obtain ⟨msg', hsend_step⟩ := retransmission_sent_of_answer_audio haud hlen hlane hroom_sub
  have hsend' : (j, msg', codedSendOf p.fecK cfg.capBlock
      (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender := by
    rw [sendsAt_adaptive cfg p w la hat']
    refine List.mem_map.2 ⟨(j, msg', some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))), ?_, rfl⟩
    have hto : toObs (.received (R := R) j (.feedback ep' miss' stats', cs') br' stp')
        = .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp' := rfl
    rwa [ht', hto]
  exact ⟨n', hn', msg', hsend', feedback_send_imp_audioRetx cfg p w la hat' hsend',
    by rw [ht']; linarith, by rw [ht']; exact hcd_dt⟩

open Classical in
/-- **Exact 1-step Lindley recursion on `QAlive` (`qAlive_lindley_step`):**
at any pre-`0` tick `k < 0`, let `A(k) = QAlive(z_0 + k)` and `A(k + 1) = QAlive(z_0 + k + 1)`.
If `k` is clean (`IsCleanTickPreSlack`) and its feedback arrival `m_k` is paced (`arqPaced = true`),
then there exists a batch `S` emitted at `m_k` and failure subsets `W_emit ⊆ S`,
`C_hit ⊆ A(k+1) ∩ A(k)` such that:
1. `A(k + 1).card ≤ (A(k).card - p.arqBatchCap) + (A(k + 1) \ A(k)).card
   + (S \ (A(k) ∪ W_emit)).card + W_emit.card + C_hit.card`;
2. every `s ∈ S \ (A(k) ∪ W_emit)` is delivered strictly before `u_{k+1}` (hence absent from
   `A(z')` for all `z' ≥ z_0 + k + 1`, so disjoint from all future entry sets!);
3. every `s ∈ W_emit` fails at `m_k` by `d.dropped` or clean forward jitter `> sp.D_fwd_jit_pre`;
4. every `s ∈ C_hit` was emitted at an earlier step `n' < m_k` with
   `3 * p.tick / 4 ≤ read(m_k) - read(n') ≤ p.retxCooldown` that failed by `d.dropped` or clean
   forward jitter `> sp.D_fwd_jit_pre`. -/
theorem qAlive_lindley_step [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {k : ℤ}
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
    (hm_lo : pl.gridTime b k d
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)
    (hm_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + d.split j m.sender * f.roundTrip j m.sender + sp.D_rev_jit_pre)
    (hm_hi_rev : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + pl.D_rev)
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la m_k m.sender) j
      ((w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
        = true) :
    let cfg := ToldConfig.ofTold m
    let Ak := QAlive pl w la b d (pl.z0 b d + k)
    let Ak1 := QAlive pl w la b d (pl.z0 b d + k + 1)
    ∃ S W_emit C_hit : Finset ℕ,
      W_emit ⊆ S ∧ C_hit ⊆ Ak1 ∩ Ak
      ∧ Ak1.card ≤ (Ak.card - p.arqBatchCap) + (Ak1 \ Ak).card
          + (S \ (Ak ∪ W_emit)).card + W_emit.card + C_hit.card
      ∧ (∀ s ∈ S, s < b ∧ s ∈ miss
          ∧ (∃ e ∈ (hostAt cfg p w la m_k m.sender).cache, e.1 = s
              ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k)
                  - e.2.2.1 ≤ p.maxLat)
          ∧ ∃ l : ℕ, ∃ msg : Msg H R ℝ,
              (sendsAt (adaptiveCodedSolution cfg p) w la m_k m.sender)[l]?
              = some (j, msg, codedSendOf p.fecK cfg.capBlock
                  (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
              ∧ msg.lane = .audioRetx)
      ∧ (∀ s ∈ S \ W_emit, ∀ z' : ℤ, pl.z0 b d + k + 1 ≤ z' → s ∉ QAlive pl w la b d z')
      ∧ (∀ s ∈ W_emit, ∃ l msg,
          (sendsAt (adaptiveCodedSolution cfg p) w la m_k m.sender)[l]?
            = some (j, msg, codedSendOf p.fecK cfg.capBlock
                (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∧ msg.lane = .audioRetx
          ∧ (d.dropped m.sender j
                (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) = true
              ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la m_k ≤ t_rx
                  ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la m_k
                      + f.roundTrip m.sender j + sp.D_fwd_jit_pre
                  ∧ sp.D_fwd_jit_pre
                      < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la m_k)
                        + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la m_k)
                        + d.rxJitter j t_rx
                        + d.pktJitter m.sender j
                            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)))
      ∧ (∀ s ∈ C_hit, ∃ n' < m_k, ∃ l msg,
          pl.gridTime b k d - W_cd_pre m p ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
          ∧ (adaptiveCodedSolution cfg p).eventTime w la n' ≤ pl.gridTime b k d + pl.D_rev
          ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k)
              - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
              ≤ p.retxCooldown
          ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n' m.sender)[l]?
              = some (j, msg, codedSendOf p.fecK cfg.capBlock
                  (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∧ msg.lane = .audioRetx
          ∧ (d.dropped m.sender j
                (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) = true
              ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la n' ≤ t_rx
                  ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
                      + f.roundTrip m.sender j + sp.D_fwd_jit_pre
                  ∧ sp.D_fwd_jit_pre
                      < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la n')
                        + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n')
                        + d.rxJitter j t_rx
                        + d.pktJitter m.sender j
                            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l))) := by
  classical
  intro cfg Ak Ak1
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  set uk := pl.gridTime b k d
  set uk1 := pl.gridTime b (k + 1) d
  set tm := (adaptiveCodedSolution cfg p).eventTime w la m_k
  set st := hostAt cfg p w la m_k cfg.sender
  set now := (w.clock cfg.sender).read tm
  have huk_step : pl.tickLo ≤ uk1 - uk := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 1) (by omega)).1
    have hsub : (((k + 1) - k : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul] at h1; exact h1
  have huk_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = uk := rfl
  have huk1_eq : d.timeOfM f j (((pl.z0 b d + k + 1 : ℤ) : ℝ) * p.tick) = uk1 := by
    dsimp only [uk1]; unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
  have htm_lt_uk1 : tm < uk1 := by linarith [sp.hD_rev_lt_tickLo]
  -- 1. Trigger `sTrig b k d` arrived before `n_fb`, so `rxMax(n_fb) = some M` with `sTrig ≤ M`.
  obtain ⟨n_s, l_s, first, cr, tgt, info, -, hget_s, ht_s, hnum_s⟩ :=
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
  -- 2. Show `Ak1 ∩ Ak ⊆ elig` at step `m_k`.
  let elig : Finset ℕ := miss.toFinset.filter fun s => s < b ∧
    ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
  let offElig : Finset ℕ := elig.filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
  have hAk_sub_elig : Ak1 ∩ Ak ⊆ elig := by
    intro s hs
    obtain ⟨hs1, hs0⟩ := Finset.mem_inter.1 hs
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
        have hrd_le : readyAtM f s d ≤ readyAtM f (pl.sTrig b k d) d :=
          fifoMax_mono _ hst_s.le
        exact backlogM_add_mono (hsh.hostPaused_monotone m.sender)
          (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) hrd_le
      have h2 := observed_ge_split hd m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d)
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      linarith
    have he_mk : e ∈ st.cache :=
      mem_sender_cache_earlier_of_mem cfg p w la hR.sender hm_le_nf hhand_lt_tm he_mem he1
    have hread_le : now ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_f)
        := (w.clock m.sender).strictMono.monotone
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hm_le_nf)
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (hmiss_eq.symm ▸ hs_miss_fb), hs_lt,
      ⟨e, he_mk, he1, by linarith⟩⟩
  -- 3. Apply `retx_batch_ge_min_offCooldown` at `m_k`.
  obtain ⟨S, hS_ge, hS_le, hS_spec⟩ := retx_batch_ge_min_offCooldown cfg p su.htick su.hpace_win
    w la su.hmsg_retx su.hfr_retx su.hcap_big (b := b) hat hpaced
  have hS_ge' : min p.arqBatchCap offElig.card ≤ S.card := hS_ge
  have hS_sub_off : S ⊆ offElig := fun s hs => by
    obtain ⟨hlt, hsm, hsc, -, hcool, -⟩ := hS_spec s hs
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hsm, hlt, hsc⟩, hcool⟩
  let W_emit : Finset ℕ := S.filter fun s =>
    ∃ l msg, (sendsAt (adaptiveCodedSolution cfg p) w la m_k m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.lost f m.sender j tm (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
          ∨ uk1 ≤ d.observed f m.sender j tm
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l))
  let C_hit : Finset ℕ := (Ak1 ∩ Ak).filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true
  have hS_clean_not_Q : ∀ s ∈ S \ W_emit, ∀ z' : ℤ, pl.z0 b d + k + 1 ≤ z' →
      s ∉ QAlive pl w la b d z' := by
    intro s hs z' hz' hsQ
    obtain ⟨hsS, hs_notW⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨-, -, -, -, -, msg, hsend⟩ := hS_spec s hsS
    obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
    have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
    have hnot_fail : ¬ (d.lost f m.sender j tm
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        ∨ uk1 ≤ d.observed f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)) := fun hf =>
      hs_notW (Finset.mem_filter.2 ⟨hsS, l, msg, hget, hlane, hf⟩)
    push Not at hnot_fail
    obtain ⟨n_a, hna_lt, hsub_a⟩ := retx_clean_arrives_before hR hget hnot_fail.1 hnot_fail.2
    have huk1_le_z' : uk1 ≤ d.timeOfM f j ((z' : ℝ) * p.tick) := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b
        (k₁ := k + 1) (k₂ := z' - pl.z0 b d) (by omega)).1
      have hnn : 0 ≤ (((z' - pl.z0 b d) - (k + 1) : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (z' - pl.z0 b d) - (k + 1)))
          (mul_pos (Real.exp_pos _) su.htick).le
      have hz'_eq : pl.gridTime b (z' - pl.z0 b d) d = d.timeOfM f j ((z' : ℝ) * p.tick) := by
        unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
      linarith
    exact (Finset.mem_filter.1 hsQ).2.2.1 fun x hx =>
      ⟨n_a, lt_of_lt_of_le hna_lt huk1_le_z', hsub_a hx⟩
  -- 4. Pure `Finset.card` Lindley step inequality.
  have hcard_inter : (Ak1 ∩ Ak).card
      ≤ (Ak.card - p.arqBatchCap) + (S \ (Ak ∪ W_emit)).card + W_emit.card + C_hit.card := by
    let E_off : Finset ℕ := (Ak1 ∩ Ak).filter fun s =>
      onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
    have hpart : (Ak1 ∩ Ak).card = E_off.card + C_hit.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Ak1 ∩ Ak)
        (p := fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true)
      have h2 : ((Ak1 ∩ Ak).filter fun s =>
          ¬ onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true) = E_off := by
        ext s; simp only [Finset.mem_filter, E_off, Bool.not_eq_true]
      have h3 : ((Ak1 ∩ Ak).filter fun s =>
          onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true) = C_hit := rfl
      rw [h2, h3] at h1; omega
    have hE_sub_off : E_off ⊆ offElig := fun s hs => by
      obtain ⟨hsI, hcool⟩ := Finset.mem_filter.1 hs
      exact Finset.mem_filter.2 ⟨hAk_sub_elig hsI, hcool⟩
    by_cases hoff_lt : offElig.card < p.arqBatchCap
    · have hS_eq : S = offElig :=
        Finset.eq_of_subset_of_card_le hS_sub_off
          (by rw [min_eq_right hoff_lt.le] at hS_ge'; exact hS_ge')
      have hE_sub_W : E_off ⊆ W_emit := fun s hs => by
        by_contra hnW
        have hsS : s ∈ S := hS_eq ▸ hE_sub_off hs
        exact hS_clean_not_Q s (Finset.mem_sdiff.2 ⟨hsS, hnW⟩) (pl.z0 b d + k + 1) le_rfl
          (Finset.mem_inter.1 (Finset.mem_filter.1 hs).1).1
      have := Finset.card_le_card hE_sub_W; omega
    · push Not at hoff_lt
      have hS_eq_B : S.card = p.arqBatchCap := by
        rw [min_eq_left hoff_lt] at hS_ge'; omega
      have hdisj : Disjoint (Ak1 ∩ Ak) (S \ W_emit) := Finset.disjoint_left.2 fun s hs1 hs2 =>
        hS_clean_not_Q s hs2 (pl.z0 b d + k + 1) le_rfl (Finset.mem_inter.1 hs1).1
      have hunion_sub : (Ak1 ∩ Ak) ∪ (S \ W_emit) ⊆ Ak ∪ (S \ (Ak ∪ W_emit)) := by
        intro s hs
        rcases Finset.mem_union.1 hs with h1 | h1
        · exact Finset.mem_union_left _ (Finset.mem_inter.1 h1).2
        · by_cases hsA : s ∈ Ak
          · exact Finset.mem_union_left _ hsA
          · obtain ⟨hsS, hsnW⟩ := Finset.mem_sdiff.1 h1
            exact Finset.mem_union_right _
              (Finset.mem_sdiff.2 ⟨hsS, fun h => (Finset.mem_union.1 h).elim hsA hsnW⟩)
      have hcu := Finset.card_union_of_disjoint hdisj
      have hcle := (Finset.card_le_card hunion_sub).trans (Finset.card_union_le _ _)
      have hSW : S.card ≤ (S \ W_emit).card + W_emit.card := by
        have hsub : S ⊆ (S \ W_emit) ∪ W_emit := fun s hs => by
          by_cases h : s ∈ W_emit
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hs, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
  have hcard_tot : Ak1.card = (Ak1 ∩ Ak).card + (Ak1 \ Ak).card := by
    have h1 := Finset.card_sdiff_add_card_inter Ak1 Ak; omega
  -- 5. Show `W_emit` and `C_hit` fail purely by `d.dropped` or forward jitter `> sp.D_fwd_jit_pre`.
  have hpre_nn : 0 ≤ W_pre_lo sp :=
    le_trans sp.hW_cut_nn (le_trans (le_max_right _ _) (le_max_left _ _))
  have hW_prop : ∀ s ∈ W_emit, ∃ l msg,
      (sendsAt (adaptiveCodedSolution cfg p) w la m_k m.sender)[l]?
        = some (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.dropped m.sender j
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) = true
          ∨ ∃ t_rx, tm ≤ t_rx ∧ t_rx ≤ tm + f.roundTrip m.sender j + sp.D_fwd_jit_pre
              ∧ sp.D_fwd_jit_pre
                  < d.txJitter m.sender tm + d.jitter m.sender j tm + d.rxJitter j t_rx
                    + d.pktJitter m.sender j
                        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)) := by
    intro s hs
    obtain ⟨-, l, msg, hget, hlane, hfail⟩ := Finset.mem_filter.1 hs
    have hfep_m : FwdEpFree f j d tm := hclean.1 tm (by linarith) hm_hi_rev
    have hswap := hsh.split_swap m.sender j
    have hrtt_sym := f.roundTrip_symm m.sender j
    have ht34_lt : Real.exp (-m.clockTolerance) * (3 * p.tick / 4) ≤ pl.tickLo := by
      unfold WifiArqPlan.tickLo; nlinarith [Real.exp_pos (-m.clockTolerance), su.htick]
    have hmul_sum : d.split j m.sender * f.roundTrip j m.sender
        + d.split m.sender j * f.roundTrip m.sender j = f.roundTrip m.sender j := by
      rw [← hrtt_sym]
      calc d.split j m.sender * f.roundTrip m.sender j
            + d.split m.sender j * f.roundTrip m.sender j
          = (d.split m.sender j + d.split j m.sender) * f.roundTrip m.sender j := by ring
        _ = f.roundTrip m.sender j := by rw [hswap, one_mul]
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
        (f.roundTrip_pos m.sender j).le
      linarith
    set t_dead := min uk1 (uk + pl.D_rev + pl.D_fwd)
    have htdead_gt : tm + d.split m.sender j * f.roundTrip m.sender j + sp.D_fwd_jit_pre < t_dead :=
      lt_min (by linarith [sp.hpre_rtt_fit]) (by linarith [sp.hD_fwd_pre_le])
    have hhpj_m : ∀ x, t_dead - pl.Δ ≤ x → x ≤ t_dead → backlogM (d.hostPaused j) x = 0 :=
      fun x hx1 hx2 => by
        refine hclean.2.2.2.1 x ?_ (hx2.trans (min_le_right _ _))
        have h1 : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have htd_ge_uk : uk ≤ t_dead := le_min
          (by linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick])
          (by linarith [pl.hD_rev, pl.hD_fwd])
        linarith
    have hfail' : d.lost f m.sender j tm
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        ∨ t_dead ≤ d.observed f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) :=
      hfail.imp id (fun h => (min_le_left _ _).trans h)
    exact ⟨l, msg, hget, hlane, pre_retx_fail_imp_drop_or_jit sp hd hsh hfep_m hhpj_m htdead_gt
      hfail'⟩
  -- 6. Show `C_hit` elements fail by `d.dropped` or forward jitter `> sp.D_fwd_jit_pre`.
  have hC_prop : ∀ s ∈ C_hit, ∃ n' < m_k, ∃ l msg,
      uk - W_cd_pre m p ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n' ≤ uk + pl.D_rev
      ∧ now - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
          ≤ p.retxCooldown
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n' m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.dropped m.sender j
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) = true
          ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la n' ≤ t_rx
              ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la n'
                  + f.roundTrip m.sender j + sp.D_fwd_jit_pre
              ∧ sp.D_fwd_jit_pre
                  < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la n')
                    + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n')
                    + d.rxJitter j t_rx
                    + d.pktJitter m.sender j
                        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)) := by
    intro s hs
    obtain ⟨hsI, hcd_s⟩ := Finset.mem_filter.1 hs
    obtain ⟨n', hn'_lt, msg, hsend', hlane', hdt_pace, hdt_cd⟩ :=
      onRetxCooldown_imp_retx_sent_paced su hpaced hcd_s
    obtain ⟨l, hget'⟩ := List.mem_iff_getElem?.1 hsend'
    set tn' := (adaptiveCodedSolution cfg p).eventTime w la n'
    have htn'_le_tm := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'_lt.le
    have hclk_lo := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn'_le_tm).1
    rw [← hR.clock, ← hR.clock] at hclk_lo
    have hdt_real_cd : tm - tn' ≤ W_cd_pre m p := by
      have hmul := mul_le_mul_of_nonneg_left (hclk_lo.trans hdt_cd)
        (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    have hclk_hi := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn'_le_tm).2
    rw [← hR.clock, ← hR.clock] at hclk_hi
    have hdt_real_lo : Real.exp (-m.clockTolerance) * (3 * p.tick / 4) ≤ tm - tn' := by
      have hmul := mul_le_mul_of_nonneg_left (hdt_pace.trans hclk_hi)
        (Real.exp_pos (-m.clockTolerance)).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    have hfep_n' : FwdEpFree f j d tn' :=
      hclean.1 tn' (by have : W_cd_pre m p ≤ W_pre_lo sp := le_max_right _ _; linarith)
        (by linarith)
    have hhpj_uk : ∀ x, uk - pl.Δ ≤ x → x ≤ uk → backlogM (d.hostPaused j) x = 0 :=
      fun x hx1 hx2 => by
      refine hclean.2.2.2.1 x ?_ (by linarith [pl.hD_rev, pl.hD_fwd])
      have h1 : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hfail_n' : d.lost f m.sender j tn'
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
        ∨ uk ≤ d.observed f m.sender j tn'
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
      by_contra hok; push Not at hok
      obtain ⟨n_a', hna'_lt, hsub_a'⟩ := retx_clean_arrives_before hR hget' hok.1 hok.2
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 hsI).2).2.2.1 fun x hx =>
        ⟨n_a', by rw [huk_eq]; exact hna'_lt, hsub_a' hx⟩
    have hswap := hsh.split_swap m.sender j
    have hrtt_sym := f.roundTrip_symm m.sender j
    have hmul_sum : d.split j m.sender * f.roundTrip j m.sender
        + d.split m.sender j * f.roundTrip m.sender j = f.roundTrip m.sender j := by
      rw [← hrtt_sym]
      calc d.split j m.sender * f.roundTrip m.sender j
            + d.split m.sender j * f.roundTrip m.sender j
          = (d.split m.sender j + d.split j m.sender) * f.roundTrip m.sender j := by ring
        _ = f.roundTrip m.sender j := by rw [hswap, one_mul]
    have hslack_n' : tn' + d.split m.sender j * f.roundTrip m.sender j + sp.D_fwd_jit_pre < uk := by
      linarith [sp.hpre_rtt_fit]
    refine ⟨n', hn'_lt, l, msg, by linarith, by linarith, hdt_cd, hget', hlane',
      pre_retx_fail_imp_drop_or_jit sp hd hsh hfep_n' hhpj_uk hslack_n' hfail_n'⟩
  refine ⟨S, W_emit, C_hit, Finset.filter_subset _ _, Finset.filter_subset _ _, by omega,
    fun s hs => ?_, hS_clean_not_Q, hW_prop, hC_prop⟩
  obtain ⟨hlt, hsm, hsc, -, -, msg, hsend⟩ := hS_spec s hs
  obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
  exact ⟨hlt, hsm, hsc, l, msg, hget,
    show msg.lane = .audioRetx from feedback_send_imp_audioRetx cfg p w la hat hsend⟩

end QAliveLindley

end Unisono.Solutions.Adaptive

