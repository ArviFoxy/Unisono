/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopInvariants

/-!
# Unconditional Audio-Fresh Room, Sender-Sync Room, Run-Level `BlockAlignedHeld`, and ERM Bounds

Completes the deterministic run-level invariant suite for closed-loop multi-host `unifiedSolution`:

1. **Unconditional `.audioFresh` budget room (`Section 1`):**
   - `unifiedWorld_kept_block_span_le`: under `1 / 1000 ≤ B_c / dep.rate`, any kept handover `b`
     within `[now - physRateBound, now]` of handover `b_now` satisfies
     `b_now - b ≤ baseAudio + dep.captureBuffer + 1`.
   - `unifiedHostStateAt_handed_audioFresh_room`: under `RealisticDeployContract`, at EVERY
     `.handed` step on `dep.sender` and EVERY remote `dst`, `.audioFresh` has full room for BOTH
     systematic AND parity packets (`laneRecentLen + 2 ≤ freshMsgs` and
     `laneRecentFrames + 2 * capBlock ≤ freshFrames`).
2. **Sender `.report` (`Msg.sync`) budget room (`Section 2`):**
   - `driftCompOneWayEst_refTime_eq_now_of_two_recent`: whenever `≥ 2` recent valid probes have
     `sendTime ≤ now ∧ recvTime ≤ now`, `driftCompOneWayEst` returns `some e`, `e.refTime = now`.
   - `unifiedHostStateAt_sender_sync_room`: at any `.timer` step on `dep.sender` whose
     `physRateBound` lookback saw `wasReady = true` at every prior `.pong` arrival from `dst`,
     `laneRecentLen st.log .report dst now + 1 ≤ up.base.reportMsgs` and `laneRecentFrames = 0`.
3. **Run-level `BlockAlignedHeld` & local-in-time `InHeld` no-eviction (`Section 3`):**
   - `unifiedHostStateAt_blockAlignedHeld`: at EVERY step `n` and EVERY host `h`, `st.held` is
     `BlockAlignedHeld (dep.devBlockSize none)` and every held frame is `< cs.handedNext * B_c`.
   - `unifiedHostStateAt_inHeld_of_recent_block` and
     `unifiedHostStateAt_remote_held_of_delivered_local`:
     any delivered block `b` stays in `InHeld st.held` whenever `handedNext ≤ b + up.base.cacheCap`
     (`~10 s`), completely eliminating whole-run `hnoEvict` hypotheses!
4. **Deterministic ERM lower-bound & `R = 2` sync-equality lemmas (`Section 4`):**
   - `unifiedLatencyGrid_abs_sub_ge_of_ne`: distinct grid points of `unifiedLatencyGrid maxLat`
     (`4 ≤ maxLat`) are separated by at least `1 / 2000` (`0.5 ms`).
   - `chooseWindowExcess_ge_of_all_above`: lower bound when all recorded blocks exceed `G j₀`.
   - `chooseWindowExcess_sync_eq_of_dominant`: for `R = 2`, when `c.sync` dominates the linear +
     tracking cost at a zero-loss level `j_hi`, `chooseWindowExcess` chooses identical excess
     levels on both speakers (`excess 0 = excess 1 ≤ G j_hi`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.ExactLaplacian (EdgeObs)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-! ## Section 1: Unconditional `.audioFresh` budget room under `RealisticDeployContract` -/

section AudioFreshRoom

variable [DecidableEq H]

private theorem exp_two_maxClockLogRate_lt :
    Real.exp (2 * maxClockLogRate) < 1001001 / 1000000 := by
  rw [show 2 * maxClockLogRate = (1 / 1000 : ℝ) by unfold maxClockLogRate; norm_num]
  have hbd := Real.exp_bound (x := (1 / 1000 : ℝ)) (n := 2) (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hbd
  have habs := (abs_le.mp hbd).2
  norm_num at habs ⊢; linarith

private theorem hostReading_sub_ge_exp_neg (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    {t₁ t₂ : Time} (hle : t₁ ≤ t₂) :
    Real.exp (-maxClockLogRate) * (t₂ - t₁)
      ≤ ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁ := by
  have hreg := extractRegular p.1 p.2
  have hint := (StreamingWorld.clockAdvance_sub_bounds
    (PathSample.continuous_hostLogRateAt (extractHyper p.1) (extractDyn p.2) hreg h)
    (PathSample.abs_hostLogRateAt_le (extractHyper p.1) (extractDyn p.2) h) hle).1
  change _ ≤ (PathSample.hostOffsetScale (extractHyper p.1) h * (extractDyn p.2) (.hostOffsetG h)
    + clockAdvance _ t₂)
    - (PathSample.hostOffsetScale (extractHyper p.1) h * (extractDyn p.2) (.hostOffsetG h)
    + clockAdvance _ t₁)
  linarith

private theorem captureAt_sub_ge_exp_neg (dep : Deployment H R) (p : UnifiedSpace H R)
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    Real.exp (-maxClockLogRate) * (((n₂ - n₁ : ℕ) : ℝ) / dep.rate)
      ≤ (unifiedWorld dep p).source.capture n₂ - (unifiedWorld dep p).source.capture n₁ := by
  have hreg := extractRegular p.1 p.2
  set t₁ := (unifiedWorld dep p).source.capture n₁
  set t₂ := (unifiedWorld dep p).source.capture n₂
  have ht_le : t₁ ≤ t₂ := (unifiedWorld dep p).source.capture_strictMono.monotone hle
  have hcont := PathSample.continuous_devLogRateAt (extractHyper p.1) (extractDyn p.2) hreg dep none
  have hbdd := PathSample.abs_devLogRateAt_le (extractHyper p.1) (extractDyn p.2) dep none
  have hsurj := clockAdvance_surjective hcont
    (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbdd)
    (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbdd)
  have hadv := (StreamingWorld.clockAdvance_sub_bounds hcont hbdd ht_le).2
  have h1 : clockAdvance
      (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) t₁
      = (n₁ : ℝ) / dep.rate := by
    have := clockAdvance_clockAdvanceTime hsurj (clockAdvance
      (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) 0
      + (n₁ : ℝ) / dep.rate)
    simpa [t₁, unifiedWorld, Sample.buildWorld, PathSample.buildWorld, PathSample.captureAt,
      PathSample.devTimeOf, clockAdvance_zero] using this
  have h2 : clockAdvance
      (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) t₂
      = (n₂ : ℝ) / dep.rate := by
    have := clockAdvance_clockAdvanceTime hsurj (clockAdvance
      (PathSample.devLogRateAt (extractHyper p.1) (extractDyn p.2) dep none) 0
      + (n₂ : ℝ) / dep.rate)
    simpa [t₂, unifiedWorld, Sample.buildWorld, PathSample.buildWorld, PathSample.captureAt,
      PathSample.devTimeOf, clockAdvance_zero] using this
  rw [h1, h2] at hadv
  have hdiff : (n₂ : ℝ) / dep.rate - (n₁ : ℝ) / dep.rate = ((n₂ - n₁ : ℕ) : ℝ) / dep.rate := by
    rw [← sub_div, Nat.cast_sub hle]
  rw [hdiff] at hadv
  have hmul := mul_le_mul_of_nonneg_left hadv (Real.exp_pos (-maxClockLogRate)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- **Kept-handover block-span bound (`unifiedWorld_kept_block_span_le`):** under
`1 / 1000 ≤ B_c / dep.rate`, any kept block `b < b_now` whose handover reading lies within
`physRateBound` of `b_now`'s reading satisfies `b_now - b ≤ baseAudio + dep.captureBuffer + 1`. -/
theorem unifiedWorld_kept_block_span_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (hcapDur_lo : 1 / 1000 ≤ (dep.devBlockSize none : ℝ) / dep.rate)
    {b b_now : ℕ} (hlt : b < b_now)
    (hkept : (unifiedWorld dep p).source.kept b = true)
    (hwin : ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b_now)
      - ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b)
        ≤ physRateBound) :
    b_now - b ≤ (Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1)
      + dep.captureBuffer + 1 := by
  set w := unifiedWorld dep p
  set Bc := dep.devBlockSize none
  have hBc_pos : (0 : ℝ) < (Bc : ℝ) := Nat.cast_pos.mpr (dep.devBlockSize_pos none)
  have hr_pos : 0 < dep.rate := dep.rate_pos
  by_cases hle : b_now ≤ b + dep.captureBuffer
  · omega
  · have hgt : b + dep.captureBuffer < b_now := Nat.lt_of_not_ge hle
    have htb_lt : w.source.handed b < w.source.capture ((b + dep.captureBuffer) * Bc) := by
      change (decide _) = true at hkept
      exact of_decide_eq_true hkept
    have htn_ge : w.source.capture (b_now * Bc) ≤ w.source.handed b_now := by
      have h1 : b_now * Bc ≤ (b_now + 1) * Bc - 1 := by
        have := dep.devBlockSize_pos none; rw [Nat.add_mul, one_mul]; omega
      exact (w.source.capture_strictMono.monotone h1).trans (w.source.handed_after b_now)
    have ht_le : w.source.handed b ≤ w.source.handed b_now := w.source.handed_mono hlt.le
    have hdt_hi : w.source.handed b_now - w.source.handed b
        ≤ Real.exp maxClockLogRate * physRateBound := by
      have h1 := hostReading_sub_ge_exp_neg dep p dep.sender ht_le
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hwin) (Real.exp_pos maxClockLogRate).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
      exact h2
    have hcap_le : Real.exp (-maxClockLogRate)
        * ((((b_now - (b + dep.captureBuffer)) * Bc : ℕ) : ℝ) / dep.rate)
        ≤ w.source.capture (b_now * Bc) - w.source.capture ((b + dep.captureBuffer) * Bc) := by
      have hsub : b_now * Bc - (b + dep.captureBuffer) * Bc
          = (b_now - (b + dep.captureBuffer)) * Bc := (Nat.sub_mul _ _ _).symm
      rw [← hsub]
      exact captureAt_sub_ge_exp_neg dep p (Nat.mul_le_mul_right Bc hgt.le)
    have hlt_real : Real.exp (-maxClockLogRate)
        * ((((b_now - (b + dep.captureBuffer)) * Bc : ℕ) : ℝ) / dep.rate)
        < Real.exp maxClockLogRate * physRateBound := by linarith
    have hspan_lt : ((b_now - (b + dep.captureBuffer) : ℕ) : ℝ)
        < (dep.rate / (Bc : ℝ)) * physRateBound * Real.exp (2 * maxClockLogRate) := by
      have hmul := mul_lt_mul_of_pos_left hlt_real (Real.exp_pos maxClockLogRate)
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
        ← mul_assoc, ← Real.exp_add, show maxClockLogRate + maxClockLogRate = 2 * maxClockLogRate
          by ring] at hmul
      push_cast at hmul
      have hrate_bc : 0 < dep.rate / (Bc : ℝ) := div_pos hr_pos hBc_pos
      have hmul2 := mul_lt_mul_of_pos_left hmul hrate_bc
      have hcancel : dep.rate / (Bc : ℝ)
          * (((b_now - (b + dep.captureBuffer) : ℕ) : ℝ) * (Bc : ℝ) / dep.rate)
          = ((b_now - (b + dep.captureBuffer) : ℕ) : ℝ) := by field_simp
      rw [hcancel] at hmul2
      linarith
    have hRb_le : dep.rate / (Bc : ℝ) ≤ 1000 := by
      rw [div_le_iff₀ hBc_pos]
      have := (le_div_iff₀ hr_pos).mp hcapDur_lo
      linarith
    have hexp_lt := exp_two_maxClockLogRate_lt
    have hpr_eq : (physRateBound : ℝ) = 10006 / 10000 := rfl
    have hbase_gt : (dep.rate / (Bc : ℝ)) * physRateBound
        < ((Nat.floor (dep.rate / (Bc : ℝ) * physRateBound) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hdiff_le : (dep.rate / (Bc : ℝ)) * physRateBound * (Real.exp (2 * maxClockLogRate) - 1)
        < 1002 / 1000 := by
      have hRb_nn : 0 ≤ dep.rate / (Bc : ℝ) := (div_pos hr_pos hBc_pos).le
      have h1 : Real.exp (2 * maxClockLogRate) - 1 < 1001 / 1000000 := by linarith
      have h2 : (dep.rate / (Bc : ℝ)) * physRateBound ≤ 1000 * (10006 / 10000) := by
        rw [hpr_eq]; nlinarith
      nlinarith [show (0 : ℝ) < Real.exp (2 * maxClockLogRate) - 1 from by
        have := Real.one_lt_exp_iff.mpr
          (by unfold maxClockLogRate; norm_num : (0 : ℝ) < 2 * maxClockLogRate)
        linarith]
    have hlt_nat_R : ((b_now - (b + dep.captureBuffer) : ℕ) : ℝ)
        < (((Nat.floor (dep.rate / (Bc : ℝ) * physRateBound) + 1) + 2 : ℕ) : ℝ) := by
      push_cast at hbase_gt ⊢; linarith
    have hlt_nat : b_now - (b + dep.captureBuffer)
        < (Nat.floor (dep.rate / (Bc : ℝ) * physRateBound) + 1) + 2 := by exact_mod_cast hlt_nat_R
    omega

/-- Parametric counting lemma: in any strictly increasing list `bs` of blocks `< b_now` with
`b_now - b ≤ M + 1` and any FEC group size `k ≥ 2`, assigning weight `2` to parity slots
(`b % k = 0 ∨ b % k = k / 2`) and `1` to all other blocks gives sum
`≤ (M + 1) + 2 * (M / k + 1)`. -/
private theorem sum_handed_fresh_weights_le (k b_now M : ℕ) (hk : 2 ≤ k) :
    ∀ (bs : List ℕ), bs.Pairwise (· < ·) → (∀ b ∈ bs, b < b_now ∧ b_now - b ≤ M + 1) →
      (bs.map fun b => if b % k = 0 ∨ b % k = k / 2 then 2 else 1).sum
        ≤ (M + 1) + 2 * (M / k + 1) := by
  intro bs hpw hmem
  have hk_pos : 0 < k := by omega
  have hcard : ∀ (l : List ℕ) (lo hi : ℕ), l.Pairwise (· < ·) → (∀ b ∈ l, lo ≤ b ∧ b < hi) →
      l.length ≤ hi - lo := by
    intro l; induction l with
    | nil => intro _ _ _ _; exact Nat.zero_le _
    | cons a tl ih =>
        intro lo hi hpw' hmem'
        obtain ⟨ha_lt, htl_pw⟩ := List.pairwise_cons.mp hpw'
        obtain ⟨hlo_a, ha_hi⟩ := hmem' a List.mem_cons_self
        have htl := ih (a + 1) hi htl_pw fun b hb =>
          ⟨Nat.succ_le_of_lt (ha_lt b hb), (hmem' b (List.mem_cons_of_mem _ hb)).2⟩
        simp only [List.length_cons]; omega
  have hsplit : ∀ l : List ℕ,
      (l.map fun b => if b % k = 0 ∨ b % k = k / 2 then 2 else 1).sum
        ≤ l.length + (l.filter fun b => decide (b % k = 0)).length
          + (l.filter fun b => decide (b % k = k / 2)).length := fun l => by
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        by_cases h0 : a % k = 0 <;> by_cases h1 : a % k = k / 2
        · rw [ite_eq_left (Or.inl h0), ite_eq_left (decide_eq_true h0),
            ite_eq_left (decide_eq_true h1)]
          simp only [List.length_cons]; omega
        · rw [ite_eq_left (Or.inl h0), ite_eq_left (decide_eq_true h0),
            ite_eq_right (by simp [h1])]
          simp only [List.length_cons]; omega
        · rw [ite_eq_left (Or.inr h1), ite_eq_right (by simp [h0]),
            ite_eq_left (decide_eq_true h1)]
          simp only [List.length_cons]; omega
        · rw [ite_eq_right (by tauto), ite_eq_right (by simp [h0]),
            ite_eq_right (by simp [h1])]; omega
  have hlen1 : bs.length ≤ M + 1 := by
    have h1 := hcard bs (b_now - (M + 1)) b_now hpw fun b hb => by
      obtain ⟨h1, h2⟩ := hmem b hb; exact ⟨by omega, h1⟩
    omega
  have hres_le : ∀ r0 : ℕ, r0 < k →
      (bs.filter fun b => decide (b % k = r0)).length ≤ M / k + 1 := fun r0 hr0 => by
    set c0 := k - 1 - r0
    set qs := (bs.filter fun b => decide (b % k = r0)).map (· / k)
    have hqs_pw : qs.Pairwise (· < ·) := by
      refine List.pairwise_map.mpr
        ((hpw.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab => ?_)
      have ha0 := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb0 := of_decide_eq_true (List.mem_filter.mp hb).2
      have hda := Nat.div_add_mod a k
      have hdb := Nat.div_add_mod b k
      rw [ha0] at hda; rw [hb0] at hdb
      by_contra hge
      have hle : b / k ≤ a / k := Nat.le_of_not_lt hge
      have hmul := Nat.mul_le_mul_left k hle
      omega
    have hqs_mem : ∀ q ∈ qs,
        ((b_now - (M + 1)) + c0) / k ≤ q ∧ q < (b_now + c0) / k := fun q hq => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hb_bs, hb0⟩ := List.mem_filter.mp hb
      have hbr := of_decide_eq_true hb0
      obtain ⟨h1, h2⟩ := hmem b hb_bs
      have hdb := Nat.div_add_mod b k
      rw [hbr] at hdb
      have hlo_le : (b_now - (M + 1)) + c0 ≤ k * (b / k) + (k - 1) := by omega
      have hlo_div : ((b_now - (M + 1)) + c0) / k ≤ (k * (b / k) + (k - 1)) / k :=
        Nat.div_le_div_right hlo_le
      have hlo_eq : (k * (b / k) + (k - 1)) / k = b / k := by
        rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (Nat.sub_lt hk_pos Nat.zero_lt_one), add_zero]
      have hhi_le : k * (b / k + 1) ≤ b_now + c0 := by
        rw [Nat.mul_add, mul_one]; omega
      have hhi_div : (k * (b / k + 1)) / k ≤ (b_now + c0) / k := Nat.div_le_div_right hhi_le
      rw [Nat.mul_div_cancel_left _ hk_pos] at hhi_div
      exact ⟨hlo_eq ▸ hlo_div, by omega⟩
    have hlen_qs := hcard qs (((b_now - (M + 1)) + c0) / k) ((b_now + c0) / k) hqs_pw hqs_mem
    rw [List.length_map] at hlen_qs
    set A := (b_now - (M + 1)) + c0
    set B := b_now + c0
    have hBA : B ≤ A + (M + 1) := by dsimp only [A, B]; omega
    have hA_div := Nat.div_add_mod A k
    have hA_mod := Nat.mod_lt A hk_pos
    have hB_le : B ≤ k * (A / k + 1) + M := by rw [Nat.mul_add, mul_one]; omega
    have hB_div : B / k ≤ (k * (A / k + 1) + M) / k := Nat.div_le_div_right hB_le
    rw [Nat.mul_add_div hk_pos] at hB_div
    change _ ≤ B / k - A / k at hlen_qs
    exact hlen_qs.trans (Nat.sub_le_iff_le_add.mpr (by
      calc B / k ≤ A / k + 1 + M / k := hB_div
        _ = M / k + 1 + A / k := by ac_rfl))
  have h0 := hres_le 0 hk_pos
  have h1 := hres_le (k / 2) (Nat.div_lt_self hk_pos (by omega))
  exact (hsplit bs).trans (by omega)

private theorem unifiedStepHost_audioFresh_log_sublist (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) (dst : H)
    (hfecK : 2 ≤ (up.base.fecK : ℕ)) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up cfg.sender st e).1
    (st'.log .audioFresh dst).Sublist
      (st.log .audioFresh dst ++
        match e.obs with
        | .handed frames _ =>
            if frames.isEmpty then []
            else if st.capCount % (up.base.fecK : ℕ) = 0
                ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then
              [(e.reading, cfg.capBlock), (e.reading, cfg.capBlock)]
            else [(e.reading, cfg.capBlock)]
        | _ => []) := by
  intro st'
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  set o : UnifiedOutcome H R ℝ := match e.obs with
    | .handed frames rep => unifiedStepHanded cfg up cfg.sender st0 e.reading frames rep
    | .asked r outs rep => unifiedStepAsked Nat.floor cfg up cfg.sender st0 e.reading r outs rep
    | .received orig m b s => unifiedStepReceived cfg up cfg.sender st0 e.reading orig m b s
    | .timer => unifiedStepTimer cfg up cfg.sender st0 e.reading
  set cands := o.audio.map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)
  have hst'_log : st'.log .audioFresh dst = (cands.foldl (gateStep (unifiedLaneBudget up.base)
      (fun s => if s.isSome then cfg.capBlock else 0) physRateBound e.reading)
      (o.state.log, [])).1 .audioFresh dst := by
    dsimp +zetaHave only [st', unifiedStepHost, gateSends, o, cands, st0]
    simp only [↓reduceIte]; cases e.obs <;> rfl
  have ho_log : o.state.log = st.log := by
    have h0 : st0.log = st.log := by dsimp only [st0]; split_ifs <;> rfl
    dsimp only [o]; cases e.obs with
    | handed _ _ => simpa [unifiedStepHanded] using h0
    | asked _ _ _ => simpa [unifiedStepAsked] using h0
    | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> exact h0
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact h0
        | pong _ _ _ =>
            unfold unifiedReceivePong; dsimp only
            simp only [↓reduceIte]
            cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base _ _ <;> exact h0
        | sync _ => simp only [↓reduceIte]; exact h0
        | audio _ _ _ _ _ _ => simp only [true_or, ↓reduceIte]; exact h0
        | feedback _ _ _ => simp only [↓reduceIte]; unfold unifiedReceiveFeedback; exact h0
  have hsub := gate_log_sublist_of_cands (unifiedLaneBudget up.base)
    (fun s => if s.isSome then cfg.capBlock else 0) physRateBound e.reading .audioFresh dst cands
    (o.state.log, [])
  rw [← hst'_log] at hsub; dsimp only at hsub; rw [ho_log] at hsub
  refine hsub.trans (List.Sublist.append (List.Sublist.refl _) ?_)
  -- Control messages never have lane `.audioFresh`.
  have hctrl_nil : ((o.ctrl.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
      fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = dst)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    dsimp only [o] at hc
    cases hobs : e.obs with
    | handed _ _ => rw [hobs] at hc; cases hc
    | asked _ _ _ => rw [hobs] at hc; cases hc
    | timer =>
        rw [hobs] at hc; unfold unifiedStepTimer at hc; simp only [↓reduceIte] at hc
        rcases List.mem_append.mp hc with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h1; simp [Msg.lane]
          · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h2; simp [Msg.lane]
        · obtain ⟨_, -, hm⟩ := List.mem_filterMap.mp h3
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
    | received _ m _ _ =>
        rw [hobs] at hc; unfold unifiedStepReceived at hc; dsimp only at hc
        cases m with
        | ping _ | sync _ => dsimp only at hc; cases hc
        | audio _ _ _ _ _ _ => dsimp only at hc; simp only [true_or, ↓reduceIte] at hc; cases hc
        | feedback _ _ _ => dsimp only at hc; simp only [↓reduceIte] at hc; cases hc
        | edgeReport _ _ => dsimp only at hc; split_ifs at hc <;> cases hc
        | pong _ _ _ =>
            dsimp only at hc; unfold unifiedReceivePong at hc; simp only [↓reduceIte] at hc
            cases hpe : unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
              up.knobs.slopePenFrac up.base _ _ with
            | none => rw [hpe] at hc; cases hc
            | some _ =>
                rw [hpe] at hc; dsimp only at hc; split_ifs at hc
                · rw [List.mem_singleton.mp hc]; simp [Msg.lane]
                · cases hc
  have hfilt_eq : cands.filter (fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = dst))
      = (o.audio.map fun a => (a.1, a.2.1, some a.2.2)).filter
          (fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = dst)) := by
    dsimp only [cands]; rw [List.filter_append, hctrl_nil, List.append_nil]
  rw [hfilt_eq]
  cases hobs : e.obs with
  | asked _ _ _ => dsimp only [o]; rw [hobs]; simp [unifiedStepAsked]
  | timer =>
      dsimp only [o]; rw [hobs]; unfold unifiedStepTimer; simp only [↓reduceIte]
      simp
  | received origin m brought stamp =>
      have hnil : ((o.audio.map fun a => (a.1, a.2.1, some a.2.2)).filter
          fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = dst)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        dsimp only [o] at ha; rw [hobs] at ha; unfold unifiedStepReceived at ha; dsimp only at ha
        cases m with
        | ping _ | pong _ _ _ | sync _ => dsimp only at ha; cases ha
        | edgeReport _ _ | audio _ _ _ _ _ _ => dsimp only at ha; split_ifs at ha <;> cases ha
        | feedback fbEpoch missing stats =>
            dsimp only at ha; simp only [↓reduceIte] at ha
            unfold unifiedReceiveFeedback at ha; dsimp only at ha
            set st1 := { st0 with held := addHeld up.base.cacheCap st0.held brought }
            by_cases hp : (st1.log .audioRetx origin).all
                (fun x => decide (up.knobs.retxPace ≤ e.reading - x.1)) = true
            · rw [ite_eq_left hp] at ha
              have hfold_gen : ∀ {β : Type}
                  (step : List (H × Msg H R ℝ × ℕ × ℕ) × β → ℕ →
                    List (H × Msg H R ℝ × ℕ × ℕ) × β)
                  (qs : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × β),
                  (∀ acc' s, (∀ x ∈ acc'.1, x.2.1.lane = .audioRetx) →
                    ∀ x ∈ (step acc' s).1, x.2.1.lane = .audioRetx) →
                  (∀ x ∈ acc.1, x.2.1.lane = .audioRetx) →
                  ∀ x ∈ (qs.foldl step acc).1, x.2.1.lane = .audioRetx := by
                intro β step qs; induction qs with
                | nil => intro acc _ hacc; exact hacc
                | cons s qs ih => intro acc hstep hacc; exact ih _ hstep (hstep acc s hacc)
              have hlane : a.2.1.lane = .audioRetx := hfold_gen _ (sortNat missing.dedup)
                ([], st0.lastRetx origin) (fun acc' s hacc' => by
                  by_cases hc : acc'.1.length < up.base.arqBatchCap
                      ∧ (!onRetxCooldown up.base.retxCooldown acc'.2 e.reading s) = true
                  · rw [ite_eq_left hc]; cases st0.cache.find? _ with
                    | none => exact hacc'
                    | some c =>
                        intro y hy; rcases List.mem_append.mp hy with h1 | h2
                        · exact hacc' y h1
                        · rw [List.mem_singleton.mp h2]; rfl
                  · rw [ite_eq_right hc]; exact hacc') (fun _ hx => nomatch hx) a ha
              simp [hlane]
            · rw [ite_eq_right hp] at ha; cases ha
      rw [hnil]; exact List.nil_sublist _
  | handed frames rep =>
      dsimp only [o]; rw [hobs]; unfold unifiedStepHanded; dsimp only
      have hcc0 : st0.capCount = st.capCount := by dsimp only [st0]; split_ifs <;> rfl
      rw [hcc0]
      by_cases hlost : frames.isEmpty = true
      · rw [ite_eq_left hlost]
        have hnil : (cfg.remotes.flatMap fun _ => ([] : List (H × Msg H R ℝ × ℕ × ℕ))) = [] := by
          induction cfg.remotes <;> simp [*]
        simp [hlost, hnil]
      · simp only [hlost, Bool.false_eq_true, ↓reduceIte]
        have hnd : cfg.remotes.Nodup := (List.nodup_dedup _).filter _
        -- `cfg.remotes` is nodup, so `flatMap` emits entries for `dst` from at most 1 element.
        have hmap_len : ∀ (xs : List (H × Msg H R ℝ × ℕ × ℕ)),
            ((xs.map fun a => (a.1, a.2.1, some a.2.2)).filter
              fun c => decide (c.2.1.lane = .audioFresh ∧ c.1 = dst)).map
                (fun c => (e.reading, if c.2.2.isSome then cfg.capBlock else 0))
            = List.replicate
                ((xs.filter fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)).length)
                (e.reading, cfg.capBlock) := fun xs => by
          induction xs with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.map_cons, List.filter_cons]
              cases h1 : decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)
              · simp only [Bool.false_eq_true, ↓reduceIte, ih]
              · simp only [↓reduceIte, Option.isSome_some, List.map_cons, List.length_cons,
                  List.replicate_succ, ih]
        rw [hmap_len]
        have hflat_len : ∀ (F : H → List (H × Msg H R ℝ × ℕ × ℕ)) {qs : List H}, qs.Nodup →
            (∀ d x, x ∈ F d → x.1 = d) →
            (∀ d, (F d).length ≤ if st.capCount % (up.base.fecK : ℕ) = 0
                ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1) →
            ((qs.flatMap F).filter fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)).length
              ≤ if st.capCount % (up.base.fecK : ℕ) = 0
                  ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1 := by
          intro F qs hq hF_dst hF_len; induction qs with
          | nil => simp
          | cons d tl ih =>
              obtain ⟨hd, htl⟩ := List.nodup_cons.mp hq
              rw [List.flatMap_cons, List.filter_append, List.length_append]
              by_cases hdd : d = dst
              · subst hdd
                have htl0 : ((tl.flatMap F).filter
                    fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = d)).length = 0 := by
                  rw [List.filter_eq_nil_iff.mpr fun x hx => ?_]; rfl
                  obtain ⟨d', hd', hxd⟩ := List.mem_flatMap.mp hx
                  have hne : d' ≠ d := fun he => hd (he ▸ hd')
                  simp [hF_dst d' x hxd, hne]
                rw [htl0, Nat.add_zero]
                exact (List.length_filter_le _ _).trans (hF_len d)
              · have hd0 : ((F d).filter
                    fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)).length = 0 := by
                  rw [List.filter_eq_nil_iff.mpr fun x hx => ?_]; rfl
                  simp [hF_dst d x hx, hdd]
                rw [hd0, Nat.zero_add]; exact ih htl
        have hrep_sub : ∀ {α : Type} (v : α) (k m : ℕ), k ≤ m →
            (List.replicate k v).Sublist (List.replicate m v) := by
          intro α v k m hkm
          induction m, hkm using Nat.le_induction with
          | base => exact List.Sublist.refl _
          | succ _ _ ih =>
              exact ih.trans (by rw [List.replicate_succ]; exact List.sublist_cons_self _ _)
        have hstep_sub : ∀ (F : H → List (H × Msg H R ℝ × ℕ × ℕ)),
            (∀ d x, x ∈ F d → x.1 = d) →
            (∀ d, (F d).length ≤ if st.capCount % (up.base.fecK : ℕ) = 0
                ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1) →
            (List.replicate ((cfg.remotes.flatMap F).filter
              fun a => decide (a.2.1.lane = .audioFresh ∧ a.1 = dst)).length
                (e.reading, cfg.capBlock)).Sublist
              (if st.capCount % (up.base.fecK : ℕ) = 0
                  ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then
                  [(e.reading, cfg.capBlock), (e.reading, cfg.capBlock)]
               else [(e.reading, cfg.capBlock)]) := fun F hFd hFl => by
          have hlen := hflat_len F hnd hFd hFl
          by_cases hev : st.capCount % (up.base.fecK : ℕ) = 0
              ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2
          · rw [ite_eq_left hev] at hlen ⊢
            exact hrep_sub (e.reading, cfg.capBlock) _ 2 hlen
          · rw [ite_eq_right hev] at hlen ⊢
            exact hrep_sub (e.reading, cfg.capBlock) _ 1 hlen
        refine hstep_sub _ ?_ ?_
        · intro d x hx
          rcases List.mem_cons.mp hx with rfl | hp
          · rfl
          · cases hpi : pacedParityIdx up.base.fecK (min up.base.fecParities (st0.fecPar d))
                st.capCount with
            | none => rw [hpi] at hp; cases hp
            | some j =>
                rw [hpi] at hp; dsimp only at hp; split_ifs at hp
                · rw [List.mem_singleton.mp hp]
                · cases hp
        · intro d; simp only [List.length_cons]
          by_cases hev : st.capCount % (up.base.fecK : ℕ) = 0
              ∨ st.capCount % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2
          · rw [ite_eq_left hev]
            cases pacedParityIdx up.base.fecK (min up.base.fecParities (st0.fecPar d)) st.capCount
            · simp
            · dsimp only; split_ifs <;> simp
          · rw [ite_eq_right hev]
            have hnone : pacedParityIdx up.base.fecK (min up.base.fecParities (st0.fecPar d))
                st.capCount = none := by
              unfold pacedParityIdx
              have h1 : st.capCount % (up.base.fecK : ℕ) ≠ 0 := fun hc => hev (Or.inl hc)
              have h2 : st.capCount % (up.base.fecK : ℕ) ≠ (up.base.fecK : ℕ) / 2 :=
                fun hc => hev (Or.inr hc)
              split_ifs <;> simp_all
            rw [hnone]; simp

/-- **Unconditional `.audioFresh` budget room (`unifiedHostStateAt_handed_audioFresh_room`):**
under `RealisticDeployContract`, at EVERY `.handed b_now` step `n` on `dep.sender` and EVERY remote
`dst`, `.audioFresh` has full room for BOTH systematic AND parity packets! -/
theorem unifiedHostStateAt_handed_audioFresh_room (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    (hC : RealisticDeployContract dep lookahead u)
    (hctrl_hi : 4 * (knobs.ctrlMsgsCap : ℕ) ≤ dep.messages / 2)
    (hfecK_ge : 4 ≤ (knobs.fecK : ℕ)) {n : ℕ} (dst : H) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    let b_now := (σ.states w la n).handedNext
    let now := (w.clock dep.sender).read (w.source.handed b_now)
    laneRecentLen st.log .audioFresh dst now + 2 ≤ up.base.freshMsgs
      ∧ laneRecentFrames st.log .audioFresh dst now + 2 * cfg.capBlock ≤ up.base.freshFrames := by
  intro σ w cfg up st b_now now
  have hfecK : 2 ≤ (up.base.fecK : ℕ) := by
    change 2 ≤ (knobs.fecK : ℕ); omega
  -- Step 1: By induction on `k ≤ n`, `st_k.log .audioFresh dst` is a sublist of the kept handovers
  -- `b < handedNext_k` mapped to 2 (even `b`) or 1 (odd `b`) copy of `(read (handed b), capBlock)`.
  have hlog_sub_all : ∀ k : ℕ,
      let cs := σ.states w la k
      let stK := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
      (stK.log .audioFresh dst).Sublist
        (((List.range cs.handedNext).filter fun b => w.source.kept b).flatMap fun b =>
          List.replicate (if b % (up.base.fecK : ℕ) = 0
              ∨ b % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1)
            ((w.clock dep.sender).read (w.source.handed b), cfg.capBlock)) := by
    intro k
    induction k with
    | zero => exact List.Sublist.refl _
    | succ j ih =>
        set cs := σ.states w la j
        obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
        have hmem := (earliest_spec _ _ _ he₀).1
        have hstep_eq : σ.states w la (j + 1) = cs.step σ w la := rfl
        have hcc :=
          (unifiedHostStateAt_devRings_exact dep lookahead c u knobs p la j).1
        rcases cs.toState.mem_due hmem with rfl | ⟨r₀, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · set ev : Event H R (Msg H R ℝ × CodedSend) :=
            ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext),
              .handed ((w.source.brings cs.handedNext).map fun m => (m, w.target m))
                (w.source.reported cs.handedNext)⟩
          have hnext : σ.states w la (j + 1) =
              { cs.handle σ w la dep.sender (w.source.handed cs.handedNext) ev.observation
                with handedNext := cs.handedNext + 1 } := by
            rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
          have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs dep.sender _ _) dep.sender).trans
              (Function.update_self ..)
          have hhn : (σ.states w la (j + 1)).handedNext = cs.handedNext + 1 := by rw [hnext]
          have hst1 :
              unifiedHostStateAt dep lookahead c u knobs w la dep.sender (j + 1)
              = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                  (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
                  (toHostEvent ev)).1 := by
            unfold unifiedHostStateAt; rw [hv, List.map_append, List.map_singleton]
            unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only; rw [hst1, hhn]
          have hsub := unifiedStepHost_audioFresh_log_sublist cfg up
            (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
            (toHostEvent ev) dst hfecK
          refine hsub.trans ?_
          rw [List.range_succ, List.filter_append, List.flatMap_append]
          refine List.Sublist.append ih ?_
          dsimp only [toHostEvent, toObs, ev]
          rw [hcc]
          have hempty : ((w.source.brings cs.handedNext).map fun m => (m, w.target m)).isEmpty
              = !w.source.kept cs.handedNext := by
            change ((if w.source.kept cs.handedNext then w.source.block cs.handedNext else []).map
              _).isEmpty = _
            by_cases hk : w.source.kept cs.handedNext = true
            · rw [ite_eq_left hk, hk]
              have hblk : w.source.block cs.handedNext
                  = List.range' (cs.handedNext * dep.devBlockSize none)
                      (dep.devBlockSize none) := by
                change List.range' (cs.handedNext * dep.devBlockSize none)
                  ((cs.handedNext + 1) * dep.devBlockSize none
                    - cs.handedNext * dep.devBlockSize none) = _
                rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
              rw [hblk]
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (dep.devBlockSize_pos none).ne'
              rw [hm, List.range'_succ]; rfl
            · rw [ite_eq_right hk, Bool.eq_false_iff.mpr hk]; rfl
          rw [hempty]
          by_cases hk : w.source.kept cs.handedNext = true
          · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
              List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            split_ifs <;> exact List.Sublist.refl _
          · simp only [Bool.eq_false_iff.mpr hk, Bool.not_false, ↓reduceIte, List.filter_cons,
              List.filter_nil]
            exact List.Sublist.refl _
        · set ev : Event H R (Msg H R ℝ × CodedSend) :=
            ⟨(w.clock (dep.host r₀)).read ((w.speaker r₀).asked (cs.askedNext r₀)),
              .asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
                ((w.speaker r₀).reported (cs.askedNext r₀))⟩
          have hnext : σ.states w la (j + 1) =
              { cs.handle σ w la (dep.host r₀) ((w.speaker r₀).asked (cs.askedNext r₀))
                  ev.observation with
                askedNext := Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) } := by
            rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
          have hhn : (σ.states w la (j + 1)).handedNext = cs.handedNext := by
            rw [hnext]; exact (CodedState.sendAll_fields w (dep.host r₀) _ _ _ _).2.2.1
          dsimp only; rw [hhn]
          by_cases hh : dep.sender = dep.host r₀
          · have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
              rw [hnext, hh]
              exact (congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) (dep.host r₀)).trans
                (Function.update_self ..)
            have hst1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender
                (j + 1) = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                  (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
                  (toHostEvent ev)).1 := by
              unfold unifiedHostStateAt; rw [hv, List.map_append, List.map_singleton]
              unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hst1]
            have hsub := unifiedStepHost_audioFresh_log_sublist cfg up
              (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
              (toHostEvent ev) dst hfecK
            dsimp only [toHostEvent, toObs, ev] at hsub
            rw [List.append_nil] at hsub
            exact hsub.trans ih
          · have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender := by
              rw [hnext]
              exact (congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) dep.sender).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ih
        · set cs₁ : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
          set ev : Event H R (Msg H R ℝ × CodedSend) :=
            ⟨(w.clock cs.inFlight[q].destination).read cs.inFlight[q].arrival,
              .received cs.inFlight[q].origin cs.inFlight[q].contents (cs.brought cs.inFlight[q])
                ((w.clock cs.inFlight[q].destination).read cs.inFlight[q].reached)⟩
          have hnext : σ.states w la (j + 1) = cs₁.handle σ w la cs.inFlight[q].destination
              cs.inFlight[q].arrival ev.observation := by
            rw [hstep_eq]; unfold CodedState.step; rw [he₀]
            simp only [List.getElem?_eq_getElem hq]; rfl
          have hhn : (σ.states w la (j + 1)).handedNext = cs.handedNext := by
            rw [hnext]; exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
          dsimp only; rw [hhn]
          by_cases hh : dep.sender = cs.inFlight[q].destination
          · have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
              rw [hnext, hh]
              exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) _).trans (Function.update_self ..)
            have hst1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender
                (j + 1) = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                  (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
                  (toHostEvent ev)).1 := by
              unfold unifiedHostStateAt; rw [hv, List.map_append, List.map_singleton]
              unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hst1]
            have hsub := unifiedStepHost_audioFresh_log_sublist cfg up
              (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
              (toHostEvent ev) dst hfecK
            dsimp only [toHostEvent, toObs, ev] at hsub
            rw [List.append_nil] at hsub
            exact hsub.trans ih
          · have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender := by
              rw [hnext]
              exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) dep.sender).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ih
        · set cs₁ : CodedState H R (Msg H R ℝ) := { cs with timers := cs.timers.eraseIdx q }
          set ev : Event H R (Msg H R ℝ × CodedSend) :=
            ⟨(w.clock cs.timers[q].host).read cs.timers[q].time, .timer⟩
          have hnext : σ.states w la (j + 1) = cs₁.handle σ w la cs.timers[q].host
              cs.timers[q].time .timer := by
            rw [hstep_eq]; unfold CodedState.step; rw [he₀]
            simp only [List.getElem?_eq_getElem hq]; rfl
          have hhn : (σ.states w la (j + 1)).handedNext = cs.handedNext := by
            rw [hnext]; exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
          dsimp only; rw [hhn]
          by_cases hh : dep.sender = cs.timers[q].host
          · have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
              rw [hnext, hh]
              exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) _).trans (Function.update_self ..)
            have hst1 : unifiedHostStateAt dep lookahead c u knobs w la dep.sender
                (j + 1) = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                  (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
                  (toHostEvent ev)).1 := by
              unfold unifiedHostStateAt; rw [hv, List.map_append, List.map_singleton]
              unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hst1]
            have hsub := unifiedStepHost_audioFresh_log_sublist cfg up
              (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
              (toHostEvent ev) dst hfecK
            dsimp only [toHostEvent, toObs, ev] at hsub
            rw [List.append_nil] at hsub
            exact hsub.trans ih
          · have hv : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender := by
              rw [hnext]
              exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) dep.sender).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ih
  have hlog_sub := hlog_sub_all n
  -- Step 2: Every entry in `st.log .audioFresh dst` has frame cost `cfg.capBlock`, and filtering
  -- to `now - e.1 ≤ physRateBound` keeps only blocks with `b_now - b ≤ M + 1`.
  have hfr_eq : laneRecentFrames st.log .audioFresh dst now
      = laneRecentLen st.log .audioFresh dst now * cfg.capBlock := by
    unfold laneRecentFrames laneRecentLen
    have hall : ∀ x ∈ ((st.log .audioFresh dst).filter fun e => decide (now - e.1 ≤ physRateBound)),
        x.2 = cfg.capBlock := fun x hx => by
      have hm := hlog_sub.subset (List.mem_of_mem_filter hx)
      obtain ⟨b, -, hrep⟩ := List.mem_flatMap.mp hm
      exact congrArg Prod.snd (List.eq_of_mem_replicate hrep)
    have hsum : ∀ l : List (ℝ × ℕ), (∀ x ∈ l, x.2 = cfg.capBlock) →
        (l.map Prod.snd).sum = l.length * cfg.capBlock := fun l => by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx),
            Nat.add_mul, one_mul, Nat.add_comm]
    exact hsum _ hall
  set baseA := Nat.floor (dep.rate / (dep.devBlockSize none : ℝ) * physRateBound) + 1
  set M := baseA + dep.captureBuffer
  set bs := (List.range b_now).filter fun b =>
    w.source.kept b && decide (now - (w.clock dep.sender).read (w.source.handed b) ≤ physRateBound)
  have hlen_le_sum : laneRecentLen st.log .audioFresh dst now
      ≤ (bs.map fun b => if b % (up.base.fecK : ℕ) = 0
          ∨ b % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1).sum := by
    unfold laneRecentLen
    have h1 := (hlog_sub.filter (fun e : ℝ × ℕ => decide (now - e.1 ≤ physRateBound))).length_le
    refine h1.trans_eq ?_
    have hfilt_flat : ∀ (l : List ℕ),
        ((l.flatMap fun b => List.replicate (if b % (up.base.fecK : ℕ) = 0
            ∨ b % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1)
          ((w.clock dep.sender).read (w.source.handed b), cfg.capBlock)).filter
            fun e => decide (now - e.1 ≤ physRateBound)).length
        = ((l.filter fun b => decide (now - (w.clock dep.sender).read (w.source.handed b)
            ≤ physRateBound)).map fun b => if b % (up.base.fecK : ℕ) = 0
              ∨ b % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1).sum := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih =>
          rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
          by_cases ha : decide (now - (w.clock dep.sender).read (w.source.handed a)
              ≤ physRateBound) = true
          · rw [ite_eq_left ha, List.map_cons, List.sum_cons]
            have hrep : ((List.replicate (if a % (up.base.fecK : ℕ) = 0
                ∨ a % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1)
                ((w.clock dep.sender).read (w.source.handed a), cfg.capBlock)).filter
                fun e => decide (now - e.1 ≤ physRateBound)).length
                = if a % (up.base.fecK : ℕ) = 0
                  ∨ a % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1 := by
              rw [List.filter_eq_self.mpr fun x hx => by
                rw [List.eq_of_mem_replicate hx]; exact ha, List.length_replicate]
            rw [hrep]
          · rw [ite_eq_right ha]
            have hrep : ((List.replicate (if a % (up.base.fecK : ℕ) = 0
                ∨ a % (up.base.fecK : ℕ) = (up.base.fecK : ℕ) / 2 then 2 else 1)
                ((w.clock dep.sender).read (w.source.handed a), cfg.capBlock)).filter
                fun e => decide (now - e.1 ≤ physRateBound)).length = 0 := by
              rw [List.filter_eq_nil_iff.mpr fun x hx => by
                rw [List.eq_of_mem_replicate hx]; exact ha]; rfl
            rw [hrep, Nat.zero_add]
    rw [hfilt_flat, List.filter_filter]
    congr 2
    exact congrArg (fun f => List.filter f (List.range b_now))
      (funext fun b => Bool.and_comm _ _)
  have hbs_pw : bs.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  have hbs_mem : ∀ b ∈ bs, b < b_now ∧ b_now - b ≤ M + 1 := fun b hb => by
    obtain ⟨hrg, hpred⟩ := List.mem_filter.mp hb
    obtain ⟨hk, hwin⟩ := Bool.and_eq_true_iff.mp hpred
    have hlt := List.mem_range.mp hrg
    exact ⟨hlt, unifiedWorld_kept_block_span_le dep p hC.hcapDur_lo hlt hk (of_decide_eq_true hwin)⟩
  have hlen_le : laneRecentLen st.log .audioFresh dst now
      ≤ (M + 1) + 2 * (M / (up.base.fecK : ℕ) + 1) :=
    hlen_le_sum.trans (sum_handed_fresh_weights_le (up.base.fecK : ℕ) b_now M hfecK bs
      hbs_pw hbs_mem)
  -- Step 3: Under `RealisticDeployContract`, `fecParities = 2`, `freshMsgs = baseFresh`,
  -- `freshFrames = baseFresh * capBlock`, and `(M + 1) + (M + 2) / 2 + 2 ≤ baseFresh`.
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := by
    unfold cfg UnifiedConfig.ofDeployment UnifiedConfig.capBlock
    exact Nat.max_eq_right (dep.devBlockSize_pos none)
  have hparams : up.base.freshMsgs = M + 2 * (M / (up.base.fecK : ℕ) + 1) + 3
      ∧ up.base.freshFrames = (M + 2 * (M / (up.base.fecK : ℕ) + 1) + 3) * cfg.capBlock := by
    have hmsg := hC.messages_ge
    have hfr := hC.frames_ge
    have hcb_pos := dep.devBlockSize_pos none
    dsimp only [up, paramsOfDeployment, deriveUnifiedParams, cfg, UnifiedConfig.ofDeployment,
      UnifiedConfig.capBlock]
    have hB_eq : max 1 (dep.devBlockSize none) = dep.devBlockSize none := Nat.max_eq_right hcb_pos
    simp only [hB_eq]
    set pm := min (knobs.ctrlMsgsCap : ℕ) ((dep.messages - min dep.messages baseA) / 4)
    have hpm_le : 4 * pm ≤ dep.messages / 2 := le_trans (Nat.mul_le_mul_left 4 (min_le_left _ _))
      hctrl_hi
    set aud := dep.messages - pm - pm - pm - pm
    have haud_ge : 2 * M + 32 ≤ aud := by omega
    set K : ℕ := (knobs.fecK : ℕ)
    have hfec_cond : (K + 2) * baseA ≤ K * aud
        ∧ (K + 2) * (baseA * dep.devBlockSize none) ≤ K * dep.frames := by
      refine ⟨?_, ?_⟩
      · calc (K + 2) * baseA ≤ (2 * K) * baseA := Nat.mul_le_mul_right baseA (by omega)
          _ = K * (2 * baseA) := by ring
          _ ≤ K * aud := Nat.mul_le_mul_left K (by omega)
      · have h1 : 3 * (baseA * dep.devBlockSize none) ≤ dep.frames := by
          have h2 : 3 * (baseA * dep.devBlockSize none)
              ≤ 3 * (baseA + dep.captureBuffer + 4) * dep.devBlockSize none := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (by omega))
          exact h2.trans hfr
        calc (K + 2) * (baseA * dep.devBlockSize none)
            ≤ (3 * K) * (baseA * dep.devBlockSize none) := Nat.mul_le_mul_right _ (by omega)
          _ = K * (3 * (baseA * dep.devBlockSize none)) := by ring
          _ ≤ K * dep.frames := Nat.mul_le_mul_left K h1
    have hfec2 : (if (K + 2) * baseA ≤ K * aud
          ∧ (K + 2) * (baseA * dep.devBlockSize none) ≤ K * dep.frames then 2
        else if (K + 1) * baseA ≤ K * aud
          ∧ (K + 1) * (baseA * dep.devBlockSize none) ≤ K * dep.frames then 1 else 0) = 2 :=
      ite_eq_left hfec_cond
    rw [hfec2]
    have hdiv_le : M / K ≤ M / 4 := Nat.div_le_div_left hfecK_ge (by omega)
    set bf := M + 2 * (M / K + 1) + (2 + 1)
    have hbf_le_aud : bf ≤ aud := by omega
    have hbf_fr : bf * dep.devBlockSize none ≤ dep.frames := by
      have h1 : bf ≤ 3 * (baseA + dep.captureBuffer + 4) := by omega
      exact (Nat.mul_le_mul_right (dep.devBlockSize none) h1).trans hfr
    rw [min_eq_right hbf_le_aud, min_eq_right hbf_fr]
    exact ⟨rfl, rfl⟩
  have hroom : laneRecentLen st.log .audioFresh dst now + 2 ≤ up.base.freshMsgs := by
    rw [hparams.1]; omega
  refine ⟨hroom, ?_⟩
  rw [hfr_eq, hparams.2, ← hparams.1, ← Nat.add_mul]
  exact Nat.mul_le_mul_right cfg.capBlock hroom

end AudioFreshRoom

/-! ## Section 2: Sender `.report` (`Msg.sync`) budget room & fresh-edge `refTime = now` -/

section SenderSyncRoom

variable [DecidableEq H]

/-- Whenever `recent` has `≥ 2` valid probes with `sendTime ≤ now ∧ recvTime ≤ now`,
`driftCompOneWayEst` takes the slope-search branch and returns `some e` with `e.refTime = now`. -/
theorem driftCompOneWayEst_refTime_eq_now_of_two_recent (slopeGridHalf knotEnds : ℕ+)
    (slopePenFrac maxReplyLag rttFloor now tCut : ℝ) (xs : List (EdgeObs ℝ))
    (h2 : 2 ≤ ((validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime)).length)
    (hbd : ∀ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      x.sendTime ≤ now ∧ x.recvTime ≤ now) :
    ∃ e : EdgeEst ℝ,
      driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor now tCut xs
        = some e ∧ e.refTime = now := by
  set valid := validExchanges maxReplyLag xs
  set recent := valid.filter fun x => decide (tCut ≤ x.sendTime)
  have hrec_ne : recent ≠ [] := fun h => by rw [h] at h2; simp at h2
  have hval_ne : valid ≠ [] := fun h => hrec_ne (by simp [recent, h])
  obtain ⟨best, hbest⟩ := Option.ne_none_iff_exists'.mp
    (List.argmin_eq_none (f := EdgeObs.rtt) |>.not.mpr hval_ne)
  unfold driftCompOneWayEst; dsimp only; rw [hbest]
  cases hrec : recent with
  | nil => exact (hrec_ne hrec).elim
  | cons a tl =>
      cases tl with
      | nil => rw [hrec] at h2; simp at h2
      | cons b rest =>
          have h0_mem : (0 : ℝ) ∈ slopeGrid slopeGridHalf
              ++ pairSlopeKnots knotEnds (a :: b :: rest) := by
            refine List.mem_append_left _ ?_
            simp only [slopeGrid, List.mem_map, List.mem_range, List.bind_eq_flatMap,
              List.mem_flatMap, pure, List.mem_singleton]
            refine ⟨((slopeGridHalf : ℕ) : ℤ), ⟨(slopeGridHalf : ℕ), by omega, rfl⟩, ?_⟩
            simp
          obtain ⟨fN, hfN⟩ := Option.ne_none_iff_exists'.mp
            (List.argmin_eq_none (f := compFwdDelay now 0) |>.not.mpr
              (by simp : (a :: b :: rest) ≠ []))
          obtain ⟨bN, hbN⟩ := Option.ne_none_iff_exists'.mp
            (List.argmin_eq_none (f := compBwdDelay now 0) |>.not.mpr
              (by simp : (a :: b :: rest) ≠ []))
          have hfN_m := List.argmin_mem hfN
          have hbN_m := List.argmin_mem hbN
          have hfN_le := (hbd fN (hrec ▸ hfN_m)).1
          have hbN_le := (hbd bN (hrec ▸ hbN_m)).2
          have heval : evalSlopeCand now (a :: b :: rest) 0
              = some (compFwdDelay now 0 fN + compBwdDelay now 0 bN,
                (compFwdDelay now 0 fN - compBwdDelay now 0 bN) / 2, 0) := by
            unfold evalSlopeCand; rw [hfN, hbN]
            simp [hfN_le, hbN_le]
          have hcands_ne :
              ((slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds (a :: b :: rest)).filterMap
              (evalSlopeCand now (a :: b :: rest))) ≠ [] := fun hnil => by
            have hm := List.mem_filterMap.mpr ⟨0, h0_mem, heval⟩
            rw [hnil] at hm; cases hm
          cases hc : (slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds (a :: b :: rest)).filterMap
              (evalSlopeCand now (a :: b :: rest)) with
          | nil => exact (hcands_ne hc).elim
          | cons c0 cs =>
              have hrec' :
                  List.filter (fun x => decide (tCut ≤ x.sendTime)) valid = a :: b :: rest := hrec
              rw [hrec']; dsimp only; rw [hc]
              unfold bestSlopeCandPen; dsimp only
              exact ⟨⟨_, _, now, _⟩, rfl, rfl⟩

private theorem unifiedStepHost_sender_report_log_sublist (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) (dst : H) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up cfg.sender st e).1
    let wasReady := (edgeLookup (freshEdges up.base.adaptTime st.blueRef st.edges)
      cfg.sender dst).isSome
    (st'.log .report dst).Sublist
      (st.log .report dst ++
        if (match e.obs with | .timer => true | _ => false)
            || (!wasReady && match e.obs with
              | .received orig (.pong _ _ _) _ _ => decide (orig = dst)
              | _ => false)
        then [(e.reading, 0)] else []) := by
  intro st' wasReady
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  set o : UnifiedOutcome H R ℝ := match e.obs with
    | .handed frames rep => unifiedStepHanded cfg up cfg.sender st0 e.reading frames rep
    | .asked r outs rep => unifiedStepAsked Nat.floor cfg up cfg.sender st0 e.reading r outs rep
    | .received orig m b s => unifiedStepReceived cfg up cfg.sender st0 e.reading orig m b s
    | .timer => unifiedStepTimer cfg up cfg.sender st0 e.reading
  set cands := o.audio.map (fun a => (a.1, a.2.1, some a.2.2))
    ++ o.ctrl.map fun c => (c.1, c.2, none)
  have hst'_log : st'.log .report dst = (cands.foldl (gateStep (unifiedLaneBudget up.base)
      (fun s => if s.isSome then cfg.capBlock else 0) physRateBound e.reading)
      (o.state.log, [])).1 .report dst := by
    dsimp +zetaHave only [st', unifiedStepHost, gateSends, o, cands, st0]
    simp only [↓reduceIte]; cases e.obs <;> rfl
  have ho_log : o.state.log = st.log := by
    have h0 : st0.log = st.log := by dsimp only [st0]; split_ifs <;> rfl
    dsimp only [o]; cases e.obs with
    | handed _ _ => simpa [unifiedStepHanded] using h0
    | asked _ _ _ => simpa [unifiedStepAsked] using h0
    | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> exact h0
    | received _ m _ _ =>
        unfold unifiedStepReceived; dsimp only; cases m with
        | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact h0
        | pong _ _ _ =>
            unfold unifiedReceivePong; simp only [↓reduceIte]
            cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base _ _ <;> exact h0
        | sync _ => simp only [↓reduceIte]; exact h0
        | audio _ _ _ _ _ _ => simp only [true_or, ↓reduceIte]; exact h0
        | feedback _ _ _ => simp only [↓reduceIte]; unfold unifiedReceiveFeedback; exact h0
  have hsub := gate_log_sublist_of_cands (unifiedLaneBudget up.base)
    (fun s => if s.isSome then cfg.capBlock else 0) physRateBound e.reading .report dst cands
    (o.state.log, [])
  rw [← hst'_log] at hsub; dsimp only at hsub; rw [ho_log] at hsub
  refine hsub.trans (List.Sublist.append (List.Sublist.refl _) ?_)
  have haud_nil : ((o.audio.map fun a => (a.1, a.2.1, some a.2.2)).filter
      fun c => decide (c.2.1.lane = .report ∧ c.1 = dst)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    dsimp only [o] at ha
    cases hobs : e.obs with
    | asked _ _ _ => rw [hobs] at ha; cases ha
    | timer =>
        rw [hobs] at ha; unfold unifiedStepTimer at ha; simp only [↓reduceIte] at ha; cases ha
    | handed frames rep =>
        rw [hobs] at ha; unfold unifiedStepHanded at ha; dsimp only at ha
        obtain ⟨d, -, hm⟩ := List.mem_flatMap.mp ha
        by_cases hlost : frames.isEmpty = true
        · rw [ite_eq_left hlost] at hm; cases hm
        · rw [ite_eq_right hlost] at hm
          rcases List.mem_cons.mp hm with rfl | hp
          · simp [Msg.lane]
          · cases hpi : pacedParityIdx up.base.fecK (min up.base.fecParities (st0.fecPar d))
                st0.capCount with
            | none => rw [hpi] at hp; cases hp
            | some j =>
                rw [hpi] at hp; dsimp only at hp; split_ifs at hp
                · rw [List.mem_singleton.mp hp]; simp [Msg.lane]
                · cases hp
    | received origin m brought stamp =>
        rw [hobs] at ha; unfold unifiedStepReceived at ha; dsimp only at ha
        cases m with
        | ping _ | pong _ _ _ | sync _ => dsimp only at ha; cases ha
        | edgeReport _ _ | audio _ _ _ _ _ _ => dsimp only at ha; split_ifs at ha <;> cases ha
        | feedback fbEpoch missing stats =>
            dsimp only at ha; simp only [↓reduceIte] at ha
            unfold unifiedReceiveFeedback at ha; dsimp only at ha
            set st1 := { st0 with held := addHeld up.base.cacheCap st0.held brought }
            by_cases hp : (st1.log .audioRetx origin).all
                (fun x => decide (up.knobs.retxPace ≤ e.reading - x.1)) = true
            · rw [ite_eq_left hp] at ha
              have hfold_gen : ∀ {β : Type}
                  (step : List (H × Msg H R ℝ × ℕ × ℕ) × β → ℕ →
                    List (H × Msg H R ℝ × ℕ × ℕ) × β)
                  (qs : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × β),
                  (∀ acc' s, (∀ x ∈ acc'.1, x.2.1.lane = .audioRetx) →
                    ∀ x ∈ (step acc' s).1, x.2.1.lane = .audioRetx) →
                  (∀ x ∈ acc.1, x.2.1.lane = .audioRetx) →
                  ∀ x ∈ (qs.foldl step acc).1, x.2.1.lane = .audioRetx := by
                intro β step qs; induction qs with
                | nil => intro acc _ hacc; exact hacc
                | cons s qs ih => intro acc hstep hacc; exact ih _ hstep (hstep acc s hacc)
              have hlane := hfold_gen _ (sortNat missing.dedup) ([], st0.lastRetx origin)
                (fun acc' s hacc' => by
                  by_cases hc : acc'.1.length < up.base.arqBatchCap
                      ∧ (!onRetxCooldown up.base.retxCooldown acc'.2 e.reading s) = true
                  · rw [ite_eq_left hc]; cases st0.cache.find? _ with
                    | none => exact hacc'
                    | some c =>
                        intro y hy; rcases List.mem_append.mp hy with h1 | h2
                        · exact hacc' y h1
                        · rw [List.mem_singleton.mp h2]; rfl
                  · rw [ite_eq_right hc]; exact hacc') (fun _ hx => nomatch hx) a ha
              simp [hlane]
            · rw [ite_eq_right hp] at ha; cases ha
  have hfilt_eq : cands.filter (fun c => decide (c.2.1.lane = .report ∧ c.1 = dst))
      = (o.ctrl.map fun c => (c.1, c.2, none)).filter
          (fun c => decide (c.2.1.lane = .report ∧ c.1 = dst)) := by
    dsimp only [cands]; rw [List.filter_append, haud_nil, List.nil_append]
  rw [hfilt_eq]
  cases hobs : e.obs with
  | handed _ _ => dsimp only [o]; rw [hobs]; simp [unifiedStepHanded]
  | asked _ _ _ => dsimp only [o]; rw [hobs]; simp [unifiedStepAsked]
  | timer =>
      simp only [Bool.true_or, ↓reduceIte]
      dsimp only [o]; rw [hobs]; unfold unifiedStepTimer; simp only [↓reduceIte]
      set mlist := (((cfg.peers cfg.sender).map (fun d => (d, Msg.ping (H := H) (R := R) e.reading))
        ++ (cfg.remotes.map fun d => (d, Msg.sync (H := H) (unifiedSyncFor cfg up.base _ d)))
        ++ ((cfg.peers cfg.sender).filterMap fun d => (st0.pend d).map fun x =>
          (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading))).map
            fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
          (fun c => decide (c.2.1.lane = .report ∧ c.1 = dst))
      have hlen : mlist.length ≤ 1 := by
        dsimp only [mlist]; rw [List.filter_map, List.length_map]
        have hcomp : ((fun c : H × Msg H R ℝ × Option (ℕ × ℕ) =>
              decide (c.2.1.lane = .report ∧ c.1 = dst)) ∘
            fun c : H × Msg H R ℝ => (c.1, c.2, none))
            = fun c : H × Msg H R ℝ => decide (c.2.lane = .report ∧ c.1 = dst) := rfl
        rw [hcomp, List.filter_append, List.filter_append, List.length_append, List.length_append]
        have h1 : ((cfg.peers cfg.sender).map fun d =>
            (d, Msg.ping (H := H) (R := R) e.reading)).filter
            (fun c => decide (c.2.lane = .report ∧ c.1 = dst)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; simp [Msg.lane]
        have h3 : ((cfg.peers cfg.sender).filterMap fun d => (st0.pend d).map fun x =>
            (d, Msg.pong (H := H) (R := R) x.1 x.2 e.reading)).filter
            (fun c => decide (c.2.lane = .report ∧ c.1 = dst)) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx => by
            obtain ⟨_, -, hm⟩ := List.mem_filterMap.mp hx
            obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hm; simp [Msg.lane]
        have h2 : ∀ (s1 : UnifiedState H R ℝ),
            ((cfg.remotes.map fun d =>
              (d, Msg.sync (H := H) (unifiedSyncFor cfg up.base s1 d))).filter
              fun c => decide (c.2.lane = .report ∧ c.1 = dst)).length ≤ 1 := fun s1 => by
          have hnd : cfg.remotes.Nodup := (List.nodup_dedup _).filter _
          rw [List.filter_map, List.length_map]
          have h1nodup : ∀ qs : List H, qs.Nodup →
              (qs.filter fun d => decide (Lane.report = .report ∧ d = dst)).length ≤ 1 := by
            intro qs hq; induction qs with | nil => simp | cons a tl ih =>
              obtain ⟨ha, htl⟩ := List.nodup_cons.mp hq; rw [List.filter_cons]
              by_cases h' : a = dst
              · subst h'; rw [List.filter_eq_nil_iff.mpr fun y hy => by
                  simp [show y ≠ a from fun he => ha (he ▸ hy)]]; simp
              · simp only [h', and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact ih htl
          exact h1nodup cfg.remotes hnd
        rw [h1, h3]; simp; exact h2 _
      cases hm : mlist with
      | nil => exact List.nil_sublist _
      | cons a tl =>
          rw [hm] at hlen
          have htl : tl = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
          subst htl
          have ha_m : a ∈ mlist := by rw [hm]; exact List.mem_cons_self
          obtain ⟨_, -, ha_eq⟩ := List.mem_map.mp (List.mem_of_mem_filter ha_m)
          rw [← ha_eq]; exact List.Sublist.refl _
  | received orig m brought stamp =>
      dsimp only [o]; rw [hobs]; unfold unifiedStepReceived; dsimp only
      cases m with
      | ping _ | sync _ => dsimp only; simp
      | edgeReport _ _ | feedback _ _ _ => dsimp only; split_ifs <;> simp
      | audio _ _ _ _ _ _ =>
          dsimp only; simp only [true_or, ↓reduceIte]; simp
      | pong t1 t2 t3 =>
          dsimp only; unfold unifiedReceivePong; simp only [↓reduceIte]
          have hbr0 : st0.blueRef = st.blueRef ∧ st0.edges = st.edges := by
            dsimp only [st0]; split_ifs <;> exact ⟨rfl, rfl⟩
          rw [hbr0.1, hbr0.2]
          cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
            up.knobs.slopePenFrac up.base e.reading _ with
          | none => simp
          | some _ =>
              dsimp only
              by_cases ho : orig = dst
              · subst ho
                by_cases hw : wasReady = true
                · simp [wasReady, hw]
                · have hwf : wasReady = false := Bool.eq_false_iff.mpr hw
                  simp only [wasReady, hwf, Bool.not_false, ↓reduceIte, decide_true,
                    Bool.true_and, Bool.false_or, List.map_cons, List.map_nil, List.filter_cons,
                    List.filter_nil, Msg.lane, and_self]
                  exact List.Sublist.refl _
              · by_cases hw : (edgeLookup (freshEdges up.base.adaptTime st.blueRef st.edges)
                    cfg.sender orig).isSome = true
                · simp [hw]
                · simp [hw, ho]

/-- **Sender `.report` (`Msg.sync`) budget room (`unifiedHostStateAt_sender_sync_room`):**
under `RealisticDeployContract`, at any `.timer` step `n` on `dep.sender`, if EVERY prior step
`k < n` within `[now - physRateBound, now]` on `dep.sender` had `wasReady = true` for `dst`, then
`laneRecentLen st.log .report dst now + 1 ≤ up.base.reportMsgs ∧ laneRecentFrames = 0`. -/
theorem unifiedHostStateAt_sender_sync_room (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) {knobs : UnifiedKnobs ℝ} (hk : UnifiedKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hC : RealisticDeployContract dep lookahead u)
    (hctrl_lo : 4 ≤ (knobs.ctrlMsgsCap : ℕ)) {n q : ℕ} {tm : Timer H} (dst : H)
    (htm : ((unifiedSolution dep lookahead c u knobs).states
      (unifiedWorld dep p) la n).timers[q]? = some tm) (htmh : tm.host = dep.sender)
    (hready_win :
      let σ := unifiedSolution dep lookahead c u knobs
      let w := unifiedWorld dep p
      let up := paramsOfDeployment dep lookahead c u knobs
      let now := (w.clock dep.sender).read tm.time
      ∀ k < n, now - (w.clock dep.sender).read (σ.eventTime w la k) ≤ physRateBound →
        let stK := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
        (edgeLookup (freshEdges up.base.adaptTime stK.blueRef stK.edges)
          dep.sender dst).isSome = true) :
    let w := unifiedWorld dep p
    let up := paramsOfDeployment dep lookahead c u knobs
    let st := unifiedHostStateAt dep lookahead c u knobs w la dep.sender n
    let now := (w.clock dep.sender).read tm.time
    laneRecentLen st.log .report dst now + 1 ≤ up.base.reportMsgs
      ∧ laneRecentFrames st.log .report dst now = 0 := by
  intro w up st now
  set σ := unifiedSolution dep lookahead c u knobs
  set cfg := UnifiedConfig.ofDeployment dep
  -- Step 1: Induction on `k ≤ n` tracking `st_k.log .report dst` on `[now - physRateBound, ∞)`.
  have hlog_sub_win : ∀ k ≤ n,
      let stK := unifiedHostStateAt dep lookahead c u knobs w la dep.sender k
      ((stK.log .report dst).filter fun x => decide (now - x.1 ≤ physRateBound)).Sublist
        ((((σ.states w la k).views dep.sender).filter
          fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound)).map
            fun e => (e.reading, 0)) := by
    intro k hk
    induction k with
    | zero => exact List.Sublist.refl _
    | succ j ih =>
        have hj_lt : j < n := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hj_lt)
        set cs := σ.states w la j
        obtain ⟨h', obs, hv, -, -⟩ := states_succ_cases σ w la j
        by_cases hh : dep.sender = h'
        · subst hh
          set ev : Event H R (Msg H R ℝ × CodedSend) :=
            ⟨(w.clock dep.sender).read (σ.eventTime w la j), obs⟩
          have hv_s : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
            rw [hv]; exact Function.update_self ..
          have hst1 :
              unifiedHostStateAt dep lookahead c u knobs w la dep.sender (j + 1)
              = (unifiedStepHost Nat.floor Int.floor cfg up dep.sender
                  (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
                  (toHostEvent ev)).1 := by
            unfold unifiedHostStateAt; rw [hv_s, List.map_append, List.map_singleton]
            unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only; rw [hst1, hv_s]
          have hsub := (unifiedStepHost_sender_report_log_sublist cfg up
            (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j)
            (toHostEvent ev) dst).filter (fun x : ℝ × ℕ => decide (now - x.1 ≤ physRateBound))
          refine hsub.trans ?_
          rw [List.filter_append, List.filter_append, List.map_append]
          refine List.Sublist.append ih' ?_
          by_cases hwin : now - ev.reading ≤ physRateBound
          · have hrdy : (edgeLookup (freshEdges up.base.adaptTime
                (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j).blueRef
                (unifiedHostStateAt dep lookahead c u knobs w la dep.sender j).edges)
                cfg.sender dst).isSome = true := hready_win j hj_lt hwin
            have hobs_tm : (match (toHostEvent ev).obs with | .timer => true | _ => false)
                = isTimerEvent ev := by rcases ev with ⟨_, o⟩; cases o <;> rfl
            simp only [hrdy, Bool.not_true, Bool.false_and, Bool.or_false, hobs_tm]
            by_cases htmE : isTimerEvent ev = true
            · have hwin' : decide (now - (toHostEvent ev).reading ≤ physRateBound) = true :=
                decide_eq_true hwin
              have hwin'' : decide (now - ev.reading ≤ physRateBound) = true := decide_eq_true hwin
              simp only [htmE, Bool.true_and, hwin', hwin'', List.filter_cons, List.filter_nil,
                ↓reduceIte, List.map_cons, List.map_nil]
              exact List.Sublist.refl _
            · simp [Bool.eq_false_iff.mpr htmE]
          · have hfalse : decide (now - (toHostEvent ev).reading ≤ physRateBound) = false :=
              decide_eq_false hwin
            have hobs_f : decide (now - ev.reading ≤ physRateBound) = false := decide_eq_false hwin
            simp only [List.filter_cons, hobs_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_nil, List.map_nil]
            split_ifs
            · rw [List.filter_cons, hfalse]; simp
            · exact List.nil_sublist _
        · have hv_s : (σ.states w la (j + 1)).views dep.sender = cs.views dep.sender := by
            rw [hv]; exact Function.update_of_ne hh ..
          dsimp only; unfold unifiedHostStateAt; rw [hv_s]; exact ih'
  have hsub_n := hlog_sub_win n le_rfl
  -- Step 2: Frame cost = 0, and timers in `[now - physRateBound, now)` ≤ `pingMsgs - 2`.
  have hfr0 : laneRecentFrames st.log .report dst now = 0 := by
    unfold laneRecentFrames
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, -, hEq⟩ := List.mem_map.mp (hsub_n.subset he')
    rw [← hEq]
  have hgrid := unified_timer_grid_run dep lookahead c u hk p la dep.sender n
  have hne : (σ.states w la n).views dep.sender ≠ [] := fun hnil => by
    have h0 : ((σ.states w la n).timers.countP fun v => decide (v.host = dep.sender)) = 0 :=
      hgrid.nil_no_timer hnil
    have hpos : 0 < List.countP (fun v => decide (v.host = dep.sender)) (σ.states w la n).timers :=
      List.countP_pos_iff.mpr ⟨tm, List.mem_of_getElem? htm, by simpa using htmh⟩
    omega
  obtain ⟨_, htm_spec⟩ := hgrid.nonnil_unique hne
  obtain ⟨⟨m, hm_eq⟩, htm_gt⟩ := htm_spec tm (List.mem_of_getElem? htm) htmh
  have htick : 0 < up.base.tick :=
    deriveUnifiedParams_tick_pos Nat.floor Real.sqrt cfg lookahead (ObjectiveWeights.ofWeights c)
      u knobs hk.adaptTime_pos
  set ts := (((σ.states w la n).views dep.sender).filter
    fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound)).map Event.reading
  have hts_len : ts.length ≤ Nat.floor (physRateBound / up.base.tick) := by
    refine timer_count_strict_lt_le htick (m := m) (l := ts) ?_ ?_ ?_
    · intro x hx; obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
      obtain ⟨he_v, he_p⟩ := List.mem_filter.mp he'
      exact hgrid.view_mult e he_v (Bool.and_eq_true_iff.mp he_p).1
    · refine List.pairwise_map.mpr ?_
      have hswap : (((σ.states w la n).views dep.sender).filter
            fun e => isTimerEvent e && decide (now - e.reading ≤ physRateBound))
          = (((σ.states w la n).views dep.sender).filter isTimerEvent).filter
              fun e => decide (now - e.reading ≤ physRateBound) := by
        rw [List.filter_filter]
        apply congrArg (fun f => List.filter f _)
        funext e; exact Bool.and_comm _ _
      rw [hswap]; exact hgrid.view_strict.sublist List.filter_sublist
    · intro x hx; obtain ⟨e, he', rfl⟩ := List.mem_map.mp hx
      obtain ⟨he_v, he_p⟩ := List.mem_filter.mp he'
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp he_p
      have hle := of_decide_eq_true h2
      have hlt := htm_gt e he_v h1
      change now = (m : ℝ) * up.base.tick at hm_eq
      exact ⟨by linarith, by linarith⟩
  have hpm_eq : 4 ≤ up.base.pingMsgs ∧ up.base.reportMsgs = up.base.pingMsgs
      ∧ up.base.tick = physRateBound / ((up.base.pingMsgs - 2 : ℕ) : ℝ) := by
    have hmsg := hC.messages_ge
    have hbuf := hC.capBuf_ge_two
    have hpm4 : 4 ≤ up.base.pingMsgs := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams, cfg, UnifiedConfig.ofDeployment,
        UnifiedConfig.capBlock]
      rw [Nat.max_eq_right (dep.devBlockSize_pos none)]
      exact le_min hctrl_lo (by omega)
    refine ⟨hpm4, rfl, ?_⟩
    dsimp only [up, paramsOfDeployment, deriveUnifiedParams, cfg, UnifiedConfig.ofDeployment,
      UnifiedConfig.capBlock] at hpm4 ⊢
    exact ite_eq_left (by omega)
  have hfl_eq : Nat.floor (physRateBound / up.base.tick) = up.base.pingMsgs - 2 := by
    rw [hpm_eq.2.2]
    have hpr : (0 : ℝ) < physRateBound := by unfold physRateBound; norm_num
    have hden : (0 : ℝ) < ((up.base.pingMsgs - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_div_cancel₀ hpr.ne', Nat.floor_natCast]
  refine ⟨?_, hfr0⟩
  have h1 := hsub_n.length_le
  rw [List.length_map] at h1 hts_len
  dsimp only [st] at h1 ⊢
  change ((unifiedHostStateAt dep lookahead c u knobs w la dep.sender n).log
    .report dst |>.filter fun e => decide (now - e.1 ≤ physRateBound)).length + 1
    ≤ up.base.reportMsgs
  omega

end SenderSyncRoom

/-! ## Section 3: Unconditional run-level `BlockAlignedHeld` & local `InHeld` no-eviction -/

section BlockAlignedRun

variable [DecidableEq H]

/-- A list of frames `fs` is block-aligned to block size `B` if membership in `fs` is constant on
every capture block `[b * B, (b + 1) * B)`. -/
def BlockAlignedList (B : ℕ) (fs : List ℕ) : Prop :=
  ∀ x ∈ fs, (x = 0 ∨ x - 1 ∉ fs → B ∣ x) ∧ (x + 1 ∉ fs → B ∣ (x + 1))

private theorem blockAlignedList_of_finset {B : ℕ} {F : Finset ℕ}
    (hF : ∀ x ∈ F, (x = 0 ∨ x - 1 ∉ F → B ∣ x) ∧ (x + 1 ∉ F → B ∣ (x + 1))) :
    BlockAlignedList B (F.sort (· ≤ ·)) := fun x hx => by
  have hx' := (Finset.mem_sort (· ≤ ·)).mp hx
  obtain ⟨h1, h2⟩ := hF x hx'
  exact ⟨fun h => h1 (h.imp_right fun hn hm => hn ((Finset.mem_sort (· ≤ ·)).mpr hm)),
    fun hn => h2 fun hm => hn ((Finset.mem_sort (· ≤ ·)).mpr hm)⟩

private theorem blockAligned_Ico {B a b : ℕ} :
    ∀ x ∈ Finset.Ico (a * B) (b * B),
      (x = 0 ∨ x - 1 ∉ Finset.Ico (a * B) (b * B) → B ∣ x)
        ∧ (x + 1 ∉ Finset.Ico (a * B) (b * B) → B ∣ (x + 1)) := by
  intro x hx
  rw [Finset.mem_Ico] at hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with rfl | hn
    · exact dvd_zero B
    · rw [Finset.mem_Ico] at hn
      have : x = a * B := by omega
      rw [this]; exact dvd_mul_left B a
  · rw [Finset.mem_Ico] at h
    have : x + 1 = b * B := by omega
    rw [this]; exact dvd_mul_left B b

private theorem blockAligned_biUnion {α : Type*} {B : ℕ} {S : Finset α} {f : α → Finset ℕ}
    (hf : ∀ i ∈ S, ∀ x ∈ f i, (x = 0 ∨ x - 1 ∉ f i → B ∣ x) ∧ (x + 1 ∉ f i → B ∣ (x + 1))) :
    ∀ x ∈ S.biUnion f,
      (x = 0 ∨ x - 1 ∉ S.biUnion f → B ∣ x) ∧ (x + 1 ∉ S.biUnion f → B ∣ (x + 1)) := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨h1, h2⟩ := hf i hi x hxi
  exact ⟨fun h => h1 (h.imp_right fun hn hm => hn (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)),
    fun hn => h2 fun hm => hn (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)⟩

private theorem blockAligned_fecGroup_recovered (k : ℕ+) (B g : ℕ) (S : Finset ℕ) :
    ∀ x ∈ (fecGroup k B g).recovered S,
      (x = 0 ∨ x - 1 ∉ (fecGroup k B g).recovered S → B ∣ x)
        ∧ (x + 1 ∉ (fecGroup k B g).recovered S → B ∣ (x + 1)) := by
  unfold FecGroup.recovered
  split_ifs
  · unfold FecGroup.frames
    exact blockAligned_biUnion fun i _ => blockAligned_Ico
  · exact blockAligned_biUnion fun i hi => by
      have hlt : i < (k : ℕ) := (Finset.mem_filter.mp hi).2
      dsimp only [FecGroup.needs, fecGroup]
      simp only [hlt, ↓reduceDIte]
      exact blockAligned_Ico

private theorem inHeld_foldl_insertHeld_iff' :
    ∀ (fs : List ℕ) (rs : List (ℕ × ℕ)), WellFormedHeld rs →
      ∀ x, InHeld (fs.foldl insertHeld rs) x ↔ InHeld rs x ∨ x ∈ fs := by
  intro fs; induction fs with
  | nil => intro _ _ _; simp
  | cons a tl ih =>
      intro rs hrs x
      rw [List.foldl_cons, ih _ (wellFormedHeld_insertHeld hrs a)]
      constructor
      · rintro (h1 | h2)
        · have himp : ∀ (l : List (ℕ × ℕ)), WellFormedHeld l →
              InHeld (insertHeld l a) x → x = a ∨ InHeld l x := by
            intro l; induction l with
            | nil =>
                intro _ ⟨z, hz, a1, a2⟩; simp [insertHeld] at hz; subst hz; exact Or.inl (by omega)
            | cons u rest ihr =>
                intro hwl hin; rcases u with ⟨lo, hi⟩
                have hlo := hwl (lo, hi) List.mem_cons_self
                have hrest : WellFormedHeld rest := fun z hz => hwl z (List.mem_cons_of_mem _ hz)
                unfold insertHeld at hin; split_ifs at hin
                · obtain ⟨z, hz, a1, a2⟩ := hin
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact Or.inl (by omega)
                  · exact Or.inr ⟨z, hz', a1, a2⟩
                · obtain ⟨z, hz, a1, a2⟩ := hin
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · by_cases hxa : x = a
                    · exact Or.inl hxa
                    · exact Or.inr ⟨(lo, hi), List.mem_cons_self, by omega, a2⟩
                  · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz', a1, a2⟩
                · exact Or.inr hin
                · cases rest with
                  | nil =>
                      obtain ⟨z, hz, a1, a2⟩ := hin; simp at hz; subst hz
                      by_cases hxa : x = a
                      · exact Or.inl hxa
                      · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, by omega⟩
                  | cons v rest2 =>
                      rcases v with ⟨lo2, hi2⟩; dsimp only at hin
                      have hlo2 := hrest (lo2, hi2) List.mem_cons_self
                      split_ifs at hin
                      · obtain ⟨z, hz, a1, a2⟩ := hin
                        rcases List.mem_cons.mp hz with rfl | hz'
                        · by_cases hxa : x = a
                          · exact Or.inl hxa
                          · by_cases hxh : x ≤ hi
                            · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, hxh⟩
                            · exact Or.inr ⟨(lo2, hi2),
                                List.mem_cons_of_mem _ List.mem_cons_self, by omega, a2⟩
                        · exact Or.inr
                            ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'), a1, a2⟩
                      · obtain ⟨z, hz, a1, a2⟩ := hin
                        rcases List.mem_cons.mp hz with rfl | hz'
                        · by_cases hxa : x = a
                          · exact Or.inl hxa
                          · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, by omega⟩
                        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz', a1, a2⟩
                · obtain ⟨z, hz, a1, a2⟩ := hin
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact Or.inr ⟨(lo, hi), List.mem_cons_self, a1, a2⟩
                  · exact (ihr hrest ⟨z, hz', a1, a2⟩).imp_right
                      fun ⟨z', hz'', b1, b2⟩ => ⟨z', List.mem_cons_of_mem _ hz'', b1, b2⟩
          rcases himp rs hrs h1 with rfl | hr
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hr
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rintro (hr | hmem)
        · exact Or.inl (inHeld_insertHeld_of_inHeld hrs hr a)
        · rcases List.mem_cons.mp hmem with rfl | htl'
          · exact Or.inl (inHeld_insertHeld_self hrs x)
          · exact Or.inr htl'

/-- Folding ANY `BlockAlignedList B fs` into a `BlockAlignedHeld B ranges` preserves
`BlockAlignedHeld B`! -/
theorem foldl_insertHeld_blockAlignedList {B : ℕ} {fs : List ℕ} {ranges : List (ℕ × ℕ)}
    (hfs : BlockAlignedList B fs) (hal : BlockAlignedHeld B ranges) :
    BlockAlignedHeld B (fs.foldl insertHeld ranges) := by
  have hss : StrictlySortedHeld (fs.foldl insertHeld ranges) := by
    have hstep : ∀ (l : List ℕ) (rs : List (ℕ × ℕ)), StrictlySortedHeld rs →
        StrictlySortedHeld (l.foldl insertHeld rs) := fun l => by
      induction l with
      | nil => intro _ h; exact h
      | cons a tl ih => intro rs hrs; exact ih _ (insertHeld_strictlySorted rs a hrs)
    exact hstep fs ranges ⟨fun iv hiv => (hal.1 iv hiv).1, hal.2⟩
  have hiff := inHeld_foldl_insertHeld_iff' fs ranges fun x hx => (hal.1 x hx).1
  refine ⟨fun iv hiv => ⟨hss.1 iv hiv, ?_, ?_⟩, hss.2⟩
  · have hin_lo : InHeld (fs.foldl insertHeld ranges) iv.1 := ⟨iv, hiv, le_rfl, hss.1 iv hiv⟩
    by_cases h0 : iv.1 = 0
    · rw [h0]; exact dvd_zero B
    · have hnot_pred : ¬ InHeld (fs.foldl insertHeld ranges) (iv.1 - 1) := by
        rintro ⟨iv', hiv', h1, h2⟩
        obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hiv
        obtain ⟨i', hi', hi'eq⟩ := List.getElem_of_mem hiv'
        rcases lt_trichotomy i' i with hlt | rfl | hgt
        · have hgap := (List.pairwise_iff_getElem.mp hss.2) i' i hi' hi hlt
          rw [hi'eq, hieq] at hgap; omega
        · have heq := hi'eq.symm.trans hieq; subst heq; omega
        · have hgap := (List.pairwise_iff_getElem.mp hss.2) i i' hi hi' hgt
          have hle1 := hss.1 iv hiv; have hle2 := hss.1 iv' hiv'
          rw [hi'eq, hieq] at hgap; omega
      rcases (hiff iv.1).mp hin_lo with ⟨ivR, hivR, hR1, hR2⟩ | hmem_fs
      · have hnotR : ¬ InHeld ranges (iv.1 - 1) := fun h => hnot_pred ((hiff _).mpr (Or.inl h))
        have heq_lo : iv.1 = ivR.1 := by
          by_contra hne; exact hnotR ⟨ivR, hivR, by omega, by omega⟩
        rw [heq_lo]; exact (hal.1 ivR hivR).2.1
      · exact (hfs iv.1 hmem_fs).1 (Or.inr fun h => hnot_pred ((hiff _).mpr (Or.inr h)))
  · have hin_hi : InHeld (fs.foldl insertHeld ranges) iv.2 := ⟨iv, hiv, hss.1 iv hiv, le_rfl⟩
    have hnot_succ : ¬ InHeld (fs.foldl insertHeld ranges) (iv.2 + 1) := by
      rintro ⟨iv', hiv', h1, h2⟩
      obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hiv
      obtain ⟨i', hi', hi'eq⟩ := List.getElem_of_mem hiv'
      rcases lt_trichotomy i' i with hlt | rfl | hgt
      · have hgap := (List.pairwise_iff_getElem.mp hss.2) i' i hi' hi hlt
        have hle1 := hss.1 iv hiv; have hle2 := hss.1 iv' hiv'
        rw [hi'eq, hieq] at hgap; omega
      · have heq := hi'eq.symm.trans hieq; subst heq; omega
      · have hgap := (List.pairwise_iff_getElem.mp hss.2) i i' hi hi' hgt
        rw [hi'eq, hieq] at hgap; omega
    rcases (hiff iv.2).mp hin_hi with ⟨ivR, hivR, hR1, hR2⟩ | hmem_fs
    · have hnotR : ¬ InHeld ranges (iv.2 + 1) := fun h => hnot_succ ((hiff _).mpr (Or.inl h))
      have heq_hi : iv.2 = ivR.2 := by
        by_contra hne; exact hnotR ⟨ivR, hivR, by omega, by omega⟩
      rw [heq_hi]; exact (hal.1 ivR hivR).2.2
    · exact (hfs iv.2 hmem_fs).2 fun h => hnot_succ ((hiff _).mpr (Or.inr h))

private theorem unifiedSolution_handedNext_mono (dep : Deployment H R) (lookahead : ℕ+)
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

private theorem unifiedSolution_send_shape (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (h₀ : H)
    (vs : List (Event H R (Msg H R ℝ × CodedSend)))
    {s : H × Msg H R ℝ × CodedSend}
    (hs : s ∈ (unifiedSolution dep lookahead c u knobs h₀ vs).sends) :
    let up := paramsOfDeployment dep lookahead c u knobs
    s.2.2 = .raw ∅ ∨ ∃ g i, s.2.2 = .fec (fecGroup up.base.fecK (dep.devBlockSize none) g) i := by
  intro up
  set cfg := UnifiedConfig.ofDeployment dep
  have hcb_eq : cfg.capBlock = dep.devBlockSize none := by
    unfold cfg UnifiedConfig.ofDeployment UnifiedConfig.capBlock
    exact Nat.max_eq_right (dep.devBlockSize_pos none)
  change s ∈ ((runUnifiedHostStep Nat.floor Int.floor cfg up h₀
      (vs.map toHostEvent)).2.toCodedAction up.base.fecK cfg.capBlock).sends at hs
  unfold HostAction.toCodedAction at hs
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
  cases hx : x.2.2 with
  | none => exact Or.inl rfl
  | some gi => exact Or.inr ⟨gi.1, gi.2, by rw [← hcb_eq]; rfl⟩

private theorem unifiedStepHost_held_eq (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (e : HostEvent H R ℝ) :
    (unifiedStepHost Nat.floor Int.floor cfg up h st e).1.held = match e.obs with
      | .handed frames _ => addHeld up.base.cacheCap st.held (frames.map Prod.fst)
      | .received _ _ brought _ => addHeld up.base.cacheCap st.held brought
      | .asked _ _ _ => st.held | .timer => st.held := by
  rcases e with ⟨now, obs⟩; unfold unifiedStepHost; dsimp only
  set st0 := if st.ticking then st else { st with epochStart := now }
  have hH0 : st0.held = st.held := by dsimp only [st0]; split_ifs <;> rfl
  have hAS : ∀ b info,
      (unifiedApplySync up.knobs.latGrid
        { st0 with held := addHeld up.base.cacheCap st0.held b } info).held
        = addHeld up.base.cacheCap st.held b := fun b info => by
    unfold unifiedApplySync; dsimp only; rw [hH0]; split_ifs <;> rfl
  cases obs with
  | handed _ _ => simp [unifiedStepHanded, hH0]
  | asked _ _ _ => simp [unifiedStepAsked, hH0]
  | timer => unfold unifiedStepTimer; by_cases hh : h = cfg.sender <;> simp [hh, hH0]
  | received origin contents brought _ =>
      unfold unifiedStepReceived; dsimp only
      cases contents with
      | ping _ => dsimp only; split_ifs <;> simp [hH0]
      | pong _ _ _ =>
          unfold unifiedReceivePong; dsimp only
          by_cases hh : h = cfg.sender <;> simp only [hh, ↓reduceIte]
          · cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
              up.knobs.slopePenFrac up.base now _ <;> simp [hH0]
          · split_ifs <;> simp [hH0]
      | edgeReport _ _ => dsimp only; split_ifs <;> simp [hH0]
      | sync info =>
          dsimp only; split_ifs
          · simp [hH0]
          · exact hAS brought info
      | audio _ _ _ _ _ info =>
          dsimp only; split_ifs
          · simp [hH0]
          · unfold unifiedReceiveAudio; dsimp only; exact hAS brought info
      | feedback _ _ _ =>
          dsimp only; split_ifs
          · unfold unifiedReceiveFeedback; dsimp only; simp [hH0]
          · simp [hH0]

private theorem runUnifiedHostStep_append (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (es : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    (runUnifiedHostStep Nat.floor Int.floor cfg up h (es ++ [e])).1
      = (unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h es).1 e).1 := by
  unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem arrival_step_views_self {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {n q : ℕ} {m : InFlight H (Msg × CodedSend)}
    (he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due
      = some (.arrival q)) (hq : (σ.states w la n).inFlight[q]? = some m) :
    (σ.states w la (n + 1)).views m.destination = (σ.states w la n).views m.destination
      ++ [⟨(w.clock m.destination).read m.arrival,
          .received m.origin m.contents ((σ.states w la n).brought m)
            ((w.clock m.destination).read m.reached)⟩] := by
  change ((σ.states w la n).step σ w la).views m.destination = _
  unfold CodedState.step; rw [he]; dsimp only; rw [hq]; dsimp only
  rw [handle_views_eq, Function.update_self]

private theorem sendAll_inFlight_inv (k : ℕ+) (B : ℕ) (w : World H R) (h₀ : H) (t₀ : Time)
    (held : Finset ℕ) (bound : ℕ) :
    ∀ (sends : List (H × Msg H R ℝ × CodedSend)) (st' : CodedState H R (Msg H R ℝ)),
      (∀ s ∈ sends, s.2.2 = .raw ∅ ∨ ∃ g i, s.2.2 = .fec (fecGroup k B g) i) →
      (∀ j ∈ held, j < bound) →
      (∀ m' ∈ st'.inFlight,
        (m'.contents.2 = .raw ∅ ∨ ∃ g i, m'.contents.2 = .fec (fecGroup k B g) i)
          ∧ ∀ j ∈ m'.contents.2.needs, j < bound) →
      ∀ m' ∈ (st'.sendAll w h₀ t₀ held sends).inFlight,
        (m'.contents.2 = .raw ∅ ∨ ∃ g i, m'.contents.2 = .fec (fecGroup k B g) i)
          ∧ ∀ j ∈ m'.contents.2.needs, j < bound
  | [], _, _, _, hst', _, hm' => hst' _ hm'
  | s :: tl, st', hs, hhd, hst', m', hm' =>
      sendAll_inFlight_inv k B w h₀ t₀ held bound tl _
        (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hhd
        (fun m'' hm'' => by
          unfold CodedState.send at hm''; dsimp only at hm''; split at hm''
          · rcases List.mem_append.mp hm'' with h1 | h2
            · exact hst' m'' h1
            · rw [List.mem_singleton.mp h2]; dsimp only
              refine ⟨?_, fun j hj => hhd j ?_⟩
              · rcases hs s List.mem_cons_self with hraw | ⟨g, i, hfec⟩
                · rw [hraw]; exact Or.inl rfl
                · rw [hfec]; unfold CodedSend.authorize; dsimp only
                  split_ifs
                  · exact Or.inr ⟨g, i, rfl⟩
                  · exact Or.inl rfl
              · cases hc : s.2.2 with
                | raw F =>
                    rw [hc] at hj; unfold CodedSend.authorize CodedSend.needs at hj
                    exact (Finset.mem_filter.mp hj).2
                | fec g i =>
                    rw [hc] at hj; unfold CodedSend.authorize at hj; dsimp only at hj
                    split_ifs at hj with hsub
                    · exact hsub hj
                    · exact (Finset.notMem_empty _ hj).elim
          · exact hst' m'' hm'')
        m' hm'

private theorem handle_inFlight_inv (k : ℕ+) (B : ℕ) (σ : CodedSolution H R (Msg H R ℝ))
    (w : World H R) (la : ℕ+) (cs₀ : CodedState H R (Msg H R ℝ)) (h₀ : H) (t₀ : Time)
    (obs₀ : Observation H R (Msg H R ℝ × CodedSend)) (bound : ℕ)
    (hsends : ∀ s ∈ (σ h₀ (cs₀.views h₀ ++ [⟨(w.clock h₀).read t₀, obs₀⟩])).sends,
      s.2.2 = .raw ∅ ∨ ∃ g i, s.2.2 = .fec (fecGroup k B g) i)
    (hfl : ∀ m ∈ cs₀.inFlight,
      (m.contents.2 = .raw ∅ ∨ ∃ g i, m.contents.2 = .fec (fecGroup k B g) i)
        ∧ ∀ j ∈ m.contents.2.needs, j < bound)
    (hhd : ∀ j ∈ cs₀.held h₀ ∪ obs₀.frames, j < bound) :
    ∀ m ∈ (cs₀.handle σ w la h₀ t₀ obs₀).inFlight,
      (m.contents.2 = .raw ∅ ∨ ∃ g i, m.contents.2 = .fec (fecGroup k B g) i)
        ∧ ∀ j ∈ m.contents.2.needs, j < bound := fun m hm => by
  unfold CodedState.handle at hm; dsimp only at hm
  exact sendAll_inFlight_inv k B w h₀ t₀ (cs₀.held h₀ ∪ obs₀.frames) bound _
    (cs₀.observe w h₀ t₀ obs₀) hsends hhd hfl m hm

private theorem unifiedSolution_handle_inFlight_inv (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    (cs₀ : CodedState H R (Msg H R ℝ)) (h₀ : H) (t₀ : Time)
    (obs₀ : Observation H R (Msg H R ℝ × CodedSend)) (bound : ℕ)
    (hfl :
      let up := paramsOfDeployment dep lookahead c u knobs
      ∀ m ∈ cs₀.inFlight,
        (m.contents.2 = .raw ∅ ∨ ∃ g i, m.contents.2 = .fec (fecGroup up.base.fecK
            (dep.devBlockSize none) g) i)
          ∧ ∀ j ∈ m.contents.2.needs, j < bound)
    (hhd : ∀ j ∈ cs₀.held h₀ ∪ obs₀.frames, j < bound) :
    let σ := unifiedSolution dep lookahead c u knobs
    let up := paramsOfDeployment dep lookahead c u knobs
    ∀ m ∈ (cs₀.handle σ w la h₀ t₀ obs₀).inFlight,
      (m.contents.2 = .raw ∅ ∨ ∃ g i, m.contents.2 = .fec (fecGroup up.base.fecK
          (dep.devBlockSize none) g) i)
        ∧ ∀ j ∈ m.contents.2.needs, j < bound :=
  handle_inFlight_inv (paramsOfDeployment dep lookahead c u knobs).base.fecK
    (dep.devBlockSize none) (unifiedSolution dep lookahead c u knobs) w la cs₀ h₀ t₀
    obs₀ bound
    (fun _ hs => unifiedSolution_send_shape dep lookahead c u knobs h₀ _ hs)
    hfl hhd

/-- **Unconditional run-level `BlockAlignedHeld` & frame upper bound** along every `UnifiedWorld`
run of `unifiedSolution`: at EVERY step `n` and EVERY host `h`, `st.held` is `BlockAlignedHeld B_c`
and every frame in `cs.held h` (and every interval endpoint in `st.held`) is strictly below
`cs.handedNext * B_c`! -/
theorem unifiedHostStateAt_blockAlignedHeld (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let B := dep.devBlockSize none
    let cs := σ.states w la n
    (∀ h : H, BlockAlignedHeld B
        (unifiedHostStateAt dep lookahead c u knobs w la h n).held)
      ∧ (∀ h : H, ∀ j ∈ cs.held h, j < cs.handedNext * B)
      ∧ (∀ m ∈ cs.inFlight,
          (m.contents.2 = .raw ∅
            ∨ ∃ g i, m.contents.2 = .fec (fecGroup (paramsOfDeployment dep lookahead c u
                knobs).base.fecK B g) i)
          ∧ ∀ j ∈ m.contents.2.needs, j < cs.handedNext * B)
      ∧ (∀ h g, ∀ i ∈ cs.symbols h g, ∀ j ∈ g.needs i, j < cs.handedNext * B) := by
  intro σ w B
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u knobs
  induction n with
  | zero =>
      exact ⟨fun _ => ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩,
        fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ h => (List.not_mem_nil h).elim,
        fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
      obtain ⟨ihAl, ihHd, ihFl, ihSym⟩ := ih
      set cs := σ.states w la k
      obtain ⟨e₀, he₀⟩ := earliest_exists (cs.toState.key w) cs.toState.due_ne_nil
      have hmem := (earliest_spec _ _ _ he₀).1
      have hstep_eq : σ.states w la (k + 1) = cs.step σ w la := rfl
      rcases cs.toState.mem_due hmem with rfl | ⟨r₀, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · -- Case 1: `.handed cs.handedNext`
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock dep.sender).read (w.source.handed cs.handedNext),
            .handed ((w.source.brings cs.handedNext).map fun m => (m, w.target m))
              (w.source.reported cs.handedNext)⟩
        have hnext : σ.states w la (k + 1) =
            { cs.handle σ w la dep.sender (w.source.handed cs.handedNext) ev.observation
              with handedNext := cs.handedNext + 1 } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        have hobs_lt : ∀ j ∈ ev.observation.frames, j < (cs.handedNext + 1) * B := by
          intro j hj
          dsimp only [ev, Observation.frames] at hj
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
          change m ∈ if w.source.kept cs.handedNext then w.source.block cs.handedNext else [] at hm
          split_ifs at hm
          · change m ∈ List.range' (cs.handedNext * B)
              ((cs.handedNext + 1) * B - cs.handedNext * B) at hm
            rw [List.mem_range'_1] at hm
            have : cs.handedNext * B ≤ (cs.handedNext + 1) * B :=
              Nat.mul_le_mul_right B (Nat.le_succ _)
            omega
          · cases hm
        have hlt_mono : cs.handedNext * B ≤ (cs.handedNext + 1) * B :=
          Nat.mul_le_mul_right B (Nat.le_succ _)
        refine ⟨fun h => ?_, fun h j hj => ?_, ?_, fun h g i hi j hj => ?_⟩
        · by_cases hh : h = dep.sender
          · subst hh
            have hv : (σ.states w la (k + 1)).views dep.sender = cs.views dep.sender ++ [ev] := by
              rw [hnext]
              exact (congrFun (handle_views_eq σ w la cs dep.sender _ _) dep.sender).trans
                (Function.update_self ..)
            unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append,
              unifiedStepHost_held_eq]
            dsimp only [toHostEvent, toObs, ev]
            unfold addHeld; refine blockAlignedHeld_drop ?_ _
            have hmap_eq : (((w.source.brings cs.handedNext).map fun m => (m, w.target m)).map
                Prod.fst) = w.source.brings cs.handedNext := by
              simp [List.map_map, Function.comp_def]
            rw [hmap_eq]
            change BlockAlignedHeld B ((if w.source.kept cs.handedNext then
              w.source.block cs.handedNext else []).foldl insertHeld _)
            by_cases hk : w.source.kept cs.handedNext = true
            · rw [ite_eq_left hk]
              have hblk : w.source.block cs.handedNext = List.range' (cs.handedNext * B) B := by
                change List.range' (cs.handedNext * B)
                  ((cs.handedNext + 1) * B - cs.handedNext * B) = _
                rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
              rw [hblk]
              exact foldl_insertHeld_block_aligned (dep.devBlockSize_pos none) cs.handedNext
                (ihAl dep.sender)
            · rw [ite_eq_right hk]; exact ihAl dep.sender
          · have hv : (σ.states w la (k + 1)).views h = cs.views h := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs dep.sender _ _) h).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ihAl h
        · rw [hnext] at hj ⊢; dsimp only at hj ⊢
          rw [CodedState.handle_held] at hj
          split_ifs at hj
          · rcases Finset.mem_union.mp hj with h1 | h2
            · exact (ihHd dep.sender j h1).trans_le hlt_mono
            · exact hobs_lt j h2
          · exact (ihHd h j hj).trans_le hlt_mono
        · rw [hnext]; dsimp only
          exact unifiedSolution_handle_inFlight_inv dep lookahead c u knobs w la
            cs dep.sender _ ev.observation ((cs.handedNext + 1) * B)
            (fun m hm => ⟨(ihFl m hm).1, fun j hj => ((ihFl m hm).2 j hj).trans_le hlt_mono⟩)
            (fun j hj => (Finset.mem_union.mp hj).elim
              (fun h1 => (ihHd dep.sender j h1).trans_le hlt_mono) (hobs_lt j))
        · rw [hnext] at hi ⊢; dsimp only at hi ⊢
          rw [CodedState.handle_symbols] at hi
          have hsym_eq : cs.symbolsAfter dep.sender ev.observation = cs.symbols dep.sender := rfl
          split_ifs at hi
          · rw [hsym_eq] at hi; exact (ihSym dep.sender g i hi j hj).trans_le hlt_mono
          · exact (ihSym h g i hi j hj).trans_le hlt_mono
      · -- Case 2: `.asked r₀`
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock (dep.host r₀)).read ((w.speaker r₀).asked (cs.askedNext r₀)),
            .asked r₀ ((w.speaker r₀).block (cs.askedNext r₀))
              ((w.speaker r₀).reported (cs.askedNext r₀))⟩
        have hnext : σ.states w la (k + 1) =
            { cs.handle σ w la (dep.host r₀) ((w.speaker r₀).asked (cs.askedNext r₀)) ev.observation
              with askedNext := Function.update cs.askedNext r₀ (cs.askedNext r₀ + 1) } := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]; dsimp +zetaHave only; rfl
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by
          rw [hnext]; exact (CodedState.sendAll_fields w (dep.host r₀) _ _ _ _).2.2.1
        refine ⟨fun h => ?_, fun h j hj => ?_, ?_, fun h g i hi j hj => ?_⟩
        · by_cases hh : h = dep.host r₀
          · subst hh
            have hv : (σ.states w la (k + 1)).views (dep.host r₀)
                = cs.views (dep.host r₀) ++ [ev] := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) _).trans
                (Function.update_self ..)
            unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append,
              unifiedStepHost_held_eq]
            exact ihAl (dep.host r₀)
          · have hv : (σ.states w la (k + 1)).views h = cs.views h := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) h).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ihAl h
        · rw [hhn]; rw [hnext] at hj; dsimp only at hj; rw [CodedState.handle_held] at hj
          split_ifs at hj
          · rcases Finset.mem_union.mp hj with h1 | h2
            · exact ihHd _ j h1
            · exact (Finset.notMem_empty j h2).elim
          · exact ihHd h j hj
        · rw [hhn, hnext]; dsimp only
          exact unifiedSolution_handle_inFlight_inv dep lookahead c u knobs w la
            cs (dep.host r₀) _ ev.observation (cs.handedNext * B) ihFl
            (fun j hj => (Finset.mem_union.mp hj).elim (ihHd _ j)
              (fun h2 => (Finset.notMem_empty j h2).elim))
        · rw [hhn]; rw [hnext] at hi; dsimp only at hi; rw [CodedState.handle_symbols] at hi
          have hsym_eq :
              cs.symbolsAfter (dep.host r₀) ev.observation = cs.symbols (dep.host r₀) := rfl
          split_ifs at hi
          · rw [hsym_eq] at hi; exact ihSym _ g i hi j hj
          · exact ihSym h g i hi j hj
      · -- Case 3: `.arrival q`
        set cs₁ : CodedState H R (Msg H R ℝ) := { cs with inFlight := cs.inFlight.eraseIdx q }
        set m := cs.inFlight[q]
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock m.destination).read m.arrival,
            .received m.origin m.contents (cs.brought m) ((w.clock m.destination).read m.reached)⟩
        have hnext : σ.states w la (k + 1) = cs₁.handle σ w la m.destination m.arrival
            ev.observation := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by
          rw [hnext]; exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
        have hm_mem : m ∈ cs.inFlight := List.getElem_mem hq
        have hm_spec := ihFl m hm_mem
        have hbrought_lt : ∀ j ∈ cs.brought m, j < cs.handedNext * B := fun j hj => by
          unfold CodedState.brought at hj
          cases hc2 : m.contents.2 with
          | raw F => rw [hc2] at hj; exact hm_spec.2 j (by simpa [hc2, CodedSend.needs] using hj)
          | fec g i =>
              rw [hc2] at hj
              obtain ⟨i', hi', hni'⟩ := FecGroup.exists_needs_of_mem_recovered hj
              rcases Finset.mem_insert.mp hi' with rfl | hsym
              · exact hm_spec.2 j (by simpa [hc2, CodedSend.needs] using hni')
              · exact ihSym m.destination g i' hsym j hni'
        have hbrought_al : BlockAlignedList B ((cs.brought m).sort (· ≤ ·)) := by
          refine blockAlignedList_of_finset ?_
          unfold CodedState.brought
          rcases hm_spec.1 with hraw | ⟨gId, i, hfec⟩
          · rw [hraw]; intro _ hx; exact (Finset.notMem_empty _ hx).elim
          · rw [hfec]; exact blockAligned_fecGroup_recovered up.base.fecK B gId _
        refine ⟨fun h => ?_, fun h j hj => ?_, ?_, fun h g i hi j hj => ?_⟩
        · by_cases hh : h = m.destination
          · subst hh
            have hv : (σ.states w la (k + 1)).views m.destination
                = cs.views m.destination ++ [ev] := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) _).trans
                (Function.update_self ..)
            unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append,
              unifiedStepHost_held_eq]
            dsimp only [toHostEvent, toObs, ev]
            unfold addHeld
            exact blockAlignedHeld_drop (foldl_insertHeld_blockAlignedList hbrought_al (ihAl _)) _
          · have hv : (σ.states w la (k + 1)).views h = cs.views h := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) h).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ihAl h
        · rw [hhn]; rw [hnext] at hj; rw [CodedState.handle_held] at hj
          split_ifs at hj
          · rcases Finset.mem_union.mp hj with h1 | h2
            · exact ihHd _ j h1
            · exact hbrought_lt j h2
          · exact ihHd h j hj
        · rw [hhn, hnext]
          exact unifiedSolution_handle_inFlight_inv dep lookahead c u knobs w la
            cs₁ m.destination m.arrival ev.observation (cs.handedNext * B)
            (fun m' hm' => ihFl m' ((List.eraseIdx_sublist _ _).subset hm'))
            (fun j hj => (Finset.mem_union.mp hj).elim (ihHd _ j) (hbrought_lt j))
        · rw [hhn]; rw [hnext] at hi; rw [CodedState.handle_symbols] at hi
          split_ifs at hi with hh
          · dsimp only [CodedState.symbolsAfter, ev] at hi
            rcases hmc : m.contents with ⟨msg, csend⟩
            rw [hmc] at hi
            cases csend with
            | raw _ => exact ihSym m.destination g i hi j hj
            | fec g' i' =>
                dsimp only at hi
                classical
                by_cases hg : g = g'
                · subst hg; rw [Function.update_self] at hi
                  rcases Finset.mem_insert.mp hi with rfl | hold
                  · exact hm_spec.2 j (by simpa [hmc, CodedSend.needs] using hj)
                  · exact ihSym m.destination g i hold j hj
                · rw [Function.update_of_ne hg] at hi; exact ihSym m.destination g i hi j hj
          · exact ihSym h g i hi j hj
      · -- Case 4: `.timer q`
        set cs₁ : CodedState H R (Msg H R ℝ) := { cs with timers := cs.timers.eraseIdx q }
        set ev : Event H R (Msg H R ℝ × CodedSend) :=
          ⟨(w.clock cs.timers[q].host).read cs.timers[q].time, .timer⟩
        have hnext : σ.states w la (k + 1) = cs₁.handle σ w la cs.timers[q].host
            cs.timers[q].time .timer := by
          rw [hstep_eq]; unfold CodedState.step; rw [he₀]
          simp only [List.getElem?_eq_getElem hq]; rfl
        have hhn : (σ.states w la (k + 1)).handedNext = cs.handedNext := by
          rw [hnext]; exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
        refine ⟨fun h => ?_, fun h j hj => ?_, ?_, fun h g i hi j hj => ?_⟩
        · by_cases hh : h = cs.timers[q].host
          · subst hh
            have hv : (σ.states w la (k + 1)).views cs.timers[q].host
                = cs.views cs.timers[q].host ++ [ev] := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) _).trans
                (Function.update_self ..)
            unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append,
              unifiedStepHost_held_eq]
            exact ihAl _
          · have hv : (σ.states w la (k + 1)).views h = cs.views h := by
              rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) h).trans
                (Function.update_of_ne hh ..)
            unfold unifiedHostStateAt; rw [hv]; exact ihAl h
        · rw [hhn]; rw [hnext] at hj; rw [CodedState.handle_held] at hj
          split_ifs at hj
          · rcases Finset.mem_union.mp hj with h1 | h2
            · exact ihHd _ j h1
            · exact (Finset.notMem_empty j h2).elim
          · exact ihHd h j hj
        · rw [hhn, hnext]
          exact unifiedSolution_handle_inFlight_inv dep lookahead c u knobs w la
            cs₁ cs.timers[q].host cs.timers[q].time .timer (cs.handedNext * B)
            ihFl (fun j hj => (Finset.mem_union.mp hj).elim (ihHd _ j)
              (fun h2 => (Finset.notMem_empty j h2).elim))
        · rw [hhn]; rw [hnext] at hi; rw [CodedState.handle_symbols] at hi
          have hsym_eq : cs₁.symbolsAfter cs.timers[q].host .timer = cs.symbols cs.timers[q].host :=
            rfl
          split_ifs at hi
          · rw [hsym_eq] at hi; exact ihSym _ g i hi j hj
          · exact ihSym h g i hi j hj

/-- **Local-in-time `InHeld` persistence (`unifiedHostStateAt_inHeld_of_recent_block`):**
once frame `j` is in `InHeld (stAt n₀).held`, it remains in `InHeld (stAt N).held` at EVERY step
`N ≥ n₀` satisfying `(σ.states w la N).handedNext ≤ j / B_c + up.base.cacheCap` (`~10 s`) —
completely independent of earlier drops or out-of-order FEC/ARQ deliveries! -/
theorem unifiedHostStateAt_inHeld_of_recent_block (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+)
    (h : H) {n₀ N j : ℕ} (hle : n₀ ≤ N) :
    let σ := unifiedSolution dep lookahead c u knobs
    let w := unifiedWorld dep p
    let B := dep.devBlockSize none
    let up := paramsOfDeployment dep lookahead c u knobs
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    InHeld (stAt n₀).held j →
      (σ.states w la N).handedNext ≤ j / B + up.base.cacheCap →
      InHeld (stAt N).held j := by
  intro σ w B up stAt hin₀ hrec
  have hhn_mono : ∀ {a b : ℕ}, a ≤ b →
      (σ.states w la a).handedNext ≤ (σ.states w la b).handedNext := fun hab =>
    unifiedSolution_handedNext_mono dep lookahead c u knobs w la hab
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
        have hba_m := (unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs
          p la m).1 h
        have hhd_m := (unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs
          p la m).2.1 h
        have hsub_m := (unifiedHostStateAt_held_subset dep lookahead c u knobs
          w la h m).2
        have hmerged_al := foldl_insertHeld_blockAlignedList hfs_al hba_m
        have hmerged_in : InHeld (fs.foldl insertHeld (stAt m).held) j :=
          (inHeld_foldl_insertHeld_iff' fs (stAt m).held (fun x hx => (hba_m.1 x hx).1) j).mpr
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
        exact inHeld_drop_of_blockAligned hB_pos hmerged_al hmerged_lt hmerged_in
          (by rw [hbMax_def]; dsimp only [B] at *; omega)
      -- Now dispatch the 4 step cases for `m → m + 1`!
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
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs dep.sender _ _) _).trans
              (Function.update_self ..)
          have hEq : (stAt (m + 1)).held
              = addHeld up.base.cacheCap (stAt m).held (w.source.brings cs.handedNext) := by
            dsimp only [stAt]; unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append,
              unifiedStepHost_held_eq]
            dsimp only [toHostEvent, toObs, ev]
            have hfs : List.map Prod.fst (List.map (fun x => (x, w.target x))
                (w.source.brings cs.handedNext)) = w.source.brings cs.handedNext := by
              simp [List.map_map, Function.comp_def]
            rw [hfs]
          refine hstep_drop (w.source.brings cs.handedNext) hEq ?_ ?_
          · change BlockAlignedList B
              (if w.source.kept cs.handedNext then w.source.block cs.handedNext else [])
            by_cases hk : w.source.kept cs.handedNext = true
            · rw [ite_eq_left hk]
              intro x hx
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
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs dep.sender _ _) h).trans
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
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) _).trans
              (Function.update_self ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢
          rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append]
          rw [unifiedStepHost_held_eq (UnifiedConfig.ofDeployment dep) up (dep.host r₀) _ _]
          exact hin_m
        · have hv : (σ.states w la (m + 1)).views h = cs.views h := by
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs (dep.host r₀) _ _) h).trans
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
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) _).trans
              (Function.update_self ..)
          have hEq : (stAt (m + 1)).held
              = addHeld up.base.cacheCap (stAt m).held ((cs.brought msg).sort (· ≤ ·)) := by
            dsimp only [stAt]; unfold unifiedHostStateAt
            rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append]
            exact unifiedStepHost_held_eq (UnifiedConfig.ofDeployment dep) up msg.destination _ _
          have hinv := unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs
            p la m
          have hms := hinv.2.2.1 msg (List.getElem_mem hq)
          have hhn_eq : (σ.states w la (m + 1)).handedNext = cs.handedNext := by
            rw [hnext]; exact (CodedState.sendAll_fields w _ _ _ _ _).2.2.1
          refine hstep_drop ((cs.brought msg).sort (· ≤ ·)) hEq ?_ ?_
          · refine blockAlignedList_of_finset ?_
            unfold CodedState.brought
            rcases hms.1 with hraw | ⟨gId, i, hfec⟩
            · rw [hraw]; intro _ hx; exact (Finset.notMem_empty _ hx).elim
            · rw [hfec]; exact blockAligned_fecGroup_recovered up.base.fecK B gId _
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
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) h).trans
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
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) _).trans
              (Function.update_self ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢
          rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append]
          rw [unifiedStepHost_held_eq (UnifiedConfig.ofDeployment dep) up cs.timers[q].host _ _]
          exact hin_m
        · have hv : (σ.states w la (m + 1)).views h = cs.views h := by
            rw [hnext]; exact (congrFun (handle_views_eq σ w la cs₁ _ _ _) h).trans
              (Function.update_of_ne hh ..)
          dsimp only [stAt] at hin_m ⊢; unfold unifiedHostStateAt at hin_m ⊢; rw [hv]; exact hin_m

/-- **Zero-`hnoEvict` remote coded delivery into `UnifiedState.held`:**
if a systematic, ARQ, or `fecK`-th MDS-FEC parity symbol of block `b` arrives at host `h` at step
`n`, then at EVERY step `N ≥ n + 1` with `(σ.states w la N).handedNext ≤ b + up.base.cacheCap`
(`~10 s`), EVERY frame `j ∈ [b * B_c, (b + 1) * B_c)` lies in `InHeld (stAt N).held j`! -/
theorem unifiedHostStateAt_remote_held_of_delivered_local (dep : Deployment H R) (lookahead : ℕ+)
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
      (σ.states w la N).handedNext ≤ b + up.base.cacheCap →
      ∀ j ∈ Finset.Ico (b * B) ((b + 1) * B), InHeld (stAt N).held j := by
  intro σ w B up stAt he hq hdst hsym hrec hN hrecent j hj
  have hB_pos := dep.devBlockSize_pos none
  have hdiv_j : j / B = b := by
    rw [Finset.mem_Ico] at hj
    have h1 : b ≤ j / B := (Nat.le_div_iff_mul_le hB_pos).mpr hj.1
    have h2 : j / B < b + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj.2)
    omega
  -- Step 1: `j ∈ (σ.states w la n).brought m`, so `j ∈ InHeld (stAt (n + 1)).held`!
  have hbrought : j ∈ (σ.states w la n).brought m := by
    unfold CodedState.brought; rw [hsym, hdst]
    rcases hrec with rfl | hcard
    · exact blockFrames_subset_recovered_of_mem_sys up.base.fecK B b (Finset.mem_insert_self _ _) hj
    · exact blockFrames_subset_recovered_of_card_ge up.base.fecK B b hcard hj
  have hheld_n1 : (stAt (n + 1)).held
      = addHeld up.base.cacheCap (stAt n).held (((σ.states w la n).brought m).sort (· ≤ ·)) := by
    have hv := arrival_step_views_self σ w la he hq
    rw [hdst] at hv
    dsimp only [stAt]; unfold unifiedHostStateAt
    rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append]
    exact unifiedStepHost_held_eq (UnifiedConfig.ofDeployment dep) up h _ _
  have hinv_n := unifiedHostStateAt_blockAlignedHeld dep lookahead c u knobs p la n
  have hm_mem : m ∈ (σ.states w la n).inFlight := List.mem_of_getElem? hq
  have hms := hinv_n.2.2.1 m hm_mem
  have hfs_al : BlockAlignedList B (((σ.states w la n).brought m).sort (· ≤ ·)) := by
    refine blockAlignedList_of_finset ?_
    unfold CodedState.brought; rw [hsym]; exact blockAligned_fecGroup_recovered up.base.fecK B _ _
  have hmerged_al := foldl_insertHeld_blockAlignedList hfs_al (hinv_n.1 h)
  have hmerged_in : InHeld ((((σ.states w la n).brought m).sort (· ≤ ·)).foldl insertHeld
      (stAt n).held) j :=
    (inHeld_foldl_insertHeld_iff' _ _ (fun x hx => (hinv_n.1 h |>.1 x hx).1) j).mpr
      (Or.inr ((Finset.mem_sort (· ≤ ·)).mpr hbrought))
  have hhn_le_N : (σ.states w la n).handedNext ≤ (σ.states w la N).handedNext :=
    unifiedSolution_handedNext_mono dep lookahead c u knobs w la (by omega)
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
  have hin_n1 : InHeld (stAt (n + 1)).held j := by
    rw [hheld_n1]; unfold addHeld
    have hcap_pos : 0 < up.base.cacheCap := by
      dsimp only [up, paramsOfDeployment, deriveUnifiedParams]; omega
    exact inHeld_drop_of_blockAligned hB_pos hmerged_al hmerged_lt hmerged_in
      (by rw [hbMax_def, hdiv_j]; omega)
  exact unifiedHostStateAt_inHeld_of_recent_block dep lookahead c u knobs p la h
    hN hin_n1 (by rwa [hdiv_j])

end BlockAlignedRun

/-! ## Section 4: Deterministic ERM lower-bound & `R = 2` sync-equality lemmas -/

section DeterministicErmBounds

/-- Distinct grid points of the parametric quadratic grid `unifiedLatencyGrid latGrid maxLat`
for any `0 < maxLat` and any `latGrid : ℕ+` are separated by at least `maxLat / latGrid ^ 2`. -/
theorem unifiedLatencyGrid_abs_sub_ge_of_ne (latGrid : ℕ+) {maxLat : ℝ} (hM : 0 < maxLat)
    {j₁ j₂ : Fin (latGrid + 1)} (hne : j₁ ≠ j₂) :
    maxLat / ((latGrid : ℕ) : ℝ) ^ 2
      ≤ |unifiedLatencyGrid latGrid maxLat j₁ - unifiedLatencyGrid latGrid maxLat j₂| := by
  have hNpos : (0 : ℝ) < ((latGrid : ℕ) : ℝ) := Nat.cast_pos.mpr latGrid.pos
  have hlt_le : ∀ {a b : Fin (latGrid + 1)}, a.val < b.val →
      maxLat / ((latGrid : ℕ) : ℝ) ^ 2
        ≤ unifiedLatencyGrid latGrid maxLat b - unifiedLatencyGrid latGrid maxLat a := by
    intro a b hab
    unfold unifiedLatencyGrid
    have hdiff : ((b.val : ℝ) / ((latGrid : ℕ) : ℝ)) ^ 2 - ((a.val : ℝ) / ((latGrid : ℕ) : ℝ)) ^ 2
        = ((b.val : ℝ) - (a.val : ℝ)) * ((b.val : ℝ) + (a.val : ℝ))
            / ((latGrid : ℕ) : ℝ) ^ 2 := by ring
    have hge1 : (1 : ℝ) ≤ ((b.val : ℝ) - (a.val : ℝ)) * ((b.val : ℝ) + (a.val : ℝ)) := by
      have h1 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
      have h2 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul : maxLat * (1 / ((latGrid : ℕ) : ℝ) ^ 2)
        ≤ maxLat * (((b.val : ℝ) - (a.val : ℝ)) * ((b.val : ℝ) + (a.val : ℝ))
            / ((latGrid : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hge1 (sq_nonneg _)) hM.le
    calc maxLat / ((latGrid : ℕ) : ℝ) ^ 2
        = maxLat * (1 / ((latGrid : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ maxLat * (((b.val : ℝ) - (a.val : ℝ)) * ((b.val : ℝ) + (a.val : ℝ))
            / ((latGrid : ℕ) : ℝ) ^ 2) := hmul
      _ = maxLat * (((b.val : ℝ) / ((latGrid : ℕ) : ℝ)) ^ 2
            - ((a.val : ℝ) / ((latGrid : ℕ) : ℝ)) ^ 2) := by rw [← hdiff]
      _ = maxLat * ((b.val : ℝ) / ((latGrid : ℕ) : ℝ)) ^ 2
            - maxLat * ((a.val : ℝ) / ((latGrid : ℕ) : ℝ)) ^ 2 := by ring
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hlt_le hlt
    have hpos : 0 ≤ maxLat / ((latGrid : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact this
  · have := hlt_le hgt
    have hpos : 0 ≤ maxLat / ((latGrid : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith)]; exact this

/-- **Deterministic ERM lower bound (`chooseWindowExcess_ge_of_all_above`):**
if every speaker `r'` has zero unrecovered blocks and zero counts strictly above grid level `j₀`,
while speaker `r` has `0 < total` and ALL recorded counts strictly above every `j < j₀`, and the
total linear + tracking cost at `j₀` across all `R` speakers is strictly below
`p.weights.missed + p.weights.discontinuities` (i.e. avoiding a 100% miss rate), then
`G j₀ ≤ chooseWindowExcess latGrid p tgtLat winStats r`! -/
theorem chooseWindowExcess_ge_of_all_above (latGrid : ℕ+) (p : ProtocolParams ℝ)
    (hM : 0 ≤ p.maxLat)
    (htrk : 0 ≤ p.weights.tracking) (hlat : 0 ≤ p.weights.latency) (hsync : 0 ≤ p.weights.sync)
    (hmis : 0 ≤ p.weights.missed) (hdisc : 0 ≤ p.weights.discontinuities) (tgtLat : ℝ)
    (winStats : Fin R → SpeakerStats) (j₀ : Fin (latGrid + 1))
    (hzero_hi : ∀ r' : Fin R, (winStats r').unrecovered = 0
      ∧ (suffixStrictSums (winStats r').counts).getD j₀.val 0 = 0)
    {r : Fin R} (htot : 0 < (winStats r).total)
    (hall_above : ∀ j : Fin (latGrid + 1), j.val < j₀.val →
      (suffixStrictSums (winStats r).counts).getD j.val 0 = (winStats r).total)
    (hdom : (R : ℝ) * (unifiedExcessLinearWeight p tgtLat * unifiedLatencyGrid latGrid p.maxLat j₀
        + p.weights.tracking * (unifiedLatencyGrid latGrid p.maxLat j₀) ^ 2)
      < p.weights.missed + p.weights.discontinuities) :
    unifiedLatencyGrid latGrid p.maxLat j₀ ≤ chooseWindowExcess latGrid p tgtLat winStats r := by
  set G := unifiedLatencyGrid latGrid p.maxLat
  set aboveTab := fun r' => suffixStrictSums (winStats r').counts
  set cost := excessLevelCostFromTab latGrid p tgtLat winStats aboveTab
  have hG_nn : ∀ j, 0 ≤ G j := unifiedLatencyGrid_nonneg latGrid hM
  have hlin_nn : 0 ≤ unifiedExcessLinearWeight p tgtLat := by
    unfold unifiedExcessLinearWeight; split_ifs; exact hlat; exact le_max_left _ _
  have hcost_nn : ∀ r' m j, 0 ≤ cost r' m j := fun r' m j => by
    unfold cost excessLevelCostFromTab; dsimp only
    have hr_nn : 0 ≤ if (winStats r').total = 0 then (0 : ℝ)
        else (((winStats r').unrecovered + (aboveTab r').getD j.val 0 : ℕ) : ℝ)
          / ((winStats r').total : ℝ) := by split_ifs <;> positivity
    have h1 : 0 ≤ p.weights.sync * (G j - G m) ^ 2 := mul_nonneg hsync (sq_nonneg _)
    have h2 : 0 ≤ unifiedExcessLinearWeight p tgtLat * G j + p.weights.tracking * (G j) ^ 2 :=
      add_nonneg (mul_nonneg hlin_nn (hG_nn j)) (mul_nonneg htrk (sq_nonneg _))
    have h3 : 0 ≤ (p.weights.missed + p.weights.discontinuities) * _ :=
      mul_nonneg (add_nonneg hmis hdisc) hr_nn
    linarith
  have hcost_hi : ∀ r', cost r' j₀ j₀
      = unifiedExcessLinearWeight p tgtLat * G j₀ + p.weights.tracking * (G j₀) ^ 2 := fun r' => by
    unfold cost excessLevelCostFromTab; dsimp only
    rw [(hzero_hi r').1, (hzero_hi r').2]; simp [G]
  have hcost_lo_ge : ∀ m j, j.val < j₀.val →
      p.weights.missed + p.weights.discontinuities ≤ cost r m j := fun m j hlt => by
    unfold cost excessLevelCostFromTab; dsimp only
    have htot_ne : (winStats r).total ≠ 0 := htot.ne'
    have htot_pos : (0 : ℝ) < ((winStats r).total : ℝ) := Nat.cast_pos.mpr htot
    rw [ite_eq_right htot_ne, hall_above j hlt]
    have hfrac : (1 : ℝ) ≤ (((winStats r).unrecovered + (winStats r).total : ℕ) : ℝ)
        / ((winStats r).total : ℝ) := by
      rw [le_div_iff₀ htot_pos, one_mul]; exact_mod_cast Nat.le_add_left _ _
    have h1 : 0 ≤ p.weights.sync * (G j - G m) ^ 2 := mul_nonneg hsync (sq_nonneg _)
    have h2 : 0 ≤ unifiedExcessLinearWeight p tgtLat * G j + p.weights.tracking * (G j) ^ 2 :=
      add_nonneg (mul_nonneg hlin_nn (hG_nn j)) (mul_nonneg htrk (sq_nonneg _))
    have h3 : p.weights.missed + p.weights.discontinuities
        ≤ (p.weights.missed + p.weights.discontinuities)
          * ((((winStats r).unrecovered + (winStats r).total : ℕ) : ℝ)
            / ((winStats r).total : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hfrac (add_nonneg hmis hdisc); linarith
    linarith
  have hG_mono : ∀ {a b : Fin (latGrid + 1)}, a.val ≤ b.val → G a ≤ G b := fun {a b} hab =>
    unifiedLatencyGrid_mono latGrid hM hab
  have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by
    have : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 r
    exact_mod_cast this
  unfold chooseWindowExcess
  split_ifs with hsync0
  · set jStar := argminFin (cost r 0)
    by_contra hlt
    have hj_lt : jStar.val < j₀.val := by
      by_contra hge; exact hlt (hG_mono (Nat.le_of_not_lt hge))
    have h1 := hcost_lo_ge 0 jStar hj_lt
    have h2 : cost r 0 jStar ≤ cost r 0 j₀ := argminFin_le (cost r 0) j₀
    have h3 : cost r 0 j₀ = unifiedExcessLinearWeight p tgtLat * G j₀
        + p.weights.tracking * (G j₀) ^ 2 := by
      unfold cost excessLevelCostFromTab; dsimp only
      rw [hsync0, zero_mul, zero_add, (hzero_hi r).1, (hzero_hi r).2]; simp [G]
    have h4 : 0 ≤ unifiedExcessLinearWeight p tgtLat * G j₀
        + p.weights.tracking * (G j₀) ^ 2 :=
      add_nonneg (mul_nonneg hlin_nn (hG_nn j₀)) (mul_nonneg htrk (sq_nonneg _))
    nlinarith
  · set fM : Fin (latGrid + 1) → ℝ := fun m => ∑ r' : Fin R, cost r' m (argminFin (cost r' m))
    set mStar := argminFin fM
    set jStar := argminFin (cost r mStar)
    change G j₀ ≤ G (coupledIdx cost r)
    have hcr : coupledIdx cost r = jStar := rfl
    rw [hcr]
    by_contra hlt
    have hj_lt : jStar.val < j₀.val := by
      by_contra hge; exact hlt (hG_mono (Nat.le_of_not_lt hge))
    have hlo : p.weights.missed + p.weights.discontinuities ≤ fM mStar :=
      (hcost_lo_ge mStar jStar hj_lt).trans (by
        dsimp only [fM]
        exact Finset.single_le_sum (f := fun r' => cost r' mStar (argminFin (cost r' mStar)))
          (fun r' _ => hcost_nn r' mStar _) (Finset.mem_univ r))
    have hhi : fM mStar ≤ (R : ℝ) * (unifiedExcessLinearWeight p tgtLat * G j₀
        + p.weights.tracking * (G j₀) ^ 2) := by
      calc fM mStar ≤ fM j₀ := argminFin_le fM j₀
        _ ≤ ∑ r' : Fin R, cost r' j₀ j₀ := Finset.sum_le_sum fun r' _ => argminFin_le _ j₀
        _ = (R : ℝ) * (unifiedExcessLinearWeight p tgtLat * G j₀
              + p.weights.tracking * (G j₀) ^ 2) := by
              simp [hcost_hi]; ring
    linarith

/-- **Parametric `R = 2` sync-equality ERM theorem (`chooseWindowExcess_sync_eq_of_dominant`):**
for `R = 2` speakers and any `latGrid : ℕ+`, `0 < p.maxLat`, if `j_hi` achieves zero loss on
both speakers and `(1 / 2) * p.weights.sync * (p.maxLat / latGrid ^ 2) ^ 2` strictly exceeds
the 2-speaker linear + tracking cost at `j_hi`, then `chooseWindowExcess` selects the **exact same
excess** on both speakers (`chooseWindowExcess 0 = chooseWindowExcess 1`)! -/
theorem chooseWindowExcess_sync_eq_of_dominant (latGrid : ℕ+) (p : ProtocolParams ℝ)
    (hM : 0 < p.maxLat)
    (htrk : 0 ≤ p.weights.tracking) (hlat : 0 ≤ p.weights.latency) (hsync : 0 < p.weights.sync)
    (hmis : 0 ≤ p.weights.missed) (hdisc : 0 ≤ p.weights.discontinuities) (tgtLat : ℝ)
    (winStats : Fin 2 → SpeakerStats) (j_hi : Fin (latGrid + 1))
    (hzero_hi : ∀ r' : Fin 2, (winStats r').unrecovered = 0
      ∧ (suffixStrictSums (winStats r').counts).getD j_hi.val 0 = 0)
    (hdom : 2 * (unifiedExcessLinearWeight p tgtLat * unifiedLatencyGrid latGrid p.maxLat j_hi
        + p.weights.tracking * (unifiedLatencyGrid latGrid p.maxLat j_hi) ^ 2)
      < (1 / 2) * p.weights.sync * (p.maxLat / ((latGrid : ℕ) : ℝ) ^ 2) ^ 2) :
    chooseWindowExcess latGrid p tgtLat winStats 0
      = chooseWindowExcess latGrid p tgtLat winStats 1 := by
  set G := unifiedLatencyGrid latGrid p.maxLat
  set aboveTab := fun r' => suffixStrictSums (winStats r').counts
  set cost := excessLevelCostFromTab latGrid p tgtLat winStats aboveTab
  have hG_nn : ∀ j, 0 ≤ G j := unifiedLatencyGrid_nonneg latGrid hM.le
  have hlin_nn : 0 ≤ unifiedExcessLinearWeight p tgtLat := by
    unfold unifiedExcessLinearWeight; split_ifs; exact hlat; exact le_max_left _ _
  have hcost_sync_le : ∀ r' m j, p.weights.sync * (G j - G m) ^ 2 ≤ cost r' m j := fun r' m j => by
    unfold cost excessLevelCostFromTab; dsimp only
    have hr_nn : 0 ≤ if (winStats r').total = 0 then (0 : ℝ)
        else (((winStats r').unrecovered + (aboveTab r').getD j.val 0 : ℕ) : ℝ)
          / ((winStats r').total : ℝ) := by split_ifs <;> positivity
    have h2 : 0 ≤ unifiedExcessLinearWeight p tgtLat * G j + p.weights.tracking * (G j) ^ 2 :=
      add_nonneg (mul_nonneg hlin_nn (hG_nn j)) (mul_nonneg htrk (sq_nonneg _))
    have h3 : 0 ≤ (p.weights.missed + p.weights.discontinuities) * _ :=
      mul_nonneg (add_nonneg hmis hdisc) hr_nn
    linarith
  have hcost_hi : ∀ r', cost r' j_hi j_hi = unifiedExcessLinearWeight p tgtLat * G j_hi
      + p.weights.tracking * (G j_hi) ^ 2 := fun r' => by
    unfold cost excessLevelCostFromTab; dsimp only
    rw [(hzero_hi r').1, (hzero_hi r').2]; simp [G]
  unfold chooseWindowExcess
  rw [ite_eq_right hsync.ne']
  set fM : Fin (latGrid + 1) → ℝ := fun m => ∑ r' : Fin 2, cost r' m (argminFin (cost r' m))
  set mStar := argminFin fM
  set j0 := argminFin (cost 0 mStar)
  set j1 := argminFin (cost 1 mStar)
  change G (coupledIdx cost 0) = G (coupledIdx cost 1)
  have h0 : coupledIdx cost 0 = j0 := rfl
  have h1 : coupledIdx cost 1 = j1 := rfl
  rw [h0, h1]
  by_contra hne
  have hjne : j0 ≠ j1 := fun h => hne (congrArg G h)
  have hgap := unifiedLatencyGrid_abs_sub_ge_of_ne latGrid hM hjne
  have hsq_gap : (p.maxLat / ((latGrid : ℕ) : ℝ) ^ 2) ^ 2 ≤ (G j0 - G j1) ^ 2 := by
    have h1 : |p.maxLat / ((latGrid : ℕ) : ℝ) ^ 2| ≤ |G j0 - G j1| := by
      rw [abs_of_nonneg (by positivity)]; exact hgap
    exact sq_le_sq.mpr h1
  have hquad : (1 / 2 : ℝ) * (G j0 - G j1) ^ 2 ≤ (G j0 - G mStar) ^ 2 + (G j1 - G mStar) ^ 2 := by
    nlinarith [sq_nonneg ((G j0 - G mStar) + (G j1 - G mStar))]
  have hsum_lo :
      (1 / 2) * p.weights.sync * (p.maxLat / ((latGrid : ℕ) : ℝ) ^ 2) ^ 2 ≤ fM mStar := by
    have hsum_exp : fM mStar = cost 0 mStar j0 + cost 1 mStar j1 := by
      dsimp only [fM]; exact Fin.sum_univ_two _
    rw [hsum_exp]
    have ha := hcost_sync_le 0 mStar j0
    have hb := hcost_sync_le 1 mStar j1
    nlinarith
  have hsum_hi : fM mStar ≤ 2 * (unifiedExcessLinearWeight p tgtLat * G j_hi
      + p.weights.tracking * (G j_hi) ^ 2) := by
    calc fM mStar ≤ fM j_hi := argminFin_le fM j_hi
      _ ≤ ∑ r' : Fin 2, cost r' j_hi j_hi := Finset.sum_le_sum fun r' _ => argminFin_le _ j_hi
      _ = 2 * (unifiedExcessLinearWeight p tgtLat * G j_hi
            + p.weights.tracking * (G j_hi) ^ 2) := by
            rw [Fin.sum_univ_two, hcost_hi 0, hcost_hi 1]; ring
  linarith

end DeterministicErmBounds

end Unisono.Solutions.Adaptive.Unified
