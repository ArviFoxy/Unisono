/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTailSplit
public import Unisono.Solutions.Adaptive.ClampedL2
public import Unisono.Solutions.Adaptive.UnifiedPlayoutBound
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound

/-!
# Closed-Loop LQR `GapRun` Bridge for `unifiedSolution` on `UnifiedWorld`

Connects the exact sample-by-sample playout state machine of `unifiedSolution` (on ANY finite
deployment `dep : Deployment H R` and ANY speaker `r : Fin R`, local or remote) directly to the
sharp LQR playout theorems of `ClampedL2`:

1. **Exact Riccati gain identities & quantitative scaling (`Section 1`):**
   - `unifiedParams_lqr_riccati`: `p.gain = optGain c dep.rate`, `p.gainE = optGainE c dep.rate`,
     `0 < p.gain < 1`, `0 < p.gainE`, and `p.gainE * (2 - p.gain) = p.gain ^ 2`.
   - `unifiedParams_lqr_sharp_bounds`: whenever `0 < c.roughness`, `0 < c.sync + c.tracking`,
     `0 < dep.rate`, and `a2 := √((c.sync + c.tracking) / c.roughness) / dep.rate² ≤ 1 / 600`,
     establishes `p.gain ≤ 1 / 16`, `a2 ≤ p.gain²`, `(p.gainE / p.gain)² ≤ (121 / 100) * a2`, and
     `p.gainE ≤ (3 / 2) * a2`.
2. **Sample-level `GapRun` extraction and `plays` correspondence (`Section 2`):**
   - `unifiedSolution_exists_sample_req`: extracts `B k = unifiedSampleBlock dep r k` and asked
     steps `n k` for every speaker `r : Fin R` in any `UnifiedWorld` run.
   - `unifiedSolution_plays_eq_of_asked`, `unifiedStepAskedPost_fst_eq_iff`,
     `unifiedStepAskedPost_of_plays`, and `unifiedSolution_paceChangeSq_eq_gapRun`: proves exact
     correspondence between `unifiedSolution.plays w lookahead r k`, `unifiedStepAskedPost`, and
     `ClampedL2`'s pace-change squared difference `((A (k + 2)).2.2 - (A (k + 1)).2.2)²`.
3. **Unclamped barrier & sharp LQR L² error / roughness / outside-barrier bounds (`Section 3`):**
   - `unifiedSolution_unclamped_of_inside_barrier`: proves zero pace clamping inside the barrier
     whenever `h * (E + ρ + c₀) ≤ g * u`.
   - `unifiedSolution_sum_sq_err_le_sharp`, `unifiedSolution_sum_paceChangeSq_le_sharp`, and
     `unifiedSolution_card_outside_barrier_le_tight`: direct specializations of `ClampedL2`'s
     three sharp `GapRun` theorems to `unifiedSolution` on `UnifiedWorld`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact Riccati gain identities & quantitative scaling -/

section LqrGainBounds

/-- `paramsOfDeployment` computes the exact optimal LQR gains `(optGain c dep.rate,
optGainE c dep.rate)`. -/
theorem unifiedParams_lqrGains_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    p.gain = optGain c dep.rate ∧ p.gainE = optGainE c dep.rate := by
  have h := deriveLqrGains_real_eq c dep.rate
  change (deriveLqrGains Real.sqrt (ObjectiveWeights.ofWeights c) dep.rate).1 = optGain c dep.rate
    ∧ (deriveLqrGains Real.sqrt (ObjectiveWeights.ofWeights c) dep.rate).2 = optGainE c dep.rate
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Exact Riccati positivity and coupling identity `p.gainE * (2 - p.gain) = p.gain ^ 2` for
`paramsOfDeployment`. -/
theorem unifiedParams_lqr_riccati (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (ermWindow : ℕ) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    0 < p.gain ∧ p.gain < 1 ∧ 0 < p.gainE ∧ p.gainE * (2 - p.gain) = p.gain ^ 2 := by
  intro p
  obtain ⟨hg, hgE⟩ := unifiedParams_lqrGains_eq dep lookahead c u adaptTime ermWindow
  rw [hg, hgE]
  have hpos := optGain_pos c dep.rate
  have hlt1 := optGain_lt_one c dep.rate
  have hEpos := optGainE_pos c dep.rate
  refine ⟨hpos, hlt1, hEpos, ?_⟩
  have hne : (2 : ℝ) - optGain c dep.rate ≠ 0 := by linarith
  change optGain c dep.rate ^ 2 / (2 - optGain c dep.rate) * (2 - optGain c dep.rate)
    = optGain c dep.rate ^ 2
  exact div_mul_cancel₀ _ hne

/-- **Quantitative LQR gain scaling for `paramsOfDeployment`:** whenever `0 < c.roughness`,
`0 < c.sync + c.tracking`, and `a2 := √((c.sync + c.tracking) / c.roughness) / dep.rate² ≤ 1 / 600`,
the optimal gains `(g, h)` satisfy:
- `g ≤ 1 / 16` (unlocking `ClampedL2`'s sharp theorems!),
- `a2 ≤ g²` (upper-bounding `(δ / g)²` by `δ² / a2 = δ² * rate² / √(tw / c.roughness)`),
- `(h / g)² ≤ (121 / 100) * a2` (upper-bounding `(h / g)² * rate²` by `1.21 * √(tw / c.roughness)`),
- `h ≤ (3 / 2) * a2`. -/
theorem unifiedParams_lqr_sharp_bounds (dep : Deployment H R) (lookahead : ℕ+) {c : Weights}
    (hr : 0 < (c.roughness : ℝ)) (htw : 0 < (c.sync : ℝ) + (c.tracking : ℝ))
    (u adaptTime : ℝ) (ermWindow : ℕ)
    (ha2_le : Real.sqrt (((c.sync : ℝ) + (c.tracking : ℝ)) / (c.roughness : ℝ))
      / dep.rate ^ 2 ≤ 1 / 600) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    let a2 : ℝ :=
      Real.sqrt (((c.sync : ℝ) + (c.tracking : ℝ)) / (c.roughness : ℝ)) / dep.rate ^ 2
    p.gain ≤ 1 / 16 ∧ a2 ≤ p.gain ^ 2 ∧ (p.gainE / p.gain) ^ 2 ≤ (121 / 100) * a2
      ∧ p.gainE ≤ (3 / 2) * a2 := by
  intro p a2
  have hrate := dep.rate_pos
  have ha2_pos : 0 < a2 := by
    dsimp only [a2]; exact div_pos (Real.sqrt_pos.mpr (div_pos htw hr)) (pow_pos hrate 2)
  have hcond : 0 < (c.roughness : ℝ) ∧ 0 < (c.sync : ℝ) + (c.tracking : ℝ) ∧ 0 < dep.rate :=
    ⟨hr, htw, hrate⟩
  have hdef : p.gain =
      (let y := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
       let s := Real.sqrt (a2 * y)
       ((y - s) / 2) * s)
      ∧ p.gainE =
        (let y := (a2 + Real.sqrt (a2 * a2 + 16)) / 2
         let s := Real.sqrt (a2 * y)
         a2 * ((y - s) / 2)) := by
    change (deriveLqrGains Real.sqrt (ObjectiveWeights.ofWeights c) dep.rate).1 = _
      ∧ (deriveLqrGains Real.sqrt (ObjectiveWeights.ofWeights c) dep.rate).2 = _
    unfold deriveLqrGains ObjectiveWeights.ofWeights
    simp only [hcond, and_self, ↓reduceIte, show dep.rate * dep.rate = dep.rate ^ 2 by ring]
    exact ⟨rfl, rfl⟩
  set y : ℝ := (a2 + Real.sqrt (a2 * a2 + 16)) / 2 with hy_def
  set s : ℝ := Real.sqrt (a2 * y) with hs_def
  set d : ℝ := (y - s) / 2 with hd_def
  have hpg : p.gain = d * s := hdef.1
  have hph : p.gainE = a2 * d := hdef.2
  have hy_ge2 : 2 ≤ y := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (a2 * a2 + 16) := by
      calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (a2 * a2 + 16) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hy_le : y ≤ 2 + a2 := by
    have h4a : Real.sqrt (a2 * a2 + 16) ≤ 4 + a2 := by
      calc Real.sqrt (a2 * a2 + 16) ≤ Real.sqrt ((4 + a2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 4 + a2 := Real.sqrt_sq (by linarith)
    linarith
  have hy_le3 : y ≤ 201 / 100 := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a2 * y := Real.sq_sqrt (by nlinarith)
  have hs_le : s ≤ 58 / 1000 := by
    have hsq : a2 * y ≤ (58 / 1000 : ℝ) ^ 2 := by nlinarith
    calc s = Real.sqrt (a2 * y) := rfl
      _ ≤ Real.sqrt ((58 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 58 / 1000 := Real.sqrt_sq (by norm_num)
  have hd_lo : 19 / 20 ≤ d := by linarith
  have hd_hi : d ≤ 101 / 100 := by linarith
  have hg_le16 : p.gain ≤ 1 / 16 := by
    rw [hpg]
    calc d * s ≤ (101 / 100 : ℝ) * (58 / 1000) := mul_le_mul hd_hi hs_le hs_nn (by norm_num)
      _ ≤ 1 / 16 := by norm_num
  have hg_sq_ge : a2 ≤ p.gain ^ 2 := by
    rw [hpg, mul_pow, hs_sq]
    have hd2 : (19 / 20 : ℝ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by norm_num) hd_lo 2
    have hmul : (19 / 20 : ℝ) ^ 2 * (a2 * 2) ≤ d ^ 2 * (a2 * y) :=
      mul_le_mul hd2 (mul_le_mul_of_nonneg_left hy_ge2 ha2_pos.le) (by positivity) (by positivity)
    linarith
  have hg_le_2a : p.gain ^ 2 ≤ (21 / 10 : ℝ) * a2 := by
    rw [hpg, mul_pow, hs_sq]
    have hd2 : d ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hd_hi 2
    have hmul : d ^ 2 * (a2 * y) ≤ (101 / 100 : ℝ) ^ 2 * (a2 * (201 / 100)) :=
      mul_le_mul hd2 (mul_le_mul_of_nonneg_left hy_le3 ha2_pos.le) (by positivity) (by positivity)
    linarith
  obtain ⟨hg0, _, _, hric⟩ := unifiedParams_lqr_riccati dep lookahead c u adaptTime ermWindow
  have hdiv_eq : p.gainE / p.gain = p.gain / (2 - p.gain) := by
    have h2g : (2 : ℝ) - p.gain ≠ 0 := by linarith
    rw [div_eq_div_iff hg0.ne' h2g, hric, sq]
  have hhg_sq : (p.gainE / p.gain) ^ 2 ≤ (121 / 100) * a2 := by
    rw [hdiv_eq, div_pow]
    have hden : (31 / 16 : ℝ) ^ 2 ≤ (2 - p.gain) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    calc p.gain ^ 2 / (2 - p.gain) ^ 2
        ≤ ((21 / 10 : ℝ) * a2) / (31 / 16 : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hg_le_2a (by positivity) hden
      _ ≤ (121 / 100) * a2 := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (31 / 16 : ℝ) ^ 2)]; nlinarith
  have hh_le : p.gainE ≤ (3 / 2) * a2 := by
    rw [hph]; nlinarith
  exact ⟨hg_le16, hg_sq_ge, hhg_sq, hh_le⟩

end LqrGainBounds

/-! ## Section 2: Sample-level `GapRun` extraction and `plays` correspondence -/

section UnifiedGapRunAccess

/-- Block index containing output sample `k` of speaker `r` on `UnifiedWorld`. -/
def unifiedSampleBlock (dep : Deployment H R) (r : Fin R) (k : ℕ) : ℕ :=
  k / dep.devBlockSize (some (dep.device r))

/-- Sample `k` belongs to block `unifiedSampleBlock dep r k` of speaker `r` on `UnifiedWorld`. -/
theorem mem_unifiedSampleBlock [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) (k : ℕ) :
    k ∈ ((unifiedWorld dep p).speaker r).block (unifiedSampleBlock dep r k) := by
  have hpos := dep.devBlockSize_pos (some (dep.device r))
  rw [mem_block_iff]
  change (k / dep.devBlockSize (some (dep.device r))) * dep.devBlockSize (some (dep.device r)) ≤ k
    ∧ k < (k / dep.devBlockSize (some (dep.device r)) + 1) * dep.devBlockSize (some (dep.device r))
  have hdm := Nat.div_add_mod k (dep.devBlockSize (some (dep.device r)))
  have hmod := Nat.mod_lt k hpos
  rw [Nat.add_mul, one_mul, Nat.mul_comm]
  constructor <;> omega

/-- Every speaker `r : Fin R` in any `UnifiedWorld` run of `unifiedSolution` (with `0 < adaptTime`)
has a step sequence `n : ℕ → ℕ` handling every sample `k`'s playback block `unifiedSampleBlock`. -/
theorem unifiedSolution_exists_sample_req [Fintype H] [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hAT : 0 < adaptTime) (ermWindow : ℕ)
    (p : UnifiedSpace H R) (r : Fin R) :
    ∃ n : ℕ → ℕ, ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      let w := unifiedWorld dep p
      let B := unifiedSampleBlock dep r
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)) := by
  choose f hf using fun b =>
    unifiedSolution_exists_asked_step dep lookahead c u hAT ermWindow p r b
  exact ⟨fun k => f (unifiedSampleBlock dep r k), fun k =>
    ⟨mem_unifiedSampleBlock dep p r k, (hf (unifiedSampleBlock dep r k)).1,
      (hf (unifiedSampleBlock dep r k)).2⟩⟩

/-- **What `unifiedWorld` plays at output sample `k` of `unifiedSolution`**
(`unifiedSolution_plays_eq_of_asked`): the candidate position when the request arrived before the
sample deadline and `unifiedAskedGuard` accepts the candidate; `none` otherwise. -/
theorem unifiedSolution_plays_eq_of_asked [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R)
    {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((unifiedSolution dep lookahead c u adaptTime ermWindow).states w lookahead n).askedNext r
      = b)
    (he :
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      earliest ((σ.states w lookahead n).toState.key w) ((σ.states w lookahead n).toState.due)
        = some (.asked r b)) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w lookahead (w.host r) n
    let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
    let cand := unifiedStepAskedCand dep lookahead c u adaptTime ermWindow w lookahead r n b k
    σ.plays w lookahead r k
      = if (w.speaker r).asked b < (w.speaker r).out k
          ∧ unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now cand.1 = true
        then some cand.1 else none := by
  intro σ st now cand
  set cfg := UnifiedConfig.ofDeployment dep
  set up := paramsOfDeployment dep lookahead c u adaptTime ermWindow
  set blk := (w.speaker r).block b
  set g := unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now
  set tg := unifiedAskedTarget dep lookahead c u adaptTime ermWindow (w.host r) st now r blk
    ((w.speaker r).reported b)
  rw [plays_eq_at_asked_step σ w lookahead hk hb he]
  have hact_plays : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
      ++ [⟨now, .asked r blk ((w.speaker r).reported b)⟩])).plays k
      = if g cand.1 = true then some cand.1 else none := by
    have hstep_eq : (σ (w.host r) ((σ.states w lookahead n).views (w.host r)
        ++ [⟨now, .asked r blk ((w.speaker r).reported b)⟩])).plays k
        = playAt (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
            ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays k := by
      dsimp only [σ, st]; unfold unifiedSolution unifiedHostStateAt
      rw [List.map_append, List.map_singleton]
      unfold runUnifiedHostStep
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    have hpb_eq : (unifiedStepHost Nat.floor Int.floor cfg up (w.host r) st
        ⟨now, .asked r blk ((w.speaker r).reported b)⟩).2.plays
        = (playBlock up.base g tg (st.lastPlayed r) (st.lqr r) blk).2.2 := by
      unfold unifiedStepHost; dsimp only; cases st.ticking <;>
        simp only [Bool.false_eq_true, ↓reduceIte, unifiedStepAsked,
          show ∀ t, unifiedOffsetFromSender cfg (w.host r)
            { st with ticking := false, epochStart := now } t
            = unifiedOffsetFromSender cfg (w.host r) st t from fun _ => rfl] <;>
        (apply congrArg (fun x : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) => x.2.2); congr 1)
    rw [hstep_eq, hpb_eq]
    have hmem := (mem_block_iff (w.speaker r) b k).1 hk
    have hlt := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
    exact playBlock_playAt_eq_of_guard up.base g tg (st.lastPlayed r) (st.lqr r)
      (s := (w.speaker r).first b) (m := (w.speaker r).first (b + 1) - (w.speaker r).first b)
      hmem.1 (by omega)
  rw [hact_plays]
  by_cases htime : (w.speaker r).asked b < (w.speaker r).out k
  · by_cases hgd : g cand.1 = true
    · rw [ite_eq_left htime, ite_eq_left hgd, ite_eq_left ⟨htime, hgd⟩]
      have hcp : candPlayable Nat.floor up.base.lookahead st.held cand.1 = true := by
        unfold g unifiedAskedGuard at hgd
        simp only [Bool.and_eq_true] at hgd
        exact hgd.1.1.2
      obtain ⟨h0, hheld⟩ := (candPlayable_eq_true_iff up.base.lookahead st.held cand.1).1 hcp
      unfold playable; dsimp only
      rw [ite_eq_left ⟨h0, fun j hj =>
        (unifiedHostStateAt_held_subset dep lookahead c u adaptTime ermWindow w lookahead
          (w.host r) n).2 j (hheld j hj)⟩]
    · rw [ite_eq_left htime, ite_eq_right hgd, ite_eq_right fun h => hgd h.2]; rfl
  · rw [ite_eq_right htime, ite_eq_right fun h => htime h.1]

/-- Candidate of `unifiedSolution` equals `gapCand`. -/
theorem unifiedStepAskedCand_eq_gapCand [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+) (r : Fin R)
    (n b k : ℕ) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    unifiedStepAskedCand dep lookahead c u adaptTime ermWindow w la r n b k
      = gapCand p.gainE p.gain p.speedBound
        (unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow w la r n b k) k
        (unifiedStepAskedPre dep lookahead c u adaptTime ermWindow w la r n b k) :=
  playSampleCand_eq_gapCand _ _ k _

/-- The host computes position `x` for sample `k` iff `unifiedAskedGuard` accepts its candidate
`x`. -/
theorem unifiedStepAskedPost_fst_eq_iff [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) (la : ℕ+)
    {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w la (n k)).askedNext r = B k
        ∧ earliest ((σ.states w la (n k)).toState.key w) ((σ.states w la (n k)).toState.due)
          = some (.asked r (B k))) {k : ℕ} {x : ℝ} :
    let st := unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r) (n k)
    let now := (w.clock (w.host r)).read ((w.speaker r).asked (B k))
    (unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w la r (n k) (B k) k).1
        = some (k, x)
      ↔ unifiedAskedGuard dep lookahead c u adaptTime ermWindow (w.host r) st now
          (unifiedStepAskedCand dep lookahead c u adaptTime ermWindow w la r (n k) (B k) k).1 = true
        ∧ (unifiedStepAskedCand dep lookahead c u adaptTime ermWindow w la r (n k) (B k) k).1
          = x := by
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u adaptTime ermWindow w la r hreq
  rw [unifiedStepAskedPost_eq_gapStep, unifiedStepAskedCand_eq_gapCand]
  refine gapStep_fst_eq_iff fun k' x' hk' => ?_
  cases k with
  | zero =>
      have hB0 : B 0 = 0 := by
        have h1 := ((mem_block_iff (w.speaker r) (B 0) 0).1 (hreq 0).1).1
        by_contra hne
        have h2 := (w.speaker r).first_strictMono (Nat.pos_of_ne_zero hne)
        rw [(w.speaker r).first_zero] at h2; omega
      have hno : ∀ j, 0 ≤ j → j < n 0 →
          let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
          earliest ((σ.states w la j).toState.key w) ((σ.states w la j).toState.due)
            ≠ some (.asked r ((σ.states w la j).askedNext r)) := fun j _ hj he => by
        set σ := unifiedSolution dep lookahead c u adaptTime ermWindow
        have ha1 := askedNext_succ_of_asked σ w la he
        have ha2 : (σ.states w la (j + 1)).askedNext r ≤ (σ.states w la (n 0)).askedNext r :=
          askedNext_monotone σ w la r (show j + 1 ≤ n 0 by omega)
        have h1 := (hreq 0).2.1; rw [hB0] at h1; omega
      have hlp0 : (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r)
          (n 0)).lastPlayed r = none := by
        -- From `hrun.zero`, `(A 0)` starts from `none`; prove directly via induction on `n 0`.
        have hkeep : ∀ m ≤ n 0,
            (unifiedHostStateAt dep lookahead c u adaptTime ermWindow w la (w.host r)
              m).lastPlayed r = none := by
          intro m hm
          induction m with
          | zero => rfl
          | succ j ih =>
              have hj := ih (by omega)
              obtain ⟨h₀, obs, hv, -, hobs⟩ :=
                states_succ_cases (unifiedSolution dep lookahead c u adaptTime ermWindow) w la j
              unfold unifiedHostStateAt at hj ⊢; rw [hv]
              by_cases hh : h₀ = w.host r
              · subst hh
                rw [Function.update_self, List.map_append, List.map_singleton]
                unfold runUnifiedHostStep at hj ⊢
                rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                set stj : UnifiedState H R ℝ :=
                  (List.foldl (fun acc e => unifiedStepHost Nat.floor Int.floor
                    (UnifiedConfig.ofDeployment dep)
                    (paramsOfDeployment dep lookahead c u adaptTime ermWindow) (w.host r) acc.1 e)
                    (UnifiedState.init, ⟨[], [], []⟩)
                    ((((unifiedSolution dep lookahead c u adaptTime ermWindow).states w la j).views
                      (w.host r)).map toHostEvent)).1
                have hstj : stj.lastPlayed r = none := hj
                have hne_ask : ∀ outs rep,
                    (toHostEvent ⟨(w.clock (w.host r)).read
                      ((unifiedSolution dep lookahead c u adaptTime ermWindow).eventTime w la j),
                      obs⟩).obs ≠ .asked r outs rep := fun outs rep hEq => by
                  cases obs with
                  | handed _ _ | received _ _ _ _ | timer => simp [toHostEvent, toObs] at hEq
                  | asked r' outs' rep' =>
                      simp only [toHostEvent, toObs, Obs.asked.injEq] at hEq
                      obtain ⟨rfl, -, -⟩ := hEq
                      exact hno j (Nat.zero_le j) (by omega) (hobs r' outs' rep' rfl).2
                unfold unifiedStepHost; dsimp only
                set st0 := if stj.ticking then stj else { stj with epochStart := _ }
                have hlp : st0.lastPlayed r = none := by
                  dsimp only [st0]; split_ifs <;> exact hstj
                cases hobs' : (toHostEvent _).obs with
                | handed _ _ => simpa [unifiedStepHanded] using hlp
                | asked r' outs' rep' =>
                    have hrr : r' ≠ r := fun h => hne_ask outs' rep' (by rw [hobs', h])
                    simp [unifiedStepAsked, Function.update_of_ne (Ne.symm hrr), hlp]
                | timer => unfold unifiedStepTimer; dsimp only; split_ifs <;> exact hlp
                | received origin contents brought stamp =>
                    unfold unifiedStepReceived; dsimp only; cases contents with
                    | ping _ | edgeReport _ _ => dsimp only; split_ifs <;> exact hlp
                    | pong _ _ _ =>
                        unfold unifiedReceivePong; dsimp only
                        by_cases hh' : w.host r = (UnifiedConfig.ofDeployment dep).sender
                        · simp only [hh', ↓reduceIte]
                          cases unifiedPeerEdge
                              (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base _ _
                            <;> exact hlp
                        · simp only [hh', ↓reduceIte]; split_ifs <;> exact hlp
                    | sync _ =>
                        dsimp only; split_ifs; · exact hlp
                        · unfold unifiedApplySync; dsimp only; split_ifs <;> exact hlp
                    | audio _ _ _ _ _ _ =>
                        dsimp only; split_ifs; · exact hlp
                        · unfold unifiedReceiveAudio unifiedApplySync; dsimp only
                          split_ifs <;> exact hlp
                    | feedback _ _ _ =>
                        dsimp only; split_ifs
                        · unfold unifiedReceiveFeedback; exact hlp
                        · exact hlp
              · rw [Function.update_of_ne (Ne.symm hh)]; exact hj
        exact hkeep (n 0) le_rfl
      rw [hB0] at hk'
      unfold unifiedStepAskedPre playBlockPreState at hk'
      dsimp only at hk'
      rw [Nat.zero_sub, List.range'_zero, List.foldl_nil, hlp0] at hk'
      simp at hk'
  | succ k =>
      rw [unifiedStepAskedPre_succ dep lookahead c u adaptTime ermWindow w la
        (hreq k).1 (hreq k).2.1 (hreq k).2.2
        (hreq (k + 1)).1 (hreq (k + 1)).2.1 (hreq (k + 1)).2.2] at hk'
      exact Nat.lt_succ_of_le (hrun.inv hu k k' x' hk').1

/-- Every played sample `some x` of `unifiedSolution` has `(A k).1 = some (k, x)` and
`(A k).2.1 = x`. -/
theorem unifiedStepAskedPost_of_plays [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {u : ℝ} (hu : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R)
    {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)))
    {k : ℕ} {x : ℝ}
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead r k
      = some x) :
    let A := fun j =>
      unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w lookahead r (n j) (B j) j
    (A k).1 = some (k, x) ∧ (A k).2.1 = x := by
  intro A
  rw [unifiedSolution_plays_eq_of_asked dep lookahead c u adaptTime ermWindow w
    (hreq k).1 (hreq k).2.1 (hreq k).2.2] at hx
  split_ifs at hx with hc
  injection hx with hx
  have h1 : (A k).1 = some (k, x) :=
    (unifiedStepAskedPost_fst_eq_iff dep lookahead c hu adaptTime ermWindow w lookahead
      hreq).2 ⟨hc.2, hx⟩
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u adaptTime ermWindow w lookahead r hreq
  exact ⟨h1, (hrun.inv hu k k x h1).2.1⟩

/-- **Exact continuous pace-change identity (`unifiedSolution_paceChangeSq_eq_gapRun`):**
for any three consecutively played samples `k, k + 1, k + 2` of `unifiedSolution`, the squared
pace change `((z - y) - (y - x))²` equals `((A (k + 2)).2.2 - (A (k + 1)).2.2)²` identically! -/
theorem unifiedSolution_paceChangeSq_eq_gapRun [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu : 0 ≤ u) (adaptTime : ℝ) (ermWindow : ℕ)
    (w : World H R) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)))
    {k : ℕ} {x y z : ℝ}
    (hx : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead r k = some x)
    (hy : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead r (k + 1)
      = some y)
    (hz : (unifiedSolution dep lookahead c u adaptTime ermWindow).plays w lookahead r (k + 2)
      = some z) :
    let A := fun j =>
      unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w lookahead r (n j) (B j) j
    (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
      ∧ (A (k + 2)).1 = some (k + 2, (A (k + 2)).2.1)
      ∧ ((z - y) - (y - x)) ^ 2 = ((A (k + 2)).2.2 - (A (k + 1)).2.2) ^ 2 := by
  intro A
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u adaptTime ermWindow w lookahead r hreq
  obtain ⟨hx1, hx2⟩ :=
    unifiedStepAskedPost_of_plays dep lookahead c hu adaptTime ermWindow w hreq hx
  obtain ⟨hy1, hy2⟩ :=
    unifiedStepAskedPost_of_plays dep lookahead c hu adaptTime ermWindow w hreq hy
  obtain ⟨hz1, hz2⟩ :=
    unifiedStepAskedPost_of_plays dep lookahead c hu adaptTime ermWindow w hreq hz
  have hs1 := hrun.succ_played hx1 hy1
  have hs2 := hrun.succ_played hy1 hz1
  have hy_sub : y - x = 1 + (A (k + 1)).2.2 := by
    have hpos : (A (k + 1)).2.1 = x + 1 + (A (k + 1)).2.2 := by
      have h1 : (A (k + 1)).2.1 = (playStep _ _ _ _ (x, (A k).2.2)).1 := congrArg Prod.fst hs1
      have h2 : (A (k + 1)).2.2 = (playStep _ _ _ _ (x, (A k).2.2)).2 := congrArg Prod.snd hs1
      rw [h1, h2]; unfold playStep; rfl
    linarith [hy2]
  have hz_sub : z - y = 1 + (A (k + 2)).2.2 := by
    have hpos : (A (k + 2)).2.1 = y + 1 + (A (k + 2)).2.2 := by
      have h1 : (A (k + 2)).2.1 = (playStep _ _ _ _ (y, (A (k + 1)).2.2)).1 := congrArg Prod.fst hs2
      have h2 : (A (k + 2)).2.2 = (playStep _ _ _ _ (y, (A (k + 1)).2.2)).2 := congrArg Prod.snd hs2
      rw [h1, h2]; unfold playStep; rfl
    linarith [hz2]
  refine ⟨by rw [hy2]; exact hy1, by rw [hz2]; exact hz1, ?_⟩
  rw [hy_sub, hz_sub]; ring

end UnifiedGapRunAccess

/-! ## Section 3: Unclamped barrier & sharp LQR L², roughness, and barrier corollaries -/

section UnifiedLqrCorollaries

/-- **Zero pace clamping inside the LQR barrier (`unclamped_of_inside_barrier`):**
whenever a `GapRun` sample `k` was played with `gapPotential < c₀`, next target error
`|tgt (k + 1) - X (k + 1)| ≤ E`, and `h * (E + ρ + c₀) ≤ g * u`, the raw LQR pace command
`(1 - g) * p + h * (tgt (k + 1) - x)` stays strictly within `[-u, u]` (zero clamping!). -/
theorem unclamped_of_inside_barrier {h g u δ E Δ ρ c₀ : ℝ} {G : ℕ → ℝ → Bool}
    {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) (hg1 : g ≤ 1) (hh : 0 < h) (hu : 0 ≤ u)
    (hΔ : 0 < Δ) (X : ℕ → ℝ) {k : ℕ}
    (hk : (A k).1 = some (k, (A k).2.1))
    (hΨ : gapPotential h u δ Δ ρ X k (A k) < c₀)
    (htgt : |tgt (k + 1) - X (k + 1)| ≤ E)
    (hcap : h * (E + ρ + c₀) ≤ g * u) :
    |(1 - g) * (A k).2.2 + h * (tgt (k + 1) - (A k).2.1)| ≤ u := by
  have hinv := hr.inv hu k k (A k).2.1 hk
  have hp : |(A k).2.2| ≤ u := hinv.2.2.1
  have herr : |X (k + 1) - (A k).2.1| ≤ ρ + c₀ :=
    (hr.abs_err_le (δ := δ) (ρ := ρ) hu hh hΔ X hk).trans (by linarith)
  have hdiff : |tgt (k + 1) - (A k).2.1| ≤ E + ρ + c₀ := by
    calc |tgt (k + 1) - (A k).2.1|
        = |(tgt (k + 1) - X (k + 1)) + (X (k + 1) - (A k).2.1)| := by ring_nf
      _ ≤ |tgt (k + 1) - X (k + 1)| + |X (k + 1) - (A k).2.1| := abs_add_le _ _
      _ ≤ E + (ρ + c₀) := add_le_add htgt herr
      _ = E + ρ + c₀ := by ring
  calc |(1 - g) * (A k).2.2 + h * (tgt (k + 1) - (A k).2.1)|
      ≤ |(1 - g) * (A k).2.2| + |h * (tgt (k + 1) - (A k).2.1)| := abs_add_le _ _
    _ = (1 - g) * |(A k).2.2| + h * |tgt (k + 1) - (A k).2.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hh.le]
    _ ≤ (1 - g) * u + h * (E + ρ + c₀) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
          (mul_le_mul_of_nonneg_left hdiff hh.le)
    _ ≤ (1 - g) * u + g * u := add_le_add le_rfl hcap
    _ = u := by ring

open Classical in
/-- **Sharp LQR played-sample L² error bound for `unifiedSolution` on `UnifiedWorld`:**
connects the actual played sample squared error `∑ (X (k + 1) - x_k)²` of ANY speaker `r` (local
or remote) directly to the target MSE `∑ (target - X)²` plus the crystal-drift LQR floor
`64 * (δ / g)² * N` and clamped/resume/stop/jump indicators. -/
theorem unifiedSolution_sum_sq_err_le_sharp [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u δ : ℝ} (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδu : 8 * δ ≤ u)
    (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)))
    (hg16 : (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gain ≤ 1 / 16)
    (X : ℕ → ℝ) (N : ℕ) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    let g := p.gain
    let h := p.gainE
    let target := fun k =>
      unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow w lookahead r (n k) (B k) k
    let A := fun k =>
      unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w lookahead r (n k) (B k) k
    (3 / 5) * ∑ k ∈ Finset.range N,
        (match σ.plays w lookahead r k with | some x => (X (k + 1) - x) ^ 2 | none => 0)
      ≤ gapL2LyapSharp g h u X A 0
        + (5 / 2) * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 64 * (δ / g) ^ 2 * (N : ℝ)
        + clampedL2ConstSharp g h u δ
          * (((Finset.range N).filter fun k =>
              (A k).1 = some (k, (A k).2.1)
                ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
                ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|).card : ℝ)
        + ∑ k ∈ Finset.range N,
            (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + (3 / 5) * ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 ≠ some (k + 1, (A (k + 1)).2.1)
              then (X (k + 1) - (A k).2.1) ^ 2 else 0)
        + ∑ k ∈ Finset.range N,
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ δ < |X (k + 2) - X (k + 1) - 1|
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
                + (3 / 5) * (X (k + 1) - (A k).2.1) ^ 2
              else 0) := by
  intro σ p g h target A
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u adaptTime ermWindow w lookahead r hreq
  obtain ⟨hg0, _, hh0, hric⟩ := unifiedParams_lqr_riccati dep lookahead c u adaptTime ermWindow
  have hsharp := hrun.sum_sq_err_le_sharp hg0 hg16 hh0 hric hu hδ0 hδu X N
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num))
    hsharp
  cases hpl : σ.plays w lookahead r k with
  | none =>
      dsimp only; split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  | some x =>
      dsimp only
      obtain ⟨h1, h2⟩ :=
        unifiedStepAskedPost_of_plays dep lookahead c hu.le adaptTime ermWindow w hreq hpl
      have hcond : (A k).1 = some (k, (A k).2.1) := by rw [h2]; exact h1
      rw [ite_eq_left hcond, h2]

open Classical in
/-- **Sharp LQR continuous pace-change roughness bound for `unifiedSolution` on `UnifiedWorld`:**
bounds the sum of `((z - y) - (y - x))²` over consecutively played triples with `|ΔX - 1| ≤ δ`
directly by `O(h² ∑ (target - X)² + 64 (h / g)² δ² N)` plus clamped/resume/jump terms — cutting
roughness by orders of magnitude over the worst-case `unifiedContPaceCap` bound when `c.sync` or
`c.tracking` is large! -/
theorem unifiedSolution_sum_paceChangeSq_le_sharp [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u δ : ℝ} (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδu : 8 * δ ≤ u)
    (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)))
    (hg16 : (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gain ≤ 1 / 16)
    (X : ℕ → ℝ) (N : ℕ) :
    let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    let g := p.gain
    let h := p.gainE
    let target := fun k =>
      unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow w lookahead r (n k) (B k) k
    let A := fun k =>
      unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w lookahead r (n k) (B k) k
    ∑ k ∈ Finset.range N,
        (match σ.plays w lookahead r k, σ.plays w lookahead r (k + 1),
            σ.plays w lookahead r (k + 2) with
          | some x, some y, some z =>
              if |X (k + 3) - X (k + 2) - 1| ≤ δ then ((z - y) - (y - x)) ^ 2 else 0
          | _, _, _ => 0)
      ≤ h ^ 2 * gapL2LyapSharp g h u X A 0
        + (5 / 2) * h ^ 2 * ∑ k ∈ Finset.range (N + 1),
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
              then (target (k + 1) - X (k + 1)) ^ 2 else 0)
        + 64 * (h / g) ^ 2 * δ ^ 2 * ((N + 1 : ℕ) : ℝ)
        + (4 * u ^ 2 + h ^ 2 * clampedL2ConstSharp g h u δ)
          * (((Finset.range (N + 1)).filter fun k =>
              (A k).1 = some (k, (A k).2.1)
                ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ |X (k + 2) - X (k + 1) - 1| ≤ δ
                ∧ u < |(1 - g) * (A k).2.2 + h * (target (k + 1) - (A k).2.1)|).card : ℝ)
        + h ^ 2 * ∑ k ∈ Finset.range (N + 1),
            (if (A k).1 ≠ some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) 0 else 0)
        + h ^ 2 * ∑ k ∈ Finset.range (N + 1),
            (if (A k).1 = some (k, (A k).2.1) ∧ (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1)
                ∧ δ < |X (k + 2) - X (k + 1) - 1|
              then clampedL2LyapSharp g h u (X (k + 2) - (A (k + 1)).2.1) (A (k + 1)).2.2
              else 0) := by
  intro σ p g h target A
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u adaptTime ermWindow w lookahead r hreq
  obtain ⟨hg0, _, hh0, hric⟩ := unifiedParams_lqr_riccati dep lookahead c u adaptTime ermWindow
  have hsharp := hrun.sum_sq_paceChange_le_sharp hg0 hg16 hh0 hric hu hδ0 hδu X (N + 1)
  refine le_trans ?_ hsharp
  rw [Finset.sum_range_succ']
  have h0_nn : 0 ≤ (if (A 0).1 = some (0, (A 0).2.1) ∧ (A 1).1 = some (1, (A 1).2.1)
      ∧ |X 2 - X 1 - 1| ≤ δ then ((A 1).2.2 - (A 0).2.2) ^ 2 else 0) := by
    split_ifs <;> positivity
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_add_of_nonneg_right h0_nn)
  cases hx : σ.plays w lookahead r k with
  | none => dsimp only; split_ifs <;> positivity
  | some x =>
      cases hy : σ.plays w lookahead r (k + 1) with
      | none => dsimp only; split_ifs <;> positivity
      | some y =>
          cases hz : σ.plays w lookahead r (k + 2) with
          | none => dsimp only; split_ifs <;> positivity
          | some z =>
              dsimp only
              obtain ⟨hA1, hA2, hpc⟩ := unifiedSolution_paceChangeSq_eq_gapRun dep lookahead c hu.le
                adaptTime ermWindow w hreq hx hy hz
              by_cases hdr : |X (k + 3) - X (k + 2) - 1| ≤ δ
              · rw [ite_eq_left hdr,
                  ite_eq_left ⟨hA1, hA2, by simpa only [show k + 1 + 2 = k + 3 by omega,
                    show k + 1 + 1 = k + 2 by omega] using hdr⟩, hpc]
              · rw [ite_eq_right hdr]; split_ifs <;> positivity

open Classical in
/-- **Tight outside-barrier count for `unifiedSolution` on `UnifiedWorld`:**
eliminates the phantom `driftZ * K` mute charge on `RealisticDeployContract`'s `500 ms` ring! -/
theorem unifiedSolution_card_outside_barrier_le_tight [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {u δ E Δ ρ : ℝ} (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hΔ : 0 < Δ)
    (adaptTime : ℝ) (ermWindow : ℕ) (w : World H R) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : ∀ k,
      let σ := unifiedSolution dep lookahead c u adaptTime ermWindow
      k ∈ (w.speaker r).block (B k) ∧ (σ.states w lookahead (n k)).askedNext r = B k
        ∧ earliest ((σ.states w lookahead (n k)).toState.key w)
            ((σ.states w lookahead (n k)).toState.due) = some (.asked r (B k)))
    (hρ : barrierRadius (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gain
      (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gainE u δ E Δ ≤ ρ)
    (hρr : E + 1 + δ + δ ^ 2 / (2 *
      ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gainE * Δ)) ≤ ρ)
    (hmild : min ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gainE * Δ / 2)
        (u - δ) + 2 * u + δ ^ 2 / (2 *
        ((paramsOfDeployment dep lookahead c u adaptTime ermWindow).base.gainE * Δ)) ≤ 1 - δ)
    (X : ℕ → ℝ) (N : ℕ) :
    let p := (paramsOfDeployment dep lookahead c u adaptTime ermWindow).base
    let h := p.gainE
    let target := fun k =>
      unifiedStepAskedTargetAt dep lookahead c u adaptTime ermWindow w lookahead r (n k) (B k) k
    let A := fun k =>
      unifiedStepAskedPost dep lookahead c u adaptTime ermWindow w lookahead r (n k) (B k) k
    min (h * Δ / 2) (u - δ)
        * (((Finset.range N).filter fun k =>
          min (h * Δ / 2) (u - δ) ≤ gapPotential h u δ Δ ρ X k (A k)).card : ℝ)
      + gapPotential h u δ Δ ρ X N (A N)
      ≤ gapPotential h u δ Δ ρ X 0 (A 0)
        + ∑ k ∈ Finset.range N, max 0 (|X (k + 2) - X (k + 1) - 1| - δ)
        + ∑ k ∈ Finset.range N,
            (if (∃ x, (A (k + 1)).1 = some (k + 1, x)) ∧ (A k).1 = none
              then gapPotential h u δ Δ ρ X (k + 1) (A (k + 1)) else 0)
        + farStepCharge h u δ Δ
          * (((Finset.range N).filter fun k => E < |target (k + 1) - X (k + 1)|).card : ℝ)
        + ∑ k ∈ Finset.range N,
            (if (∃ x, (A (k + 1)).1 = some (k + 1, x))
                ∧ (∃ k' x', (A k).1 = some (k', x') ∧ k' ≠ k)
                ∧ E < |target (k + 1) - X (k + 1)|
              then max 0 (|target (k + 1) - X (k + 1)| - E) else 0) := by
  have hrun := unifiedHostPlayback_gapRun dep lookahead c u adaptTime ermWindow w lookahead r hreq
  obtain ⟨hg0, _, hh0, _⟩ := unifiedParams_lqr_riccati dep lookahead c u adaptTime ermWindow
  exact hrun.card_outside_le_tight hg0.le hh0 hδ hδu hΔ hρ hρr hmild X N

end UnifiedLqrCorollaries

end Unisono.Solutions.Adaptive.Unified
