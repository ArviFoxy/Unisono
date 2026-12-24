-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorldLower
public import Unisono.Solutions.Adaptive.UnifiedTightSyncInv
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
public import Unisono.Solutions.Adaptive.UnifiedTightMissed
public import Unisono.Solutions.Adaptive.UnifiedRoughnessBound
public import Unisono.Spec.Models.UnifiedWorldKernelBridge

/-!
# Deterministic Fresh-Audio Zero-Drop, Playout Guard, Roughness & Bayes-ERM Optimality

The pathwise delivery and grid results take the public population law.
The deployment, lookahead, six objective weights and algorithm knobs remain symbolic.

1. **Section 1 (`FreshAudioZeroDrop`):** proves `kept_handed_index_gap_le` (bounded capture-block
   index gap across any `physRateBoundK` window even through arbitrary host pauses), the inductive
   `.audioFresh` log invariant `runTightHost_freshAudio_log_inv`, and deterministic zero-drop
   transmission of BOTH systematic (`unifiedTightSolution_handed_audio_noDrop`) and paced parity
   (`unifiedTightSolution_handed_parity_noDrop`) packets under the explicit symbolic capacity
   condition `tightFreshAudioBudgetOk`.
2. **Section 2 (`PlayoutGuardAndMissedPathwise`):** extracts the deterministic `2 * syncErrGate`
   tracking bound `|latX - lvl| ≤ 2 * tp.syncErrGate` on every played sample, characterizes
   `stepAskedGuard` at `target`, and proves the deterministic pathwise resume-skip bound
   (`unifiedTightSolution_resume_skip_le`) and non-eviction of held intervals.
3. **Section 3 (`DeterministicRoughnessBound`):** proves `paceChangeSq` bounds for interior and
   block-boundary continuous triples using `playSampleStep_cont_pace_change`, plugging directly
   into `UnifiedRoughnessBound.unifiedWorld_accruedOutputs_smooth_le` to bound the
   roughness incurred during runs of consecutive plays.
4. **Section 4 (`BayesErmOptimality`):** proves the deterministic coupled 6-weight optimality
   inequality `chooseBayesErm_total_le` bounding `∑_r (c.sync * (L_r - LmStar)^2 + c.latency * L_r
   + c.tracking * (L_r - tgtLat)^2 + missPen * pComb_r(L_r))` against ANY common grid level `L₀`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Finset MeasureTheory
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (playAt_mem exists_asked_step_of_plays askedNext_monotone
  askedNext_succ_of_asked)
open Unisono.Solutions.Adaptive.Unified
  (smoothRoughness paceChangeSq maxDevWanderLipSq maxDevWanderLipSq_nonneg
   unifiedWorld_accruedOutputs_smooth_le)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
  (floorPrice retainedDelivery syncAt levelMean levelSpread gridSpread projectOffer reachableIndex)

variable {H : Type} {R : ℕ}

set_option linter.concreteInstances false

/-! ## Section 1: Deterministic Zero-Drop Fresh Audio & Paced Parity Transmission -/

section FreshAudioZeroDrop

variable [DecidableEq H]

/-- Deterministic upper bound on the capture-block index span `b₂ - b₁ + 1` of kept capture
handovers whose sender clock readings lie within `physRateBoundK` of each other. -/
def tightMaxKeptPerPhysSec (dep : Deployment H R) : ℕ :=
  dep.captureBuffer
    + Nat.ceil (Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ)
        * (dep.rate / (dep.devBlockSize none : ℝ))) + 1

/-- Explicit symbolic fresh-audio lane capacity condition guaranteeing zero rate-limiter drops
for every kept capture block's systematic packet and paced MDS-FEC parity packet. -/
def tightFreshAudioBudgetOk (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : Prop :=
  let tp := tightParamsOfDeployment dep lookahead c knobs
  let B := tightMaxKeptPerPhysSec dep
  let maxSends := freshReserve (B - 1) tp.fecK tp.fecParities
  maxSends ≤ tp.freshMsgs
    ∧ maxSends * (AlgConfig.ofDeployment dep).capBlock ≤ tp.freshFrames

/-- **Deterministic kept-handover index-gap bound (`kept_handed_index_gap_le`):**
for any two kept capture handovers `b₁ ≤ b₂` in `UnifiedWorld` whose sender clock readings satisfy
`r_s(handed b₂) - r_s(handed b₁) < physRateBoundK`, their index difference satisfies
`b₂ - b₁ < tightMaxKeptPerPhysSec dep` (even across arbitrary sender host pauses!). -/
theorem kept_handed_index_gap_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (p : UnifiedSpace H R) {b₁ b₂ : ℕ}
    (h12 : b₁ ≤ b₂)
    (hk₁ : (unifiedWorld dep p).source.kept b₁ = true)
    (hgap : ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b₂)
      - ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b₁)
      < (physRateBoundK : ℝ)) :
    b₂ - b₁ < tightMaxKeptPerPhysSec dep := by
  set w := unifiedWorld dep p
  set B := dep.devBlockSize none
  have hB_pos : 0 < B := dep.devBlockSize_pos none
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  by_cases hbuf : b₂ < b₁ + dep.captureBuffer
  · unfold tightMaxKeptPerPhysSec; omega
  · push Not at hbuf
    have hlt1 : w.source.handed b₁ < w.source.capture ((b₁ + dep.captureBuffer) * B) := by
      change decide (w.source.handed b₁
        < w.source.capture ((b₁ + dep.captureBuffer) * B)) = true at hk₁
      exact decide_eq_true_eq.mp hk₁
    have hle2 : w.source.capture (b₂ * B) ≤ w.source.handed b₂ := by
      have hidx : b₂ * B ≤ (b₂ + 1) * B - 1 := by
        have hmul : (b₂ + 1) * B = b₂ * B + B := by rw [add_mul, one_mul]
        omega
      exact (w.source.capture_strictMono.monotone hidx).trans (w.source.handed_after b₂)
    have hpr_pos : (0 : ℝ) < (physRateBoundK : ℝ) := by rw [physRateBoundK_real]; norm_num
    have hdt : w.source.handed b₂ - w.source.handed b₁
        ≤ Real.exp maxClockLogRate * (physRateBoundK : ℝ) :=
      unifiedWorld_clock_sub_le_inv dep p dep.sender hpr_pos.le hgap.le
    have hcap_lt : w.source.capture (b₂ * B) - w.source.capture ((b₁ + dep.captureBuffer) * B)
        < Real.exp maxClockLogRate * (physRateBoundK : ℝ) := by linarith
    have hcap_lo := (unifiedWorld_capture_sub_bounds dep p (Nat.mul_le_mul_right B hbuf)).1
    have hmul_lo : Real.exp (-maxClockLogRate)
          * ((((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ) * (B : ℝ)) / dep.rate)
        < Real.exp maxClockLogRate * (physRateBoundK : ℝ) := by
      have hcast : (((b₂ * B : ℕ) : ℝ) - (((b₁ + dep.captureBuffer) * B : ℕ) : ℝ))
          = ((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ) * (B : ℝ) := by
        rw [Nat.cast_sub hbuf]; push_cast; ring
      rw [hcast] at hcap_lo
      exact lt_of_le_of_lt hcap_lo hcap_lt
    have hstep := mul_lt_mul_of_pos_left hmul_lo (Real.exp_pos maxClockLogRate)
    have he1 : Real.exp maxClockLogRate
          * (Real.exp (-maxClockLogRate)
            * ((((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ) * (B : ℝ)) / dep.rate))
        = (((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ) * (B : ℝ)) / dep.rate := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have he2 : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * (physRateBoundK : ℝ))
        = Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, two_mul]
    rw [he1, he2] at hstep
    have hbdR : ((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ)
        < Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ) * (dep.rate / (B : ℝ)) := by
      have h1 : ((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ) * (B : ℝ)
          < Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ) * dep.rate := by
        rwa [div_lt_iff₀ dep.rate_pos] at hstep
      rw [← mul_div_assoc, lt_div_iff₀ hB_posR]
      exact h1
    have hceil : b₂ - (b₁ + dep.captureBuffer)
        < Nat.ceil (Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ)
            * (dep.rate / (B : ℝ))) + 1 := by
      have hle : ((b₂ - (b₁ + dep.captureBuffer) : ℕ) : ℝ)
          < ((Nat.ceil (Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ)
              * (dep.rate / (B : ℝ))) + 1 : ℕ) : ℝ) := by
        have hc := Nat.le_ceil (Real.exp (2 * maxClockLogRate) * (physRateBoundK : ℝ)
          * (dep.rate / (B : ℝ)))
        push_cast; linarith
      exact_mod_cast hle
    dsimp only [B] at hceil
    unfold tightMaxKeptPerPhysSec
    omega

/-- Number of integers `x ∈ Finset.Ico a b` satisfying `x % k = r` is at most `(b - a) / k + 1`. -/
private theorem card_Ico_mod_eq_le (a b k r : ℕ) (hk : 0 < k) :
    ((Finset.Ico a b).filter fun x => x % k = r).card ≤ (b - a) / k + 1 := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (not_lt.mpr hab)]; simp
  · push Not at hab
    let f : ℕ → ℕ := fun x => (x - a) / k
    have hmaps : ∀ x ∈ (Finset.Ico a b).filter (fun x => x % k = r),
        f x ∈ Finset.range ((b - a) / k + 1) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hinj : Set.InjOn f ↑((Finset.Ico a b).filter fun x => x % k = r) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
      dsimp only [f] at hxy
      have hdiv : ∀ z, z - a = ((z - a) / k) * k + ((z - a) % k) := fun z => by
        have := Nat.div_add_mod (z - a) k; rw [Nat.mul_comm] at this; omega
      have hmod_eq : (x - a) % k = (y - a) % k := by
        have h1 : x = a + (x - a) := by omega
        have h2 : y = a + (y - a) := by omega
        have hm1 : (a % k + (x - a) % k) % k = r := by
          rw [← Nat.add_mod, ← h1]; exact hx.2
        have hm2 : (a % k + (y - a) % k) % k = r := by
          rw [← Nat.add_mod, ← h2]; exact hy.2
        have hlt1 : (x - a) % k < k := Nat.mod_lt _ hk
        have hlt2 : (y - a) % k < k := Nat.mod_lt _ hk
        have hltA : a % k < k := Nat.mod_lt _ hk
        by_cases c1 : a % k + (x - a) % k < k <;> by_cases c2 : a % k + (y - a) % k < k
        · rw [Nat.mod_eq_of_lt c1] at hm1; rw [Nat.mod_eq_of_lt c2] at hm2; omega
        · rw [Nat.mod_eq_of_lt c1] at hm1
          have hsub : (a % k + (y - a) % k) % k = a % k + (y - a) % k - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hm2; omega
        · rw [Nat.mod_eq_of_lt c2] at hm2
          have hsub : (a % k + (x - a) % k) % k = a % k + (x - a) % k - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hm1; omega
        · have hsub1 : (a % k + (x - a) % k) % k = a % k + (x - a) % k - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hsub2 : (a % k + (y - a) % k) % k = a % k + (y - a) % k - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub1] at hm1; rw [hsub2] at hm2; omega
      have hxa := hdiv x
      have hya := hdiv y
      rw [hxy, hmod_eq] at hxa
      omega
    calc ((Finset.Ico a b).filter fun x => x % k = r).card
        ≤ (Finset.range ((b - a) / k + 1)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
      _ = (b - a) / k + 1 := Finset.card_range _

/-- Helper: foldl of `gateOutbound` step function matching `UnifiedAlgKernel.gateOutbound`. -/
private def freshGateStep (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :
    List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
  let (dst, msg, sym?) := c
  let ln := laneOfMsg msg sym?
  let (mCap, fCap) := laneBudget p ln
  let fCost := if sym?.isSome then capBlock else 0
  let recent := (assocGet acc.1 (ln, dst) []).filter fun x =>
    AlgScalar.lt (sSub now physRateBoundK) x.1
  let usedF := recent.foldl (fun s x => s + x.2) 0
  if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
    (assocSet acc.1 (ln, dst) (recent ++ [(now, fCost)]), c :: acc.2)
  else acc

private theorem freshGateStep_foldl_log_eq_of_none (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (ln : AlgLane) (dst : H) (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (hxs : ∀ x ∈ xs, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (ln, dst)) :
    assocGet (xs.foldl (freshGateStep p capBlock now) acc).1 (ln, dst) []
      = assocGet acc.1 (ln, dst) [] := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [List.foldl_cons]
      rw [ih _ (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      have hne := hxs x (List.mem_cons_self ..)
      dsimp only [freshGateStep]
      split_ifs <;> first | exact assocGet_assocSet_ne _ hne _ _ | rfl

private theorem freshGateStep_foldl_mem_snd (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)) (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (h : c ∈ acc.2) :
    c ∈ (xs.foldl (freshGateStep p capBlock now) acc).2 := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
      dsimp only [List.foldl_cons]
      refine ih _ ?_
      dsimp only [freshGateStep]
      split_ifs <;> first | exact List.mem_cons_of_mem x h | exact h

private theorem foldl_sum_const_snd (capBlock : ℕ) (zs : List (ℝ × ℕ))
    (hz : ∀ y ∈ zs, y.2 = capBlock) :
    zs.foldl (fun s y => s + y.2) 0 = zs.length * capBlock := by
  have hgen : ∀ (init : ℕ) (xs : List (ℝ × ℕ)), (∀ y ∈ xs, y.2 = capBlock) →
      xs.foldl (fun s y => s + y.2) init = init + xs.length * capBlock := by
    intro init xs
    induction xs generalizing init with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hxs
        simp only [List.foldl_cons, List.length_cons, hxs x (List.mem_cons_self ..)]
        rw [ih (init + capBlock) (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
        rw [Nat.succ_mul]; omega
  simpa using hgen 0 zs hz

/-- **Deterministic admission for `.audioFresh` systematic & parity sends:**
if `cands = pre ++ (dst, msg, some sym) :: post` with `laneOfMsg msg (some sym) = .audioFresh`,
no candidate in `pre` targets `(.audioFresh, dst)`, all prior log entries have frame cost
`capBlock`, and `recent.length + 1 ≤ freshMsgs ∧ (recent.length + 1) * capBlock ≤ freshFrames`,
then `(dst, msg, some sym)` is admitted by `gateOutbound`! -/
theorem gateOutbound_admits_split_audio (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (pre post : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    {dst : H} {msg : AlgMsg H R ℝ} {sym : ℕ × ℕ}
    (hln : laneOfMsg msg (some sym) = .audioFresh)
    (hpre : ∀ x ∈ pre, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioFresh, dst))
    (hblk : ∀ y ∈ assocGet log (.audioFresh, dst) [], y.2 = capBlock)
    (hmCap : ((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1 ≤ p.freshMsgs)
    (hfCap : (((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1) * capBlock ≤ p.freshFrames) :
    (dst, msg, some sym) ∈
      (gateOutbound p capBlock now log (pre ++ (dst, msg, some sym) :: post)).2 := by
  change (dst, msg, some sym) ∈ ((pre ++ (dst, msg, some sym) :: post).foldl
    (freshGateStep p capBlock now) (log, [])).2.reverse
  rw [List.mem_reverse, List.foldl_append, List.foldl_cons]
  set acc1 := pre.foldl (freshGateStep p capBlock now) (log, [])
  have hlog1 : assocGet acc1.1 (.audioFresh, dst) [] = assocGet log (.audioFresh, dst) [] :=
    freshGateStep_foldl_log_eq_of_none p capBlock now .audioFresh dst pre (log, []) hpre
  refine freshGateStep_foldl_mem_snd p capBlock now (dst, msg, some sym) post _ ?_
  dsimp only [freshGateStep]
  rw [hln, hlog1]
  have hused := foldl_sum_const_snd capBlock
    ((assocGet log (.audioFresh, dst) []).filter fun y => AlgScalar.lt (sSub now physRateBoundK) y.1)
    (fun y hy => hblk y (List.mem_of_mem_filter hy))
  have hcond : (decide (((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1 ≤ (laneBudget p .audioFresh).1)
      && decide (((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).foldl (fun s y => s + y.2) 0 + capBlock
        ≤ (laneBudget p .audioFresh).2)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hused]
    change _ ≤ p.freshMsgs ∧ _ + capBlock ≤ p.freshFrames
    exact ⟨hmCap, by simpa [Nat.succ_mul] using hfCap⟩
  simp only [Option.isSome_some, ↓reduceIte, hcond]
  exact List.mem_cons_self ..

private theorem freshGateStep_append (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) :
    ∃ rest, (xs.foldl (freshGateStep p capBlock now) acc).2.reverse = acc.2.reverse ++ rest := by
  induction xs generalizing acc with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨rest,h⟩ := ih (freshGateStep p capBlock now acc x)
    rw [h]
    dsimp only [freshGateStep]
    split_ifs <;> first | exact ⟨rest, rfl⟩ | exact ⟨x :: rest, by simp⟩

/-- Preserve both packet positions, including when the two symbols and
headers agree. Membership alone would allow a single transmission. -/
private theorem gateOutbound_pair_prefix (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (pre post : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    {dst : H} {msg1 msg2 : AlgMsg H R ℝ} {sym1 sym2 : ℕ × ℕ}
    (hln1 : laneOfMsg msg1 (some sym1) = .audioFresh)
    (hln2 : laneOfMsg msg2 (some sym2) = .audioFresh)
    (hpre : ∀ x ∈ pre, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioFresh, dst))
    (hblk : ∀ y ∈ assocGet log (.audioFresh, dst) [], y.2 = capBlock)
    (hmCap : ((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2 ≤ p.freshMsgs)
    (hfCap : (((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2) * capBlock ≤ p.freshFrames) :
    ∃ rest, (gateOutbound p capBlock now log
        (pre ++ (dst, msg1, some sym1) :: (dst, msg2, some sym2) :: post)).2 =
      (gateOutbound p capBlock now log pre).2 ++
        (dst, msg1, some sym1) :: (dst, msg2, some sym2) :: rest := by
  change ∃ rest, ((pre ++ (dst, msg1, some sym1) :: (dst, msg2, some sym2) :: post).foldl
    (freshGateStep p capBlock now) (log, [])).2.reverse =
      (pre.foldl (freshGateStep p capBlock now) (log, [])).2.reverse ++
        (dst, msg1, some sym1) :: (dst, msg2, some sym2) :: rest
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons]
  set acc1 := pre.foldl (freshGateStep p capBlock now) (log, [])
  have hlog1 : assocGet acc1.1 (.audioFresh, dst) [] = assocGet log (.audioFresh, dst) [] :=
    freshGateStep_foldl_log_eq_of_none p capBlock now .audioFresh dst pre (log, []) hpre
  set rec0 := (assocGet log (.audioFresh, dst) []).filter fun y =>
    AlgScalar.lt (sSub now physRateBoundK) y.1
  have hused0 : rec0.foldl (fun s y => s + y.2) 0 = rec0.length * capBlock :=
    foldl_sum_const_snd capBlock rec0 (fun y hy => hblk y (List.mem_of_mem_filter hy))
  have hcond1 : (decide (rec0.length + 1 ≤ (laneBudget p .audioFresh).1)
      && decide (rec0.foldl (fun s y => s + y.2) 0 + capBlock ≤ (laneBudget p .audioFresh).2))
      = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hused0]
    change rec0.length + 1 ≤ p.freshMsgs ∧ rec0.length * capBlock + capBlock ≤ p.freshFrames
    refine ⟨by omega, ?_⟩
    have : (rec0.length + 1) * capBlock ≤ (rec0.length + 2) * capBlock :=
      Nat.mul_le_mul_right capBlock (by omega)
    have hsucc : (rec0.length + 1) * capBlock = rec0.length * capBlock + capBlock := Nat.succ_mul _ _
    omega
  have hacc2 : freshGateStep p capBlock now acc1 (dst, msg1, some sym1)
      = (assocSet acc1.1 (.audioFresh, dst) (rec0 ++ [(now, capBlock)]),
          (dst, msg1, some sym1) :: acc1.2) := by
    dsimp only [freshGateStep]
    rw [hln1, hlog1]
    change (if decide (rec0.length + 1 ≤ (laneBudget p .audioFresh).1)
        && decide (rec0.foldl (fun s y => s + y.2) 0 + capBlock ≤ (laneBudget p .audioFresh).2)
      then (assocSet acc1.1 (.audioFresh, dst) (rec0 ++ [(now, capBlock)]),
        (dst, msg1, some sym1) :: acc1.2) else acc1) = _
    simp only [hcond1, ↓reduceIte]
  rw [hacc2]
  obtain ⟨rest,hr⟩ := freshGateStep_append p capBlock now post
    (freshGateStep p capBlock now
      (assocSet acc1.1 (.audioFresh, dst) (rec0 ++ [(now, capBlock)]),
        (dst, msg1, some sym1) :: acc1.2) (dst, msg2, some sym2))
  refine ⟨rest, hr.trans ?_⟩
  dsimp only [freshGateStep]
  rw [hln2, assocGet_assocSet_self (α := AlgLane × H)]
  set rec1 := (rec0 ++ [(now, capBlock)]).filter fun y => AlgScalar.lt (sSub now physRateBoundK) y.1
  have hrec1_len : rec1.length ≤ rec0.length + 1 := by
    calc rec1.length ≤ (rec0 ++ [(now, capBlock)]).length := List.length_filter_le ..
      _ = rec0.length + 1 := by simp
  have hrec1_blk : ∀ y ∈ rec1, y.2 = capBlock := fun y hy => by
    have hm := List.mem_of_mem_filter hy
    rcases List.mem_append.mp hm with h1 | h2
    · exact hblk y (List.mem_of_mem_filter h1)
    · simp only [List.mem_singleton] at h2; rw [h2]
  have hused1 : rec1.foldl (fun s y => s + y.2) 0 = rec1.length * capBlock :=
    foldl_sum_const_snd capBlock rec1 hrec1_blk
  have hcond2 : (decide (rec1.length + 1 ≤ (laneBudget p .audioFresh).1)
      && decide (rec1.foldl (fun s y => s + y.2) 0 + capBlock ≤ (laneBudget p .audioFresh).2))
      = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hused1]
    change rec1.length + 1 ≤ p.freshMsgs ∧ rec1.length * capBlock + capBlock ≤ p.freshFrames
    refine ⟨by omega, ?_⟩
    have : (rec1.length + 1) * capBlock ≤ (rec0.length + 2) * capBlock :=
      Nat.mul_le_mul_right capBlock (by omega)
    have hsucc : (rec1.length + 1) * capBlock = rec1.length * capBlock + capBlock := Nat.succ_mul _ _
    omega
  simp only [Option.isSome_some, ↓reduceIte, hcond2]
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- **Deterministic admission for a second `.audioFresh` candidate (`par`) immediately following
`sys`:** if `recent.length + 2 ≤ freshMsgs` and `(recent.length + 2) * capBlock ≤ freshFrames`,
BOTH `sys` and `par` are admitted by `gateOutbound`! -/
theorem gateOutbound_admits_pair_audio (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (pre post : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    {dst : H} {msg1 msg2 : AlgMsg H R ℝ} {sym1 sym2 : ℕ × ℕ}
    (hln1 : laneOfMsg msg1 (some sym1) = .audioFresh)
    (hln2 : laneOfMsg msg2 (some sym2) = .audioFresh)
    (hpre : ∀ x ∈ pre, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioFresh, dst))
    (hblk : ∀ y ∈ assocGet log (.audioFresh, dst) [], y.2 = capBlock)
    (hmCap : ((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2 ≤ p.freshMsgs)
    (hfCap : (((assocGet log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2) * capBlock ≤ p.freshFrames) :
    (dst, msg2, some sym2) ∈
      (gateOutbound p capBlock now log
        (pre ++ (dst, msg1, some sym1) :: (dst, msg2, some sym2) :: post)).2 := by
  obtain ⟨rest,he⟩ := gateOutbound_pair_prefix p capBlock now log pre post
    hln1 hln2 hpre hblk hmCap hfCap
  rw [he]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

omit [DecidableEq H] in
private theorem repairSlots_step (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (now : ℝ) (log : List (ℝ × ℕ)) {n : ℕ} (h : n+1 ≤ repairSlots cfg p now log) :
    let recent := log.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1
    recent.length + 1 ≤ p.retxMsgs ∧
    recent.foldl (fun s x => s+x.2) 0 + cfg.capBlock ≤ p.retxFrames ∧
    n ≤ repairSlots cfg p now (recent ++ [(now,cfg.capBlock)]) := by
  let active := fun x : ℝ × ℕ => AlgScalar.lt (sSub now physRateBoundK) x.1
  let recent := log.filter active
  let used := recent.foldl (fun s x => s+x.2) 0
  have hb : 0 < cfg.capBlock := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  change n+1 ≤ min (p.retxMsgs - recent.length) ((p.retxFrames - used) / cfg.capBlock) at h
  obtain ⟨hm,hf⟩ := le_min_iff.mp h
  rw [Nat.le_div_iff_mul_le hb, Nat.succ_mul] at hf
  have hnow : active (now,cfg.capBlock) = true := by
    change decide (now - (physRateBoundK : ℝ) < now) = true
    rw [physRateBoundK_real]
    exact decide_eq_true (sub_lt_self _ (by norm_num))
  have he : recent.filter active = recent :=
    List.filter_eq_self.mpr fun _ hx => (List.mem_filter.mp hx).2
  change recent.length + 1 ≤ p.retxMsgs ∧ used + cfg.capBlock ≤ p.retxFrames ∧ _
  refine ⟨by omega, by omega, ?_⟩
  unfold repairSlots
  change n ≤ min (p.retxMsgs - ((recent ++ [(now,cfg.capBlock)]).filter active).length)
    ((p.retxFrames - ((recent ++ [(now,cfg.capBlock)]).filter active).foldl
        (fun s x => s+x.2) 0) / cfg.capBlock)
  simp only [List.filter_append, he, List.filter_cons, hnow, ↓reduceIte, List.filter_nil,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
  change n ≤ min (p.retxMsgs - (recent.length + 1)) ((p.retxFrames - (used + cfg.capBlock)) / cfg.capBlock)
  rw [le_min_iff, Nat.le_div_iff_mul_le hb]
  omega

private theorem gate_repair_fold (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (now : ℝ) (dst : H) (xs : List (H × AlgMsg H R ℝ × ℕ × ℕ))
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (acc : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (hl : ∀ x ∈ xs, x.1 = dst ∧ laneOfMsg x.2.1 (some x.2.2) = .audioRetx)
    {reserve : ℕ} (hc : reserve + xs.length ≤ repairSlots cfg p now (assocGet log (.audioRetx,dst) [])) :
    let batch := xs.map fun x => (x.1,x.2.1,some x.2.2)
    let out := batch.foldl (freshGateStep p cfg.capBlock now) (log,acc)
    out.2.reverse = acc.reverse ++ batch ∧
      reserve ≤ repairSlots cfg p now (assocGet out.1 (.audioRetx,dst) []) := by
  induction xs generalizing log acc with
  | nil => exact ⟨(List.append_nil _).symm,hc⟩
  | cons x xs ih =>
    obtain ⟨hd,hlane⟩ := hl x (List.mem_cons_self ..)
    let recent := (assocGet log (.audioRetx,dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1
    obtain ⟨hm,hf,ht⟩ := repairSlots_step cfg p now _ (n := reserve + xs.length) hc
    let a := (x.1,x.2.1,some x.2.2)
    let next := assocSet log (.audioRetx,dst) (recent ++ [(now,cfg.capBlock)])
    have hstep : freshGateStep p cfg.capBlock now (log,acc) a = (next,a :: acc) := by
      dsimp only [freshGateStep,a]
      rw [hlane, hd]
      have hcond : (decide (recent.length+1 ≤ (laneBudget p .audioRetx).1) &&
          decide (recent.foldl (fun s y => s+y.2) 0 + cfg.capBlock ≤ (laneBudget p .audioRetx).2)) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,decide_eq_true hf⟩
      simp only [Option.isSome_some, ↓reduceIte]
      exact ite_eq_left hcond
    have hn : reserve + xs.length ≤ repairSlots cfg p now (assocGet next (.audioRetx,dst) []) := by
      unfold next
      rw [assocGet_assocSet_self]
      exact ht
    dsimp only
    have hh := ih next (a :: acc) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hn
    dsimp only at hh
    rw [List.map_cons, List.foldl_cons, hstep]
    refine ⟨?_,hh.2⟩
    rw [hh.1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, a]

/-- Every symbol selected for a retransmission passes the sliding-window
gate, in order. Applies also to a partially occupied or empty retry lane.
The network may still delay or lose these packets. -/
theorem stepHost_feedback_sends [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (origin : H) (st : AlgState H R ℝ) (now : ℝ) (epoch : ℕ) (gaps : List ℕ)
    (stats : List (Fin R × AlgSpeakerStats ℝ)) (br : List ℕ) (stamp : ℝ) :
    (stepHost cfg p cfg.sender st ⟨now,.received origin (.feedback epoch gaps stats) br stamp⟩).2.sends =
      (receiveFeedback cfg p origin st now epoch gaps stats).2.map fun x => (x.1,x.2.1,some x.2.2) := by
  let xs := (receiveFeedback cfg p origin st now epoch gaps stats).2
  obtain ⟨hb,hm⟩ := receiveFeedback_batch cfg p origin st now epoch gaps stats
  have hc : xs.length ≤ repairSlots cfg p now (assocGet st.log (.audioRetx,origin) []) :=
    hb.trans ((min_le_right _ _).trans (min_le_left ..))
  have hl : ∀ x ∈ xs, x.1 = origin ∧ laneOfMsg x.2.1 (some x.2.2) = .audioRetx := by
    intro x hx
    obtain ⟨hd,_,_,he,_⟩ := hm x hx
    exact ⟨hd,by rw [he]; rfl⟩
  simp only [stepHost, stepReceived, ↓reduceIte, List.map_nil, List.append_nil]
  exact (gate_repair_fold cfg p now origin xs st.log [] hl (reserve := 0) (by simpa using hc)).1

/-- Only the first affordable residues of a group can carry a repair,
even if the receiver's feedback changes in the middle of a group. -/
def ValidParitySlot (tp : DerivedParams ℝ) (b : ℕ) : Prop :=
  b % tp.fecK < tp.fecParities

private theorem validParitySlot_of_pacedParitySlot {tp : DerivedParams ℝ} {effPar b j : ℕ}
    (heff : effPar ≤ tp.fecParities) (hslot : pacedParitySlot tp.fecK effPar b = some j) :
    ValidParitySlot tp b := by
  unfold pacedParitySlot at hslot
  split at hslot
  next h => exact lt_of_lt_of_le h.2 heff
  next => contradiction

/-- Inductive `.audioFresh` log invariant for sender `dep.sender` at step `n` of
`unifiedTightSolution`: every logged `.audioFresh` entry for destination `dst` carries frame cost
`cfg.capBlock` and pairs bijectively with a distinct `(b', isPar)` witness (`b' < capCount`,
`kept b' = true`, reading `= r_s(handed b')`, and `isPar = true → ValidParitySlot tp b'`). -/
def FreshAudioLogInv [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop :=
  let σ := unifiedTightSolution dep lookahead c knobs
  let w := unifiedWorld dep p
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep lookahead c knobs
  let st := tightHostStateAt dep lookahead c knobs w la dep.sender n
  st.capCount = (σ.states w la n).handedNext
  ∧ ∀ dst : H,
      ∃ ws : List (ℕ × Bool),
        let log := assocGet st.log (.audioFresh, dst) []
        ws.length = log.length
        ∧ ws.Nodup
        ∧ ∀ (i : ℕ) (hi1 : i < ws.length) (hi2 : i < log.length),
            let wi := ws[i]'hi1
            (log[i]'hi2).2 = cfg.capBlock
            ∧ wi.1 < st.capCount
            ∧ w.source.kept wi.1 = true
            ∧ (w.clock dep.sender).read (w.source.handed wi.1) = (log[i]'hi2).1
            ∧ (wi.2 = true → ValidParitySlot tp wi.1)

private theorem freshGateStep_preserve_freshInv [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (dst : H) (now : ℝ)
    (bBound : ℕ) (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (cand : H × AlgMsg H R ℝ × Option (ℕ × ℕ))
    (ws : List (ℕ × Bool))
    (hlen : ws.length = (assocGet log (.audioFresh, dst) []).length)
    (hnd : ws.Nodup)
    (hprop : ∀ (i : ℕ) (hi1 : i < ws.length) (hi2 : i < (assocGet log (.audioFresh, dst) []).length),
      let wi := ws[i]'hi1
      ((assocGet log (.audioFresh, dst) [])[i]'hi2).2 = (AlgConfig.ofDeployment dep).capBlock
      ∧ wi.1 < bBound
      ∧ (unifiedWorld dep p).source.kept wi.1 = true
      ∧ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed wi.1)
          = ((assocGet log (.audioFresh, dst) [])[i]'hi2).1
      ∧ (wi.2 = true → ValidParitySlot (tightParamsOfDeployment dep lookahead c knobs) wi.1))
    (b' : ℕ) (isPar : Bool)
    (hcand : (laneOfMsg cand.2.1 cand.2.2, cand.1) = (.audioFresh, dst) →
      cand.2.2.isSome = true
      ∧ b' < bBound
      ∧ (b', isPar) ∉ ws
      ∧ (unifiedWorld dep p).source.kept b' = true
      ∧ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed b') = now
      ∧ (isPar = true → ValidParitySlot (tightParamsOfDeployment dep lookahead c knobs) b')) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let log1 := (freshGateStep tp cfg.capBlock now (log, []) cand).1
    ∃ ws1 : List (ℕ × Bool),
      ws1.length = (assocGet log1 (.audioFresh, dst) []).length
      ∧ ws1.Nodup
      ∧ (∀ x ∈ ws1, x ∈ ws ∨ x = (b', isPar))
      ∧ ∀ (i : ℕ) (hi1 : i < ws1.length) (hi2 : i < (assocGet log1 (.audioFresh, dst) []).length),
          let wi := ws1[i]'hi1
          ((assocGet log1 (.audioFresh, dst) [])[i]'hi2).2 = cfg.capBlock
          ∧ wi.1 < bBound
          ∧ (unifiedWorld dep p).source.kept wi.1 = true
          ∧ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed wi.1)
              = ((assocGet log1 (.audioFresh, dst) [])[i]'hi2).1
          ∧ (wi.2 = true → ValidParitySlot tp wi.1) := by
  intro cfg tp log1
  by_cases heq : (laneOfMsg cand.2.1 cand.2.2, cand.1) = (.audioFresh, dst)
  · obtain ⟨hsome, hb', hnotmem, hkept', hnow', hpar'⟩ := hcand heq
    have hln : laneOfMsg cand.2.1 cand.2.2 = .audioFresh := congrArg Prod.fst heq
    have hdst : cand.1 = dst := congrArg Prod.snd heq
    set old := assocGet log (.audioFresh, dst) []
    set recent := old.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1
    have hlog1_cases : assocGet log1 (.audioFresh, dst) [] = old
        ∨ assocGet log1 (.audioFresh, dst) [] = recent ++ [(now, cfg.capBlock)] := by
      dsimp only [log1, freshGateStep]
      rw [hln, hdst, hsome]
      simp only [↓reduceIte]
      split_ifs
      · right; exact assocGet_assocSet_self (α := AlgLane × H) _ _ _ _
      · left; rfl
    rcases hlog1_cases with hsame | happ
    · refine ⟨ws, hsame ▸ hlen, hnd, fun x hx => Or.inl hx, fun i hi1 hi2 => ?_⟩
      have hi2' : i < old.length := hsame ▸ hi2
      simp only [hsame]
      exact hprop i hi1 hi2'
    · let zipped := ws.zip old
      have hzip_len : zipped.length = old.length := by simp [zipped, hlen]
      let filt := zipped.filter fun z => AlgScalar.lt (sSub now physRateBoundK) z.2.1
      have hfilt_snd : filt.map Prod.snd = recent := by
        dsimp only [filt, zipped, recent]
        have hmap_f : ∀ (xs : List (ℕ × Bool)) (bs : List (ℝ × ℕ)),
            xs.length = bs.length →
            ((xs.zip bs).filter fun z => AlgScalar.lt (sSub now physRateBoundK) z.2.1).map Prod.snd
              = bs.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1 := by
          intro xs bs
          induction xs generalizing bs with
          | nil => intro h; cases bs <;> simp_all
          | cons a xs ih =>
              intro h; cases bs with
              | nil => simp at h
              | cons b bs =>
                  simp only [List.length_cons, Nat.succ.injEq] at h
                  simp only [List.zip_cons_cons, List.filter_cons]
                  split_ifs
                  · simp only [List.map_cons, ih bs h]
                  · exact ih bs h
        exact hmap_f ws old hlen
      let wsFilt := filt.map Prod.fst
      have hwsFilt_sub : ∀ x ∈ wsFilt, x ∈ ws := fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
        exact (List.of_mem_zip (List.mem_of_mem_filter hab)).1
      have hwsFilt_nd : wsFilt.Nodup := by
        have hsub : wsFilt.Sublist ws := by
          have h1 : (filt.map Prod.fst).Sublist (zipped.map Prod.fst) :=
            (List.filter_sublist).map Prod.fst
          have h2 : zipped.map Prod.fst = ws := by
            dsimp only [zipped]
            exact List.map_fst_zip (by omega)
          rwa [h2] at h1
        exact hsub.nodup hnd
      have hwsFilt_len : wsFilt.length = recent.length := by
        dsimp only [wsFilt]; rw [List.length_map, ← hfilt_snd, List.length_map]
      have hwsFilt_prop : ∀ (i : ℕ) (hi1 : i < wsFilt.length) (hi2 : i < recent.length),
          let wi := wsFilt[i]'hi1
          (recent[i]'hi2).2 = cfg.capBlock
          ∧ wi.1 < bBound
          ∧ (unifiedWorld dep p).source.kept wi.1 = true
          ∧ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed wi.1)
              = (recent[i]'hi2).1
          ∧ (wi.2 = true → ValidParitySlot tp wi.1) := by
        intro i hi1 hi2
        have hi_f : i < filt.length := by
          have : filt.length = recent.length := by rw [← hfilt_snd, List.length_map]
          omega
        have hmem_zip : filt[i] ∈ zipped := List.mem_of_mem_filter (List.getElem_mem hi_f)
        obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hmem_zip
        have hj_old : j < old.length := by rw [← hzip_len]; exact hj
        have hj_ws : j < ws.length := by omega
        have hpair_eq : filt[i] = (ws[j]'hj_ws, old[j]'hj_old) := by
          rw [← hget_j]; exact List.getElem_zip
        have hwf_eq : wsFilt[i]'hi1 = (filt[i]).1 := List.getElem_map ..
        have hrec_eq : recent[i]'hi2 = (filt[i]).2 := by
          have h1 : (filt.map Prod.snd)[i]'(by rwa [hfilt_snd]) = (filt[i]'hi_f).2 :=
            List.getElem_map ..
          simpa [hfilt_snd] using h1
        rw [hwf_eq, hrec_eq, hpair_eq]
        exact hprop j hj_ws hj_old
      refine ⟨wsFilt ++ [(b', isPar)], ?_, ?_, ?_, ?_⟩
      · rw [happ, List.length_append, List.length_append, hwsFilt_len]; simp
      · rw [List.nodup_append]
        refine ⟨hwsFilt_nd, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; rw [hb]
        intro hab; rw [hab] at ha
        exact hnotmem (hwsFilt_sub _ ha)
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact Or.inl (hwsFilt_sub x h1)
        · rw [List.mem_singleton] at h2; exact Or.inr h2
      · intro i hi1 hi2
        have hi2' : i < (recent ++ [(now, cfg.capBlock)]).length := happ ▸ hi2
        simp only [happ]
        by_cases hlt : i < recent.length
        · have h1 : (wsFilt ++ [(b', isPar)])[i]'hi1 = wsFilt[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have h2 : (recent ++ [(now, cfg.capBlock)])[i]'hi2' = recent[i]'hlt :=
            List.getElem_append_left hlt
          rw [h1, h2]
          exact hwsFilt_prop i (by omega) hlt
        · have hi_eq : i = recent.length := by simp at hi2'; omega
          have h1 : (wsFilt ++ [(b', isPar)])[i]'hi1 = (b', isPar) := by
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq, hwsFilt_len]
          have h2 : (recent ++ [(now, cfg.capBlock)])[i]'hi2' = (now, cfg.capBlock) := by
            rw [List.getElem_append_right (by omega)]
            simp [hi_eq]
          rw [h1, h2]
          exact ⟨rfl, hb', hkept', hnow', hpar'⟩
  · have hsame : assocGet log1 (.audioFresh, dst) [] = assocGet log (.audioFresh, dst) [] := by
      dsimp only [log1, freshGateStep]
      split_ifs <;> first | exact assocGet_assocSet_ne _ heq _ _ | rfl
    refine ⟨ws, hsame ▸ hlen, hnd, fun x hx => Or.inl hx, fun i hi1 hi2 => ?_⟩
    have hi2' : i < (assocGet log (.audioFresh, dst) []).length := hsame ▸ hi2
    simp only [hsame]
    exact hprop i hi1 hi2'

private theorem remotes_nodup (cfg : AlgConfig H R ℝ) : cfg.remotes.Nodup := by
  unfold AlgConfig.remotes AlgConfig.hosts
  have hloop : ∀ (us vs : List H), vs.Nodup → (List.eraseDupsBy.loop (· == ·) us vs).Nodup := by
    intro us
    induction us with
    | nil => intro vs hvs; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hvs
    | cons a us ih =>
        intro vs hvs
        simp only [List.eraseDupsBy.loop]
        cases hmem : vs.any (fun x2 => a == x2) with
        | true => exact ih vs hvs
        | false =>
            refine ih (a :: vs) (List.nodup_cons.mpr ⟨?_, hvs⟩)
            intro ha
            have ht : (vs.any fun x2 => a == x2) = true :=
              List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
            rw [ht] at hmem; cases hmem
  exact List.Nodup.filter _ (hloop _ [] List.nodup_nil)

/-- Helper: non-`handed` events on `dep.sender` preserve `capCount` and `assocGet log (.audioFresh, dst)`. -/
private theorem stepHost_nonHanded_freshAudio [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (e : AlgEvent H R ℝ)
    (hnh : ∀ frames rep, e.obs ≠ .handed frames rep) (dst : H) :
    (stepHost cfg tp cfg.sender st e).1.capCount = st.capCount
      ∧ assocGet (stepHost cfg tp cfg.sender st e).1.log (.audioFresh, dst) []
          = assocGet st.log (.audioFresh, dst) [] := by
  rcases e with ⟨now, obs⟩
  cases obs with
  | handed frames rep => exact absurd rfl (hnh frames rep)
  | asked r outs rep =>
      unfold stepHost; dsimp only [stepAsked]
      refine ⟨rfl, gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst
        fun x hx => by simp at hx⟩
  | timer =>
      unfold stepHost; dsimp only
      have hcap : (stepTimer cfg tp cfg.sender st now).state.capCount = st.capCount := by
        unfold stepTimer; dsimp only; split_ifs <;> rfl
      have hlog : (stepTimer cfg tp cfg.sender st now).state.log = st.log := by
        unfold stepTimer; dsimp only; split_ifs <;> rfl
      have haud : (stepTimer cfg tp cfg.sender st now).audio = [] := by
        unfold stepTimer; dsimp only; split_ifs <;> rfl
      refine ⟨hcap, ?_⟩
      rw [hlog, haud]
      refine gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst fun x hx heq => ?_
      simp only [↓reduceIte, List.map_nil, List.nil_append, List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hln : laneOfMsg c.2 none = .audioFresh := congrArg Prod.fst heq
      unfold stepTimer at hc; dsimp only at hc
      simp only [↓reduceIte, List.mem_append] at hc
      rcases hc with (h1 | h2) | h3
      · rw [List.mem_map] at h1; obtain ⟨_, _, rfl⟩ := h1; cases hln
      · rw [List.mem_map] at h2; obtain ⟨_, _, rfl⟩ := h2; cases hln
      · rw [List.mem_filterMap] at h3; obtain ⟨d, _, hd⟩ := h3
        cases hp : assocGet st.pend d none with
        | none => simp [hp] at hd
        | some xy =>
            simp only [hp, Option.map_some, Option.some.injEq] at hd
            subst hd; cases hln
  | received origin contents brought stamp =>
      unfold stepHost; dsimp only
      cases contents with
      | ping t1 =>
          dsimp only [stepReceived]
          set st0 := { st with held := addHeldFrames cfg.capBlock tp.cacheCap st.held brought }
          have hcap : (if (assocGet st0.pend origin none).all (fun x => AlgScalar.lt x.1 t1) = true
              then { st0 with pend := assocSet st0.pend origin (some (t1, stamp)) }
              else st0).capCount = st.capCount := by split_ifs <;> rfl
          have hlog : (if (assocGet st0.pend origin none).all (fun x => AlgScalar.lt x.1 t1) = true
              then { st0 with pend := assocSet st0.pend origin (some (t1, stamp)) }
              else st0).log = st.log := by split_ifs <;> rfl
          refine ⟨hcap, ?_⟩
          rw [hlog]
          exact gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst fun x hx => by
            simp at hx
      | pong t1 t2 t3 =>
          dsimp only [stepReceived]
          simp only [↓reduceIte]
          cases (updatePeerSync tp.knobs tp.syncSlopeCap now t1 t2 t3 stamp
              (assocGet st.peerSync origin PeerSyncState.empty)).2 with
          | none =>
              refine ⟨rfl, gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst
                fun x hx => by simp at hx⟩
          | some e =>
              dsimp only
              refine ⟨rfl, gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst
                fun x hx heq => ?_⟩
              simp only [List.map_nil, List.nil_append, List.mem_map] at hx
              obtain ⟨c, hc, rfl⟩ := hx
              have hln : laneOfMsg c.2 none = .audioFresh := congrArg Prod.fst heq
              by_cases hwk : (!(lookupEdge st.edges origin).isSome) = true
              · simp only [hwk, ↓reduceIte, List.mem_map] at hc
                obtain ⟨_, _, rfl⟩ := hc; cases hln
              · simp only [hwk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
                subst hc; cases hln
      | sync info =>
          dsimp only [stepReceived]
          simp only [↓reduceIte]
          refine ⟨trivial, gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst
            fun x hx => by simp at hx⟩
      | audio seq first capR tgt fr info =>
          dsimp only [stepReceived]
          simp only [↓reduceIte]
          refine ⟨rfl, gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst
            fun x hx => by simp at hx⟩
      | feedback fbEpoch missing stats =>
          dsimp only [stepReceived]
          simp only [↓reduceIte]
          set st0 := { st with held := addHeldFrames cfg.capBlock tp.cacheCap st.held brought }
          have hrf_cap : (receiveFeedback cfg tp origin st0 now fbEpoch missing stats).1.capCount
              = st.capCount := rfl
          have hrf_log : (receiveFeedback cfg tp origin st0 now fbEpoch missing stats).1.log
              = st.log := rfl
          refine ⟨hrf_cap, ?_⟩
          rw [hrf_log]
          refine gateOutbound_log_eq_of_none tp cfg.capBlock now _ _ .audioFresh dst fun x hx heq => ?_
          simp only [List.map_nil, List.append_nil, List.mem_map] at hx
          obtain ⟨a, ha_mem, rfl⟩ := hx
          obtain ⟨_,_,_,hmsg,_⟩ :=
            (receiveFeedback_batch cfg tp origin st0 now fbEpoch missing stats).2 a ha_mem
          have hln : laneOfMsg a.2.1 (some a.2.2) = .audioFresh := congrArg Prod.fst heq
          rw [hmsg] at hln; cases hln

/-- Per-destination audio packet list emitted by `stepHanded` when `frames` is non-empty,
matching `stepHanded` definitionally without unfolding `computeLevelList`. -/
private def handedMkAud [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (d : H) :
    List (H × AlgMsg H R ℝ × ℕ × ℕ) :=
  let kn := tp.knobs
  let b := st.capCount
  let first := (frames.head?.map Prod.fst).getD (b * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD st.lastTarget
  let safeRep0 := safeCapReport cfg kn now rep
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (b * cfg.capBlock))) cfg.rate)
  let orig1 := (updateDevOrigin tp.devWin cfg.blockDur b safeRep st.capRing).2
  let rawCapRead := sAdd orig1 (sDiv (AlgScalar.ofNat first) cfg.rate)
  let capRead := sMax (sSub now (sMul (AlgScalar.ofNat 2) cfg.capBufDur)) (sMin now rawCapRead)
  let tgtChanged := handoverDecision cfg tp st tgtLat
  let (prevLevels1, levels1, switchFrame1) := if cfg.sender = cfg.sender && tgtChanged then
      updateSenderLevels cfg tp st st.edges tgtLat (st.curRoundStats :: st.roundHist)
    else (st.prevLevels, st.levels, st.switchFrame)
  let stTmp := { st with prevLevels := prevLevels1, levels := levels1
                         switchFrame := switchFrame1, lastTarget := tgtLat }
  let k := tp.fecK
  let info := syncInfoFor tp stTmp d now
  let sys := (d, AlgMsg.audio b first capRead tgtLat true info, b / k, b % k)
  let effPar := min tp.fecParities (assocGet st.fecPar d 0)
  let par := match pacedParitySlot k effPar b with
    | some j =>
        let prevG := b / k - 1
        let ok := (List.range k).all fun m => st.cache.any fun e => e.1 == prevG * k + m
        if ok then [(d, AlgMsg.audio b first capRead tgtLat true info, prevG, k + j)] else []
    | none => []
  let copy := if spareCopy cfg tp st d now then
      [(d, AlgMsg.audio b first capRead tgtLat false info, b / k, b % k)] else []
  sys :: (par ++ copy)

private theorem stepHanded_audio_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ)
    (hne : frames.isEmpty = false) :
    (stepHanded cfg tp cfg.sender st now frames rep).audio
      = cfg.remotes.flatMap (handedMkAud cfg tp st now frames rep) := by
  unfold stepHanded; dsimp only
  refine List.flatMap_congr fun d _ => ?_
  rw [hne]; rfl

private theorem handedMkAud_fst [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (d : H)
    {x : H × AlgMsg H R ℝ × ℕ × ℕ} (hx : x ∈ handedMkAud cfg tp st now frames rep d) :
    x.1 = d := by
  unfold handedMkAud at hx; dsimp only at hx
  obtain ⟨_, _, _, rfl⟩ := capturePacket hx
  rfl

/-- The optional copy follows all fresh symbols and only charges the repair lane. -/
private theorem handedMkAud_split [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (dst : H) :
    ∃ fresh tail : List (H × AlgMsg H R ℝ × ℕ × ℕ),
      handedMkAud cfg tp st now frames rep dst = fresh ++ tail ∧
      (∀ a ∈ tail, laneOfMsg a.2.1 (some a.2.2) = .audioRetx) ∧
      (spareCopy cfg tp st dst now → ∃ f cap t i,
        tail = [(dst, AlgMsg.audio st.capCount f cap t false i,
          st.capCount / tp.fecK, st.capCount % tp.fecK)]) ∧
      ∃ sys, (sys.1 = dst ∧ laneOfMsg sys.2.1 (some sys.2.2) = .audioFresh) ∧
        (fresh = [sys] ∨ (ValidParitySlot tp st.capCount ∧ ∃ par,
          par.1 = dst ∧ laneOfMsg par.2.1 (some par.2.2) = .audioFresh ∧ fresh = [sys, par])) := by
  unfold handedMkAud
  dsimp only
  rw [← List.cons_append]
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · intro a ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      rfl
    · cases ha
  · intro hs
    rw [ite_eq_left hs]
    exact ⟨_, _, _, _, rfl⟩
  cases hslot : pacedParitySlot tp.fecK
      (min tp.fecParities (assocGet st.fecPar dst 0)) st.capCount with
  | none => exact ⟨_, ⟨rfl, rfl⟩, Or.inl rfl⟩
  | some j =>
    dsimp only
    by_cases hok : ((List.range tp.fecK).all fun m =>
        st.cache.any fun e => e.1 == (st.capCount / tp.fecK - 1) * tp.fecK + m) = true
    · rw [ite_eq_left hok]
      exact ⟨_, ⟨rfl, rfl⟩, Or.inr ⟨validParitySlot_of_pacedParitySlot
        (Nat.min_le_left _ _) hslot, _, rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right hok]
      exact ⟨_, ⟨rfl, rfl⟩, Or.inl rfl⟩

private theorem gate_spare (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (dst : H)
    (pre post : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (msg : AlgMsg H R ℝ) (sym : ℕ × ℕ) (hl : laneOfMsg msg (some sym) = .audioRetx)
    (hs : spareCopy cfg tp st dst now)
    (hp : ∀ x ∈ pre, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioRetx, dst))
    (ht : ∀ x ∈ post, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioRetx, dst)) :
    let out := gateOutbound tp cfg.capBlock now st.log (pre ++ (dst,msg,some sym) :: post)
    let free := repairSlots cfg tp now (assocGet out.1 (.audioRetx,dst) [])
    (dst,msg,some sym) ∈ out.2 ∧ tp.arqReserve + tp.cacheCap ≤ free ∧
      repairQuota tp free = tp.cacheCap := by
  let acc := pre.foldl (freshGateStep tp cfg.capBlock now) (st.log, [])
  have he : assocGet acc.1 (.audioRetx,dst) [] = assocGet st.log (.audioRetx,dst) [] :=
    freshGateStep_foldl_log_eq_of_none tp cfg.capBlock now .audioRetx dst pre (st.log, []) hp
  have hc : tp.arqReserve + tp.cacheCap + 1 ≤
      repairSlots cfg tp now (assocGet acc.1 (.audioRetx,dst) []) := by
    rw [he]
    exact of_decide_eq_true hs
  let mid := freshGateStep tp cfg.capBlock now acc (dst,msg,some sym)
  obtain ⟨h,hfree⟩ := gate_repair_fold cfg tp now dst [(dst,msg,sym)] acc.1 acc.2
    (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ⟨rfl,hl⟩)
    (reserve := tp.arqReserve + tp.cacheCap) hc
  change mid.2.reverse = acc.2.reverse ++ [(dst,msg,some sym)] at h
  change tp.arqReserve + tp.cacheCap ≤
    repairSlots cfg tp now (assocGet mid.1 (.audioRetx,dst) []) at hfree
  dsimp only [gateOutbound]
  rw [List.foldl_append, List.foldl_cons]
  let out := post.foldl (freshGateStep tp cfg.capBlock now) mid
  let free := repairSlots cfg tp now (assocGet out.1 (.audioRetx,dst) [])
  have hpost : tp.arqReserve + tp.cacheCap ≤ free := by
    unfold free out
    rw [freshGateStep_foldl_log_eq_of_none tp cfg.capBlock now .audioRetx dst post mid ht]
    exact hfree
  change (dst,msg,some sym) ∈ out.2.reverse ∧ _ ≤ free ∧ repairQuota tp free = tp.cacheCap
  refine ⟨?_,hpost,?_⟩
  · rw [List.mem_reverse]
    refine freshGateStep_foldl_mem_snd tp cfg.capBlock now _ post mid ?_
    rw [← List.mem_reverse, h]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · unfold repairQuota
    omega

/-- For each nonempty handover, the observed surplus suffices to send a
copy and still admit a full cached batch with the paced reserve intact. -/
theorem stepHost_spare [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ) (dst : H)
    (hdst : dst ∈ cfg.remotes) (hne : frames.isEmpty = false) (hs : spareCopy cfg tp st dst now) :
    let out := stepHost cfg tp cfg.sender st ⟨now, .handed frames rep⟩
    let free := repairSlots cfg tp now (assocGet out.1.log (.audioRetx,dst) [])
    ∃ f cap t i, (dst, AlgMsg.audio st.capCount f cap t false i,
        some (st.capCount / tp.fecK, st.capCount % tp.fecK)) ∈ out.2.sends ∧
      tp.arqReserve + tp.cacheCap ≤ free ∧ repairQuota tp free = tp.cacheCap := by
  dsimp only
  obtain ⟨left, right, he⟩ := List.append_of_mem hdst
  have hnd := remotes_nodup cfg
  rw [he, List.nodup_append] at hnd
  have hd : dst ∉ left := fun h => hnd.2.2 dst h dst (List.mem_cons_self ..) rfl
  obtain ⟨fresh, tail, happ, _, hc, sys, ⟨_,hsl⟩, hcases⟩ :=
    handedMkAud_split cfg tp st now frames rep dst
  obtain ⟨f,cap,t,i,rfl⟩ := hc hs
  refine ⟨f,cap,t,i,?_⟩
  have hf : ∀ a ∈ fresh, laneOfMsg a.2.1 (some a.2.2) = .audioFresh := by
    rcases hcases with rfl | ⟨_,par,_,hl,rfl⟩
    · exact fun a ha => (List.mem_singleton.mp ha).symm ▸ hsl
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hsl
      · obtain rfl := List.mem_singleton.mp h
        exact hl
  have hctrl : (stepHanded cfg tp cfg.sender st now frames rep).ctrl = [] := rfl
  have hlog : (stepHanded cfg tp cfg.sender st now frames rep).state.log = st.log := rfl
  unfold stepHost
  dsimp only
  rw [ite_eq_left rfl, hctrl, hlog, List.map_nil, List.append_nil,
    stepHanded_audio_eq cfg tp st now frames rep hne, he, List.flatMap_append,
    List.flatMap_cons, happ, List.append_assoc fresh, ← List.append_assoc,
    List.singleton_append, List.map_append, List.map_cons]
  refine gate_spare cfg tp st now dst _ _ _ _ rfl hs ?_ ?_
  case refine_2 =>
    intro x hx heq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd',had⟩ := List.mem_flatMap.mp ha
    have hd1 := handedMkAud_fst cfg tp st now frames rep d had
    have he' : d = dst := hd1.symm.trans (congrArg Prod.snd heq)
    exact (List.nodup_cons.mp hnd.2.1).1 (he' ▸ hd')
  intro x hx heq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨d,hd',had⟩ := List.mem_flatMap.mp h
    have hd1 := handedMkAud_fst cfg tp st now frames rep d had
    have he' : d = dst := hd1.symm.trans (congrArg Prod.snd heq)
    exact hd (he' ▸ hd')
  · have hl : laneOfMsg a.2.1 (some a.2.2) = .audioRetx := congrArg Prod.fst heq
    rw [hf a h] at hl
    cases hl

private theorem coded_handle_handedNext {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).handedNext = st.handedNext := by
  have hsend : ∀ (held : Finset ℕ) (xs : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t held xs).handedNext = s.handedNext := by
    intro held xs
    induction xs with
    | nil => intro s; rfl
    | cons x xs ih =>
        intro s
        simp only [CodedState.sendAll, List.foldl_cons]
        exact ih _
  unfold CodedState.handle; dsimp only
  exact hsend _ _ _

/-- **Main inductive `.audioFresh` log invariant (`freshAudioLogInv_run`):**
holds at EVERY step `n` of `unifiedTightSolution` on `UnifiedWorld`. -/
theorem freshAudioLogInv_run [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, FreshAudioLogInv dep lookahead c knobs p la n := by
  intro n
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  induction n with
  | zero =>
      have hst0 : tightHostStateAt dep lookahead c knobs w la dep.sender 0
          = AlgState.init knobs.latGrid := by
        simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]
        rfl
      refine ⟨by rw [hst0]; rfl, fun dst => ⟨[], by rw [hst0]; simp [AlgState.init, assocGet],
        List.nodup_nil, fun i hi1 _ => by simp at hi1⟩⟩
  | succ n ih =>
      obtain ⟨hcap_n, hlog_n⟩ := ih
      cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
      | none =>
          have hsame : σ.states w la (n + 1) = σ.states w la n := by
            change (σ.states w la n).step σ w la = _; unfold CodedState.step; rw [he]
          dsimp only [FreshAudioLogInv]
          have hst1 : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
              = tightHostStateAt dep lookahead c knobs w la dep.sender n := by
            unfold tightHostStateAt; rw [hsame]
          rw [hst1, hsame]; exact ⟨hcap_n, hlog_n⟩
      | some ev =>
          cases ev with
          | handed b =>
              have hb : b = (σ.states w la n).handedNext := by
                have hm := (earliest_spec _ _ _ he).1
                rcases (σ.states w la n).toState.mem_due hm with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h4⟩
                · injection h1
                · cases h2
                · cases h3
                · cases h4
              subst hb
              set st0 := tightHostStateAt dep lookahead c knobs w la dep.sender n
              set t_ev := w.source.handed (σ.states w la n).handedNext
              set now := (w.clock dep.sender).read t_ev
              set frames := (w.source.brings (σ.states w la n).handedNext).map
                fun m => (m, w.target m)
              set rep := w.source.reported (σ.states w la n).handedNext
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .handed frames rep
              have hnext_st : σ.states w la (n + 1)
                  = { (σ.states w la n).handle σ w la dep.sender t_ev obs with
                      handedNext := (σ.states w la n).handedNext + 1 } := by
                change (σ.states w la n).step σ w la = _
                unfold CodedState.step; rw [he]; rfl
              have hstep_st : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                  = (stepHost cfg tp dep.sender st0 ⟨now, .handed frames rep⟩).1 := by
                unfold tightHostStateAt; rw [hnext_st]
                have h1 := tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender
                  dep.sender t_ev obs (σ.states w la n) rfl
                simp only [↓reduceIte] at h1
                exact h1
              have hnext1 : (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext + 1 := by
                rw [hnext_st]
              have hcap1 : (stepHost cfg tp dep.sender st0 ⟨now, .handed frames rep⟩).1.capCount
                  = st0.capCount + 1 := rfl
              refine ⟨by rw [hstep_st, hcap1, hcap_n, hnext1], fun dst => ?_⟩
              rw [hstep_st]
              obtain ⟨ws, hlen, hnd, hprop⟩ := hlog_n dst
              set b0 := (σ.states w la n).handedNext
              have hst0_cap : st0.capCount = b0 := hcap_n
              unfold stepHost; dsimp only
              have hsend_eq : dep.sender = cfg.sender := rfl
              have hsh_log : (stepHanded cfg tp dep.sender st0 now frames rep).state.log = st0.log := rfl
              have hsh_ctrl : (stepHanded cfg tp dep.sender st0 now frames rep).ctrl = [] := rfl
              rw [hsh_log, hsh_ctrl, hsend_eq]
              simp only [↓reduceIte, List.map_nil, List.append_nil]
              by_cases hlost : frames.isEmpty = true
              · have haud_nil : (stepHanded cfg tp cfg.sender st0 now frames rep).audio = [] := by
                  unfold stepHanded; dsimp only; simp [hlost]
                rw [haud_nil]
                simp only [List.map_nil, gateOutbound, List.foldl_nil]
                refine ⟨ws, hlen, hnd, fun i hi1 hi2 => ?_⟩
                obtain ⟨a1, a2, a3, a4, a5⟩ := hprop i hi1 hi2
                exact ⟨a1, by change (ws[i]'hi1).1 < st0.capCount + 1; omega, a3, a4, a5⟩
              · have hkept0 : w.source.kept b0 = true := by
                  by_contra hk
                  have hkf : w.source.kept b0 = false := Bool.eq_false_iff.mpr hk
                  have hemp : frames.isEmpty = true := by
                    dsimp only [frames]
                    rw [show (σ.states w la n).handedNext = b0 from rfl, CaptureDevice.brings, hkf]
                    rfl
                  exact hlost hemp
                have hbr_ne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
                by_cases hdst_mem : dst ∈ cfg.remotes
                · obtain ⟨preR, postR, hsplitR⟩ := List.append_of_mem hdst_mem
                  have hndR := remotes_nodup cfg
                  rw [hsplitR, List.nodup_append] at hndR
                  have hdst_pre : dst ∉ preR := fun h => hndR.2.2 dst h dst (List.mem_cons_self ..) rfl
                  have hdst_post : dst ∉ postR := (List.nodup_cons.mp hndR.2.1).1
                  let mkAud := handedMkAud cfg tp st0 now frames rep
                  have haud_eq : (stepHanded cfg tp cfg.sender st0 now frames rep).audio
                      = cfg.remotes.flatMap mkAud :=
                    stepHanded_audio_eq cfg tp st0 now frames rep hbr_ne
                  have hmk_fst : ∀ d x, x ∈ mkAud d → x.1 = d := fun d _ hx =>
                    handedMkAud_fst cfg tp st0 now frames rep d hx
                  have hsplit_map : ((stepHanded cfg tp cfg.sender st0 now frames rep).audio.map
                        fun a => (a.1, a.2.1, some a.2.2))
                      = ((preR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2))
                        ++ ((mkAud dst).map fun a => (a.1, a.2.1, some a.2.2))
                        ++ ((postR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2)) := by
                    rw [haud_eq, hsplitR, List.flatMap_append, List.flatMap_cons,
                      List.map_append, List.map_append, List.append_assoc]
                  have hpost_none : ∀ x ∈ (postR.flatMap mkAud).map (fun a => (a.1, a.2.1, some a.2.2)),
                      (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioFresh, dst) := fun x hx heq => by
                    rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
                    rw [List.mem_flatMap] at ha; obtain ⟨d, hd, had⟩ := ha
                    have h1 : a.1 = d := hmk_fst d a had
                    have h2 : a.1 = dst := congrArg Prod.snd heq
                    exact hdst_post ((h1.symm.trans h2) ▸ hd)
                  have hpre_none : ∀ x ∈ (preR.flatMap mkAud).map (fun a => (a.1, a.2.1, some a.2.2)),
                      (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioFresh, dst) := fun x hx heq => by
                    rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
                    rw [List.mem_flatMap] at ha; obtain ⟨d, hd, had⟩ := ha
                    have h1 : a.1 = d := hmk_fst d a had
                    have h2 : a.1 = dst := congrArg Prod.snd heq
                    exact hdst_pre ((h1.symm.trans h2) ▸ hd)
                  set accPre := ((preR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                    (freshGateStep tp cfg.capBlock now) (st0.log, [])
                  have hgate_log_eq : assocGet (gateOutbound tp cfg.capBlock now st0.log
                        ((stepHanded cfg tp cfg.sender st0 now frames rep).audio.map
                          fun a => (a.1, a.2.1, some a.2.2))).1 (.audioFresh, dst) []
                      = assocGet (((mkAud dst).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                          (freshGateStep tp cfg.capBlock now) accPre).1 (.audioFresh, dst) [] := by
                    have h1 : (gateOutbound tp cfg.capBlock now st0.log
                          ((stepHanded cfg tp cfg.sender st0 now frames rep).audio.map
                            fun a => (a.1, a.2.1, some a.2.2))).1
                        = (((postR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                            (freshGateStep tp cfg.capBlock now)
                            (((mkAud dst).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                              (freshGateStep tp cfg.capBlock now) accPre)).1 := by
                      rw [hsplit_map]; unfold gateOutbound; dsimp only
                      rw [List.foldl_append, List.foldl_append]; rfl
                    rw [h1]
                    exact freshGateStep_foldl_log_eq_of_none tp cfg.capBlock now .audioFresh dst _ _
                      hpost_none
                  simp only [hgate_log_eq]
                  have hlogPre : assocGet accPre.1 (.audioFresh, dst) []
                      = assocGet st0.log (.audioFresh, dst) [] :=
                    freshGateStep_foldl_log_eq_of_none tp cfg.capBlock now .audioFresh dst _ _ hpre_none
                  have hstep_snd_indep : ∀ (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
                      (l0 : List ((AlgLane × H) × List (ℝ × ℕ))) (s1 s2 : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
                      (xs.foldl (freshGateStep tp cfg.capBlock now) (l0, s1)).1
                        = (xs.foldl (freshGateStep tp cfg.capBlock now) (l0, s2)).1 := by
                    intro xs
                    induction xs with
                    | nil => intro _ _ _; rfl
                    | cons x xs ih =>
                        intro l0 s1 s2
                        dsimp only [List.foldl_cons, freshGateStep]
                        split_ifs <;> exact ih _ _ _
                  have hnot_b0_f : (b0, false) ∉ ws := fun hm => by
                    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
                    have hi' : i < (assocGet st0.log (.audioFresh, dst) []).length := by omega
                    have hlt := (hprop i hi hi').2.1
                    rw [hget] at hlt; omega
                  have hnot_b0_t : (b0, true) ∉ ws := fun hm => by
                    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
                    have hi' : i < (assocGet st0.log (.audioFresh, dst) []).length := by omega
                    have hlt := (hprop i hi hi').2.1
                    rw [hget] at hlt; omega
                  obtain ⟨fresh, tail, happ, htail, _, sys, ⟨hsys1, hsysln⟩, hmk_c⟩ :=
                    handedMkAud_split cfg tp st0 now frames rep dst
                  change mkAud dst = fresh ++ tail at happ
                  rw [hst0_cap] at hmk_c
                  have htrim : assocGet (((mkAud dst).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                        (freshGateStep tp cfg.capBlock now) accPre).1 (.audioFresh, dst) []
                      = assocGet ((fresh.map fun a => (a.1, a.2.1, some a.2.2)).foldl
                        (freshGateStep tp cfg.capBlock now) accPre).1 (.audioFresh, dst) [] := by
                    rw [happ, List.map_append, List.foldl_append]
                    apply freshGateStep_foldl_log_eq_of_none
                    intro x hx he
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                    have hh : laneOfMsg a.2.1 (some a.2.2) = .audioFresh := congrArg Prod.fst he
                    rw [htail a ha] at hh
                    cases hh
                  have hsys_res := freshGateStep_preserve_freshInv dep lookahead c knobs p dst now
                    (b0 + 1) accPre.1 (sys.1, sys.2.1, some sys.2.2) ws (hlogPre.symm ▸ hlen) hnd
                    (fun i hi1 hi2 => by
                      have hi2' : i < (assocGet st0.log (.audioFresh, dst) []).length := hlogPre ▸ hi2
                      obtain ⟨a1, a2, a3, a4, a5⟩ := hprop i hi1 hi2'
                      simp only [hlogPre]
                      exact ⟨a1, by omega, a3, a4, a5⟩)
                    b0 false
                    (fun _ => ⟨rfl, by omega, hnot_b0_f, hkept0, rfl, fun h => by cases h⟩)
                  rcases hmk_c with hsingle | ⟨hvs, par, hpar1, hparln, hpair⟩
                  · have hlog_s : assocGet (((mkAud dst).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                        (freshGateStep tp cfg.capBlock now) accPre).1 (.audioFresh, dst) []
                      = assocGet (freshGateStep tp cfg.capBlock now (accPre.1, [])
                          (sys.1, sys.2.1, some sys.2.2)).1 (.audioFresh, dst) [] := by
                      rw [htrim, hsingle]
                      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
                      exact congrArg (fun l => assocGet l (AlgLane.audioFresh, dst) [])
                        (by simpa using hstep_snd_indep [(sys.1, sys.2.1, some sys.2.2)] accPre.1 accPre.2 [])
                    obtain ⟨ws1, h1, h2, _, h4⟩ := hsys_res
                    refine ⟨ws1, hlog_s.symm ▸ h1, h2, fun i hi1 hi2 => ?_⟩
                    have hi2' : i < (assocGet (freshGateStep tp cfg.capBlock now (accPre.1, [])
                        (sys.1, sys.2.1, some sys.2.2)).1 (.audioFresh, dst) []).length :=
                      hlog_s ▸ hi2
                    simp only [hlog_s]
                    obtain ⟨a1, a2, a3, a4, a5⟩ := h4 i hi1 hi2'
                    exact ⟨a1, by change (ws1[i]'hi1).1 < st0.capCount + 1; omega, a3, a4, a5⟩
                  · obtain ⟨ws1, h1, h2, hmem1, h4⟩ := hsys_res
                    have hnot_t_ws1 : (b0, true) ∉ ws1 := fun hm => by
                      rcases hmem1 (b0, true) hm with hin | hEq
                      · exact hnot_b0_t hin
                      · cases hEq
                    have hlog_mid_eq : (freshGateStep tp cfg.capBlock now accPre (sys.1, sys.2.1, some sys.2.2)).1
                        = (freshGateStep tp cfg.capBlock now (accPre.1, []) (sys.1, sys.2.1, some sys.2.2)).1 := by
                      simpa using hstep_snd_indep [(sys.1, sys.2.1, some sys.2.2)] accPre.1 accPre.2 []
                    set accMid := freshGateStep tp cfg.capBlock now accPre (sys.1, sys.2.1, some sys.2.2)
                    have hpar_res := freshGateStep_preserve_freshInv dep lookahead c knobs p dst now
                      (b0 + 1) accMid.1 (par.1, par.2.1, some par.2.2) ws1
                      (hlog_mid_eq.symm ▸ h1) h2
                      (fun i hi1 hi2 => by
                        have hi2' : i < (assocGet (freshGateStep tp cfg.capBlock now (accPre.1, [])
                            (sys.1, sys.2.1, some sys.2.2)).1 (.audioFresh, dst) []).length :=
                          hlog_mid_eq ▸ hi2
                        simpa only [hlog_mid_eq] using h4 i hi1 hi2')
                      b0 true
                      (fun _ => ⟨rfl, by omega, hnot_t_ws1, hkept0, rfl, fun _ => hvs⟩)
                    obtain ⟨ws2, g1, g2, _, g4⟩ := hpar_res
                    have hlog_p : assocGet (((mkAud dst).map fun a => (a.1, a.2.1, some a.2.2)).foldl
                        (freshGateStep tp cfg.capBlock now) accPre).1 (.audioFresh, dst) []
                      = assocGet (freshGateStep tp cfg.capBlock now (accMid.1, [])
                          (par.1, par.2.1, some par.2.2)).1 (.audioFresh, dst) [] := by
                      rw [htrim, hpair]
                      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
                      exact congrArg (fun l => assocGet l (AlgLane.audioFresh, dst) [])
                        (by simpa using hstep_snd_indep [(par.1, par.2.1, some par.2.2)] accMid.1 accMid.2 [])
                    refine ⟨ws2, hlog_p.symm ▸ g1, g2, fun i hi1 hi2 => ?_⟩
                    have hi2' : i < (assocGet (freshGateStep tp cfg.capBlock now (accMid.1, [])
                        (par.1, par.2.1, some par.2.2)).1 (.audioFresh, dst) []).length :=
                      hlog_p ▸ hi2
                    simp only [hlog_p]
                    obtain ⟨a1, a2, a3, a4, a5⟩ := g4 i hi1 hi2'
                    exact ⟨a1, by change (ws2[i]'hi1).1 < st0.capCount + 1; omega, a3, a4, a5⟩
                · have hnone : ∀ x ∈ ((stepHanded cfg tp cfg.sender st0 now frames rep).audio.map
                      fun a => (a.1, a.2.1, some a.2.2)),
                      (laneOfMsg x.2.1 x.2.2, x.1) ≠ (.audioFresh, dst) := fun x hx heq => by
                    rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
                    rw [stepHanded_audio_eq cfg tp st0 now frames rep hbr_ne, List.mem_flatMap] at ha
                    obtain ⟨d, hd, had⟩ := ha
                    have ha1 : a.1 = d := handedMkAud_fst cfg tp st0 now frames rep d had
                    have ha2 : a.1 = dst := congrArg Prod.snd heq
                    exact hdst_mem ((ha1.symm.trans ha2) ▸ hd)
                  have hlog_same := gateOutbound_log_eq_of_none tp cfg.capBlock now st0.log _
                    .audioFresh dst hnone
                  refine ⟨ws, hlog_same.symm ▸ hlen, hnd, fun i hi1 hi2 => ?_⟩
                  have hi2' : i < (assocGet st0.log (.audioFresh, dst) []).length := hlog_same ▸ hi2
                  simp only [hlog_same]
                  obtain ⟨a1, a2, a3, a4, a5⟩ := hprop i hi1 hi2'
                  exact ⟨a1, by change (ws[i]'hi1).1 < st0.capCount + 1; omega, a3, a4, a5⟩
          | asked r b =>
              set t_ev := (w.speaker r).asked b
              set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
              have hnext_st : σ.states w la (n + 1)
                  = { (σ.states w la n).handle σ w la (w.host r) t_ev obs with
                      askedNext := Function.update (σ.states w la n).askedNext r (b + 1) } := by
                change (σ.states w la n).step σ w la = _; unfold CodedState.step; rw [he]
              have hhn : (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext := by
                rw [hnext_st]; exact coded_handle_handedNext (la := la) ..
              have hst1 := tightHostStateAt_handle_eq dep lookahead c knobs w la n (w.host r)
                dep.sender t_ev obs (σ.states w la n) rfl
              have hst1' : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                  = if dep.sender = w.host r then
                      (stepHost cfg tp (w.host r)
                        (tightHostStateAt dep lookahead c knobs w la (w.host r) n)
                        ⟨(w.clock (w.host r)).read t_ev, toAlgObs obs⟩).1
                    else tightHostStateAt dep lookahead c knobs w la dep.sender n := by
                unfold tightHostStateAt; rw [hnext_st]; exact hst1
              dsimp only [FreshAudioLogInv]
              rw [hst1', hhn]
              by_cases hs : dep.sender = w.host r
              · simp only [hs, ↓reduceIte]
                have hnh := fun dst => stepHost_nonHanded_freshAudio cfg tp
                  (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                  ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩ (fun _ _ h => by cases h) dst
                have hst_eq : (stepHost cfg tp (w.host r)
                      (tightHostStateAt dep lookahead c knobs w la (w.host r) n)
                      ⟨(w.clock (w.host r)).read t_ev, toAlgObs obs⟩).1
                    = (stepHost cfg tp dep.sender
                      (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                      ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1 := by rw [← hs]
                refine ⟨by rw [hst_eq]; exact (hnh dep.sender).1.trans hcap_n, fun dst => ?_⟩
                obtain ⟨ws, hlen, hnd, hprop⟩ := hlog_n dst
                have hlog_eq : assocGet (stepHost cfg tp (w.host r)
                      (tightHostStateAt dep lookahead c knobs w la (w.host r) n)
                      ⟨(w.clock (w.host r)).read t_ev, toAlgObs obs⟩).1.log (.audioFresh, dst) []
                    = assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                      (.audioFresh, dst) [] := by rw [hst_eq]; exact (hnh dst).2
                have hcap_eq' : (stepHost cfg tp (w.host r)
                      (tightHostStateAt dep lookahead c knobs w la (w.host r) n)
                      ⟨(w.clock (w.host r)).read t_ev, toAlgObs obs⟩).1.capCount
                    = (tightHostStateAt dep lookahead c knobs w la dep.sender n).capCount := by
                  rw [hst_eq]; exact (hnh dst).1
                refine ⟨ws, hlog_eq.symm ▸ hlen, hnd, fun i hi1 hi2 => ?_⟩
                have hi2' : i < (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                    (.audioFresh, dst) []).length := by rw [← hlog_eq]; exact hi2
                obtain ⟨a1, a2, a3, a4, a5⟩ := hprop i hi1 hi2'
                have hget : (assocGet (stepHost cfg tp (w.host r)
                      (tightHostStateAt dep lookahead c knobs w la (w.host r) n)
                      ⟨(w.clock (w.host r)).read t_ev, toAlgObs obs⟩).1.log (.audioFresh, dst) [])[i]'hi2
                    = (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                      (.audioFresh, dst) [])[i]'hi2' := by simp only [hlog_eq]
                exact ⟨hget ▸ a1, by rw [hcap_eq']; exact a2, a3, by rw [hget, ← hs]; exact a4, a5⟩
              · simp only [hs, ↓reduceIte]; exact ⟨hcap_n, hlog_n⟩
          | arrival idx =>
              cases hm : (σ.states w la n).inFlight[idx]? with
              | none =>
                  have hsame : σ.states w la (n + 1) = σ.states w la n := by
                    change (σ.states w la n).step σ w la = _
                    unfold CodedState.step; rw [he]; simp [hm]
                  dsimp only [FreshAudioLogInv]
                  have hst1 : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la dep.sender n := by
                    unfold tightHostStateAt; rw [hsame]
                  rw [hst1, hsame]; exact ⟨hcap_n, hlog_n⟩
              | some m =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { σ.states w la n with inFlight := (σ.states w la n).inFlight.eraseIdx idx }
                  set h := m.destination
                  set t_ev := m.arrival
                  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
                    .received m.origin m.contents ((σ.states w la n).brought m)
                      ((w.clock h).read m.reached)
                  have hnext_st : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
                    change (σ.states w la n).step σ w la = _
                    unfold CodedState.step; rw [he]; dsimp only; rw [hm]
                  have hhn : (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext := by
                    rw [hnext_st]; exact coded_handle_handedNext ..
                  have hst1' : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                      = if dep.sender = h then
                          (stepHost cfg tp h
                            (tightHostStateAt dep lookahead c knobs w la h n)
                            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
                        else tightHostStateAt dep lookahead c knobs w la dep.sender n := by
                    unfold tightHostStateAt; rw [hnext_st]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h
                      dep.sender t_ev obs st0 rfl
                  dsimp only [FreshAudioLogInv]
                  rw [hst1', hhn]
                  by_cases hs : dep.sender = h
                  · simp only [hs, ↓reduceIte]
                    have hnh := fun dst => stepHost_nonHanded_freshAudio cfg tp
                      (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                      ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩ (fun _ _ h => by cases h) dst
                    have hst_eq : (stepHost cfg tp h
                          (tightHostStateAt dep lookahead c knobs w la h n)
                          ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
                        = (stepHost cfg tp dep.sender
                          (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                          ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1 := by rw [← hs]
                    refine ⟨by rw [hst_eq]; exact (hnh dep.sender).1.trans hcap_n, fun dst => ?_⟩
                    obtain ⟨ws, hlen, hnd, hprop⟩ := hlog_n dst
                    have hlog_eq : assocGet (stepHost cfg tp h
                          (tightHostStateAt dep lookahead c knobs w la h n)
                          ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.log (.audioFresh, dst) []
                        = assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                          (.audioFresh, dst) [] := by rw [hst_eq]; exact (hnh dst).2
                    have hcap_eq' : (stepHost cfg tp h
                          (tightHostStateAt dep lookahead c knobs w la h n)
                          ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.capCount
                        = (tightHostStateAt dep lookahead c knobs w la dep.sender n).capCount := by
                      rw [hst_eq]; exact (hnh dst).1
                    refine ⟨ws, hlog_eq.symm ▸ hlen, hnd, fun i hi1 hi2 => ?_⟩
                    have hi2' : i < (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                        (.audioFresh, dst) []).length := by rw [← hlog_eq]; exact hi2
                    obtain ⟨a1, a2, a3, a4, a5⟩ := hprop i hi1 hi2'
                    have hget : (assocGet (stepHost cfg tp h
                          (tightHostStateAt dep lookahead c knobs w la h n)
                          ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1.log (.audioFresh, dst) [])[i]'hi2
                        = (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                          (.audioFresh, dst) [])[i]'hi2' := by simp only [hlog_eq]
                    exact ⟨hget ▸ a1, by rw [hcap_eq']; exact a2, a3, by rw [hget, ← hs]; exact a4, a5⟩
                  · simp only [hs, ↓reduceIte]; exact ⟨hcap_n, hlog_n⟩
          | timer idx =>
              cases hm : (σ.states w la n).timers[idx]? with
              | none =>
                  have hsame : σ.states w la (n + 1) = σ.states w la n := by
                    change (σ.states w la n).step σ w la = _
                    unfold CodedState.step; rw [he]; simp [hm]
                  dsimp only [FreshAudioLogInv]
                  have hst1 : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                      = tightHostStateAt dep lookahead c knobs w la dep.sender n := by
                    unfold tightHostStateAt; rw [hsame]
                  rw [hst1, hsame]; exact ⟨hcap_n, hlog_n⟩
              | some tm =>
                  set st0 : CodedState H R (AlgMsg H R ℝ) :=
                    { σ.states w la n with timers := (σ.states w la n).timers.eraseIdx idx }
                  have hnext_st : σ.states w la (n + 1) = st0.handle σ w la tm.host tm.time .timer := by
                    change (σ.states w la n).step σ w la = _
                    unfold CodedState.step; rw [he]; dsimp only; rw [hm]
                  have hhn : (σ.states w la (n + 1)).handedNext = (σ.states w la n).handedNext := by
                    rw [hnext_st]; exact coded_handle_handedNext ..
                  have hst1' : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
                      = if dep.sender = tm.host then
                          (stepHost cfg tp tm.host
                            (tightHostStateAt dep lookahead c knobs w la tm.host n)
                            ⟨(w.clock tm.host).read tm.time, .timer⟩).1
                        else tightHostStateAt dep lookahead c knobs w la dep.sender n := by
                    unfold tightHostStateAt; rw [hnext_st]
                    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n tm.host
                      dep.sender tm.time .timer st0 rfl
                  dsimp only [FreshAudioLogInv]
                  rw [hst1', hhn]
                  by_cases hs : dep.sender = tm.host
                  · simp only [hs, ↓reduceIte]
                    have hnh := fun dst => stepHost_nonHanded_freshAudio cfg tp
                      (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                      ⟨(w.clock dep.sender).read tm.time, .timer⟩ (fun _ _ h => by cases h) dst
                    have hst_eq : (stepHost cfg tp tm.host
                          (tightHostStateAt dep lookahead c knobs w la tm.host n)
                          ⟨(w.clock tm.host).read tm.time, .timer⟩).1
                        = (stepHost cfg tp dep.sender
                          (tightHostStateAt dep lookahead c knobs w la dep.sender n)
                          ⟨(w.clock dep.sender).read tm.time, .timer⟩).1 := by rw [← hs]
                    refine ⟨by rw [hst_eq]; exact (hnh dep.sender).1.trans hcap_n, fun dst => ?_⟩
                    obtain ⟨ws, hlen, hnd, hprop⟩ := hlog_n dst
                    have hlog_eq : assocGet (stepHost cfg tp tm.host
                          (tightHostStateAt dep lookahead c knobs w la tm.host n)
                          ⟨(w.clock tm.host).read tm.time, .timer⟩).1.log (.audioFresh, dst) []
                        = assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                          (.audioFresh, dst) [] := by rw [hst_eq]; exact (hnh dst).2
                    have hcap_eq' : (stepHost cfg tp tm.host
                          (tightHostStateAt dep lookahead c knobs w la tm.host n)
                          ⟨(w.clock tm.host).read tm.time, .timer⟩).1.capCount
                        = (tightHostStateAt dep lookahead c knobs w la dep.sender n).capCount := by
                      rw [hst_eq]; exact (hnh dst).1
                    refine ⟨ws, hlog_eq.symm ▸ hlen, hnd, fun i hi1 hi2 => ?_⟩
                    have hi2' : i < (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                        (.audioFresh, dst) []).length := by rw [← hlog_eq]; exact hi2
                    obtain ⟨a1, a2, a3, a4, a5⟩ := hprop i hi1 hi2'
                    have hget : (assocGet (stepHost cfg tp tm.host
                          (tightHostStateAt dep lookahead c knobs w la tm.host n)
                          ⟨(w.clock tm.host).read tm.time, .timer⟩).1.log (.audioFresh, dst) [])[i]'hi2
                        = (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).log
                          (.audioFresh, dst) [])[i]'hi2' := by simp only [hlog_eq]
                    exact ⟨hget ▸ a1, by rw [hcap_eq']; exact a2, a3, by rw [hget, ← hs]; exact a4, a5⟩
                  · simp only [hs, ↓reduceIte]; exact ⟨hcap_n, hlog_n⟩

/-- Cardinality bound on the `.audioFresh` recent log at handover step `n` (`handedNext = b`)
when `w.source.kept b = true`: using `freshAudioLogInv_run`, `kept_handed_index_gap_le`, and
`card_Ico_mod_eq_le`, the number of entries in `(now - physRateBoundK, now]` is at most
`(B - 1) + tp.fecParities * ((B - 1) / tp.fecK + 1)`. -/
theorem freshAudio_recent_length_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n b : ℕ}
    (hnext : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext = b)
    (dst : H) :
    let w := unifiedWorld dep p
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let st := tightHostStateAt dep lookahead c knobs w la dep.sender n
    let now := (w.clock dep.sender).read (w.source.handed b)
    let B := tightMaxKeptPerPhysSec dep
    ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length
      ≤ (B - 1) + tp.fecParities * ((B - 1) / tp.fecK + 1) := by
  intro w tp st now B
  obtain ⟨hcap_eq, hlog_all⟩ := freshAudioLogInv_run dep lookahead c knobs p la n
  obtain ⟨ws, hlen, hnd, hprop⟩ := hlog_all dst
  set old := assocGet st.log (.audioFresh, dst) []
  set rec := old.filter fun y => AlgScalar.lt (sSub now physRateBoundK) y.1
  -- Build the corresponding witness sublist for `rec`
  let filt := (ws.zip old).filter fun z => AlgScalar.lt (sSub now physRateBoundK) z.2.1
  have hfilt_snd : filt.map Prod.snd = rec := by
    have hmap_f : ∀ (xs : List (ℕ × Bool)) (bs : List (ℝ × ℕ)),
        xs.length = bs.length →
        ((xs.zip bs).filter fun z => AlgScalar.lt (sSub now physRateBoundK) z.2.1).map Prod.snd
          = bs.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1 := by
      intro xs bs
      induction xs generalizing bs with
      | nil => intro h; cases bs <;> simp_all
      | cons a xs ih =>
          intro h; cases bs with
          | nil => simp at h
          | cons b0 bs =>
              simp only [List.length_cons, Nat.succ.injEq] at h
              simp only [List.zip_cons_cons, List.filter_cons]
              split_ifs
              · simp only [List.map_cons, ih bs h]
              · exact ih bs h
    exact hmap_f ws old hlen
  let wsRec := filt.map Prod.fst
  have hwsRec_len : wsRec.length = rec.length := by
    dsimp only [wsRec]; rw [List.length_map, ← hfilt_snd, List.length_map]
  have hwsRec_nd : wsRec.Nodup := by
    have hsub : wsRec.Sublist ws := by
      have h1 : (filt.map Prod.fst).Sublist ((ws.zip old).map Prod.fst) :=
        List.filter_sublist.map Prod.fst
      have h2 : (ws.zip old).map Prod.fst = ws := List.map_fst_zip (by omega)
      rwa [h2] at h1
    exact hsub.nodup hnd
  have hwsRec_mem : ∀ x ∈ wsRec,
      x.1 ∈ Finset.Ico (b + 1 - B) b ∧ (x.2 = true → ValidParitySlot tp x.1) := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [List.mem_filter] at hz
    have hz_zip : z ∈ ws.zip old := hz.1
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hz_zip
    have hi_old : i < old.length := by simp [hlen] at hi; exact hi
    have hi_ws : i < ws.length := by omega
    have hz_eq : z = (ws[i]'hi_ws, old[i]'hi_old) := by rw [← hget]; exact List.getElem_zip
    obtain ⟨_, hlt_cap, hkept_i, hread_i, hpar_i⟩ := hprop i hi_ws hi_old
    have hlt_b : z.1.1 < b := by rw [hz_eq]; dsimp only; omega
    have hgap : now - (w.clock dep.sender).read (w.source.handed z.1.1) < (physRateBoundK : ℝ) := by
      have hlt_y : now - (physRateBoundK : ℝ) < z.2.1 := of_decide_eq_true hz.2
      rw [hz_eq] at hlt_y ⊢; dsimp only at hlt_y ⊢; linarith
    have hidx_gap : b - z.1.1 < B := by
      have hki : w.source.kept z.1.1 = true := by rw [hz_eq]; exact hkept_i
      exact kept_handed_index_gap_le dep p hlt_b.le hki hgap
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, hlt_b⟩, fun ht => ?_⟩
    rw [hz_eq] at ht ⊢; exact hpar_i ht
  -- Split `wsRec.toFinset` into `false` (systematic) and `true` (parity)
  have hcard_eq : wsRec.toFinset.card = rec.length := by
    rw [List.toFinset_card_of_nodup hwsRec_nd, hwsRec_len]
  set S := wsRec.toFinset
  set S_sys := S.filter fun x => x.2 = false
  set S_par := S.filter fun x => x.2 = true
  have hS_split : S.card = S_sys.card + S_par.card := by
    have hu : S = S_sys ∪ S_par := by
      ext x; simp only [S_sys, S_par, Finset.mem_union, Finset.mem_filter]
      cases x.2 <;> simp
    have hd : Disjoint S_sys S_par := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hd, ← hu]
  have hsys_le : S_sys.card ≤ B - 1 := by
    have hmaps : ∀ x ∈ S_sys, x.1 ∈ Finset.Ico (b + 1 - B) b := fun x hx =>
      (hwsRec_mem x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)).1
    have hinj : Set.InjOn Prod.fst (S_sys : Set (ℕ × Bool)) := by
      intro x hx y hy hxy
      have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      exact Prod.ext hxy (hx2.trans hy2.symm)
    calc S_sys.card ≤ (Finset.Ico (b + 1 - B) b).card := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
      _ = b - (b + 1 - B) := Nat.card_Ico ..
      _ ≤ B - 1 := by unfold B tightMaxKeptPerPhysSec; omega
  have hfk_pos : 0 < tp.fecK := by unfold tp tightParamsOfDeployment deriveParams; dsimp only; omega
  have hpar_le : S_par.card ≤ tp.fecParities * ((B - 1) / tp.fecK + 1) := by
    let residues := Finset.range tp.fecParities
    let slots := fun j => (Finset.Ico (b + 1 - B) b).filter fun m => m % tp.fecK = j
    have hmaps : ∀ x ∈ S_par, x.1 ∈ residues.biUnion slots := by
      intro x hx
      obtain ⟨hxS, hxt⟩ := Finset.mem_filter.mp hx
      obtain ⟨hico, hvs⟩ := hwsRec_mem x (List.mem_toFinset.mp hxS)
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (hvs hxt),
        Finset.mem_filter.mpr ⟨hico, rfl⟩⟩
    have hinj : Set.InjOn Prod.fst (S_par : Set (ℕ × Bool)) := fun x hx y hy hxy =>
      Prod.ext hxy ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)
    have hspan : b - (b + 1 - B) ≤ B - 1 := by unfold B tightMaxKeptPerPhysSec; omega
    calc S_par.card ≤ (residues.biUnion slots).card :=
           Finset.card_le_card_of_injOn Prod.fst hmaps hinj
      _ ≤ residues.card * ((B - 1) / tp.fecK + 1) :=
        Finset.card_biUnion_le_card_mul residues slots _ fun j _ =>
          (card_Ico_mod_eq_le _ _ _ j hfk_pos).trans
            (Nat.add_le_add_right (Nat.div_le_div_right hspan) 1)
      _ = _ := by rw [Finset.card_range]
  omega

/-- **Deterministic zero-drop fresh systematic audio (`unifiedTightSolution_handed_audio_noDrop`):**
under the explicit symbolic capacity predicate `tightFreshAudioBudgetOk`, at ANY capture handover
step `n` (`handedNext = b`) with `w.source.kept b = true` and ANY remote host `dst ∈ cfg.remotes`,
the systematic `.audio` packet for block `b` is emitted by `stepHost` with ZERO rate-limiter drop!
-/
theorem unifiedTightSolution_handed_audio_noDrop [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n b : ℕ}
    (hbud : tightFreshAudioBudgetOk dep lookahead c knobs)
    (hnext : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext = b)
    (hkept : (unifiedWorld dep p).source.kept b = true)
    {dst : H} (hdst : dst ∈ (AlgConfig.ofDeployment dep).remotes) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let st := tightHostStateAt dep lookahead c knobs w la dep.sender n
    let now := (w.clock dep.sender).read (w.source.handed b)
    let frames := (w.source.brings b).map fun m => (m, w.target m)
    let rep := w.source.reported b
    ∃ capRead tgtLat info,
      (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
        some (b / tp.fecK, b % tp.fecK))
        ∈ (stepHost cfg tp dep.sender st ⟨now, .handed frames rep⟩).2.sends := by
  intro w cfg tp st now frames rep
  obtain ⟨hcap_eq, hlog_all⟩ := freshAudioLogInv_run dep lookahead c knobs p la n
  have hst_cap : st.capCount = b := hcap_eq.trans hnext
  have hrec_le := freshAudio_recent_length_le dep lookahead c knobs p la hnext dst
  obtain ⟨ws, hlen, _, hprop⟩ := hlog_all dst
  have hblk : ∀ y ∈ assocGet st.log (.audioFresh, dst) [], y.2 = cfg.capBlock := fun y hy => by
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hy
    have hlen' : ws.length = (assocGet st.log (.audioFresh, dst) []).length := hlen
    rw [← hget]; exact (hprop i (by omega) hi).1
  have hbr_ne : frames.isEmpty = false := by
    dsimp only [frames, CaptureDevice.brings]
    rw [hkept]; dsimp only [CaptureDevice.block]
    have hpos := dep.devBlockSize_pos none
    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none = dep.devBlockSize none := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    change ((List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map _).isEmpty = false
    rw [hsub]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  have hhead : (frames.head?.map Prod.fst).getD (b * cfg.capBlock) = b * cfg.capBlock := by
    rw [capBlock_eq dep]
    dsimp only [frames, CaptureDevice.brings]
    rw [hkept]; dsimp only [CaptureDevice.block]
    have hpos := dep.devBlockSize_pos none
    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none = dep.devBlockSize none := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    change (((List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map _).head?.map Prod.fst).getD
      (b * dep.devBlockSize none) = b * dep.devBlockSize none
    rw [hsub]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  obtain ⟨preR, postR, hsplitR⟩ := List.append_of_mem hdst
  have hndR := remotes_nodup cfg
  rw [hsplitR, List.nodup_append] at hndR
  have hdst_pre : dst ∉ preR := fun h => hndR.2.2 dst h dst (List.mem_cons_self ..) rfl
  let first := (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD st.lastTarget
  let safeRep0 := safeCapReport cfg tp.knobs now rep
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (st.capCount * cfg.capBlock))) cfg.rate)
  let orig1 := (updateDevOrigin tp.devWin cfg.blockDur st.capCount safeRep st.capRing).2
  let rawCapRead := sAdd orig1 (sDiv (AlgScalar.ofNat first) cfg.rate)
  let capRead := sMax (sSub now (sMul (AlgScalar.ofNat 2) cfg.capBufDur)) (sMin now rawCapRead)
  let updLv := if cfg.sender = cfg.sender &&
        handoverDecision cfg tp st tgtLat
      then updateSenderLevels cfg tp st st.edges tgtLat (st.curRoundStats :: st.roundHist)
      else (st.prevLevels, st.levels, st.switchFrame)
  let stTmp := { st with prevLevels := updLv.1, levels := updLv.2.1, switchFrame := updLv.2.2
                         lastTarget := tgtLat }
  let info := syncInfoFor tp stTmp dst now
  refine ⟨capRead, tgtLat, info, ?_⟩
  have hfirst_eq : first = b * cfg.capBlock := by
    dsimp only [first]; rw [hst_cap]; exact hhead
  unfold stepHost; dsimp only
  have hsend_eq : dep.sender = cfg.sender := rfl
  have hctrl : (stepHanded cfg tp dep.sender st now frames rep).ctrl = [] := rfl
  have hlog_eq : (stepHanded cfg tp dep.sender st now frames rep).state.log = st.log := rfl
  rw [hctrl, hlog_eq, hsend_eq]
  simp only [↓reduceIte, List.map_nil, List.append_nil]
  let mkAud := handedMkAud cfg tp st now frames rep
  have haud_eq : (stepHanded cfg tp cfg.sender st now frames rep).audio
      = cfg.remotes.flatMap mkAud :=
    stepHanded_audio_eq cfg tp st now frames rep hbr_ne
  rw [haud_eq, hsplitR, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append]
  have hmk_dst : ∃ parRest,
      (mkAud dst).map (fun a => (a.1, a.2.1, some a.2.2))
        = (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
            some (b / tp.fecK, b % tp.fecK)) :: parRest := by
    dsimp only [mkAud]; unfold handedMkAud; dsimp only
    rw [List.map_cons]
    refine ⟨_, congrArg₂ List.cons ?_ rfl⟩
    exact Prod.ext rfl (Prod.ext
      (congrArg₂ (fun x y => AlgMsg.audio x y capRead tgtLat true info) hst_cap hfirst_eq)
      (by rw [hst_cap]))
  obtain ⟨parRest, hparRest⟩ := hmk_dst
  rw [hparRest, List.cons_append]
  have hrec_le' : ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).length
      ≤ (tightMaxKeptPerPhysSec dep - 1)
        + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) := hrec_le
  have hbud1 : (tightMaxKeptPerPhysSec dep - 1)
      + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) + 2
      ≤ tp.freshMsgs := hbud.1
  have hbud2 : ((tightMaxKeptPerPhysSec dep - 1)
      + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) + 2)
      * cfg.capBlock ≤ tp.freshFrames := hbud.2
  have hmCap : ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1 ≤ tp.freshMsgs := by omega
  have hfCap : (((assocGet st.log (.audioFresh, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1) * cfg.capBlock ≤ tp.freshFrames := by
    have hle1 : ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
        ≤ (tightMaxKeptPerPhysSec dep - 1)
          + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) + 2 := by omega
    exact (Nat.mul_le_mul_right cfg.capBlock hle1).trans hbud2
  refine gateOutbound_admits_split_audio tp cfg.capBlock now st.log
    ((preR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2))
    (parRest ++ (postR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2))
    rfl (fun x hx heq => ?_) hblk hmCap hfCap
  rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
  rw [List.mem_flatMap] at ha; obtain ⟨d, hd, had⟩ := ha
  have ha1 : a.1 = d := handedMkAud_fst cfg tp st now frames rep d had
  have ha2 : a.1 = dst := congrArg Prod.snd heq
  exact hdst_pre ((ha1.symm.trans ha2) ▸ hd)

/-- A scheduled parity follows the original in the gated batch, with no
earlier packet for this destination. This fixes both channel ordinals. -/
theorem unifiedTightSolution_handed_parity_pair [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n b j : ℕ}
    (hbud : tightFreshAudioBudgetOk dep lookahead c knobs)
    (hnext : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext = b)
    (hkept : (unifiedWorld dep p).source.kept b = true)
    {dst : H} (hdst : dst ∈ (AlgConfig.ofDeployment dep).remotes)
    (hslot : pacedParitySlot (tightParamsOfDeployment dep lookahead c knobs).fecK
      (min (tightParamsOfDeployment dep lookahead c knobs).fecParities
        (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).fecPar dst 0))
      b = some j)
    (hcache : ((List.range (tightParamsOfDeployment dep lookahead c knobs).fecK).all fun m =>
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).cache.any fun e =>
        e.1 == (b / (tightParamsOfDeployment dep lookahead c knobs).fecK - 1)
          * (tightParamsOfDeployment dep lookahead c knobs).fecK + m) = true) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let st := tightHostStateAt dep lookahead c knobs w la dep.sender n
    let now := (w.clock dep.sender).read (w.source.handed b)
    let frames := (w.source.brings b).map fun m => (m, w.target m)
    let rep := w.source.reported b
    ∃ capRead tgtLat info, ∃ pre post : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)),
      (∀ x ∈ pre, x.1 ≠ dst) ∧
      (stepHost cfg tp dep.sender st ⟨now, .handed frames rep⟩).2.sends = pre ++
        (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
          some (b / tp.fecK, b % tp.fecK)) ::
        (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
          some (b / tp.fecK - 1, tp.fecK + j)) :: post := by
  intro w cfg tp st now frames rep
  obtain ⟨hcap_eq, hlog_all⟩ := freshAudioLogInv_run dep lookahead c knobs p la n
  have hst_cap : st.capCount = b := hcap_eq.trans hnext
  have hrec_le := freshAudio_recent_length_le dep lookahead c knobs p la hnext dst
  obtain ⟨ws, hlen, _, hprop⟩ := hlog_all dst
  have hblk : ∀ y ∈ assocGet st.log (.audioFresh, dst) [], y.2 = cfg.capBlock := fun y hy => by
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hy
    have hlen' : ws.length = (assocGet st.log (.audioFresh, dst) []).length := hlen
    rw [← hget]; exact (hprop i (by omega) hi).1
  have hbr_ne : frames.isEmpty = false := by
    dsimp only [frames, CaptureDevice.brings]
    rw [hkept]; dsimp only [CaptureDevice.block]
    have hpos := dep.devBlockSize_pos none
    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none = dep.devBlockSize none := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    change ((List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map _).isEmpty = false
    rw [hsub]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  have hhead : (frames.head?.map Prod.fst).getD (b * cfg.capBlock) = b * cfg.capBlock := by
    rw [capBlock_eq dep]
    dsimp only [frames, CaptureDevice.brings]
    rw [hkept]; dsimp only [CaptureDevice.block]
    have hpos := dep.devBlockSize_pos none
    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none = dep.devBlockSize none := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    change (((List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map _).head?.map Prod.fst).getD
      (b * dep.devBlockSize none) = b * dep.devBlockSize none
    rw [hsub]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  obtain ⟨preR, postR, hsplitR⟩ := List.append_of_mem hdst
  have hndR := remotes_nodup cfg
  rw [hsplitR, List.nodup_append] at hndR
  have hdst_pre : dst ∉ preR := fun h => hndR.2.2 dst h dst (List.mem_cons_self ..) rfl
  let first := (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock)
  let tgtLat := (frames.head?.map Prod.snd).getD st.lastTarget
  let safeRep0 := safeCapReport cfg tp.knobs now rep
  let safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (st.capCount * cfg.capBlock))) cfg.rate)
  let orig1 := (updateDevOrigin tp.devWin cfg.blockDur st.capCount safeRep st.capRing).2
  let rawCapRead := sAdd orig1 (sDiv (AlgScalar.ofNat first) cfg.rate)
  let capRead := sMax (sSub now (sMul (AlgScalar.ofNat 2) cfg.capBufDur)) (sMin now rawCapRead)
  let updLv := if cfg.sender = cfg.sender &&
        handoverDecision cfg tp st tgtLat
      then updateSenderLevels cfg tp st st.edges tgtLat (st.curRoundStats :: st.roundHist)
      else (st.prevLevels, st.levels, st.switchFrame)
  let stTmp := { st with prevLevels := updLv.1, levels := updLv.2.1, switchFrame := updLv.2.2
                         lastTarget := tgtLat }
  let info := syncInfoFor tp stTmp dst now
  refine ⟨capRead, tgtLat, info, ?_⟩
  have hfirst_eq : first = b * cfg.capBlock := by
    dsimp only [first]; rw [hst_cap]; exact hhead
  unfold stepHost; dsimp only
  have hsend_eq : dep.sender = cfg.sender := rfl
  have hctrl : (stepHanded cfg tp dep.sender st now frames rep).ctrl = [] := rfl
  have hlog_eq : (stepHanded cfg tp dep.sender st now frames rep).state.log = st.log := rfl
  rw [hctrl, hlog_eq, hsend_eq]
  simp only [↓reduceIte, List.map_nil, List.append_nil]
  let mkAud := handedMkAud cfg tp st now frames rep
  have haud_eq : (stepHanded cfg tp cfg.sender st now frames rep).audio
      = cfg.remotes.flatMap mkAud :=
    stepHanded_audio_eq cfg tp st now frames rep hbr_ne
  rw [haud_eq, hsplitR, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append]
  have hcache' : ((List.range tp.fecK).all fun m =>
      st.cache.any fun e => e.1 == (b / tp.fecK - 1) * tp.fecK + m) = true := hcache
  have hmk_dst : ∃ tail, (mkAud dst).map (fun a => (a.1, a.2.1, some a.2.2))
      = (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
            some (b / tp.fecK, b % tp.fecK)) ::
         (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
            some (b / tp.fecK - 1, tp.fecK + j)) :: tail := by
    have hslot' : pacedParitySlot tp.fecK
        (min tp.fecParities (assocGet st.fecPar dst 0)) st.capCount = some j := by
      rw [hst_cap]; exact hslot
    have hcache'' : ((List.range tp.fecK).all fun m =>
        st.cache.any fun e => e.1 == (st.capCount / tp.fecK - 1) * tp.fecK + m) = true := by
      rw [hst_cap]; exact hcache'
    dsimp only [mkAud]; unfold handedMkAud; dsimp only
    rw [hslot']; dsimp only
    rw [ite_eq_left_iff.mpr fun h => absurd hcache'' h]
    rw [List.cons_append, List.nil_append, List.map_cons, List.map_cons]
    refine ⟨_, congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)⟩
    · exact Prod.ext rfl (Prod.ext
        (congrArg₂ (fun x y => AlgMsg.audio x y capRead tgtLat true info) hst_cap hfirst_eq)
        (by rw [hst_cap]))
    · exact Prod.ext rfl (Prod.ext
        (congrArg₂ (fun x y => AlgMsg.audio x y capRead tgtLat true info) hst_cap hfirst_eq)
        (by rw [hst_cap]))
  obtain ⟨tail, htail⟩ := hmk_dst
  rw [htail, List.cons_append, List.cons_append]
  have hrec_le' : ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).length
      ≤ (tightMaxKeptPerPhysSec dep - 1)
        + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) := hrec_le
  have hbud1 : (tightMaxKeptPerPhysSec dep - 1)
      + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) + 2
      ≤ tp.freshMsgs := hbud.1
  have hbud2 : ((tightMaxKeptPerPhysSec dep - 1)
      + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) + 2)
      * cfg.capBlock ≤ tp.freshFrames := hbud.2
  have hmCap : ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2 ≤ tp.freshMsgs := by omega
  have hfCap : (((assocGet st.log (.audioFresh, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2) * cfg.capBlock ≤ tp.freshFrames := by
    have hle1 : ((assocGet st.log (.audioFresh, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 2
        ≤ (tightMaxKeptPerPhysSec dep - 1)
          + tp.fecParities * ((tightMaxKeptPerPhysSec dep - 1) / tp.fecK + 1) + 2 := by omega
    exact (Nat.mul_le_mul_right cfg.capBlock hle1).trans hbud2
  let pre := (preR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2)
  have hpre : ∀ x ∈ pre, x.1 ≠ dst := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, hd, had⟩ := List.mem_flatMap.mp ha
    have ha1 := handedMkAud_fst cfg tp st now frames rep d had
    exact fun he => hdst_pre ((ha1.symm.trans he) ▸ hd)
  let msg := AlgMsg.audio (H := H) b (b * cfg.capBlock) capRead tgtLat true info
  obtain ⟨rest,he⟩ := gateOutbound_pair_prefix tp cfg.capBlock now st.log pre
    (tail ++ ((postR.flatMap mkAud).map fun a => (a.1, a.2.1, some a.2.2)))
    (dst := dst) (msg1 := msg) (msg2 := msg)
    (sym1 := (b / tp.fecK,b % tp.fecK)) (sym2 := (b / tp.fecK - 1, tp.fecK + j)) rfl rfl
    (fun x hx h => hpre x hx (congrArg Prod.snd h)) hblk hmCap hfCap
  refine ⟨(gateOutbound tp cfg.capBlock now st.log pre).2, rest, ?_, he⟩
  exact fun x hx => hpre x (gateOutbound_mem' hx)

/-- **Deterministic zero-drop paced MDS-FEC parity (`unifiedTightSolution_handed_parity_noDrop`):**
under `tightFreshAudioBudgetOk`, whenever `stepHanded` schedules parity symbol `j` for previous
coding group `prevG = b / tp.fecK - 1` toward `dst ∈ cfg.remotes` at a kept handover `b`, that
parity packet is ALSO admitted by `gateOutbound` with ZERO drop! -/
theorem unifiedTightSolution_handed_parity_noDrop [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n b j : ℕ}
    (hbud : tightFreshAudioBudgetOk dep lookahead c knobs)
    (hnext : ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext = b)
    (hkept : (unifiedWorld dep p).source.kept b = true)
    {dst : H} (hdst : dst ∈ (AlgConfig.ofDeployment dep).remotes)
    (hslot : pacedParitySlot (tightParamsOfDeployment dep lookahead c knobs).fecK
      (min (tightParamsOfDeployment dep lookahead c knobs).fecParities
        (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).fecPar dst 0))
      b = some j)
    (hcache : ((List.range (tightParamsOfDeployment dep lookahead c knobs).fecK).all fun m =>
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).cache.any fun e =>
        e.1 == (b / (tightParamsOfDeployment dep lookahead c knobs).fecK - 1)
          * (tightParamsOfDeployment dep lookahead c knobs).fecK + m) = true) :
    let w := unifiedWorld dep p
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let st := tightHostStateAt dep lookahead c knobs w la dep.sender n
    let now := (w.clock dep.sender).read (w.source.handed b)
    let frames := (w.source.brings b).map fun m => (m, w.target m)
    let rep := w.source.reported b
    ∃ capRead tgtLat info,
      (dst, AlgMsg.audio b (b * cfg.capBlock) capRead tgtLat true info,
        some (b / tp.fecK - 1, tp.fecK + j))
        ∈ (stepHost cfg tp dep.sender st ⟨now, .handed frames rep⟩).2.sends := by
  intro w cfg tp st now frames rep
  obtain ⟨a,t,i,pre,post,_,h⟩ := unifiedTightSolution_handed_parity_pair dep lookahead c knobs p la
    hbud hnext hkept hdst hslot hcache
  refine ⟨a,t,i,?_⟩
  change (stepHost cfg tp dep.sender st ⟨now,.handed frames rep⟩).2.sends = _ at h
  rw [h]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end FreshAudioZeroDrop

/-! ## Section 2: Playout Guard Extraction, `syncErrGate` Cap, Held Intervals & Resume Skips -/

section PlayoutGuardAndMissedPathwise

variable [DecidableEq H]

/-- **Deterministic `lqrGateFrac * syncErrGate` tracking cap on EVERY played sample:**
whenever `unifiedTightSolution` emits `plays r k = some x`, at the asked step `n` and block `b`,
the synced latency `latX = syncedOut - capTimeX` stays within `knobs.lqrGateFrac * tp.syncErrGate`
of the frame-coordinated clamped playout level `lvlX` (`prevLevels` for `x < swF`, else `levels`),
and `st.switchFrame ≤ x + levelSwitchCooldown cfg knobs`! -/
theorem unifiedTightSolution_played_lat_sub_lvl_le [WorldPrior ℝ] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (hwh : w.host = dep.host) (r : Fin R)
    {k : ℕ} {x : ℝ}
    (hx : (unifiedTightSolution dep lookahead c knobs).plays w lookahead r k = some x) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    ∃ b n ref refRead tgtLat,
      k ∈ (w.speaker r).block b
      ∧ (σ.states w lookahead n).askedNext r = b
      ∧ let h := dep.host r
        let now := (w.clock h).read ((w.speaker r).asked b)
        let st := tightHostStateAt dep lookahead c knobs w lookahead h n
        let orig1 := stepAskedOrig1 cfg tp st now r ((w.speaker r).block b) ((w.speaker r).reported b)
        let sp := stepAskedSyncPair cfg h st orig1
        let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
        let capTimeX := sAdd refRead (sMul (sSub x (AlgScalar.ofNat ref)) (sDiv s1 cfg.rate))
        let lvlOld := max 0 (min (assocGet st.prevLevels r 0) knobs.maxLat)
        let lvlNew := max 0 (min (assocGet st.levels r 0) knobs.maxLat)
        let lvlX := if x < (st.switchFrame : ℝ) then lvlOld else lvlNew
        st.capRef = some (ref, refRead, tgtLat)
        ∧ |(syncedOut - capTimeX) - lvlX| ≤ knobs.lqrGateFrac * tp.syncErrGate
        ∧ (st.switchFrame : ℝ) ≤ x + (levelSwitchCooldown cfg knobs : ℝ) := by
  intro σ cfg tp
  obtain ⟨b, n, _, hk_blk, hnext, _, ref, refRead, tgtLat, hcr, _, hguard⟩ :=
    unifiedTightSolution_plays_guard dep lookahead c knobs hwh r hx
  refine ⟨b, n, ref, refRead, tgtLat, hk_blk, hnext, hcr, ?_, ?_⟩
  · unfold stepAskedGuard at hguard
    simp only [Bool.and_eq_true] at hguard
    obtain ⟨_, ⟨⟨⟨⟨_, _⟩, hsnap⟩, _⟩, _⟩⟩ := hguard
    have h1 := of_decide_eq_true hsnap
    by_cases hlt : x < ((tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) n).switchFrame : ℝ)
    · have hd : AlgScalar.lt x
          (AlgScalar.ofNat (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) n).switchFrame)
          = true := decide_eq_true hlt
      unfold tightHostStateAt at hd
      rw [ite_eq_left hlt]; rw [ite_eq_left hd] at h1; exact h1
    · have hd : AlgScalar.lt x
          (AlgScalar.ofNat (tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) n).switchFrame)
          = false := decide_eq_false hlt
      unfold tightHostStateAt at hd
      rw [ite_eq_right hlt]; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
  · unfold stepAskedGuard at hguard
    simp only [Bool.and_eq_true] at hguard
    obtain ⟨_, ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hsw⟩⟩ := hguard
    exact of_decide_eq_true hsw

/-- **Characterization of `stepAskedGuard` at `target`:**
whenever `target` selects a level branch consistent with `x < swF` (`tgtOld < swF ∨ swF ≤ target`),
satisfies `candPlayableK`, buffer-depth, and the switch cooldown bound `swF ≤ target + swCool`,
`stepAskedGuard` accepts `target`! -/
theorem stepAskedGuard_target_eq_true (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (r : Fin R) (orig1 : ℝ) (ref : ℕ) (refRead : ℝ) (k : ℕ)
    (hrate : 0 < cfg.rate) (hmax : 0 ≤ p.knobs.maxLat) (hcl : 0 ≤ p.knobs.lqrClampDur)
    (hlf : 0 ≤ p.knobs.lqrGateFrac) (hsg : 0 ≤ p.syncErrGate) :
    let sp := stepAskedSyncPair cfg h st orig1
    let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
    let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
    let swF : ℝ := AlgScalar.ofNat st.switchFrame
    let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate)))
    let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
    let target := if AlgScalar.lt tgtOld swF then tgtOld
      else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
    candPlayableK p.lookahead st.held target = true →
    |(ref : ℝ) - target| ≤ (p.knobs.maxLat + p.knobs.lqrClampDur + cfg.capBufDur) * cfg.rate →
    (tgtOld < swF ∨ swF ≤ target) →
    swF ≤ target + (levelSwitchCooldown cfg p.knobs : ℝ) →
    stepAskedGuard cfg p h st r orig1 ref refRead k target = true := by
  intro sp lvlOld lvlNew swF syncedOut tgtOld target hcand hdepth hbr hsw
  unfold stepAskedGuard
  set lvlEff := if AlgScalar.lt tgtOld swF then lvlOld else lvlNew
  have hlat_eq : sSub syncedOut
      (sAdd refRead (sMul (sSub target (AlgScalar.ofNat ref)) (sDiv s1 cfg.rate))) = lvlEff := by
    by_cases hlt : AlgScalar.lt tgtOld swF = true
    · simp only [target, lvlEff, hlt, ↓reduceIte]
      change syncedOut - (refRead + ((ref : ℝ) + ((syncedOut - refRead) - lvlOld) * cfg.rate - (ref : ℝ))
        * (1 / cfg.rate)) = lvlOld
      field_simp [hrate.ne']; ring
    · simp only [target, lvlEff, hlt, Bool.false_eq_true, ↓reduceIte]
      change syncedOut - (refRead + ((ref : ℝ) + ((syncedOut - refRead) - lvlNew) * cfg.rate - (ref : ℝ))
        * (1 / cfg.rate)) = lvlNew
      field_simp [hrate.ne']; ring
  have hlvlX_eq : (if AlgScalar.lt target swF = true then lvlOld else lvlNew) = lvlEff := by
    by_cases hlt : AlgScalar.lt tgtOld swF = true
    · have ht_eq : target = tgtOld := by simp [target, hlt]
      simp only [lvlEff, hlt, ht_eq, ↓reduceIte]
    · have hnot : ¬ tgtOld < swF := fun h' => hlt (decide_eq_true h')
      have hge : swF ≤ target := hbr.resolve_left hnot
      have ht_not : AlgScalar.lt target swF = false := decide_eq_false (not_lt.mpr hge)
      simp only [lvlEff, hlt, ht_not, Bool.false_eq_true, ↓reduceIte]
  have hlvl0 : 0 ≤ lvlEff := by
    dsimp only [lvlEff]; split_ifs <;> exact le_max_left _ _
  have hlvl_hi : lvlEff ≤ p.knobs.maxLat := by
    dsimp only [lvlEff]; split_ifs <;> exact max_le hmax (min_le_right _ _)
  simp only [hcand, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨⟨decide_eq_true (by rw [hlat_eq]; exact hlvl0),
      decide_eq_true (by rw [hlat_eq]; change lvlEff ≤ p.knobs.maxLat + p.knobs.lqrClampDur; linarith)⟩,
    decide_eq_true (by
      rw [hlat_eq, hlvlX_eq]
      change |lvlEff - lvlEff| ≤ p.knobs.lqrGateFrac * p.syncErrGate
      rw [sub_self, abs_zero]; exact mul_nonneg hlf hsg)⟩,
    decide_eq_true hdepth⟩,
    decide_eq_true hsw⟩

/-- **`coalesceInterval` exact membership:** inserting `[lo, hi)` into `held` covers `n` iff
`n ∈ [lo, hi)` or `n` was already covered by `held`! -/
theorem frameHeld_coalesceInterval (lo hi n : ℕ) (held : List (ℕ × ℕ)) :
    frameHeld (coalesceInterval lo hi held) n = (decide (lo ≤ n ∧ n < hi) || frameHeld held n) := by
  induction held generalizing lo hi with
  | nil => simp [coalesceInterval, frameHeld]
  | cons iv rest ih =>
      rcases iv with ⟨a, b⟩
      unfold coalesceInterval
      split_ifs with h1 h2
      · simp [frameHeld]
      · simp only [frameHeld, List.any_cons]
        rw [show (rest.any fun iv => decide (iv.1 ≤ n ∧ n < iv.2)) = frameHeld rest n from rfl]
        change (decide (a ≤ n ∧ n < b) || frameHeld (coalesceInterval lo hi rest) n) = _
        rw [ih lo hi]
        cases decide (lo ≤ n ∧ n < hi) <;> cases decide (a ≤ n ∧ n < b) <;> simp
      · rw [ih (min lo a) (max hi b)]
        have hor : decide (min lo a ≤ n ∧ n < max hi b)
            = (decide (lo ≤ n ∧ n < hi) || decide (a ≤ n ∧ n < b)) := by
          by_cases hA : lo ≤ n ∧ n < hi
          · rw [decide_eq_true hA, Bool.true_or, decide_eq_true]
            exact ⟨le_trans (Nat.min_le_left _ _) hA.1, lt_of_lt_of_le hA.2 (Nat.le_max_left _ _)⟩
          · by_cases hB : a ≤ n ∧ n < b
            · rw [decide_eq_true hB, Bool.or_true, decide_eq_true]
              exact ⟨le_trans (Nat.min_le_right _ _) hB.1, lt_of_lt_of_le hB.2 (Nat.le_max_right _ _)⟩
            · rw [decide_eq_false hA, decide_eq_false hB, Bool.false_or, decide_eq_false]
              intro ⟨hlo, hhi⟩
              -- Since `¬ hi < a` and `¬ b < lo`, intervals `[lo, hi)` and `[a, b)` overlap/touch!
              omega
        rw [hor]; simp [frameHeld, Bool.or_assoc]

/-- **Deterministic pathwise resume-skip bound (`unifiedTightSolution_resume_skip_le`):**
for EVERY `p : UnifiedSpace H R`, EVERY speaker `r : Fin R`, and EVERY resume step `k`
(`IsResumeStep (σ.plays w lookahead r) k`) whose last played sample was `j < k`,
`missedAt (σ.plays w lookahead r) k` is bounded deterministically by:
`⌊(exp (2κ) - 1) * (k - j) + exp κ * dep.rate * tightSpeakerHardLatencyCap dep r knobs + 2⌋₊`
(and when `playSampleStep` takes the lockstep branch, strictly by `⌊(k - j) * knobs.speedBound⌋₊`!).
-/
theorem unifiedTightSolution_resume_skip_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (r : Fin R)
    {k : ℕ} (hres : IsResumeStep ((unifiedTightSolution dep lookahead c knobs).plays
      (unifiedWorld dep p) lookahead r) k) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let j := Nat.findGreatest (fun i => (σ.plays w lookahead r i).isSome) (k - 1)
    missedAt (σ.plays w lookahead r) k
      ≤ Nat.floor ((Real.exp (2 * maxClockLogRate) - 1) * ((k - j : ℕ) : ℝ)
          + Real.exp maxClockLogRate * dep.rate * tightSpeakerHardLatencyCap dep r knobs + 2) := by
  intro σ w j
  obtain ⟨hsome_k, hk_pos, ⟨j₀, hj₀_lt, hj₀_some⟩, hnc⟩ := hres
  rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨k', rfl⟩
  cases hpk : σ.plays w lookahead r (k' + 1) with
  | none =>
      have hpk' : (unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r
          (k' + 1) = none := hpk
      rw [hpk'] at hsome_k; cases hsome_k
  | some y =>
      have hmono : ∀ i < k' + 1, ∀ x, σ.plays w lookahead r i = some x → x < y :=
        fun i hi x hxi =>
          unifiedTightSolution_plays_strictMono dep lookahead c knobs hk.speedBound_nonneg
            hk.speedBound_lt_one w lookahead r hi hxi hpk
      rw [missedAt_succ_of_prev_lt hpk hmono]
      have hex : ∃ i < k' + 1, (σ.plays w lookahead r i).isSome := ⟨j₀, hj₀_lt, hj₀_some⟩
      simp only [hex, ↓reduceIte]
      have hj_eq : Nat.findGreatest (fun i => (σ.plays w lookahead r i).isSome) k' = j := rfl
      rw [hj_eq]
      have hj_le : j ≤ k' := Nat.findGreatest_le k'
      have hj_some : (σ.plays w lookahead r j).isSome :=
        Nat.findGreatest_spec (P := fun i => (σ.plays w lookahead r i).isSome = true)
          (by omega) hj₀_some
      cases hpj : σ.plays w lookahead r j with
      | none => rw [hpj] at hj_some; cases hj_some
      | some x =>
          obtain ⟨hx0, _⟩ := Unisono.Solutions.Adaptive.Unified.codedSolution_plays_capture_lt_out
            σ w lookahead r j hpj
          obtain ⟨hy0, hcap_y_lt⟩ := Unisono.Solutions.Adaptive.Unified.codedSolution_plays_capture_lt_out
            σ w lookahead r (k' + 1) hpk
          have hx_fl_le : (⌊x⌋.toNat : ℝ) ≤ x := by
            have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
            have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
            exact_mod_cast (show (⌊x⌋.toNat : ℤ) = ⌊x⌋ by omega) ▸ h1
          have hx_le_succ : x ≤ ((⌊x⌋.toNat + 1 : ℕ) : ℝ) := by
            have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
            have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
            have hc : ((⌊x⌋.toNat + 1 : ℕ) : ℝ) = (⌊x⌋ : ℝ) + 1 := by
              push_cast; exact_mod_cast (show (⌊x⌋.toNat : ℤ) + 1 = ⌊x⌋ + 1 by omega)
            linarith
          have hy_lt_fl : y < (⌊y⌋.toNat : ℝ) + 1 := by
            have h1 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
            have h0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
            exact_mod_cast (show (⌊y⌋.toNat : ℤ) = ⌊y⌋ by omega) ▸ h1
          have hlag_j : (w.speaker r).out j - w.source.capture (⌊x⌋.toNat + 1)
              ≤ tightSpeakerHardLatencyCap dep r knobs := by
            have h1 := unifiedTightSolution_played_sample_lag_le dep lookahead c hk p r hpj
              (n := ⌊x⌋.toNat + 1) hx_le_succ
            have hinv : 0 ≤ Real.exp maxClockLogRate / dep.rate :=
              div_nonneg (Real.exp_pos _).le dep.rate_pos.le
            linarith
          have hout_sub := (unifiedWorld_out_sub_bounds dep p r (by omega : j ≤ k' + 1)).2
          have hcap_diff_lt : w.source.capture ⌊y⌋.toNat - w.source.capture (⌊x⌋.toNat + 1)
              ≤ Real.exp maxClockLogRate * ((((k' + 1 : ℕ) : ℝ) - (j : ℝ)) / dep.rate)
                + tightSpeakerHardLatencyCap dep r knobs := by linarith
          have hyx_step : y - x ≤ ((k' + 1 - j : ℕ) : ℝ)
              + ((Real.exp (2 * maxClockLogRate) - 1) * ((k' + 1 - j : ℕ) : ℝ)
                + Real.exp maxClockLogRate * dep.rate * tightSpeakerHardLatencyCap dep r knobs + 2) := by
            by_cases hfl_le : ⌊x⌋.toNat + 1 ≤ ⌊y⌋.toNat
            · have hcap_lo := (unifiedWorld_capture_sub_bounds dep p hfl_le).1
              have hmul := mul_le_mul_of_nonneg_left (hcap_lo.trans hcap_diff_lt)
                (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
              have hlhs : Real.exp maxClockLogRate * dep.rate
                    * (Real.exp (-maxClockLogRate) * (((⌊y⌋.toNat : ℝ) - ((⌊x⌋.toNat + 1 : ℕ) : ℝ)) / dep.rate))
                  = (⌊y⌋.toNat : ℝ) - ((⌊x⌋.toNat + 1 : ℕ) : ℝ) := by
                have he : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
                  rw [← Real.exp_add]; simp
                field_simp [dep.rate_pos.ne']
                linarith [show Real.exp maxClockLogRate * Real.exp (-maxClockLogRate)
                  * ((⌊y⌋.toNat : ℝ) - ((⌊x⌋.toNat + 1 : ℕ) : ℝ))
                    = (⌊y⌋.toNat : ℝ) - ((⌊x⌋.toNat + 1 : ℕ) : ℝ) by rw [he, one_mul]]
              have hrhs : Real.exp maxClockLogRate * dep.rate
                    * (Real.exp maxClockLogRate * ((((k' + 1 : ℕ) : ℝ) - (j : ℝ)) / dep.rate)
                      + tightSpeakerHardLatencyCap dep r knobs)
                  = Real.exp (2 * maxClockLogRate) * ((k' + 1 - j : ℕ) : ℝ)
                    + Real.exp maxClockLogRate * dep.rate * tightSpeakerHardLatencyCap dep r knobs := by
                have he : Real.exp maxClockLogRate * Real.exp maxClockLogRate
                    = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add, two_mul]
                have hcast : (((k' + 1 : ℕ) : ℝ) - (j : ℝ)) = ((k' + 1 - j : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega)]
                rw [hcast]; field_simp [dep.rate_pos.ne']
                nlinarith [he]
              rw [hlhs, hrhs] at hmul
              have hcast1 : ((⌊x⌋.toNat + 1 : ℕ) : ℝ) = (⌊x⌋.toNat : ℝ) + 1 := by push_cast; ring
              rw [hcast1] at hmul
              linarith
            · have hxy_le : y - x ≤ 2 := by
                have hlt : ⌊y⌋.toNat ≤ ⌊x⌋.toNat := by omega
                have hcast : (⌊y⌋.toNat : ℝ) ≤ (⌊x⌋.toNat : ℝ) := by exact_mod_cast hlt
                linarith
              have hexp_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
                have hpos : (0 : ℝ) < 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
                linarith [Real.add_one_lt_exp hpos.ne']
              have hcap_nn := (tightSpeakerHardLatencyCap_pos dep r hk).le
              have hkj_nn : (0 : ℝ) ≤ ((k' + 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
              have ht1 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((k' + 1 - j : ℕ) : ℝ) :=
                mul_nonneg hexp_nn hkj_nn
              have ht2 : 0 ≤ Real.exp maxClockLogRate * dep.rate * tightSpeakerHardLatencyCap dep r knobs :=
                mul_nonneg (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le) hcap_nn
              linarith
          set S : ℝ := (Real.exp (2 * maxClockLogRate) - 1) * ((k' + 1 - j : ℕ) : ℝ)
            + Real.exp maxClockLogRate * dep.rate * tightSpeakerHardLatencyCap dep r knobs + 2
          have hS_nn : 0 ≤ S := by
            have hexp_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
              have hpos : (0 : ℝ) < 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
              linarith [Real.add_one_lt_exp hpos.ne']
            have hcap_nn := (tightSpeakerHardLatencyCap_pos dep r hk).le
            have hkj_nn : (0 : ℝ) ≤ ((k' + 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
            have ht1 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * ((k' + 1 - j : ℕ) : ℝ) :=
              mul_nonneg hexp_nn hkj_nn
            have ht2 : 0 ≤ Real.exp maxClockLogRate * dep.rate * tightSpeakerHardLatencyCap dep r knobs :=
              mul_nonneg (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le) hcap_nn
            dsimp only [S]; linarith
          have hskip := resume_skip_le hj_le hS_nn hyx_step
          have hfl_eq : ⌊S⌋.toNat = Nat.floor S := by
            have h0 : 0 ≤ ⌊S⌋ := Int.floor_nonneg.mpr hS_nn
            have h1 : (Nat.floor S : ℤ) = ⌊S⌋ := Int.floor_eq_iff.mpr
              ⟨by exact_mod_cast Nat.floor_le hS_nn, by exact_mod_cast Nat.lt_floor_add_one S⟩ |>.symm
            omega
          rwa [hfl_eq] at hskip

end PlayoutGuardAndMissedPathwise

/-! ## Section 3: Deterministic Accrued Roughness Bound for `unifiedTightSolution` -/

section DeterministicRoughnessBound

variable [DecidableEq H]

/-- Deterministic interior continuous-triple pace-change cap (symbolic in `dep, lookahead, c, knobs`):
inside a single playback block `b`, `|t₂ - t₁ - 1| = |1/(1+s) - 1| ≤ 1/999`, so
`|(z - y) - (y - x)| ≤ min (2 * u) (tp.playout.gain * (1 / 999 + u))`. -/
def tightInteriorPaceCap (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : ℝ :=
  min (2 * knobs.speedBound)
    ((tightParamsOfDeployment dep lookahead c knobs).playout.gain * (1 / 999 + knobs.speedBound))

/-- Deterministic upper bound on `paceChangeSq` for ANY continuous triple `(k, k+1, k+2)` of
`unifiedTightSolution`: `≤ (2 * u)²` unconditionally (and `≤ tightInteriorPaceCap²` inside any
single output block!). -/
theorem unifiedTightSolution_paceChangeSq_le_step [WorldPrior ℝ] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (w : World H R)
    (r : Fin R) (k : ℕ) :
    paceChangeSq ((unifiedTightSolution dep lookahead c knobs).plays w lookahead) r k
      ≤ ENNReal.ofReal ((2 * knobs.speedBound) ^ 2) := by
  unfold paceChangeSq
  set pl := (unifiedTightSolution dep lookahead c knobs).plays w lookahead
  cases h0 : pl r k with
  | none => exact zero_le
  | some x =>
      cases h1 : pl r (k + 1) with
      | none => exact zero_le
      | some y =>
          cases h2 : pl r (k + 2) with
          | none => exact zero_le
          | some z =>
              refine ENNReal.ofReal_le_ofReal ?_
              have hs1 : |y - x - 1| ≤ knobs.speedBound :=
                unifiedTightSolution_adj_step dep lookahead c knobs hk.speedBound_nonneg
                  w lookahead r h0 h1
              have hs2 : |z - y - 1| ≤ knobs.speedBound :=
                unifiedTightSolution_adj_step dep lookahead c knobs hk.speedBound_nonneg
                  w lookahead r h1 h2
              have hdiff : |(z - y) - (y - x)| ≤ 2 * knobs.speedBound := by
                have hrew : (z - y) - (y - x) = (z - y - 1) - (y - x - 1) := by ring
                rw [hrew]
                calc |(z - y - 1) - (y - x - 1)|
                    ≤ |z - y - 1| + |y - x - 1| := abs_sub _ _
                  _ ≤ knobs.speedBound + knobs.speedBound := add_le_add hs2 hs1
                  _ = 2 * knobs.speedBound := by ring
              rw [← sq_abs ((z - y) - (y - x))]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2

/-- **Interior continuous-triple pace-change bound (`unifiedTightSolution_interior_paceChangeSq_le`):**
whenever `k, k + 1, k + 2` all lie inside the SAME output block `b` (all emitted during the same
`stepAsked` call), `paceChangeSq plays r k ≤ (tightInteriorPaceCap dep lookahead c knobs)²`! -/
private theorem foldPlayStep_cont_triple_pace {u : ℝ} {ctrl : Playout ℝ} (hu : 0 ≤ u) (hgain : 0 ≤ ctrl.gain)
    (g : ℕ → ℝ → Bool) (t : ℕ → ℝ) (k : ℕ) {x y z : ℝ} :
    ∀ (outs : List ℕ) (init : Option (ℕ × ℝ) × List (ℕ × ℝ)),
      outs.Pairwise (· < ·) →
      (∀ q ∈ init.2, q.1 < outs.headD (k + 3)) →
      (∀ a, init.1 = some a → a.1 < outs.headD (k + 3)) →
      k ∈ outs → k + 1 ∈ outs → k + 2 ∈ outs →
      (k, x) ∈ (foldPlayStep u ctrl g t init outs).2 →
      (k + 1, y) ∈ (foldPlayStep u ctrl g t init outs).2 →
      (k + 2, z) ∈ (foldPlayStep u ctrl g t init outs).2 →
      |(z - y) - (y - x)| ≤ min (2 * u) (ctrl.gain * (|t (k + 2) - t (k + 1) - 1| + u)) := by
  intro outs
  induction outs with
  | nil => intro _ _ _ _ hk; cases hk
  | cons a rest ih =>
      intro init hpw hinit_l hinit_s hk0 hk1 hk2 hx hy hz
      have hpw_cons := List.pairwise_cons.mp hpw
      have hrest_pw : rest.Pairwise (· < ·) := hpw_cons.2
      simp only [foldPlayStep, List.foldl_cons] at hx hy hz
      set res := playSampleStep u ctrl (g a) (t a) init.1 a
      have hhead_lt : ∀ q ∈ init.2, q.1 < a := fun q hq => by simpa using hinit_l q hq
      have hres_fst_le : ∀ b, res.1 = some b → b.1 ≤ a := by
        intro b hb
        have hp := (playSampleStep_props (ctrl := ctrl) hu (g a) (t a) init.1 a).1
        cases hr2 : res.2 with
        | none =>
            rw [hr2] at hp; rw [hp] at hb
            exact (by simpa using hinit_s b hb : b.1 < a).le
        | some v =>
            rw [hr2] at hp; rw [hp] at hb; injection hb with hba; rw [← hba]
      by_cases ha_eq : a = k
      · subst a
        -- `a = k` is head; since `rest` is strictly increasing and contains `k+1, k+2`,
        -- `rest = (k + 1) :: (k + 2) :: tail`!
        have hk1_r : k + 1 ∈ rest := by
          rcases List.mem_cons.mp hk1 with h | h
          · omega
          · exact h
        have hk2_r : k + 2 ∈ rest := by
          rcases List.mem_cons.mp hk2 with h | h
          · omega
          · exact h
        cases rest with
        | nil => cases hk1_r
        | cons b rest1 =>
            have hkb : k < b := hpw_cons.1 b (List.mem_cons_self ..)
            have hpw1 := List.pairwise_cons.mp hrest_pw
            have hb_eq : b = k + 1 := by
              rcases List.mem_cons.mp hk1_r with rfl | hm
              · rfl
              · have := hpw1.1 (k + 1) hm; omega
            subst hb_eq
            have hk2_r1 : k + 2 ∈ rest1 := by
              rcases List.mem_cons.mp hk2_r with h | h
              · omega
              · exact h
            cases rest1 with
            | nil => cases hk2_r1
            | cons c rest2 =>
                have hbc : k + 1 < c := hpw1.1 c (List.mem_cons_self ..)
                have hpw2 := List.pairwise_cons.mp hpw1.2
                have hc_eq : c = k + 2 := by
                  rcases List.mem_cons.mp hk2_r1 with rfl | hm
                  · rfl
                  · have := hpw2.1 (k + 2) hm; omega
                subst hc_eq
                -- Uniquely extract `res.2 = some x`, `res1.2 = some y`, `res2.2 = some z`!
                have hnot_in_rest : ∀ {j : ℕ} {v : ℝ} (ls : List ℕ) (acc : Option (ℕ × ℝ) × List (ℕ × ℝ)),
                    (∀ m ∈ ls, j < m) → (j, v) ∈ (foldPlayStep u ctrl g t acc ls).2 → (j, v) ∈ acc.2 := by
                  intro j v ls
                  induction ls with
                  | nil => intro acc _ h; exact h
                  | cons m ms ihm =>
                      intro acc hlt hm
                      simp only [foldPlayStep, List.foldl_cons] at hm
                      set r0 := playSampleStep u ctrl (g m) (t m) acc.1 m
                      have hrec := ihm (match r0.2 with | some w => (r0.1, (m, w) :: acc.2) | none => (r0.1, acc.2))
                        (fun m' hm' => hlt m' (List.mem_cons_of_mem m hm')) hm
                      cases hr0 : r0.2 with
                      | none => simpa [hr0] using hrec
                      | some w =>
                          simp only [hr0] at hrec
                          rcases List.mem_cons.mp hrec with heq | htl
                          · have := hlt m (List.mem_cons_self ..)
                            have : j = m := congrArg Prod.fst heq
                            omega
                          · exact htl
                set acc1 := match res.2 with | some v => (res.1, (k, v) :: init.2) | none => (res.1, init.2)
                set res1 := playSampleStep u ctrl (g (k + 1)) (t (k + 1)) acc1.1 (k + 1)
                set acc2 := match res1.2 with | some v => (res1.1, (k + 1, v) :: acc1.2) | none => (res1.1, acc1.2)
                set res2 := playSampleStep u ctrl (g (k + 2)) (t (k + 2)) acc2.1 (k + 2)
                set acc3 := match res2.2 with | some v => (res2.1, (k + 2, v) :: acc2.2) | none => (res2.1, acc2.2)
                have hkx : (k, x) ∈ acc1.2 := by
                  refine hnot_in_rest ((k + 1) :: (k + 2) :: rest2) acc1 ?_ hx
                  intro m hm
                  rcases List.mem_cons.mp hm with rfl | hm1
                  · omega
                  · rcases List.mem_cons.mp hm1 with rfl | hm2
                    · omega
                    · have := hpw2.1 m hm2; omega
                have hres_x : res.2 = some x := by
                  cases hr : res.2 with
                  | none =>
                      dsimp only [acc1] at hkx; rw [hr] at hkx
                      have := hhead_lt (k, x) hkx; omega
                  | some v =>
                      dsimp only [acc1] at hkx; rw [hr] at hkx
                      rcases List.mem_cons.mp hkx with heq | htl
                      · injection heq with _ hv; rw [hv]
                      · have := hhead_lt (k, x) htl; omega
                have hacc1_fst : acc1.1 = some (k, x) := by
                  have hp := (playSampleStep_props (ctrl := ctrl) hu (g k) (t k) init.1 k).1
                  rw [hres_x] at hp; dsimp only [acc1]; rw [hres_x]; exact hp
                have hky : (k + 1, y) ∈ acc2.2 := by
                  refine hnot_in_rest ((k + 2) :: rest2) acc2 ?_ hy
                  intro m hm
                  rcases List.mem_cons.mp hm with rfl | hm2
                  · omega
                  · have := hpw2.1 m hm2; omega
                have hres1_y : res1.2 = some y := by
                  cases hr1 : res1.2 with
                  | none =>
                      dsimp only [acc2] at hky; rw [hr1] at hky
                      dsimp only [acc1] at hky; rw [hres_x] at hky
                      rcases List.mem_cons.mp hky with heq | htl
                      · have : k + 1 = k := congrArg Prod.fst heq; omega
                      · have := hhead_lt (k + 1, y) htl; omega
                  | some v =>
                      dsimp only [acc2] at hky; rw [hr1] at hky
                      rcases List.mem_cons.mp hky with heq | htl
                      · injection heq with _ hv; rw [hv]
                      · dsimp only [acc1] at htl; rw [hres_x] at htl
                        rcases List.mem_cons.mp htl with heq2 | htl2
                        · have : k + 1 = k := congrArg Prod.fst heq2; omega
                        · have := hhead_lt (k + 1, y) htl2; omega
                have hacc2_fst : acc2.1 = some (k + 1, y) := by
                  have hp := (playSampleStep_props (ctrl := ctrl) hu (g (k + 1)) (t (k + 1)) acc1.1 (k + 1)).1
                  rw [hres1_y] at hp; dsimp only [acc2]; rw [hres1_y]; exact hp
                have hkz : (k + 2, z) ∈ acc3.2 := by
                  refine hnot_in_rest rest2 acc3 (fun m hm => hpw2.1 m hm) hz
                have hres2_z : res2.2 = some z := by
                  cases hr2 : res2.2 with
                  | none =>
                      dsimp only [acc3] at hkz; rw [hr2] at hkz
                      dsimp only [acc2] at hkz; rw [hres1_y] at hkz
                      rcases List.mem_cons.mp hkz with heq1 | htl1
                      · have : k + 2 = k + 1 := congrArg Prod.fst heq1; omega
                      · dsimp only [acc1] at htl1; rw [hres_x] at htl1
                        rcases List.mem_cons.mp htl1 with heq0 | htl0
                        · have : k + 2 = k := congrArg Prod.fst heq0; omega
                        · have := hhead_lt (k + 2, z) htl0; omega
                  | some v =>
                      dsimp only [acc3] at hkz; rw [hr2] at hkz
                      rcases List.mem_cons.mp hkz with heq | htl
                      · injection heq with _ hv; rw [hv]
                      · dsimp only [acc2] at htl; rw [hres1_y] at htl
                        rcases List.mem_cons.mp htl with heq1 | htl1
                        · have : k + 2 = k + 1 := congrArg Prod.fst heq1; omega
                        · dsimp only [acc1] at htl1; rw [hres_x] at htl1
                          rcases List.mem_cons.mp htl1 with heq0 | htl0
                          · have : k + 2 = k := congrArg Prod.fst heq0; omega
                          · have := hhead_lt (k + 2, z) htl0; omega
                have hres1' : (playSampleStep u ctrl (g (k + 1)) (t (k + 1))
                    (some (k, x)) (k + 1)).2 = some y := hacc1_fst ▸ hres1_y
                have hres2' : (playSampleStep u ctrl (g (k + 2)) (t (k + 2))
                    (some (k + 1, y)) (k + 2)).2 = some z := hacc2_fst ▸ hres2_z
                exact playSampleStep_cont_pace_change hu hgain (g (k + 1)) (g (k + 2))
                  (t (k + 1)) (t (k + 2)) k hres1' hres2'
      · have hk0_r : k ∈ rest := by
          rcases List.mem_cons.mp hk0 with h | h
          · exact absurd h.symm ha_eq
          · exact h
        have ha_lt_k : a < k := hpw_cons.1 k hk0_r
        have hk1_r : k + 1 ∈ rest := by
          rcases List.mem_cons.mp hk1 with h | h
          · omega
          · exact h
        have hk2_r : k + 2 ∈ rest := by
          rcases List.mem_cons.mp hk2 with h | h
          · omega
          · exact h
        have hhead_rest : a < rest.headD (k + 3) := by
          cases rest with
          | nil => cases hk0_r
          | cons b bs => exact hpw_cons.1 b (List.mem_cons_self ..)
        set acc1 := match res.2 with | some v => (res.1, (a, v) :: init.2) | none => (res.1, init.2)
        refine ih acc1 hrest_pw (fun q hq => ?_) (fun b hb => ?_) hk0_r hk1_r hk2_r hx hy hz
        · cases hr : res.2 with
          | none =>
              dsimp only [acc1] at hq; rw [hr] at hq
              exact (hhead_lt q hq).trans hhead_rest
          | some v =>
              dsimp only [acc1] at hq; rw [hr] at hq
              rcases List.mem_cons.mp hq with rfl | htl
              · exact hhead_rest
              · exact (hhead_lt q htl).trans hhead_rest
        · have hb' : res.1 = some b := by
            cases hr : res.2 <;> simpa [acc1, hr] using hb
          exact (hres_fst_le b hb').trans_lt hhead_rest

/-- Uniqueness of the run step `n` at which `earliest = some (.asked r b)`: since `askedNext r`
is monotone and steps from `b` to `b + 1` at `n`, no other step can process `.asked r b`. -/
private theorem codedSolution_asked_step_unique {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) {r : Fin R} {b n₁ n₂ : ℕ}
    (hb1 : (σ.states w la n₁).askedNext r = b)
    (hb2 : (σ.states w la n₂).askedNext r = b)
    (h1 : earliest ((σ.states w la n₁).toState.key w) (σ.states w la n₁).toState.due
      = some (.asked r b))
    (h2 : earliest ((σ.states w la n₂).toState.key w) (σ.states w la n₂).toState.due
      = some (.asked r b)) : n₁ = n₂ := by
  have hs1 : (σ.states w la (n₁ + 1)).askedNext r = b + 1 := by
    rw [← hb1] at h1 ⊢; exact askedNext_succ_of_asked σ w la h1
  have hs2 : (σ.states w la (n₂ + 1)).askedNext r = b + 1 := by
    rw [← hb2] at h2 ⊢; exact askedNext_succ_of_asked σ w la h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := askedNext_monotone σ w la r (Nat.succ_le_of_lt hlt)
    change (σ.states w la (n₁ + 1)).askedNext r ≤ (σ.states w la n₂).askedNext r at hle; omega
  · have hle := askedNext_monotone σ w la r (Nat.succ_le_of_lt hgt)
    change (σ.states w la (n₂ + 1)).askedNext r ≤ (σ.states w la n₁).askedNext r at hle; omega

private theorem stepAsked_plays_mem_foldPlayStep (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ)
    {ref : ℕ} {refRead tgtLat : ℝ} (hcap : st.capRef = some (ref, refRead, tgtLat)) :
    let orig1 := stepAskedOrig1 cfg p st now r outs rep
    let sp := stepAskedSyncPair cfg h st orig1
    let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) p.knobs.maxLat)
    let lvlNew := sMax s0 (sMin (assocGet st.levels r s0) p.knobs.maxLat)
    let swF : ℝ := AlgScalar.ofNat st.switchFrame
    let tgtOf : ℕ → ℝ := fun j =>
      let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
      let tgtOld := sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
      if AlgScalar.lt tgtOld swF then tgtOld
      else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
    ∀ q ∈ (stepAsked cfg p h st now r outs rep).plays,
      q ∈ (foldPlayStep p.knobs.speedBound p.playout
        (stepAskedGuard cfg p h st r orig1 ref refRead) tgtOf
        (assocGet st.lastPlayed r none, []) outs).2 := by
  intro orig1 sp lvlOld lvlNew swF tgtOf q hq
  unfold stepAsked at hq
  dsimp only at hq
  rw [List.mem_reverse] at hq
  have hfold_eq : ∀ (g : ℕ → ℝ → Bool) (t : ℕ → ℝ) (init : Option (ℕ × ℝ) × List (ℕ × ℝ))
      (ks : List ℕ),
      ks.foldl (fun (acc : Option (ℕ × ℝ) × List (ℕ × ℝ)) k =>
          let (nl, pl) := playSampleStep p.knobs.speedBound p.playout (g k) (t k) acc.1 k
          match pl with
          | some v => (nl, (k, v) :: acc.2)
          | none => (nl, acc.2)) init
        = foldPlayStep p.knobs.speedBound p.playout g t init ks := by
    intro g t init ks
    unfold foldPlayStep
    rfl
  cases hfr : syncIsFresh cfg p.knobs h st now with
  | false => simp [hfr] at hq
  | true =>
      simp only [hfr, Bool.not_true, Bool.false_or] at hq
      by_cases hs : h = cfg.sender
      · simp only [hs, ↓reduceIte, hcap] at hq
        rw [← hfold_eq]
        convert hq using 2
        congr 1; funext acc j
        unfold stepAskedGuard
        simp only [tgtOf, sp, stepAskedSyncPair, orig1, stepAskedOrig1, lvlOld, lvlNew, swF,
          hs, ↓reduceIte]
        split <;> rename_i heq <;> simp [heq]
      · simp only [hs, hcap] at hq
        cases hpf : st.pongFence with
        | none => simp [hpf] at hq
        | some pf =>
            rcases pf with ⟨t1, t3, t4⟩
            cases hsy : st.sync with
            | none => simp [hpf, hsy] at hq
            | some info =>
                simp only [hpf, hsy, ↓reduceIte] at hq
                split_ifs at hq with hbad
                · simp at hq
                · rw [← hfold_eq]
                  convert hq using 2
                  congr 1; funext acc j
                  unfold stepAskedGuard
                  simp only [tgtOf, sp, stepAskedSyncPair, orig1, stepAskedOrig1, lvlOld, lvlNew,
                    swF, hs, hsy, ↓reduceIte]
                  split <;> rename_i heq <;> simp [heq]

/-- **Per-block interior continuous-triple `paceChangeSq` bound:**
within any playback block `b`, EVERY interior index `k` (`k / B = b ∧ k % B + 2 < B`) satisfies
`paceChangeSq ≤ (tightInteriorPaceCap)²`, with at most ONE exception per block (the unique
index where the strictly increasing `tgtOld` crosses `st.switchFrame`)! -/
theorem unifiedTightSolution_block_interior_atMostOne_gt [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (b : ℕ) {k₁ k₂ : ℕ}
    (hb1 : k₁ / dep.devBlockSize (some (dep.device r)) = b)
    (hb2 : k₂ / dep.devBlockSize (some (dep.device r)) = b)
    (hint1 : k₁ % dep.devBlockSize (some (dep.device r)) + 2
      < dep.devBlockSize (some (dep.device r)))
    (hint2 : k₂ % dep.devBlockSize (some (dep.device r)) + 2
      < dep.devBlockSize (some (dep.device r)))
    (hgt1 : ENNReal.ofReal ((tightInteriorPaceCap dep lookahead c knobs) ^ 2)
      < paceChangeSq ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead)
          r k₁)
    (hgt2 : ENNReal.ofReal ((tightInteriorPaceCap dep lookahead c knobs) ^ 2)
      < paceChangeSq ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead)
          r k₂) :
    k₁ = k₂ := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set B := dep.devBlockSize (some (dep.device r))
  have hB_pos : 0 < B := dep.devBlockSize_pos (some (dep.device r))
  have hblk_div : ∀ m b', m ∈ (w.speaker r).block b' → m / B = b' := by
    intro m b' hm
    have hfirst_eq : ∀ q, (w.speaker r).first q = q * B := fun _ => rfl
    unfold PlaybackDevice.block at hm
    rw [hfirst_eq b', hfirst_eq (b' + 1), List.mem_range'] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    have hsub : (b' + 1) * B - b' * B = B := by rw [add_mul, one_mul]; omega
    rw [hsub] at hi
    have hcomm : b' * B + 1 * i = B * b' + i := by ring
    rw [hcomm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hcross : ∀ k : ℕ, k / B = b → k % B + 2 < B →
      ENNReal.ofReal ((tightInteriorPaceCap dep lookahead c knobs) ^ 2)
        < paceChangeSq (σ.plays w lookahead) r k →
      ∃ n0, (σ.states w lookahead n0).askedNext r = b
        ∧ earliest ((σ.states w lookahead n0).toState.key w) (σ.states w lookahead n0).toState.due
            = some (.asked r b)
        ∧ let st := runTightHost cfg tp (dep.host r)
              (((σ.states w lookahead n0).views (dep.host r)).map toAlgEvent)
          let now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
          let outs := (w.speaker r).block b
          let rep := (w.speaker r).reported b
          let orig1 := stepAskedOrig1 cfg tp st now r outs rep
          let sp := stepAskedSyncPair cfg (dep.host r) st orig1
          let lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) knobs.maxLat)
          let swF : ℝ := AlgScalar.ofNat st.switchFrame
          ∃ ref refRead tgtLat, st.capRef = some (ref, refRead, tgtLat)
            ∧ (let tgtOldOf : ℕ → ℝ := fun j =>
                let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
                sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
              tgtOldOf (k + 1) < swF ∧ swF ≤ tgtOldOf (k + 2)) := by
    intro k hkb hint hgt
    unfold paceChangeSq at hgt
    cases h0 : σ.plays w lookahead r k with
    | none => simp [h0] at hgt
    | some x =>
        cases h1 : σ.plays w lookahead r (k + 1) with
        | none => simp [h0, h1] at hgt
        | some y =>
            cases h2 : σ.plays w lookahead r (k + 2) with
            | none => simp [h0, h1, h2] at hgt
            | some z =>
                simp only [h0, h1, h2] at hgt
                obtain ⟨b0, n0, hk0, hnx0, he0, hpl0⟩ := exists_asked_step_of_plays σ w lookahead h0
                obtain ⟨b1, n1, hk1, hnx1, he1, hpl1⟩ := exists_asked_step_of_plays σ w lookahead h1
                obtain ⟨b2, n2, hk2, hnx2, he2, hpl2⟩ := exists_asked_step_of_plays σ w lookahead h2
                have hb0_eq : b0 = b := (hblk_div k b0 hk0).symm.trans hkb
                have hb1_eq : b1 = b := by
                  have hd1 := hblk_div (k + 1) b1 hk1
                  have hdiv1 : (k + 1) / B = k / B := by
                    have hdm := Nat.div_add_mod k B
                    have h1' : k + 1 = B * (k / B) + (k % B + 1) := by omega
                    have hlt1 : k % B + 1 < B := by omega
                    rw [h1', Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hlt1, Nat.add_zero]
                  omega
                have hb2_eq : b2 = b := by
                  have hd2 := hblk_div (k + 2) b2 hk2
                  have hdiv2 : (k + 2) / B = k / B := by
                    have hdm := Nat.div_add_mod k B
                    have h2' : k + 2 = B * (k / B) + (k % B + 2) := by omega
                    have hlt2 : k % B + 2 < B := by omega
                    rw [h2', Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
                  omega
                rcases hb0_eq.symm with rfl; rcases hb1_eq.symm with rfl; rcases hb2_eq.symm with rfl
                have hn10 : n0 = n1 := codedSolution_asked_step_unique σ w lookahead hnx0 hnx1 he0 he1
                have hn20 : n0 = n2 := codedSolution_asked_step_unique σ w lookahead hnx0 hnx2 he0 he2
                rcases hn10 with rfl; rcases hn20 with rfl
                have hhost : w.host r = dep.host r := rfl
                rw [hhost] at hpl0 hpl1 hpl2
                have hstep_eq := unifiedTightSolution_append dep lookahead c knobs (dep.host r)
                  ((σ.states w lookahead n0).views (dep.host r))
                  ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
                    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩
                change (unifiedTightSolution dep lookahead c knobs (dep.host r)
                  (((σ.states w lookahead n0).views (dep.host r)) ++
                    [⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
                      .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some x at hpl0
                change (unifiedTightSolution dep lookahead c knobs (dep.host r)
                  (((σ.states w lookahead n0).views (dep.host r)) ++
                    [⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
                      .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays (k + 1) = some y at hpl1
                change (unifiedTightSolution dep lookahead c knobs (dep.host r)
                  (((σ.states w lookahead n0).views (dep.host r)) ++
                    [⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
                      .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays (k + 2) = some z at hpl2
                rw [hstep_eq] at hpl0 hpl1 hpl2
                simp only [AlgAction.toCodedAction] at hpl0 hpl1 hpl2
                have hmem0 := playAt_mem hpl0
                have hmem1 := playAt_mem hpl1
                have hmem2 := playAt_mem hpl2
                set st := runTightHost cfg tp (dep.host r)
                  (((σ.states w lookahead n0).views (dep.host r)).map toAlgEvent)
                set now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
                set outs := (w.speaker r).block b
                set rep := (w.speaker r).reported b
                change (k, x) ∈ (stepAsked cfg tp (dep.host r) st now r outs rep).plays at hmem0
                change (k + 1, y) ∈ (stepAsked cfg tp (dep.host r) st now r outs rep).plays at hmem1
                change (k + 2, z) ∈ (stepAsked cfg tp (dep.host r) st now r outs rep).plays at hmem2
                obtain ⟨ref, refRead, tgtLat, hcap, _⟩ :=
                  (stepAsked_mem_plays_guard cfg tp (dep.host r) st now r outs rep hmem0).2
                set orig1 := stepAskedOrig1 cfg tp st now r outs rep
                set sp := stepAskedSyncPair cfg (dep.host r) st orig1
                set lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) knobs.maxLat)
                set lvlNew := sMax s0 (sMin (assocGet st.levels r s0) knobs.maxLat)
                set swF : ℝ := AlgScalar.ofNat st.switchFrame
                set tgtOldOf : ℕ → ℝ := fun j =>
                  let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
                  sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlOld) cfg.rate)
                set targetOf : ℕ → ℝ := fun j =>
                  let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
                  if AlgScalar.lt (tgtOldOf j) swF then tgtOldOf j
                  else sAdd (AlgScalar.ofNat ref) (sMul (sSub (sSub syncedOut refRead) lvlNew) cfg.rate)
                refine ⟨n0, hnx0, he0, ref, refRead, tgtLat, hcap, ?_⟩
                have hsp2_diff : |sp.2 - 1| ≤ 1 / 999 := by
                  dsimp only [sp, stepAskedSyncPair]
                  by_cases hloc : dep.host r = cfg.sender
                  · simp only [hloc, ↓reduceIte]; change |(1 : ℝ) - 1| ≤ 1 / 999; norm_num
                  · simp only [hloc, ↓reduceIte]
                    cases st.sync with
                    | none => change |(1 : ℝ) - 1| ≤ 1 / 999; norm_num
                    | some info =>
                        dsimp only
                        have hs := clampSkewK_abs_le info.slope
                        have h1s := one_add_clampSkewK_ge info.slope
                        have h1s_pos : 0 < 1 + clampSkewK info.slope := by linarith
                        change |1 / (1 + clampSkewK info.slope) - 1| ≤ 1 / 999
                        have hrew : 1 / (1 + clampSkewK info.slope) - 1
                            = -(clampSkewK info.slope) / (1 + clampSkewK info.slope) := by
                          field_simp [ne_of_gt h1s_pos]; ring
                        rw [hrew, abs_div, abs_neg, abs_of_pos h1s_pos, div_le_iff₀ h1s_pos]
                        linarith [abs_le.mp hs]
                have hsp2_pos : 0 < sp.2 := by linarith [(abs_le.mp hsp2_diff).1]
                have htold_step : ∀ j, tgtOldOf (j + 1) - tgtOldOf j = sp.2 := by
                  intro j; dsimp only [tgtOldOf]
                  change ((ref : ℝ) + ((sp.1 + sp.2 * (((j + 1 : ℕ) : ℝ) * (1 / cfg.rate))
                      - refRead - lvlOld) * cfg.rate))
                    - ((ref : ℝ) + ((sp.1 + sp.2 * ((j : ℝ) * (1 / cfg.rate))
                      - refRead - lvlOld) * cfg.rate)) = sp.2
                  have hrate_ne : cfg.rate ≠ 0 := ne_of_gt dep.rate_pos
                  push_cast; field_simp [hrate_ne]; ring
                by_contra hnot
                have hsame : targetOf (k + 2) - targetOf (k + 1) = sp.2 := by
                  have hlt_step : tgtOldOf (k + 1) < tgtOldOf (k + 2) := by
                    linarith [htold_step (k + 1)]
                  by_cases hc1 : tgtOldOf (k + 1) < swF
                  · have hc2 : tgtOldOf (k + 2) < swF := by
                      by_contra hge; push Not at hge; exact hnot ⟨hc1, hge⟩
                    have hd1 : AlgScalar.lt (tgtOldOf (k + 1)) swF = true := decide_eq_true hc1
                    have hd2 : AlgScalar.lt (tgtOldOf (k + 2)) swF = true := decide_eq_true hc2
                    dsimp only [targetOf]
                    rw [hd1, hd2]; simp only [↓reduceIte]; exact htold_step (k + 1)
                  · push Not at hc1
                    have hc2 : swF ≤ tgtOldOf (k + 2) := le_trans hc1 hlt_step.le
                    have hd1 : AlgScalar.lt (tgtOldOf (k + 1)) swF = false :=
                      decide_eq_false (not_lt.mpr hc1)
                    have hd2 : AlgScalar.lt (tgtOldOf (k + 2)) swF = false :=
                      decide_eq_false (not_lt.mpr hc2)
                    dsimp only [targetOf]
                    rw [hd1, hd2]; simp only [Bool.false_eq_true, ↓reduceIte]
                    change ((ref : ℝ) + ((sp.1 + sp.2 * (((k + 2 : ℕ) : ℝ) * (1 / cfg.rate))
                        - refRead - lvlNew) * cfg.rate))
                      - ((ref : ℝ) + ((sp.1 + sp.2 * (((k + 1 : ℕ) : ℝ) * (1 / cfg.rate))
                        - refRead - lvlNew) * cfg.rate)) = sp.2
                    have hrate_ne : cfg.rate ≠ 0 := ne_of_gt dep.rate_pos
                    push_cast; field_simp [hrate_ne]; ring
                have hpw_outs : outs.Pairwise (· < ·) := by
                  change (List.range' (b * B) ((b + 1) * B - b * B)).Pairwise (· < ·)
                  exact List.pairwise_lt_range'
                have hlast_lt : ∀ a, assocGet st.lastPlayed r none = some a →
                    a.1 < outs.headD (k + 3) := by
                  intro a ha
                  have hhead_outs : outs.headD (k + 3) = b * B := by
                    change (List.range' (b * B) ((b + 1) * B - b * B)).headD (k + 3) = b * B
                    have hsub : (b + 1) * B - b * B = B := by rw [add_mul, one_mul]; omega
                    rw [hsub]
                    cases hB : B with
                    | zero => omega
                    | succ m => rfl
                  rw [hhead_outs]
                  have ha_lt := unifiedTightSolution_lastPlayed_lt_first dep lookahead c knobs
                    hk.speedBound_nonneg hk.speedBound_lt_one w lookahead r n0 (by
                      simpa [st, hhost] using ha)
                  rw [hnx0] at ha_lt
                  exact ha_lt
                have hgain_nn : 0 ≤ tp.playout.gain :=
                  tightParams_lqrGain_nonneg dep lookahead c knobs
                have hmem0' := stepAsked_plays_mem_foldPlayStep cfg tp (dep.host r) st now r outs rep hcap (k, x) hmem0
                have hmem1' := stepAsked_plays_mem_foldPlayStep cfg tp (dep.host r) st now r outs rep hcap (k + 1, y) hmem1
                have hmem2' := stepAsked_plays_mem_foldPlayStep cfg tp (dep.host r) st now r outs rep hcap (k + 2, z) hmem2
                have hpace_le := foldPlayStep_cont_triple_pace hk.speedBound_nonneg hgain_nn
                  (stepAskedGuard cfg tp (dep.host r) st r orig1 ref refRead) targetOf k outs
                  (assocGet st.lastPlayed r none, [])
                  hpw_outs (fun _ h => by cases h) hlast_lt hk0 hk1 hk2 hmem0' hmem1' hmem2'
                have hcap_le : |(z - y) - (y - x)| ≤ tightInteriorPaceCap dep lookahead c knobs := by
                  refine hpace_le.trans ?_
                  unfold tightInteriorPaceCap
                  rw [hsame]
                  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (by linarith) hgain_nn)
                have hle_enn : ENNReal.ofReal (((z - y) - (y - x)) ^ 2)
                    ≤ ENNReal.ofReal ((tightInteriorPaceCap dep lookahead c knobs) ^ 2) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [← sq_abs ((z - y) - (y - x))]
                  exact pow_le_pow_left₀ (abs_nonneg _) hcap_le 2
                exact not_lt.mpr hle_enn hgt
  obtain ⟨n1, hnx1, he1, ref1, refRead1, tgtLat1, hcap1, hc1_lo, hc1_hi⟩ :=
    hcross k₁ hb1 hint1 hgt1
  obtain ⟨n2, hnx2, he2, ref2, refRead2, tgtLat2, hcap2, hc2_lo, hc2_hi⟩ :=
    hcross k₂ hb2 hint2 hgt2
  have hn_eq : n1 = n2 := codedSolution_asked_step_unique σ w lookahead hnx1 hnx2 he1 he2
  subst hn_eq
  rw [hcap1] at hcap2
  cases hcap2
  set st := runTightHost cfg tp (dep.host r)
    (((σ.states w lookahead n1).views (dep.host r)).map toAlgEvent)
  set now := (w.clock (dep.host r)).read ((w.speaker r).asked b)
  set outs := (w.speaker r).block b
  set rep := (w.speaker r).reported b
  set orig1 := stepAskedOrig1 cfg tp st now r outs rep
  set sp := stepAskedSyncPair cfg (dep.host r) st orig1
  set lvlOld := sMax s0 (sMin (assocGet st.prevLevels r s0) knobs.maxLat)
  have hsp2_pos : 0 < sp.2 := by
    dsimp only [sp, stepAskedSyncPair]
    by_cases hloc : dep.host r = cfg.sender
    · simp only [hloc, ↓reduceIte]; change 0 < (1 : ℝ); norm_num
    · simp only [hloc, ↓reduceIte]
      cases st.sync with
      | none => change 0 < (1 : ℝ); norm_num
      | some info =>
          dsimp only
          have h1s := one_add_clampSkewK_ge info.slope
          change 0 < 1 / (1 + clampSkewK info.slope)
          positivity
  set tgtOldOf : ℕ → ℝ := fun j =>
    let syncedOut := sAdd sp.1 (sMul sp.2 (sMul (AlgScalar.ofNat j) (sDiv s1 cfg.rate)))
    sAdd (AlgScalar.ofNat ref1) (sMul (sSub (sSub syncedOut refRead1) lvlOld) cfg.rate)
  have htold_mono : StrictMono tgtOldOf := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have hstep : tgtOldOf (j + 1) - tgtOldOf j = sp.2 := by
      dsimp only [tgtOldOf]
      change ((ref1 : ℝ) + ((sp.1 + sp.2 * (((j + 1 : ℕ) : ℝ) * (1 / cfg.rate))
          - refRead1 - lvlOld) * cfg.rate))
        - ((ref1 : ℝ) + ((sp.1 + sp.2 * ((j : ℝ) * (1 / cfg.rate))
          - refRead1 - lvlOld) * cfg.rate)) = sp.2
      have hrate_ne : cfg.rate ≠ 0 := ne_of_gt dep.rate_pos
      push_cast; field_simp [hrate_ne]; ring
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : tgtOldOf (k₁ + 2) ≤ tgtOldOf (k₂ + 1) := htold_mono.monotone (by omega)
    linarith
  · have hle : tgtOldOf (k₂ + 2) ≤ tgtOldOf (k₁ + 1) := htold_mono.monotone (by omega)
    linarith

/-- Cardinality of block-boundary indices (`k % B ≥ B - 2`) in `[0, N)`: at most
`(2 / B) * N + 2` for every `N : ℕ` and `0 < B`. -/
private theorem card_blockBoundary_lt_le {B : ℕ} (hB : 0 < B) (N : ℕ) :
    (((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card : ℝ)
      ≤ (2 / (B : ℝ)) * (N : ℝ) + 2 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  by_cases hB2 : B ≤ 2
  · have hle : ((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card ≤ N :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h1 : (1 : ℝ) ≤ 2 / (B : ℝ) := by
      rw [le_div_iff₀ hB_pos]; have : (B : ℝ) ≤ 2 := Nat.cast_le.mpr hB2; linarith
    have hleR : (((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr hle
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · push Not at hB2
    have hsplit : (Finset.range N).filter (fun k => ¬ (k % B + 2 < B))
        ⊆ (Finset.range N).filter (fun k => k % B = B - 2)
          ∪ (Finset.range N).filter (fun k => k % B = B - 1) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hlt : k % B < B := Nat.mod_lt k hB
      by_cases he : k % B = B - 2
      · exact Or.inl ⟨hk.1, he⟩
      · exact Or.inr ⟨hk.1, by omega⟩
    have hc1 : ((Finset.range N).filter fun k => k % B = B - 2).card ≤ N / B + 1 := by
      rw [Finset.range_eq_Ico]; simpa using card_Ico_mod_eq_le 0 N B (B - 2) hB
    have hc2 : ((Finset.range N).filter fun k => k % B = B - 1).card ≤ N / B + 1 := by
      rw [Finset.range_eq_Ico]; simpa using card_Ico_mod_eq_le 0 N B (B - 1) hB
    have hcard : ((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card ≤ 2 * (N / B) + 2 := by
      have hu := Finset.card_le_card hsplit
      have hun := Finset.card_union_le
        ((Finset.range N).filter fun k => k % B = B - 2)
        ((Finset.range N).filter fun k => k % B = B - 1)
      omega
    have hdiv : ((N / B : ℕ) : ℝ) ≤ (N : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hB_pos]
      exact_mod_cast Nat.div_mul_le_self N B
    have hcardR : (((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card : ℝ)
        ≤ 2 * ((N / B : ℕ) : ℝ) + 2 := by exact_mod_cast hcard
    calc (((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card : ℝ)
        ≤ 2 * ((N / B : ℕ) : ℝ) + 2 := hcardR
      _ ≤ 2 * ((N : ℝ) / (B : ℝ)) + 2 := by linarith
      _ = (2 / (B : ℝ)) * (N : ℝ) + 2 := by ring

/-- Minimum output block size across speakers (1 when `R = 0`), strictly positive. -/
def tightMinOutBlock (dep : Deployment H R) : ℕ :=
  if hR : R = 0 then 1
  else Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hR⟩⟩)
    fun r : Fin R => dep.devBlockSize (some (dep.device r))

omit [DecidableEq H] in
theorem tightMinOutBlock_pos (dep : Deployment H R) : 0 < tightMinOutBlock dep := by
  unfold tightMinOutBlock
  split_ifs with hR
  · exact Nat.zero_lt_one
  · rw [Finset.lt_inf'_iff]
    intro r _; exact dep.devBlockSize_pos (some (dep.device r))

omit [DecidableEq H] in
theorem tightMinOutBlock_le (dep : Deployment H R) (r : Fin R) :
    tightMinOutBlock dep ≤ dep.devBlockSize (some (dep.device r)) := by
  unfold tightMinOutBlock
  have hR : R ≠ 0 := Nat.ne_of_gt (Fin.pos r)
  rw [dite_eq_right hR]
  exact Finset.inf'_le _ (Finset.mem_univ r)

/-- On triples of plays the regulator controls the interior change in
pace. Allow three exceptional positions per output block and a final
incomplete block at the scoring horizon. -/
theorem unifiedTightSolution_accruedOutputs_smooth_le [pop : WorldPrior ℝ] [TimingSupport pop] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (T : Time) :
    let σ := unifiedTightSolution dep lookahead c knobs
    let w := unifiedWorld dep p
    let θ := extractHyper p.1
    let u := knobs.speedBound
    let capInt := tightInteriorPaceCap dep lookahead c knobs
    let bMin := (tightMinOutBlock dep : ℝ)
    w.accruedOutputs (smoothRoughness w (σ.plays w lookahead)) T
      ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate)
              * (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
            + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep θ / dep.rate)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + ENNReal.ofReal (6 * dep.rate * Real.exp (5 * maxClockLogRate) * (2 * u) ^ 2) := by
  intro σ w θ u capInt bMin
  have hstep : ∀ r k x y, σ.plays w lookahead r k = some x → σ.plays w lookahead r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u := fun r k x y hx hy _ _ =>
    unifiedTightSolution_adj_step dep lookahead c knobs hk.speedBound_nonneg w lookahead r hx hy
  have hcont : ∀ r k x y, σ.plays w lookahead r k = some x → σ.plays w lookahead r (k + 1) = some y →
      x < y ∧ y < x + 2 := fun r k x y hx hy => by
    have habs := unifiedTightSolution_adj_step dep lookahead c knobs hk.speedBound_nonneg
      w lookahead r hx hy
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨by linarith [hk.speedBound_lt_one], by linarith [hk.speedBound_lt_one]⟩
  have hcausal : ∀ r k x, σ.plays w lookahead r k = some x → 0 ≤ x := fun r k x hx =>
    (Unisono.Solutions.Adaptive.Unified.codedSolution_plays_capture_lt_out
      σ w lookahead r k hx).1
  have hsplit := unifiedWorld_accruedOutputs_smooth_le dep p hk.speedBound_nonneg
    hk.speedBound_lt_one hstep hcont hcausal T
  have hbMin_pos : 0 < bMin := Nat.cast_pos.mpr (tightMinOutBlock_pos dep)
  have hpace : w.accruedOutputs (paceChangeSq (σ.plays w lookahead)) T
      ≤ ENNReal.ofReal (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + ENNReal.ofReal (3 * (2 * u) ^ 2) := by
    unfold World.accruedOutputs
    by_cases hR : R = 0
    · subst hR; simp
    · have hspk : ∀ r : Fin R,
          (∑' k : ℕ, if (w.speaker r).out k < T then paceChangeSq (σ.plays w lookahead) r k else 0)
            ≤ ENNReal.ofReal (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
                * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              + ENNReal.ofReal (3 * (2 * u) ^ 2) := by
        intro r
        set B := dep.devBlockSize (some (dep.device r))
        have hB_pos : 0 < B := dep.devBlockSize_pos (some (dep.device r))
        -- Find exact sample count `N` with `(w.speaker r).out k < T ↔ k < N`
        obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k : ℕ, (w.speaker r).out k < T ↔ k < N := by
          obtain ⟨M, hM⟩ := Unisono.Spec.UnifiedWorld.exists_out_ge dep p r T
          classical
          refine ⟨Nat.find (⟨M, hM⟩ : ∃ m, T ≤ (w.speaker r).out m), fun k => ?_⟩
          constructor
          · intro hlt
            by_contra hge
            push Not at hge
            have hle : T ≤ (w.speaker r).out k :=
              (Nat.find_spec (⟨M, hM⟩ : ∃ m, T ≤ (w.speaker r).out m)).trans
                ((w.speaker r).out_strictMono.monotone hge)
            linarith
          · intro hlt
            exact lt_of_not_ge (Nat.find_min (⟨M, hM⟩ : ∃ m, T ≤ (w.speaker r).out m) hlt)
        have hcnt_eq : (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) = (N : ℝ≥0∞) := by
          have : (fun k : ℕ => if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              = fun k : ℕ => if k ∈ Finset.range N then (1 : ℝ≥0∞) else 0 := by
            funext k; simp [hN k]
          rw [this, tsum_eq_sum (s := Finset.range N) (fun k hk => by simp [hk])]
          rw [Finset.sum_congr rfl fun k hk => ite_eq_left hk]
          simp
        have hts_eq : (∑' k : ℕ, if (w.speaker r).out k < T then paceChangeSq (σ.plays w lookahead) r k else 0)
            = ∑ k ∈ Finset.range N, paceChangeSq (σ.plays w lookahead) r k := by
          have : (fun k : ℕ => if (w.speaker r).out k < T then paceChangeSq (σ.plays w lookahead) r k else 0)
              = fun k : ℕ => if k ∈ Finset.range N then paceChangeSq (σ.plays w lookahead) r k else 0 := by
            funext k; simp [hN k]
          rw [this, tsum_eq_sum (s := Finset.range N) (fun k hk => by simp [hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [hk]
        rw [hcnt_eq, hts_eq]
        classical
        let badInt : Finset ℕ := (Finset.range N).filter fun k =>
          k % B + 2 < B ∧ ENNReal.ofReal (capInt ^ 2) < paceChangeSq (σ.plays w lookahead) r k
        let bdSet : Finset ℕ := (Finset.range N).filter fun k => ¬ (k % B + 2 < B)
        have hpart : ∑ k ∈ Finset.range N, paceChangeSq (σ.plays w lookahead) r k
            ≤ ∑ k ∈ Finset.range N, (ENNReal.ofReal (capInt ^ 2)
                + (if k ∈ bdSet then ENNReal.ofReal ((2 * u) ^ 2) else 0)
                + (if k ∈ badInt then ENNReal.ofReal ((2 * u) ^ 2) else 0)) := by
          refine Finset.sum_le_sum fun k hkN => ?_
          by_cases hint : k % B + 2 < B
          · have hnbd : k ∉ bdSet := by simp [bdSet, hint]
            by_cases hgt : ENNReal.ofReal (capInt ^ 2) < paceChangeSq (σ.plays w lookahead) r k
            · have hmem : k ∈ badInt := by simp [badInt, hkN, hint, hgt]
              simp only [hnbd, hmem, ↓reduceIte, add_zero]
              exact (unifiedTightSolution_paceChangeSq_le_step dep lookahead c hk w r k).trans
                le_add_self
            · have hnm : k ∉ badInt := by simp [badInt, hgt]
              simp only [hnbd, hnm, ↓reduceIte, add_zero]
              exact not_lt.mp hgt
          · have hbd : k ∈ bdSet := Finset.mem_filter.mpr ⟨hkN, hint⟩
            have hnm : k ∉ badInt := by simp [badInt, hint]
            simp only [hbd, hnm, ↓reduceIte, add_zero]
            exact (unifiedTightSolution_paceChangeSq_le_step dep lookahead c hk w r k).trans
              le_add_self
        refine hpart.trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Finset.sum_ite_mem, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hbadInt_card : badInt.card ≤ N / B + 1 := by
          have hinj : Set.InjOn (fun k => k / B) (badInt : Set ℕ) := by
            intro k₁ hk₁ k₂ hk₂ heq
            simp only [Finset.mem_coe, badInt, Finset.mem_filter] at hk₁ hk₂
            exact unifiedTightSolution_block_interior_atMostOne_gt dep lookahead c hk p r
              (k₁ / B) rfl heq.symm hk₁.2.1 hk₂.2.1 hk₁.2.2 hk₂.2.2
          have hmaps : Set.MapsTo (fun k => k / B) (badInt : Set ℕ)
              ((Finset.range (N / B + 1) : Finset ℕ) : Set ℕ) := by
            intro k hk'
            simp only [Finset.mem_coe, badInt, Finset.mem_filter, Finset.mem_range] at hk' ⊢
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hk'.1.le)
          simpa using Finset.card_le_card_of_injOn (fun k => k / B) hmaps hinj
        have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
        have hdiv : ((N / B : ℕ) : ℝ) ≤ (N : ℝ) / (B : ℝ) := by
          rw [le_div_iff₀ hB_posR]; exact_mod_cast Nat.div_mul_le_self N B
        have hbadInt_R : (badInt.card : ℝ) ≤ (1 / (B : ℝ)) * (N : ℝ) + 1 := by
          have hcR : (badInt.card : ℝ) ≤ ((N / B : ℕ) : ℝ) + 1 := by exact_mod_cast hbadInt_card
          calc (badInt.card : ℝ) ≤ ((N / B : ℕ) : ℝ) + 1 := hcR
            _ ≤ (N : ℝ) / (B : ℝ) + 1 := by linarith
            _ = (1 / (B : ℝ)) * (N : ℝ) + 1 := by ring
        have hbd_card := card_blockBoundary_lt_le hB_pos N
        have hbMin_le : bMin ≤ (B : ℝ) := Nat.cast_le.mpr (tightMinOutBlock_le dep r)
        have h3B_le : 3 / (B : ℝ) ≤ 3 / bMin :=
          div_le_div_of_nonneg_left (by norm_num) hbMin_pos hbMin_le
        have htot_le : ((bdSet.card : ℝ) + (badInt.card : ℝ)) ≤ (3 / bMin) * (N : ℝ) + 3 := by
          have hsumB : (bdSet.card : ℝ) + (badInt.card : ℝ) ≤ (3 / (B : ℝ)) * (N : ℝ) + 3 := by
            have h3eq : (2 / (B : ℝ)) * (N : ℝ) + (1 / (B : ℝ)) * (N : ℝ) = (3 / (B : ℝ)) * (N : ℝ) := by
              ring
            change (((Finset.range N).filter fun k => ¬ (k % B + 2 < B)).card : ℝ)
              + (badInt.card : ℝ) ≤ (3 / (B : ℝ)) * (N : ℝ) + 3
            linarith
          exact hsumB.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
        have htot_enn : (bdSet.card : ℝ≥0∞) + (badInt.card : ℝ≥0∞)
            ≤ ENNReal.ofReal ((3 / bMin) * (N : ℝ) + 3) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal htot_le
        calc (N : ℝ≥0∞) * ENNReal.ofReal (capInt ^ 2)
              + (bdSet.card : ℝ≥0∞) * ENNReal.ofReal ((2 * u) ^ 2)
              + (badInt.card : ℝ≥0∞) * ENNReal.ofReal ((2 * u) ^ 2)
            = (N : ℝ≥0∞) * ENNReal.ofReal (capInt ^ 2)
              + ((bdSet.card : ℝ≥0∞) + (badInt.card : ℝ≥0∞)) * ENNReal.ofReal ((2 * u) ^ 2) := by
                rw [add_assoc, add_mul]
          _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (capInt ^ 2)
              + ENNReal.ofReal ((3 / bMin) * (N : ℝ) + 3) * ENNReal.ofReal ((2 * u) ^ 2) := by
                gcongr
          _ = ENNReal.ofReal ((capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2) * (N : ℝ) + 3 * (2 * u) ^ 2) := by
                rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
                  ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
          _ = ENNReal.ofReal (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2) * (N : ℝ≥0∞)
              + ENNReal.ofReal (3 * (2 * u) ^ 2) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      have hR_ne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ,
              (if (w.speaker r).out k < T then paceChangeSq (σ.plays w lookahead) r k else 0)
            ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (ENNReal.ofReal (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
                  * (∑' k : ℕ, if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
                + ENNReal.ofReal (3 * (2 * u) ^ 2)) :=
              mul_le_mul_right (Finset.sum_le_sum fun r _ => hspk r) _
          _ = ENNReal.ofReal (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
                * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ,
                    if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
              + ENNReal.ofReal (3 * (2 * u) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
              congr 1
              · ring
              · rw [← mul_assoc, ENNReal.inv_mul_cancel hR_ne hR_top, one_mul]
  refine hsplit.trans ?_
  have h1 := mul_le_mul_right hpace (ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate)))
  rw [mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) dep.rate_pos.le) (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) dep.rate_pos.le) (Real.exp_pos _).le)] at h1
  have h6eq : 2 * dep.rate * Real.exp (5 * maxClockLogRate) * (3 * (2 * u) ^ 2)
      = 6 * dep.rate * Real.exp (5 * maxClockLogRate) * (2 * u) ^ 2 := by ring
  rw [h6eq] at h1
  have hcomb : ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate))
          * w.accruedOutputs (paceChangeSq (σ.plays w lookahead)) T
        + ENNReal.ofReal (200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
            * maxDevWanderLipSq dep θ / dep.rate)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
      ≤ ENNReal.ofReal (2 * dep.rate * Real.exp (5 * maxClockLogRate)
              * (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
            + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep θ / dep.rate)
          * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
        + ENNReal.ofReal (6 * dep.rate * Real.exp (5 * maxClockLogRate) * (2 * u) ^ 2) := by
    refine (add_le_add h1 le_rfl).trans_eq ?_
    have hnn1 : 0 ≤ 2 * dep.rate * Real.exp (5 * maxClockLogRate)
        * (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) dep.rate_pos.le) (Real.exp_pos _).le)
        (add_nonneg (sq_nonneg _) (by positivity))
    rw [add_right_comm, ← add_mul, ← ENNReal.ofReal_add hnn1
      (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Real.exp_pos _).le) (maxDevWanderLipSq_nonneg dep θ)) dep.rate_pos.le)]
  exact hcomb

end DeterministicRoughnessBound

/-! ## Section 4: Deterministic Coupled 6-Weight Empirical-Bayes + ERM Optimality Inequality -/

section BayesErmOptimality

variable [DecidableEq H]

private theorem foldl_argmin_le {α : Type*} (score : α → ℝ) :
    ∀ (xs : List α) (init : α × ℝ),
      init.2 = score init.1 →
      let res := xs.foldl (fun best a =>
        let v := score a
        if AlgScalar.lt v best.2 then (a, v) else best) init
      res.2 = score res.1 ∧ res.2 ≤ init.2 ∧ ∀ a ∈ xs, res.2 ≤ score a
  | [], init, hinit => ⟨hinit, le_rfl, fun _ h => by cases h⟩
  | a :: xs, init, hinit => by
      dsimp only [List.foldl_cons]
      by_cases hlt : score a < init.2
      · have hltB : AlgScalar.lt (score a) init.2 = true := decide_eq_true hlt
        simp only [hltB, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := foldl_argmin_le score xs (a, score a) rfl
        refine ⟨h1, h2.trans hlt.le, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact h2
        · exact h3 x htl
      · have hltB : AlgScalar.lt (score a) init.2 = false := decide_eq_false hlt
        simp only [hltB, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := foldl_argmin_le score xs init hinit
        refine ⟨h1, h2, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact h2.trans (not_lt.mp hlt)
        · exact h3 x htl

theorem foldl_sum_finRange {f : Fin R → ℝ} :
    (List.finRange R).foldl (fun acc r => sAdd acc (f r)) s0 = ∑ r : Fin R, f r := by
  have hgen : ∀ (xs : List (Fin R)) (init : ℝ),
      xs.foldl (fun acc r => acc + f r) init = init + (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        ring
  change (List.finRange R).foldl (fun acc r => acc + f r) 0 = _
  rw [hgen, zero_add, Fin.sum_univ_def]

/-- The selected index is admissible and attains the least price on the whole grid. -/
theorem cheapestCap_spec (g : ℕ) (cost : ℕ → ℝ) :
    let t := cheapestCap g cost
    t.1 ≤ g ∧ t.2 = cost t.1 ∧ ∀ j ≤ g, t.2 ≤ cost j := by
  have h := foldl_argmin_le cost (List.range (g+1)) (0, cost 0) rfl
  refine ⟨?_, h.1, fun j hj => h.2.2 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  clear h
  induction g with
  | zero =>
    change (if AlgScalar.lt (cost 0) (cost 0) then (0, cost 0) else (0, cost 0)).1 ≤ (0 : ℕ)
    split <;> exact le_rfl
  | succ g ih =>
    unfold cheapestCap
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

omit [DecidableEq H] in
/-- The chosen levels come from the supplied index map. Their joint
cost beats every combination of input indices and grid anchor. The map
need not be injective or monotone. -/
theorem chooseIndexedLevels_minimum (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (q : Fin R → List ℝ) (tgt : ℝ) (idx : Fin R → ℕ → ℕ) (hs : 0 ≤ p.weights.sync) :
    let g := max 1 p.knobs.latGrid
    let pt := gridPoint g p.knobs.maxLat
    let w := p.weights
    let pen := w.missed * cfg.rate + w.discontinuities * (cfg.rate / cfg.capBlock)
    let x := chooseIndexedLevels cfg p q tgt idx
    ∃ m ≤ g, ∃ j : Fin R → ℕ, (∀ r, x r = pt (idx r (j r)) ∧ j r ≤ g) ∧
      ∀ a ≤ g, ∀ k : Fin R → ℕ, (∀ r, k r ≤ g) →
        ∑ r, (w.sync * (x r - pt m) ^ 2 + w.latency * x r +
          w.tracking * (x r - tgt) ^ 2 + pen * (q r).getD (idx r (j r)) 1) ≤
        ∑ r, (w.sync * (pt (idx r (k r)) - pt a) ^ 2 + w.latency * pt (idx r (k r)) +
          w.tracking * (pt (idx r (k r)) - tgt) ^ 2 + pen * (q r).getD (idx r (k r)) 1) := by
  intro g pt w pen x
  let cost := fun (r : Fin R) (y : ℝ) (i : ℕ) =>
    let l := pt (idx r i)
    (w.sync * ((l-y) * (l-y)) + (w.latency * l + w.tracking * ((l-tgt) * (l-tgt)))) +
      pen * (q r).getD (idx r i) 1
  let best := fun r y => cheapestCap g (cost r y)
  have eq (r y i) : cost r y i =
      w.sync * (pt (idx r i) - y) ^ 2 + w.latency * pt (idx r i) +
        w.tracking * (pt (idx r i) - tgt) ^ 2 + pen * (q r).getD (idx r i) 1 := by
    simp only [cost, pow_two, add_assoc]
  by_cases hz : w.sync ≤ 0
  · have he : AlgScalar.le p.weights.sync s0 = true := decide_eq_true hz
    have hx (r) : x r = pt (idx r (best r 0).1) := by
      unfold x chooseIndexedLevels
      dsimp only
      rw [he]
      rfl
    refine ⟨0, Nat.zero_le _, fun r => (best r 0).1,
      fun r => ⟨hx r, (cheapestCap_spec g (cost r 0)).1⟩, ?_⟩
    intro a ha k hk
    refine Finset.sum_le_sum fun r _ => ?_
    obtain ⟨_,e,h⟩ := cheapestCap_spec g (cost r 0)
    have h' := e.symm.trans_le (h _ (hk r))
    rw [eq,eq] at h'
    rw [hx]
    simpa only [le_antisymm hz hs, zero_mul] using h'
  let anchor := fun m => (List.finRange R).foldl (fun z r => sAdd z (best r (pt m)).2) s0
  let b := cheapestCap g anchor
  obtain ⟨hm,em,hmin⟩ := cheapestCap_spec g anchor
  have hx (r) : x r = pt (idx r (best r (pt b.1)).1) := by
    have he : AlgScalar.le p.weights.sync s0 = false := decide_eq_false hz
    unfold x chooseIndexedLevels
    dsimp only
    rw [he]
    rfl
  refine ⟨b.1, hm, fun r => (best r (pt b.1)).1,
    fun r => ⟨hx r, (cheapestCap_spec g (cost r (pt b.1))).1⟩, ?_⟩
  intro a ha k hk
  have h : anchor b.1 ≤ anchor a := em.symm.trans_le (hmin a ha)
  dsimp only [anchor] at h
  rw [foldl_sum_finRange, foldl_sum_finRange] at h
  refine le_trans (le_trans ?_ h) ?_
  · refine Finset.sum_le_sum fun r _ => ?_
    rw [hx, ← eq]
    exact (cheapestCap_spec g (cost r (pt b.1))).2.1.ge
  · refine Finset.sum_le_sum fun r _ => ?_
    rw [← eq]
    exact (cheapestCap_spec g (cost r (pt a))).2.2 _ (hk r)

/-- Compare the forecast to a single common deadline. -/
theorem chooseBayesErm_total_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ)
    {j₀ : ℕ} (hj₀ : j₀ ≤ max 1 p.knobs.latGrid)
    (hws : 0 ≤ p.weights.sync) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let blkRate := cfg.rate / (cfg.capBlock : ℝ)
    let missPen := w.missed * cfg.rate + w.discontinuities * blkRate
    let probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    let L_hat := chooseBayesErm cfg p edges tgtLat winStats
    let L₀ := gridPoint gN kn.maxLat j₀
    ∃ (LmStar : ℝ) (jStar : Fin R → ℕ),
      (∀ r, L_hat r = gridPoint gN kn.maxLat (jStar r) ∧ jStar r ≤ gN)
      ∧ ∑ r : Fin R, (w.sync * (L_hat r - LmStar) ^ 2 + w.latency * L_hat r
            + w.tracking * (L_hat r - tgtLat) ^ 2 + missPen * (probTab r).getD (jStar r) 1)
          ≤ ∑ r : Fin R, (w.latency * L₀ + w.tracking * (L₀ - tgtLat) ^ 2
              + missPen * (probTab r).getD j₀ 1) := by
  intro kn w gN blkRate missPen probTab L_hat L₀
  obtain ⟨m,_,j,hj,h⟩ :=
    chooseIndexedLevels_minimum cfg p probTab tgtLat (fun _ i => i) hws
  refine ⟨gridPoint gN kn.maxLat m, j, hj, ?_⟩
  have e := h j₀ hj₀ (fun _ => j₀) (fun _ => hj₀)
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] at e
  exact e

/-- `gridFloorIdx` is a left inverse to `gridPoint` on `j ≤ max 1 latGrid` for any `0 < maxLat`. -/
theorem gridFloorIdx_gridPoint {latGrid j : ℕ} {maxLat : ℝ}
    (hmax : 0 < maxLat) (hj : j ≤ max 1 latGrid) :
    gridFloorIdx (max 1 latGrid) maxLat (gridPoint (max 1 latGrid) maxLat j) = j := by
  set gN := max 1 latGrid
  have hgN_pos : (0 : ℝ) < (gN : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 latGrid))
  have hgN_eq : max 1 gN = gN := max_eq_right (le_max_left 1 latGrid)
  have hgp_eq : ∀ k, gridPoint gN maxLat k = maxLat * ((k : ℝ) / (gN : ℝ)) ^ 2 := fun k => by
    unfold gridPoint; rw [hgN_eq]; change maxLat * (((k : ℝ) / (gN : ℝ)) * ((k : ℝ) / (gN : ℝ))) = _; ring
  have hgp_le_max : gridPoint gN maxLat j ≤ maxLat := by
    rw [hgp_eq]
    have hfrac : (j : ℝ) / (gN : ℝ) ≤ 1 := (div_le_one hgN_pos).mpr (Nat.cast_le.mpr hj)
    have hnn : 0 ≤ (j : ℝ) / (gN : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
    have hsq : ((j : ℝ) / (gN : ℝ)) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hbuck : gridBucket gN maxLat (gridPoint gN maxLat j) = j := by
    unfold gridBucket; rw [hgN_eq]
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : gridPoint gN maxLat 0 = 0 := by rw [hgp_eq]; simp
      have hle0 : AlgScalar.le (gridPoint gN maxLat 0) (s0 : ℝ) = true := by
        rw [h0]; exact decide_eq_true le_rfl
      simp only [hle0, ↓reduceIte]
    · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hgp_pos : 0 < gridPoint gN maxLat j := by
        rw [hgp_eq]; positivity
      have hle0 : AlgScalar.le (gridPoint gN maxLat j) (s0 : ℝ) = false :=
        decide_eq_false (not_le.mpr hgp_pos)
      have hlt_max : AlgScalar.lt maxLat (gridPoint gN maxLat j) = false :=
        decide_eq_false (not_lt.mpr hgp_le_max)
      simp only [hle0, hlt_max, Bool.false_eq_true, ↓reduceIte]
      have hfrac_eq : AlgScalar.sqrt (sDiv (gridPoint gN maxLat j) maxLat) = (j : ℝ) / (gN : ℝ) := by
        change Real.sqrt (gridPoint gN maxLat j / maxLat) = _
        rw [hgp_eq, mul_div_cancel_left₀ _ (ne_of_gt hmax)]
        exact Real.sqrt_sq (div_nonneg hj_pos.le hgN_pos.le)
      have hraw : AlgScalar.floorNat (sMul (AlgScalar.sqrt (sDiv (gridPoint gN maxLat j) maxLat))
          (AlgScalar.ofNat gN)) = j := by
        rw [hfrac_eq]
        change Int.toNat ⌊((j : ℝ) / (gN : ℝ)) * (gN : ℝ)⌋ = j
        rw [div_mul_cancel₀ _ (ne_of_gt hgN_pos), Int.floor_natCast]
        rfl
      rw [hraw]
      have hle_self : AlgScalar.le (gridPoint gN maxLat j) (gridPoint gN maxLat j) = true :=
        decide_eq_true le_rfl
      simp only [hle_self, ↓reduceIte, Nat.min_eq_right hj]
  unfold gridFloorIdx
  dsimp only
  rw [hgN_eq, hbuck, Nat.min_eq_right hj]
  have hle_self : AlgScalar.le (gridPoint gN maxLat j) (gridPoint gN maxLat j) = true :=
    decide_eq_true le_rfl
  simp only [hle_self, ↓reduceIte]

/-- Algebraic variance minimization: for any vector `f : Fin R → ℝ` and any reference `m : ℝ`,
the sample mean minimizes `∑ r, (f r - m)^2`. -/
private theorem sum_sq_sub_mean_le {R : ℕ} (f : Fin R → ℝ) (m : ℝ) :
    let meanL : ℝ := if R = 0 then 0 else (∑ r : Fin R, f r) / (R : ℝ)
    ∑ r : Fin R, (f r - meanL) ^ 2 ≤ ∑ r : Fin R, (f r - m) ^ 2 := by
  intro meanL
  by_cases hR : R = 0
  · subst hR; simp
  · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    have hmean : meanL = (∑ r : Fin R, f r) / (R : ℝ) :=
      ite_eq_right_iff.mpr fun h => absurd h hR
    have hsum_zero : ∑ r : Fin R, (f r - meanL) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hmean, mul_div_cancel₀ _ (ne_of_gt hR_pos), sub_self]
    have hexpand : ∑ r : Fin R, (f r - m) ^ 2
        = ∑ r : Fin R, (f r - meanL) ^ 2 + (R : ℝ) * (meanL - m) ^ 2 := by
      have hterm : ∀ r : Fin R,
          (f r - m) ^ 2 = (f r - meanL) ^ 2 + 2 * (meanL - m) * (f r - meanL) + (meanL - m) ^ 2 :=
        fun r => by ring
      calc ∑ r : Fin R, (f r - m) ^ 2
          = ∑ r : Fin R, ((f r - meanL) ^ 2 + 2 * (meanL - m) * (f r - meanL) + (meanL - m) ^ 2) :=
            Finset.sum_congr rfl fun r _ => hterm r
        _ = ∑ r : Fin R, (f r - meanL) ^ 2
            + 2 * (meanL - m) * (∑ r : Fin R, (f r - meanL))
            + ∑ _r : Fin R, (meanL - m) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ r : Fin R, (f r - meanL) ^ 2 + (R : ℝ) * (meanL - m) ^ 2 := by
            rw [hsum_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hnn : 0 ≤ (R : ℝ) * (meanL - m) ^ 2 := by positivity
    linarith

omit [DecidableEq H] in
theorem bufferCost_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (next : Fin R → ℝ) :
    bufferCost cfg p prev next = (p.weights.missed * cfg.rate / p.knobs.ermRoundDur) *
      ∑ r, max 0 (next r - assocGet prev r 0) := by
  unfold bufferCost
  rw [foldl_sum_finRange]
  change (p.weights.missed * cfg.rate) * ((∑ r, max 0 (next r - assocGet prev r 0)) /
    p.knobs.ermRoundDur) = _
  ring

omit [DecidableEq H] in
/-- The trigger compares the per-second price of a transition with
the speed allowance. A decrease on another speaker earns no credit. -/
theorem jumpThreshold_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (next : Fin R → ℝ) :
    let speed := (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound
    jumpThreshold cfg p prev next =
      max (if allowDownwardJump cfg p then speed else min speed (bufferCost cfg p prev next))
        (transitionPrice cfg p prev next) + retentionPrice cfg p prev next := by
  have he : (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound =
      ((max 1 R : ℕ) : ℝ) * (p.weights.missed * (cfg.rate * p.knobs.speedBound)) := by
    push_cast
    ring
  dsimp only
  simp only [he]
  rfl

omit [DecidableEq H] in
theorem initialShare_bounds [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    0 ≤ initialShare cfg p ∧ initialShare cfg p ≤ 1 := by
  dsimp only [initialShare]
  split
  · exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
  exact ⟨zero_le_one, le_rfl⟩

omit [DecidableEq H] in
theorem startupShare_bounds [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    0 ≤ startupShare cfg p ∧ startupShare cfg p ≤ 1 := by
  obtain ⟨hl,hu⟩ := initialShare_bounds cfg p
  exact ⟨le_max_of_le_left hl, max_le hu (min_le_left ..)⟩

omit [DecidableEq H] in
theorem bufferCost_mono (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) {x y : Fin R → ℝ}
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) (h : ∀ r, x r ≤ y r) :
    bufferCost cfg p prev x ≤ bufferCost cfg p prev y := by
  rw [bufferCost_eq, bufferCost_eq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ =>
    max_le_max le_rfl (sub_le_sub (h r) le_rfl)) hp

omit [DecidableEq H] in
private theorem transitionPrice_mix [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    transitionPrice cfg p prev x = initialShare cfg p * bufferCost cfg p prev x +
      (1 - initialShare cfg p) * bufferCost cfg p prev (fun r => x r - discountRoom p) := by
  let beyond := bufferCost cfg p prev (fun r => x r - discountRoom p)
  change beyond + initialShare cfg p * (bufferCost cfg p prev x - beyond) =
    _ + _ * beyond
  ring

omit [DecidableEq H] in
/-- If speed correction can consume the smooth range in one round,
every delay increase pays its full nominal cost. -/
theorem transitionPrice_eq_full [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (h : smoothRoom p ≤ p.knobs.speedBound * p.knobs.ermRoundDur) :
    transitionPrice cfg p prev x = bufferCost cfg p prev x := by
  have he : discountRoom p = 0 := max_eq_left (sub_nonpos.mpr h)
  rw [transitionPrice_mix, he]
  simp only [sub_zero]
  ring

omit [DecidableEq H] in
/-- The one-round price applies to every second outside the reserved range. -/
theorem transitionPrice_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    let a := initialShare cfg p
    transitionPrice cfg p prev x = (p.weights.missed * cfg.rate / p.knobs.ermRoundDur) *
      ∑ r, (a * max 0 (x r - assocGet prev r 0) +
        (1-a) * max 0 (x r - assocGet prev r 0 - discountRoom p)) := by
  intro a
  rw [transitionPrice_mix]
  rw [bufferCost_eq, bufferCost_eq, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp_rw [sub_right_comm (x _) (discountRoom p)]
  ring

omit [DecidableEq H] in
theorem transitionPrice_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    0 ≤ transitionPrice cfg p prev x := by
  obtain ⟨h0,h1⟩ := initialShare_bounds cfg p
  rw [transitionPrice_eq]
  exact mul_nonneg hp (sum_nonneg fun _ _ => add_nonneg
    (mul_nonneg h0 (le_max_left ..)) (mul_nonneg (sub_nonneg.mpr h1) (le_max_left ..)))

omit [DecidableEq H] in
theorem transitionPrice_mono [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) {x y : Fin R → ℝ}
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) (h : ∀ r, x r ≤ y r) :
    transitionPrice cfg p prev x ≤ transitionPrice cfg p prev y := by
  obtain ⟨h0,h1⟩ := initialShare_bounds cfg p
  rw [transitionPrice_mix, transitionPrice_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (bufferCost_mono cfg p prev hp h) h0)
    (mul_le_mul_of_nonneg_left (bufferCost_mono cfg p prev hp
      (fun r => sub_le_sub (h r) le_rfl)) (sub_nonneg.mpr h1))

private theorem sum_retention_range (f : ℕ → ℝ) (n : ℕ) :
    (List.range n).foldl (fun a i => sAdd a (f i)) s0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rw [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    rfl

omit [DecidableEq H] in
/-- Reserve for the next window of revisions exactly, followed by the capped
descent price. No cost here is an observed playback cost. -/
theorem retentionReserve_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    retentionReserve cfg p prev x =
      if allowDownwardJump cfg p ∨ bufferCost cfg p prev x ≤ 0 then 0
      else ∑ r, ((∑ i ∈ Finset.range (max 1 p.knobs.ermWindow),
        let z := retainedRise p (x r - assocGet prev r 0) (i+1)
        z * (max 0 p.weights.latency + max 0 p.weights.tracking * z)) +
          beyondWindow cfg p (x r - assocGet prev r 0)) := by
  have he : AlgScalar.lt s0 (bufferCost cfg p prev x) = false ↔
      bufferCost cfg p prev x ≤ 0 := decide_eq_false_iff_not.trans not_lt
  unfold retentionReserve
  simp only [Bool.or_eq_true, Bool.not_eq_true', he]
  split
  · rfl
  rw [foldl_sum_finRange]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg (fun a => a + beyondWindow cfg p (x r - assocGet prev r 0))
    (sum_retention_range _ _)

omit [DecidableEq H] in
theorem retentionReserve_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) : 0 ≤ retentionReserve cfg p prev x := by
  rw [retentionReserve_eq]
  split
  · exact le_rfl
  refine Finset.sum_nonneg fun r _ => add_nonneg ?_ (beyondWindow_nonneg cfg p _)
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_left ..)
    (add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (le_max_left ..)))

omit [DecidableEq H] in
theorem retentionReserve_mono [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) {x y : Fin R → ℝ}
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) (h : ∀ r, x r ≤ y r) :
    retentionReserve cfg p prev x ≤ retentionReserve cfg p prev y := by
  rw [retentionReserve_eq cfg p prev x]
  split
  · exact retentionReserve_nonneg ..
  next hc =>
    have hy : ¬ (allowDownwardJump cfg p ∨ bufferCost cfg p prev y ≤ 0) :=
      fun h' => hc (h'.imp_right ((bufferCost_mono cfg p prev hp h).trans ·))
    rw [retentionReserve_eq, ite_eq_right hy]
    refine Finset.sum_le_sum fun r _ => add_le_add (Finset.sum_le_sum fun i _ => ?_)
      (beyondWindow_mono cfg p (sub_le_sub (h r) le_rfl))
    have hz : retainedRise p (x r - assocGet prev r 0) (i+1) ≤
        retainedRise p (y r - assocGet prev r 0) (i+1) :=
      max_le_max le_rfl (sub_le_sub (sub_le_sub (h r) le_rfl) le_rfl)
    exact mul_le_mul hz (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (le_max_left ..)))
      (add_nonneg (le_max_left ..) (mul_nonneg (le_max_left ..) (le_max_left ..))) (le_max_left ..)

omit [DecidableEq H] in
theorem retentionShare_bounds [WorldPrior ℝ] (p : DerivedParams ℝ) :
    0 ≤ retentionShare p ∧ retentionShare p ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (sub_le_self _ (Real.exp_pos _).le)⟩

omit [DecidableEq H] in
theorem retentionPrice_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    retentionPrice cfg p prev x = retentionShare p * retentionReserve cfg p prev x := rfl

omit [DecidableEq H] in
theorem retentionPrice_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) : 0 ≤ retentionPrice cfg p prev x :=
  mul_nonneg (retentionShare_bounds p).1 (retentionReserve_nonneg cfg p prev x)

omit [DecidableEq H] in
theorem retentionPrice_mono [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) {x y : Fin R → ℝ}
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) (h : ∀ r, x r ≤ y r) :
    retentionPrice cfg p prev x ≤ retentionPrice cfg p prev y :=
  mul_le_mul_of_nonneg_left (retentionReserve_mono cfg p prev hp h) (retentionShare_bounds p).1

omit [DecidableEq H] in
/-- Under continuous descent the trigger costs at most one round of
fill plus the residual delay price. Abrupt descent can discard audio
even with no rises. -/
theorem jumpThreshold_le_fill [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    let speed := (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound
    let fill := bufferCost cfg p prev x
    jumpThreshold cfg p prev x ≤
      (if allowDownwardJump cfg p then max speed fill else fill) + retentionPrice cfg p prev x := by
  have hle : transitionPrice cfg p prev x ≤ bufferCost cfg p prev x := by
    rw [transitionPrice_mix]
    have h := bufferCost_mono cfg p prev hp (x := fun r => x r - discountRoom p)
      (y := x) (fun _ => sub_le_self _ (le_max_left ..))
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr (initialShare_bounds cfg p).2))).trans_eq ?_
    ring
  rw [jumpThreshold_eq]
  refine add_le_add ?_ le_rfl
  split
  · exact max_le_max le_rfl hle
  · exact max_le (min_le_right ..) hle

omit [DecidableEq H] in
theorem openingShare_bounds [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (renewal : ℝ) :
    0 ≤ openingShare cfg p renewal ∧ openingShare cfg p renewal ≤ 1 :=
  ⟨le_max_of_le_left (startupShare_bounds cfg p).1,
    max_le (startupShare_bounds cfg p).2 (min_le_left ..)⟩

/-- A handover deadline can force a decision before the last reply.
Such a timeout supplies no evidence for a higher filling price. -/
theorem openingShare_missing [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (he : speakerEdgesKnown cfg edges = false) :
    openingShare cfg p (probeRenewal cfg p edges) = startupShare cfg p := by
  unfold openingShare probeRenewal probeRenewalAt
  rw [he]
  exact max_eq_left ((min_le_right _ (0 : ℝ)).trans (startupShare_bounds cfg p).1)

/-- Even a stale estimate, an empty table or a nonpositive observation
cannot raise the charge above the undiscounted renewal price. -/
theorem probeRenewal_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) :
    probeRenewal cfg p edges ≤ max 0 (renewalShare p.knobs.ermRoundDur) := by
  let d := p.knobs.ermRoundDur
  unfold probeRenewal probeRenewalAt
  cases speakerEdgesKnown cfg edges
  · exact le_max_left ..
  let reference := probeReference cfg p
  let step := fun (t : ℝ) (e : H × AlgEdgeEst ℝ) => max t e.2.minRtt
  have hm : 0 < reference := lt_of_lt_of_le
    (show 0 < baseRttK (0 : ℝ) 0 0 from Real.exp_pos _) (le_max_left ..)
  have h (l : List (H × AlgEdgeEst ℝ)) (t : ℝ) : t ≤ l.foldl step t := by
    induction l generalizing t with
    | nil => exact le_rfl
    | cons e l ih => exact (le_max_left ..).trans (ih (step t e))
  have hslow := h edges reference
  have htime := hm.trans_le hslow
  refine (mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (renewalShare d))
    (div_nonneg hm.le htime.le)).trans ?_
  exact mul_le_of_le_one_right (le_max_left ..) ((div_le_one htime).mpr hslow)

omit [DecidableEq H] in
private theorem initialPrice_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (lv : Fin R → ℝ) : 0 ≤ initialPrice cfg p renewal prev lv := by
  unfold initialPrice
  split
  · exact mul_nonneg (openingShare_bounds cfg p renewal).1 (le_max_left ..)
  exact le_rfl

/-- The initial decision may trade forecast loss for less buffering.
Later rounds pay either the forgone forecast improvement or the
threshold for an accepted jump. The two charges cannot overlap. -/
def decisionHoldCharge [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ)) : ℝ :=
  let best := chooseBayesErm cfg p edges tgtLat winStats
  if prevLevels.isEmpty then initialPrice cfg p (probeRenewal cfg p edges) prevLevels best else
    let score := evalBayesErmScore cfg p
      (fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)) tgtLat
    let threshold := jumpThreshold cfg p prevLevels best
    let gain := score (previousGrid p prevLevels) - score best
    holdCharge threshold gain + acceptedPrice threshold gain

theorem decisionHoldCharge_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ)) :
    0 ≤ decisionHoldCharge cfg p edges tgtLat winStats prevLevels := by
  unfold decisionHoldCharge holdCharge acceptedPrice
  dsimp only
  split_ifs
  · exact initialPrice_nonneg ..
  · exact add_nonneg le_rfl (le_max_left ..)
  · exact add_nonneg (le_max_left ..) le_rfl

omit [DecidableEq H] in
theorem offerPrice_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best : Fin R → ℝ)
    (score : (Fin R → ℝ) → ℝ) (lv : Fin R → ℝ) :
    0 ≤ offerPrice cfg p renewal prev best score lv := by
  unfold offerPrice capFee
  split
  · exact le_max_left _ _
  unfold capPrice
  split
  · exact initialPrice_nonneg ..
  exact le_max_left _ _

omit [DecidableEq H] in
/-- The credit is the improvement after accounting for the initial fill
or the new switch price. The first search always covers every cap. -/
theorem refineLevels_spec [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best base : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ) :
    let x := refineLevels cfg p renewal prev best base score
    let incumbent := score base + proposalPrice cfg p renewal prev best base score
    0 ≤ x.2 ∧ score x.1 + x.2 ≤ incumbent ∧
      (x = (base, 0) ∨ score x.1 + offerPrice cfg p renewal prev best score x.1 + x.2 = incumbent) ∧
      (prev.isEmpty ∨ score best < incumbent → ∀ j ≤ max 1 p.knobs.latGrid,
        incumbent - x.2 ≤ capCost cfg p renewal prev best score j) := by
  let cost := capCost cfg p renewal prev best score
  let offer := cheapestCap (max 1 p.knobs.latGrid) cost
  have hspec := cheapestCap_spec (max 1 p.knobs.latGrid) cost
  let lv := cappedLevels p prev best offer.1
  let inc := score base + proposalPrice cfg p renewal prev best base score
  have he : offer.2 = score lv + offerPrice cfg p renewal prev best score lv := hspec.2.1
  have hc : 0 ≤ offerPrice cfg p renewal prev best score lv := by
    exact offerPrice_nonneg ..
  have hb : score base + 0 ≤ inc := by
    refine add_le_add le_rfl (show 0 ≤ proposalPrice cfg p renewal prev best base score from ?_)
    unfold proposalPrice acceptedPrice
    split_ifs
    · exact initialPrice_nonneg ..
    · exact le_max_left _ _
    · exact le_rfl
  dsimp only [refineLevels]
  split
  · split
    next h =>
      have hlt : offer.2 < inc := of_decide_eq_true h
      have hx : score lv + offerPrice cfg p renewal prev best score lv + (inc - offer.2)
          = inc := by rw [← he, add_sub_cancel]
      refine ⟨sub_nonneg.mpr hlt.le, ?_, Or.inr hx, fun _ j hj => ?_⟩
      · exact (add_le_add_left (le_add_of_nonneg_right hc) _).trans_eq hx
      · change inc - (inc - offer.2) ≤ cost j
        rw [sub_sub_cancel]
        exact hspec.2.2 j hj
    next h =>
      have hl : inc ≤ offer.2 := le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h))
      refine ⟨le_rfl, hb, Or.inl rfl, fun _ j hj => ?_⟩
      exact (sub_zero inc).le.trans (hl.trans (hspec.2.2 j hj))
  next h =>
    refine ⟨le_rfl, hb, Or.inl rfl, fun hl => ?_⟩
    apply False.elim
    apply h
    exact Bool.or_eq_true_iff.mpr (hl.imp_right (fun ht => decide_eq_true ht))

omit [DecidableEq H] in
/-- The first decision attains the lowest forecast plus amortized
buffer cost among all common caps and the uncapped command.
This statement concerns the information available at commitment. -/
theorem first_cap_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ) :
    let x := refineLevels cfg p renewal [] best best score
    let charge := fun lv => score lv + initialPrice cfg p renewal [] lv
    charge x.1 + x.2 = charge best ∧
      ∀ j ≤ max 1 p.knobs.latGrid, charge x.1 ≤ charge (cappedLevels p [] best j) := by
  intro x charge
  obtain ⟨_,_,he,hl⟩ := refineLevels_spec cfg p renewal [] best best score
  have hx : charge x.1 + x.2 = charge best := by
    rcases he with he | he
    · change x = (best,0) at he
      rw [he, add_zero]
    exact he
  refine ⟨hx,fun j hj => ?_⟩
  have heq : charge x.1 = charge best - x.2 := eq_sub_of_add_eq hx
  exact heq.le.trans (hl (Or.inl rfl) j hj)

/-- A strict forecast improvement with no buffer debit reaches the
continuous descent limiter, even if no intermediate grid point lies
within one step. The test is entirely on the sender's inputs. -/
theorem chooseLevelsHyst_gradual [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    prev.isEmpty = false → allowDownwardJump cfg p = false → bufferCost cfg p prev best = 0 →
    score best < score (previousGrid p prev) →
    chooseLevelsHyst cfg p edges tgt win prev = fun r => max (best r) (drainFloor p prev r) := by
  intro best score hn hd hf hg
  have ht := jumpThreshold_le_fill cfg p prev best hp
  dsimp only at ht
  have hz : retentionPrice cfg p prev best = 0 := by
    rw [retentionPrice_eq, retentionReserve_eq, ite_eq_left (Or.inr hf.le), mul_zero]
  rw [hd, ite_eq_right Bool.false_ne_true, hf, hz, add_zero] at ht
  have hlt : AlgScalar.lt (jumpThreshold cfg p prev best)
      (sSub (score (previousGrid p prev)) (score best)) = true :=
    decide_eq_true (lt_of_le_of_lt ht (sub_pos.mpr hg))
  have hb : chooseLevelsHystBase cfg p edges tgt win prev = best := by
    unfold best score at hlt
    simp only [chooseLevelsHystBase, hn, Bool.false_eq_true, ↓reduceIte, hlt, ite_self]
    rfl
  have hr : chooseLevelsHystRaw cfg p edges tgt win prev = best := by
    change (refineLevels cfg p (probeRenewal cfg p edges) prev best (chooseLevelsHystBase cfg p edges tgt win prev) score).1 = _
    rw [hb]
    have h : AlgScalar.lt (score best) (sAdd (score best) s0) = false :=
      decide_eq_false (by change ¬ score best < score best + 0; rw [add_zero]; exact lt_irrefl _)
    have hz : acceptedPrice (jumpThreshold cfg p prev best)
        (sSub (score (previousGrid p prev)) (score best)) = s0 := by
      unfold acceptedPrice
      rw [ite_eq_left hlt]
      exact max_eq_left ht
    simp only [refineLevels, proposalPrice, hn, Bool.false_eq_true, ↓reduceIte, hz, h, Bool.or_self]
  simp only [chooseLevelsHyst, hr, hn, hd, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The fallback step never scores worse than the previous grid command.
This also covers sub-bin commands and exact ties at the jump price. -/
theorem chooseLevelsHystBase_score_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ)) :
    let probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    let base := chooseLevelsHystBase cfg p edges tgtLat winStats prevLevels
    evalBayesErmScore cfg p probTab tgtLat base +
      proposalPrice cfg p (probeRenewal cfg p edges) prevLevels
        (chooseBayesErm cfg p edges tgtLat winStats) base (evalBayesErmScore cfg p probTab tgtLat)
      ≤ evalBayesErmScore cfg p probTab tgtLat (chooseBayesErm cfg p edges tgtLat winStats)
        + decisionHoldCharge cfg p edges tgtLat winStats prevLevels := by
  intro probTab base
  let best := chooseBayesErm cfg p edges tgtLat winStats
  let score := evalBayesErmScore cfg p probTab tgtLat
  let th := jumpThreshold cfg p prevLevels best
  let gain := score (previousGrid p prevLevels) - score best
  by_cases h1 : prevLevels.isEmpty = true
  · simp only [base, chooseLevelsHystBase, proposalPrice, decisionHoldCharge, h1, ↓reduceIte]
    exact le_rfl
  simp only [proposalPrice, decisionHoldCharge, ite_eq_right h1]
  change score base + acceptedPrice th gain ≤
    score best + (holdCharge th gain + acceptedPrice th gain)
  rw [← add_assoc]
  refine add_le_add_left ?_ _
  have hn : 0 ≤ holdCharge th gain := by
    unfold holdCharge
    split
    · exact le_rfl
    · exact le_max_left _ _
  have hold (h : ¬ AlgScalar.lt th gain = true) :
      score (previousGrid p prevLevels) ≤ score best + holdCharge th gain := by
    unfold holdCharge
    rw [ite_eq_right h]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  simp only [base, chooseLevelsHystBase, ite_eq_right h1]
  split_ifs with _ hj hstep
  · exact le_add_of_nonneg_right hn
  · exact le_add_of_nonneg_right hn
  · exact le_trans (of_decide_eq_true hstep) (hold hj)
  · exact hold hj

theorem chooseLevelsHystRaw_score_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ)) :
    let probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    evalBayesErmScore cfg p probTab tgtLat (chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels)
      ≤ evalBayesErmScore cfg p probTab tgtLat (chooseBayesErm cfg p edges tgtLat winStats)
        + decisionHoldCharge cfg p edges tgtLat winStats prevLevels := by
  intro probTab
  have hr := refineLevels_spec cfg p (probeRenewal cfg p edges) prevLevels (chooseBayesErm cfg p edges tgtLat winStats)
    (chooseLevelsHystBase cfg p edges tgtLat winStats prevLevels)
    (evalBayesErmScore cfg p probTab tgtLat)
  exact ((le_add_of_nonneg_right hr.1).trans hr.2.1).trans
    (chooseLevelsHystBase_score_le cfg p edges tgtLat winStats prevLevels)

private theorem foldl_min_spec (f : ℕ → ℝ) :
    ∀ (xs : List ℕ) (init : ℝ),
      (xs.foldl (fun best m => sMin best (f m)) init = init
        ∨ ∃ m ∈ xs, xs.foldl (fun best m => sMin best (f m)) init = f m)
      ∧ xs.foldl (fun best m => sMin best (f m)) init ≤ init
      ∧ ∀ m ∈ xs, xs.foldl (fun best m => sMin best (f m)) init ≤ f m
  | [], init => ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
  | x :: xs, init => by
      dsimp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := foldl_min_spec f xs (min init (f x))
      refine ⟨?_, h2.trans (min_le_left _ _), fun m hm => ?_⟩
      · rcases h1 with heq | ⟨m, hm, heq⟩
        · rcases min_cases init (f x) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact Or.inl (heq.trans hmin)
          · exact Or.inr ⟨x, List.mem_cons_self .., heq.trans hmin⟩
        · exact Or.inr ⟨m, List.mem_cons_of_mem x hm, heq⟩
      · rcases List.mem_cons.mp hm with rfl | htl
        · exact h2.trans (min_le_right _ _)
        · exact h3 m htl

/-- Every output of `chooseLevelsHystBase` lies strictly on the quadratic grid `G(0)..G(gN)`. -/
theorem chooseLevelsHystBase_grid_mem [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hws : 0 ≤ p.weights.sync) :
    let gN := max 1 p.knobs.latGrid
    ∃ jRaw : Fin R → ℕ, ∀ r : Fin R,
      chooseLevelsHystBase cfg p edges tgtLat winStats prevLevels r
        = gridPoint gN p.knobs.maxLat (jRaw r) ∧ jRaw r ≤ gN := by
  intro gN
  obtain ⟨_, jNew, hjNew, _⟩ :=
    chooseBayesErm_total_le cfg p edges tgtLat winStats (j₀ := 0) (Nat.zero_le _) hws
  have hfl_le : ∀ L : ℝ, gridFloorIdx gN p.knobs.maxLat L ≤ gN := fun L => by
    unfold gridFloorIdx
    dsimp only
    have hgN : max 1 gN = gN := max_eq_right (le_max_left 1 p.knobs.latGrid)
    rw [hgN]
    split_ifs <;> omega
  unfold chooseLevelsHystBase
  dsimp only
  split_ifs
  · exact ⟨jNew, hjNew⟩
  · exact ⟨jNew, hjNew⟩
  · exact ⟨jNew, hjNew⟩
  · refine ⟨fun r =>
      let Lold := previousGrid p prevLevels r
      let d := sSub (chooseBayesErm cfg p edges tgtLat winStats r) Lold
      let maxStep := sMin (smoothRoom p)
        (sMul (sMul (sQ 1 2) p.knobs.speedBound) p.knobs.ermRoundDur)
      if AlgScalar.lt maxStep (AlgScalar.abs d) then
        if AlgScalar.le s0 d then gridFloorIdx gN p.knobs.maxLat (sAdd Lold maxStep)
        else min gN (gridBucket gN p.knobs.maxLat (sSub Lold maxStep))
      else jNew r, fun r => ?_⟩
    dsimp only
    split_ifs
    · exact ⟨rfl, hfl_le _⟩
    · exact ⟨rfl, Nat.min_le_left _ _⟩
    · exact hjNew r
  · exact ⟨fun r => gridFloorIdx gN p.knobs.maxLat
        (sMax s0 (sMin (assocGet prevLevels r s0) p.knobs.maxLat)),
      fun r => ⟨rfl, hfl_le _⟩⟩

/-- A cap takes its value from the old grid, the optimum, or the cap itself. -/
theorem cappedLevels_grid_mem [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hws : 0 ≤ p.weights.sync) :
    let gN := max 1 p.knobs.latGrid
    let best := chooseBayesErm cfg p edges tgtLat winStats
    ∀ j ≤ gN, ∃ idx : Fin R → ℕ, ∀ r,
      cappedLevels p prevLevels best j r = gridPoint gN p.knobs.maxLat (idx r) ∧ idx r ≤ gN := by
  intro gN best
  obtain ⟨_, jNew, hjNew, _⟩ :=
    chooseBayesErm_total_le cfg p edges tgtLat winStats (j₀ := 0) (Nat.zero_le _) hws
  have hfl_le : ∀ L : ℝ, gridFloorIdx gN p.knobs.maxLat L ≤ gN := fun L => by
    unfold gridFloorIdx
    dsimp only
    have hgN : max 1 gN = gN := max_eq_right (le_max_left 1 p.knobs.latGrid)
    rw [hgN]
    split_ifs <;> omega
  intro j hj
  suffices h : ∀ r, ∃ i, cappedLevels p prevLevels best j r =
      gridPoint gN p.knobs.maxLat i ∧ i ≤ gN from Classical.axiomOfChoice h
  intro r
  change ∃ i, min (best r) (max (previousGrid p prevLevels r) (gridPoint gN p.knobs.maxLat j)) =
    gridPoint gN p.knobs.maxLat i ∧ i ≤ gN
  rcases min_cases (best r) (max (previousGrid p prevLevels r) (gridPoint gN p.knobs.maxLat j))
    with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]
    exact ⟨_, hjNew r⟩
  rw [hm]
  rcases max_cases (previousGrid p prevLevels r) (gridPoint gN p.knobs.maxLat j)
    with ⟨he, _⟩ | ⟨he, _⟩
  · exact ⟨_, he, hfl_le _⟩
  · exact ⟨j, he, hj⟩

/-- Every output of `chooseLevelsHystRaw` lies strictly on the quadratic grid `G(0)..G(gN)`. -/
theorem chooseLevelsHystRaw_grid_mem [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hws : 0 ≤ p.weights.sync) :
    let gN := max 1 p.knobs.latGrid
    ∃ jRaw : Fin R → ℕ, ∀ r : Fin R,
      chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels r
        = gridPoint gN p.knobs.maxLat (jRaw r) ∧ jRaw r ≤ gN := by
  intro gN
  obtain ⟨jBase, hjBase⟩ := chooseLevelsHystBase_grid_mem cfg p edges tgtLat winStats prevLevels hws
  have hcap := cappedLevels_grid_mem cfg p edges tgtLat winStats prevLevels hws
  unfold chooseLevelsHystRaw refineLevels
  dsimp only
  split_ifs
  · exact hcap _ (cheapestCap_spec _ _).1
  · exact ⟨jBase, hjBase⟩
  · exact ⟨jBase, hjBase⟩

theorem drain_grid_mono (p : DerivedParams ℝ) (h : 0 ≤ p.knobs.maxLat) :
    Monotone (gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat) := by
  intro i j hij
  unfold gridPoint
  let n := ((max 1 (max 1 p.knobs.latGrid) : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : (i : ℝ) / n ≤ (j : ℝ) / n := div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn
  exact mul_le_mul_of_nonneg_left (mul_le_mul hd hd (div_nonneg (Nat.cast_nonneg _) hn)
    (div_nonneg (Nat.cast_nonneg _) hn)) h

theorem drain_grid_bounds (p : DerivedParams ℝ) (h : 0 ≤ p.knobs.maxLat)
    {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    let g := max 1 p.knobs.latGrid
    0 ≤ gridPoint g p.knobs.maxLat j ∧ gridPoint g p.knobs.maxLat j ≤ p.knobs.maxLat := by
  intro g
  have hg : 0 < (g : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have he : max 1 g = g := max_eq_right (le_max_left _ _)
  have htop : gridPoint g p.knobs.maxLat g = p.knobs.maxLat := by
    unfold gridPoint
    rw [he]
    change p.knobs.maxLat * ((g / (g : ℝ)) * (g / (g : ℝ))) = _
    rw [div_self hg.ne', one_mul, mul_one]
  refine ⟨?_, (drain_grid_mono p h hj).trans_eq htop⟩
  unfold gridPoint
  rw [he]
  exact mul_nonneg h (mul_self_nonneg ((j : ℝ) / g))

/-- Coarse envelope for comparisons that must eliminate the forecast
altogether. The window bound uses the smaller decision-specific charge. -/
def holdCeiling [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  capPrice cfg p (max 0 (renewalShare p.knobs.ermRoundDur)) prev (fun _ => p.knobs.maxLat)

theorem decisionHoldCharge_le_cap [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ))
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) {top : Fin R → ℝ}
    (hlevels : ∀ r, chooseBayesErm cfg p edges tgtLat winStats r ≤ top r) :
    decisionHoldCharge cfg p edges tgtLat winStats prev ≤
      capPrice cfg p (max 0 (renewalShare p.knobs.ermRoundDur)) prev top := by
  have hbuf := bufferCost_mono cfg p prev hp hlevels
  have htop : jumpThreshold cfg p prev (chooseBayesErm cfg p edges tgtLat winStats) ≤
      jumpThreshold cfg p prev top := by
    rw [jumpThreshold_eq, jumpThreshold_eq]
    refine add_le_add ?_ (retentionPrice_mono cfg p prev hp hlevels)
    refine max_le_max ?_ (transitionPrice_mono cfg p prev hp hlevels)
    split
    · exact le_rfl
    · exact min_le_min le_rfl hbuf
  unfold decisionHoldCharge holdCharge acceptedPrice capPrice initialPrice
  dsimp only
  split_ifs with _ h
  · have hshare := openingShare_bounds cfg p (max 0 (renewalShare p.knobs.ermRoundDur))
    exact mul_le_mul (max_le_max le_rfl (min_le_min le_rfl (probeRenewal_le cfg p edges)))
      (max_le_max le_rfl hbuf) (le_max_left ..) hshare.1
  · exact (zero_add _).le.trans (max_le_max le_rfl htop)
  · exact (add_zero _).le.trans (max_le_max le_rfl
      ((le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h))).trans htop))

theorem decisionHoldCharge_le_ceiling [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ))
    (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    decisionHoldCharge cfg p edges tgtLat winStats prev ≤ holdCeiling cfg p prev := by
  apply decisionHoldCharge_le_cap cfg p edges tgtLat winStats prev hp (top := fun _ => p.knobs.maxLat)
  obtain ⟨_, j, hj, _⟩ := chooseBayesErm_total_le cfg p edges tgtLat winStats
    (j₀ := 0) (Nat.zero_le _) hs
  intro r
  rw [(hj r).1]
  exact (drain_grid_bounds p hm (hj r).2).2

/-- The square-root lookup returns the greatest grid deadline no later
than the command. This includes both endpoints and exact bin boundaries. -/
theorem gridSnap_spec (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ p.knobs.maxLat) :
    let g := max 1 p.knobs.latGrid
    gridSnap p x ≤ x ∧ ∀ j, gridPoint g p.knobs.maxLat j ≤ x →
      gridPoint g p.knobs.maxLat j ≤ gridSnap p x := by
  intro g
  have hg : 0 < (g : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have he : max 1 g = g := max_eq_right (le_max_left _ _)
  let z := Real.sqrt (x / p.knobs.maxLat) * (g : ℝ)
  let k := ⌊z⌋₊
  let G := gridPoint g p.knobs.maxLat
  have hiff (i : ℕ) : G i ≤ x ↔ i ≤ k := by
    have hz : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) hg.le
    unfold G gridPoint
    rw [he]
    change p.knobs.maxLat * (((i : ℝ) / g) * ((i : ℝ) / g)) ≤ x ↔ i ≤ ⌊z⌋₊
    rw [Nat.le_floor_iff hz, ← div_le_iff₀ hg, Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) hg.le)
      (div_nonneg hx hm.le), le_div_iff₀ hm, sq, mul_comm p.knobs.maxLat]
  have hk : k ≤ g := by
    have hs : Real.sqrt (x / p.knobs.maxLat) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hm).mpr hu)
    exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) hg.le)).trans
      (mul_le_of_le_one_left hg.le hs))
  have hle : G k ≤ x := (hiff k).mpr le_rfl
  have hidx : gridFloorIdx g p.knobs.maxLat x = k := by
    unfold gridFloorIdx
    rw [he]
    dsimp only
    unfold gridBucket
    rw [he]
    by_cases h0 : x ≤ 0
    · have hz := le_antisymm h0 hx
      subst x
      have hzero : k = 0 := by simp [k, z]
      have hd : AlgScalar.le (0 : ℝ) s0 = true := decide_eq_true le_rfl
      simp only [hd, ↓reduceIte, Nat.min_zero, hzero]
      split <;> rfl
    have hd : AlgScalar.le x (s0 : ℝ) = false := decide_eq_false h0
    have hm' : AlgScalar.lt p.knobs.maxLat x = false := decide_eq_false (not_lt.mpr hu)
    have hr : AlgScalar.floorNat (sMul (AlgScalar.sqrt (sDiv x p.knobs.maxLat))
        (AlgScalar.ofNat g)) = k := Int.floor_toNat z
    simp only [hd, hm', Bool.false_eq_true, ↓reduceIte, hr]
    by_cases h : x ≤ G k
    · have h1 : AlgScalar.le x (G k) = true := decide_eq_true h
      have h2 : AlgScalar.le (G k) x = true := decide_eq_true hle
      rw [ite_eq_left h1, min_eq_right hk, min_eq_right hk, ite_eq_left h2]
    have h1 : AlgScalar.le x (G k) = false := decide_eq_false h
    have hk' : k + 1 ≤ g := Nat.succ_le_of_lt (lt_of_le_of_ne hk (by
      intro eq
      have ht : G g = p.knobs.maxLat := by
        unfold G gridPoint
        rw [he]
        change p.knobs.maxLat * ((g / (g : ℝ)) * (g / (g : ℝ))) = _
        rw [div_self hg.ne', one_mul, mul_one]
      exact h (eq.symm ▸ (show x ≤ G g from hu.trans_eq ht.symm))))
    have h2 : AlgScalar.le (G (k+1)) x = false :=
      decide_eq_false (fun heq => Nat.not_succ_le_self k ((hiff _).mp heq))
    rw [h1, ite_eq_right Bool.false_ne_true, min_eq_right hk', min_eq_right hk',
      h2, ite_eq_right Bool.false_ne_true, Nat.add_sub_cancel]
  change G (gridFloorIdx g p.knobs.maxLat x) ≤ x ∧ ∀ j, G j ≤ x →
    G j ≤ G (gridFloorIdx g p.knobs.maxLat x)
  rw [hidx]
  exact ⟨hle, fun j hj => drain_grid_mono p hm.le ((hiff j).mp hj)⟩

/-- The physical command is bounded even for a zero delay horizon. -/
theorem chooseLevelsHyst_bounds [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ))
    (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (r : Fin R) :
    let x := chooseLevelsHyst cfg p edges tgt win prev r
    0 ≤ x ∧ x ≤ p.knobs.maxLat := by
  obtain ⟨j, hj⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgt win prev hs
  unfold chooseLevelsHyst
  have h := drain_grid_bounds p hm (hj r).2
  split
  · rw [(hj r).1]; exact h
  · dsimp only
    rw [(hj r).1]
    exact ⟨le_max_of_le_left h.1, max_le h.2 (max_le hm (min_le_left _ _))⟩

/-- Grid representation used only to score delivery. It is the projection
of the actual command, never the command carried into the next round. -/
def chooseLevelsGrid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : Fin R → ℝ :=
  projectOffer cfg p prev (chooseLevelsHystRaw cfg p edges tgt win prev)

theorem chooseLevelsGrid_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ))
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (r : Fin R) :
    gridSnap p (chooseLevelsHyst cfg p edges tgt win prev r) =
      chooseLevelsGrid cfg p edges tgt win prev r := by
  obtain ⟨j, hj⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgt win prev hs
  let x := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r)
  have he : gridSnap p x = x := by
    unfold gridSnap x
    dsimp only
    rw [gridFloorIdx_gridPoint hm (hj r).2]
  unfold chooseLevelsGrid projectOffer chooseLevelsHyst
  split
  · rw [(hj r).1]; exact he
  · dsimp only
    rw [(hj r).1]
    let y := drainFloor p prev r
    have hy := gridSnap_spec p hm (x := y) (le_max_left _ _) (max_le hm.le (min_le_left _ _))
    change gridSnap p (max x y) = max x (gridSnap p y)
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (hy.2 (j r) h)]
    · rw [max_eq_left h, max_eq_left (hy.1.trans h), he]

theorem gridFloorIdx_bound (p : DerivedParams ℝ) (x : ℝ) :
    let g := max 1 p.knobs.latGrid
    gridFloorIdx g p.knobs.maxLat x ≤ g := by
  intro g
  unfold gridFloorIdx
  rw [show max 1 g = g from max_eq_right (le_max_left _ _)]
  dsimp only
  split
  · exact Nat.min_le_left _ _
  · exact (Nat.sub_le _ _).trans (Nat.min_le_left _ _)

omit [DecidableEq H] in
theorem projectOffer_grid_mem [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prevLevels : List (Fin R × ℝ)) (raw : Fin R → ℝ) {jRaw : Fin R → ℕ}
    (hjRaw : ∀ r, raw r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (jRaw r) ∧
      jRaw r ≤ max 1 p.knobs.latGrid) :
    let gN := max 1 p.knobs.latGrid
    ∃ j : Fin R → ℕ, ∀ r, projectOffer cfg p prevLevels raw r =
      gridPoint gN p.knobs.maxLat (j r) ∧ j r ≤ gN := by
  intro gN
  unfold projectOffer
  split_ifs
  · exact ⟨jRaw, hjRaw⟩
  · let jf (r : Fin R) := gridFloorIdx gN p.knobs.maxLat (drainFloor p prevLevels r)
    refine ⟨fun r => if raw r ≤ gridPoint gN p.knobs.maxLat (jf r)
      then jf r else jRaw r, fun r => ?_⟩
    dsimp only
    split
    next h => exact ⟨max_eq_right h, gridFloorIdx_bound p _⟩
    next h => exact ⟨(max_eq_left (le_of_not_ge h)).trans (hjRaw r).1, (hjRaw r).2⟩

/-- The actual conservative projection is on the latency grid. -/
theorem chooseLevelsGrid_grid_mem [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hws : 0 ≤ p.weights.sync) :
    let gN := max 1 p.knobs.latGrid
    ∃ jCh : Fin R → ℕ, ∀ r : Fin R,
      chooseLevelsGrid cfg p edges tgtLat winStats prevLevels r
        = gridPoint gN p.knobs.maxLat (jCh r) ∧ jCh r ≤ gN := by
  obtain ⟨_, hi⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgtLat winStats prevLevels hws
  exact projectOffer_grid_mem cfg p prevLevels _ hi

/-- Exact characterization of `evalBayesErmScore` on any grid vector `lv r = G(jLv r)`:
it equals the minimum over grid anchors `m ≤ gN` of the coupled 6-weight sum (with `m = 0` when
`w.sync ≤ 0`), and achieves that minimum at some `mStar ≤ gN`. -/
theorem evalBayesErmScore_grid_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (probTab : Fin R → List ℝ) (tgtLat : ℝ) {lv : Fin R → ℝ} {jLv : Fin R → ℕ}
    (hgrid : ∀ r, lv r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (jLv r)
      ∧ jLv r ≤ max 1 p.knobs.latGrid)
    (hmax : 0 < p.knobs.maxLat) (hws : 0 ≤ p.weights.sync) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let blkRate := cfg.rate / (cfg.capBlock : ℝ)
    let missPen := w.missed * cfg.rate + w.discontinuities * blkRate
    ∃ mStar ≤ gN,
      evalBayesErmScore cfg p probTab tgtLat lv
        = ∑ r : Fin R, (w.sync * (lv r - gridPoint gN kn.maxLat mStar) ^ 2
            + w.latency * lv r + w.tracking * (lv r - tgtLat) ^ 2
            + missPen * (probTab r).getD (jLv r) 1)
      ∧ ∀ m ≤ gN, evalBayesErmScore cfg p probTab tgtLat lv
          ≤ ∑ r : Fin R, (w.sync * (lv r - gridPoint gN kn.maxLat m) ^ 2
              + w.latency * lv r + w.tracking * (lv r - tgtLat) ^ 2
              + missPen * (probTab r).getD (jLv r) 1) := by
  intro kn w gN blkRate missPen
  let f (m : ℕ) : ℝ :=
    ∑ r : Fin R, (w.sync * (lv r - gridPoint gN kn.maxLat m) ^ 2
      + w.latency * lv r + w.tracking * (lv r - tgtLat) ^ 2
      + missPen * (probTab r).getD (jLv r) 1)
  have heval_at : ∀ Lm : ℝ,
      (List.finRange R).foldl (fun acc r =>
        sAdd acc (sAdd (sAdd (sMul p.weights.sync (sMul (sSub (lv r) Lm) (sSub (lv r) Lm)))
          (sAdd (sMul p.weights.latency (lv r))
            (sMul p.weights.tracking (sMul (sSub (lv r) tgtLat) (sSub (lv r) tgtLat)))))
          (sMul (sAdd (sMul p.weights.missed cfg.rate)
            (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock))))
            ((probTab r).getD (gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (lv r)) s1)))) s0
      = ∑ r : Fin R, (w.sync * (lv r - Lm) ^ 2 + w.latency * lv r
          + w.tracking * (lv r - tgtLat) ^ 2 + missPen * (probTab r).getD (jLv r) 1) := by
    intro Lm
    rw [foldl_sum_finRange]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hjfl : gridFloorIdx gN kn.maxLat (lv r) = jLv r := by
      rw [(hgrid r).1]; exact gridFloorIdx_gridPoint hmax (hgrid r).2
    change (w.sync * ((lv r - Lm) * (lv r - Lm))
      + (w.latency * lv r + w.tracking * ((lv r - tgtLat) * (lv r - tgtLat))))
      + missPen * (probTab r).getD (gridFloorIdx gN kn.maxLat (lv r)) 1 = _
    rw [hjfl]; ring
  unfold evalBayesErmScore
  dsimp only
  by_cases hws0 : w.sync ≤ 0
  · have hws_eq : w.sync = 0 := le_antisymm hws0 hws
    have hle : AlgScalar.le p.weights.sync s0 = true := decide_eq_true hws0
    simp only [hle, ↓reduceIte]
    refine ⟨0, Nat.zero_le _, ?_, fun m _ => ?_⟩
    · refine (heval_at s0).trans (Finset.sum_congr rfl fun r _ => ?_)
      simp [hws_eq]
    · refine (heval_at s0).trans_le (Finset.sum_le_sum fun r _ => ?_)
      simp [hws_eq]
  · have hle : AlgScalar.le p.weights.sync s0 = false := decide_eq_false hws0
    simp only [hle, Bool.false_eq_true, ↓reduceIte]
    have hfold_eq : (List.range (gN + 1)).foldl
        (fun best m => sMin best ((List.finRange R).foldl (fun acc r =>
          sAdd acc (sAdd (sAdd (sMul p.weights.sync
              (sMul (sSub (lv r) (gridPoint gN kn.maxLat m)) (sSub (lv r) (gridPoint gN kn.maxLat m))))
            (sAdd (sMul p.weights.latency (lv r))
              (sMul p.weights.tracking (sMul (sSub (lv r) tgtLat) (sSub (lv r) tgtLat)))))
            (sMul (forecastMissPrice cfg p)
              ((probTab r).getD (gridFloorIdx gN kn.maxLat (lv r)) s1)))) s0))
        ((List.finRange R).foldl (fun acc r =>
          sAdd acc (sAdd (sAdd (sMul p.weights.sync
              (sMul (sSub (lv r) (gridPoint gN kn.maxLat 0)) (sSub (lv r) (gridPoint gN kn.maxLat 0))))
            (sAdd (sMul p.weights.latency (lv r))
              (sMul p.weights.tracking (sMul (sSub (lv r) tgtLat) (sSub (lv r) tgtLat)))))
            (sMul (forecastMissPrice cfg p)
              ((probTab r).getD (gridFloorIdx gN kn.maxLat (lv r)) s1)))) s0)
        = (List.range (gN + 1)).foldl (fun best m => sMin best (f m)) (f 0) := by
      congr 1
      · funext best m; exact congrArg (sMin best) (heval_at (gridPoint gN kn.maxLat m))
      · exact heval_at (gridPoint gN kn.maxLat 0)
    rw [hfold_eq]
    obtain ⟨hmem, hle0, hle_all⟩ := foldl_min_spec f (List.range (gN + 1)) (f 0)
    rcases hmem with heq0 | ⟨m, hm, heqm⟩
    · exact ⟨0, Nat.zero_le _, heq0, fun m' hm' =>
        hle_all m' (List.mem_range.mpr (Nat.lt_succ_of_le hm'))⟩
    · exact ⟨m, Nat.lt_succ_iff.mp (List.mem_range.mp hm), heqm, fun m' hm' =>
        hle_all m' (List.mem_range.mpr (Nat.lt_succ_of_le hm'))⟩

/-- The optimizer is attained on the mapped grid. Evaluate its score
at the best sync anchor and compare it with any other mapped vector
at any grid anchor. -/
theorem chooseIndexedLevels_spec [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (q : Fin R → List ℝ) (tgt : ℝ) (idx : Fin R → ℕ → ℕ)
    (hi : ∀ r j, j ≤ max 1 p.knobs.latGrid → idx r j ≤ max 1 p.knobs.latGrid)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let g := max 1 p.knobs.latGrid
    let pt := gridPoint g p.knobs.maxLat
    let w := p.weights
    let pen := w.missed * cfg.rate + w.discontinuities * (cfg.rate / cfg.capBlock)
    let x := chooseIndexedLevels cfg p q tgt idx
    ∃ j : Fin R → ℕ, (∀ r, x r = pt (idx r (j r)) ∧ j r ≤ g) ∧
      ∀ a ≤ g, ∀ k : Fin R → ℕ, (∀ r, k r ≤ g) →
        evalBayesErmScore cfg p q tgt x ≤
        ∑ r, (w.sync * (pt (idx r (k r)) - pt a) ^ 2 + w.latency * pt (idx r (k r)) +
          w.tracking * (pt (idx r (k r)) - tgt) ^ 2 + pen * (q r).getD (idx r (k r)) 1) := by
  intro g pt w pen x
  obtain ⟨m,hmg,j,hj,h⟩ := chooseIndexedLevels_minimum cfg p q tgt idx hs
  have hg (r) : x r = pt (idx r (j r)) ∧ idx r (j r) ≤ g :=
    ⟨(hj r).1, hi _ _ (hj r).2⟩
  obtain ⟨_,_,_,e⟩ := evalBayesErmScore_grid_eq cfg p q tgt (jLv := fun r => idx r (j r)) hg hm hs
  exact ⟨j, hj, fun a ha k hk => (e m hmg).trans (h a ha k hk)⟩

omit [DecidableEq H] in
/-- Indexing before the search gives exactly the same conservative
grid command as applying the live sender's limiter to the raw levels. -/
theorem reachableIndex_grid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (hm : 0 < p.knobs.maxLat)
    (x : Fin R → ℝ) {j : Fin R → ℕ}
    (hx : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r) ∧
      j r ≤ max 1 p.knobs.latGrid) :
    let g := max 1 p.knobs.latGrid
    let idx := reachableIndex cfg p prev
    ∀ r, projectOffer cfg p prev x r = gridPoint g p.knobs.maxLat (idx r (j r)) ∧
      idx r (j r) ≤ g := by
  intro g idx r
  dsimp only [idx, reachableIndex, projectOffer]
  split
  · exact hx r
  · dsimp only
    rw [finRange_map_getD, (hx r).1]
    exact ⟨(drain_grid_mono p hm.le).map_max.symm, max_le (hx r).2 (gridFloorIdx_bound p _)⟩

/-- The coupled grid search works for any delivery table, including the
future receipt table used for a hindsight comparison. -/
theorem chooseTableLevels_le_any_grid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (probTab : Fin R → List ℝ) (tgtLat : ℝ)
    {m₀ : ℕ} (hm₀ : m₀ ≤ max 1 p.knobs.latGrid)
    {jCand : Fin R → ℕ} (hjCand : ∀ r, jCand r ≤ max 1 p.knobs.latGrid)
    (hmax : 0 < p.knobs.maxLat) (hws : 0 ≤ p.weights.sync) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let blkRate := cfg.rate / (cfg.capBlock : ℝ)
    let missPen := w.missed * cfg.rate + w.discontinuities * blkRate
    evalBayesErmScore cfg p probTab tgtLat (chooseTableLevels cfg p probTab tgtLat)
      ≤ ∑ r : Fin R, (w.sync * (gridPoint gN kn.maxLat (jCand r) - gridPoint gN kn.maxLat m₀) ^ 2
          + w.latency * gridPoint gN kn.maxLat (jCand r)
          + w.tracking * (gridPoint gN kn.maxLat (jCand r) - tgtLat) ^ 2
          + missPen * (probTab r).getD (jCand r) 1) := by
  intro kn w gN blkRate missPen
  obtain ⟨_,_,h⟩ := chooseIndexedLevels_spec cfg p probTab tgtLat
    (fun _ i => i) (fun _ _ hi => hi) hmax hws
  exact h _ hm₀ _ hjCand

/-- **Universal grid optimality of `chooseBayesErm` (`chooseBayesErm_le_any_grid`):**
for ANY grid anchor `m₀ ≤ gN` and ANY per-speaker grid vector `jCand : Fin R → ℕ` (`jCand r ≤ gN`),
`evalBayesErmScore (chooseBayesErm ...) ≤ ∑ r, spkCost r (G m₀) (jCand r)` (zero rounding loss!). -/
theorem chooseBayesErm_le_any_grid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ)
    {m₀ : ℕ} (hm₀ : m₀ ≤ max 1 p.knobs.latGrid)
    {jCand : Fin R → ℕ} (hjCand : ∀ r, jCand r ≤ max 1 p.knobs.latGrid)
    (hmax : 0 < p.knobs.maxLat) (hws : 0 ≤ p.weights.sync) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let blkRate := cfg.rate / (cfg.capBlock : ℝ)
    let missPen := w.missed * cfg.rate + w.discontinuities * blkRate
    let probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    evalBayesErmScore cfg p probTab tgtLat (chooseBayesErm cfg p edges tgtLat winStats)
      ≤ ∑ r : Fin R, (w.sync * (gridPoint gN kn.maxLat (jCand r) - gridPoint gN kn.maxLat m₀) ^ 2
          + w.latency * gridPoint gN kn.maxLat (jCand r)
          + w.tracking * (gridPoint gN kn.maxLat (jCand r) - tgtLat) ^ 2
          + missPen * (probTab r).getD (jCand r) 1) :=
  chooseTableLevels_le_any_grid cfg p
    (fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)) tgtLat hm₀ hjCand hmax hws

/-- Observed contribution to the miss probability, diluted by the model's
effective block count. Missing blocks remain in the numerator at every level. -/
def speakerEmpProbAt (prior : ℕ) (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  ((st.total - min st.total (∑ i ∈ Finset.range (j + 1), st.counts.getD i 0) : ℕ) : ℝ)
    / ((st.total + max 1 prior : ℕ) : ℝ)

/-- Weighted model contribution, including the cold start before delivery feedback. -/
def deliveryPredProbAt [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R)
    (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  deliveryPrediction cfg p edges r st j

/-- The forecast contribution to raw risk. A blocked receiver has no reports. -/
def modelMissRisk [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  if coldSyncBlocked cfg p edges r st then 1 else deliveryPredProbAt cfg p edges r st j

/-- The same timing credit applies to the empirical and model parts of the risk. -/
def gridShare (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ) (j : ℕ) : ℝ :=
  missPriceShare cfg p tgt (gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j)

def speakerEmpFactor (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (tgt : ℝ) (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  speakerEmpProbAt p.knobs.priorBlocks st j * gridShare cfg p tgt j

def modelMissFactor [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (r : Fin R)
    (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  modelMissRisk cfg p edges r st j * gridShare cfg p tgt j

theorem coldSyncBlocked_empty (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hb : coldSyncBlocked cfg p edges r st = true) : st.total = 0 := by
  simp only [coldSyncBlocked, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1

theorem speakerEmpProbAt_antitone (prior : ℕ) (st : AlgSpeakerStats ℝ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    speakerEmpProbAt prior st j₂ ≤ speakerEmpProbAt prior st j₁ := by
  unfold speakerEmpProbAt
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsum : ∑ i ∈ Finset.range (j₁ + 1), st.counts.getD i 0
      ≤ ∑ i ∈ Finset.range (j₂ + 1), st.counts.getD i 0 :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  exact_mod_cast Nat.sub_le_sub_left (min_le_min_left st.total hsum) st.total

theorem speakerMissRisk_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ) :
    speakerMissRisk cfg p edges r st = (List.range (max 1 p.knobs.latGrid + 1)).map fun j =>
      speakerEmpProbAt p.knobs.priorBlocks st j + modelMissRisk cfg p edges r st j := by
  by_cases hb : coldSyncBlocked cfg p edges r st = true
  · simp only [speakerMissRisk, modelMissRisk, hb, ↓reduceIte]
    apply List.ext_getElem
    · simp
    intro i hi _
    simp [speakerEmpProbAt, coldSyncBlocked_empty cfg p edges r st hb]
    rfl
  simp only [speakerMissRisk, modelMissRisk, hb]
  set gN := max 1 p.knobs.latGrid
  let pPredAt : ℕ → ℝ := deliveryPredProbAt cfg p edges r st
  have hfold : ∀ m : ℕ,
      let res := (List.range m).foldl (fun (acc : ℕ × List ℝ) k =>
        let cumLe := acc.1 + st.counts.getD k 0
        let pEmp := sDiv (AlgScalar.ofNat (st.total - min st.total cumLe))
          (AlgScalar.ofNat (st.total + max 1 p.knobs.priorBlocks))
        (cumLe, sAdd pEmp (pPredAt k) :: acc.2)) (0, [])
      res.1 = ∑ i ∈ Finset.range m, st.counts.getD i 0
      ∧ res.2.reverse = (List.range m).map fun k => speakerEmpProbAt p.knobs.priorBlocks st k + pPredAt k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        obtain ⟨ih1, ih2⟩ := ih
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [ih1, Finset.sum_range_succ, List.reverse_cons, ih2, List.map_append, List.map_singleton]
        refine ⟨rfl, ?_⟩
        congr 2
        have hemp_eq : (sDiv (AlgScalar.ofNat (st.total - min st.total
                (∑ i ∈ Finset.range m, st.counts.getD i 0 + st.counts.getD m 0)))
              (AlgScalar.ofNat (st.total + max 1 p.knobs.priorBlocks)) : ℝ)
              = speakerEmpProbAt p.knobs.priorBlocks st m := by
          unfold speakerEmpProbAt
          rw [Finset.sum_range_succ]
          rfl
        rw [hemp_eq]; rfl
  have hlist : speakerDeliveryForecast cfg p edges r st
      = (List.range (gN + 1)).map fun k => speakerEmpProbAt p.knobs.priorBlocks st k + pPredAt k := by
    have hspec := (hfold (gN + 1)).2
    have hmatch : ∀ a b : ℕ × List ℝ, a = b →
        (match a with | (_, pr) => pr.reverse) = b.2.reverse := by
      rintro ⟨_, _⟩ _ rfl; rfl
    unfold speakerDeliveryForecast
    refine (hmatch _ _ (congrArg (fun f => (List.range (gN + 1)).foldl f (0, [])) ?_)).trans hspec
    funext acc j
    rfl
  exact hlist

theorem speakerMissRisk_getD_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R)
    (st : AlgSpeakerStats ℝ) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    (speakerMissRisk cfg p edges r st).getD j 1 =
      speakerEmpProbAt p.knobs.priorBlocks st j + modelMissRisk cfg p edges r st j := by
  rw [speakerMissRisk_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hj)]
  rfl

omit [DecidableEq H] in
theorem priceMisses_getD (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (row : List ℝ) {j : ℕ} (hj : j < row.length) :
    (priceMisses cfg p tgt row).getD j 1 = row.getD j 1 * gridShare cfg p tgt j := by
  unfold priceMisses
  simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hj]
  rfl

theorem speakerMissFactor_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (r : Fin R)
    (st : AlgSpeakerStats ℝ) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    (speakerMissFactor cfg p edges tgt r st).getD j 1 =
      (speakerMissRisk cfg p edges r st).getD j 1 * gridShare cfg p tgt j := by
  apply priceMisses_getD
  rw [speakerMissRisk_eq, List.length_map, List.length_range]
  exact Nat.lt_succ_of_le hj

theorem speakerMissFactor_getD_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (r : Fin R)
    (st : AlgSpeakerStats ℝ) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    (speakerMissFactor cfg p edges tgt r st).getD j 1 =
      speakerEmpFactor cfg p tgt st j + modelMissFactor cfg p edges tgt r st j := by
  rw [speakerMissFactor_eq cfg p edges tgt r st hj, speakerMissRisk_getD_eq cfg p edges r st hj, add_mul]
  rfl

/-- Coarse full-range latency and tracking allowance. The actual
increment is bounded by the sum of the per-speaker `floorPrice` terms. -/
def downFloorSlack [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) : ℝ :=
  if allowDownwardJump cfg p then 0
  else (R : ℝ) * (p.weights.latency * p.knobs.maxLat + p.weights.tracking * p.knobs.maxLat ^ 2)

private theorem sigmoidK_bounds_real (x : ℝ) : 0 < (sigmoidK x : ℝ) ∧ (sigmoidK x : ℝ) < 1 := by
  unfold sigmoidK
  change 0 < 1 / (1 + Real.exp (-x)) ∧ 1 / (1 + Real.exp (-x)) < 1
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem softmaxLoad2K_bounds_real (a0 a1 : ℝ) (isSecond : Bool) :
    0 < (softmaxLoad2K a0 a1 isSecond : ℝ) ∧ (softmaxLoad2K a0 a1 isSecond : ℝ) < 1 := by
  unfold softmaxLoad2K
  have h0 : 0 < Real.exp a0 := Real.exp_pos a0
  have h1 : 0 < Real.exp a1 := Real.exp_pos a1
  cases isSecond
  · change 0 < Real.exp a0 / (1 + (Real.exp a0 + Real.exp a1))
      ∧ Real.exp a0 / (1 + (Real.exp a0 + Real.exp a1)) < 1
    exact ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · change 0 < Real.exp a1 / (1 + (Real.exp a0 + Real.exp a1))
      ∧ Real.exp a1 / (1 + (Real.exp a0 + Real.exp a1)) < 1
    exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem mh2Tail_antitone {rho m1 m2 h1 h2 : ℝ} (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hm1 : 0 < m1) (h12 : h1 ≤ h2) :
    mh2Tail rho m1 m2 h2 ≤ mh2Tail rho m1 m2 h1 := by
  unfold mh2Tail
  change min 1 (rho * Real.exp (-(((1 - rho) / max m1 m2) * max 0 h2)))
    ≤ min 1 (rho * Real.exp (-(((1 - rho) / max m1 m2) * max 0 h1)))
  refine min_le_min_left 1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr0)
  have hrate : 0 ≤ (1 - rho) / max m1 m2 :=
    div_nonneg (sub_nonneg.mpr hr1) (lt_max_of_lt_left hm1).le
  have hmax : max 0 h1 ≤ max 0 h2 := max_le_max_left 0 h12
  have hmul := mul_le_mul_of_nonneg_left hmax hrate
  linarith

private theorem mh2Tail_nonneg {rho m1 m2 h : ℝ} (hr0 : 0 ≤ rho) : 0 ≤ mh2Tail rho m1 m2 h := by
  unfold mh2Tail
  change 0 ≤ min 1 (rho * Real.exp _)
  exact le_min zero_le_one (mul_nonneg hr0 (Real.exp_pos _).le)

theorem shortWorkShare_bounds (rho w m1 m2 : ℝ) :
    0 ≤ shortWorkShare rho w m1 m2 ∧ shortWorkShare rho w m1 m2 ≤ 1 := by
  unfold shortWorkShare
  dsimp only
  split
  · exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem queueForecast_nonneg {rho w m1 m2 h : ℝ} (hr : 0 ≤ rho) :
    0 ≤ queueForecast rho w m1 m2 h := by
  obtain ⟨ha, hb⟩ := shortWorkShare_bounds rho w m1 m2
  exact add_nonneg (mul_nonneg ha (mh2Tail_nonneg hr))
    (mul_nonneg (sub_nonneg.mpr hb) (mh2Tail_nonneg hr))

private theorem queueForecast_antitone {rho w m1 m2 h1 h2 : ℝ} (hr0 : 0 ≤ rho)
    (hr1 : rho ≤ 1) (hm1 : 0 < m1) (hm2 : 0 < m2) (hh : h1 ≤ h2) :
    queueForecast rho w m1 m2 h2 ≤ queueForecast rho w m1 m2 h1 := by
  obtain ⟨ha, hb⟩ := shortWorkShare_bounds rho w m1 m2
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mh2Tail_antitone hr0 hr1 (lt_min hm1 hm2) hh) ha)
    (mul_le_mul_of_nonneg_left (mh2Tail_antitone hr0 hr1 hm1 hh) (sub_nonneg.mpr hb))

/-- How much of the slow-phase forecast is removed at each deadline.
This comparison concerns the sender's risk estimate alone. -/
theorem queueForecast_discount {rho : ℝ} (w : ℝ) {m1 m2 : ℝ} (h : ℝ)
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    let m := min m1 m2
    let slow := mh2Tail rho m1 m2 h
    let fast := mh2Tail rho m m h
    slow - queueForecast rho w m1 m2 h = shortWorkShare rho w m1 m2 * (slow - fast) ∧
      queueForecast rho w m1 m2 h ≤ slow := by
  intro m slow fast
  have hf : fast ≤ slow := by
    change min 1 (rho * Real.exp (-((1 - rho) / max m m * max 0 h))) ≤
      min 1 (rho * Real.exp (-((1 - rho) / max m1 m2 * max 0 h)))
    rw [max_self]
    exact min_le_min_left _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hr1) (lt_min hm1 hm2)
          min_le_max) (le_max_left ..)))) hr0)
  let a := shortWorkShare rho w m1 m2
  have he : slow - queueForecast rho w m1 m2 h = a * (slow - fast) := by
    change slow - (a * fast + (1 - a) * slow) = _
    ring
  refine ⟨he, sub_nonneg.mp ?_⟩
  rw [he]
  exact mul_nonneg (shortWorkShare_bounds rho w m1 m2).1 (sub_nonneg.mpr hf)

private theorem retrySeries_bounds {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y)
    (n : ℕ) :
    (0 ≤ (retrySeries p x n).1 ∧ (retrySeries p x n).1 ≤ (retrySeries p y n).1) ∧
    (0 ≤ (retrySeries p x n).2 ∧ (retrySeries p x n).2 ≤ (retrySeries p y n).2) := by
  induction n with
  | zero => exact ⟨⟨hx, hxy⟩, hx, hxy⟩
  | succ n ih =>
    have sq := mul_nonneg ih.1.1 ih.1.1
    have mono := mul_le_mul ih.1.2 ih.1.2 ih.1.1 (ih.1.1.trans ih.1.2)
    exact ⟨⟨sq, mono⟩, add_nonneg sq (mul_nonneg hp ih.2.1),
      add_le_add mono (mul_le_mul_of_nonneg_left ih.2.2 hp)⟩

private theorem retryDelayMass_bounds [pop : WorldPrior ℝ] {p slot a b : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hs : 0 < slot) (hab : a ≤ b) :
    0 ≤ retryDelayMass p slot b ∧ retryDelayMass p slot b ≤ retryDelayMass p slot a := by
  unfold retryDelayMass
  cases pop.retryLimit with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n =>
    have hpow : 0 < (sQ (2 ^ n) 1 : ℝ) := by
      change 0 < (((2 : ℤ) ^ n : ℤ) : ℝ) / ((1 : ℕ) : ℝ)
      positivity
    have h := (retrySeries_bounds hp (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right hab (mul_pos hpow hs).le))) n).2
    have hr := mul_nonneg hp (sub_nonneg.mpr hu)
    exact ⟨mul_nonneg hr h.1, mul_le_mul_of_nonneg_left h.2 hr⟩

private theorem retryDelayMass_nonneg [WorldPrior ℝ] {p slot slack : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hs : 0 < slot) : 0 ≤ retryDelayMass p slot slack :=
  (retryDelayMass_bounds hp hu hs (le_refl slack)).1

private theorem retryDelayMass_antitone [WorldPrior ℝ] {p slot a b : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hs : 0 < slot) (hab : a ≤ b) :
    retryDelayMass p slot b ≤ retryDelayMass p slot a :=
  (retryDelayMass_bounds hp hu hs hab).2

/-- An immediate copy cannot remove shared jitter. Its forecast lies
between the independent two-packet price and the one-packet price.
For fixed shared risk the largest possible discount occurs halfway
between that shared risk and one. -/
theorem handoverRisk_bounds (copy : Bool) {p j : ℝ} (hj : 0 ≤ j)
    (hjp : j ≤ p) (hp : p ≤ 1) :
    let r := handoverRisk copy p j
    j ≤ r ∧ p * p ≤ r ∧ r ≤ p ∧ p - r ≤ (1 - j)^2 / 4 := by
  have h0 := hj.trans hjp
  cases copy
  · change j ≤ p ∧ p * p ≤ p ∧ p ≤ p ∧ p - p ≤ _
    exact ⟨hjp, mul_le_of_le_one_right h0 hp, le_rfl, by rw [sub_self]; positivity⟩
  · change j ≤ j + (p-j)*p ∧ p*p ≤ j + (p-j)*p ∧ j + (p-j)*p ≤ p ∧
      p - (j + (p-j)*p) ≤ _
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hjp) h0),
      by linarith only [mul_nonneg hj (sub_nonneg.mpr hp)],
      by linarith only [mul_nonneg (sub_nonneg.mpr hjp) (sub_nonneg.mpr hp)],
      by linarith only [sq_nonneg (2*p-1-j)]⟩

private theorem handoverRisk_mono (copy : Bool) {a b x y : ℝ}
    (hx : 0 ≤ x) (hxa : x ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hxy : x ≤ y) :
    handoverRisk copy a x ≤ handoverRisk copy b y := by
  cases copy
  · exact hab
  · change x + (a-x)*a ≤ y + (b-y)*b
    have h0 := (hx.trans hxa).trans hab
    linarith only [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hxa),
      mul_le_mul_of_nonneg_right hab h0, mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hb)]

private theorem attemptRisk_bounds [WorldPrior ℝ] (copy : Bool) {base rate slot : ℝ} (hb : 0 ≤ base)
    (hr : 0 ≤ rate) (hu : rate ≤ 1) (hs : 0 < slot) (scale h : ℝ) :
    let p := attemptRisk false base rate slot scale h
    let q := attemptRisk copy base rate slot scale h
    0 ≤ q ∧ q ≤ p ∧ p ≤ 1 ∧ p - q ≤ (1 - min 1 (Real.exp (-(h / scale))))^2 / 4 := by
  have hj := le_min zero_le_one (Real.exp_pos (-(h / scale))).le
  have hm := retryDelayMass_nonneg (slack := h) hr hu hs
  have hu' := handoverRisk_bounds copy hj (min_le_min_left (1 : ℝ)
    ((le_add_of_nonneg_right hm).trans (le_add_of_nonneg_left hb))) (min_le_left ..)
  exact ⟨hj.trans hu'.1, hu'.2.2.1, min_le_left .., hu'.2.2.2⟩

private theorem attemptRisk_antitone [WorldPrior ℝ] (copy : Bool) {base rate slot scale x y : ℝ} (hb : 0 ≤ base)
    (hr : 0 ≤ rate) (hu : rate ≤ 1) (hs : 0 < slot) (hj : 0 ≤ scale) (h : x ≤ y) :
    attemptRisk copy base rate slot scale y ≤ attemptRisk copy base rate slot scale x := by
  have he := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right h hj))
  have hm := retryDelayMass_nonneg (slack := y) hr hu hs
  exact handoverRisk_mono copy (le_min zero_le_one (Real.exp_pos _).le)
    (min_le_min_left (1 : ℝ) ((le_add_of_nonneg_right hm).trans (le_add_of_nonneg_left hb)))
    (min_le_min_left (1 : ℝ) (add_le_add le_rfl
      (add_le_add he (retryDelayMass_antitone hr hu hs h))))
    (min_le_left ..) (min_le_min_left (1 : ℝ) he)

private theorem repairRisk_eq [WorldPrior ℝ] (copy : Bool) (base rate slot scale lag h : ℝ) :
    repairRisk copy base rate slot scale lag h =
      if max 0 lag < h then attemptRisk copy base rate slot scale h *
        attemptRisk false base rate slot scale (h - max 0 lag)
      else attemptRisk copy base rate slot scale h := by
  change (if decide (max 0 lag < h) then attemptRisk copy base rate slot scale h *
    attemptRisk false base rate slot scale (h - max 0 lag)
    else attemptRisk copy base rate slot scale h) = _
  simp only [decide_eq_true_eq]

/-- Immediate copy credit is attenuated by the *same* delayed repair
factor on both sides. This bounds the forecast change for every lag
without assuming that any particular copy is delivered. -/
theorem repairRisk_copy_credit [WorldPrior ℝ] {base rate slot : ℝ} (hb : 0 ≤ base)
    (hr : 0 ≤ rate) (hu : rate ≤ 1) (hs : 0 < slot) (scale lag h : ℝ) :
    let discount := repairRisk false base rate slot scale lag h -
      repairRisk true base rate slot scale lag h
    let j := min 1 (Real.exp (-(h / scale)))
    0 ≤ discount ∧ discount ≤ (1 - j)^2 / 4 := by
  have ha := attemptRisk_bounds true hb hr hu hs scale h
  have h0 := sub_nonneg.mpr ha.2.1
  dsimp only
  rw [repairRisk_eq, repairRisk_eq]
  split
  · rw [← sub_mul]
    have hb' := attemptRisk_bounds false hb hr hu hs scale (h - max 0 lag)
    exact ⟨mul_nonneg h0 hb'.1, (mul_le_of_le_one_right h0 hb'.2.2.1).trans ha.2.2.2⟩
  · exact ⟨h0, ha.2.2.2⟩

/-- A later repair receives at most the credit of a second full
handover. It earns no credit once the lag exhausts the jitter time. -/
theorem repairRisk_bounds [WorldPrior ℝ] (copy : Bool) {base rate slot scale : ℝ} (hb : 0 ≤ base)
    (hr : 0 ≤ rate) (hu : rate ≤ 1) (hs : 0 < slot) (hj : 0 ≤ scale) (lag h : ℝ) :
    let p := attemptRisk copy base rate slot scale h
    let r := repairRisk copy base rate slot scale lag h
    p * p ≤ r ∧ r ≤ p ∧ (h ≤ max 0 lag → r = p) := by
  intro p r
  have hp := attemptRisk_bounds copy hb hr hu hs scale h
  unfold r
  rw [repairRisk_eq]
  split
  next ht =>
    exact ⟨mul_le_mul_of_nonneg_left (hp.2.1.trans
      (attemptRisk_antitone false hb hr hu hs hj (sub_le_self _ (le_max_left ..)))) hp.1,
      mul_le_of_le_one_right hp.1 (min_le_left ..), fun h' => (ht.not_ge h').elim⟩
  next => exact ⟨mul_le_of_le_one_right hp.1 (hp.2.1.trans hp.2.2.1), le_rfl, fun _ => rfl⟩

private theorem repairRisk_antitone [WorldPrior ℝ] (copy : Bool) {base rate slot scale a b : ℝ} (hb : 0 ≤ base)
    (hr : 0 ≤ rate) (hu : rate ≤ 1) (hs : 0 < slot) (hj : 0 ≤ scale)
    (lag : ℝ) (hab : a ≤ b) :
    repairRisk copy base rate slot scale lag b ≤ repairRisk copy base rate slot scale lag a := by
  have hp := attemptRisk_antitone copy hb hr hu hs hj hab
  by_cases ht : a ≤ max 0 lag
  · rw [(repairRisk_bounds copy hb hr hu hs hj lag a).2.2 ht]
    exact (repairRisk_bounds copy hb hr hu hs hj lag b).2.1.trans hp
  have ha := not_le.mp ht
  have hx := attemptRisk_antitone false hb hr hu hs hj (sub_le_sub hab (le_refl (max 0 lag)))
  rw [repairRisk_eq, repairRisk_eq, ite_eq_left (ha.trans_le hab), ite_eq_left ha]
  exact mul_le_mul hp hx (attemptRisk_bounds false hb hr hu hs _ _).1
    (attemptRisk_bounds copy hb hr hu hs _ _).1

private theorem scaledFraction [pop : WorldPrior ℝ] [hs : TimingSupport pop]
    (c : ℝ) (hc : c ∈ pop.fractions) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    0 ≤ sMul c x ∧ sMul c x ≤ 1 := by
  have h := hs.fractions _ hc
  exact ⟨mul_nonneg h.1.le hx.1.le,
    (mul_le_of_le_one_right h.1.le hx.2.le).trans h.2.le⟩

private theorem macFailProbK_bounds [pop : WorldPrior ℝ] [TimingSupport pop] (a b e f g : ℝ) :
    0 ≤ macFailProbK a b e f g ∧ macFailProbK a b e f g ≤ 1 := by
  unfold macFailProbK
  exact scaledFraction pop.failureCap (by simp [WorldPrior.fractions]) (sigmoidK_bounds_real _)

private theorem macExhaustion_nonneg [WorldPrior ℝ] {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ macExhaustionK x := by
  rw [macExhaustionK_eq]
  exact pow_nonneg hx _

private theorem forecastClipped_credit (floor s t u : ℝ) {a b w : ℝ}
    (h : 0 ≤ a - b ∧ a - b ≤ w) :
    let cost := fun x => max floor (min 1 (s + (t + (u + x))))
    0 ≤ cost a - cost b ∧ cost a - cost b ≤ w := by
  have h0 := h.1.trans h.2
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl
    (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (sub_nonneg.mp h.1)))))),
    sub_le_iff_le_add.mpr ?_⟩
  dsimp only
  rw [add_max, add_min]
  exact max_le_max (le_add_of_nonneg_left h0) (min_le_min
    (le_add_of_nonneg_left h0) (by linarith only [h.2]))

/-- Effect of the copy provision on the remote deadline forecast at
any one grid level, including shared queues and the startup floor.
Once any reports are available the contribution is unchanged. This
is a bound on the sender's price, without any delivery assumption. -/
theorem forecastWithReports_credit [pop : WorldPrior ℝ] [TimingSupport pop] (dep : EvalDep ℝ) (k : EvalKnobs ℝ)
    (prior total : ℕ) (z rttObs startup L eSync : ℝ) :
    let rc := { medianLinkForecast z z s0 s0 z s0 with baseRtt := rttObs }
    let price := fun kn => forecastContribution prior total startup L
      (lateDeliveryProb dep kn rc L eSync)
    let delta := price {k with immediateCopy := false} - price (forecastWithReports k total)
    let scale := sAdd (sAdd rc.txJitScaleS rc.rxJitScaleR) (sAdd rc.ownJitScale rc.pktJitScale)
    let h := forecastJitterShare k * (L - deliveryBaseDelay dep rc - eSync)
    let j := min 1 (Real.exp (-(h / scale)))
    0 ≤ delta ∧ delta ≤ if total = 0 ∧ k.immediateCopy = true then (1 - j)^2 / 4 else 0 := by
  intro rc price delta scale h j
  by_cases ha : total = 0 ∧ k.immediateCopy = true
  · rw [ite_eq_left ha]
    obtain ⟨rfl, hk⟩ := ha
    have hm : 0 ≤ rc.macFailQuiet := by
      exact (macFailProbK_bounds _ _ _ _ _).1
    have hd : 0 ≤ rc.dropProb := (sigmoidK_bounds_real _).1.le
    have hu : rc.macFailQuiet ≤ 1 := (macFailProbK_bounds _ _ _ _ _).2
    have hs : 0 < rc.macRetrySlot := Real.exp_pos _
    have hp := repairRisk_copy_credit (add_nonneg hd (macExhaustion_nonneg hm))
      hm hu hs scale (k.retxRttMult * rc.baseRtt + (dep.capBlock : ℝ) / dep.rate) h
    unfold delta price forecastWithReports forecastContribution lateDeliveryProb lateDeliveryAt
    simp only [beq_iff_eq, ↓reduceIte]
    by_cases ht : AlgScalar.le (sSub (sSub L (deliveryBaseDelay dep rc)) eSync) s0 = true
    · rw [ite_eq_left ht, ite_eq_left ht, sub_self]
      exact ⟨le_rfl, div_nonneg (sq_nonneg _) (by norm_num)⟩
    · rw [ite_eq_right ht, ite_eq_right ht]
      unfold packetMissForecast
      dsimp only
      rw [hk]
      exact forecastClipped_credit _ _ _ _ hp
  · have he : forecastWithReports k total = {k with immediateCopy := false} := by
      unfold forecastWithReports
      split
      next ht =>
        have hf := Bool.eq_false_iff.mpr (fun hc => ha ⟨beq_iff_eq.mp ht, hc⟩)
        rw [← hf]
      next => rfl
    unfold delta
    rw [ite_eq_right ha, he, sub_self]
    exact ⟨le_rfl, le_rfl⟩

private theorem lateDeliveryAt_nonneg_median [pop : WorldPrior ℝ] [TimingSupport pop] (evalDep : EvalDep ℝ) (evalKn : EvalKnobs ℝ)
    (z rttObs L eSync queue jitter : ℝ) :
    let rc := { medianLinkForecast z z s0 s0 z s0 with baseRtt := rttObs }
    0 ≤ lateDeliveryAt evalDep evalKn rc L eSync queue jitter := by
  intro rc
  unfold lateDeliveryAt packetMissForecast
  dsimp only
  by_cases hle0 : AlgScalar.le (sSub (sSub L (deliveryBaseDelay evalDep rc)) eSync) s0 = true
  · rw [ite_eq_left hle0]; exact zero_le_one
  · rw [ite_eq_right hle0]
    have hbl : ∀ (x : Bool) (a b : ℝ), 0 ≤ hostBlockLoadK a b s0 s0 s0 s0 s0 s0 x := fun x a b => by
      unfold hostBlockLoadK
      exact (scaledFraction pop.hostLoadCap (by simp [WorldPrior.fractions])
        (softmaxLoad2K_bounds_real _ _ x)).1
    have hll : ∀ (x : Bool) (a : ℝ), 0 ≤ linkBlockLoadK a s0 s0 s0 s0 s0 s0 x := fun x a => by
      unfold linkBlockLoadK
      exact (scaledFraction pop.linkLoadCap (by simp [WorldPrior.fractions])
        (softmaxLoad2K_bounds_real _ _ x)).1
    have hst : 0 ≤ rc.stormLossRho := by
      dsimp only [rc, medianLinkForecast]; unfold stormLossLoadK
      exact (scaledFraction pop.lossLoadCap (by simp [WorldPrior.fractions])
        (sigmoidK_bounds_real _)).1
    have hch : 0 ≤ rc.chStormRho := by
      dsimp only [rc, medianLinkForecast]; unfold channelStormLoadK
      exact (scaledFraction pop.channelLoadCap (by simp [WorldPrior.fractions])
        (sigmoidK_bounds_real _)).1
    have hhol : 0 ≤ rc.macHolRho := by
      dsimp only [rc, medianLinkForecast]; unfold macHolLoadK
      exact (scaledFraction pop.stallCap (by simp [WorldPrior.fractions])
        (sigmoidK_bounds_real _)).1
    have hmf : 0 ≤ rc.macFailQuiet := by
      dsimp only [rc, medianLinkForecast]; exact (macFailProbK_bounds _ _ _ _ _).1
    have hdp : 0 ≤ rc.dropProb := by
      dsimp only [rc, medianLinkForecast]; unfold dropProbK
      exact (sigmoidK_bounds_real _).1.le
    set dBase := deliveryBaseDelay evalDep rc
    set hQ := sMul queue (sSub (sSub L dBase) eSync)
    set hJ := sMul jitter (sSub (sSub L dBase) eSync)
    have h1 : 0 ≤ queueForecast rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S hQ :=
      queueForecast_nonneg (hbl false s0 z)
    have h2 : 0 ≤ queueForecast rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R hQ :=
      queueForecast_nonneg (hbl false s0 z)
    have h3 : 0 ≤ queueForecast rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 hQ :=
      queueForecast_nonneg (hll false _)
    have h4 : 0 ≤ queueForecast rc.outageRho rc.outageW rc.outageM1 rc.outageM2 hQ :=
      queueForecast_nonneg (hll true _)
    have h5 : 0 ≤ queueForecast rc.medStormRhoS rc.medStormWS rc.medStormM1S rc.medStormM2S
        (sDiv hQ rc.stormCoupS) :=
      queueForecast_nonneg (hbl true s0 z)
    have h6 : 0 ≤ queueForecast rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
        (sDiv hQ rc.chCoup) :=
      queueForecast_nonneg hch
    have h7 : 0 ≤ mh2Tail rc.macHolRho rc.macHolM rc.macHolM hQ :=
      mh2Tail_nonneg hhol
    have h8 : 0 ≤ sMul (sMin s1 (sAdd rc.medStormRhoS rc.chStormRho))
        (queueForecast rc.stormLossRho rc.stormLossW rc.stormLossM1 rc.stormLossM2 hQ) :=
      mul_nonneg (le_min zero_le_one (add_nonneg (hbl true s0 z) hch)) (queueForecast_nonneg hst)
    have hexhaust := macExhaustion_nonneg hmf
    set jScale := sAdd (sAdd rc.txJitScaleS rc.rxJitScaleR) (sAdd rc.ownJitScale rc.pktJitScale)
    have hmu : rc.macFailQuiet ≤ 1 := (macFailProbK_bounds _ _ _ _ _).2
    have hslot : 0 < rc.macRetrySlot := Real.exp_pos _
    have hj : 0 < jScale :=
      add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    set capD := sDiv (AlgScalar.ofNat evalDep.capBlock) evalDep.rate
    set retxMinH := sAdd (sMul evalKn.retxRttMult rc.baseRtt) capD
    have hpLoss := (mul_self_nonneg _).trans
      (repairRisk_bounds evalKn.immediateCopy (add_nonneg hdp hexhaust) hmf hmu hslot hj.le retxMinH hJ).1
    exact le_min zero_le_one (add_nonneg (add_nonneg (add_nonneg h1 h2) (add_nonneg h3 h4))
      (add_nonneg (add_nonneg h5 h6) (add_nonneg (add_nonneg h7 h8) hpLoss)))

/-- A fixed fraction of the deadline goes to jitter and retries.
Both budgets are nonnegative and exhaust the available slack. -/
theorem forecastJitterShare_budget (kn : EvalKnobs ℝ) {h : ℝ} (hh : 0 ≤ h) :
    let j := forecastJitterShare kn
    0 ≤ j*h ∧ 0 ≤ (1-j)*h ∧ j*h + (1-j)*h = h := by
  have hj : forecastJitterShare kn ≤ (1 : ℝ) := max_le zero_le_one (min_le_left ..)
  exact ⟨mul_nonneg (le_max_left ..) hh, mul_nonneg (sub_nonneg.mpr hj) hh, by ring⟩

private theorem coldMiss_nonneg (L d : ℝ) :
    0 ≤ (if AlgScalar.lt L d then (s1 : ℝ) else s0) := by
  split
  · exact zero_le_one
  · exact le_rfl

private theorem coldMiss_antitone (d : ℝ) {x y : ℝ} (h : x ≤ y) :
    (if AlgScalar.lt y d then (s1 : ℝ) else s0) ≤
      (if AlgScalar.lt x d then s1 else s0) := by
  change (if decide (y < d) then (1 : ℝ) else 0) ≤ (if decide (x < d) then 1 else 0)
  simp only [decide_eq_true_eq]
  split
  next hlt => rw [ite_eq_left (lt_of_le_of_lt h hlt)]
  next => split <;> first | exact zero_le_one | exact le_rfl

omit [DecidableEq H] in
private theorem missPriceShare_real (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (t L : ℝ) :
    let M := forecastMissPrice cfg p
    let late := max 0 (L-t)
    let E := max 0 p.weights.latency * max 0 L + max 0 p.weights.tracking * (late * late)
    missPriceShare cfg p t L = if 0 < M then 1 - min 1 (E / M) else 1 := by
  intro M late E
  change (if decide (0 < M) then 1 - min 1 (E / M) else 1) = _
  simp only [decide_eq_true_eq]

omit [DecidableEq H] in
theorem missPriceShare_bounds (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (t L : ℝ) :
    0 ≤ missPriceShare cfg p t L ∧ missPriceShare cfg p t L ≤ 1 := by
  rw [missPriceShare_real]
  split
  next h =>
    have ha : 0 ≤ max 0 (L-t) := le_max_left ..
    have he := add_nonneg (mul_nonneg (le_max_left 0 p.weights.latency) (le_max_left 0 L))
      (mul_nonneg (le_max_left 0 p.weights.tracking) (mul_nonneg ha ha))
    exact ⟨sub_nonneg.mpr (min_le_left ..),
      sub_le_self _ (le_min zero_le_one (div_nonneg he h.le))⟩
  next => exact ⟨zero_le_one, le_rfl⟩

omit [DecidableEq H] in
theorem missPriceShare_antitone (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (t : ℝ) :
    Antitone (missPriceShare cfg p t) := by
  intro x y h
  rw [missPriceShare_real, missPriceShare_real]
  split
  next hM =>
    have hx : 0 ≤ max 0 (x-t) := le_max_left ..
    have hxy := max_le_max (le_refl (0 : ℝ)) (sub_le_sub h (le_refl t))
    refine sub_le_sub le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ hM.le))
    exact add_le_add (mul_le_mul_of_nonneg_left (max_le_max le_rfl h) (le_max_left ..))
      (mul_le_mul_of_nonneg_left (mul_le_mul hxy hxy hx (hx.trans hxy)) (le_max_left ..))
  next => exact le_rfl

omit [DecidableEq H] in
/-- A blocked receiver contributes exactly one miss plus the larger of
its early tracking cost and its timing cost above the miss price. In
particular, pure latency up to that price changes no deadline ranking. -/
theorem missPriceShare_score (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (t L : ℝ) (hl : 0 ≤ L) (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p) :
    let M := forecastMissPrice cfg p
    let T := p.weights.latency * L + p.weights.tracking * (L-t)^2
    T + M * missPriceShare cfg p t L =
      M + max (p.weights.tracking * (max 0 (t-L))^2) (T-M) := by
  intro M T
  let early := p.weights.tracking * (max 0 (t-L))^2
  let late := max 0 (L-t)
  let E := p.weights.latency * L + p.weights.tracking * (late * late)
  have he : 0 ≤ E := add_nonneg (mul_nonneg ha hl)
    (mul_nonneg hb (mul_self_nonneg late))
  have hs : T = E + early := by
    unfold T E early late
    rcases le_total L t with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
  have hf : M * missPriceShare cfg p t L = M - min M E := by
    rw [missPriceShare_real, max_eq_right ha, max_eq_right hb, max_eq_right hl]
    change M * (if 0 < M then 1 - min 1 (E / M) else 1) = _
    rcases hp.eq_or_lt with h | h
    · have hz : M = 0 := h.symm
      rw [hz, zero_mul, min_eq_left he, sub_self]
    · rw [ite_eq_left h, mul_sub, mul_one, mul_min_of_nonneg _ _ hp, mul_one, mul_div_cancel₀ _ h.ne']
  change T + M * _ = M + max early (T-M)
  rw [hf]
  rcases le_total M E with h | h
  · rw [min_eq_left h, max_eq_right (show early ≤ T-M by linarith only [hs,h])]
    ring
  · rw [min_eq_right h, max_eq_left (show T-M ≤ early by linarith only [hs,h])]
    linarith only [hs]

theorem modelMissRisk_nonneg [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R)
    (st : AlgSpeakerStats ℝ) (j : ℕ) :
    0 ≤ modelMissRisk cfg p edges r st j := by
  unfold modelMissRisk
  split
  · exact zero_le_one
  unfold deliveryPredProbAt deliveryPrediction; dsimp only
  unfold forecastContribution
  split
  · exact le_max_of_le_left (coldMiss_nonneg _ _)
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  by_cases hloc : cfg.host r = cfg.sender
  · simp only [decide_eq_true hloc, ↓reduceIte]; exact le_rfl
  · simp only [decide_eq_false hloc, Bool.false_eq_true, ↓reduceIte]
    exact lateDeliveryAt_nonneg_median _ _ _ _ _ _ _ _

private theorem modelTail_le_one [WorldPrior ℝ] (dep : EvalDep ℝ) (kn : EvalKnobs ℝ) (rc : LinkForecast ℝ)
    (L e : ℝ) : lateDeliveryProb dep kn rc L e ≤ 1 := by
  unfold lateDeliveryProb lateDeliveryAt
  dsimp only
  split
  · exact le_rfl
  · exact min_le_left _ _

private theorem forecastContribution_le (k n : ℕ) (d L model : ℝ) (hm : model ≤ 1) :
    forecastContribution k n d L model ≤ ((max 1 k : ℕ) : ℝ) / ((n + max 1 k : ℕ) : ℝ) := by
  unfold forecastContribution
  split
  next he =>
    have hz : n = 0 := by simpa using he
    have hk : 0 < ((max 1 k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    rw [hz, Nat.zero_add, div_self hk.ne']
    refine max_le ?_ hm
    split
    · exact le_rfl
    · exact zero_le_one
  exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hm

theorem modelMissRisk_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R)
    (st : AlgSpeakerStats ℝ) (j : ℕ) :
    modelMissRisk cfg p edges r st j ≤
      ((max 1 p.knobs.priorBlocks : ℕ) : ℝ) / ((st.total + max 1 p.knobs.priorBlocks : ℕ) : ℝ) := by
  unfold modelMissRisk
  split
  next hb =>
    have hk : (0 : ℝ) < ((max 1 p.knobs.priorBlocks : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    rw [coldSyncBlocked_empty cfg p edges r st hb, zero_add, div_self hk.ne']
  unfold deliveryPredProbAt deliveryPrediction
  dsimp only
  refine forecastContribution_le _ _ _ _ _ ?_
  by_cases hloc : cfg.host r = cfg.sender
  · simp only [decide_eq_true hloc, ↓reduceIte]; exact zero_le_one
  · simp only [decide_eq_false hloc, Bool.false_eq_true, ↓reduceIte]
    exact modelTail_le_one _ _ _ _ _

theorem missMixture_bounds (b n k : ℕ) (hb : b ≤ n) (hk : 0 < k)
    (v : ℝ) (hv : 0 ≤ v) (hu : v ≤ (k : ℝ) / ((n+k : ℕ) : ℝ)) :
    let est := (b : ℝ) / ((n+k : ℕ) : ℝ) + v
    0 ≤ est ∧ est ≤ 1 ∧ |est - (b : ℝ) / n| ≤ (k : ℝ) / ((n+k : ℕ) : ℝ) := by
  have hd : 0 < ((n+k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨add_nonneg (by positivity) hv, (add_le_add le_rfl hu).trans ?_, ?_⟩
  · rw [← add_div]
    apply (div_le_one hd).mpr
    exact_mod_cast Nat.add_le_add_right hb k
  · by_cases hn : n = 0
    · have hz : b = 0 := by omega
      simp only [hz, Nat.cast_zero, zero_div, zero_add, sub_zero, abs_of_nonneg hv]
      exact hu
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hr : (b : ℝ) / n ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr hb)
    have hid : (b : ℝ) / n - (b : ℝ) / ((n+k : ℕ) : ℝ) =
        (b : ℝ) / n * ((k : ℝ) / ((n+k : ℕ) : ℝ)) := by
      field_simp
      push_cast
      ring
    have hhi := mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg k) hd.le) hr
    have hlo : 0 ≤ (b : ℝ) / n * ((k : ℝ) / ((n+k : ℕ) : ℝ)) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hid, hhi, hlo, hv, hu]

/-- At every grid point the sender forecasts a miss risk in [0,1].
Its absolute deviation from the raw observed miss fraction (zero at an
empty window) is at most k/(n+k), including on arbitrary network traces.
This controls the forecast's influence. Window sampling error is separate. -/
theorem speakerMissRisk_bounds [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R)
    (st : AlgSpeakerStats ℝ) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    let k := max 1 p.knobs.priorBlocks
    let b := st.total - min st.total (∑ i ∈ Finset.range (j+1), st.counts.getD i 0)
    let v := (speakerMissRisk cfg p edges r st).getD j 1
    0 ≤ v ∧ v ≤ 1 ∧ |v - (b : ℝ) / st.total| ≤ (k : ℝ) / ((st.total + k : ℕ) : ℝ) := by
  dsimp only
  rw [speakerMissRisk_getD_eq cfg p edges r st hj]
  exact missMixture_bounds _ _ _ (Nat.sub_le _ _)
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) _
    (modelMissRisk_nonneg cfg p edges r st j)
    (modelMissRisk_le cfg p edges r st j)

private theorem lateDeliveryAt_antitone_median [pop : WorldPrior ℝ] [TimingSupport pop] (evalDep : EvalDep ℝ) (evalKn : EvalKnobs ℝ)
    (z rttObs L₁ L₂ eSync queue jitter : ℝ) (hq : 0 ≤ queue) (hj : 0 ≤ jitter) (hL : L₁ ≤ L₂) :
    let rc := { medianLinkForecast z z s0 s0 z s0 with baseRtt := rttObs }
    lateDeliveryAt evalDep evalKn rc L₂ eSync queue jitter ≤ lateDeliveryAt evalDep evalKn rc L₁ eSync queue jitter := by
  intro rc
  unfold lateDeliveryAt packetMissForecast
  set dBase := deliveryBaseDelay evalDep rc
  set h1 : ℝ := L₁ - dBase - eSync
  set h2 : ℝ := L₂ - dBase - eSync
  have hh12 : h1 ≤ h2 := by dsimp only [h1, h2]; linarith
  change (if AlgScalar.le h2 s0 then (1 : ℝ) else _)
    ≤ (if AlgScalar.le h1 s0 then (1 : ℝ) else _)
  by_cases hc1 : AlgScalar.le h1 s0 = true
  · rw [ite_eq_left hc1]
    by_cases hc2 : AlgScalar.le h2 s0 = true
    · rw [ite_eq_left hc2]
    · rw [ite_eq_right hc2]; exact min_le_left _ _
  · have hc2 : AlgScalar.le h2 s0 = false := by
      have h1pos : 0 < h1 := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hc1))
      exact decide_eq_false (not_le.mpr (lt_of_lt_of_le h1pos hh12))
    rw [ite_eq_right hc1, ite_eq_right (by rw [hc2]; decide)]
    have hhQ : sMul queue h1 ≤ sMul queue h2 := mul_le_mul_of_nonneg_left hh12 hq
    have hhJ : sMul jitter h1 ≤ sMul jitter h2 := mul_le_mul_of_nonneg_left hh12 hj
    have hbl : ∀ (x : Bool) (a b : ℝ), 0 ≤ hostBlockLoadK a b s0 s0 s0 s0 s0 s0 x
        ∧ hostBlockLoadK a b s0 s0 s0 s0 s0 s0 x ≤ 1 := fun x a b => by
      unfold hostBlockLoadK
      exact scaledFraction pop.hostLoadCap (by simp [WorldPrior.fractions])
        (softmaxLoad2K_bounds_real _ _ x)
    have hll : ∀ (x : Bool) (a : ℝ), 0 ≤ linkBlockLoadK a s0 s0 s0 s0 s0 s0 x
        ∧ linkBlockLoadK a s0 s0 s0 s0 s0 s0 x ≤ 1 := fun x a => by
      unfold linkBlockLoadK
      exact scaledFraction pop.linkLoadCap (by simp [WorldPrior.fractions])
        (softmaxLoad2K_bounds_real _ _ x)
    have hst : 0 ≤ rc.stormLossRho ∧ rc.stormLossRho ≤ 1 := by
      dsimp only [rc, medianLinkForecast]; unfold stormLossLoadK
      exact scaledFraction pop.lossLoadCap (by simp [WorldPrior.fractions])
        (sigmoidK_bounds_real _)
    have hch : 0 ≤ rc.chStormRho ∧ rc.chStormRho ≤ 1 := by
      dsimp only [rc, medianLinkForecast]; unfold channelStormLoadK
      exact scaledFraction pop.channelLoadCap (by simp [WorldPrior.fractions])
        (sigmoidK_bounds_real _)
    have hhol : 0 ≤ rc.macHolRho ∧ rc.macHolRho ≤ 1 := by
      dsimp only [rc, medianLinkForecast]; unfold macHolLoadK
      exact scaledFraction pop.stallCap (by simp [WorldPrior.fractions])
        (sigmoidK_bounds_real _)
    have hmf_nn : 0 ≤ rc.macFailQuiet := by
      dsimp only [rc, medianLinkForecast]; exact (macFailProbK_bounds _ _ _ _ _).1
    have hdp_nn : 0 ≤ rc.dropProb := by
      dsimp only [rc, medianLinkForecast]; unfold dropProbK
      exact (sigmoidK_bounds_real _).1.le
    have hln_pos : ∀ μ σ g : ℝ, 0 < (logNormK μ σ g : ℝ) := fun μ σ g => Real.exp_pos _
    have hpHS : queueForecast rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S (sMul queue h2)
        ≤ queueForecast rc.hostPauseRhoS rc.hostPauseWS rc.hostPauseM1S rc.hostPauseM2S (sMul queue h1) :=
      queueForecast_antitone (hbl false s0 z).1 (hbl false s0 z).2 (hln_pos _ _ _) (hln_pos _ _ _) hhQ
    have hpHR : queueForecast rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R (sMul queue h2)
        ≤ queueForecast rc.hostPauseRhoR rc.hostPauseWR rc.hostPauseM1R rc.hostPauseM2R (sMul queue h1) :=
      queueForecast_antitone (hbl false s0 z).1 (hbl false s0 z).2 (hln_pos _ _ _) (hln_pos _ _ _) hhQ
    have hpLP : queueForecast rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 (sMul queue h2)
        ≤ queueForecast rc.linkPauseRho rc.linkPauseW rc.linkPauseM1 rc.linkPauseM2 (sMul queue h1) :=
      queueForecast_antitone (hll false _).1 (hll false _).2 (hln_pos _ _ _) (hln_pos _ _ _) hhQ
    have hpOut : queueForecast rc.outageRho rc.outageW rc.outageM1 rc.outageM2 (sMul queue h2)
        ≤ queueForecast rc.outageRho rc.outageW rc.outageM1 rc.outageM2 (sMul queue h1) :=
      queueForecast_antitone (hll true _).1 (hll true _).2 (hln_pos _ _ _) (hln_pos _ _ _) hhQ
    have hsc_pos : (0 : ℝ) < rc.stormCoupS :=
      mul_pos (sigmoidK_bounds_real _).1 (Real.exp_pos _)
    have hcc_pos : (0 : ℝ) < rc.chCoup :=
      mul_pos (sigmoidK_bounds_real _).1 (Real.exp_pos _)
    have hpMed : queueForecast rc.medStormRhoS rc.medStormWS rc.medStormM1S rc.medStormM2S
          (sDiv (sMul queue h2) rc.stormCoupS)
        ≤ queueForecast rc.medStormRhoS rc.medStormWS rc.medStormM1S rc.medStormM2S
          (sDiv (sMul queue h1) rc.stormCoupS) :=
      queueForecast_antitone (hbl true s0 z).1 (hbl true s0 z).2 (hln_pos _ _ _) (hln_pos _ _ _)
        (div_le_div_of_nonneg_right hhQ hsc_pos.le)
    have hpCh : queueForecast rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
          (sDiv (sMul queue h2) rc.chCoup)
        ≤ queueForecast rc.chStormRho rc.chStormW rc.chStormM1 rc.chStormM2
          (sDiv (sMul queue h1) rc.chCoup) :=
      queueForecast_antitone hch.1 hch.2 (hln_pos _ _ _) (hln_pos _ _ _)
        (div_le_div_of_nonneg_right hhQ hcc_pos.le)
    have hpHol : mh2Tail rc.macHolRho rc.macHolM rc.macHolM (sMul queue h2)
        ≤ mh2Tail rc.macHolRho rc.macHolM rc.macHolM (sMul queue h1) :=
      mh2Tail_antitone hhol.1 hhol.2 (hln_pos _ _ _) hhQ
    have hpSG : sMul (sMin s1 (sAdd rc.medStormRhoS rc.chStormRho))
          (queueForecast rc.stormLossRho rc.stormLossW rc.stormLossM1 rc.stormLossM2 (sMul queue h2))
        ≤ sMul (sMin s1 (sAdd rc.medStormRhoS rc.chStormRho))
          (queueForecast rc.stormLossRho rc.stormLossW rc.stormLossM1 rc.stormLossM2 (sMul queue h1)) :=
      mul_le_mul_of_nonneg_left
        (queueForecast_antitone hst.1 hst.2 (hln_pos _ _ _) (hln_pos _ _ _) hhQ)
        (le_min zero_le_one (add_nonneg (hbl true s0 z).1 hch.1))
    set jScale : ℝ := sAdd (sAdd rc.txJitScaleS rc.rxJitScaleR) (sAdd rc.ownJitScale rc.pktJitScale)
    have hjSc_pos : 0 < jScale :=
      add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    have hmu : rc.macFailQuiet ≤ 1 := (macFailProbK_bounds _ _ _ _ _).2
    have hslot_pos : 0 < rc.macRetrySlot := hln_pos _ _ _
    set retxMinH : ℝ := sAdd (sMul evalKn.retxRttMult rc.baseRtt)
      (sDiv (AlgScalar.ofNat evalDep.capBlock) evalDep.rate)
    have hexhaust := macExhaustion_nonneg hmf_nn
    have hpLoss := repairRisk_antitone evalKn.immediateCopy (add_nonneg hdp_nn hexhaust)
      hmf_nn hmu hslot_pos hjSc_pos.le retxMinH hhJ
    refine min_le_min_left 1 ?_
    exact add_le_add (add_le_add (add_le_add hpHS hpHR) (add_le_add hpLP hpOut))
      (add_le_add (add_le_add hpMed hpCh) (add_le_add (add_le_add hpHol hpSG) hpLoss))

private theorem forecastContribution_mono (k n : ℕ) (d : ℝ) {x y a b : ℝ}
    (hxy : x ≤ y) (hba : b ≤ a) :
    forecastContribution k n d y b ≤ forecastContribution k n d x a := by
  unfold forecastContribution
  split
  · exact max_le_max (coldMiss_antitone d hxy) hba
  · exact mul_le_mul_of_nonneg_left hba (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem modelMissRisk_antitone [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R)
    (st : AlgSpeakerStats ℝ) (hmax : 0 < p.knobs.maxLat) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    modelMissRisk cfg p edges r st j₂ ≤ modelMissRisk cfg p edges r st j₁ := by
  have hlevel := drain_grid_mono p hmax.le h
  unfold modelMissRisk
  split
  · exact le_rfl
  unfold deliveryPredProbAt deliveryPrediction
  dsimp only
  refine forecastContribution_mono _ _ _ hlevel ?_
  by_cases hloc : cfg.host r = cfg.sender
  · simp only [decide_eq_true hloc, ↓reduceIte]; exact le_rfl
  · simp only [decide_eq_false hloc, Bool.false_eq_true, ↓reduceIte]
    exact lateDeliveryAt_antitone_median _ _ _ _ _ _ _ _ _
      (sub_nonneg.mpr (max_le zero_le_one (min_le_left ..))) (le_max_left ..) hlevel

omit [DecidableEq H] in
theorem gridShare_antitone (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (tgt : ℝ) (hm : 0 < p.knobs.maxLat) : Antitone (gridShare cfg p tgt) :=
  fun _ _ h => missPriceShare_antitone cfg p tgt (drain_grid_mono p hm.le h)

omit [DecidableEq H] in
theorem speakerEmpFactor_antitone (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (st : AlgSpeakerStats ℝ) (hm : 0 < p.knobs.maxLat) : Antitone (speakerEmpFactor cfg p tgt st) :=
  fun _ _ h => mul_le_mul (speakerEmpProbAt_antitone _ _ h) (gridShare_antitone cfg p tgt hm h)
    (missPriceShare_bounds cfg p tgt _).1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem modelMissFactor_nonneg [pop : WorldPrior ℝ] [TimingSupport pop]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) (j : ℕ) :
    0 ≤ modelMissFactor cfg p edges tgt r st j :=
  mul_nonneg (modelMissRisk_nonneg cfg p edges r st j) (missPriceShare_bounds cfg p tgt _).1

theorem modelMissFactor_le [pop : WorldPrior ℝ] [TimingSupport pop]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) (j : ℕ) :
    modelMissFactor cfg p edges tgt r st j ≤
      ((max 1 p.knobs.priorBlocks : ℕ) : ℝ) / ((st.total + max 1 p.knobs.priorBlocks : ℕ) : ℝ) :=
  (mul_le_of_le_one_right (modelMissRisk_nonneg cfg p edges r st j)
    (missPriceShare_bounds cfg p tgt _).2).trans (modelMissRisk_le cfg p edges r st j)

theorem modelMissFactor_antitone [pop : WorldPrior ℝ] [TimingSupport pop]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) (hm : 0 < p.knobs.maxLat) :
    Antitone (modelMissFactor cfg p edges tgt r st) :=
  fun i _ h => mul_le_mul (modelMissRisk_antitone cfg p edges r st hm h)
    (gridShare_antitone cfg p tgt hm h) (missPriceShare_bounds cfg p tgt _).1
    (modelMissRisk_nonneg cfg p edges r st i)

theorem speakerMissFactor_bounds [pop : WorldPrior ℝ] [TimingSupport pop]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    let f := (speakerMissFactor cfg p edges tgt r st).getD j 1
    0 ≤ f ∧ f ≤ 1 := by
  rw [speakerMissFactor_eq cfg p edges tgt r st hj]
  have h := speakerMissRisk_bounds cfg p edges r st hj
  have hs : 0 ≤ gridShare cfg p tgt j ∧ gridShare cfg p tgt j ≤ 1 := missPriceShare_bounds ..
  exact ⟨mul_nonneg h.1 hs.1, (mul_le_of_le_one_right h.1 hs.2).trans h.2.1⟩

theorem speakerMissFactor_antitone [pop : WorldPrior ℝ] [TimingSupport pop]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) (hm : 0 < p.knobs.maxLat)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ max 1 p.knobs.latGrid) :
    let f := speakerMissFactor cfg p edges tgt r st
    f.getD j 1 ≤ f.getD i 1 := by
  intro f
  unfold f
  rw [speakerMissFactor_getD_eq cfg p edges tgt r st hj,
    speakerMissFactor_getD_eq cfg p edges tgt r st (hij.trans hj)]
  exact add_le_add (speakerEmpFactor_antitone cfg p tgt st hm hij)
    (modelMissFactor_antitone cfg p edges tgt r st hm hij)

omit [DecidableEq H] in

private theorem retainedDelivery_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (row : List ℝ) (x y : ℝ) :
    let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
    retainedDelivery cfg p row x y =
      (p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / cfg.capBlock)) *
        (row.getD (idx x) 1 - row.getD (idx y) 1) := rfl

theorem syncAt_eq (p : DerivedParams ℝ) (x : Fin R → ℝ) (a : ℝ) :
    syncAt p x a = ∑ r, p.weights.sync * (x r - a)^2 := by
  unfold syncAt
  rw [foldl_sum_finRange]
  simp only [sq]
  rfl

theorem levelSpread_le (p : DerivedParams ℝ) (x : Fin R → ℝ) (a : ℝ)
    (hs : 0 ≤ p.weights.sync) : levelSpread p x ≤ syncAt p x a := by
  unfold levelSpread levelMean
  rw [foldl_sum_finRange, syncAt_eq, syncAt_eq, ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sq_sub_mean_le x a) hs

/-- Sorting two vectors and their anchors together never increases the
total sync penalty. Oppositely ordered pairs save twice the product
of their separations, scaled by the sync weight. -/
theorem syncAt_submodular (p : DerivedParams ℝ) (x y : Fin R → ℝ) (a b : ℝ)
    (hs : 0 ≤ p.weights.sync) :
    syncAt p (x ⊓ y) (min a b) + syncAt p (x ⊔ y) (max a b) ≤
      syncAt p x a + syncAt p y b := by
  simp only [syncAt_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hs
  change (min (x r) (y r) - min a b)^2 + (max (x r) (y r) - max a b)^2 ≤ _
  rcases le_total (x r) (y r) with h | h <;> rcases le_total a b with g | g
  · rw [min_eq_left h, max_eq_right h, min_eq_left g, max_eq_right g]
  · rw [min_eq_left h, max_eq_right h, min_eq_right g, max_eq_left g]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · rw [min_eq_right h, max_eq_left h, min_eq_left g, max_eq_right g]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · rw [min_eq_right h, max_eq_left h, min_eq_right g, max_eq_left g, add_comm]

private theorem syncAt_nonneg (p : DerivedParams ℝ) (x : Fin R → ℝ) (a : ℝ)
    (hs : 0 ≤ p.weights.sync) : 0 ≤ syncAt p x a := by
  rw [syncAt_eq]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg hs (sq_nonneg _)

theorem syncAt_max_le (p : DerivedParams ℝ) (x y : Fin R → ℝ) (a b : ℝ)
    (hs : 0 ≤ p.weights.sync) :
    syncAt p (fun r => max (x r) (y r)) (max a b) ≤ syncAt p x a + syncAt p y b :=
  (le_add_of_nonneg_left (syncAt_nonneg p _ _ hs)).trans (syncAt_submodular p x y a b hs)

private theorem gridSpread_spec (p : DerivedParams ℝ) (x : Fin R → ℝ) :
    let g := max 1 p.knobs.latGrid
    ∃ m ≤ g, gridSpread p x = syncAt p x (gridPoint g p.knobs.maxLat m) ∧
      ∀ j ≤ g, gridSpread p x ≤ syncAt p x (gridPoint g p.knobs.maxLat j) := by
  intro g
  let price := fun j => syncAt p x (gridPoint g p.knobs.maxLat j)
  exact ⟨(cheapestCap g price).1, cheapestCap_spec g price⟩

/-- The same inequality holds after each command optimizes its own
anchor. The two ordered anchors remain feasible on the finite grid. -/
theorem gridSpread_submodular (p : DerivedParams ℝ) (x y : Fin R → ℝ)
    (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    gridSpread p (x ⊓ y) + gridSpread p (x ⊔ y) ≤ gridSpread p x + gridSpread p y := by
  obtain ⟨a, ha, ex, _⟩ := gridSpread_spec p x
  obtain ⟨b, hb, ey, _⟩ := gridSpread_spec p y
  obtain ⟨_, _, _, lo⟩ := gridSpread_spec p (x ⊓ y)
  obtain ⟨_, _, _, hi⟩ := gridSpread_spec p (x ⊔ y)
  refine (add_le_add (lo (min a b) (le_trans (min_le_left ..) ha)) (hi _ (max_le ha hb))).trans ?_
  rw [(drain_grid_mono p hm).map_min, (drain_grid_mono p hm).map_max, ex, ey]
  exact syncAt_submodular p x y _ _ hs

theorem gridSpread_nonneg (p : DerivedParams ℝ) (x : Fin R → ℝ)
    (hs : 0 ≤ p.weights.sync) : 0 ≤ gridSpread p x := by
  obtain ⟨_, _, e, _⟩ := gridSpread_spec p x
  exact (syncAt_nonneg p _ _ hs).trans_eq e.symm

theorem gridSpread_max_le (p : DerivedParams ℝ) (x y : Fin R → ℝ)
    (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    gridSpread p (fun r => max (x r) (y r)) ≤ gridSpread p x + gridSpread p y :=
  (le_add_of_nonneg_left (gridSpread_nonneg p _ hs)).trans
    (gridSpread_submodular p x y hm hs)

/-- The minimizing anchor depends only on the command vector. Keep its
exact cost when a per-speaker floor moves the deadlines apart. -/
theorem evalBayesErmScore_split [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (row : Fin R → List ℝ) (t : ℝ) {x : Fin R → ℝ} {j : Fin R → ℕ}
    (hx : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r)
      ∧ j r ≤ max 1 p.knobs.latGrid)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let w := p.weights
    let pen := w.missed * cfg.rate + w.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))
    evalBayesErmScore cfg p row t x = gridSpread p x +
      ∑ r, (w.latency * x r + w.tracking * (x r - t)^2 + pen * (row r).getD (j r) 1) := by
  intro w pen
  obtain ⟨a, ha, eq, bound⟩ := evalBayesErmScore_grid_eq cfg p row t hx hm hs
  obtain ⟨b, hb, eb, low⟩ := gridSpread_spec p x
  have splitCost (m : ℝ) :
      (∑ r, (w.sync * (x r - m)^2 + w.latency * x r +
        w.tracking * (x r - t)^2 + pen * (row r).getD (j r) 1)) =
      syncAt p x m + ∑ r, (w.latency * x r + w.tracking * (x r - t)^2 +
        pen * (row r).getD (j r) 1) := by
    rw [syncAt_eq, ← Finset.sum_add_distrib]
    simp only [w, add_assoc]
  apply le_antisymm
  · refine (bound b hb).trans_eq ?_
    rw [splitCost, eb]
  · rw [eq, splitCost]
    exact add_le_add (low a ha) le_rfl

/-- The spread of the previous deadlines after one smooth step and
rounding. It vanishes for coincident floors or an unrestricted decision. -/
def gridDrainSpread [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) : ℝ :=
  if prev.isEmpty || allowDownwardJump cfg p then 0
  else gridSpread p fun r => gridSnap p (drainFloor p prev r)

/-- Keep the signed change in the minimum synchronization cost, the
latency and tracking increment, and the change in the miss term. -/
theorem chooseLevelsGrid_floor_le [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (hmax : 0 < p.knobs.maxLat)
    (hws : 0 ≤ p.weights.sync) (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
    let probTab := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    let raw := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
    let chosen := chooseLevelsGrid cfg p edges tgtLat winStats prevLevels
    let price := (∑ r, (floorPrice p tgtLat (raw r) (chosen r) -
      retainedDelivery cfg p (probTab r) (raw r) (chosen r))) +
        (gridSpread p chosen - gridSpread p raw)
    evalBayesErmScore cfg p probTab tgtLat chosen ≤ evalBayesErmScore cfg p probTab tgtLat raw + price ∧
      (0 ≤ tgtLat → price ≤ downFloorSlack cfg p + gridDrainSpread cfg p prevLevels) := by
  intro probTab
  have hprice (x y : ℝ) : floorPrice p tgtLat x y =
      p.weights.latency * y + p.weights.tracking * (y - tgtLat)^2 -
        (p.weights.latency * x + p.weights.tracking * (x - tgtLat)^2) := by
    change (y - x) * (p.weights.latency + p.weights.tracking * (y + x - (tgtLat + tgtLat))) = _
    ring
  have hslack_nn : 0 ≤ downFloorSlack cfg p := by
    unfold downFloorSlack; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg R)
        (add_nonneg (mul_nonneg hwl hmax.le) (mul_nonneg hwt (sq_nonneg _)))
  unfold chooseLevelsGrid projectOffer gridDrainSpread
  dsimp only
  split_ifs with hskip
  · simp only [hprice, retainedDelivery_eq, sub_self, mul_zero,
      Finset.sum_const_zero, add_zero, le_refl, true_and]
    exact fun _ => hslack_nn
  · simp only [Bool.or_eq_true] at hskip
    have hnot_adj : allowDownwardJump cfg p = false :=
      Bool.eq_false_iff.mpr fun h => hskip (Or.inr h)
    set gN := max 1 p.knobs.latGrid
    set Lraw := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
    let jf (r : Fin R) := gridFloorIdx gN p.knobs.maxLat (drainFloor p prevLevels r)
    let floor := fun r : Fin R => gridPoint gN p.knobs.maxLat (jf r)
    let Lch := fun r : Fin R => max (Lraw r) (floor r)
    obtain ⟨jRaw, hjRaw⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgtLat winStats prevLevels hws
    have hjCh : ∀ r, Lch r = gridPoint gN p.knobs.maxLat (max (jRaw r) (jf r))
        ∧ max (jRaw r) (jf r) ≤ gN := fun r => by
      refine ⟨?_, max_le (hjRaw r).2 (gridFloorIdx_bound p _)⟩
      unfold Lch floor
      rw [show Lraw r = gridPoint gN p.knobs.maxLat (jRaw r) from (hjRaw r).1]
      exact (drain_grid_mono p hmax.le).map_max.symm
    have credit (r : Fin R) :
        retainedDelivery cfg p (probTab r) (Lraw r) (Lch r) =
          (p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / cfg.capBlock)) *
            ((probTab r).getD (jRaw r) 1 - (probTab r).getD (max (jRaw r) (jf r)) 1) := by
      rw [retainedDelivery_eq, (hjCh r).1, show Lraw r = _ from (hjRaw r).1,
        gridFloorIdx_gridPoint hmax (hjRaw r).2, gridFloorIdx_gridPoint hmax (hjCh r).2]
    constructor
    · have he : evalBayesErmScore cfg p probTab tgtLat Lch =
          gridSpread p Lch + _ := evalBayesErmScore_split cfg p probTab tgtLat hjCh hmax hws
      have hr : evalBayesErmScore cfg p probTab tgtLat Lraw =
          gridSpread p Lraw + _ := evalBayesErmScore_split cfg p probTab tgtLat hjRaw hmax hws
      refine le_of_eq ?_
      change evalBayesErmScore cfg p probTab tgtLat Lch =
        evalBayesErmScore cfg p probTab tgtLat Lraw +
          ((∑ r, (floorPrice p tgtLat (Lraw r) (Lch r) -
            retainedDelivery cfg p (probTab r) (Lraw r) (Lch r))) +
              (gridSpread p Lch - gridSpread p Lraw))
      rw [he, hr, add_comm _ (gridSpread p Lch - gridSpread p Lraw), add_add_add_comm,
        add_comm (gridSpread p Lraw), sub_add_cancel, ← Finset.sum_add_distrib]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
      rw [credit, hprice]
      ring
    · intro htgt
      have hslack_eq : downFloorSlack cfg p
          = ∑ _r : Fin R, (p.weights.latency * p.knobs.maxLat
              + p.weights.tracking * p.knobs.maxLat ^ 2) := by
        unfold downFloorSlack; rw [ite_eq_right (by rw [hnot_adj]; exact Bool.false_ne_true)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine add_le_add ?_ (sub_le_iff_le_add'.mpr (gridSpread_max_le p Lraw floor hmax.le hws))
      rw [hslack_eq]
      refine Finset.sum_le_sum fun r _ => ?_
      have hpcomb : (probTab r).getD (max (jRaw r) (jf r)) 1 ≤ (probTab r).getD (jRaw r) 1 := by
        exact speakerMissFactor_antitone cfg p edges tgtLat r (winStats r) hmax
          (le_max_left _ _) (hjCh r).2
      change floorPrice p tgtLat (Lraw r) (Lch r) -
        retainedDelivery cfg p (probTab r) (Lraw r) (Lch r) ≤ _
      rw [credit]
      refine (sub_le_self _ (mul_nonneg hmp (sub_nonneg.mpr hpcomb))).trans ?_
      rw [hprice]
      have hLr_b := drain_grid_bounds p hmax.le (hjRaw r).2
      have hLc_b := drain_grid_bounds p hmax.le (hjCh r).2
      dsimp only at hLr_b hLc_b
      rw [← (hjRaw r).1] at hLr_b
      rw [← (hjCh r).1] at hLc_b
      have hge : Lraw r ≤ Lch r := le_max_left _ _
      have hlat : p.weights.latency * Lch r
          ≤ p.weights.latency * Lraw r + p.weights.latency * p.knobs.maxLat := by
        nlinarith [hLr_b.1, hLc_b.2]
      have htrk : p.weights.tracking * (Lch r - tgtLat) ^ 2
          ≤ p.weights.tracking * (Lraw r - tgtLat) ^ 2 + p.weights.tracking * p.knobs.maxLat ^ 2 := by
        have hsq : (Lch r - tgtLat) ^ 2 - (Lraw r - tgtLat) ^ 2 ≤ p.knobs.maxLat ^ 2 := by
          nlinarith [hLr_b.1, hLc_b.2, hge, htgt]
        nlinarith
      linarith only [hlat, htrk]

/-- Bound latency and tracking by the grid range and synchronization
by the spread retained from the previous command. -/
theorem chooseLevelsGrid_score_le [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    (htgt : 0 ≤ tgtLat) (hmax : 0 < p.knobs.maxLat)
    (hws : 0 ≤ p.weights.sync) (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
    let probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    evalBayesErmScore cfg p probTab tgtLat (chooseLevelsGrid cfg p edges tgtLat winStats prevLevels)
      ≤ evalBayesErmScore cfg p probTab tgtLat (chooseBayesErm cfg p edges tgtLat winStats)
        + decisionHoldCharge cfg p edges tgtLat winStats prevLevels
        + (downFloorSlack cfg p + gridDrainSpread cfg p prevLevels) := by
  intro probTab
  have hraw := chooseLevelsHystRaw_score_le cfg p edges tgtLat winStats prevLevels
  obtain ⟨hfloor, hcap⟩ := chooseLevelsGrid_floor_le cfg p edges tgtLat winStats prevLevels
    hmax hws hwl hwt hmp
  exact hfloor.trans (add_le_add hraw (hcap htgt))

/-- Compare the chosen grid levels with a common grid deadline. Charge
the spread around the chosen mean and allow for different delays still
being drained at each speaker. -/
theorem chooseLevelsGrid_total_le [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    {j₀ : ℕ} (hj₀ : j₀ ≤ max 1 p.knobs.latGrid)
    (htgt : 0 ≤ tgtLat) (hmax : 0 < p.knobs.maxLat)
    (hws : 0 ≤ p.weights.sync) (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hmp : 0 ≤ p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let blkRate := cfg.rate / (cfg.capBlock : ℝ)
    let missPen := w.missed * cfg.rate + w.discontinuities * blkRate
    let probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
    let L₀ := gridPoint gN kn.maxLat j₀
    let Lch := chooseLevelsGrid cfg p edges tgtLat winStats prevLevels
    let meanL : ℝ := if R = 0 then 0 else (∑ r : Fin R, Lch r) / (R : ℝ)
    ∃ jCh : Fin R → ℕ,
      (∀ r, Lch r = gridPoint gN kn.maxLat (jCh r) ∧ jCh r ≤ gN)
      ∧ ∑ r : Fin R, (w.sync * (Lch r - meanL) ^ 2 + w.latency * Lch r
            + w.tracking * (Lch r - tgtLat) ^ 2 + missPen * (probTab r).getD (jCh r) 1)
          ≤ ∑ r : Fin R, (w.latency * L₀ + w.tracking * (L₀ - tgtLat) ^ 2
              + missPen * (probTab r).getD j₀ 1)
            + decisionHoldCharge cfg p edges tgtLat winStats prevLevels
            + (downFloorSlack cfg p + gridDrainSpread cfg p prevLevels) := by
  intro kn w gN blkRate missPen probTab L₀ Lch meanL
  obtain ⟨jCh, hjCh⟩ := chooseLevelsGrid_grid_mem cfg p edges tgtLat winStats prevLevels hws
  obtain ⟨mStar, _, heq_ch, _⟩ :=
    evalBayesErmScore_grid_eq cfg p probTab tgtLat hjCh hmax hws
  refine ⟨jCh, hjCh, ?_⟩
  have hvar := sum_sq_sub_mean_le Lch (gridPoint gN kn.maxLat mStar)
  have hsplit : ∀ m : ℝ,
      ∑ r : Fin R, (w.sync * (Lch r - m) ^ 2 + w.latency * Lch r
        + w.tracking * (Lch r - tgtLat) ^ 2 + missPen * (probTab r).getD (jCh r) 1)
      = w.sync * (∑ r : Fin R, (Lch r - m) ^ 2)
        + ∑ r : Fin R, (w.latency * Lch r + w.tracking * (Lch r - tgtLat) ^ 2
          + missPen * (probTab r).getD (jCh r) 1) := fun m => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hle_eval : ∑ r : Fin R, (w.sync * (Lch r - meanL) ^ 2 + w.latency * Lch r
        + w.tracking * (Lch r - tgtLat) ^ 2 + missPen * (probTab r).getD (jCh r) 1)
      ≤ evalBayesErmScore cfg p probTab tgtLat Lch := by
    rw [heq_ch, hsplit meanL, hsplit (gridPoint gN kn.maxLat mStar)]
    gcongr
  refine hle_eval.trans
    ((chooseLevelsGrid_score_le cfg p edges tgtLat winStats prevLevels htgt hmax hws hwl hwt hmp).trans ?_)
  gcongr
  have hopt := chooseBayesErm_le_any_grid cfg p edges tgtLat winStats hj₀
    (jCand := fun _ => j₀) (fun _ => hj₀) hmax hws
  refine hopt.trans_eq (Finset.sum_congr rfl fun r _ => by
    change w.sync * (L₀ - L₀) ^ 2 + w.latency * L₀ + w.tracking * (L₀ - tgtLat) ^ 2
      + missPen * (probTab r).getD j₀ 1 = _
    ring)

/-- Each speaker's lower limit can only raise its proposed deadline.
Monotonicity then bounds the miss term below a common comparison
deadline using the raw proposal and the hold ceiling. -/
theorem chooseLevelsGrid_modelMissFactor_le_of_lt [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (winStats : Fin R → AlgSpeakerStats ℝ) (prevLevels : List (Fin R × ℝ))
    {j₀ : ℕ} (hj₀ : j₀ ≤ max 1 p.knobs.latGrid)
    (hmax : 0 < p.knobs.maxLat) (hws : 0 ≤ p.weights.sync)
    (hwl : 0 ≤ p.weights.latency) (hwt : 0 ≤ p.weights.tracking)
    (hprice : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur)
    (hmp : 0 ≤ p.weights.missed * cfg.rate + p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
    let kn := p.knobs
    let w := p.weights
    let gN := max 1 kn.latGrid
    let blkRate := cfg.rate / (cfg.capBlock : ℝ)
    let missPen := w.missed * cfg.rate + w.discontinuities * blkRate
    let L₀ := gridPoint gN kn.maxLat j₀
    let Lch := chooseLevelsGrid cfg p edges tgtLat winStats prevLevels
    ∃ jCh : Fin R → ℕ,
      (∀ r, Lch r = gridPoint gN kn.maxLat (jCh r) ∧ jCh r ≤ gN)
      ∧ ∑ r : Fin R, (if jCh r < j₀ then
            missPen * modelMissFactor cfg p edges tgtLat r (winStats r) (jCh r) else 0)
          ≤ ∑ r : Fin R, (w.latency * L₀ + w.tracking * (L₀ - tgtLat) ^ 2
              + missPen * modelMissFactor cfg p edges tgtLat r (winStats r) j₀)
            + holdCeiling cfg p prevLevels := by
  intro kn w gN blkRate missPen L₀ Lch
  set probTab : Fin R → List ℝ := fun r => speakerMissFactor cfg p edges tgtLat r (winStats r)
  set Lraw := chooseLevelsHystRaw cfg p edges tgtLat winStats prevLevels
  obtain ⟨jRaw, hjRaw⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgtLat winStats prevLevels hws
  have hgp_mono : Monotone (gridPoint gN kn.maxLat) := fun a b hab => by
    unfold gridPoint
    have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
    have hfa : 0 ≤ (a : ℝ) / ((max 1 gN : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hgN_pos.le
    have hfab : (a : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ (b : ℝ) / ((max 1 gN : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hgN_pos.le
    change kn.maxLat * (((a : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((a : ℝ) / ((max 1 gN : ℕ) : ℝ)))
      ≤ kn.maxLat * (((b : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((b : ℝ) / ((max 1 gN : ℕ) : ℝ)))
    exact mul_le_mul_of_nonneg_left (mul_le_mul hfab hfab hfa (hfa.trans hfab)) hmax.le
  have hgp_nn : ∀ k, 0 ≤ gridPoint gN kn.maxLat k := fun k => by
    unfold gridPoint
    change 0 ≤ kn.maxLat * (((k : ℝ) / ((max 1 gN : ℕ) : ℝ)) * ((k : ℝ) / ((max 1 gN : ℕ) : ℝ)))
    positivity
  have hch_ge : ∃ jCh : Fin R → ℕ,
      (∀ r, Lch r = gridPoint gN kn.maxLat (jCh r) ∧ jCh r ≤ gN ∧ jRaw r ≤ jCh r) := by
    dsimp only [Lch]; unfold chooseLevelsGrid projectOffer
    split_ifs
    · exact ⟨jRaw, fun r => ⟨(hjRaw r).1, (hjRaw r).2, le_rfl⟩⟩
    · let jf (r : Fin R) := gridFloorIdx gN kn.maxLat (drainFloor p prevLevels r)
      refine ⟨fun r => max (jRaw r) (jf r), fun r => ?_⟩
      refine ⟨?_, max_le (hjRaw r).2 (gridFloorIdx_bound p _), le_max_left _ _⟩
      change max (Lraw r) (gridPoint gN kn.maxLat (jf r))
        = gridPoint gN kn.maxLat (max (jRaw r) (jf r))
      rw [show Lraw r = gridPoint gN kn.maxLat (jRaw r) from (hjRaw r).1]
      exact hgp_mono.map_max.symm
  obtain ⟨jCh, hjCh⟩ := hch_ge
  refine ⟨jCh, fun r => ⟨(hjCh r).1, (hjCh r).2.1⟩, ?_⟩
  obtain ⟨mStar, hmStar, heq_raw, _⟩ :=
    evalBayesErmScore_grid_eq cfg p probTab tgtLat hjRaw hmax hws
  let mCand : ℕ := max mStar j₀
  let jCand : Fin R → ℕ := fun r => max (jRaw r) j₀
  have hmCand : mCand ≤ gN := max_le hmStar hj₀
  have hjCand : ∀ r, jCand r ≤ gN := fun r => max_le (hjRaw r).2 hj₀
  have hscore : evalBayesErmScore cfg p probTab tgtLat Lraw
      ≤ ∑ r : Fin R, (w.sync * (gridPoint gN kn.maxLat (jCand r) - gridPoint gN kn.maxLat mCand) ^ 2
          + w.latency * gridPoint gN kn.maxLat (jCand r)
          + w.tracking * (gridPoint gN kn.maxLat (jCand r) - tgtLat) ^ 2
          + missPen * (probTab r).getD (jCand r) 1)
        + holdCeiling cfg p prevLevels := by
    refine (chooseLevelsHystRaw_score_le cfg p edges tgtLat winStats prevLevels).trans
      (add_le_add ?_ (decisionHoldCharge_le_ceiling cfg p edges tgtLat winStats prevLevels
        hmax.le hws hprice))
    exact chooseBayesErm_le_any_grid cfg p edges tgtLat winStats hmCand hjCand hmax hws
  rw [heq_raw] at hscore
  have hpred_nn : ∀ (r : Fin R) (j : ℕ), 0 ≤ modelMissFactor cfg p edges tgtLat r (winStats r) j :=
    fun r j => modelMissFactor_nonneg cfg p edges tgtLat r (winStats r) j
  have hdiff : ∀ r : Fin R,
      (if jCh r < j₀ then missPen * modelMissFactor cfg p edges tgtLat r (winStats r) (jCh r) else 0)
        - (w.latency * L₀ + w.tracking * (L₀ - tgtLat) ^ 2
            + missPen * modelMissFactor cfg p edges tgtLat r (winStats r) j₀)
      ≤ (w.sync * (Lraw r - gridPoint gN kn.maxLat mStar) ^ 2 + w.latency * Lraw r
            + w.tracking * (Lraw r - tgtLat) ^ 2 + missPen * (probTab r).getD (jRaw r) 1)
        - (w.sync * (gridPoint gN kn.maxLat (jCand r) - gridPoint gN kn.maxLat mCand) ^ 2
            + w.latency * gridPoint gN kn.maxLat (jCand r)
            + w.tracking * (gridPoint gN kn.maxLat (jCand r) - tgtLat) ^ 2
            + missPen * (probTab r).getD (jCand r) 1) := by
    intro r
    have hLraw_eq : Lraw r = gridPoint gN kn.maxLat (jRaw r) := (hjRaw r).1
    have h1lip : (gridPoint gN kn.maxLat (jCand r) - gridPoint gN kn.maxLat mCand) ^ 2
        ≤ (Lraw r - gridPoint gN kn.maxLat mStar) ^ 2 := by
      rw [hLraw_eq]
      have hmax1 : gridPoint gN kn.maxLat (jCand r) = max (gridPoint gN kn.maxLat (jRaw r)) L₀ :=
        hgp_mono.map_max
      have hmax2 : gridPoint gN kn.maxLat mCand = max (gridPoint gN kn.maxLat mStar) L₀ :=
        hgp_mono.map_max
      rw [hmax1, hmax2]
      have habs : |max (gridPoint gN kn.maxLat (jRaw r)) L₀ - max (gridPoint gN kn.maxLat mStar) L₀|
          ≤ |gridPoint gN kn.maxLat (jRaw r) - gridPoint gN kn.maxLat mStar| :=
        abs_max_sub_max_le_abs _ _ _
      rw [← sq_abs (max _ _ - max _ _), ← sq_abs (gridPoint _ _ (jRaw r) - _)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsync_ge : w.sync * (gridPoint gN kn.maxLat (jCand r) - gridPoint gN kn.maxLat mCand) ^ 2
        ≤ w.sync * (Lraw r - gridPoint gN kn.maxLat mStar) ^ 2 :=
      mul_le_mul_of_nonneg_left h1lip hws
    have hrhs_nn : 0 ≤ w.latency * L₀ + w.tracking * (L₀ - tgtLat) ^ 2
        + missPen * modelMissFactor cfg p edges tgtLat r (winStats r) j₀ :=
      add_nonneg (add_nonneg (mul_nonneg hwl (hgp_nn j₀)) (mul_nonneg hwt (sq_nonneg _)))
        (mul_nonneg hmp (hpred_nn r j₀))
    by_cases hlt : jRaw r < j₀
    · have hjC : jCand r = j₀ := max_eq_right hlt.le
      have hgpC : gridPoint gN kn.maxLat (jCand r) = L₀ := by rw [hjC]
      have hsync_ge' : w.sync * (L₀ - gridPoint gN kn.maxLat mCand) ^ 2
          ≤ w.sync * (Lraw r - gridPoint gN kn.maxLat mStar) ^ 2 := hgpC ▸ hsync_ge
      rw [hjC, speakerMissFactor_getD_eq cfg p edges tgtLat r (winStats r) (hjRaw r).2,
        speakerMissFactor_getD_eq cfg p edges tgtLat r (winStats r) hj₀]
      have hemp_ge := speakerEmpFactor_antitone cfg p tgtLat (winStats r) hmax hlt.le
      have hLraw_nn : 0 ≤ Lraw r := by rw [hLraw_eq]; exact hgp_nn (jRaw r)
      have hwl_nn : 0 ≤ w.latency * Lraw r := mul_nonneg hwl hLraw_nn
      have hwt_nn : 0 ≤ w.tracking * (Lraw r - tgtLat) ^ 2 := mul_nonneg hwt (sq_nonneg _)
      have hmp_ge : missPen * speakerEmpFactor cfg p tgtLat (winStats r) j₀
          ≤ missPen * speakerEmpFactor cfg p tgtLat (winStats r) (jRaw r) :=
        mul_le_mul_of_nonneg_left hemp_ge hmp
      have hch_pred : (if jCh r < j₀ then
            missPen * modelMissFactor cfg p edges tgtLat r (winStats r) (jCh r) else 0)
          ≤ missPen * modelMissFactor cfg p edges tgtLat r (winStats r) (jRaw r) := by
        split_ifs
        · exact mul_le_mul_of_nonneg_left
            (modelMissFactor_antitone cfg p edges tgtLat r (winStats r) hmax (hjCh r).2.2) hmp
        · exact mul_nonneg hmp (hpred_nn r (jRaw r))
      change _ ≤ _ - (w.sync * (L₀ - gridPoint gN kn.maxLat mCand) ^ 2 + w.latency * L₀
        + w.tracking * (L₀ - tgtLat) ^ 2 + missPen * _)
      linarith
    · have hge : j₀ ≤ jRaw r := Nat.le_of_not_lt hlt
      have hch_ge_j0 : ¬ jCh r < j₀ := not_lt.mpr (hge.trans (hjCh r).2.2)
      simp only [hch_ge_j0, ↓reduceIte]
      have hjC : jCand r = jRaw r := max_eq_left hge
      have hgpC : gridPoint gN kn.maxLat (jCand r) = Lraw r := by rw [hjC, ← hLraw_eq]
      have hsync_ge' : w.sync * (Lraw r - gridPoint gN kn.maxLat mCand) ^ 2
          ≤ w.sync * (Lraw r - gridPoint gN kn.maxLat mStar) ^ 2 := hgpC ▸ hsync_ge
      rw [hjC, ← hLraw_eq]
      linarith
  have hsum_diff := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hdiff r
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_diff
  linarith

end BayesErmOptimality

end Unisono.Solutions.Tight
