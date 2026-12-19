/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDeadline
public import Unisono.Solutions.Adaptive.UnifiedBaselineBounds

/-!
# Deterministic Symbolic Hard Latency Cap for `unifiedTightSolution`

Establishes the deterministic, pathwise, 100% symbolic parametric hard latency upper and lower
bounds for `unifiedTightSolution` on `UnifiedWorld`, eliminating the legacy proof stack's
`L_hard ≈ 8 * maxLat + 7 * ageSlack ≈ 66 s` blowup and ensuring finite, explicit bad-event
ceilings for latency, sync, and tracking across arbitrary finite multi-host deployments:

1. **Section 1 (`SymbolicCaps`):** defines the 100% parametric `tightLocalDevSlip`,
   `tightSpeakerHardLatencyCap`, and `tightHardLatencyCap` (using `Finset.fold max` over speakers
   so the cap does not grow with `R`), with nonnegativity and positivity lemmas.
2. **Section 2 (`PhysicalClockDeviceBounds`):** deterministic Lipschitz bounds on `UnifiedWorld`'s
   host clocks, capture device, playback devices, speaker request lead, and kept capture blocks.
3. **Section 3 (`KernelListHelpers`):** deterministic membership, length, and bound lemmas for
   `mergeSortK`, `medianK`, `pushBounded`, `addHeldFrames`, `candPlayableK`, `safeDevReport`, and
   `gateOutbound`.
4. **Section 4 (`TightCausalInvariant`):** inductive causal freshness invariant `TightCausalInv` on
   `CodedState` runs tracking kept capture references, causal `.ping`/`.pong` fences, sender held
   intervals, and sender median device rings.
5. **Section 5 (`PlayoutLatencyBounds`):** proves `unifiedTightSolution_played_sample_lag_le`,
   `unifiedTightSolution_playTime_bounds`, and deterministic per-frame ceilings for `latencyAt`,
   `syncCost`, and `trackingAt`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open Finset
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (step_eq_cases states_succ_cases codedSendOf)
open Unisono.Solutions.Adaptive.Unified (codedSolution_plays_capture_lt_out)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {H : Type} {R : ℕ}

/-! ## Section 1: 100% Symbolic Parametric Hard Latency Caps -/

section SymbolicCaps

/-- Worst-case deterministic device-clock-vs-host-clock slip across one median window `devWin`
on a local sender speaker `r` (symbolic in `dep` and `knobs`). -/
def tightLocalDevSlip (dep : Deployment H R) (r : Fin R) (knobs : TightKnobs ℝ) : ℝ :=
  (Real.exp (2 * maxClockLogRate) - 1)
    * (((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
        * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate)
      + dep.speakerLead r)
    + 2 * (dep.speakerLead r
      + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
        * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    + knobs.devClampTol

/-- Per-speaker deterministic symbolic hard latency upper bound for `unifiedTightSolution`
(distinguishing local sender speakers from remote networked speakers). -/
def tightSpeakerHardLatencyCap [DecidableEq H] (dep : Deployment H R) (r : Fin R)
    (knobs : TightKnobs ℝ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  if dep.host r = dep.sender then
    Real.exp maxClockLogRate
      * (2 * (knobs.maxLat + knobs.lqrClampDur) + cfg.blockDur + 2 * cfg.capBufDur
          + tightLocalDevSlip dep r knobs + 1 / dep.rate)
  else
    Real.exp maxClockLogRate
      * (dep.speakerLead r + cfg.outBlockDur r + 2 * knobs.maxLat + knobs.lqrClampDur
          + (2 + (physRateBoundK : ℝ)) * knobs.syncWin + 2 * cfg.capBufDur + 1 / dep.rate)

/-- Uniform deployment-wide deterministic symbolic hard latency cap across all speakers
(`max` over `r : Fin R`, independent of speaker count `R`). -/
def tightHardLatencyCap [DecidableEq H] (dep : Deployment H R) (knobs : TightKnobs ℝ) : ℝ :=
  Finset.univ.fold max (Real.exp maxClockLogRate / dep.rate)
    (fun r : Fin R => tightSpeakerHardLatencyCap dep r knobs)

theorem tightLocalDevSlip_pos (dep : Deployment H R) (r : Fin R) {knobs : TightKnobs ℝ}
    (hk : TightKnobsValid knobs) :
    0 < tightLocalDevSlip dep r knobs := by
  unfold tightLocalDevSlip
  have hexp : 0 < Real.exp (2 * maxClockLogRate) - 1 := by
    have hpos : (0 : ℝ) < 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
    linarith [Real.add_one_lt_exp hpos.ne']
  have hdur : 0 ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
      * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) + dep.speakerLead r :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le))
      (dep.speakerLead_pos r).le
  have hmul : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * _ := mul_nonneg hexp.le hdur
  linarith [hk.devClampTol_pos]

theorem tightSpeakerHardLatencyCap_pos [DecidableEq H] (dep : Deployment H R) (r : Fin R)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 < tightSpeakerHardLatencyCap dep r knobs := by
  unfold tightSpeakerHardLatencyCap
  have hblk : 0 ≤ (AlgConfig.ofDeployment dep).blockDur :=
    div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hcb : 0 ≤ (AlgConfig.ofDeployment dep).capBufDur :=
    mul_nonneg (Nat.cast_nonneg _) hblk
  have hob : 0 ≤ (AlgConfig.ofDeployment dep).outBlockDur r :=
    div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
  have hinv : 0 < 1 / dep.rate := div_pos one_pos dep.rate_pos
  have hpr : (0 : ℝ) ≤ (physRateBoundK : ℝ) := by rw [physRateBoundK_real]; norm_num
  split_ifs
  · exact mul_pos (Real.exp_pos _)
      (by linarith [hk.maxLat_pos, hk.lqrClampDur_pos, tightLocalDevSlip_pos dep r hk])
  · exact mul_pos (Real.exp_pos _)
      (by nlinarith [hk.maxLat_pos, hk.lqrClampDur_pos, hk.syncWin_pos, dep.speakerLead_pos r])

private theorem le_fold_max_right {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact ih.trans (le_max_right _ _)

private theorem le_fold_max_of_mem {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ)
    {x : ι} (hx : x ∈ s) :
    f x ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hx
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

theorem tightSpeakerHardLatencyCap_le [DecidableEq H] (dep : Deployment H R) (r : Fin R)
    (knobs : TightKnobs ℝ) :
    tightSpeakerHardLatencyCap dep r knobs ≤ tightHardLatencyCap dep knobs := by
  unfold tightHardLatencyCap
  exact le_fold_max_of_mem Finset.univ (Real.exp maxClockLogRate / dep.rate)
    (fun r => tightSpeakerHardLatencyCap dep r knobs) (Finset.mem_univ r)

theorem tightHardLatencyCap_pos [DecidableEq H] (dep : Deployment H R) (knobs : TightKnobs ℝ) :
    0 < tightHardLatencyCap dep knobs := by
  unfold tightHardLatencyCap
  exact lt_of_lt_of_le (div_pos (Real.exp_pos _) dep.rate_pos)
    (le_fold_max_right Finset.univ _ _)

end SymbolicCaps

/-! ## Section 2: Physical Clock, Device & Capture-Buffer Bounds on `UnifiedWorld` -/

section PhysicalClockDeviceBounds

variable [DecidableEq H]

omit [DecidableEq H] in
theorem capBlock_eq (dep : Deployment H R) :
    (AlgConfig.ofDeployment dep).capBlock = dep.devBlockSize none :=
  Nat.max_eq_right (dep.devBlockSize_pos none)

omit [DecidableEq H] in
theorem outBlock_eq (dep : Deployment H R) (r : Fin R) :
    (AlgConfig.ofDeployment dep).outBlock r = dep.devBlockSize (some (dep.device r)) :=
  Nat.max_eq_right (dep.devBlockSize_pos (some (dep.device r)))

/-- Two-sided Lipschitz bounds on host clock readings in `UnifiedWorld`. -/
theorem unifiedWorld_clock_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    {t₁ t₂ : Time} (h12 : t₁ ≤ t₂) :
    Real.exp (-maxClockLogRate) * (t₂ - t₁)
      ≤ ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
    ∧ ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      ≤ Real.exp maxClockLogRate * (t₂ - t₁) := by
  have hca := StreamingWorld.clockAdvance_sub_bounds
    (PathSample.continuous_hostLogRateAt (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) h)
    (PathSample.abs_hostLogRateAt_le (extractHyper p.1) (extractDyn p.2) h) h12
  have hread : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      = clockAdvance
          (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₂
        - clockAdvance
          (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) t₁ := by
    change PathSample.hostReading _ _ h t₂ - PathSample.hostReading _ _ h t₁ = _
    unfold PathSample.hostReading; ring
  rwa [hread]

/-- Inverse host clock reading bound: `read t₂ - read t₁ ≤ B` (with `0 ≤ B`) implies
`t₂ - t₁ ≤ exp κ * B`. -/
theorem unifiedWorld_clock_sub_le_inv (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    {t₁ t₂ B : ℝ} (hB : 0 ≤ B)
    (hcl : ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁ ≤ B) :
    t₂ - t₁ ≤ Real.exp maxClockLogRate * B := by
  by_cases h12 : t₁ ≤ t₂
  · have hlo := (unifiedWorld_clock_sub_bounds dep p h h12).1
    have h1 : Real.exp (-maxClockLogRate) * (t₂ - t₁) ≤ B := hlo.trans hcl
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos maxClockLogRate).le
    have hmul : Real.exp maxClockLogRate * (Real.exp (-maxClockLogRate) * (t₂ - t₁)) = t₂ - t₁ := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rwa [hmul] at h2
  · have hneg : t₂ - t₁ ≤ 0 := by linarith
    exact hneg.trans (mul_nonneg (Real.exp_pos _).le hB)

/-- Upper host clock reading difference from a nonnegative true-time gap bound. -/
theorem unifiedWorld_clock_sub_le_of_time_le (dep : Deployment H R) (p : UnifiedSpace H R) (h : H)
    {t₁ t₂ D : ℝ} (hD : 0 ≤ D) (hdt : t₂ - t₁ ≤ D) :
    ((unifiedWorld dep p).clock h).read t₂ - ((unifiedWorld dep p).clock h).read t₁
      ≤ Real.exp maxClockLogRate * D := by
  by_cases h12 : t₁ ≤ t₂
  · have hhi := (unifiedWorld_clock_sub_bounds dep p h h12).2
    exact hhi.trans (mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le)
  · have hlt : t₂ < t₁ := lt_of_not_ge h12
    have hr : ((unifiedWorld dep p).clock h).read t₂ < ((unifiedWorld dep p).clock h).read t₁ :=
      ((unifiedWorld dep p).clock h).strictMono hlt
    linarith [mul_nonneg (Real.exp_pos maxClockLogRate).le hD]

omit [DecidableEq H] in
private theorem unifiedWorld_devTimeOf_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R)
    (x : Option (Fin R)) (t₀ : Time) {a₁ a₂ : ℝ} (h12 : a₁ ≤ a₂) :
    Real.exp (-maxClockLogRate) * (a₂ - a₁)
      ≤ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ a₂
        - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ a₁
    ∧ PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ a₂
        - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ a₁
      ≤ Real.exp maxClockLogRate * (a₂ - a₁) := by
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  set hreg := extractRegular p.1 p.2
  set lr := PathSample.devLogRateAt θ ω dep x
  have hcont : Continuous lr := PathSample.continuous_devLogRateAt θ ω hreg dep x
  have hbd : ∀ t, |lr t| ≤ maxClockLogRate := PathSample.abs_devLogRateAt_le θ ω dep x
  have hsurj : Function.Surjective (clockAdvance lr) :=
    clockAdvance_surjective hcont
      (StreamingWorld.clockAdvance_tendsto_atTop_of_bdd hcont hbd)
      (StreamingWorld.clockAdvance_tendsto_atBot_of_bdd hcont hbd)
  have hmono := clockAdvanceTime_strictMono hcont hsurj
  set t₁ := PathSample.devTimeOf θ ω dep x t₀ a₁
  set t₂ := PathSample.devTimeOf θ ω dep x t₀ a₂
  have ht12 : t₁ ≤ t₂ := hmono.monotone (by linarith)
  have hadv₁ : clockAdvance lr t₁ = clockAdvance lr t₀ + a₁ :=
    clockAdvance_clockAdvanceTime hsurj _
  have hadv₂ : clockAdvance lr t₂ = clockAdvance lr t₀ + a₂ :=
    clockAdvance_clockAdvanceTime hsurj _
  have hsub := StreamingWorld.clockAdvance_sub_bounds hcont hbd ht12
  rw [hadv₂, hadv₁] at hsub
  have hdiff : clockAdvance lr t₀ + a₂ - (clockAdvance lr t₀ + a₁)
      = a₂ - a₁ := by ring
  rw [hdiff] at hsub
  have he1 : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
    rw [← Real.exp_add]; simp
  have he2 : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hsub.2 (Real.exp_pos (-maxClockLogRate)).le
    have hmul : Real.exp (-maxClockLogRate) * (Real.exp maxClockLogRate * (t₂ - t₁)) = t₂ - t₁ := by
      rw [← mul_assoc, he1, one_mul]
    rwa [hmul] at h1
  · have h1 := mul_le_mul_of_nonneg_left hsub.1 (Real.exp_pos maxClockLogRate).le
    have hmul : Real.exp maxClockLogRate * (Real.exp (-maxClockLogRate) * (t₂ - t₁)) = t₂ - t₁ := by
      rw [← mul_assoc, he2, one_mul]
    rwa [hmul] at h1

/-- Two-sided Lipschitz bounds on capture timestamps in `UnifiedWorld`. -/
theorem unifiedWorld_capture_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R)
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) :
    Real.exp (-maxClockLogRate) * (((n₂ : ℝ) - (n₁ : ℝ)) / dep.rate)
      ≤ (unifiedWorld dep p).source.capture n₂ - (unifiedWorld dep p).source.capture n₁
    ∧ (unifiedWorld dep p).source.capture n₂ - (unifiedWorld dep p).source.capture n₁
      ≤ Real.exp maxClockLogRate * (((n₂ : ℝ) - (n₁ : ℝ)) / dep.rate) := by
  have ha : (n₁ : ℝ) / dep.rate ≤ (n₂ : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h12) dep.rate_pos.le
  have h := unifiedWorld_devTimeOf_sub_bounds dep p none 0 ha
  have hd : (n₂ : ℝ) / dep.rate - (n₁ : ℝ) / dep.rate = ((n₂ : ℝ) - (n₁ : ℝ)) / dep.rate := by
    ring
  rw [hd] at h
  exact h

/-- Two-sided Lipschitz bounds on speaker output timestamps in `UnifiedWorld`. -/
theorem unifiedWorld_out_sub_bounds (dep : Deployment H R) (p : UnifiedSpace H R) (r : Fin R)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    Real.exp (-maxClockLogRate) * (((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate)
      ≤ ((unifiedWorld dep p).speaker r).out k₂ - ((unifiedWorld dep p).speaker r).out k₁
    ∧ ((unifiedWorld dep p).speaker r).out k₂ - ((unifiedWorld dep p).speaker r).out k₁
      ≤ Real.exp maxClockLogRate * (((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate) := by
  have ha : (k₁ : ℝ) / dep.rate ≤ (k₂ : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h12) dep.rate_pos.le
  have h := unifiedWorld_devTimeOf_sub_bounds dep p (some (dep.device r))
    (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ha
  have hd : (k₂ : ℝ) / dep.rate - (k₁ : ℝ) / dep.rate = ((k₂ : ℝ) - (k₁ : ℝ)) / dep.rate := by
    ring
  rw [hd] at h
  exact h

/-- Deterministic bound on `out k - asked b'` whenever `b' * outBlock ≤ k`. -/
theorem unifiedWorld_out_sub_asked_le_of_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {b' k : ℕ} (hbk : b' * dep.devBlockSize (some (dep.device r)) ≤ k) :
    ((unifiedWorld dep p).speaker r).out k - ((unifiedWorld dep p).speaker r).asked b'
      ≤ Real.exp maxClockLogRate
        * (((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
          + dep.speakerLead r) := by
  set θ := extractHyper p.1
  set ω := extractDyn p.2
  have hreq_le_pre : PathSample.requestAt θ ω dep r b' ≤ PathSample.speakerPrePause θ ω dep r b' := by
    unfold PathSample.speakerPrePause
    refine le_trans ?_ (StreamingWorld.le_fifoMax _ b')
    exact le_add_of_nonneg_right
      (PathSample.devCbJitter_nonneg θ ω dep (some (dep.device r)) b' _)
  have hpre_le_ask : PathSample.speakerPrePause θ ω dep r b'
      ≤ ((unifiedWorld dep p).speaker r).asked b' :=
    GenerativeWorld.le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _
  have ha : (((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      ≤ (k : ℝ) / dep.rate := by
    have h1 : (((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate)
        ≤ (k : ℝ) / dep.rate :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hbk) dep.rate_pos.le
    linarith [dep.speakerLead_pos r]
  have hdt := (unifiedWorld_devTimeOf_sub_bounds dep p (some (dep.device r))
    (PathSample.devStartTime ω (dep.device r)) ha).2
  have hsub : (k : ℝ) / dep.rate
      - (((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      = ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
        + dep.speakerLead r := by ring
  rw [hsub] at hdt
  have hreq_le_ask : PathSample.requestAt θ ω dep r b' ≤ ((unifiedWorld dep p).speaker r).asked b' :=
    hreq_le_pre.trans hpre_le_ask
  change PathSample.devTimeOf θ ω dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r)) ((k : ℝ) / dep.rate)
    - ((unifiedWorld dep p).speaker r).asked b' ≤ _
  change PathSample.devTimeOf θ ω dep (some (dep.device r))
      (PathSample.devStartTime ω (dep.device r))
      ((((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) / dep.rate - dep.speakerLead r))
    ≤ ((unifiedWorld dep p).speaker r).asked b' at hreq_le_ask
  linarith

/-- Deterministic bound on `out k - asked b` for any `k ∈ (w.speaker r).block b`. -/
theorem unifiedWorld_out_sub_asked_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {b k : ℕ} (hk : k ∈ ((unifiedWorld dep p).speaker r).block b) :
    ((unifiedWorld dep p).speaker r).out k - ((unifiedWorld dep p).speaker r).asked b
      ≤ Real.exp maxClockLogRate
        * (dep.speakerLead r + (AlgConfig.ofDeployment dep).outBlockDur r) := by
  have hk_mem : b * dep.devBlockSize (some (dep.device r)) ≤ k
      ∧ k < (b + 1) * dep.devBlockSize (some (dep.device r)) := by
    simp only [PlaybackDevice.block, List.mem_range'] at hk
    obtain ⟨m, hm, rfl⟩ := hk
    rw [one_mul]
    change m < (b + 1) * dep.devBlockSize (some (dep.device r))
      - b * dep.devBlockSize (some (dep.device r)) at hm
    change b * dep.devBlockSize (some (dep.device r)) ≤ b * dep.devBlockSize (some (dep.device r)) + m
      ∧ b * dep.devBlockSize (some (dep.device r)) + m
        < (b + 1) * dep.devBlockSize (some (dep.device r))
    have hmul : (b + 1) * dep.devBlockSize (some (dep.device r))
        = b * dep.devBlockSize (some (dep.device r)) + dep.devBlockSize (some (dep.device r)) := by
      rw [add_mul, one_mul]
    omega
  have h1 := unifiedWorld_out_sub_asked_le_of_le dep p r hk_mem.1
  have hdiff : ((k : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
      ≤ (AlgConfig.ofDeployment dep).outBlockDur r := by
    have hlt : (k : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
        ≤ (dep.devBlockSize (some (dep.device r)) : ℝ) := by
      have hnat : k ≤ b * dep.devBlockSize (some (dep.device r))
          + dep.devBlockSize (some (dep.device r)) := by
        have hmul : (b + 1) * dep.devBlockSize (some (dep.device r))
            = b * dep.devBlockSize (some (dep.device r))
              + dep.devBlockSize (some (dep.device r)) := by rw [add_mul, one_mul]
        omega
      have hcast : (k : ℝ) ≤ ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
          + (dep.devBlockSize (some (dep.device r)) : ℝ) := by exact_mod_cast hnat
      linarith
    have hob : (AlgConfig.ofDeployment dep).outBlockDur r
        = (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate := by
      unfold AlgConfig.outBlockDur
      rw [outBlock_eq dep r]; rfl
    rw [hob]
    exact div_le_div_of_nonneg_right hlt dep.rate_pos.le
  have h2 : Real.exp maxClockLogRate
      * (((k : ℝ) - ((b * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
        + dep.speakerLead r)
      ≤ Real.exp maxClockLogRate
        * (dep.speakerLead r + (AlgConfig.ofDeployment dep).outBlockDur r) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  exact h1.trans h2

/-- When a capture handover `b` is kept (`frames ≠ []`), its first frame is `b * capBlock`, every
frame in it is `< (b + 1) * capBlock`, and `handed b - capture (b * capBlock) ≤ exp κ * capBufDur`.
-/
private theorem unifiedWorld_brings_nonempty (dep : Deployment H R) (p : UnifiedSpace H R) (b : ℕ)
    (hne : (((unifiedWorld dep p).source.brings b).map
      fun n => (n, (unifiedWorld dep p).target n)).isEmpty = false) :
    (((((unifiedWorld dep p).source.brings b).map
        fun n => (n, (unifiedWorld dep p).target n)).head?.map Prod.fst).getD
        (b * (AlgConfig.ofDeployment dep).capBlock))
      = b * (AlgConfig.ofDeployment dep).capBlock
    ∧ (∀ f ∈ (((unifiedWorld dep p).source.brings b).map
        fun n => (n, (unifiedWorld dep p).target n)).map Prod.fst,
        f < b * (AlgConfig.ofDeployment dep).capBlock + (AlgConfig.ofDeployment dep).capBlock)
    ∧ (unifiedWorld dep p).source.handed b
        - (unifiedWorld dep p).source.capture (b * (AlgConfig.ofDeployment dep).capBlock)
        ≤ Real.exp maxClockLogRate * (AlgConfig.ofDeployment dep).capBufDur := by
  set w := unifiedWorld dep p
  have hcb_pos : 0 < dep.devBlockSize none := dep.devBlockSize_pos none
  have hkept : w.source.kept b = true := by
    by_contra hk
    have hkf : w.source.kept b = false := Bool.eq_false_iff.mpr hk
    simp [CaptureDevice.brings, hkf] at hne
  have hbr : w.source.brings b
      = List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) := by
    unfold CaptureDevice.brings CaptureDevice.block
    rw [hkept]
    change List.range' (b * dep.devBlockSize none)
      ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none) = _
    have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none
        = dep.devBlockSize none := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [hsub]
  have hcapBlock : (AlgConfig.ofDeployment dep).capBlock = dep.devBlockSize none := capBlock_eq dep
  refine ⟨?_, ?_, ?_⟩
  · rw [hcapBlock, hbr]
    cases hsz : dep.devBlockSize none with
    | zero => omega
    | succ m => simp [List.range']
  · intro f hf
    rw [hcapBlock]
    rw [List.map_map] at hf
    simp only [Function.comp_def, hbr, List.mem_map, List.mem_range'] at hf
    obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := hf
    omega
  · rw [hcapBlock]
    have hlt : w.source.handed b
        < w.source.capture ((b + dep.captureBuffer) * dep.devBlockSize none) := by
      change decide (w.source.handed b
        < w.source.capture ((b + dep.captureBuffer) * dep.devBlockSize none)) = true at hkept
      exact decide_eq_true_eq.mp hkept
    have hsub := (unifiedWorld_capture_sub_bounds dep p
      (Nat.mul_le_mul_right (dep.devBlockSize none) (Nat.le_add_right b dep.captureBuffer))).2
    have hdiff : ((((b + dep.captureBuffer) * dep.devBlockSize none : ℕ) : ℝ)
          - ((b * dep.devBlockSize none : ℕ) : ℝ)) / dep.rate
        = (AlgConfig.ofDeployment dep).capBufDur := by
      unfold AlgConfig.capBufDur AlgConfig.blockDur
      rw [hcapBlock]
      change ((((b + dep.captureBuffer) * dep.devBlockSize none : ℕ) : ℝ)
          - ((b * dep.devBlockSize none : ℕ) : ℝ)) / dep.rate
        = (dep.captureBuffer : ℝ) * ((dep.devBlockSize none : ℝ) / dep.rate)
      push_cast; ring
    rw [hdiff] at hsub
    linarith

end PhysicalClockDeviceBounds

/-! ## Section 3: Deterministic Kernel List, Median, Held-Interval & Transport Helpers -/

section KernelListHelpers

theorem mergeSortedK_mem (xs ys : List ℝ) (z : ℝ) :
    z ∈ mergeSortedK xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeSortedK]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [mergeSortedK]
      | cons y ys ihy =>
          unfold mergeSortedK
          split_ifs
          · simp only [List.mem_cons, ihx]; tauto
          · simp only [List.mem_cons, ihy]; tauto

theorem mergeSortedK_length (xs ys : List ℝ) :
    (mergeSortedK xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeSortedK]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [mergeSortedK]
      | cons y ys ihy =>
          unfold mergeSortedK
          split_ifs
          · simp only [List.length_cons, ihx]; omega
          · simp only [List.length_cons, ihy]; omega

theorem mergeSortK_mem (fuel : ℕ) (xs : List ℝ) (z : ℝ) :
    z ∈ mergeSortK fuel xs ↔ z ∈ xs := by
  induction fuel generalizing xs with
  | zero => simp [mergeSortK]
  | succ fuel ih =>
      unfold mergeSortK
      split_ifs with h
      · rfl
      · rw [mergeSortedK_mem, ih, ih]
        constructor
        · rintro (h1 | h2)
          · exact List.mem_of_mem_take h1
          · exact List.mem_of_mem_drop h2
        · intro hz
          have hsp : xs.take (xs.length / 2) ++ xs.drop (xs.length / 2) = xs :=
            List.take_append_drop _ _
          rw [← hsp, List.mem_append] at hz
          exact hz

theorem mergeSortK_length (fuel : ℕ) (xs : List ℝ) :
    (mergeSortK fuel xs).length = xs.length := by
  induction fuel generalizing xs with
  | zero => simp [mergeSortK]
  | succ fuel ih =>
      unfold mergeSortK
      split_ifs with h
      · rfl
      · rw [mergeSortedK_length, ih, ih, List.length_take, List.length_drop]
        omega

/-- Every nonempty list's `medianK` is an actual element of the list. -/
theorem medianK_mem {xs : List ℝ} (hne : xs ≠ []) :
    medianK xs ∈ xs := by
  unfold medianK
  set s := mergeSortK xs.length xs
  have hlen : s.length = xs.length := mergeSortK_length xs.length xs
  have hpos : 0 < s.length := by
    rw [hlen]; exact List.length_pos_of_ne_nil hne
  have hneS : s.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hpos)
  dsimp only
  rw [hneS]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlt : s.length / 2 < s.length := Nat.div_lt_self hpos (by omega)
  have hget : s.getD (s.length / 2) s0 = s[s.length / 2] := by
    simp [List.getD, hlt]
  rw [hget]
  exact (mergeSortK_mem xs.length xs _).mp (List.getElem_mem hlt)

theorem pushBounded_mem {α : Type} (cap : ℕ) (x : α) (xs : List α) {y : α}
    (hy : y ∈ pushBounded cap x xs) : y ∈ xs ∨ y = x := by
  unfold pushBounded at hy
  have h1 := List.mem_of_mem_drop hy
  rwa [List.mem_append, List.mem_singleton] at h1

theorem pushBounded_length {α : Type} (cap : ℕ) (x : α) (xs : List α) :
    (pushBounded cap x xs).length = min cap (xs.length + 1) := by
  unfold pushBounded
  rw [List.length_drop, List.length_append, List.length_singleton]
  omega

theorem pushBounded_consec {α : Type} {cap b : ℕ} (hcap : 1 ≤ cap)
    (xs : List (ℕ × α)) (v : α)
    (hxs : ∀ (i : ℕ) (hi : i < xs.length), xs[i].1 + xs.length = b + i) :
    ∀ (i : ℕ) (hi : i < (pushBounded cap (b, v) xs).length),
      (pushBounded cap (b, v) xs)[i].1 + (pushBounded cap (b, v) xs).length = (b + 1) + i := by
  intro i hi
  set ys := xs ++ [(b, v)]
  have hylen : ys.length = xs.length + 1 := by simp [ys]
  have hlen : (pushBounded cap (b, v) xs).length = ys.length - (ys.length - cap) := by
    unfold pushBounded; rw [List.length_drop]
  have hidx_lt : (ys.length - cap) + i < ys.length := by omega
  have hget : (pushBounded cap (b, v) xs)[i] = ys[(ys.length - cap) + i]'hidx_lt := by
    simp only [pushBounded, List.getElem_drop]; rfl
  rw [hget, hlen]
  by_cases hlt : (ys.length - cap) + i < xs.length
  · have hyget : (ys[(ys.length - cap) + i]'hidx_lt).1 = (xs[(ys.length - cap) + i]'hlt).1 := by
      simp only [ys, List.getElem_append_left hlt]
    rw [hyget]
    have hprev := hxs ((ys.length - cap) + i) hlt
    omega
  · have heq : (ys.length - cap) + i = xs.length := by omega
    have hge : xs.length ≤ (ys.length - cap) + i := by omega
    have hyget : (ys[(ys.length - cap) + i]'hidx_lt).1 = b := by
      simp only [ys, List.getElem_append_right hge]
      have h0 : (ys.length - cap) + i - xs.length = 0 := by omega
      simp
    rw [hyget]
    omega

private theorem coalesceInterval_snd_le (lo hi M : ℕ) (held : List (ℕ × ℕ))
    (hhi : hi ≤ M) (hheld : ∀ iv ∈ held, iv.2 ≤ M) :
    ∀ iv ∈ coalesceInterval lo hi held, iv.2 ≤ M := by
  induction held generalizing lo hi with
  | nil =>
      intro iv hiv
      simp only [coalesceInterval, List.mem_singleton] at hiv
      rw [hiv]; exact hhi
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      intro iv hiv
      unfold coalesceInterval at hiv
      have hb : b ≤ M := hheld (a, b) (List.mem_cons_self ..)
      have htl : ∀ iv ∈ tl, iv.2 ≤ M := fun iv h => hheld iv (List.mem_cons_of_mem _ h)
      split_ifs at hiv with h1 h2
      · rcases List.mem_cons.mp hiv with rfl | hrest
        · exact hhi
        · exact hheld iv hrest
      · rcases List.mem_cons.mp hiv with rfl | hrest
        · exact hb
        · exact ih lo hi hhi htl iv hrest
      · exact ih (min lo a) (max hi b) (max_le hhi hb) htl iv hiv

private theorem mergeHeldBlocks_snd_le (cb M : ℕ) (held : List (ℕ × ℕ)) (frames : List ℕ)
    (hheld : ∀ iv ∈ held, iv.2 ≤ M) (hfr : ∀ f ∈ frames, f < M) :
    ∀ iv ∈ mergeHeldBlocks cb held frames, iv.2 ≤ M := by
  unfold mergeHeldBlocks
  induction frames generalizing held with
  | nil => exact hheld
  | cons f fs ih =>
      rw [List.foldl_cons]
      apply ih _ _ (fun x hx => hfr x (List.mem_cons_of_mem _ hx))
      split
      · exact coalesceInterval_snd_le _ _ M held (hfr f List.mem_cons_self) hheld
      · exact hheld

private theorem addHeldFrames_snd_le (cb cap M : ℕ) (held : List (ℕ × ℕ)) (frames : List ℕ)
    (hheld : ∀ iv ∈ held, iv.2 ≤ M) (hfr : ∀ f ∈ frames, f < M) :
    ∀ iv ∈ addHeldFrames cb cap held frames, iv.2 ≤ M := by
  cases frames with
  | nil => exact hheld
  | cons f fs =>
      intro iv hiv
      unfold addHeldFrames at hiv
      exact mergeHeldBlocks_snd_le cb M held (f :: fs) hheld hfr iv (List.mem_of_mem_drop hiv)

private theorem candPlayableLoop_mem (held : List (ℕ × ℕ)) (base d q : ℕ)
    (h : candPlayableLoop held base d = true) (hl : base ≤ q) (hu : q ≤ base + d) :
    frameHeld held q = true := by
  induction d with
  | zero => rw [show q = base by omega]; exact h
  | succ d ih =>
      rw [candPlayableLoop, Bool.and_eq_true] at h
      by_cases he : q = base + d + 1
      · exact he.symm ▸ h.1
      · exact ih h.2 (by omega)

/-- If `candPlayableK la held x = true` and every held interval has `iv.2 ≤ M`, then `0 ≤ x` and
`x < M`. -/
private theorem candPlayableK_lt_of_snd_le (la M : ℕ) (held : List (ℕ × ℕ)) {x : ℝ}
    (hc : candPlayableK la held x = true) (hheld : ∀ iv ∈ held, iv.2 ≤ M) :
    0 ≤ x ∧ x < (M : ℝ) := by
  unfold candPlayableK at hc
  by_cases hneg : AlgScalar.lt x s0 = true
  · simp only [hneg, ↓reduceIte] at hc; cases hc
  · simp only [hneg] at hc
    have hx0 : 0 ≤ x := not_lt.mp fun hlt => hneg (decide_eq_true hlt)
    unfold candWindow at hc
    have hfh := candPlayableLoop_mem held _ _ (AlgScalar.floorNat x) hc (by omega) (by omega)
    unfold frameHeld at hfh
    rw [List.any_eq_true] at hfh
    obtain ⟨iv, hiv_mem, hiv_ok⟩ := hfh
    simp only [decide_eq_true_eq] at hiv_ok
    have hltM : Nat.floor x < M := lt_of_lt_of_le hiv_ok.2 (hheld iv hiv_mem)
    have hltR : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcast : ((Nat.floor x : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hltM
    exact ⟨hx0, lt_of_lt_of_le hltR hcast⟩

theorem safeDevReport_bounds {tol : ℝ} (htol : 0 ≤ tol) (refOff now rep : ℝ) :
    now + refOff - tol ≤ safeDevReport tol refOff now rep
      ∧ safeDevReport tol refOff now rep ≤ now + refOff + tol := by
  unfold safeDevReport
  change now + refOff - tol ≤ max (now + refOff - tol) (min (now + refOff + tol) rep)
    ∧ max (now + refOff - tol) (min (now + refOff + tol) rep) ≤ now + refOff + tol
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem safeOutReport_bounds (dep : Deployment H R) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (r : Fin R) (now rep : ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let sp := outClampSpan cfg (2 * knobs.devWinHalf + 1) r
    now + dep.speakerLead r - 2 * sp - knobs.devClampTol ≤ safeOutReport cfg knobs r now rep
      ∧ safeOutReport cfg knobs r now rep
        ≤ now + ((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r + knobs.devClampTol := by
  intro cfg sp
  have hsp_nn : 0 ≤ sp := add_nonneg (dep.speakerLead_pos r).le
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le))
  have htol : 0 ≤ sp + knobs.devClampTol := add_nonneg hsp_nn hk.devClampTol_pos.le
  have hbd := safeDevReport_bounds htol
    (sSub (sMul (sMul physRateBoundK physRateBoundK) (cfg.speakerLead r)) sp) now rep
  have h1le : (1 : ℝ) ≤ (physRateBoundK : ℝ) * (physRateBoundK : ℝ) := by
    rw [physRateBoundK_real]; norm_num
  have hlead_pos := dep.speakerLead_pos r
  change now + (((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r - sp) - (sp + knobs.devClampTol)
      ≤ safeOutReport cfg knobs r now rep
    ∧ safeOutReport cfg knobs r now rep
      ≤ now + (((physRateBoundK : ℝ) * (physRateBoundK : ℝ)) * dep.speakerLead r - sp) + (sp + knobs.devClampTol) at hbd
  exact ⟨by nlinarith, by linarith⟩

theorem gateOutbound_mem' [DecidableEq H] {p : DerivedParams ℝ} {capBlock : ℕ} {now : ℝ}
    {log : List ((AlgLane × H) × List (ℝ × ℕ))}
    {cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))}
    {c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)}
    (hc : c ∈ (gateOutbound p capBlock now log cands).2) :
    c ∈ cands := by
  unfold gateOutbound at hc
  have hgen : ∀ (initL : List ((AlgLane × H) × List (ℝ × ℕ)))
      (initS : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
      (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))),
      c ∈ (xs.foldl (fun (acc : List ((AlgLane × H) × List (ℝ × ℕ)) ×
          List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) x =>
        let ln := laneOfMsg x.2.1 x.2.2
        let (mCap, fCap) := laneBudget p ln
        let fCost := if x.2.2.isSome then capBlock else 0
        let recent := (assocGet acc.1 (ln, x.1) []).filter fun y =>
          AlgScalar.lt (sSub now physRateBoundK) y.1
        let usedF := recent.foldl (fun s y => s + y.2) 0
        if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
          (assocSet acc.1 (ln, x.1) (recent ++ [(now, fCost)]), x :: acc.2)
        else acc) (initL, initS)).2 →
      c ∈ initS ∨ c ∈ xs := by
    intro initL initS xs
    induction xs generalizing initL initS with
    | nil => intro h; exact Or.inl h
    | cons x xs ih =>
        intro h
        dsimp only [List.foldl_cons] at h
        by_cases hok :
            (decide (((assocGet initL (laneOfMsg x.2.1 x.2.2, x.1) []).filter fun y =>
                AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
                ≤ (laneBudget p (laneOfMsg x.2.1 x.2.2)).1)
              && decide (((assocGet initL (laneOfMsg x.2.1 x.2.2, x.1) []).filter fun y =>
                AlgScalar.lt (sSub now physRateBoundK) y.1).foldl (fun s y => s + y.2) 0
                + (if x.2.2.isSome then capBlock else 0)
                ≤ (laneBudget p (laneOfMsg x.2.1 x.2.2)).2)) = true
        · simp only [hok, ↓reduceIte] at h
          rcases ih _ _ h with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | htl
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl htl
          · exact Or.inr (List.mem_cons_of_mem x h2)
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
          rcases ih _ _ h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem x h2)
  rw [List.mem_reverse] at hc
  rcases hgen log [] cands hc with h0 | h1
  · cases h0
  · exact h1

theorem mem_sendAll_inFlight_reached_eq [DecidableEq H] {Msg : Type} (w : World H R)
    (h : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)}
    (hm : m ∈ (st.sendAll w h t held sends).inFlight) :
    m ∈ st.inFlight ∨
      ∃ dst msg cs q, (dst, msg, cs) ∈ sends ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, cs.authorize held)
        ∧ m.reached = w.network.reach h dst t q ∧ t < m.reached ∧ m.reached ≤ m.arrival := by
  induction sends generalizing st with
  | nil => exact Or.inl hm
  | cons hd tl ih =>
      rcases hd with ⟨dst, msg, cs⟩
      simp only [CodedState.sendAll, List.foldl_cons] at hm
      rcases ih _ hm with h1 | h2
      · unfold CodedState.send at h1
        dsimp only at h1
        cases hdel : w.network.deliver h dst t (st.sentCount h dst) with
        | none => rw [hdel] at h1; exact Or.inl h1
        | some a =>
            rw [hdel] at h1
            rcases List.mem_append.mp h1 with hst | hnew
            · exact Or.inl hst
            · rw [List.mem_singleton] at hnew
              subst hnew
              obtain ⟨h1', h2'⟩ := w.network.reach_mem h dst t (st.sentCount h dst) a hdel
              exact Or.inr ⟨dst, msg, cs, st.sentCount h dst, List.mem_cons_self .., rfl, rfl,
                rfl, rfl, h1', h2'⟩
      · obtain ⟨dst', msg', cs', q, hmem', ho, hd', hc, hr0, ht1, ht2⟩ := h2
        exact Or.inr ⟨dst', msg', cs', q, List.mem_cons_of_mem _ hmem', ho, hd', hc, hr0, ht1, ht2⟩

theorem mem_sendAll_inFlight_reached [DecidableEq H] {Msg : Type} (w : World H R)
    (h : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)}
    (hm : m ∈ (st.sendAll w h t held sends).inFlight) :
    m ∈ st.inFlight ∨
      ∃ dst msg cs, (dst, msg, cs) ∈ sends ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, cs.authorize held) ∧ t < m.reached ∧ m.reached ≤ m.arrival := by
  induction sends generalizing st with
  | nil => exact Or.inl hm
  | cons hd tl ih =>
      rcases hd with ⟨dst, msg, cs⟩
      simp only [CodedState.sendAll, List.foldl_cons] at hm
      rcases ih _ hm with h1 | h2
      · unfold CodedState.send at h1
        dsimp only at h1
        cases hdel : w.network.deliver h dst t (st.sentCount h dst) with
        | none => rw [hdel] at h1; exact Or.inl h1
        | some a =>
            rw [hdel] at h1
            rcases List.mem_append.mp h1 with hst | hnew
            · exact Or.inl hst
            · rw [List.mem_singleton] at hnew
              subst hnew
              obtain ⟨h1', h2'⟩ := w.network.reach_mem h dst t (st.sentCount h dst) a hdel
              exact Or.inr ⟨dst, msg, cs, List.mem_cons_self .., rfl, rfl, rfl, h1', h2'⟩
      · obtain ⟨dst', msg', cs', hmem', ho, hd', hc, ht1, ht2⟩ := h2
        exact Or.inr ⟨dst', msg', cs', List.mem_cons_of_mem _ hmem', ho, hd', hc, ht1, ht2⟩

theorem mem_sendAll_inFlight_exact' [DecidableEq H] {Msg : Type} (w : World H R)
    (h : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) {m : InFlight H (Msg × CodedSend)}
    (hm : m ∈ (st.sendAll w h t held sends).inFlight) :
    m ∈ st.inFlight ∨
      ∃ dst msg cs, (dst, msg, cs) ∈ sends ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, cs.authorize held) ∧ t < m.arrival := by
  rcases mem_sendAll_inFlight_reached w h t held sends st hm with h1 | ⟨d, ms, cs, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl h1
  · exact Or.inr ⟨d, ms, cs, h2, h3, h4, h5, lt_of_lt_of_le h6 h7⟩

theorem dueFrom_mono_time' {Msg : Type} {st : State H R Msg} {w : World H R}
    {t₁ t₂ : Time} (hle : t₁ ≤ t₂) (hd : st.DueFrom w t₂) : st.DueFrom w t₁ :=
  ⟨hle.trans hd.1, fun r => hle.trans (hd.2.1 r),
    fun m hm => hle.trans (hd.2.2.1 m hm), fun u hu => hle.trans (hd.2.2.2 u hu)⟩

theorem dueFrom_le_of_mem_due' [DecidableEq H] {Msg : Type} {st : State H R Msg}
    {w : World H R} {t : Time} (hd : st.DueFrom w t) {e : Due R} (he : e ∈ st.due) :
    t ≤ (st.key w e).1 := by
  rcases st.mem_due he with rfl | ⟨r, rfl⟩ | ⟨idx, hidx, rfl⟩ | ⟨idx, hidx, rfl⟩
  · exact hd.1
  · exact hd.2.1 r
  · simpa [State.key, List.getElem?_eq_getElem hidx] using hd.2.2.1 _ (List.getElem_mem hidx)
  · simpa [State.key, List.getElem?_eq_getElem hidx] using hd.2.2.2 _ (List.getElem_mem hidx)

end KernelListHelpers

/-! ## Section 4: Inductive Causal Freshness & Device-Ring Invariant -/

section TightCausalInvariant

variable [DecidableEq H]

/-- Current `AlgState` of host `h` after step `n` of `unifiedTightSolution`. -/
def tightHostStateAt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) : AlgState H R ℝ :=
  runTightHost (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep lookahead c knobs) h
    ((((unifiedTightSolution dep lookahead c knobs).states w la n).views h).map toAlgEvent)

/-- Causal validity of a kept capture reference `(first, capRead)` emitted by `dep.sender`. -/
private def TightGoodAudio (dep : Deployment H R) (p : UnifiedSpace H R)
    (first : ℕ) (capRead : ℝ) : Prop :=
  ∃ bc : ℕ,
    first = bc * (AlgConfig.ofDeployment dep).capBlock
    ∧ capRead ≤ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed bc)
    ∧ (unifiedWorld dep p).source.handed bc - (unifiedWorld dep p).source.capture first
        ≤ Real.exp maxClockLogRate * (AlgConfig.ofDeployment dep).capBufDur

/-- Causal validity of an in-flight message in `CodedState.inFlight`. -/
private def TightGoodInFlight (dep : Deployment H R) (p : UnifiedSpace H R)
    (m : InFlight H (AlgMsg H R ℝ × CodedSend)) : Prop :=
  (m.destination = dep.sender → m.contents.2 = .raw ∅)
  ∧ match m.contents.1 with
    | .ping t1 => ∃ s₁ : Time, s₁ < m.arrival ∧ ((unifiedWorld dep p).clock m.origin).read s₁ = t1
    | .pong t1 _ t3 =>
        m.origin = dep.sender →
          ∃ s₁ s₃ : Time, s₁ < s₃ ∧ s₃ < m.arrival
            ∧ ((unifiedWorld dep p).clock m.destination).read s₁ = t1
            ∧ ((unifiedWorld dep p).clock dep.sender).read s₃ = t3
    | .audio _ first capRead _ _ _ =>
        m.origin = dep.sender → TightGoodAudio dep p first capRead
    | .feedback _ _ _ => m.origin ≠ dep.sender
    | .sync _ => True

/-- Inductive causal invariant for `unifiedTightSolution` at step `n` on `UnifiedWorld`. -/
private structure TightCausalInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  cache_good :
    ∀ entry ∈ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).cache,
      TightGoodAudio dep p entry.2.1 entry.2.2.1
  pend_good :
    ∀ peer t1 t2,
      assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).pend
          peer none
        = some (t1, t2) →
      ∃ s₁ a₂ : Time, s₁ < a₂
        ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
            n).toState.DueFrom (unifiedWorld dep p) a₂
        ∧ ((unifiedWorld dep p).clock peer).read s₁ = t1
  inFlight_good :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      TightGoodInFlight dep p m
  pongFence_good :
    ∀ h t1 t3 t4, h ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).pongFence
        = some (t1, t3, t4) →
      ∃ s₁ s₃ s₄ : Time, s₁ < s₃ ∧ s₃ < s₄
        ∧ ((unifiedWorld dep p).clock h).read s₁ = t1
        ∧ ((unifiedWorld dep p).clock dep.sender).read s₃ = t3
        ∧ ((unifiedWorld dep p).clock h).read s₄ = t4
        ∧ t4 - t1 ≤ knobs.syncWin * (physRateBoundK : ℝ)
  capRef_good :
    ∀ h ref refRead tgtLat,
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).capRef
        = some (ref, refRead, tgtLat) →
      TightGoodAudio dep p ref refRead
  sender_held_le :
    ((tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).capRef = none →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).held = [])
    ∧ (∀ ref refRead tgtLat,
        (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).capRef
          = some (ref, refRead, tgtLat) →
        ref ≤ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
            n).handedNext * (AlgConfig.ofDeployment dep).capBlock
        ∧ ∀ iv ∈ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).held,
            iv.2 ≤ ref + (AlgConfig.ofDeployment dep).capBlock)
  sender_outRing_good :
    ∀ r : Fin R, dep.host r = dep.sender →
      assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).outCount
          r 0
        = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).askedNext r
      ∧ (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).outRing
          r []).length ≤ (tightParamsOfDeployment dep lookahead c knobs).devWin
      ∧ (∀ (i : ℕ)
          (hi : i < (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la
            dep.sender n).outRing r []).length),
          (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la
            dep.sender n).outRing r [])[i].1
            + (assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la
              dep.sender n).outRing r []).length
            = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
                n).askedNext r + i)
      ∧ (∀ e ∈ assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la
            dep.sender n).outRing r [],
          ((unifiedWorld dep p).clock dep.sender).read (((unifiedWorld dep p).speaker r).asked e.1)
            + dep.speakerLead r - 2 * outClampSpan (AlgConfig.ofDeployment dep) (2 * knobs.devWinHalf + 1) r
            - knobs.devClampTol
            - (e.1 : ℝ) * (AlgConfig.ofDeployment dep).outBlockDur r ≤ e.2)

theorem sendAll_views_eq {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).views = st.views := by
  induction sends generalizing st with
  | nil => rfl
  | cons _ _ ih =>
      simp only [CodedState.sendAll, List.foldl_cons]
      exact ih _

theorem tightHostStateAt_handle_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (n : ℕ) (h h' : H)
    (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv : st0.views = ((unifiedTightSolution dep lookahead c knobs).states w la n).views) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    runTightHost cfg tp h'
      (((st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).views h').map
        toAlgEvent)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := by
  dsimp only
  have hvs : (st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).views h'
      = Function.update st0.views h (st0.views h ++ [⟨(w.clock h).read t, obs⟩]) h' := by
    simp only [CodedState.handle, sendAll_views_eq, CodedState.observe]
  rw [hvs, hv]
  by_cases hEq : h' = h
  · subst hEq
    simp only [Function.update_self, ↓reduceIte, List.map_append, List.map_singleton]
    exact runTightHost_concat _ _ _ _ _
  · simp only [Function.update_of_ne hEq, hEq, ↓reduceIte]; rfl

theorem tightHostStateAt_step_sends_reached_eq (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (n : ℕ) (h : H)
    (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv : st0.views = ((unifiedTightSolution dep lookahead c knobs).states w la n).views)
    {m : InFlight H (AlgMsg H R ℝ × CodedSend)}
    (hm : m ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).inFlight) :
    m ∈ st0.inFlight ∨
      ∃ dst msg sym? q,
        (dst, msg, sym?) ∈
          (stepHost (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep lookahead c knobs) h
            (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t, toAlgObs obs⟩).2.sends
        ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, (codedSendOf
            (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
            (AlgConfig.ofDeployment dep).capBlock sym?).authorize (st0.held h ∪ obs.frames))
        ∧ m.reached = w.network.reach h dst t q ∧ t < m.reached ∧ m.reached ≤ m.arrival := by
  dsimp only [CodedState.handle] at hm
  rcases mem_sendAll_inFlight_reached_eq w h t _ _ _ hm with hold | hnew
  · exact Or.inl hold
  · obtain ⟨dst, msg, cs, q, hcs, ho, hd, hc, hr0, ht1, ht2⟩ := hnew
    rw [hv] at hcs
    rw [unifiedTightSolution_append] at hcs
    simp only [AlgAction.toCodedAction, List.mem_map] at hcs
    obtain ⟨⟨dst', msg', sym?⟩, hmem', heq⟩ := hcs
    injection heq with hd' hrest; injection hrest with hm' hcs'
    subst hd'; subst hm'; subst hcs'
    exact Or.inr ⟨dst', msg', sym?, q, hmem', ho, hd, hc, hr0, ht1, ht2⟩

theorem tightHostStateAt_step_sends_reached (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (n : ℕ) (h : H)
    (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv : st0.views = ((unifiedTightSolution dep lookahead c knobs).states w la n).views)
    {m : InFlight H (AlgMsg H R ℝ × CodedSend)}
    (hm : m ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).inFlight) :
    m ∈ st0.inFlight ∨
      ∃ dst msg sym?,
        (dst, msg, sym?) ∈
          (stepHost (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep lookahead c knobs) h
            (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t, toAlgObs obs⟩).2.sends
        ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, (codedSendOf
            (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
            (AlgConfig.ofDeployment dep).capBlock sym?).authorize (st0.held h ∪ obs.frames))
        ∧ t < m.reached ∧ m.reached ≤ m.arrival := by
  dsimp only [CodedState.handle] at hm
  rcases mem_sendAll_inFlight_reached w h t _ _ _ hm with hold | hnew
  · exact Or.inl hold
  · obtain ⟨dst, msg, cs, hcs, ho, hd, hc, ht1, ht2⟩ := hnew
    rw [hv] at hcs
    rw [unifiedTightSolution_append] at hcs
    simp only [AlgAction.toCodedAction, List.mem_map] at hcs
    obtain ⟨⟨dst', msg', sym?⟩, hmem', heq⟩ := hcs
    injection heq with h1 h2
    injection h2 with h3 h4
    subst h1; subst h3; subst h4
    exact Or.inr ⟨dst', msg', sym?, hmem', ho, hd, hc, ht1, ht2⟩

theorem tightHostStateAt_step_sends_mem (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (n : ℕ) (h : H)
    (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv : st0.views = ((unifiedTightSolution dep lookahead c knobs).states w la n).views)
    {m : InFlight H (AlgMsg H R ℝ × CodedSend)}
    (hm : m ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).inFlight) :
    m ∈ st0.inFlight ∨
      ∃ dst msg sym?,
        (dst, msg, sym?) ∈
          (stepHost (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep lookahead c knobs) h
            (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t, toAlgObs obs⟩).2.sends
        ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, (codedSendOf
            (DerivedParams.fecKPos (tightParamsOfDeployment dep lookahead c knobs))
            (AlgConfig.ofDeployment dep).capBlock sym?).authorize (st0.held h ∪ obs.frames))
        ∧ t < m.arrival := by
  dsimp only [CodedState.handle] at hm
  rcases mem_sendAll_inFlight_exact' w h t _ _ _ hm with hold | hnew
  · exact Or.inl hold
  · obtain ⟨dst, msg, cs, hcs, ho, hd, hc, ht⟩ := hnew
    rw [hv] at hcs
    rw [unifiedTightSolution_append] at hcs
    simp only [AlgAction.toCodedAction, List.mem_map] at hcs
    obtain ⟨⟨dst', msg', sym?⟩, hmem', heq⟩ := hcs
    injection heq with h1 h2
    injection h2 with h3 h4
    subst h1; subst h3; subst h4
    exact Or.inr ⟨dst', msg', sym?, hmem', ho, hd, hc, ht⟩

private theorem gateOutbound_outcome_mem (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (now : ℝ) (o : AlgOutcome H R ℝ) {dst : H} {msg : AlgMsg H R ℝ}
    {sym? : Option (ℕ × ℕ)}
    (hs : (dst, msg, sym?) ∈ (gateOutbound p cfg.capBlock now o.state.log
      ((if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
        ++ o.ctrl.map fun c => (c.1, c.2, none))).2) :
    (h = cfg.sender ∧ ∃ g i, sym? = some (g, i) ∧ (dst, msg, g, i) ∈ o.audio)
    ∨ (sym? = none ∧ (dst, msg) ∈ o.ctrl) := by
  have hmem := gateOutbound_mem' hs
  rw [List.mem_append] at hmem
  rcases hmem with ha | hc
  · by_cases hEq : h = cfg.sender
    · simp only [hEq, ↓reduceIte, List.mem_map] at ha
      obtain ⟨⟨d', m', g, i⟩, hm', heq⟩ := ha
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact Or.inl ⟨hEq, g, i, rfl, hm'⟩
    · simp [hEq] at ha
  · rw [List.mem_map] at hc
    obtain ⟨⟨d', m'⟩, hm', heq⟩ := hc
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact Or.inr ⟨rfl, hm'⟩

theorem stepHost_handed_sends (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (fs : List (ℕ × ℝ)) (rep : ℝ)
    {dst : H} {msg : AlgMsg H R ℝ} {sym? : Option (ℕ × ℕ)}
    (hs : (dst, msg, sym?) ∈ (stepHost cfg p h st ⟨now, .handed fs rep⟩).2.sends) :
    (h = cfg.sender ∧ ∃ g i, sym? = some (g, i) ∧ (dst, msg, g, i) ∈ (stepHanded cfg p h st now fs rep).audio)
    ∨ (sym? = none ∧ (dst, msg) ∈ (stepHanded cfg p h st now fs rep).ctrl) := by
  unfold stepHost at hs; dsimp only at hs
  exact gateOutbound_outcome_mem cfg p h now (stepHanded cfg p h st now fs rep) hs

theorem stepHost_asked_sends (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ)
    {dst : H} {msg : AlgMsg H R ℝ} {sym? : Option (ℕ × ℕ)}
    (hs : (dst, msg, sym?) ∈ (stepHost cfg p h st ⟨now, .asked r outs rep⟩).2.sends) :
    False := by
  unfold stepHost at hs; dsimp only at hs
  rcases gateOutbound_outcome_mem cfg p h now (stepAsked cfg p h st now r outs rep) hs with ha | hc
  · obtain ⟨_, _, _, _, haudio⟩ := ha; simp [stepAsked] at haudio
  · obtain ⟨_, hctrl⟩ := hc; simp [stepAsked] at hctrl

theorem stepHost_received_sends (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (org : H) (cnt : AlgMsg H R ℝ) (br : List ℕ) (stp : ℝ)
    {dst : H} {msg : AlgMsg H R ℝ} {sym? : Option (ℕ × ℕ)}
    (hs : (dst, msg, sym?) ∈ (stepHost cfg p h st ⟨now, .received org cnt br stp⟩).2.sends) :
    (h = cfg.sender ∧ ∃ g i, sym? = some (g, i)
        ∧ (dst, msg, g, i) ∈ (stepReceived cfg p h st now org cnt br stp).audio)
    ∨ (sym? = none ∧ (dst, msg) ∈ (stepReceived cfg p h st now org cnt br stp).ctrl) := by
  unfold stepHost at hs; dsimp only at hs
  exact gateOutbound_outcome_mem cfg p h now (stepReceived cfg p h st now org cnt br stp) hs

theorem stepHost_timer_sends (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) {dst : H} {msg : AlgMsg H R ℝ} {sym? : Option (ℕ × ℕ)}
    (hs : (dst, msg, sym?) ∈ (stepHost cfg p h st ⟨now, .timer⟩).2.sends) :
    sym? = none ∧ (dst, msg) ∈ (stepTimer cfg p h st now).ctrl := by
  unfold stepHost at hs; dsimp only at hs
  rcases gateOutbound_outcome_mem cfg p h now (stepTimer cfg p h st now) hs with ha | hc
  · obtain ⟨hEq, _, _, _, haudio⟩ := ha
    unfold stepTimer at haudio
    simp only [hEq, ↓reduceIte] at haudio
    cases haudio
  · exact hc

/-- A single feedback event can offer only cached symbols, addressed to
the reporting host. The quota uses exactly that host's pre-event log.
The statistics updated by this event do not change the sync payload. -/
theorem receiveFeedback_batch (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (origin : H) (st : AlgState H R ℝ) (now : ℝ) (fbEpoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × AlgSpeakerStats ℝ)) :
    let out := (receiveFeedback cfg p origin st now fbEpoch missing stats).2
    out.length ≤ repairQuota p (repairSlots cfg p now (assocGet st.log (.audioRetx, origin) [])) ∧
    ∀ x ∈ out, x.1 = origin ∧ ∃ e ∈ st.cache,
      x.2.1 = AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false (syncInfoFor p st origin now) ∧
      x.2.2 = (e.1 / p.fecK, e.1 % p.fecK) := by
  let limit := repairQuota p (repairSlots cfg p now (assocGet st.log (.audioRetx, origin) []))
  let Batch := List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)
  let good := fun a : Batch => a.1.length ≤ limit ∧ ∀ x ∈ a.1, x.1 = origin ∧ ∃ e ∈ st.cache,
    x.2.1 = AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false (syncInfoFor p st origin now) ∧
    x.2.2 = (e.1 / p.fecK, e.1 % p.fecK)
  have start : good ([], assocGet st.lastRetx origin []) := ⟨Nat.zero_le _, by simp⟩
  have fold (qs : List ℕ) (f : Batch → ℕ → Batch) (step : ∀ a b, good a → good (f a b))
      (a : Batch) (ha : good a) : good (qs.foldl f a) := by
    induction qs generalizing a with
    | nil => exact ha
    | cons b rest ih => exact ih _ (step a b ha)
  unfold receiveFeedback
  dsimp only
  split
  · refine fold (sortDedupNat missing) _ ?_ _ start
    intro a b ha
    by_cases hc : (decide (a.1.length < limit) && !(a.2.any fun e =>
        e.1 == b && AlgScalar.lt (sSub now e.2) p.knobs.retxCooldown)) = true
    · rw [ite_eq_left hc]
      cases hf : st.cache.find? fun e =>
          e.1 == b && AlgScalar.le (sSub now e.2.2.1) p.knobs.maxLat with
      | none => exact ha
      | some e =>
        refine ⟨?_, fun x hx => ?_⟩
        · rw [List.length_append, List.length_singleton]
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
        · rcases List.mem_append.mp hx with h | h
          · exact ha.2 x h
          rw [List.mem_singleton] at h
          subst x
          exact ⟨rfl,e,List.mem_of_find?_eq_some hf,rfl,rfl⟩
    · rw [ite_eq_right hc]
      exact ha
  · exact start

theorem receiveFeedback_snd_mem (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (origin : H) (st : AlgState H R ℝ) (now : ℝ) (fbEpoch : ℕ) (missing : List ℕ)
    (stats : List (Fin R × AlgSpeakerStats ℝ)) {x : H × AlgMsg H R ℝ × ℕ × ℕ}
    (hx : x ∈ (receiveFeedback cfg p origin st now fbEpoch missing stats).2) :
    x.1 = origin ∧ ∃ e ∈ st.cache,
      ∃ info, x.2.1 = AlgMsg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info := by
  obtain ⟨hd,e,he,hm,_⟩ := (receiveFeedback_batch cfg p origin st now fbEpoch missing stats).2 x hx
  exact ⟨hd,e,he,_,hm⟩

private theorem receiveAudio_snd_mem (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    {dst : H} {msg : AlgMsg H R ℝ}
    (hx : (dst, msg) ∈ (receiveAudio cfg p h st now seq first capRead tgtLat brought).2) :
    ∃ ep ms stats, msg = AlgMsg.feedback ep ms stats := by
  unfold receiveAudio at hx
  dsimp only at hx
  by_cases hcond : ((!(extractBroughtBlocks cfg.capBlock brought |> fun broughtBlocks =>
        let start := (st.rxMax.map (· + 1)).getD 0
        let maxBrought := broughtBlocks.foldl max seq
        let top := max maxBrought (st.rxMax.getD maxBrought)
        (List.range' start (top + 1 - start)).filter fun s => !(broughtBlocks.contains s)).isEmpty)
      && !(let broughtBlocks := extractBroughtBlocks cfg.capBlock brought
        let start := (st.rxMax.map (· + 1)).getD 0
        let maxBrought := broughtBlocks.foldl max seq
        let top := max maxBrought (st.rxMax.getD maxBrought)
        let gap := (List.range' start (top + 1 - start)).filter fun s => !(broughtBlocks.contains s)
        let open1 := sortDedupNat ((st.missing.filter fun s => !(broughtBlocks.contains s)) ++ gap)
        open1.filter fun s => decide (top < s + p.grace)).isEmpty) = true
  · simp only [hcond, ↓reduceIte, List.mem_singleton] at hx
    injection hx with _ h2
    exact ⟨_, _, _, h2⟩
  · have hcf : _ = false := Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hx
    cases hx

theorem tightHostStateAt_zero (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) :
    tightHostStateAt dep lookahead c knobs w la h 0 = AlgState.init knobs.latGrid := rfl

private theorem tightCausalInv_zero (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) :
    TightCausalInv dep lookahead c knobs p la 0 where
  cache_good := by intro e he; simp [tightHostStateAt_zero, AlgState.init] at he
  pend_good := by intro peer t1 t2 h; simp [tightHostStateAt_zero, AlgState.init, assocGet] at h
  inFlight_good := by intro m hm; simp [CodedSolution.states, CodedState.start, State.start] at hm
  pongFence_good := by
    intro h t1 t3 t4 _ hf; simp [tightHostStateAt_zero, AlgState.init] at hf
  capRef_good := by
    intro h ref refRead tgtLat hc; simp [tightHostStateAt_zero, AlgState.init] at hc
  sender_held_le := by
    refine ⟨fun _ => rfl, fun ref refRead tgtLat hc => ?_⟩
    simp [tightHostStateAt_zero, AlgState.init] at hc
  sender_outRing_good := by
    intro r _
    refine ⟨rfl, Nat.zero_le _, fun i hi => by simp [tightHostStateAt_zero, AlgState.init, assocGet] at hi,
      fun e he => by simp [tightHostStateAt_zero, AlgState.init, assocGet] at he⟩

/-- Preservation of `TightCausalInv` across a `.handed b` step. -/
private theorem tightCausalInv_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+)
    {n b : ℕ} (ih : TightCausalInv dep lookahead c knobs p la n)
    (he : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due)
      = some (.handed b)) :
    TightCausalInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  have hst_next : σ.states w la (n + 1)
      = { st.handle σ w la dep.sender (w.source.handed b)
            (.handed ((w.source.brings b).map fun m => (m, w.target m)) (w.source.reported b))
          with handedNext := b + 1 } := by
    change st.step σ w la = _
    unfold CodedState.step; rw [he]; rfl
  have hb_eq : b = st.handedNext := by
    have hmem := (earliest_spec _ _ _ he).1
    simp only [State.due, List.mem_append, List.mem_cons, or_false, List.mem_map,
      List.mem_finRange, reduceCtorEq, exists_false, List.mem_range, and_false] at hmem
    simpa using hmem
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have htime_eq : σ.eventTime w la n = (st.toState.key w (.handed b)).1 := by
    unfold CodedSolution.eventTime; rw [he]
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w (st.toState.key w (.handed b)).1 :=
    st.step_dueFrom σ w la he (htime_eq ▸ hdue_cur)
  set frames := (w.source.brings b).map fun m => (m, w.target m)
  set now := (w.clock dep.sender).read (w.source.handed b)
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .handed frames (w.source.reported b)
  have hstate : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = dep.sender then
          (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ⟨now, .handed frames (w.source.reported b)⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := by
    intro h'
    unfold tightHostStateAt
    rw [hst_next]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h'
      (w.source.handed b) obs st rfl
  obtain ⟨log1, hstS_eq⟩ : ∃ log1,
      tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
      = { (stepHanded cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            now frames (w.source.reported b)).state with
          log := log1, ticking := true } :=
    ⟨_, by rw [hstate dep.sender]; simp only [↓reduceIte]; rfl⟩
  set stS0 := tightHostStateAt dep lookahead c knobs w la dep.sender n
  set first := (frames.head?.map Prod.fst).getD (stS0.capCount * cfg.capBlock)
  set safeRep0 := safeCapReport cfg knobs now (w.source.reported b)
  set safeRep := sSub safeRep0
    (sDiv (sSub (AlgScalar.ofNat first) (AlgScalar.ofNat (stS0.capCount * cfg.capBlock))) cfg.rate)
  set orig1 := (updateDevOrigin tp.devWin cfg.blockDur stS0.capCount safeRep stS0.capRing).2
  set rawCapRead := sAdd orig1 (sDiv (AlgScalar.ofNat first) cfg.rate)
  set capRead := sMax (sSub now (sMul (AlgScalar.ofNat 2) cfg.capBufDur)) (sMin now rawCapRead)
  have hcapRead_le : capRead ≤ now := by
    have hcb : 0 ≤ cfg.capBufDur :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
    change max (now - 2 * cfg.capBufDur) (min now rawCapRead) ≤ now
    exact max_le (by linarith) (min_le_left _ _)
  have hgood_cur : frames.isEmpty = false → TightGoodAudio dep p first capRead := by
    intro hne
    obtain ⟨hfirst, _, hlag⟩ := unifiedWorld_brings_nonempty dep p b hne
    have hfirst' : first = b * cfg.capBlock := by
      have hne_list : frames ≠ [] := List.isEmpty_eq_false_iff.mp hne
      cases hfr : frames with
      | nil => exact absurd hfr hne_list
      | cons hd tl =>
          have h1 : first = hd.1 := by simp [first, hfr]
          have h2 : hd.1 = b * cfg.capBlock := by
            have h3 : (frames.head?.map Prod.fst).getD (b * cfg.capBlock) = b * cfg.capBlock := hfirst
            rw [hfr] at h3; exact h3
          exact h1.trans h2
    exact ⟨b, hfirst', hcapRead_le, hfirst' ▸ hlag⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cache_good
    intro entry hentry
    rw [hstS_eq] at hentry
    dsimp only [stepHanded] at hentry
    by_cases hlost : frames.isEmpty = true
    · simp only [hlost, ↓reduceIte] at hentry
      exact ih.cache_good entry hentry
    · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hentry
      rcases pushBounded_mem tp.cacheCap _ stS0.cache hentry with hold | heq
      · exact ih.cache_good entry hold
      · rw [heq]; exact hgood_cur hne
  · -- pend_good
    intro peer t1 t2 hp
    rw [hstS_eq] at hp
    have hp0 : assocGet stS0.pend peer none = some (t1, t2) := by
      simpa [stepHanded] using hp
    obtain ⟨s₁, a₂, h12, hda, hs1⟩ := ih.pend_good peer t1 t2 hp0
    have ha_le : a₂ ≤ (st.toState.key w (.handed b)).1 :=
      dueFrom_le_of_mem_due' hda ((earliest_spec _ _ _ he).1)
    exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, hs1⟩
  · -- inFlight_good
    intro m hm
    rw [hst_next] at hm
    dsimp only at hm
    rcases tightHostStateAt_step_sends_mem dep lookahead c knobs w la n dep.sender
        (w.source.handed b) obs st rfl hm with hold | hnew
    · exact ih.inFlight_good m hold
    · obtain ⟨dst, msg, sym?, hmem, ho, hd, hc, ht⟩ := hnew
      rcases stepHost_handed_sends cfg tp dep.sender stS0 now frames (w.source.reported b) hmem with ha | hctrl
      · obtain ⟨_, g, i, hsym, haudio⟩ := ha
        dsimp only [stepHanded] at haudio
        rw [List.mem_flatMap] at haudio
        obtain ⟨dst', hdst', hmem_d⟩ := haudio
        by_cases hlost : frames.isEmpty = true
        · simp [hlost] at hmem_d
        · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hmem_d
          have hdst_ne : dst' ≠ dep.sender := by
            simp only [cfg, AlgConfig.remotes, AlgConfig.ofDeployment, List.mem_filter,
              decide_eq_true_eq] at hdst'
            exact hdst'.2
          have hdst_eq : dst = dst' ∧ ∃ info, msg = AlgMsg.audio stS0.capCount first capRead
              ((frames.head?.map Prod.snd).getD stS0.lastTarget) true info := by
            rcases hmem_d with hsys | hpar
            · injection hsys with h1 h2; injection h2 with h3 _
              exact ⟨h1, _, h3⟩
            · cases hps : pacedParitySlot tp.fecK
                  (min tp.fecParities (assocGet stS0.fecPar dst' 0)) stS0.capCount with
              | none => simp only [hps] at hpar; cases hpar
              | some j =>
                  simp only [hps] at hpar
                  cases hok : ((List.range tp.fecK).all fun m =>
                      stS0.cache.any fun e => e.1 == (stS0.capCount / tp.fecK - 1) * tp.fecK + m) with
                  | false =>
                      simp only [hok, Bool.false_eq_true, ↓reduceIte] at hpar
                      cases hpar
                  | true =>
                      simp only [hok, ↓reduceIte, List.mem_singleton] at hpar
                      injection hpar with h1 h2; injection h2 with h3 _
                      exact ⟨h1, _, h3⟩
          obtain ⟨rfl, info, rfl⟩ := hdst_eq
          refine ⟨fun hEq => absurd (hd.symm.trans hEq) hdst_ne, ?_⟩
          rw [hc]; intro _
          exact hgood_cur hne
      · obtain ⟨_, hct⟩ := hctrl
        simp [stepHanded] at hct
  · -- pongFence_good
    intro h t1 t3 t4 hne hf
    rw [hstate h] at hf
    simp only [hne, ↓reduceIte] at hf
    exact ih.pongFence_good h t1 t3 t4 hne hf
  · -- capRef_good
    intro h ref refRead tgtLat hcr
    rw [hstate h] at hcr
    by_cases hEq : h = dep.sender
    · subst hEq
      simp only [↓reduceIte] at hcr
      change (if frames.isEmpty = true then stS0.capRef
        else some (first, capRead, (frames.head?.map Prod.snd).getD stS0.lastTarget))
        = some (ref, refRead, tgtLat) at hcr
      by_cases hlost : frames.isEmpty = true
      · simp only [hlost, ↓reduceIte] at hcr
        exact ih.capRef_good dep.sender ref refRead tgtLat hcr
      · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcr
        obtain ⟨rfl, rfl, _⟩ := hcr
        exact hgood_cur hne
    · simp only [hEq, ↓reduceIte] at hcr
      exact ih.capRef_good h ref refRead tgtLat hcr
  · -- sender_held_le
    rw [hstS_eq]
    dsimp only [stepHanded]
    have hhn : (σ.states w la (n + 1)).handedNext = b + 1 := by rw [hst_next]
    rw [hhn]
    by_cases hlost : frames.isEmpty = true
    · simp only [hlost, ↓reduceIte]
      have hfr_nil : frames = [] := by cases hfr : frames <;> simp_all
      have hadd : addHeldFrames cfg.capBlock tp.cacheCap stS0.held (frames.map Prod.fst) = stS0.held := by
        rw [hfr_nil]; rfl
      rw [hadd]
      refine ⟨ih.sender_held_le.1, fun ref refRead tgtLat hcr => ?_⟩
      obtain ⟨href, hheld⟩ := ih.sender_held_le.2 ref refRead tgtLat hcr
      exact ⟨(hb_eq ▸ href).trans (Nat.mul_le_mul_right _ (Nat.le_succ b)), hheld⟩
    · have hne : frames.isEmpty = false := Bool.eq_false_iff.mpr hlost
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hfirst, hfr_lt, _⟩ := unifiedWorld_brings_nonempty dep p b hne
      have hfirst' : first = b * cfg.capBlock := by
        have hne_list : frames ≠ [] := List.isEmpty_eq_false_iff.mp hne
        cases hfr : frames with
        | nil => exact absurd hfr hne_list
        | cons hd tl =>
            have h1 : first = hd.1 := by simp [first, hfr]
            have h2 : hd.1 = b * cfg.capBlock := by
              have h3 : (frames.head?.map Prod.fst).getD (b * cfg.capBlock) = b * cfg.capBlock := hfirst
              rw [hfr] at h3; exact h3
            exact h1.trans h2
      refine ⟨fun h => (by cases h), fun ref refRead tgtLat hcr => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hcr
      obtain ⟨href_eq, _, _⟩ := hcr
      refine ⟨?_, ?_⟩
      · rw [← href_eq]
        change first ≤ (b + 1) * cfg.capBlock
        rw [hfirst']; exact Nat.mul_le_mul_right _ (Nat.le_succ b)
      · rw [← href_eq]
        change ∀ iv ∈ addHeldFrames cfg.capBlock tp.cacheCap stS0.held (frames.map Prod.fst),
          iv.2 ≤ first + cfg.capBlock
        rw [hfirst']
        have hheld0 : ∀ iv ∈ stS0.held, iv.2 ≤ b * cfg.capBlock + cfg.capBlock := by
          cases hcr0 : stS0.capRef with
          | none =>
              rw [ih.sender_held_le.1 hcr0]; intro iv hiv; cases hiv
          | some tri =>
              rcases tri with ⟨ref0, rr0, tl0⟩
              obtain ⟨href0, hheld0'⟩ := ih.sender_held_le.2 ref0 rr0 tl0 hcr0
              intro iv hiv
              exact (hheld0' iv hiv).trans (Nat.add_le_add_right (hb_eq ▸ href0) _)
        exact addHeldFrames_snd_le cfg.capBlock tp.cacheCap (b * cfg.capBlock + cfg.capBlock) stS0.held
          (frames.map Prod.fst) hheld0 hfr_lt
  · -- sender_outRing_good
    intro r hr
    have hcnt_eq : (σ.states w la (n + 1)).askedNext r = st.askedNext r := by
      rw [hst_next]; simp [CodedState.handle, CodedState.sendAll, CodedState.observe]
      have hsa : ∀ (xs : List (H × AlgMsg H R ℝ × CodedSend)) (s : CodedState H R (AlgMsg H R ℝ)),
          (s.sendAll w dep.sender (w.source.handed b) (st.held dep.sender ∪ obs.frames) xs).askedNext
            = s.askedNext := by
        intro xs s
        induction xs generalizing s with
        | nil => rfl
        | cons _ _ ihx =>
            simp only [CodedState.sendAll, List.foldl_cons]
            exact ihx _
      exact congrFun (hsa _ _) r
    rw [hstS_eq, hcnt_eq]
    exact ih.sender_outRing_good r hr

/-- Preservation of `TightCausalInv` across an `.asked r b` step. -/
private theorem tightCausalInv_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    {n b : ℕ} {r : Fin R} (ih : TightCausalInv dep lookahead c knobs p la n)
    (he : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due)
      = some (.asked r b)) :
    TightCausalInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  have hst_next : σ.states w la (n + 1)
      = { st.handle σ w la (dep.host r) ((w.speaker r).asked b)
            (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
          with askedNext := Function.update st.askedNext r (b + 1) } := by
    change st.step σ w la = _
    unfold CodedState.step; rw [he]; rfl
  have hb_eq : b = st.askedNext r := by
    have hmem := (earliest_spec _ _ _ he).1
    simp only [State.due, List.mem_append, List.mem_cons, or_false, false_or, List.mem_map,
      List.mem_finRange, reduceCtorEq, exists_false, List.mem_range, and_false, true_and] at hmem
    obtain ⟨r', hr'⟩ := hmem
    injection hr' with hrr hbb
    subst hrr; exact hbb.symm
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have htime_eq : σ.eventTime w la n = (st.toState.key w (.asked r b)).1 := by
    unfold CodedSolution.eventTime; rw [he]
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w (st.toState.key w (.asked r b)).1 :=
    st.step_dueFrom σ w la he (htime_eq ▸ hdue_cur)
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hstate : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = dep.host r then
          (stepHost cfg tp (dep.host r) (tightHostStateAt dep lookahead c knobs w la (dep.host r) n)
            ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := by
    intro h'
    unfold tightHostStateAt
    rw [hst_next]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n (dep.host r) h'
      ((w.speaker r).asked b) obs st rfl
  have hunch : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).cache
        = (tightHostStateAt dep lookahead c knobs w la h' n).cache
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
        = (tightHostStateAt dep lookahead c knobs w la h' n).pend
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
        = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
        = (tightHostStateAt dep lookahead c knobs w la h' n).capRef
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).held
        = (tightHostStateAt dep lookahead c knobs w la h' n).held := by
    intro h'
    rw [hstate h']
    by_cases hEq : h' = dep.host r
    · simp only [hEq, ↓reduceIte]
      unfold stepHost stepAsked; dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp [hEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he'; rw [(hunch dep.sender).1] at he'; exact ih.cache_good e he'
  · intro peer t1 t2 hp
    rw [(hunch dep.sender).2.1] at hp
    obtain ⟨s₁, a₂, h12, hda, hs1⟩ := ih.pend_good peer t1 t2 hp
    have ha_le : a₂ ≤ (st.toState.key w (.asked r b)).1 :=
      dueFrom_le_of_mem_due' hda ((earliest_spec _ _ _ he).1)
    exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, hs1⟩
  · intro m hm
    rw [hst_next] at hm; dsimp only at hm
    rcases tightHostStateAt_step_sends_mem dep lookahead c knobs w la n (dep.host r)
        ((w.speaker r).asked b) obs st rfl hm with hold | hnew
    · exact ih.inFlight_good m hold
    · obtain ⟨_, _, _, hmem, _⟩ := hnew
      exact (stepHost_asked_sends cfg tp (dep.host r) _ _ r _ _ hmem).elim
  · intro h t1 t3 t4 hne hf
    rw [(hunch h).2.2.1] at hf; exact ih.pongFence_good h t1 t3 t4 hne hf
  · intro h ref refRead tgtLat hcr
    rw [(hunch h).2.2.2.1] at hcr; exact ih.capRef_good h ref refRead tgtLat hcr
  · have hhn : (σ.states w la (n + 1)).handedNext = st.handedNext := by
      rw [hst_next]
      have hsa : ∀ (xs : List (H × AlgMsg H R ℝ × CodedSend)) (s : CodedState H R (AlgMsg H R ℝ)),
          (s.sendAll w (dep.host r) ((w.speaker r).asked b) (st.held (dep.host r) ∪ obs.frames)
            xs).handedNext = s.handedNext := by
        intro xs s
        induction xs generalizing s with
        | nil => rfl
        | cons _ _ ihx => simp only [CodedState.sendAll, List.foldl_cons]; exact ihx _
      exact hsa _ _
    rw [(hunch dep.sender).2.2.2.1, (hunch dep.sender).2.2.2.2, hhn]
    exact ih.sender_held_le
  · intro r' hr'
    have hcnt' : (σ.states w la (n + 1)).askedNext r' = Function.update st.askedNext r (b + 1) r' := by
      rw [hst_next]
    rw [hcnt', hstate dep.sender]
    by_cases hhr : dep.host r = dep.sender
    · rw [ite_eq_left_iff.mpr (fun h => absurd hhr.symm h)]
      by_cases hrr : r' = r
      · subst hrr
        simp only [Function.update_self]
        obtain ⟨hcnt0, hlen0, hcon0, hmem0⟩ := ih.sender_outRing_good r' hr'
        have hcnt_b : assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).outCount
            r' 0 = b := hcnt0.trans hb_eq.symm
        set safeRep0 := safeOutReport cfg knobs r'
          ((w.clock dep.sender).read ((w.speaker r').asked b)) ((w.speaker r').reported b)
        set safeRep := sSub safeRep0
          (sDiv (sSub (AlgScalar.ofNat (((w.speaker r').block b).head?.getD 0))
            (AlgScalar.ofNat (b * cfg.outBlock r'))) cfg.rate)
        set resid := sSub safeRep (sMul (AlgScalar.ofNat b) (cfg.outBlockDur r'))
        have hstep_eq : stepHost cfg tp (dep.host r')
            (tightHostStateAt dep lookahead c knobs w la (dep.host r') n)
            ⟨(w.clock (dep.host r')).read ((w.speaker r').asked b),
              .asked r' ((w.speaker r').block b) ((w.speaker r').reported b)⟩
          = stepHost cfg tp dep.sender
              (tightHostStateAt dep lookahead c knobs w la dep.sender n)
              ⟨(w.clock dep.sender).read ((w.speaker r').asked b),
                .asked r' ((w.speaker r').block b) ((w.speaker r').reported b)⟩ := by
          rw [hhr]
        have hcnt_step : assocGet (stepHost cfg tp (dep.host r')
            (tightHostStateAt dep lookahead c knobs w la (dep.host r') n)
            ⟨(w.clock (dep.host r')).read ((w.speaker r').asked b),
              .asked r' ((w.speaker r').block b) ((w.speaker r').reported b)⟩).1.outCount r' 0
            = b + 1 := by
          rw [hstep_eq]; unfold stepHost stepAsked; dsimp only; rw [assocGet_assocSet_self, hcnt_b]
        have hring_step : assocGet (stepHost cfg tp (dep.host r')
            (tightHostStateAt dep lookahead c knobs w la (dep.host r') n)
            ⟨(w.clock (dep.host r')).read ((w.speaker r').asked b),
              .asked r' ((w.speaker r').block b) ((w.speaker r').reported b)⟩).1.outRing r' []
            = pushBounded tp.devWin (b, resid)
                (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).outRing r' []) := by
          rw [hstep_eq]; unfold stepHost stepAsked updateDevOrigin; dsimp only
          rw [assocGet_assocSet_self, hcnt_b]; rfl
        rw [hcnt_step, hring_step]
        have hdev_pos : 1 ≤ tp.devWin := by
          unfold tp tightParamsOfDeployment deriveParams; dsimp only; omega
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [pushBounded_length]; exact min_le_left _ _
        · intro i hi
          have hcon0' : ∀ (j : ℕ) (hj : j < (assocGet (tightHostStateAt dep lookahead c knobs w la
              dep.sender n).outRing r' []).length),
              (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).outRing r' [])[j].1
                + (assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).outRing r' []).length
                = b + j := by
            simpa [hb_eq] using hcon0
          exact pushBounded_consec hdev_pos _ _ hcon0' i hi
        · intro e he'
          rcases pushBounded_mem tp.devWin _ _ he' with hold | hnew
          · exact hmem0 e hold
          · rw [hnew]
            have hhead : (((w.speaker r').block b).head?.getD 0)
                = b * cfg.outBlock r' := by
              rw [outBlock_eq dep r']
              unfold PlaybackDevice.block
              have hpos : 0 < dep.devBlockSize (some (dep.device r')) :=
                dep.devBlockSize_pos (some (dep.device r'))
              have hsub : (b + 1) * dep.devBlockSize (some (dep.device r'))
                  - b * dep.devBlockSize (some (dep.device r'))
                  = dep.devBlockSize (some (dep.device r')) := by
                rw [add_mul, one_mul, Nat.add_sub_cancel_left]
              change ((List.range' (b * dep.devBlockSize (some (dep.device r')))
                ((b + 1) * dep.devBlockSize (some (dep.device r'))
                  - b * dep.devBlockSize (some (dep.device r')))).head?.getD 0)
                = b * dep.devBlockSize (some (dep.device r'))
              rw [hsub]
              cases hsz : dep.devBlockSize (some (dep.device r')) with
              | zero => omega
              | succ m => simp [List.range']
            have hsr : safeRep = safeRep0 := by
              unfold safeRep; rw [hhead]
              change safeRep0 - (((b * cfg.outBlock r' : ℕ) : ℝ) - ((b * cfg.outBlock r' : ℕ) : ℝ))
                / cfg.rate = safeRep0
              ring
            dsimp only
            have hbd := (safeOutReport_bounds dep hk r'
              ((w.clock dep.sender).read ((w.speaker r').asked b))
              ((w.speaker r').reported b)).1
            change _ ≤ safeRep - (b : ℝ) * cfg.outBlockDur r'
            rw [hsr]; linarith
      · simp only [Function.update_of_ne hrr]
        have hstep_eq : stepHost cfg tp (dep.host r)
            (tightHostStateAt dep lookahead c knobs w la (dep.host r) n)
            ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩
          = stepHost cfg tp dep.sender
              (tightHostStateAt dep lookahead c knobs w la dep.sender n)
              ⟨(w.clock dep.sender).read ((w.speaker r).asked b),
                .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩ := by
          rw [hhr]
        have hcnt_ne : assocGet (stepHost cfg tp (dep.host r)
            (tightHostStateAt dep lookahead c knobs w la (dep.host r) n)
            ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).1.outCount r' 0
            = assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).outCount r' 0 := by
          rw [hstep_eq]; unfold stepHost stepAsked; dsimp only
          exact assocGet_assocSet_ne _ (Ne.symm hrr) _ _
        have hring_ne : assocGet (stepHost cfg tp (dep.host r)
            (tightHostStateAt dep lookahead c knobs w la (dep.host r) n)
            ⟨(w.clock (dep.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).1.outRing r' []
            = assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).outRing r' [] := by
          rw [hstep_eq]; unfold stepHost stepAsked; dsimp only
          exact assocGet_assocSet_ne _ (Ne.symm hrr) _ _
        rw [hcnt_ne, hring_ne]
        exact ih.sender_outRing_good r' hr'
    · have hne_r : r' ≠ r := fun hEq => hhr (hEq ▸ hr')
      have hne_h : dep.sender ≠ dep.host r := Ne.symm hhr
      simp only [hne_h, Function.update_of_ne hne_r, ↓reduceIte]
      exact ih.sender_outRing_good r' hr'

/-- Preservation of `TightCausalInv` across an `.arrival idx` step. -/
private theorem tightCausalInv_arrival (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+)
    {n idx : ℕ} (ih : TightCausalInv dep lookahead c knobs p la n)
    (he : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due)
      = some (.arrival idx)) :
    TightCausalInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  have hstep : σ.states w la (n + 1) = match st.inFlight[idx]? with
      | some m => ({ st with inFlight := st.inFlight.eraseIdx idx }).handle σ w la
          m.destination m.arrival
          (.received m.origin m.contents (st.brought m) ((w.clock m.destination).read m.reached))
      | none => st := by
    change st.step σ w la = _
    unfold CodedState.step; rw [he]; dsimp only
    cases st.inFlight[idx]? <;> rfl
  cases hget : st.inFlight[idx]? with
  | none =>
      have hsame : σ.states w la (n + 1) = st := by rw [hstep, hget]
      have hsame_st : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = tightHostStateAt dep lookahead c knobs w la h' n := by
        intro h'; unfold tightHostStateAt; rw [hsame]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he'; rw [hsame_st] at he'; exact ih.cache_good e he'
      · intro peer t1 t2 hp; rw [hsame_st] at hp; rw [hsame]; exact ih.pend_good peer t1 t2 hp
      · intro m hm; rw [hsame] at hm; exact ih.inFlight_good m hm
      · intro h t1 t3 t4 hne hf; rw [hsame_st] at hf; exact ih.pongFence_good h t1 t3 t4 hne hf
      · intro h ref rr tl hcr; rw [hsame_st] at hcr; exact ih.capRef_good h ref rr tl hcr
      · rw [hsame_st, hsame]; exact ih.sender_held_le
      · intro r hr; rw [hsame_st, hsame]; exact ih.sender_outRing_good r hr
  | some m0 =>
      have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hget
      have hm0_good := ih.inFlight_good m0 hm0_mem
      have hst_next : σ.states w la (n + 1)
          = ({ st with inFlight := st.inFlight.eraseIdx idx }).handle σ w la
              m0.destination m0.arrival
              (.received m0.origin m0.contents (st.brought m0)
                ((w.clock m0.destination).read m0.reached)) := by
        rw [hstep, hget]
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have htime_eq : σ.eventTime w la n = (st.toState.key w (.arrival idx)).1 := by
        unfold CodedSolution.eventTime; rw [he]
      have hkey_eq : (st.toState.key w (.arrival idx)).1 = m0.arrival := by
        simp [State.key, hget]
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w m0.arrival := by
        rw [← hkey_eq]
        exact st.step_dueFrom σ w la he (htime_eq ▸ hdue_cur)
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
        .received m0.origin m0.contents (st.brought m0) ((w.clock m0.destination).read m0.reached)
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with inFlight := st.inFlight.eraseIdx idx }
      have hstate : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = m0.destination then
              (stepHost cfg tp m0.destination
                (tightHostStateAt dep lookahead c knobs w la m0.destination n)
                ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := by
        intro h'
        unfold tightHostStateAt
        rw [hst_next]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n m0.destination h'
          m0.arrival obs st0 rfl
      set stD0 := tightHostStateAt dep lookahead c knobs w la m0.destination n
      have hrec_cache : (stepReceived cfg tp m0.destination stD0
          ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
          ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)).state.cache
          = stD0.cache := by
        cases m0.contents.1 with
        | ping _ => simp [stepReceived]; split_ifs <;> rfl
        | pong _ _ _ =>
            simp only [stepReceived]
            by_cases hEq : m0.destination = cfg.sender
            · simp only [hEq, ↓reduceIte]
              cases (updatePeerSync tp.knobs tp.syncSlopeCap _ _ _ _ _ _).2 <;> rfl
            · simp only [hEq, ↓reduceIte]; split_ifs <;> rfl
        | sync _ => simp only [stepReceived]; split_ifs <;> rfl
        | audio _ _ _ _ _ _ => simp only [stepReceived]; split_ifs <;> rfl
        | feedback _ _ _ => simp only [stepReceived]; split_ifs <;> rfl
      have hrec_out : (stepReceived cfg tp m0.destination stD0
          ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
          ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)).state.outRing
          = stD0.outRing
        ∧ (stepReceived cfg tp m0.destination stD0
          ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
          ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached)).state.outCount
          = stD0.outCount := by
        cases m0.contents.1 with
        | ping _ => simp [stepReceived]; split_ifs <;> exact ⟨rfl, rfl⟩
        | pong _ _ _ =>
            simp only [stepReceived]
            by_cases hEq : m0.destination = cfg.sender
            · simp only [hEq, ↓reduceIte]
              cases (updatePeerSync tp.knobs tp.syncSlopeCap _ _ _ _ _ _).2 <;> exact ⟨rfl, rfl⟩
            · simp only [hEq, ↓reduceIte]; split_ifs <;> exact ⟨rfl, rfl⟩
        | sync _ => simp only [stepReceived]; split_ifs <;> exact ⟨rfl, rfl⟩
        | audio _ _ _ _ _ _ =>
            simp only [stepReceived]; split_ifs <;> exact ⟨rfl, rfl⟩
        | feedback _ _ _ =>
            simp only [stepReceived]; split_ifs <;> exact ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- cache_good
        intro entry hentry
        rw [hstate dep.sender] at hentry
        by_cases hEq : dep.sender = m0.destination
        · simp only [hEq, ↓reduceIte] at hentry
          change entry ∈ (stepReceived _ _ _ _ _ _ _ _ _).state.cache at hentry
          rw [hrec_cache] at hentry
          exact ih.cache_good entry (hEq ▸ hentry)
        · simp only [hEq, ↓reduceIte] at hentry
          exact ih.cache_good entry hentry
      · -- pend_good
        intro peer t1 t2 hp
        have lift_old : assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender n).pend
            peer none = some (t1, t2) →
            ∃ s₁ a₂ : Time, s₁ < a₂ ∧ (σ.states w la (n + 1)).toState.DueFrom w a₂
              ∧ (w.clock peer).read s₁ = t1 := by
          intro hp0
          obtain ⟨s₁, a₂, h12, hda, hs1⟩ := ih.pend_good peer t1 t2 hp0
          have ha_le : a₂ ≤ m0.arrival := by
            rw [← hkey_eq]; exact dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
          exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, hs1⟩
        rw [hstate dep.sender] at hp
        by_cases hEq : dep.sender = m0.destination
        · have hDs : m0.destination = cfg.sender := hEq.symm
          simp only [hEq, ↓reduceIte] at hp
          change assocGet (stepReceived _ _ _ _ _ _ _ _ _).state.pend peer none = some (t1, t2) at hp
          cases hmsg : m0.contents.1 with
          | ping t1' =>
              simp only [stepReceived, hmsg] at hp
              split_ifs at hp with hacc
              · by_cases hpe : peer = m0.origin
                · subst hpe
                  rw [assocGet_assocSet_self] at hp
                  injection hp with hpair; injection hpair with ht1 _
                  subst ht1
                  have hgood := hm0_good.2
                  rw [hmsg] at hgood
                  obtain ⟨s₁, hs1_lt, hs1_r⟩ := hgood
                  exact ⟨s₁, m0.arrival, hs1_lt, hdue_step, hs1_r⟩
                · rw [assocGet_assocSet_ne _ (Ne.symm hpe)] at hp
                  exact lift_old (hEq ▸ hp)
              · exact lift_old (hEq ▸ hp)
          | pong t1' t2' t3' =>
              simp only [stepReceived, hmsg, hDs, ↓reduceIte] at hp
              rcases hup : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read m0.arrival)
                t1' t2' t3' ((w.clock cfg.sender).read m0.reached)
                (assocGet stD0.peerSync m0.origin PeerSyncState.empty)).2 with _ | e <;>
                (simp only [hup] at hp; exact lift_old (hEq ▸ hp))
          | sync _ =>
              simp only [stepReceived, hmsg, hDs, ↓reduceIte] at hp; exact lift_old (hEq ▸ hp)
          | audio _ _ _ _ _ _ =>
              simp only [stepReceived, hmsg] at hp
              split_ifs at hp <;> exact lift_old (hEq ▸ hp)
          | feedback _ _ _ =>
              simp only [stepReceived, hmsg, hDs, ↓reduceIte] at hp
              exact lift_old (hEq ▸ hp)
        · simp only [hEq, ↓reduceIte] at hp
          exact lift_old hp
      · -- inFlight_good
        intro m hm
        rw [hst_next] at hm
        rcases tightHostStateAt_step_sends_mem dep lookahead c knobs w la n m0.destination
            m0.arrival obs st0 rfl hm with hold | hnew
        · exact ih.inFlight_good m (List.mem_of_mem_eraseIdx hold)
        · obtain ⟨dst, msg, sym?, hmem, ho, hd, hc, ht⟩ := hnew
          rcases stepHost_received_sends cfg tp m0.destination stD0
              ((w.clock m0.destination).read m0.arrival) m0.origin m0.contents.1
              ((st.brought m0).sort (· ≤ ·)) ((w.clock m0.destination).read m0.reached) hmem with ha | hctrl
          · -- audio retransmission from receiveFeedback on sender
            obtain ⟨hDs, g, i, hsym, haudio⟩ := ha
            cases hmsg : m0.contents.1 with
            | ping _ => simp only [stepReceived, hmsg] at haudio; cases haudio
            | pong t1' t2' t3' =>
                simp only [stepReceived, hmsg, hDs, ↓reduceIte] at haudio
                rcases hup : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read m0.arrival)
                  t1' t2' t3' ((w.clock cfg.sender).read m0.reached)
                  (assocGet stD0.peerSync m0.origin PeerSyncState.empty)).2 with _ | e <;>
                  (simp only [hup] at haudio; cases haudio)
            | sync _ => simp only [stepReceived, hmsg] at haudio; cases haudio
            | audio _ _ _ _ _ _ =>
                simp only [stepReceived, hmsg, hDs] at haudio
                split_ifs at haudio <;> cases haudio
            | feedback ep ms stats =>
                have horig_ne : m0.origin ≠ dep.sender := by
                  have := hm0_good.2; rw [hmsg] at this; exact this
                simp only [stepReceived, hmsg, hDs, ↓reduceIte] at haudio
                set held' := addHeldFrames cfg.capBlock tp.cacheCap stD0.held ((st.brought m0).sort (· ≤ ·))
                set stD0' : AlgState H R ℝ := { stD0 with held := held' }
                obtain ⟨rfl, e, he_mem, info, rfl⟩ := receiveFeedback_snd_mem cfg tp m0.origin
                  stD0' ((w.clock cfg.sender).read m0.arrival) ep ms stats haudio
                refine ⟨fun hEq => absurd (hd.symm.trans hEq) horig_ne, ?_⟩
                rw [hc]; intro _
                have hstD : stD0 = tightHostStateAt dep lookahead c knobs w la dep.sender n := by
                  have hDs' : m0.destination = dep.sender := hDs
                  simp only [stD0, hDs']
                exact ih.cache_good e (hstD ▸ he_mem)
          · -- control message from stepReceived: only .sync (on sender pong) or .feedback (on non-sender audio)
            obtain ⟨hsym, hctrl_mem⟩ := hctrl
            have hraw : m.contents.2 = .raw ∅ := by
              rw [hc, hsym]; rfl
            refine ⟨fun _ => hraw, ?_⟩
            rw [hc]
            cases hmsg : m0.contents.1 with
            | ping _ => simp only [stepReceived, hmsg] at hctrl_mem; cases hctrl_mem
            | sync _ => simp only [stepReceived, hmsg] at hctrl_mem; cases hctrl_mem
            | feedback _ _ _ =>
                simp only [stepReceived, hmsg] at hctrl_mem; split_ifs at hctrl_mem <;> cases hctrl_mem
            | pong t1' t2' t3' =>
                simp only [stepReceived, hmsg] at hctrl_mem
                by_cases hDs : m0.destination = cfg.sender
                · simp only [hDs, ↓reduceIte] at hctrl_mem
                  rcases hup : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read m0.arrival)
                    t1' t2' t3' ((w.clock cfg.sender).read m0.reached)
                    (assocGet stD0.peerSync m0.origin PeerSyncState.empty)).2 with _ | e
                  · simp only [hup] at hctrl_mem; cases hctrl_mem
                  · simp only [hup] at hctrl_mem
                    by_cases hwk : (!(lookupEdge stD0.edges m0.origin).isSome) = true
                    · simp only [hwk, ↓reduceIte] at hctrl_mem
                      rw [List.mem_map] at hctrl_mem
                      obtain ⟨d', -, heq⟩ := hctrl_mem
                      injection heq with _ h2; subst h2; trivial
                    · simp only [hwk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hctrl_mem
                      injection hctrl_mem with _ h2; subst h2; trivial
                · simp only [hDs, ↓reduceIte] at hctrl_mem; cases hctrl_mem
            | audio seq first capR tl fr info =>
                simp only [stepReceived, hmsg] at hctrl_mem
                split_ifs at hctrl_mem with hbad
                · cases hctrl_mem
                · have hne_s : m0.destination ≠ dep.sender := by
                    intro hEq; apply hbad; simp [cfg, AlgConfig.ofDeployment, hEq]
                  set held' := addHeldFrames cfg.capBlock tp.cacheCap stD0.held ((st.brought m0).sort (· ≤ ·))
                  set stD0' : AlgState H R ℝ := { stD0 with held := held' }
                  obtain ⟨ep, ms, st', rfl⟩ := receiveAudio_snd_mem cfg tp m0.destination
                    (applySync tp.knobs ((w.clock m0.destination).read m0.arrival) stD0' info)
                    ((w.clock m0.destination).read m0.arrival) seq first capR tl
                    ((st.brought m0).sort (· ≤ ·)) hctrl_mem
                  exact ho.symm ▸ hne_s
      · -- pongFence_good
        intro h t1 t3 t4 hne hf
        rw [hstate h] at hf
        by_cases hEq : h = m0.destination
        · subst hEq
          simp only [↓reduceIte] at hf
          change (stepReceived _ _ _ _ _ _ _ _ _).state.pongFence = some (t1, t3, t4) at hf
          cases hmsg : m0.contents.1 with
          | ping _ =>
              simp only [stepReceived, hmsg] at hf
              split_ifs at hf <;> exact ih.pongFence_good m0.destination t1 t3 t4 hne hf
          | sync _ =>
              simp only [stepReceived, hmsg] at hf
              split_ifs at hf <;> exact ih.pongFence_good m0.destination t1 t3 t4 hne hf
          | audio _ _ _ _ _ _ =>
              simp only [stepReceived, hmsg] at hf
              split_ifs at hf <;> exact ih.pongFence_good m0.destination t1 t3 t4 hne hf
          | feedback _ _ _ =>
              simp only [stepReceived, hmsg] at hf
              split_ifs at hf <;> exact ih.pongFence_good m0.destination t1 t3 t4 hne hf
          | pong t1' t2' t3' =>
              have hne_c : m0.destination ≠ cfg.sender := hne
              simp only [stepReceived, hmsg, hne_c, ↓reduceIte] at hf
              by_cases hcond : (m0.origin = cfg.sender
                  && AlgScalar.le (sSub ((w.clock m0.destination).read m0.arrival) t1')
                    tp.pongRttCap) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
                obtain ⟨rfl, rfl, rfl⟩ := hf
                rw [Bool.and_eq_true] at hcond
                have hor : m0.origin = dep.sender := of_decide_eq_true hcond.1
                have hle_cap : (w.clock m0.destination).read m0.arrival - t1' ≤ tp.pongRttCap :=
                  of_decide_eq_true hcond.2
                have hle : (w.clock m0.destination).read m0.arrival - t1'
                    ≤ knobs.syncWin * (physRateBoundK : ℝ) :=
                  hle_cap.trans (min_le_left _ _)
                have hpg := hm0_good.2
                rw [hmsg] at hpg
                obtain ⟨s₁, s₃, h13, h34, hs1, hs3⟩ := hpg hor
                exact ⟨s₁, s₃, m0.arrival, h13, h34, hs1, hs3, rfl, hle⟩
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hf
                exact ih.pongFence_good m0.destination t1 t3 t4 hne hf
        · simp only [hEq, ↓reduceIte] at hf
          exact ih.pongFence_good h t1 t3 t4 hne hf
      · -- capRef_good
        intro h ref refRead tgtLat hcr
        rw [hstate h] at hcr
        by_cases hEq : h = m0.destination
        · subst hEq
          simp only [↓reduceIte] at hcr
          change (stepReceived _ _ _ _ _ _ _ _ _).state.capRef = some (ref, refRead, tgtLat) at hcr
          cases hmsg : m0.contents.1 with
          | ping _ =>
              simp only [stepReceived, hmsg] at hcr
              split_ifs at hcr <;> exact ih.capRef_good m0.destination ref refRead tgtLat hcr
          | pong t1' t2' t3' =>
              simp only [stepReceived, hmsg] at hcr
              by_cases hDs : m0.destination = cfg.sender
              · simp only [hDs, ↓reduceIte] at hcr
                rcases hup : (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read m0.arrival)
                  t1' t2' t3' ((w.clock cfg.sender).read m0.reached)
                  (assocGet stD0.peerSync m0.origin PeerSyncState.empty)).2 with _ | e <;>
                  (simp only [hup] at hcr; exact ih.capRef_good m0.destination ref refRead tgtLat hcr)
              · simp only [hDs, ↓reduceIte] at hcr
                split_ifs at hcr <;> exact ih.capRef_good m0.destination ref refRead tgtLat hcr
          | sync _ =>
              simp only [stepReceived, hmsg] at hcr
              split_ifs at hcr <;> exact ih.capRef_good m0.destination ref refRead tgtLat hcr
          | feedback _ _ _ =>
              simp only [stepReceived, hmsg] at hcr
              split_ifs at hcr <;> exact ih.capRef_good m0.destination ref refRead tgtLat hcr
          | audio seq first capR tl fr info =>
              simp only [stepReceived, hmsg] at hcr
              by_cases hbad : (m0.destination = cfg.sender || m0.origin ≠ cfg.sender) = true
              · simp only [hbad, ↓reduceIte] at hcr
                exact ih.capRef_good m0.destination ref refRead tgtLat hcr
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hcr
                have hor : m0.origin = dep.sender := by
                  by_contra hne
                  apply hbad; simp [cfg, AlgConfig.ofDeployment, hne]
                unfold receiveAudio at hcr
                dsimp only at hcr
                split_ifs at hcr with hupd
                · simp only [Option.some.injEq, Prod.mk.injEq] at hcr
                  obtain ⟨rfl, rfl, _⟩ := hcr
                  have hga := hm0_good.2
                  rw [hmsg] at hga
                  exact hga hor
                · exact ih.capRef_good m0.destination ref refRead tgtLat hcr
        · simp only [hEq, ↓reduceIte] at hcr
          exact ih.capRef_good h ref refRead tgtLat hcr
      · -- sender_held_le
        have hhn : (σ.states w la (n + 1)).handedNext = st.handedNext := by
          rw [hst_next]
          have hsa : ∀ (xs : List (H × AlgMsg H R ℝ × CodedSend)) (s : CodedState H R (AlgMsg H R ℝ)),
              (s.sendAll w m0.destination m0.arrival (st0.held m0.destination ∪ obs.frames)
                xs).handedNext = s.handedNext := by
            intro xs s
            induction xs generalizing s with
            | nil => rfl
            | cons _ _ ihx => simp only [CodedState.sendAll, List.foldl_cons]; exact ihx _
          exact hsa _ _
        rw [hhn, hstate dep.sender]
        by_cases hEq : dep.sender = m0.destination
        · have hDs : m0.destination = cfg.sender := hEq.symm
          simp only [hEq, ↓reduceIte]
          have hbr_empty : (st.brought m0).sort (· ≤ ·) = [] := by
            have hraw : m0.contents.2 = .raw ∅ := hm0_good.1 hEq.symm
            have hb0 : st.brought m0 = ∅ := by unfold CodedState.brought; rw [hraw]
            rw [hb0]; simp
          have hst_held : (stepHost cfg tp m0.destination stD0
              ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1.held = stD0.held
            ∧ (stepHost cfg tp m0.destination stD0
              ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1.capRef = stD0.capRef := by
            change (stepReceived _ _ _ _ _ _ _ _ _).state.held = _
              ∧ (stepReceived _ _ _ _ _ _ _ _ _).state.capRef = _
            have hadd : addHeldFrames cfg.capBlock tp.cacheCap stD0.held ((st.brought m0).sort (· ≤ ·))
                = stD0.held := by rw [hbr_empty]; rfl
            cases m0.contents.1 with
            | ping _ => simp only [stepReceived]; split_ifs <;> exact ⟨hadd, rfl⟩
            | pong t1' t2' t3' =>
                simp only [stepReceived, hDs, ↓reduceIte]
                generalize (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock cfg.sender).read m0.arrival)
                  t1' t2' t3' ((w.clock cfg.sender).read m0.reached)
                  (assocGet stD0.peerSync m0.origin PeerSyncState.empty)).2 = opt
                cases opt <;> exact ⟨hadd, rfl⟩
            | sync _ =>
                simp only [stepReceived, hDs, ↓reduceIte]; exact ⟨hadd, trivial⟩
            | audio _ _ _ _ _ _ =>
                simp only [stepReceived, hDs, decide_true, Bool.true_or, ↓reduceIte]
                exact ⟨hadd, trivial⟩
            | feedback _ _ _ =>
                simp only [stepReceived, hDs, ↓reduceIte]; unfold receiveFeedback; exact ⟨hadd, rfl⟩
          rw [hst_held.1, hst_held.2]
          simpa [stD0, hEq] using ih.sender_held_le
        · simp only [hEq, ↓reduceIte]
          exact ih.sender_held_le
      · -- sender_outRing_good
        intro r hr
        have hcnt_eq : (σ.states w la (n + 1)).askedNext r = st.askedNext r := by
          rw [hst_next]
          have hsa : ∀ (xs : List (H × AlgMsg H R ℝ × CodedSend)) (s : CodedState H R (AlgMsg H R ℝ)),
              (s.sendAll w m0.destination m0.arrival (st0.held m0.destination ∪ obs.frames)
                xs).askedNext = s.askedNext := by
            intro xs s
            induction xs generalizing s with
            | nil => rfl
            | cons _ _ ihx => simp only [CodedState.sendAll, List.foldl_cons]; exact ihx _
          exact congrFun (hsa _ _) r
        rw [hcnt_eq, hstate dep.sender]
        by_cases hEq : dep.sender = m0.destination
        · rw [ite_eq_left_iff.mpr (fun h => absurd hEq h)]
          have hst_out : (stepHost cfg tp m0.destination stD0
              ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1.outRing = stD0.outRing
            ∧ (stepHost cfg tp m0.destination stD0
              ⟨(w.clock m0.destination).read m0.arrival, toAlgObs obs⟩).1.outCount = stD0.outCount :=
            hrec_out
          rw [hst_out.1, hst_out.2]
          have hstD : stD0 = tightHostStateAt dep lookahead c knobs w la dep.sender n := by
            simp only [stD0, hEq]
          rw [hstD]
          exact ih.sender_outRing_good r hr
        · simp only [hEq, ↓reduceIte]
          exact ih.sender_outRing_good r hr

/-- Preservation of `TightCausalInv` across a `.timer idx` step. -/
private theorem tightCausalInv_timer (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (p : UnifiedSpace H R) (la : ℕ+)
    {n idx : ℕ} (ih : TightCausalInv dep lookahead c knobs p la n)
    (he : earliest (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due)
      = some (.timer idx)) :
    TightCausalInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  have hstep : σ.states w la (n + 1) = match st.timers[idx]? with
      | some u => ({ st with timers := st.timers.eraseIdx idx }).handle σ w la u.host u.time .timer
      | none => st := by
    change st.step σ w la = _
    unfold CodedState.step; rw [he]; dsimp only
    cases st.timers[idx]? <;> rfl
  cases hget : st.timers[idx]? with
  | none =>
      have hsame : σ.states w la (n + 1) = st := by rw [hstep, hget]
      have hsame_st : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = tightHostStateAt dep lookahead c knobs w la h' n := by
        intro h'; unfold tightHostStateAt; rw [hsame]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he'; rw [hsame_st] at he'; exact ih.cache_good e he'
      · intro peer t1 t2 hp; rw [hsame_st] at hp; rw [hsame]; exact ih.pend_good peer t1 t2 hp
      · intro m hm; rw [hsame] at hm; exact ih.inFlight_good m hm
      · intro h t1 t3 t4 hne hf; rw [hsame_st] at hf; exact ih.pongFence_good h t1 t3 t4 hne hf
      · intro h ref rr tl hcr; rw [hsame_st] at hcr; exact ih.capRef_good h ref rr tl hcr
      · rw [hsame_st, hsame]; exact ih.sender_held_le
      · intro r hr; rw [hsame_st, hsame]; exact ih.sender_outRing_good r hr
  | some u0 =>
      have hst_next : σ.states w la (n + 1)
          = ({ st with timers := st.timers.eraseIdx idx }).handle σ w la u0.host u0.time .timer := by
        rw [hstep, hget]
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have htime_eq : σ.eventTime w la n = (st.toState.key w (.timer idx)).1 := by
        unfold CodedSolution.eventTime; rw [he]
      have hkey_eq : (st.toState.key w (.timer idx)).1 = u0.time := by
        simp [State.key, hget]
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w u0.time := by
        rw [← hkey_eq]
        exact st.step_dueFrom σ w la he (htime_eq ▸ hdue_cur)
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
      have hstate : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = u0.host then
              (stepHost cfg tp u0.host
                (tightHostStateAt dep lookahead c knobs w la u0.host n)
                ⟨(w.clock u0.host).read u0.time, .timer⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := by
        intro h'
        unfold tightHostStateAt
        rw [hst_next]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n u0.host h' u0.time .timer
          st0 rfl
      have hunch : ∀ h',
          (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).cache
            = (tightHostStateAt dep lookahead c knobs w la h' n).cache
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
            = (tightHostStateAt dep lookahead c knobs w la h' n).pend
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pongFence
            = (tightHostStateAt dep lookahead c knobs w la h' n).pongFence
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
            = (tightHostStateAt dep lookahead c knobs w la h' n).capRef
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).held
            = (tightHostStateAt dep lookahead c knobs w la h' n).held
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).outRing
            = (tightHostStateAt dep lookahead c knobs w la h' n).outRing
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).outCount
            = (tightHostStateAt dep lookahead c knobs w la h' n).outCount := by
        intro h'
        rw [hstate h']
        by_cases hEq : h' = u0.host
        · subst hEq
          simp only [↓reduceIte]
          unfold stepHost stepTimer; dsimp only
          by_cases hs : u0.host = cfg.sender <;> simp [hs]
        · simp [hEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he'; rw [(hunch dep.sender).1] at he'; exact ih.cache_good e he'
      · intro peer t1 t2 hp
        rw [(hunch dep.sender).2.1] at hp
        obtain ⟨s₁, a₂, h12, hda, hs1⟩ := ih.pend_good peer t1 t2 hp
        have ha_le : a₂ ≤ u0.time := by
          rw [← hkey_eq]; exact dueFrom_le_of_mem_due' hda ((earliest_spec _ _ _ he).1)
        exact ⟨s₁, a₂, h12, dueFrom_mono_time' ha_le hdue_step, hs1⟩
      · intro m hm
        rw [hst_next] at hm
        rcases tightHostStateAt_step_sends_mem dep lookahead c knobs w la n u0.host
            u0.time .timer st0 rfl hm with hold | hnew
        · exact ih.inFlight_good m hold
        · obtain ⟨dst, msg, sym?, hmem, ho, hd, hc, ht⟩ := hnew
          obtain ⟨hsym, hctrl_mem⟩ := stepHost_timer_sends cfg tp u0.host _ _ hmem
          have hraw : m.contents.2 = .raw ∅ := by rw [hc, hsym]; rfl
          refine ⟨fun _ => hraw, ?_⟩
          rw [hc]
          unfold stepTimer at hctrl_mem
          dsimp only at hctrl_mem
          by_cases hs : u0.host = cfg.sender
          · simp only [hs, ↓reduceIte, List.mem_append] at hctrl_mem
            rcases hctrl_mem with (hping | hsync) | hpong
            · rw [List.mem_map] at hping
              obtain ⟨d', -, heq⟩ := hping
              injection heq with _ h2; subst h2
              exact ⟨u0.time, ht, by rw [ho, hs]⟩
            · rw [List.mem_map] at hsync
              obtain ⟨d', -, heq⟩ := hsync
              injection heq with _ h2; subst h2; trivial
            · rw [List.mem_filterMap] at hpong
              obtain ⟨d', -, hopt⟩ := hpong
              obtain ⟨⟨t1, t2⟩, hpd, heq⟩ := Option.map_eq_some_iff.mp hopt
              injection heq with hd' hmsg'
              subst hd'; subst hmsg'
              intro _
              obtain ⟨s₁, a₂, h12, hda, hs1⟩ := ih.pend_good d' t1 t2 hpd
              have ha_le : a₂ ≤ u0.time := by
                rw [← hkey_eq]; exact dueFrom_le_of_mem_due' hda ((earliest_spec _ _ _ he).1)
              exact ⟨s₁, u0.time, lt_of_lt_of_le h12 ha_le, ht, hd.symm ▸ hs1, rfl⟩
          · simp only [hs, ↓reduceIte, List.mem_append] at hctrl_mem
            rcases hctrl_mem with (hping | hfb) | hpong
            · rw [List.mem_map] at hping
              obtain ⟨d', -, heq⟩ := hping
              injection heq with _ h2; subst h2
              exact ⟨u0.time, ht, by rw [ho]⟩
            · split_ifs at hfb with hnf
              · simp at hfb
              · simp only [List.mem_singleton] at hfb
                injection hfb with _ h2; subst h2
                exact ho.symm ▸ hs
            · rw [List.mem_filterMap] at hpong
              obtain ⟨d', -, hopt⟩ := hpong
              obtain ⟨⟨t1, t2⟩, _, heq⟩ := Option.map_eq_some_iff.mp hopt
              injection heq with hd' hmsg'
              subst hd'; subst hmsg'
              intro hor
              exact absurd (ho.symm.trans hor) hs
      · intro h t1 t3 t4 hne hf
        rw [(hunch h).2.2.1] at hf; exact ih.pongFence_good h t1 t3 t4 hne hf
      · intro h ref rr tl hcr
        rw [(hunch h).2.2.2.1] at hcr; exact ih.capRef_good h ref rr tl hcr
      · have hhn : (σ.states w la (n + 1)).handedNext = st.handedNext := by
          rw [hst_next]
          have hsa : ∀ (xs : List (H × AlgMsg H R ℝ × CodedSend)) (s : CodedState H R (AlgMsg H R ℝ)),
              (s.sendAll w u0.host u0.time
                (st0.held u0.host ∪ Observation.frames (.timer : Observation H R (AlgMsg H R ℝ × CodedSend)))
                xs).handedNext = s.handedNext := by
            intro xs s
            induction xs generalizing s with
            | nil => rfl
            | cons _ _ ihx => simp only [CodedState.sendAll, List.foldl_cons]; exact ihx _
          exact hsa _ _
        rw [(hunch dep.sender).2.2.2.1, (hunch dep.sender).2.2.2.2.1, hhn]
        exact ih.sender_held_le
      · intro r hr
        have hcnt_eq : (σ.states w la (n + 1)).askedNext r = st.askedNext r := by
          rw [hst_next]
          have hsa : ∀ (xs : List (H × AlgMsg H R ℝ × CodedSend)) (s : CodedState H R (AlgMsg H R ℝ)),
              (s.sendAll w u0.host u0.time
                (st0.held u0.host ∪ Observation.frames (.timer : Observation H R (AlgMsg H R ℝ × CodedSend)))
                xs).askedNext = s.askedNext := by
            intro xs s
            induction xs generalizing s with
            | nil => rfl
            | cons _ _ ihx => simp only [CodedState.sendAll, List.foldl_cons]; exact ihx _
          exact congrFun (hsa _ _) r
        rw [hcnt_eq, (hunch dep.sender).2.2.2.2.2.1, (hunch dep.sender).2.2.2.2.2.2]
        exact ih.sender_outRing_good r hr

private theorem tightCausalInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) :
    TightCausalInv dep lookahead c knobs p la n := by
  induction n with
  | zero => exact tightCausalInv_zero dep lookahead c knobs p la
  | succ n ih =>
      set σ := unifiedTightSolution dep lookahead c knobs
      set w := unifiedWorld dep p
      cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
      | none =>
          have hsame : σ.states w la (n + 1) = σ.states w la n := by
            change (σ.states w la n).step σ w la = _
            unfold CodedState.step; rw [he]
          have hsame_st : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
              = tightHostStateAt dep lookahead c knobs w la h' n := by
            intro h'; unfold tightHostStateAt; rw [hsame]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he'; rw [hsame_st] at he'; exact ih.cache_good e he'
          · intro peer t1 t2 hp; rw [hsame_st] at hp; rw [hsame]; exact ih.pend_good peer t1 t2 hp
          · intro m hm; rw [hsame] at hm; exact ih.inFlight_good m hm
          · intro h t1 t3 t4 hne hf; rw [hsame_st] at hf; exact ih.pongFence_good h t1 t3 t4 hne hf
          · intro h ref rr tl hcr; rw [hsame_st] at hcr; exact ih.capRef_good h ref rr tl hcr
          · rw [hsame_st, hsame]; exact ih.sender_held_le
          · intro r hr; rw [hsame_st, hsame]; exact ih.sender_outRing_good r hr
      | some e =>
          cases e with
          | handed b => exact tightCausalInv_handed dep lookahead c p la ih he
          | asked r b => exact tightCausalInv_asked dep lookahead c hk p la ih he
          | arrival idx => exact tightCausalInv_arrival dep lookahead c p la ih he
          | timer idx => exact tightCausalInv_timer dep lookahead c p la ih he

end TightCausalInvariant

/-- An installed reference inherits both the sender timestamp and the capture buffer limit. -/
theorem tightHostStateAt_capRef_bound [DecidableEq H] (dep : Deployment H R) (la : ℕ+)
    (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (p : UnifiedSpace H R)
    (n : ℕ) (h : H) (ref : ℕ) (read tgt : ℝ)
    (hcr : (tightHostStateAt dep la c kn (unifiedWorld dep p) la h n).capRef
      = some (ref, read, tgt)) :
  ∃ bc : ℕ,
    ref = bc * (AlgConfig.ofDeployment dep).capBlock
    ∧ read ≤ ((unifiedWorld dep p).clock dep.sender).read ((unifiedWorld dep p).source.handed bc)
    ∧ (unifiedWorld dep p).source.handed bc - (unifiedWorld dep p).source.capture ref
        ≤ Real.exp maxClockLogRate * (AlgConfig.ofDeployment dep).capBufDur :=
  (tightCausalInv_run dep la c hk p la n).capRef_good h ref read tgt hcr

/-! ## Section 5: Deterministic Playout Latency, Sync & Tracking Bounds -/

section PlayoutLatencyBounds

variable [DecidableEq H]

/-- Deterministic per-sample lag upper bound for `unifiedTightSolution`: whenever
`σ.plays (unifiedWorld dep p) lookahead r k = some x` and `x ≤ (n : ℝ)`, we have
`(w.speaker r).out k - w.source.capture n ≤ tightSpeakerHardLatencyCap dep r knobs - exp κ / rate`.
-/
theorem unifiedTightSolution_played_sample_lag_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) {k n : ℕ} {x : ℝ}
    (hx : (unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r k
      = some x)
    (hxn : x ≤ (n : ℝ)) :
    ((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).source.capture n
      ≤ tightSpeakerHardLatencyCap dep r knobs - Real.exp maxClockLogRate / dep.rate := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  obtain ⟨b, stepN, he, hk_blk, hnext, _, ref, refRead, tgtLat, hcr, hfen, hguard⟩ :=
    unifiedTightSolution_plays_guard dep lookahead c knobs rfl r hx
  set st := tightHostStateAt dep lookahead c knobs w lookahead (dep.host r) stepN
  have hinv := tightCausalInv_run dep lookahead c hk p lookahead stepN
  obtain ⟨bc, hbc_first, href_read, hhand_cap⟩ := hinv.capRef_good (dep.host r) ref refRead tgtLat hcr
  unfold stepAskedGuard at hguard
  simp only [Bool.and_eq_true] at hguard
  obtain ⟨hcand, ⟨⟨⟨⟨hlat0, hlatHi⟩, _hsnap⟩, hdepth⟩, _hsw⟩⟩ := hguard
  have hdepth' : (ref : ℝ) - x ≤ (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) * dep.rate :=
    (le_abs_self ((ref : ℝ) - x)).trans (of_decide_eq_true hdepth)
  have hcap_ref_n : w.source.capture ref - w.source.capture n
      ≤ Real.exp maxClockLogRate * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) := by
    by_cases hnr : n ≤ ref
    · have hsub := (unifiedWorld_capture_sub_bounds dep p hnr).2
      have hdiff : ((ref : ℝ) - (n : ℝ)) / dep.rate
          ≤ knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur := by
        rw [div_le_iff₀ dep.rate_pos]
        linarith
      exact hsub.trans (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le)
    · have hlt : ref < n := lt_of_not_ge hnr
      have hmc : w.source.capture ref < w.source.capture n := w.source.capture_strictMono hlt
      have hcb : 0 ≤ cfg.capBufDur :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
      have hnn : 0 ≤ Real.exp maxClockLogRate * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) :=
        mul_nonneg (Real.exp_pos _).le (by linarith [hk.maxLat_pos, hk.lqrClampDur_pos])
      linarith
  by_cases hloc : dep.host r = dep.sender
  · -- Local sender speaker
    unfold tightSpeakerHardLatencyCap
    simp only [hloc, ↓reduceIte]
    set stS := tightHostStateAt dep lookahead c knobs w lookahead dep.sender stepN
    have hst_eq : st = stS := by simp only [st, stS, hloc]
    have hlatHi' : stepAskedOrig1 cfg tp stS ((w.clock dep.sender).read ((w.speaker r).asked b))
          r ((w.speaker r).block b) ((w.speaker r).reported b)
        + (k : ℝ) * (1 / dep.rate)
        - (refRead + (x - (ref : ℝ)) * (1 / dep.rate))
        ≤ knobs.maxLat + knobs.lqrClampDur := by
      have hraw := of_decide_eq_true hlatHi
      simp only [stepAskedSyncPair, hloc] at hraw
      change sSub (sAdd (if dep.sender = dep.sender then
          (stepAskedOrig1 cfg tp stS ((w.clock dep.sender).read ((w.speaker r).asked b))
            r ((w.speaker r).block b) ((w.speaker r).reported b), s1)
        else _).1 (sMul (if dep.sender = dep.sender then
          (stepAskedOrig1 cfg tp stS ((w.clock dep.sender).read ((w.speaker r).asked b))
            r ((w.speaker r).block b) ((w.speaker r).reported b), s1)
        else _).2 (sMul (AlgScalar.ofNat k) (sDiv s1 cfg.rate))))
        (sAdd refRead (sMul (sSub x (AlgScalar.ofNat ref)) (sDiv s1 cfg.rate)))
        ≤ knobs.maxLat + knobs.lqrClampDur at hraw
      simp only [↓reduceIte] at hraw
      change stepAskedOrig1 cfg tp stS ((w.clock dep.sender).read ((w.speaker r).asked b))
          r ((w.speaker r).block b) ((w.speaker r).reported b)
        + 1 * ((k : ℝ) * (1 / dep.rate))
        - (refRead + (x - (ref : ℝ)) * (1 / dep.rate)) ≤ knobs.maxLat + knobs.lqrClampDur at hraw
      linarith
    have hx_lt_ref : x < (ref : ℝ) + (cfg.capBlock : ℝ) := by
      have hcrS : stS.capRef = some (ref, refRead, tgtLat) := hst_eq ▸ hcr
      have hheldS := (hinv.sender_held_le.2 ref refRead tgtLat hcrS).2
      have hcandS : candPlayableK (lookahead : ℕ) stS.held x = true := by
        have hla : tp.lookahead = (lookahead : ℕ) := Nat.max_eq_right lookahead.pos
        rw [← hla, ← hst_eq]; exact hcand
      have hlt := (candPlayableK_lt_of_snd_le (lookahead : ℕ) (ref + cfg.capBlock) stS.held
        hcandS hheldS).2
      exact_mod_cast hlt
    have hx_sub_ref : (x - (ref : ℝ)) * (1 / dep.rate) ≤ cfg.blockDur := by
      change (x - (ref : ℝ)) * (1 / dep.rate) ≤ (cfg.capBlock : ℝ) / dep.rate
      have h1 : x - (ref : ℝ) ≤ (cfg.capBlock : ℝ) := by linarith
      calc (x - (ref : ℝ)) * (1 / dep.rate)
          ≤ (cfg.capBlock : ℝ) * (1 / dep.rate) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_one dep.rate_pos.le)
        _ = (cfg.capBlock : ℝ) / dep.rate := mul_one_div _ _
    -- Median device origin lower bound from `sender_outRing_good`
    obtain ⟨hcnt0, hlen0, hcon0, hmem0⟩ := hinv.sender_outRing_good r hloc
    have hcnt_b : assocGet stS.outCount r 0 = b := hcnt0.trans hnext
    have hdev_pos : 1 ≤ tp.devWin := by
      unfold tp tightParamsOfDeployment deriveParams; dsimp only; omega
    set now := (w.clock dep.sender).read ((w.speaker r).asked b)
    set safeRep0 := safeOutReport cfg knobs r now ((w.speaker r).reported b)
    set safeRep := sSub safeRep0
      (sDiv (sSub (AlgScalar.ofNat (((w.speaker r).block b).head?.getD 0))
        (AlgScalar.ofNat (b * cfg.outBlock r))) cfg.rate)
    set resid := sSub safeRep (sMul (AlgScalar.ofNat b) (cfg.outBlockDur r))
    set ring1 := pushBounded tp.devWin (b, resid) (assocGet stS.outRing r [])
    have hring1_len : 0 < ring1.length := by
      rw [pushBounded_length]; omega
    have hring1_ne : ring1.map Prod.snd ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_map]; exact hring1_len)
    have horig_eq : stepAskedOrig1 cfg tp stS now r ((w.speaker r).block b) ((w.speaker r).reported b)
        = medianK (ring1.map Prod.snd) := by
      unfold stepAskedOrig1 updateDevOrigin
      dsimp only
      rw [hcnt_b]
      rfl
    have horig_mem : medianK (ring1.map Prod.snd) ∈ ring1.map Prod.snd := medianK_mem hring1_ne
    rw [List.mem_map] at horig_mem
    obtain ⟨⟨b', rval⟩, hbr_mem, hrval_eq⟩ := horig_mem
    have hring1_le : ring1.length ≤ tp.devWin := by
      rw [pushBounded_length]; exact min_le_left _ _
    have hring1_con : ∀ (i : ℕ) (hi : i < ring1.length), ring1[i].1 + ring1.length = (b + 1) + i :=
      pushBounded_consec hdev_pos (assocGet stS.outRing r []) resid (by simpa [w, hnext] using hcon0)
    obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem hbr_mem
    have hb'_con := hring1_con idx hidx
    rw [hget_idx] at hb'_con
    have hb'_le : b' ≤ b := by omega
    have hb'_gap : b + 1 - b' ≤ tp.devWin := by omega
    have hrval_lo : (w.clock dep.sender).read ((w.speaker r).asked b') + dep.speakerLead r
        - 2 * outClampSpan cfg (2 * knobs.devWinHalf + 1) r - knobs.devClampTol
        - (b' : ℝ) * cfg.outBlockDur r ≤ rval := by
      rcases pushBounded_mem tp.devWin (b, resid) (assocGet stS.outRing r []) hbr_mem with hold | hnew
      · exact hmem0 (b', rval) hold
      · obtain ⟨rfl, rfl⟩ := hnew
        have hhead : (((w.speaker r).block b).head?.getD 0) = b * cfg.outBlock r := by
          rw [outBlock_eq dep r]
          unfold PlaybackDevice.block
          have hpos := dep.devBlockSize_pos (some (dep.device r))
          have hsub : (b + 1) * dep.devBlockSize (some (dep.device r))
              - b * dep.devBlockSize (some (dep.device r))
              = dep.devBlockSize (some (dep.device r)) := by
            rw [add_mul, one_mul, Nat.add_sub_cancel_left]
          change ((List.range' (b * dep.devBlockSize (some (dep.device r)))
            ((b + 1) * dep.devBlockSize (some (dep.device r))
              - b * dep.devBlockSize (some (dep.device r)))).head?.getD 0)
            = b * dep.devBlockSize (some (dep.device r))
          rw [hsub]
          cases hsz : dep.devBlockSize (some (dep.device r)) with
          | zero => omega
          | succ m => simp [List.range']
        have hsr : safeRep = safeRep0 := by
          unfold safeRep; rw [hhead]
          change safeRep0 - (((b * cfg.outBlock r : ℕ) : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ))
            / dep.rate = safeRep0
          ring
        have hbd := (safeOutReport_bounds dep hk r now ((w.speaker r).reported b)).1
        change _ ≤ safeRep - (b : ℝ) * cfg.outBlockDur r
        rw [hsr]; linarith
    have hk_bounds : b * dep.devBlockSize (some (dep.device r)) ≤ k
        ∧ k < (b + 1) * dep.devBlockSize (some (dep.device r)) := by
      simp only [PlaybackDevice.block, List.mem_range'] at hk_blk
      obtain ⟨m, hm, rfl⟩ := hk_blk
      rw [one_mul]
      change m < (b + 1) * dep.devBlockSize (some (dep.device r))
        - b * dep.devBlockSize (some (dep.device r)) at hm
      have hmul : (b + 1) * dep.devBlockSize (some (dep.device r))
          = b * dep.devBlockSize (some (dep.device r))
            + dep.devBlockSize (some (dep.device r)) := by rw [add_mul, one_mul]
      change b * dep.devBlockSize (some (dep.device r))
          ≤ b * dep.devBlockSize (some (dep.device r)) + m
        ∧ b * dep.devBlockSize (some (dep.device r)) + m
          < (b + 1) * dep.devBlockSize (some (dep.device r))
      omega
    have hbk' : b' * dep.devBlockSize (some (dep.device r)) ≤ k :=
      (Nat.mul_le_mul_right _ hb'_le).trans hk_bounds.1
    set Δ : ℝ := ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
      + dep.speakerLead r
    have hΔ_nn : 0 ≤ Δ := add_nonneg
      (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbk')) dep.rate_pos.le)
      (dep.speakerLead_pos r).le
    have hΔ_le : Δ ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
        * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) + dep.speakerLead r := by
      have hnat : k - b' * dep.devBlockSize (some (dep.device r))
          ≤ (2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) := by
        have htp_win : tp.devWin = 2 * knobs.devWinHalf + 1 := rfl
        have h1 : k ≤ (b + 1) * dep.devBlockSize (some (dep.device r)) := hk_bounds.2.le
        have h2 : (b + 1) * dep.devBlockSize (some (dep.device r))
            - b' * dep.devBlockSize (some (dep.device r))
            = (b + 1 - b') * dep.devBlockSize (some (dep.device r)) := by
          rw [Nat.sub_mul]
        have h3 : (b + 1 - b') * dep.devBlockSize (some (dep.device r))
            ≤ (2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) :=
          Nat.mul_le_mul_right _ (htp_win ▸ hb'_gap)
        omega
      have hcast : (k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
          ≤ ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
            * (dep.devBlockSize (some (dep.device r)) : ℝ) := by
        have hc : ((k - b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)
            ≤ (((2 * knobs.devWinHalf + 1) * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        rw [Nat.cast_sub hbk'] at hc
        simpa only [Nat.cast_mul] using hc
      have hdiv := div_le_div_of_nonneg_right hcast dep.rate_pos.le
      rw [mul_div_assoc] at hdiv
      linarith
    have hout_ask' := unifiedWorld_out_sub_asked_le_of_le dep p r hbk'
    have hread_diff : (w.clock dep.sender).read ((w.speaker r).out k)
        - (w.clock dep.sender).read ((w.speaker r).asked b')
        ≤ Real.exp (2 * maxClockLogRate) * Δ := by
      have h1 := unifiedWorld_clock_sub_le_of_time_le dep p dep.sender
        (mul_nonneg (Real.exp_pos _).le hΔ_nn) hout_ask'
      have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * Δ)
          = Real.exp (2 * maxClockLogRate) * Δ := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]
      rwa [hexp] at h1
    have horig_lo : (w.clock dep.sender).read ((w.speaker r).asked b') + Δ
        - 2 * outClampSpan cfg (2 * knobs.devWinHalf + 1) r - knobs.devClampTol
        ≤ rval + (k : ℝ) * (1 / dep.rate) := by
      have heqΔ : (k : ℝ) * (1 / dep.rate) - (b' : ℝ) * cfg.outBlockDur r + dep.speakerLead r
          = Δ := by
        unfold Δ AlgConfig.outBlockDur
        rw [outBlock_eq dep r]
        change (k : ℝ) * (1 / dep.rate)
            - (b' : ℝ) * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate)
            + dep.speakerLead r
          = ((k : ℝ) - ((b' * dep.devBlockSize (some (dep.device r)) : ℕ) : ℝ)) / dep.rate
            + dep.speakerLead r
        push_cast; ring
      linarith
    have hslip : (w.clock dep.sender).read ((w.speaker r).out k)
        - (rval + (k : ℝ) * (1 / dep.rate)) ≤ tightLocalDevSlip dep r knobs := by
      have hexp_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by
        have hpos : (0 : ℝ) < 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
        linarith [Real.add_one_lt_exp hpos.ne']
      have hsp_eq : outClampSpan cfg (2 * knobs.devWinHalf + 1) r
          = dep.speakerLead r + ((2 * knobs.devWinHalf + 1 : ℕ) : ℝ)
              * ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) := by
        unfold outClampSpan AlgConfig.outBlockDur; rw [outBlock_eq dep r]; rfl
      have h1 : (Real.exp (2 * maxClockLogRate) - 1) * Δ
          + 2 * outClampSpan cfg (2 * knobs.devWinHalf + 1) r + knobs.devClampTol
          ≤ tightLocalDevSlip dep r knobs := by
        unfold tightLocalDevSlip; rw [hsp_eq]
        linarith [mul_le_mul_of_nonneg_left hΔ_le hexp_nn]
      linarith
    have hread_out_hand : (w.clock dep.sender).read ((w.speaker r).out k)
        - (w.clock dep.sender).read (w.source.handed bc)
        ≤ knobs.maxLat + knobs.lqrClampDur + cfg.blockDur + tightLocalDevSlip dep r knobs := by
      rw [horig_eq, ← hrval_eq] at hlatHi'
      linarith
    have hB_nn : 0 ≤ knobs.maxLat + knobs.lqrClampDur + cfg.blockDur
        + tightLocalDevSlip dep r knobs := by
      have hbd_nn : 0 ≤ cfg.blockDur :=
        div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le
      linarith [hk.maxLat_pos, hk.lqrClampDur_pos, tightLocalDevSlip_pos dep r hk]
    have hout_hand := unifiedWorld_clock_sub_le_inv dep p dep.sender hB_nn hread_out_hand
    have htot : (w.speaker r).out k - w.source.capture n
        = ((w.speaker r).out k - w.source.handed bc)
          + (w.source.handed bc - w.source.capture ref)
          + (w.source.capture ref - w.source.capture n) := by ring
    rw [htot]
    have hhc : w.source.handed bc - w.source.capture ref
        ≤ Real.exp maxClockLogRate * cfg.capBufDur := hbc_first ▸ hhand_cap
    have hrhs : Real.exp maxClockLogRate
        * (2 * (knobs.maxLat + knobs.lqrClampDur) + cfg.blockDur + 2 * cfg.capBufDur
            + tightLocalDevSlip dep r knobs + 1 / dep.rate)
        - Real.exp maxClockLogRate / dep.rate
        = Real.exp maxClockLogRate * (knobs.maxLat + knobs.lqrClampDur + cfg.blockDur
            + tightLocalDevSlip dep r knobs)
          + Real.exp maxClockLogRate * cfg.capBufDur
          + Real.exp maxClockLogRate * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) := by
      ring
    linarith
  · -- Remote networked speaker (`dep.host r ≠ dep.sender`)
    unfold tightSpeakerHardLatencyCap
    simp only [hloc, ↓reduceIte]
    obtain ⟨t1, t3, t4, _, hpf, _, _, hnow_t4, ht3_ref, _⟩ := hfen hloc
    obtain ⟨s₁, s₃, s₄, h13, h34, hs1, hs3, hs4, ht4_t1⟩ :=
      hinv.pongFence_good (dep.host r) t1 t3 t4 hloc hpf
    have h1 : (w.speaker r).asked b - s₄ ≤ Real.exp maxClockLogRate * knobs.syncWin :=
      unifiedWorld_clock_sub_le_inv dep p (dep.host r) hk.syncWin_pos.le
        ((hs4.symm ▸ hnow_t4).trans (min_le_left _ _))
    have hpr_nn : (0 : ℝ) ≤ (physRateBoundK : ℝ) := by rw [physRateBoundK_real]; norm_num
    have h2 : s₄ - s₃ ≤ Real.exp maxClockLogRate * (knobs.syncWin * (physRateBoundK : ℝ)) := by
      have h41 : s₄ - s₁ ≤ Real.exp maxClockLogRate * (knobs.syncWin * (physRateBoundK : ℝ)) :=
        unifiedWorld_clock_sub_le_inv dep p (dep.host r) (mul_nonneg hk.syncWin_pos.le hpr_nn)
          (by rw [hs4, hs1]; exact ht4_t1)
      linarith
    have h3 : s₃ - w.source.handed bc
        ≤ Real.exp maxClockLogRate * (knobs.maxLat + knobs.syncWin) := by
      refine unifiedWorld_clock_sub_le_inv dep p dep.sender
        (add_nonneg hk.maxLat_pos.le hk.syncWin_pos.le) ?_
      rw [hs3]; linarith
    have h4 : w.source.handed bc - w.source.capture ref
        ≤ Real.exp maxClockLogRate * cfg.capBufDur := hbc_first ▸ hhand_cap
    have h5 := unifiedWorld_out_sub_asked_le dep p r hk_blk
    have htot : (w.speaker r).out k - w.source.capture n
        = ((w.speaker r).out k - (w.speaker r).asked b)
          + ((w.speaker r).asked b - s₄)
          + (s₄ - s₃)
          + (s₃ - w.source.handed bc)
          + (w.source.handed bc - w.source.capture ref)
          + (w.source.capture ref - w.source.capture n) := by ring
    rw [htot]
    have hrhs : Real.exp maxClockLogRate
        * (dep.speakerLead r + cfg.outBlockDur r + 2 * knobs.maxLat + knobs.lqrClampDur
            + (2 + (physRateBoundK : ℝ)) * knobs.syncWin + 2 * cfg.capBufDur + 1 / dep.rate)
        - Real.exp maxClockLogRate / dep.rate
        = Real.exp maxClockLogRate * (dep.speakerLead r + cfg.outBlockDur r)
          + Real.exp maxClockLogRate * knobs.syncWin
          + Real.exp maxClockLogRate * (knobs.syncWin * (physRateBoundK : ℝ))
          + Real.exp maxClockLogRate * (knobs.maxLat + knobs.syncWin)
          + Real.exp maxClockLogRate * cfg.capBufDur
          + Real.exp maxClockLogRate * (knobs.maxLat + knobs.lqrClampDur + cfg.capBufDur) := by
      ring
    linarith

/-- **Deterministic `playTime` bounds (`unifiedTightSolution_playTime_bounds`):**
for EVERY `p : UnifiedSpace H R`, EVERY speaker `r : Fin R`, EVERY source frame `n : ℕ`,
and EVERY `t` with `playTime (w.speaker r).out (σ.plays w lookahead r) n = some t`:
  `-exp κ / rate ≤ t - w.source.capture n ≤ tightSpeakerHardLatencyCap dep r knobs ≤ tightHardLatencyCap dep knobs`. -/
theorem unifiedTightSolution_playTime_bounds (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) {n : ℕ} {t : Time}
    (ht : playTime ((unifiedWorld dep p).speaker r).out
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r) n
      = some t) :
    -Real.exp maxClockLogRate / dep.rate ≤ t - (unifiedWorld dep p).source.capture n
      ∧ t - (unifiedWorld dep p).source.capture n ≤ tightSpeakerHardLatencyCap dep r knobs := by
  classical
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  unfold playTime at ht
  split_ifs at ht with hex
  · set k := Nat.find hex
    obtain ⟨x, y, hxk, hyk, hxy, _, hxn, hny⟩ := Nat.find_spec hex
    rw [hxk, hyk] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    have hfrac0 : 0 ≤ ((n : ℝ) - x) / (y - x) :=
      div_nonneg (sub_nonneg.mpr hxn) (sub_pos.mpr hxy).le
    have hfrac1 : ((n : ℝ) - x) / (y - x) ≤ 1 := by
      rw [div_le_one (sub_pos.mpr hxy)]; linarith
    have hout_le : (w.speaker r).out k ≤ (w.speaker r).out (k + 1) :=
      (w.speaker r).out_strictMono.monotone (Nat.le_succ k)
    have ht_lo : (w.speaker r).out k
        ≤ (w.speaker r).out k + ((n : ℝ) - x) / (y - x)
          * ((w.speaker r).out (k + 1) - (w.speaker r).out k) := by
      nlinarith
    have ht_hi : (w.speaker r).out k + ((n : ℝ) - x) / (y - x)
          * ((w.speaker r).out (k + 1) - (w.speaker r).out k)
        ≤ (w.speaker r).out (k + 1) := by
      nlinarith
    have hout_step : (w.speaker r).out (k + 1) - (w.speaker r).out k
        ≤ Real.exp maxClockLogRate / dep.rate := by
      have hs := (unifiedWorld_out_sub_bounds dep p r (Nat.le_succ k)).2
      have h1 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / dep.rate = 1 / dep.rate := by push_cast; ring
      rw [h1, mul_one_div] at hs
      exact hs
    constructor
    · obtain ⟨hy0, hcap_lt⟩ := codedSolution_plays_capture_lt_out σ w lookahead r (k + 1) hyk
      have hn_le_fl : n ≤ ⌊y⌋.toNat := by
        have hfl_ge : (n : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hny)
        omega
      have hcap_n : w.source.capture n ≤ w.source.capture ⌊y⌋.toNat :=
        w.source.capture_strictMono.monotone hn_le_fl
      have hneg : -Real.exp maxClockLogRate / dep.rate = -(Real.exp maxClockLogRate / dep.rate) :=
        neg_div _ _
      linarith
    · have hlag := unifiedTightSolution_played_sample_lag_le dep lookahead c hk p r hxk hxn
      linarith

/-- Deterministic per-frame upper bound on `World.latencyAt` for `unifiedTightSolution`. -/
theorem unifiedTightSolution_latencyAt_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (n : ℕ) :
    (unifiedWorld dep p).latencyAt
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n
      ≤ ENNReal.ofReal (tightHardLatencyCap dep knobs) := by
  unfold World.latencyAt World.latency World.playTime
  cases ht : playTime ((unifiedWorld dep p).speaker r).out
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r) n with
  | none =>
      exact bot_le
  | some t =>
      dsimp only [Option.map_some]
      exact ENNReal.ofReal_le_ofReal
        (((unifiedTightSolution_playTime_bounds dep lookahead c hk p r ht).2).trans
          (tightSpeakerHardLatencyCap_le dep r knobs))

/-- Deterministic per-frame upper bound on `World.latencyCost` for `unifiedTightSolution`. -/
theorem unifiedTightSolution_latencyCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (n : ℕ) :
    (unifiedWorld dep p).latencyCost
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) n
      ≤ ENNReal.ofReal (tightHardLatencyCap dep knobs) := by
  unfold World.latencyCost
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · calc ((R : ENNReal))⁻¹ * ∑ r : Fin R, (unifiedWorld dep p).latencyAt
          ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n
        ≤ ((R : ENNReal))⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (tightHardLatencyCap dep knobs) := by
          gcongr with r
          exact unifiedTightSolution_latencyAt_le dep lookahead c hk p r n
      _ = ((R : ENNReal))⁻¹ * ((R : ENNReal) * ENNReal.ofReal (tightHardLatencyCap dep knobs)) := by
          simp
      _ = ENNReal.ofReal (tightHardLatencyCap dep knobs) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hR.ne') (ENNReal.natCast_ne_top R),
            one_mul]

/-- Deterministic per-frame pairwise sync bound on `World.pairCost` for `unifiedTightSolution`. -/
theorem unifiedTightSolution_pairCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r₁ r₂ : Fin R) (n : ℕ) :
    (unifiedWorld dep p).pairCost
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r₁ r₂ n
      ≤ ENNReal.ofReal ((tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate) ^ 2) := by
  set w := unifiedWorld dep p
  set pl := (unifiedTightSolution dep lookahead c knobs).plays w lookahead
  set M := tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate
  unfold World.pairCost World.playTime
  cases ht1 : playTime (w.speaker r₁).out (pl r₁) n with
  | none => exact bot_le
  | some t₁ =>
      cases ht2 : playTime (w.speaker r₂).out (pl r₂) n with
      | none => exact bot_le
      | some t₂ =>
          obtain ⟨hlo1, hhi1⟩ := unifiedTightSolution_playTime_bounds dep lookahead c hk p r₁ ht1
          obtain ⟨hlo2, hhi2⟩ := unifiedTightSolution_playTime_bounds dep lookahead c hk p r₂ ht2
          have hhi1' := hhi1.trans (tightSpeakerHardLatencyCap_le dep r₁ knobs)
          have hhi2' := hhi2.trans (tightSpeakerHardLatencyCap_le dep r₂ knobs)
          have hneg : -Real.exp maxClockLogRate / dep.rate = -(Real.exp maxClockLogRate / dep.rate) :=
            neg_div _ _
          have habs : |t₁ - t₂| ≤ M := by
            rw [abs_le]
            constructor <;> linarith
          have hsq : (t₁ - t₂) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          exact ENNReal.ofReal_le_ofReal hsq

/-- Deterministic per-frame upper bound on `World.syncCost` for `unifiedTightSolution`. -/
theorem unifiedTightSolution_syncCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (n : ℕ) :
    (unifiedWorld dep p).syncCost
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) n
      ≤ ENNReal.ofReal ((tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate) ^ 2) := by
  set w := unifiedWorld dep p
  set pl := (unifiedTightSolution dep lookahead c knobs).plays w lookahead
  set M := tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate
  unfold World.syncCost
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · have hcard : (Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)).card ≤ R ^ 2 := by
      calc (Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)).card
          ≤ (Finset.univ : Finset (Fin R × Fin R)).card := Finset.card_filter_le _ _
        _ = R ^ 2 := by simp [sq]
    calc ((R : ENNReal) ^ 2)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
          w.pairCost pl q.1 q.2 n
        ≤ ((R : ENNReal) ^ 2)⁻¹ * ∑ _q ∈ Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2),
            ENNReal.ofReal (M ^ 2) := by
          gcongr with q
          exact unifiedTightSolution_pairCost_le dep lookahead c hk p q.1 q.2 n
      _ = ((R : ENNReal) ^ 2)⁻¹
            * (((Finset.univ.filter (fun q : Fin R × Fin R => q.1 < q.2)).card : ENNReal)
              * ENNReal.ofReal (M ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R : ENNReal) ^ 2)⁻¹ * (((R : ENNReal) ^ 2) * ENNReal.ofReal (M ^ 2)) := by
          gcongr
          exact_mod_cast hcard
      _ = ENNReal.ofReal (M ^ 2) := by
          have hne0 : ((R : ENNReal) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hR.ne')
          have hnet : ((R : ENNReal) ^ 2) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top R)
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnet, one_mul]

/-- Deterministic per-frame upper bound on `World.trackingAt` for `unifiedTightSolution`. -/
theorem unifiedTightSolution_trackingAt_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (r : Fin R) (n : ℕ) :
    (unifiedWorld dep p).trackingAt
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n
      ≤ ENNReal.ofReal
          (2 * (tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate) ^ 2
            + 2 * ((unifiedWorld dep p).target n) ^ 2) := by
  set w := unifiedWorld dep p
  set pl := (unifiedTightSolution dep lookahead c knobs).plays w lookahead
  set M := tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate
  unfold World.trackingAt World.latency World.playTime
  cases ht : playTime (w.speaker r).out (pl r) n with
  | none => exact bot_le
  | some t =>
      dsimp only [Option.map_some]
      obtain ⟨hlo, hhi⟩ := unifiedTightSolution_playTime_bounds dep lookahead c hk p r ht
      have hhi' := hhi.trans (tightSpeakerHardLatencyCap_le dep r knobs)
      have hcap_nn := (tightHardLatencyCap_pos dep knobs).le
      have hinv_nn := div_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le
      have hneg : -Real.exp maxClockLogRate / dep.rate = -(Real.exp maxClockLogRate / dep.rate) :=
        neg_div _ _
      have habs : |t - w.source.capture n| ≤ M := by
        rw [abs_le]; constructor <;> linarith
      have hsq : (t - w.source.capture n) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((t - w.source.capture n) + w.target n)])

/-- Deterministic per-frame upper bound on `World.trackingCost` for `unifiedTightSolution`. -/
theorem unifiedTightSolution_trackingCost_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (n : ℕ) :
    (unifiedWorld dep p).trackingCost
      ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) n
      ≤ ENNReal.ofReal
          (2 * (tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate) ^ 2
            + 2 * ((unifiedWorld dep p).target n) ^ 2) := by
  unfold World.trackingCost
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · calc ((R : ENNReal))⁻¹ * ∑ r : Fin R, (unifiedWorld dep p).trackingAt
          ((unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead) r n
        ≤ ((R : ENNReal))⁻¹ * ∑ _r : Fin R, ENNReal.ofReal
            (2 * (tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate) ^ 2
              + 2 * ((unifiedWorld dep p).target n) ^ 2) := by
          gcongr with r
          exact unifiedTightSolution_trackingAt_le dep lookahead c hk p r n
      _ = ENNReal.ofReal
            (2 * (tightHardLatencyCap dep knobs + Real.exp maxClockLogRate / dep.rate) ^ 2
              + 2 * ((unifiedWorld dep p).target n) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hR.ne') (ENNReal.natCast_ne_top R),
            one_mul]

end PlayoutLatencyBounds

end Unisono.Solutions.Tight
