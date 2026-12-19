/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingReceiverXruns
public import Unisono.Spec.Models.StreamingDisturbanceLower
public import Unisono.Spec.Skips
public import Unisono.Solutions.FixedDelay.Speed
public import Unisono.Solutions.Controller.Combined
public import Unisono.Solutions.Controller.Limited

/-!
# Burst-outage lower bound for non-ARQ (handover-only) solutions

Any solution that transmits a capture block's audio frames only when the capture
device hands that block over — with any number of redundant copies, any clock or
device estimator, and any playout-level rule, but no later retransmission (ARQ)
— loses **every** copy of a block whenever a burst link outage is active at the
block's release instant (`0 < backlog (outage sender h) (released sender h (handed b))`).

This file proves the resulting end-to-end `expectedCost` lower bound directly in
`Unisono.Spec.StreamingWorld`, parametrically in `m : Told H R`, `f : Member m`,
and `c : Weights`:

* `SendsFramesOnlyAtHandover`: a solution transmits audio frames only from
  `m.sender` and only at `.handed` events for the frames just handed over.
  Satisfied unconditionally by `FixedDelay.solution`,
  `(Controller.solution _ _ _ _).limited _`, and `Controller.combined` for
  **any** redundancy count `p.copies : ℕ`.
* `not_playsFrame_of_block_dropped`: if `2 ≤ m.devBlockSize none` and every copy of
  block `b` sent from `m.sender` to `m.host r` at `w.source.handed b` is dropped,
  then **none** of the `m.devBlockSize none` frames of block `b` is ever played by
  speaker `r` (`¬ PlaysFrame (σ.plays w lookahead r) n`).
* `outageBusyProb`: stationary probability `P(0 < backlog (outage i j) t)` of an
  active burst outage, with the elementary single-arrival lower bound
  `exp_mul_outageLength_le_outageBusyProb`.
* `noArqOutageFloor_le_expectedCost`: for every member `f : Member m` with
  `2 ≤ m.devBlockSize none`, every `c : Weights`, every `u ∈ [0, 1)`, and every
  handover-only solution `σ` satisfying `WithinStep` with bound `u`,
  `noArqOutageFloor m f c u ≤ σ.expectedCost P world lookahead c`.
* Direct weight-parametric instantiations on `FixedDelay.solution`,
  `(Controller.solution …).limited`, and `Controller.combined` for arbitrary
  `copies : ℕ`, plus `exp_mul_outageLength_le_noArqOutageFloor` bounding
  `noArqOutageFloor` from arbitrary per-speaker outage-length tails.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.NoArq

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf
  backlog backlogM measurable_backlogM measurable_backlogM_comp backlogM_eq backlogM_eq_iSup
  isBacklog_backlog handledAt sumLaw pauseLaw)

variable {H : Type} {R : ℕ}

/-! ## 1. Handover-only frame transmission -/

/-- A solution transmits audio frames only from `m.sender` and only at the
`.handed` event of the capture block carrying those frames (no later
retransmission / ARQ). -/
def SendsFramesOnlyAtHandover [DecidableEq H] (m : Told H R) {Msg : Type}
    (σ : Solution H R Msg) : Prop :=
  ∀ h view s, s ∈ (σ h view).sends →
    match view.getLast? with
    | some ⟨_, .handed frames _⟩ =>
        if h = m.sender then s.2.2 ⊆ (frames.map Prod.fst).toFinset else s.2.2 = ∅
    | _ => s.2.2 = ∅

/-- `SendsFramesOnlyAtHandover` is preserved by `Solution.SendsMore`. -/
theorem SendsFramesOnlyAtHandover.of_sendsMore [DecidableEq H] {m : Told H R}
    {Msg Msg' : Type} {σ' : Solution H R Msg'} {σ : Solution H R Msg} {π : Msg' → Msg}
    (hmore : σ'.SendsMore σ π) (hσ : SendsFramesOnlyAtHandover m σ) :
    SendsFramesOnlyAtHandover m σ' := by
  intro h view s hs
  have hmem : (s.1, π s.2.1, s.2.2) ∈ (σ h (view.map (Event.mapMsg π))).sends := by
    rw [← (hmore h view).1]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have h := hσ h (view.map (Event.mapMsg π)) (s.1, π s.2.1, s.2.2) hmem
  rw [List.getLast?_map] at h
  cases hlast : view.getLast? with
  | none =>
    rw [hlast] at h
    simpa using h
  | some e =>
    rw [hlast] at h
    cases e with
    | mk r obs =>
      cases obs <;> simpa [Event.mapMsg, Observation.mapMsg] using h

/-- `SendsFramesOnlyAtHandover` is preserved by `Solution.stepped` (hence by
both `Solution.limited` and `Solution.followed`). -/
theorem SendsFramesOnlyAtHandover.stepped [DecidableEq H] {m : Told H R}
    {Msg : Type} {σ : Solution H R Msg} (g : Option ℝ → Option ℝ → Option ℝ)
    (hσ : SendsFramesOnlyAtHandover m σ) :
    SendsFramesOnlyAtHandover m (σ.stepped g) := fun h view s hs =>
  hσ h view s hs

/-- `SendsFramesOnlyAtHandover` is preserved by `Solution.limited`. -/
theorem SendsFramesOnlyAtHandover.limited [DecidableEq H] {m : Told H R}
    {Msg : Type} {σ : Solution H R Msg} (u : ℝ)
    (hσ : SendsFramesOnlyAtHandover m σ) :
    SendsFramesOnlyAtHandover m (σ.limited u) := fun h view s hs =>
  hσ h view s hs

/-- `SendsFramesOnlyAtHandover` is preserved by `Solution.followed`. -/
theorem SendsFramesOnlyAtHandover.followed [DecidableEq H] {m : Told H R}
    {Msg : Type} {σ : Solution H R Msg} (u J : ℝ)
    (hσ : SendsFramesOnlyAtHandover m σ) :
    SendsFramesOnlyAtHandover m (σ.followed u J) := fun h view s hs =>
  hσ h view s hs

/-- **`FixedDelay.solution` sends frames only at handover**, for any `copies : ℕ`. -/
theorem fixedDelay_sendsFramesOnlyAtHandover [DecidableEq H] {m : Told H R}
    (p : FixedDelay.Params H) (hps : p.sender = m.sender) :
    SendsFramesOnlyAtHandover m (FixedDelay.solution p : Solution H R FixedDelay.Payload) := by
  intro h view s hs
  unfold FixedDelay.solution at hs
  cases hlast : view.getLast? with
  | none =>
    rw [hlast] at hs
    simp at hs
  | some e =>
    rw [hlast] at hs
    cases e with
    | mk r obs =>
      cases obs with
      | handed frames stamp =>
        dsimp only
        simp only [FixedDelay.act] at hs
        by_cases hh : h = m.sender
        · rw [ite_eq_left hh]
          have hhp : h = p.sender := hh.trans hps.symm
          rw [ite_eq_left hhp] at hs
          cases hhd : frames.head? with
          | none =>
            rw [hhd] at hs
            simp at hs
          | some f =>
            rw [hhd] at hs
            simp only [List.mem_flatMap, List.mem_replicate] at hs
            obtain ⟨_, _, _, rfl⟩ := hs
            exact Finset.Subset.refl _
        · have hhp : h ≠ p.sender := fun heq => hh (heq.trans hps)
          rw [ite_eq_right hhp] at hs
          simp at hs
      | asked r' outputs stamp =>
        dsimp only
        simp only [FixedDelay.act] at hs
        split_ifs at hs
        · simp only [List.mem_replicate] at hs
          rw [hs.2]
        · simp at hs
      | received i c F ks =>
        dsimp only
        cases c with
        | block _ _ =>
          simp only [FixedDelay.act] at hs
          simp at hs
        | ask sent =>
          simp only [FixedDelay.act] at hs
          split_ifs at hs
          · simp only [List.mem_replicate] at hs
            rw [hs.2]
          · simp at hs
        | answer _ _ =>
          simp only [FixedDelay.act] at hs
          simp at hs
      | timer =>
        dsimp only
        simp only [FixedDelay.act] at hs
        simp at hs

/-- **`Controller.solution` (and its `.limited` wrapper) sends frames only at
handover**, for any `copies`, estimators, and level rule. -/
theorem controller_limited_sendsFramesOnlyAtHandover [DecidableEq H] {m : Told H R}
    (p : FixedDelay.Params H) (hps : p.sender = m.sender)
    (clockEst : Controller.ClockEstimator) (deviceEst : Controller.DeviceEstimator)
    (levelRule : Controller.LevelRule H R) (u : ℝ) :
    SendsFramesOnlyAtHandover m
      ((Controller.solution p clockEst deviceEst levelRule :
        Solution H R Controller.Payload).limited u) :=
  (SendsFramesOnlyAtHandover.of_sendsMore (Controller.sendsMore p clockEst deviceEst levelRule)
    (fixedDelay_sendsFramesOnlyAtHandover p hps)).limited u

/-- **`Controller.combined` sends frames only at handover**, for any `copies`
and timing/level/follower settings. -/
theorem controller_combined_sendsFramesOnlyAtHandover [DecidableEq H] {m : Told H R}
    (p : FixedDelay.Params H) (hps : p.sender = m.sender)
    (t : Controller.TimingSettings) (q : Controller.LevelSettings) (share u J : ℝ) :
    SendsFramesOnlyAtHandover m
      (Controller.combined p t q share u J : Solution H R Controller.Payload) :=
  (SendsFramesOnlyAtHandover.of_sendsMore (Controller.ruled_sendsMore p _)
    (fixedDelay_sendsFramesOnlyAtHandover p hps)).followed u J

/-! ## 2. Operational consequence: a dropped capture block is never played -/

/-- If a handover-only solution has every message from `m.sender` to a remote
host `j` sent at `w.source.handed b` dropped, no message in transit destined for
`j` ever carries a frame of block `b`. -/
theorem not_mem_inFlight_of_block_dropped [DecidableEq H] {m : Told H R} {Msg : Type}
    {σ : Solution H R Msg} (hhand : SendsFramesOnlyAtHandover m σ)
    (w : World H R) (lookahead : ℕ+)
    {j : H} {b n : ℕ} (hnb : n ∈ w.source.block b)
    (hdrop : ∀ q, w.network.deliver m.sender j (w.source.handed b) q = none) :
    ∀ k, ∀ msg ∈ (σ.states w lookahead k).inFlight, msg.destination = j → n ∉ msg.frames := by
  intro k
  induction k with
  | zero =>
    intro msg hm
    simp [Solution.states, State.start] at hm
  | succ k ih =>
    intro msg hm hdest hn
    rcases σ.mem_inFlight_succ w lookahead k hm with hold
      | ⟨h, t, obs, hk, s, hs, -, hdst, -, hfr, q, hq, -⟩
    · exact ih msg hold hdest hn
    · have hns : n ∈ s.2.2 := by
        rw [hfr] at hn
        exact (Finset.mem_filter.mp hn).1
      have hspec := hhand h ((σ.states w lookahead k).views h ++ [⟨(w.clock h).read t, obs⟩]) s hs
      rw [List.getLast?_concat] at hspec
      cases obs with
      | handed frames stamp =>
        dsimp only at hspec
        by_cases hh : h = m.sender
        · rw [ite_eq_left hh] at hspec
          obtain ⟨b', -, ht, hfr_eq, -⟩ := σ.handled_handed w lookahead hk
          have hnb' : n ∈ w.source.block b' := by
            have h1 : n ∈ (frames.map Prod.fst).toFinset := hspec hns
            rw [hfr_eq] at h1
            exact (CaptureDevice.mem_brings.1 (by simpa using h1)).2
          have hbb' : b = b' := w.source.block_unique hnb hnb'
          have hs1 : s.1 = j := hdst.symm.trans hdest
          have hdeliver :
              w.network.deliver m.sender j (w.source.handed b) q = some msg.arrival := by
            rw [← hh, ← hs1, hbb', ← ht]
            exact hq
          rw [hdrop q] at hdeliver
          exact absurd hdeliver (by simp)
        · rw [ite_eq_right hh] at hspec
          rw [hspec] at hns
          exact Finset.notMem_empty n hns
      | asked _ _ _ =>
        dsimp only at hspec
        rw [hspec] at hns
        exact Finset.notMem_empty n hns
      | received _ _ _ _ =>
        dsimp only at hspec
        rw [hspec] at hns
        exact Finset.notMem_empty n hns
      | timer =>
        dsimp only at hspec
        rw [hspec] at hns
        exact Finset.notMem_empty n hns

/-- Under the same hypotheses, a remote host `j ≠ m.sender` never holds any
frame `n ∈ w.source.block b` at any step of the run. -/
theorem not_mem_held_of_block_dropped [DecidableEq H] {m : Told H R} {Msg : Type}
    {σ : Solution H R Msg} (hhand : SendsFramesOnlyAtHandover m σ)
    (w : World H R) (hws : w.sender = m.sender) (lookahead : ℕ+)
    {j : H} (hj : j ≠ m.sender) {b n : ℕ} (hnb : n ∈ w.source.block b)
    (hdrop : ∀ q, w.network.deliver m.sender j (w.source.handed b) q = none)
    (k : ℕ) :
    n ∉ (σ.states w lookahead k).held j := by
  intro hn
  obtain ⟨e, he, hne⟩ := (σ.mem_held_iff w lookahead k j n).mp hn
  obtain ⟨i, -, t, obs, hi, rfl⟩ := σ.handled_of_mem_views w lookahead he
  cases obs with
  | handed frames stamp =>
    obtain ⟨-, hsender, -⟩ := σ.handled_handed w lookahead hi
    exact hj (hsender.trans hws)
  | asked _ _ _ =>
    simp [Observation.frames] at hne
  | received _ _ F _ =>
    obtain ⟨msg, hmsg, hdest, -, -, -, hF, -⟩ := σ.handled_received w lookahead hi
    have hnf : n ∈ msg.frames := by
      rw [hF]
      exact hne
    exact not_mem_inFlight_of_block_dropped hhand w lookahead hnb hdrop i msg hmsg hdest hnf
  | timer =>
    simp [Observation.frames] at hne

/-- If `σ.plays w lookahead r k = some x`, then `0 ≤ x` and `⌊x⌋₊` is held by
`w.host r` at some step of the run. -/
theorem floor_mem_held_of_plays_some [DecidableEq H] {Msg : Type}
    (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    {r : Fin R} {k : ℕ} {x : ℝ} (hplay : σ.plays w lookahead r k = some x) :
    0 ≤ x ∧ ∃ i, ⌊x⌋₊ ∈ (σ.states w lookahead i).held (w.host r) := by
  obtain ⟨b, i, hkb, hnb, hearly, hact⟩ := exists_asked_of_plays_some σ w lookahead hplay
  have hp := σ.plays_of_asked_step_of_lt w lookahead hnb hearly hkb
    (σ.asked_lt_out_of_plays w lookahead hkb hplay)
  rw [hplay, hact] at hp
  simp only [playable] at hp
  split_ifs at hp with hc
  refine ⟨hc.1, i, hc.2 ⌊x⌋₊ ?_⟩
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hc.1
  have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have h3 : (1 : ℝ) ≤ (lookahead : ℕ) := by exact_mod_cast lookahead.pos
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **Every frame of a dropped capture block is never played** whenever
`2 ≤ m.devBlockSize none`, `m.host r ≠ m.sender`, and every copy sent at
`handed b` is dropped. -/
theorem not_playsFrame_of_block_dropped [DecidableEq H] {m : Told H R} {Msg : Type}
    {σ : Solution H R Msg} (hhand : SendsFramesOnlyAtHandover m σ)
    (w : World H R) (hws : w.sender = m.sender) (hwh : w.host = m.host)
    (hfirst : ∀ b', w.source.first b' = b' * m.devBlockSize none)
    (hB2 : 2 ≤ m.devBlockSize none) (lookahead : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) {b : ℕ}
    (hdrop : ∀ q, w.network.deliver m.sender (m.host r) (w.source.handed b) q = none)
    {n : ℕ} (hlo : b * m.devBlockSize none ≤ n) (hhi : n < (b + 1) * m.devBlockSize none) :
    ¬ PlaysFrame (σ.plays w lookahead r) n := by
  have hmem_block : ∀ m', b * m.devBlockSize none ≤ m' → m' < (b + 1) * m.devBlockSize none →
      m' ∈ w.source.block b := fun m' h1 h2 => by
    unfold CaptureDevice.block
    rw [List.mem_range'_1, hfirst b, hfirst (b + 1)]
    have hmul : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
      ring
    omega
  have hno_floor : ∀ k x, σ.plays w lookahead r k = some x →
      x < ((b * m.devBlockSize none : ℕ) : ℝ)
        ∨ (((b + 1) * m.devBlockSize none : ℕ) : ℝ) ≤ x := by
    intro k x hplay
    obtain ⟨hx0, i, hi⟩ := floor_mem_held_of_plays_some σ w lookahead hplay
    by_contra hnot
    push Not at hnot
    have hf_lo : b * m.devBlockSize none ≤ ⌊x⌋₊ := Nat.le_floor hnot.1
    have hf_hi : ⌊x⌋₊ < (b + 1) * m.devBlockSize none := (Nat.floor_lt hx0).mpr hnot.2
    have hnb : ⌊x⌋₊ ∈ w.source.block b := hmem_block ⌊x⌋₊ hf_lo hf_hi
    rw [hwh] at hi
    exact not_mem_held_of_block_dropped hhand w hws lookahead hr hnb hdrop i hi
  rintro ⟨k, x, y, hkx, hky, hxy, hstep, hxn, hny⟩
  have hnx_lt : x < ((b * m.devBlockSize none : ℕ) : ℝ) := by
    rcases hno_floor k x hkx with hxlt | hxge
    · exact hxlt
    · exfalso
      have hnlt : (n : ℝ) < (((b + 1) * m.devBlockSize none : ℕ) : ℝ) := by exact_mod_cast hhi
      linarith
  have hny_ge : (((b + 1) * m.devBlockSize none : ℕ) : ℝ) ≤ y := by
    rcases hno_floor (k + 1) y hky with hylt | hyge
    · exfalso
      have hnge : ((b * m.devBlockSize none : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      linarith
    · exact hyge
  have hB2R : (2 : ℝ) ≤ (m.devBlockSize none : ℝ) := by exact_mod_cast hB2
  have hdiff : (((b + 1) * m.devBlockSize none : ℕ) : ℝ) - ((b * m.devBlockSize none : ℕ) : ℝ)
      = (m.devBlockSize none : ℝ) := by
    push_cast
    ring
  linarith

/-- Two-case consequence of `neverPlayed_le_of_missed`: whenever `2 * N ≤ (1 - u) * K`,
`neverPlayed plays N ≤ firstFrames plays + 3 * missedBefore plays (K + 1)`. -/
theorem neverPlayed_le_firstFrames_add_three_missed {plays : ℕ → Option ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + (1 - u) ≤ y)
    {N K : ℕ} (hNK : 2 * (N : ℝ) ≤ (1 - u) * (K : ℝ)) :
    neverPlayed plays N ≤ firstFrames plays + 3 * missedBefore plays (K + 1) := by
  by_cases hcase : (N : ℝ) ≤ (1 - u) * (K : ℝ) - 3 * (missedBefore plays (K + 1) : ℝ)
  · exact neverPlayed_le_of_missed (by linarith) (by linarith) hpos hslow hcase
  · have hlt : (1 - u) * (K : ℝ) - 3 * (missedBefore plays (K + 1) : ℝ) < (N : ℝ) :=
      not_le.mp hcase
    have hN_le : (N : ℝ) ≤ 3 * (missedBefore plays (K + 1) : ℝ) := by linarith
    have hN_nat : N ≤ 3 * missedBefore plays (K + 1) := by exact_mod_cast hN_le
    exact (neverPlayed_le plays N).trans (hN_nat.trans (Nat.le_add_left _ _))

/-! ## 3. Measurable block release time and stationary outage busy probability -/

theorem fifoMax_zero (g : ℕ → Time) : fifoMax g 0 = g 0 := by
  unfold fifoMax
  simp

theorem fifoMax_succ (g : ℕ → Time) (b : ℕ) :
    fifoMax g (b + 1) = max (fifoMax g b) (g (b + 1)) := by
  refine le_antisymm ?_ ?_
  · unfold fifoMax
    refine Finset.sup'_le _ _ fun c hc => ?_
    have hc' : c < b + 2 := Finset.mem_range.mp hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
    · exact le_max_of_le_left (Finset.le_sup' g (Finset.mem_range.mpr hlt))
    · exact le_max_right _ _
  · exact max_le (fifoMax_mono g (Nat.le_succ b)) (le_fifoMax g (b + 1))

theorem measurable_fifoMax {α : Type*} [MeasurableSpace α] {g : ℕ → α → Time}
    (hg : ∀ b, Measurable (g b)) (b : ℕ) :
    Measurable fun ω => fifoMax (fun b' => g b' ω) b := by
  induction b with
  | zero =>
    simpa only [fifoMax_zero] using hg 0
  | succ b ih =>
    have heq : (fun ω => fifoMax (fun b' => g b' ω) (b + 1))
        = fun ω => max (fifoMax (fun b' => g b' ω) b) (g (b + 1) ω) :=
      funext fun ω => fifoMax_succ (fun b' => g b' ω) b
    rw [heq]
    exact ih.max (hg (b + 1))

/-- Measurable handover time of capture block `b`. -/
def handedTimeM {m : Told H R} (f : Member m) (d : Draw H R) (b : ℕ) : Time :=
  let q := fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
    + d.deviceJitter none b') b
  q + backlogM (d.hostPaused m.sender) q

/-- Measurable link-release time of a packet sent by `m.sender` to `j` at the
handover of capture block `b`. -/
def releasedHandedM {m : Told H R} (f : Member m) (d : Draw H R) (j : H) (b : ℕ) : Time :=
  let s := handedTimeM f d b
  let l := s + backlogM (d.hostPaused m.sender) s
  l + backlogM (d.linkPaused m.sender j) l

theorem measurable_handedTimeM {m : Told H R} (f : Member m) (b : ℕ) :
    Measurable fun d : Draw H R => handedTimeM f d b := by
  unfold handedTimeM
  have hq : Measurable fun d : Draw H R =>
      fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
        + d.deviceJitter none b') b :=
    measurable_fifoMax (fun b' =>
      (measurable_captureAtM f _).add
        ((measurable_pi_apply b').comp
          ((measurable_pi_apply (none : Option (Fin R))).comp measurable_draw_deviceJitter))) b
  have hHP : Measurable fun d : Draw H R => d.hostPaused m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
  exact hq.add (measurable_backlogM_comp hHP hq)

theorem measurable_releasedHandedM {m : Told H R} (f : Member m) (j : H) (b : ℕ) :
    Measurable fun d : Draw H R => releasedHandedM f d j b := by
  unfold releasedHandedM
  have hs : Measurable fun d : Draw H R => handedTimeM f d b := measurable_handedTimeM f b
  have hHP : Measurable fun d : Draw H R => d.hostPaused m.sender :=
    (measurable_pi_apply m.sender).comp measurable_draw_hostPaused
  have hl : Measurable fun d : Draw H R =>
      handedTimeM f d b + backlogM (d.hostPaused m.sender) (handedTimeM f d b) :=
    hs.add (measurable_backlogM_comp hHP hs)
  have hLP : Measurable fun d : Draw H R => d.linkPaused m.sender j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)
  exact hl.add (measurable_backlogM_comp hLP hl)

theorem handedTimeM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (b : ℕ) :
    handedTimeM f d b = (drawWorld m f hex d hd).source.handed b := by
  unfold handedTimeM
  have hq_eq : fifoMax (fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1)
        + d.deviceJitter none b') b
      = fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
        + d.deviceJitter none b') b := by
    congr 1
    funext b'
    rw [Draw.captureAtM_eq hd]
  rw [hq_eq]
  set q := fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
    + d.deviceJitter none b') b
  have hbm := backlogM_eq (hd.hostPaused_monotone m.sender) (hs.hostPaused_right m.sender)
    (isBacklog_backlog (hd.hostPaused_tame m.sender) (hd.hostPaused_monotone m.sender) q)
  dsimp only
  rw [hbm]
  rfl

theorem releasedHandedM_eq {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (j : H) (b : ℕ) :
    releasedHandedM f d j b = d.released m.sender j ((drawWorld m f hex d hd).source.handed b) := by
  unfold releasedHandedM Draw.released Draw.leaves
  rw [handedTimeM_eq hd hs hex b]
  set s := (drawWorld m f hex d hd).source.handed b
  have hbm1 := backlogM_eq (hd.hostPaused_monotone m.sender) (hs.hostPaused_right m.sender)
    (isBacklog_backlog (hd.hostPaused_tame m.sender) (hd.hostPaused_monotone m.sender) s)
  dsimp only
  rw [hbm1]
  set l := s + backlog (d.hostPaused m.sender) s
  have hbm2 := backlogM_eq (hd.linkPaused_monotone m.sender j) (hs.linkPaused_right m.sender j)
    (isBacklog_backlog (hd.linkPaused_tame m.sender j) (hd.linkPaused_monotone m.sender j) l)
  rw [hbm2]

/-- Measurable event that an active burst outage on link `(m.sender, j)` drops
all copies of capture block `b` sent at handover. -/
def outageDropEvent (m : Told H R) (f : Member m) (j : H) (b : ℕ) : Set (Draw H R) :=
  {d | 0 < backlogM (d.outage m.sender j) (releasedHandedM f d j b)}

theorem measurableSet_outageDropEvent (m : Told H R) (f : Member m) (j : H) (b : ℕ) :
    MeasurableSet (outageDropEvent m f j b) :=
  measurableSet_Ioi.preimage
    (measurable_backlogM_comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_outage))
      (measurable_releasedHandedM f j b))

/-- Stationary probability that link `(i, j)` has an active burst outage at a
fixed time `u`: `P(0 < backlog (outage i j) 0)`. -/
def outageBusyProb (m : Told H R) (f : Member m) (i j : H) : ℝ≥0∞ :=
  (GenerativeWorld.cellsLaw (Real.toNNReal (f.outageRate i j)) (f.outageLength i j))
    {c | 0 < backlogM (GenerativeWorld.pausedPath c) 0}

theorem outageBusyProb_le_one (m : Told H R) (f : Member m) (i j : H) :
    outageBusyProb m f i j ≤ 1 := by
  have := f.outageLength_prob i j
  have _ : IsProbabilityMeasure
      (GenerativeWorld.cellsLaw (Real.toNNReal (f.outageRate i j)) (f.outageLength i j)) := by
    unfold GenerativeWorld.cellsLaw; infer_instance
  exact prob_le_one

/-- For any fixed time `u`, `P(0 < backlogM (outage i j) u) = outageBusyProb m f i j`. -/
theorem measure_outageBacklogM_pos [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) (u : Time) :
    P {ω | 0 < backlogM ((D ω).outage i j) u} = outageBusyProb m f i j := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have hshift := hD.map_shiftTime u
  have hS : MeasurableSet {d : Draw H R | 0 < backlogM (d.outage i j) 0} :=
    measurableSet_Ioi.preimage
      (measurable_backlogM_comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_outage))
        measurable_const)
  have hstep1 : P {ω | 0 < backlogM ((D ω).outage i j) u}
      = P {ω | 0 < backlogM ((D ω).outage i j) 0} := by
    have h1 : {ω | 0 < backlogM ((D ω).outage i j) u}
        = (fun ω => (D ω).shiftTime m u) ⁻¹' {d : Draw H R | 0 < backlogM (d.outage i j) 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change 0 < backlogM ((D ω).outage i j) u
        ↔ 0 < backlogM (fun s => (D ω).outage i j (s + u) - (D ω).outage i j u) 0
      rw [backlogM_shift_zero ((hD.outage_law i j).rightContinuous ω) u]
    rw [h1]
    have hsh_m : AEMeasurable (fun ω => (D ω).shiftTime m u) P :=
      (measurable_shiftTime m u).comp_aemeasurable hm
    rw [← Measure.map_apply_of_aemeasurable hsh_m hS,
      hshift, Measure.map_apply_of_aemeasurable hm hS]
    rfl
  rw [hstep1]
  have hcan := hD.map_draw_eq (canonicalDraw_prior m f)
  rw [show P {ω | 0 < backlogM ((D ω).outage i j) 0} = (P.map D) {d | 0 < backlogM (d.outage i j) 0}
        from (Measure.map_apply_of_aemeasurable hm hS).symm,
    hcan, Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hS]
  have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.outage i j)
  have htame_ae : ∀ᵐ c ∂(partLaw m f (.outage i j)),
      GenerativeWorld.tamePath c = GenerativeWorld.pausedPath c := by
    have := f.outageLength_prob i j
    have hload :
        ((Real.toNNReal (f.outageRate i j) : ℝ≥0) : ℝ) * ∫ x, x ∂(f.outageLength i j) < 1 := by
      rw [Real.coe_toNNReal _ (f.outageRate_nonneg i j)]
      exact f.outageLoad_lt_one i j
    exact (GenerativeWorld.ae_tame_pausedPath (Real.toNNReal (f.outageRate i j))
      (f.outageLength i j) (f.outageLength_pos i j) (f.outageLength_mean i j) hload).mono
      fun c hc => GenerativeWorld.tamePath_of_tame hc
  have hpre_eq : canonicalDraw f ⁻¹' {d | 0 < backlogM (d.outage i j) 0}
      =ᵐ[Measure.infinitePi (partLaw m f)]
      (fun y : (p : Part H R) → p.Coordinate => y (.outage i j)) ⁻¹'
        {c | 0 < backlogM (GenerativeWorld.pausedPath c) 0} := by
    refine (hmp.quasiMeasurePreserving.ae htame_ae).mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change 0 < backlogM (GenerativeWorld.tamePath (y (.outage i j))) 0
      ↔ 0 < backlogM (GenerativeWorld.pausedPath (y (.outage i j))) 0
    rw [hy]
  rw [measure_congr hpre_eq]
  have hSc :
      MeasurableSet {c : GenerativeWorld.Cells | 0 < backlogM (GenerativeWorld.pausedPath c) 0} :=
    measurableSet_Ioi.preimage
      (measurable_backlogM_comp (measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath)
        measurable_const)
  exact hmp.measure_preimage hSc.nullMeasurableSet

/-- On any random world of `f`, the exact probability that capture block `b`
hits an active burst outage on `(m.sender, j)` is `outageBusyProb m f m.sender j`,
independent of `b`. -/
theorem measure_outageDropEvent [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (j : H) (b : ℕ) :
    P (D ⁻¹' outageDropEvent m f j b) = outageBusyProb m f m.sender j := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let S₁ : Set (Part H R) := {.outage m.sender j}
  let S₂ : Set (Part H R) := {p | p ≠ .outage m.sender j}
  have hdisj : Disjoint S₂ S₁ :=
    Set.disjoint_singleton_right.mpr fun hmem => hmem rfl
  have hind := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
    (fun p => (measurable_part o p).comp_aemeasurable hm)
  let U : Ω → Time := fun ω => releasedHandedM f (D ω) j b
  let X : Ω → Time → ℝ := fun ω => (D ω).outage m.sender j
  have hU_m : AEMeasurable U P := (measurable_releasedHandedM f j b).comp_aemeasurable hm
  have hX_m : AEMeasurable X P :=
    ((measurable_pi_apply j).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_outage)).comp_aemeasurable hm
  have hswap : ∀ ω i j', (D ω).split i j' + (D ω).split j' i = 1 := hD.split_swap
  have hind_UX : IndepFun U X P := by
    rw [IndepFun_iff_Indep] at hind ⊢
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
    · let _ : MeasurableSpace Ω := MeasurableSpace.comap
        (fun ω (p : S₁) => (D ω).part o p.1) inferInstance
      have hCI : Measurable fun ω (p : S₁) => (D ω).part o p.1 := comap_measurable _
      exact measurable_iff_comap_le.mp
        (measurable_pi_iff.mp hCI ⟨.outage m.sender j, Set.mem_singleton _⟩)
    · let _ : MeasurableSpace Ω := MeasurableSpace.comap
        (fun ω (p : S₂) => (D ω).part o p.1) inferInstance
      have hCI : Measurable fun ω (p : S₂) => (D ω).part o p.1 := comap_measurable _
      have hcoord : ∀ (p : Part H R) (hp : p ≠ .outage m.sender j),
          Measurable fun ω => (D ω).part o p := fun p hp =>
        measurable_pi_iff.mp hCI ⟨p, hp⟩
      let D₀ : Ω → Draw H R := fun ω => { D ω with outage := fun _ _ _ => 0 }
      have hD₀_m : Measurable D₀ := by
        refine measurable_draw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ measurable_const ?_ ?_
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' => ?_
          by_cases hij : i = j'
          · have e : (fun ω => (D₀ ω).split i j') = fun _ => 1 / 2 := funext fun ω => by
              have hs := hswap ω i j'; rw [← hij] at hs
              show (D ω).split i j' = 1 / 2; rw [← hij]; linarith
            rw [e]; exact measurable_const
          · have hc : Measurable fun ω =>
                (D ω).split (o (pairOf i j' hij)).1.1 (o (pairOf i j' hij)).1.2 :=
              hcoord (.split (pairOf i j' hij)) (by simp)
            rcases refOrientation_pairOf i j' hij with hp | hp
            · have e : (fun ω => (D₀ ω).split i j') = fun ω =>
                  (D ω).split (o (pairOf i j' hij)).1.1 (o (pairOf i j' hij)).1.2 :=
                funext fun ω => by rw [hp]
              rw [e]; exact hc
            · have e : (fun ω => (D₀ ω).split i j') = fun ω =>
                  1 - (D ω).split (o (pairOf i j' hij)).1.1 (o (pairOf i j' hij)).1.2 :=
                funext fun ω => by
                  rw [hp]; have hs := hswap ω i j'
                  show (D ω).split i j' = 1 - (D ω).split j' i; linarith
              rw [e]; exact measurable_const.sub hc
        · exact measurable_pi_iff.mpr fun h' => hcoord (.offset h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.logRate h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => measurable_pi_iff.mpr fun k =>
            hcoord (.wander h' k) (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.deviceLogRate x') (by simp)
        · exact measurable_pi_iff.mpr fun x' => measurable_pi_iff.mpr fun k =>
            hcoord (.deviceWander x' k) (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.reportError x') (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.deviceJitter x') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.jitterCount i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.jitterLevel i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.linkPaused i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            measurable_pi_iff.mpr fun q => hcoord (.dropped i j' q) (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.hostPaused h') (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.reportQuant x') (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.reportOutlier x') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.txJitterCount h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.txJitterLevel h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.rxJitterCount h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.rxJitterLevel h') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.pktJitter i j') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.mediumStorm h') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.stormLoss i j') (by simp)
        · exact hcoord .channelStorm (by simp)
      have hU_eq : U = fun ω => releasedHandedM f (D₀ ω) j b := rfl
      rw [hU_eq]
      exact measurable_iff_comap_le.mp ((measurable_releasedHandedM f j b).comp hD₀_m)
  let E : Set (Time × (Time → ℝ)) := {p | 0 < backlogM p.2 p.1}
  have hEm : MeasurableSet E :=
    measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
  have hpre : D ⁻¹' outageDropEvent m f j b = (fun ω => (U ω, X ω)) ⁻¹' E := rfl
  have _ : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU_m).mpr hprob
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX_m).mpr hprob
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hU_m.prodMk hX_m) hEm,
    (indepFun_iff_map_prod_eq_prod_map_map hU_m hX_m).mp hind_UX,
    Measure.prod_apply hEm]
  have hsec : ∀ u : Time, (P.map X) (Prod.mk u ⁻¹' E) = outageBusyProb m f m.sender j := by
    intro u
    have hSu : MeasurableSet (Prod.mk u ⁻¹' E) :=
      hEm.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply_of_aemeasurable hX_m hSu]
    exact measure_outageBacklogM_pos hD m.sender j u
  simp_rw [hsec]
  rw [lintegral_const, measure_univ, mul_one]

/-- Single-arrival lower bound on `outageBusyProb`: for any `s > 0`, a single
outage of length `> s` beginning in `(-s, 0]` forces `0 < backlogM (pausedPath c) 0`. -/
theorem exp_mul_outageLength_le_outageBusyProb (m : Told H R) (f : Member m) (i j : H)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.exp (-(f.outageRate i j * s)) * (f.outageRate i j * s))
        * f.outageLength i j (Set.Ioi s)
      ≤ outageBusyProb m f i j := by
  have := f.outageLength_prob i j
  set r : ℝ≥0 := Real.toNNReal (f.outageRate i j)
  have hr_eq : (r : ℝ) = f.outageRate i j := Real.coe_toNNReal _ (f.outageRate_nonneg i j)
  have hload : (r : ℝ) * ∫ x, x ∂(f.outageLength i j) < 1 := by
    rw [hr_eq]; exact f.outageLoad_lt_one i j
  have htame_ae := GenerativeWorld.ae_tame_pausedPath r (f.outageLength i j)
    (f.outageLength_pos i j) (f.outageLength_mean i j) hload
  have hsub_ae : ({c : GenerativeWorld.Cells |
        s < GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)} : Set _)
      ≤ᵐ[GenerativeWorld.cellsLaw r (f.outageLength i j)]
      {c | 0 < backlogM (GenerativeWorld.pausedPath c) 0} := by
    filter_upwards [htame_ae] with c hc hlt
    have hbm := backlogM_eq (GenerativeWorld.pausedPath_monotone c)
      (GenerativeWorld.pausedPath_rightContinuous c)
      (isBacklog_backlog hc (GenerativeWorld.pausedPath_monotone c) 0)
    rw [hbm]
    have hge : GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s) - (0 - (-s))
        ≤ backlog (GenerativeWorld.pausedPath c) 0 :=
      (isBacklog_backlog hc (GenerativeWorld.pausedPath_monotone c) 0).1
        ⟨-s, by linarith, rfl⟩
    linarith
  have hlaw := GenerativeWorld.hasLaw_pausedPath_sub r (f.outageLength i j)
    (f.outageLength_pos i j) (show -s ≤ (0 : ℝ) by linarith)
  have hcount : Real.toNNReal ((r : ℝ) * ((0 : ℝ) - (-s)))
      = Real.toNNReal (f.outageRate i j * s) := by
    rw [hr_eq, zero_sub, neg_neg]
  rw [hcount] at hlaw
  set cnt : ℝ≥0 := Real.toNNReal (f.outageRate i j * s)
  have hcnt_eq : (cnt : ℝ) = f.outageRate i j * s :=
    Real.coe_toNNReal _ (mul_nonneg (f.outageRate_nonneg i j) hs.le)
  have hmeas_eq : GenerativeWorld.cellsLaw r (f.outageLength i j)
        {c | s < GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)}
      = pauseLaw cnt (f.outageLength i j) (Set.Ioi s) := by
    have hpre : {c : GenerativeWorld.Cells |
          s < GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)}
        = (fun c => GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (-s)) ⁻¹'
            Set.Ioi s := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
  have hterm1 : ENNReal.ofReal (Real.exp (-(f.outageRate i j * s)) * (f.outageRate i j * s))
        * f.outageLength i j (Set.Ioi s)
      ≤ pauseLaw cnt (f.outageLength i j) (Set.Ioi s) := by
    have hle := Measure.le_sum (fun n : ℕ => poissonMeasure cnt {n} • sumLaw (f.outageLength i j) n)
      1 (Set.Ioi s)
    refine le_trans ?_ hle
    simp only [smul_apply, smul_eq_mul, sumLaw, Measure.dirac_zero_conv, poissonMeasure_singleton,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [hcnt_eq]
  exact hterm1.trans (hmeas_eq.symm.le.trans (measure_mono_ae hsub_ae))

/-! ## 4. End-to-end expected-cost lower bound for non-ARQ solutions -/

/-- **Burst-outage missed-sample cost floor for handover-only (non-ARQ) solutions.** -/
def noArqOutageFloor [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) :
    ℝ≥0∞ :=
  (c.missed : ℝ≥0∞) * ENNReal.ofReal ((1 - u) * m.rate * Real.exp (-m.clockTolerance) / 6)
    * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then 0 else outageBusyProb m f m.sender (m.host r))

/-- Adding a vanishing sequence in `ℝ≥0∞` does not increase `limsup`. -/
private theorem limsup_add_le_of_tendsto_zero {a b : ℕ → ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 0)) :
    limsup (fun n => a n + b n) atTop ≤ limsup b atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have hε0 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  have hby : limsup b atTop < y - (ε : ℝ≥0∞) := by
    have hεy : (ε : ℝ≥0∞) ≤ y := (le_add_left le_rfl).trans hy.le
    rw [← ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top, tsub_add_cancel_of_le hεy]
    exact hy
  have hev_a : ∀ᶠ n in atTop, a n ≤ (ε : ℝ≥0∞) :=
    (ha.eventually (Iio_mem_nhds hε0)).mono fun _ h => h.le
  have hev_b : ∀ᶠ n in atTop, b n ≤ y - (ε : ℝ≥0∞) :=
    (eventually_lt_of_limsup_lt hby).mono fun _ h => h.le
  have hev : ∀ᶠ n in atTop, a n + b n ≤ y := by
    filter_upwards [hev_a, hev_b] with n hna hnb
    have hεy : (ε : ℝ≥0∞) ≤ y := (le_add_left le_rfl).trans hy.le
    calc a n + b n ≤ (ε : ℝ≥0∞) + (y - (ε : ℝ≥0∞)) := add_le_add hna hnb
      _ = y := add_tsub_cancel_of_le hεy
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => zero_le) hev

/-- **End-to-end burst-outage lower bound for every handover-only (non-ARQ)
solution in `StreamingWorld`:** any solution that sends audio frames only at
block handovers (regardless of `copies : ℕ`, estimators, or playout buffer rule)
and obeys `WithinStep` with bound `u ∈ [0, 1)` pays at least
`noArqOutageFloor m f c u` in expected cost. -/
theorem noArqOutageFloor_le_expectedCost [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hB2 : 2 ≤ m.devBlockSize none) {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world) {Msg : Type} (σ : Solution H R Msg)
    (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hhand : SendsFramesOnlyAtHandover m σ)
    (hstep : AlmostSurely m f fun w => σ.WithinStep w lookahead u) :
    noArqOutageFloor m f c u ≤ σ.expectedCost P world lookahead c := by
  classical
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [noArqOutageFloor]
  obtain ⟨D, hD, hB⟩ := hH
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h := by
    have hω0 : Nonempty Ω := by
      by_contra hne
      have : IsEmpty Ω := not_nonempty_iff.mp hne
      have h1 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
      rw [measure_univ] at h1
      exact one_ne_zero h1
    exact hω0.elim fun ω => by
      have h1 := (hB ω).sender_eq
      have h2 := (hB ω).host_eq
      intro h
      rcases (world ω).hosts h with hs | ⟨r, hr⟩
      · left; exact hs.trans h1
      · right; exact ⟨r, by rw [← h2]; exact hr⟩
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  set B : ℕ := m.devBlockSize none
  have hBpos : 0 < B := m.devBlockSize_pos none
  have hBposR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  set t0Max : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (speakerStartMax m f)
  have ht0Max_nn : 0 ≤ t0Max := by
    have h0 : 0 ≤ speakerStartMax m f ⟨0, hR⟩ := by
      unfold speakerStartMax
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) f.offsetRange_pos.le)
    exact h0.trans (Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ ⟨0, hR⟩))
  -- Horizon sequence: `N n = n * B` frames, `K n = ⌈2 * N n / (1 - u)⌉₊` output samples.
  let K : ℕ → ℕ := fun n => ⌈(2 * ((n * B : ℕ) : ℝ)) / (1 - u)⌉₊
  let T : ℕ → ℝ := fun n => t0Max + 1 + (((K n + 1 : ℕ) : ℝ)) / ρ_lo
  have hNK : ∀ n, 2 * ((n * B : ℕ) : ℝ) ≤ (1 - u) * (K n : ℝ) := fun n => by
    have h1 : (2 * ((n * B : ℕ) : ℝ)) / (1 - u) ≤ (K n : ℝ) := Nat.le_ceil _
    have h2 := (div_le_iff₀ h1u).mp h1
    linarith
  have hK_lt : ∀ n, (K n : ℝ) < (2 * ((n * B : ℕ) : ℝ)) / (1 - u) + 1 := fun n =>
    Nat.ceil_lt_add_one (by positivity)
  have hT_pos : ∀ n, 0 < T n := fun n => by
    have : 0 ≤ (((K n + 1 : ℕ) : ℝ)) / ρ_lo := by positivity
    simp only [T]; linarith
  have hT_tendsto : Tendsto T atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => (2 * (B : ℝ) / ((1 - u) * ρ_lo)) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun n => ?_) hlin
    have hK_ge : (2 * ((n * B : ℕ) : ℝ)) / (1 - u) ≤ (K n : ℝ) := Nat.le_ceil _
    have h1 : (2 * (B : ℝ) / ((1 - u) * ρ_lo)) * (n : ℝ) ≤ (((K n + 1 : ℕ) : ℝ)) / ρ_lo := by
      have hcast : ((n * B : ℕ) : ℝ) = (n : ℝ) * (B : ℝ) := Nat.cast_mul n B
      rw [hcast] at hK_ge
      have h2 : (2 * ((n : ℝ) * (B : ℝ)) / (1 - u)) / ρ_lo ≤ (((K n + 1 : ℕ) : ℝ)) / ρ_lo := by
        refine div_le_div_of_nonneg_right ?_ hρlo.le
        push_cast; linarith
      have h3 : (2 * (B : ℝ) / ((1 - u) * ρ_lo)) * (n : ℝ)
          = (2 * ((n : ℝ) * (B : ℝ)) / (1 - u)) / ρ_lo := by
        field_simp [h1u.ne', hρlo.ne']
      linarith
    simp only [T]; linarith
  -- Per-horizon outage-dropped-block indicator sum `A n ω`.
  let ind (r : Fin R) (b : ℕ) (ω : Ω) : ℝ≥0∞ :=
    (D ⁻¹' outageDropEvent m f (m.host r) b).indicator (fun _ => (1 : ℝ≥0∞)) ω
  let A (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then 0 else ((B : ℝ≥0∞) / 3) * ∑ b ∈ Finset.range n, ind r b ω)
  -- Uniform finite bound `A n ω / T n ≤ c.missed * ρ_lo`.
  have hM_bound : ∀ n ω, A n ω / ENNReal.ofReal (T n)
      ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ_lo := by
    intro n ω
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hT_pos n)).ne' ENNReal.ofReal_ne_top]
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hterm_le : ∀ r : Fin R,
        (if m.host r = m.sender then (0 : ℝ≥0∞)
          else ((B : ℝ≥0∞) / 3) * ∑ b ∈ Finset.range n, ind r b ω)
        ≤ (B : ℝ≥0∞) * (n : ℝ≥0∞) := by
      intro r
      split_ifs
      · exact zero_le
      · have hsum : ∑ b ∈ Finset.range n, ind r b ω ≤ (n : ℝ≥0∞) := by
          calc ∑ b ∈ Finset.range n, ind r b ω
              ≤ ∑ _b ∈ Finset.range n, (1 : ℝ≥0∞) :=
                Finset.sum_le_sum fun b _ => Set.indicator_le_self' (fun _ _ => zero_le) _
            _ = (n : ℝ≥0∞) := by simp
        have hB3 : (B : ℝ≥0∞) / 3 ≤ (B : ℝ≥0∞) :=
          ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (by norm_num))
        exact mul_le_mul' hB3 hsum
    have hsum_le : ∑ r : Fin R,
        (if m.host r = m.sender then (0 : ℝ≥0∞)
          else ((B : ℝ≥0∞) / 3) * ∑ b ∈ Finset.range n, ind r b ω)
        ≤ (R : ℝ≥0∞) * ((B : ℝ≥0∞) * (n : ℝ≥0∞)) := by
      calc _ ≤ ∑ _r : Fin R, ((B : ℝ≥0∞) * (n : ℝ≥0∞)) := Finset.sum_le_sum fun r _ => hterm_le r
        _ = (R : ℝ≥0∞) * ((B : ℝ≥0∞) * (n : ℝ≥0∞)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hA_le : A n ω ≤ (c.missed : ℝ≥0∞) * ((B : ℝ≥0∞) * (n : ℝ≥0∞)) := by
      calc A n ω ≤ (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ((B : ℝ≥0∞) * (n : ℝ≥0∞)))) :=
            mul_le_mul_right (mul_le_mul_right hsum_le _) _
        _ = (c.missed : ℝ≥0∞) * ((B : ℝ≥0∞) * (n : ℝ≥0∞)) := by
            rw [← mul_assoc ((R : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hRne hRtop, one_mul]
    have hBn_le : (B : ℝ≥0∞) * (n : ℝ≥0∞) ≤ ENNReal.ofReal ρ_lo * ENNReal.ofReal (T n) := by
      rw [← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg B), ← ENNReal.ofReal_mul hρlo.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ρ_lo * T n = ρ_lo * (t0Max + 1) + ((K n + 1 : ℕ) : ℝ) := by
        simp only [T]
        rw [mul_add, mul_div_cancel₀ _ hρlo.ne']
      have h2 : 0 ≤ ρ_lo * (t0Max + 1) := by positivity
      have h3 : (1 - u) * (K n : ℝ) ≤ (K n : ℝ) := by
        have hK0 : (0 : ℝ) ≤ K n := Nat.cast_nonneg _
        nlinarith
      have h4 := hNK n
      have hcast : ((n * B : ℕ) : ℝ) = (B : ℝ) * (n : ℝ) := by rw [Nat.cast_mul, mul_comm]
      rw [hcast] at h4
      push_cast at h1
      linarith
    calc A n ω ≤ (c.missed : ℝ≥0∞) * ((B : ℝ≥0∞) * (n : ℝ≥0∞)) := hA_le
      _ ≤ (c.missed : ℝ≥0∞) * (ENNReal.ofReal ρ_lo * ENNReal.ofReal (T n)) :=
          mul_le_mul_right hBn_le _
      _ = (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ_lo * ENNReal.ofReal (T n) := by ring
  -- Almost surely, `|offset (m.host r)| ≤ f.offsetRange`, `D ω` is regular/shaped,
  -- and `WithinStep` holds.
  have hae_off : ∀ᵐ ω ∂P, ∀ r : Fin R, |(D ω).offset (m.host r)| ≤ f.offsetRange := by
    rw [ae_all_iff]
    intro r
    have hunif := hD.offset_law (m.host r)
    have hmem : ∀ᵐ ω ∂P, (D ω).offset (m.host r) ∈ Set.Icc (-f.offsetRange) f.offsetRange := by
      rw [ae_iff]
      have hpre : {ω | (D ω).offset (m.host r) ∉ Set.Icc (-f.offsetRange) f.offsetRange}
          = (fun ω => (D ω).offset (m.host r)) ⁻¹' (Set.Icc (-f.offsetRange) f.offsetRange)ᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hunif.aemeasurable measurableSet_Icc.compl,
        hunif.map_eq]
      exact (ae_iff.mp (ProbabilityTheory.ae_cond_mem (μ := volume) measurableSet_Icc))
    exact hmem.mono fun ω hω => abs_le.mpr hω
  have hae_step : ∀ᵐ ω ∂P, σ.WithinStep (world ω) lookahead u := hstep Ω P D world hD hB
  have hae_out_tame : ∀ᵐ ω ∂P, ∀ r : Fin R,
      GenerativeWorld.Tame ((D ω).outage m.sender (m.host r)) := by
    rw [ae_all_iff]
    exact fun r => hD.ae_outage_tame m.sender (m.host r)
  -- Almost surely, `limsup (A n / T n) ≤ σ.cost (world ω) lookahead c`.
  have hcost_ae : ∀ᵐ ω ∂P,
      limsup (fun n => A n ω / ENNReal.ofReal (T n)) atTop ≤ σ.cost (world ω) lookahead c := by
    filter_upwards [hD.ae_regular, hae_off, hae_step, hae_out_tame]
      with ω hreg hoff hwstep hout_tame
    have hw_eq : world ω = drawWorld m f hex (D ω) hreg := (hB ω).eq_drawWorld hex hreg
    have hs := hD.shaped ω
    set Cinit : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      (firstFrames (σ.plays (world ω) lookahead r) : ℝ≥0∞) / 3)
    have hCinit_top : Cinit ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')) ?_)
      exact ENNReal.sum_ne_top.mpr fun r _ =>
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num)
    have hpt : ∀ n, A n ω / ENNReal.ofReal (T n)
        ≤ Cinit / ENNReal.ofReal (T n)
          + ((c.missed : ℝ≥0∞) * (world ω).accruedOutputs
              (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
            / ENNReal.ofReal (T n) := by
      intro n
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      have hout_lt : ∀ r, ∀ k ∈ Finset.range (K n + 1), ((world ω).speaker r).out k < T n := by
        intro r k hk
        have hk' : k < K n + 1 := Finset.mem_range.mp hk
        rw [hw_eq]
        change (D ω).outAt f r k < T n
        have h0 := hreg.outAt_zero_le_speakerStartMax r (hoff r)
        have hsup : speakerStartMax m f r ≤ t0Max :=
          Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)
        have hub := (hreg.outAt_bounds r k).2
        have hkR : (k : ℝ) < ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast hk'
        have hdiv : (k : ℝ) / ρ_lo < (((K n + 1 : ℕ) : ℝ)) / ρ_lo :=
          div_lt_div_of_pos_right hkR hρlo
        simp only [T]
        linarith
      have hacc := (world ω).sum_le_accruedOutputs
        (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞))
        (fun _ => Finset.range (K n + 1)) hout_lt
      have hper_r : ∀ r : Fin R,
          (if m.host r = m.sender then (0 : ℝ≥0∞)
            else ((B : ℝ≥0∞) / 3) * ∑ b ∈ Finset.range n, ind r b ω)
          ≤ (firstFrames (σ.plays (world ω) lookahead r) : ℝ≥0∞) / 3
            + ∑ k ∈ Finset.range (K n + 1),
                (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞) := by
        intro r
        by_cases hr : m.host r = m.sender
        · rw [ite_eq_left hr]; exact zero_le
        · rw [ite_eq_right hr]
          let lostS : Finset ℕ :=
            (Finset.range n).filter fun b => D ω ∈ outageDropEvent m f (m.host r) b
          have hind_eq : ∑ b ∈ Finset.range n, ind r b ω = (lostS.card : ℝ≥0∞) := by
            have h1 : ∀ b, ind r b ω
                = if D ω ∈ outageDropEvent m f (m.host r) b then (1 : ℝ≥0∞) else 0 := fun b => by
              unfold ind
              by_cases hb : D ω ∈ outageDropEvent m f (m.host r) b
              · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hb), ite_eq_left hb]
              · have hnot : ω ∉ D ⁻¹' outageDropEvent m f (m.host r) b := hb
                rw [Set.indicator_of_notMem hnot, ite_eq_right hb]
            simp_rw [h1]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_one]
          have hcard_le : B * lostS.card ≤ neverPlayed (σ.plays (world ω) lookahead r) (n * B) := by
            let emb : ℕ × ℕ → ℕ := fun p => p.1 * B + p.2
            have hsub : (lostS ×ˢ Finset.range B).image emb
                ⊆ (Finset.range (n * B)).filter fun fidx =>
                    ¬ PlaysFrame (σ.plays (world ω) lookahead r) fidx := by
              intro fidx hf
              obtain ⟨⟨b, j⟩, hbj, rfl⟩ := Finset.mem_image.mp hf
              rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hbj
              obtain ⟨⟨hbn, hmem⟩, hjB⟩ := hbj
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by dsimp only [emb]; nlinarith, ?_⟩
              have hdrop : ∀ q,
                  (world ω).network.deliver m.sender (m.host r)
                    ((world ω).source.handed b) q = none := by
                intro q
                rw [hw_eq]
                change (D ω).delivery f m.sender (m.host r)
                  ((drawWorld m f hex (D ω) hreg).source.handed b) q = none
                unfold Draw.delivery Draw.lost
                have hpos_out : 0 < backlog ((D ω).outage m.sender (m.host r))
                    ((D ω).released m.sender (m.host r)
                      ((drawWorld m f hex (D ω) hreg).source.handed b)) := by
                  have hbm := backlogM_eq ((hD.outage_law m.sender (m.host r)).monotone ω)
                    (hs.outage_right m.sender (m.host r))
                    (isBacklog_backlog (hout_tame r)
                      ((hD.outage_law m.sender (m.host r)).monotone ω)
                      ((D ω).released m.sender (m.host r)
                        ((drawWorld m f hex (D ω) hreg).source.handed b)))
                  rw [← hbm, ← releasedHandedM_eq hreg hs hex (m.host r) b]
                  exact hmem
                exact ite_eq_left (Or.inl hpos_out)
              exact not_playsFrame_of_block_dropped hhand (world ω) (hB ω).sender_eq (hB ω).host_eq
                (hB ω).capture_first hB2 lookahead hr hdrop (by dsimp only [emb, B]; omega)
                (by
                  dsimp only [emb, B] at hjB ⊢
                  have hmul : (b + 1) * m.devBlockSize none
                      = b * m.devBlockSize none + m.devBlockSize none := by ring
                  omega)
            have hinj : Set.InjOn emb (lostS ×ˢ Finset.range B : Finset (ℕ × ℕ)) := by
              rintro ⟨b₁, j₁⟩ h1 ⟨b₂, j₂⟩ h2 heq
              simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
                Finset.mem_range] at h1 h2
              dsimp only [emb] at heq
              have hd1 : (b₁ * B + j₁) / B = b₁ := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos,
                  Nat.div_eq_of_lt h1.2, Nat.zero_add]
              have hd2 : (b₂ * B + j₂) / B = b₂ := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos,
                  Nat.div_eq_of_lt h2.2, Nat.zero_add]
              have hb : b₁ = b₂ := by rw [← hd1, ← hd2, heq]
              subst hb
              have hj : j₁ = j₂ := by omega
              subst hj
              rfl
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, Finset.card_product,
              Finset.card_range, mul_comm] at h1
            exact h1
          have hpos : ∀ k x, σ.plays (world ω) lookahead r k = some x → 0 ≤ x :=
            fun k x hplay => (floor_mem_held_of_plays_some σ (world ω) lookahead hplay).1
          have hslow : ∀ k x y, σ.plays (world ω) lookahead r k = some x →
              σ.plays (world ω) lookahead r (k + 1) = some y → x < y → y < x + 2 →
              x + (1 - u) ≤ y := fun k x y hx hy hlt1 hlt2 => by
            have hws := hwstep r k x y hx hy hlt1 hlt2
            linarith [(abs_le.mp hws).1]
          have hskip := neverPlayed_le_firstFrames_add_three_missed hu0 hu1 hpos hslow (hNK n)
          have htot : B * lostS.card
              ≤ firstFrames (σ.plays (world ω) lookahead r)
                + 3 * missedBefore (σ.plays (world ω) lookahead r) (K n + 1) :=
            hcard_le.trans hskip
          have htotE : (B : ℝ≥0∞) * (lostS.card : ℝ≥0∞)
              ≤ (firstFrames (σ.plays (world ω) lookahead r) : ℝ≥0∞)
                + 3 * (missedBefore (σ.plays (world ω) lookahead r) (K n + 1) : ℝ≥0∞) := by
            exact_mod_cast htot
          have hdiv_mul : (B : ℝ≥0∞) / 3 * (lostS.card : ℝ≥0∞)
              = ((B : ℝ≥0∞) * (lostS.card : ℝ≥0∞)) / 3 := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          rw [hind_eq, hdiv_mul]
          have hdiv3 : ((B : ℝ≥0∞) * (lostS.card : ℝ≥0∞)) / 3
              ≤ ((firstFrames (σ.plays (world ω) lookahead r) : ℝ≥0∞)
                + 3 * (missedBefore (σ.plays (world ω) lookahead r) (K n + 1) : ℝ≥0∞)) / 3 :=
            ENNReal.div_le_div_right htotE 3
          rw [ENNReal.add_div, mul_comm (3 : ℝ≥0∞),
            ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at hdiv3
          have hmb : (missedBefore (σ.plays (world ω) lookahead r) (K n + 1) : ℝ≥0∞)
              = ∑ k ∈ Finset.range (K n + 1),
                  (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞) := by
            unfold missedBefore
            push_cast
            rfl
          rw [hmb] at hdiv3
          exact hdiv3
      calc A n ω
          ≤ (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ((firstFrames (σ.plays (world ω) lookahead r) : ℝ≥0∞) / 3
                + ∑ k ∈ Finset.range (K n + 1),
                    (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞))) :=
            mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _) _
        _ = Cinit + (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ∑ k ∈ Finset.range (K n + 1),
                (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) := by
            rw [Finset.sum_add_distrib, mul_add, mul_add]
        _ ≤ Cinit + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs
              (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n) :=
            add_le_add_right (mul_le_mul_right hacc _) _
    have hCinit_zero : Tendsto (fun n => Cinit / ENNReal.ofReal (T n)) atTop (𝓝 0) := by
      have heq : (fun n => Cinit / ENNReal.ofReal (T n))
          = fun n => ENNReal.ofReal (Cinit.toReal / T n) := funext fun n => by
        rw [ENNReal.ofReal_div_of_pos (hT_pos n), ENNReal.ofReal_toReal hCinit_top]
      rw [heq, ← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop hT_tendsto)
    have hlim_le : limsup (fun n => A n ω / ENNReal.ofReal (T n)) atTop
        ≤ limsup (fun n => ((c.missed : ℝ≥0∞) * (world ω).accruedOutputs
            (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n)) atTop :=
      (Filter.limsup_le_limsup (Eventually.of_forall hpt)).trans
        (limsup_add_le_of_tendsto_zero hCinit_zero)
    refine hlim_le.trans ?_
    refine (limsup_le_longRun (fun t => (c.missed : ℝ≥0∞)
      * (world ω).accruedOutputs (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t)
      hT_tendsto).trans ?_
    unfold Solution.cost World.cost longRun
    refine Filter.limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
      (le_add_right le_add_self) _)
      (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
      (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
  -- Compute `∫⁻ ω, A n ω / T n ∂P` via `measure_outageDropEvent`.
  set S_prob : ℝ≥0∞ := (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if m.host r = m.sender then 0 else outageBusyProb m f m.sender (m.host r)
  have hS_ne_top : S_prob ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')) ?_
    refine ENNReal.sum_ne_top.mpr fun r _ => ?_
    split_ifs
    · exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (outageBusyProb_le_one m f m.sender (m.host r))
  have hmean : ∀ n,
      ∫⁻ ω, A n ω / ENNReal.ofReal (T n) ∂P
        = (((n : ℝ≥0∞) * (B : ℝ≥0∞)) / (3 * ENNReal.ofReal (T n)))
            * ((c.missed : ℝ≥0∞) * S_prob) := by
    intro n
    have hind_int : ∀ r b, ∫⁻ ω, ind r b ω ∂P = outageBusyProb m f m.sender (m.host r) := by
      intro r b
      unfold ind
      have hsm : NullMeasurableSet (D ⁻¹' outageDropEvent m f (m.host r) b) P :=
        hm.nullMeasurable (measurableSet_outageDropEvent m f (m.host r) b)
      rw [lintegral_indicator_const₀ hsm, one_mul]
      exact measure_outageDropEvent hD (m.host r) b
    have hind_am : ∀ r b, AEMeasurable (ind r b) P := fun r b =>
      aemeasurable_const.indicator₀
        (hm.nullMeasurable (measurableSet_outageDropEvent m f (m.host r) b))
    have hA_int : ∫⁻ ω, A n ω ∂P
        = ((n : ℝ≥0∞) * ((B : ℝ≥0∞) / 3)) * ((c.missed : ℝ≥0∞) * S_prob) := by
      simp only [A]
      rw [lintegral_const_mul' (c.missed : ℝ≥0∞) _ ENNReal.coe_ne_top,
        lintegral_const_mul' ((R : ℝ≥0∞)⁻¹) _
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
        lintegral_finsetSum' _ fun r _ => by
          by_cases hr : m.host r = m.sender
          · simp only [ite_eq_left hr]; exact aemeasurable_const
          · simp only [ite_eq_right hr]
            exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun b _ => hind_am r b)]
      have hinner : ∀ r : Fin R,
          ∫⁻ ω, (if m.host r = m.sender then (0 : ℝ≥0∞)
              else ((B : ℝ≥0∞) / 3) * ∑ b ∈ Finset.range n, ind r b ω) ∂P
            = ((n : ℝ≥0∞) * ((B : ℝ≥0∞) / 3))
                * (if m.host r = m.sender then 0 else outageBusyProb m f m.sender (m.host r)) := by
        intro r
        by_cases hr : m.host r = m.sender
        · simp [hr]
        · simp only [ite_eq_right hr]
          rw [lintegral_const_mul' _ _
              (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num)),
            lintegral_finsetSum' _ fun b _ => hind_am r b]
          simp_rw [hind_int]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      simp_rw [hinner, ← Finset.mul_sum]
      simp only [S_prob]
      ac_rfl
    have hdiv_eq : (fun ω => A n ω / ENNReal.ofReal (T n))
        = fun ω => A n ω * (ENNReal.ofReal (T n))⁻¹ := funext fun _ => div_eq_mul_inv _ _
    rw [hdiv_eq,
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hT_pos n)).ne'),
      hA_int]
    have hfac : ((n : ℝ≥0∞) * ((B : ℝ≥0∞) / 3)) * (ENNReal.ofReal (T n))⁻¹
        = ((n : ℝ≥0∞) * (B : ℝ≥0∞)) / (3 * ENNReal.ofReal (T n)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      ring
    rw [mul_right_comm, hfac]
  -- Pass to the limit via `limsup_lintegral_le_of_bounded`.
  have hrf := limsup_lintegral_le_of_bounded (μ := P)
    (M := (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ_lo)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    hM_bound hcost_ae
  refine le_trans ?_ hrf
  simp_rw [hmean]
  -- Show `(n * B) / (3 * T n) → (1 - u) * ρ_lo / 6`.
  have hlim_ratio : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) * (B : ℝ≥0∞)) / (3 * ENNReal.ofReal (T n)))
      atTop (𝓝 (ENNReal.ofReal ((1 - u) * ρ_lo / 6))) := by
    have hreal : Tendsto (fun n : ℕ => ((n : ℝ) * B) / (3 * T n)) atTop
        (𝓝 ((1 - u) * ρ_lo / 6)) := by
      have hlo : Tendsto (fun n : ℕ => ((n : ℝ) * B)
            / (3 * (t0Max + 1 + (2 * ((n : ℝ) * B) / (1 - u) + 2) / ρ_lo))) atTop
          (𝓝 ((1 - u) * ρ_lo / 6)) := by
        have hrew : ∀ᶠ n : ℕ in atTop,
            ((n : ℝ) * B) / (3 * (t0Max + 1 + (2 * ((n : ℝ) * B) / (1 - u) + 2) / ρ_lo))
              = (1 : ℝ) / ((3 * (t0Max + 1 + 2 / ρ_lo) / B) / (n : ℝ)
                  + 6 / ((1 - u) * ρ_lo)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0, hBposR.ne', h1u.ne', hρlo.ne']
          ring
        refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
        have hden := (tendsto_const_div_atTop_nhds_zero_nat
          (3 * (t0Max + 1 + 2 / ρ_lo) / B)).add (tendsto_const_nhds (x := 6 / ((1 - u) * ρ_lo)))
        rw [zero_add] at hden
        have hne : 6 / ((1 - u) * ρ_lo) ≠ 0 := (div_pos (by norm_num) (mul_pos h1u hρlo)).ne'
        simpa [one_div, inv_div] using hden.inv₀ hne
      have hhi : Tendsto (fun n : ℕ => ((n : ℝ) * B)
            / (3 * (2 * ((n : ℝ) * B) / ((1 - u) * ρ_lo)))) atTop
          (𝓝 ((1 - u) * ρ_lo / 6)) := by
        have hrew : ∀ᶠ n : ℕ in atTop,
            ((n : ℝ) * B) / (3 * (2 * ((n : ℝ) * B) / ((1 - u) * ρ_lo)))
              = (1 - u) * ρ_lo / 6 := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0, hBposR.ne', h1u.ne', hρlo.ne']
          ring
        exact tendsto_const_nhds.congr' (hrew.mono fun _ h => h.symm)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hTle : T n ≤ t0Max + 1 + (2 * ((n : ℝ) * B) / (1 - u) + 2) / ρ_lo := by
          have h1 := hK_lt n
          rw [Nat.cast_mul] at h1
          have h2 : (((K n + 1 : ℕ) : ℝ)) ≤ 2 * ((n : ℝ) * B) / (1 - u) + 2 := by
            push_cast; linarith
          have h3 := div_le_div_of_nonneg_right h2 hρlo.le
          simp only [T]; linarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hTge : 2 * ((n : ℝ) * B) / ((1 - u) * ρ_lo) ≤ T n := by
          have h1 := hNK n
          rw [Nat.cast_mul] at h1
          have h2 : 2 * ((n : ℝ) * B) / (1 - u) ≤ ((K n + 1 : ℕ) : ℝ) := by
            have h3 : 2 * ((n : ℝ) * B) / (1 - u) ≤ (K n : ℝ) :=
              (div_le_iff₀ h1u).mpr (by linarith)
            push_cast; linarith
          have h3 := div_le_div_of_nonneg_right h2 hρlo.le
          have h4 : (2 * ((n : ℝ) * B) / (1 - u)) / ρ_lo
              = 2 * ((n : ℝ) * B) / ((1 - u) * ρ_lo) := by
            field_simp [h1u.ne', hρlo.ne']
          simp only [T]; linarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have heq : (fun n : ℕ => ((n : ℝ≥0∞) * (B : ℝ≥0∞)) / (3 * ENNReal.ofReal (T n)))
        = fun n : ℕ => ENNReal.ofReal (((n : ℝ) * B) / (3 * T n)) := funext fun n => by
      rw [ENNReal.ofReal_div_of_pos (mul_pos (by norm_num) (hT_pos n)),
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [heq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hK_ne_top : (c.missed : ℝ≥0∞) * S_prob ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hS_ne_top
  have hlim_prod := ENNReal.Tendsto.mul_const hlim_ratio (Or.inr hK_ne_top)
  rw [hlim_prod.limsup_eq]
  apply le_of_eq
  unfold noArqOutageFloor
  simp only [S_prob, ρ_lo]
  have hring : (1 - u) * (m.rate * Real.exp (-m.clockTolerance)) / 6
      = (1 - u) * m.rate * Real.exp (-m.clockTolerance) / 6 := by ring
  rw [hring]
  ac_rfl

/-! ## 5. Parametric outage-tail bound and instantiations on non-ARQ solutions -/

/-- **Parametric outage-tail lower bound on `noArqOutageFloor`:** for every
`m : Told H R`, every member `f : Member m`, every weight vector `c : Weights`,
every step bound `u`, and any positive threshold vector `s : Fin R → ℝ`,
`noArqOutageFloor` is at least the remote-speaker average of the single-arrival
lower bound `exp (-λ_r s_r) * (λ_r s_r) * outageLength (Ioi (s_r))`. -/
theorem exp_mul_outageLength_le_noArqOutageFloor [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u : ℝ) (s : Fin R → ℝ) (hs : ∀ r, 0 < s r) :
    (c.missed : ℝ≥0∞) * ENNReal.ofReal ((1 - u) * m.rate * Real.exp (-m.clockTolerance) / 6)
        * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if m.host r = m.sender then 0
            else ENNReal.ofReal
                (Real.exp (-(f.outageRate m.sender (m.host r) * s r))
                  * (f.outageRate m.sender (m.host r) * s r))
              * f.outageLength m.sender (m.host r) (Set.Ioi (s r)))
      ≤ noArqOutageFloor m f c u := by
  unfold noArqOutageFloor
  refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) _
  split_ifs
  · exact le_rfl
  · exact exp_mul_outageLength_le_outageBusyProb m f m.sender (m.host r) (hs r)

/-- **`FixedDelay.solution` pays at least `noArqOutageFloor`** for any `copies : ℕ`,
`latency`, `period`, `c : Weights`, and `0 ≤ p.slew ≤ u < 1`. -/
theorem fixedDelay_expectedCost_ge_noArqOutageFloor [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hB2 : 2 ≤ m.devBlockSize none) {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world) (p : FixedDelay.Params H) (hps : p.sender = m.sender)
    (hslew0 : 0 ≤ p.slew) {u : ℝ} (hslew : p.slew ≤ u) (hu1 : u < 1)
    (lookahead : ℕ+) (c : Weights) :
    noArqOutageFloor m f c u
      ≤ (FixedDelay.solution p : Solution H R FixedDelay.Payload).expectedCost
          P world lookahead c :=
  noArqOutageFloor_le_expectedCost hB2 hH _ lookahead c (hslew0.trans hslew) hu1
    (fixedDelay_sendsFramesOnlyAtHandover p hps)
    (fun _ _ _ _ world' _ _ => ae_of_all _ fun ω =>
      FixedDelay.withinStep p (world' ω) lookahead hslew0 hslew)

/-- **`(Controller.solution _ _ _ _).limited u` pays at least `noArqOutageFloor`**
for any `copies : ℕ`, estimators, level rule, `c : Weights`, and `0 ≤ u < 1`. -/
theorem controller_limited_expectedCost_ge_noArqOutageFloor [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hB2 : 2 ≤ m.devBlockSize none) {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world) (p : FixedDelay.Params H) (hps : p.sender = m.sender)
    (clockEst : Controller.ClockEstimator) (deviceEst : Controller.DeviceEstimator)
    (levelRule : Controller.LevelRule H R) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (lookahead : ℕ+) (c : Weights) :
    noArqOutageFloor m f c u
      ≤ ((Controller.solution p clockEst deviceEst levelRule :
          Solution H R Controller.Payload).limited u).expectedCost P world lookahead c :=
  noArqOutageFloor_le_expectedCost hB2 hH _ lookahead c hu0 hu1
    (controller_limited_sendsFramesOnlyAtHandover p hps clockEst deviceEst levelRule u)
    (fun _ _ _ _ world' _ _ => ae_of_all _ fun ω =>
      Controller.limited_withinStep p clockEst deviceEst levelRule u (world' ω) lookahead)

/-- **`Controller.combined` pays at least `noArqOutageFloor`** for any `copies : ℕ`,
timing/level settings, `c : Weights`, `0 ≤ u < 1`, and `1 ≤ J`. -/
theorem controller_combined_expectedCost_ge_noArqOutageFloor [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hB2 : 2 ≤ m.devBlockSize none) {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world) (p : FixedDelay.Params H) (hps : p.sender = m.sender)
    (t : Controller.TimingSettings) (q : Controller.LevelSettings) (share : ℝ)
    {u J : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hJ : 1 ≤ J)
    (lookahead : ℕ+) (c : Weights) :
    noArqOutageFloor m f c u
      ≤ (Controller.combined p t q share u J :
          Solution H R Controller.Payload).expectedCost P world lookahead c :=
  noArqOutageFloor_le_expectedCost hB2 hH _ lookahead c hu0 hu1
    (controller_combined_sendsFramesOnlyAtHandover p hps t q share u J)
    (fun _ _ _ _ world' _ _ => ae_of_all _ fun ω =>
      Controller.combined_withinStep p t q share hu0 hJ (world' ω) lookahead)

end Unisono.Solutions.NoArq
