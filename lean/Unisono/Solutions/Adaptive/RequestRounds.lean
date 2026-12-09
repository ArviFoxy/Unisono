/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ChosenMessages
public import Unisono.Solutions.Adaptive.AlgorithmCodedDelivery

/-!
# Rounds of a request and a retransmission

An attempt at a block is a message of the sender; a later attempt also needs a request of the
receiver. The times of both depend on the run, and the storms on the shared channel lose messages on
the link and on its reverse link. This file bounds the probability that such rounds are lost to
episodes, for message times in windows that are fixed or depend on parts of the draw that lose no
messages.

* `ActiveIn`, `onceIn`, `twiceIn`: an episode is active at some time of a window of length `β`, with
  bounds of the probability for one window and for two windows (`measure_activeIn_le`,
  `measure_two_activeIn_le`).
* `LossProc`, `LostIn`: the processes whose episodes lose messages on a link and on its reverse
  link, and a message that may be lost in windows (`lostIn_of_lost`, `lostIn_reverse_of_lost`).
* `roundOnce`, `roundTwice`, `roundLoss`: the bounds that a round, and that two rounds, may be lost.
  For windows of length zero, `roundOnce` is the sum of the bounds `lossOnce` of the two links
  (`roundOnce_zero`).
* `scheduleOf`, `OnSchedule`: the parts of the draw that the windows may depend on, and quantities
  that depend on them only, such as the captures, the handovers and the times at which a clock reads
  a value.
* `chosen_rounds_miss_le`: a block is missed with probability at most that of an irregular event
  plus `attemptsBound` with `roundLoss`, for messages that a run chooses (`ChosenMessage`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## Episodes that are active at some time of a window -/

section Windows

/-- **An episode is active in the window `[t, t + β]`** (`ActiveIn`): the backlog of the path `x` is
positive at `t`, or the path grows over the window. A positive backlog at any time of the window
implies it (`activeIn_of_backlogM_pos`). -/
def ActiveIn (x : ℝ → ℝ) (t β : ℝ) : Prop :=
  0 < backlogM x t ∨ valueAfter x t < valueAfter x (t + β)

/-- A positive backlog at a time of the window makes the window active. -/
theorem activeIn_of_backlogM_pos {x : ℝ → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) {t β τ : ℝ} (h₁ : t ≤ τ) (h₂ : τ ≤ t + β)
    (h : 0 < backlogM x τ) : ActiveIn x t β := by
  by_contra hnot
  simp only [ActiveIn, valueAfter_eq (hright _), not_or, not_lt] at hnot
  have hle := backlogM_add_le hmono hright t (sub_nonneg.2 h₁)
  rw [add_sub_cancel] at hle
  have hx : x τ ≤ x t := (hmono h₂).trans hnot.2
  have hmax : max 0 (backlogM x t - (τ - t)) ≤ 0 := max_le le_rfl (by linarith [hnot.1])
  linarith

/-- Whether a window is active is a measurable property of its start and of the path. -/
theorem measurableSet_activeIn {α : Type*} [MeasurableSpace α] {x : α → ℝ → ℝ} {t : α → ℝ}
    (hx : Measurable x) (ht : Measurable t) (β : ℝ) :
    MeasurableSet {a | ActiveIn (x a) (t a) β} :=
  (measurableSet_lt measurable_const (measurable_backlogM_comp hx ht)).union
    (measurableSet_lt (measurable_valueAfter_comp hx ht)
      (measurable_valueAfter_comp hx (ht.add_const β)))

/-- Whether a window is active is a measurable property of the path. -/
theorem measurableSet_activeIn_fixed (t β : ℝ) : MeasurableSet {z : ℝ → ℝ | ActiveIn z t β} :=
  measurableSet_activeIn (x := fun z : ℝ → ℝ => z) measurable_id measurable_const β

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The bound of the probability that a window of length `β` is active**: the load of the
episodes plus the expected number of episodes that begin in the window. -/
def onceIn (e : TwoPhaseEpisodes) (β : ℝ) : ℝ := e.load + e.rate * β

/-- **The bound of the probability that two windows of length `β` are both active**, the second
starting at least `s` after the end of the first. -/
def twiceIn (E : ℝ → ℝ) (e : TwoPhaseEpisodes) (β s : ℝ) : ℝ :=
  e.longer E (e.used s) + onceIn e β * (e.rate * (e.used s + β))

/-- A window of length zero is a time. -/
theorem onceIn_zero (e : TwoPhaseEpisodes) : onceIn e 0 = e.load := by
  simp [onceIn]

/-- Two windows of length zero are two times. -/
theorem twiceIn_zero (E : ℝ → ℝ) (e : TwoPhaseEpisodes) (s : ℝ) :
    twiceIn E e 0 s = e.twice E s := by
  simp [twiceIn, onceIn, TwoPhaseEpisodes.twice]

variable {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → ℝ → ℝ}

include hv in
/-- `onceIn` is nonnegative. -/
theorem onceIn_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ onceIn e β :=
  add_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg hβ)

include hv in
/-- `twiceIn` is nonnegative. -/
theorem twiceIn_nonneg {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {β s : ℝ}
    (hβ : 0 ≤ β) (hs : 0 ≤ s) : 0 ≤ twiceIn E e β s :=
  add_nonneg (hv.longer_nonneg hE (hv.used_nonneg hs)) (mul_nonneg (onceIn_nonneg hv hβ)
    (mul_nonneg hv.rate_nonneg (add_nonneg (hv.used_nonneg hs) hβ)))

/-- An episode begins in an interval of length `s` with probability at most `rate s`. -/
theorem measure_increment_pos_le_mul {rate : ℝ} {μ : Measure ℝ}
    (hX : EpisodeProcess rate μ X P) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P {ω | 0 < X ω (t + s) - X ω t} ≤ ENNReal.ofReal (rate * s) := by
  refine (measure_increment_pos_le hX t hs).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [Real.add_one_le_exp (-(rate * s))]

include hv in
/-- **A window is active with probability at most `onceIn`.** -/
theorem measure_activeIn_le (hX : EpisodeProcess e.rate e.law X P) (t : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : P {ω | ActiveIn (X ω) t β} ≤ ENNReal.ofReal (onceIn e β) := by
  have hset : {ω | ActiveIn (X ω) t β}
      = {ω | 0 < backlogM (X ω) t} ∪ {ω | 0 < X ω (t + β) - X ω t} := by
    ext ω
    simp only [ActiveIn, valueAfter_eq (hX.rightContinuous ω _), Set.mem_ofPred_eq, Set.mem_union,
      sub_pos]
  rw [hset, onceIn, ENNReal.ofReal_add hv.load_nonneg (mul_nonneg hv.rate_nonneg hβ)]
  exact (measure_union_le _ _).trans (add_le_add (hv.measure_pos_le hX t)
    (measure_increment_pos_le_mul hX t hβ))

include hv in
/-- **Two windows are both active with probability at most `twiceIn`**, when the second starts at
least `s` after the end of the first. -/
theorem measure_two_activeIn_le {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (hX : EpisodeProcess e.rate e.law X P) {t t' β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (ht : t + β + s ≤ t') :
    P {ω | ActiveIn (X ω) t β ∧ ActiveIn (X ω) t' β} ≤ ENNReal.ofReal (twiceIn E e β s) := by
  have _ := hX.prob
  set u := e.used s with hu
  have hu0 : 0 ≤ u := hv.used_nonneg hs
  have hus : u ≤ s := TwoPhaseEpisodes.used_le s
  set I : Set Ω := {ω | 0 < X ω (t' - u + (u + β)) - X ω (t' - u)} with hI
  have hIP : P I ≤ ENNReal.ofReal (e.rate * (u + β)) :=
    measure_increment_pos_le_mul hX (t' - u) (add_nonneg hu0 hβ)
  have hcover : {ω | ActiveIn (X ω) t β ∧ ActiveIn (X ω) t' β}
      ⊆ ({ω | u < backlogM (X ω) (t' - u)} ∪ ({ω | 0 < backlogM (X ω) t} ∩ I))
        ∪ ({ω | 0 < X ω (t + β) - X ω t} ∩ I) := by
    rintro ω ⟨h₁, h₂⟩
    simp only [ActiveIn, valueAfter_eq (hX.rightContinuous ω _)] at h₁ h₂
    have hmono := hX.monotone ω
    have hcase : u < backlogM (X ω) (t' - u) ∨ ω ∈ I := by
      rcases h₂ with h₂ | h₂
      · have hle := backlogM_add_le hmono (hX.rightContinuous ω) (t' - u) hu0
        rw [sub_add_cancel] at hle
        by_contra hnot
        simp only [not_or, not_lt, hI, Set.mem_ofPred_eq] at hnot
        have h3 : X ω t' ≤ X ω (t' - u + (u + β)) := hmono (by linarith)
        have h4 : max 0 (backlogM (X ω) (t' - u) - u) ≤ 0 := max_le le_rfl (by linarith [hnot.1])
        linarith [hnot.2]
      · refine Or.inr ?_
        simp only [hI, Set.mem_ofPred_eq]
        have h3 : X ω (t' - u) ≤ X ω t' := hmono (by linarith)
        rw [show t' - u + (u + β) = t' + β by ring]
        linarith
    rcases hcase with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases h₁ with h₁ | h₁
      · exact Or.inl (Or.inr ⟨h₁, hc⟩)
      · exact Or.inr ⟨by simpa only [Set.mem_ofPred_eq, sub_pos] using h₁, hc⟩
  have hA : P ({ω | 0 < backlogM (X ω) t} ∩ I)
      ≤ ENNReal.ofReal e.load * ENNReal.ofReal (e.rate * (u + β)) := by
    have hind := indepFun_backlogM_later_increment hX (show t ≤ t' - u by linarith)
      (add_nonneg hu0 hβ)
    have h := hind.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Ioi 0) measurableSet_Ioi
      measurableSet_Ioi
    exact h.le.trans (mul_le_mul' (hv.measure_pos_le hX t) hIP)
  have hB : P ({ω | 0 < X ω (t + β) - X ω t} ∩ I)
      ≤ ENNReal.ofReal (e.rate * β) * ENNReal.ofReal (e.rate * (u + β)) := by
    let τ : ℕ → ℝ := fun n => match n with
      | 0 => t
      | 1 => t + β
      | 2 => t' - u
      | _ => t' - u + (u + β)
    have hτ : Monotone τ := monotone_nat_of_le_succ fun n => by
      match n with
      | 0 => exact (by linarith : t ≤ t + β)
      | 1 => exact (by linarith : t + β ≤ t' - u)
      | 2 => exact (by linarith : t' - u ≤ t' - u + (u + β))
      | _ + 3 => exact le_rfl
    have hind : IndepFun (fun ω => X ω (t + β) - X ω t)
        (fun ω => X ω (t' - u + (u + β)) - X ω (t' - u)) P :=
      (hX.increments.nat hτ).indepFun (show (0 : ℕ) ≠ 2 by norm_num)
    have h := hind.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Ioi 0) measurableSet_Ioi
      measurableSet_Ioi
    exact h.le.trans (mul_le_mul' (measure_increment_pos_le_mul hX t hβ) hIP)
  have hr : 0 ≤ e.rate * (u + β) := mul_nonneg hv.rate_nonneg (add_nonneg hu0 hβ)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add (hv.measure_gt_le hE hX (t' - u) hu0) hA))
    hB).trans_eq ?_))
  rw [← ENNReal.ofReal_mul hv.load_nonneg, ← ENNReal.ofReal_mul (mul_nonneg hv.rate_nonneg hβ),
    ← ENNReal.ofReal_add (hv.longer_nonneg hE hu0) (mul_nonneg hv.load_nonneg hr),
    ← ENNReal.ofReal_add (add_nonneg (hv.longer_nonneg hE hu0) (mul_nonneg hv.load_nonneg hr))
      (mul_nonneg (mul_nonneg hv.rate_nonneg hβ) hr)]
  congr 1
  rw [twiceIn, onceIn, ← hu]
  ring

end Windows

/-! ## Losses of a message and of its request to episodes -/

section Rounds

/-- **The processes whose episodes lose messages on a link and on its reverse link** (`LossProc`):
the outages, the storms on the medium of the sending host and the bursts of losses of the link
(`outF`, `medF`, `burstF`) and of the reverse link (`outR`, `medR`, `burstR`), and the storms on
the shared channel (`chan`), which lose messages on both. -/
inductive LossProc
  | outF | medF | burstF | chan | outR | medR | burstR
  deriving DecidableEq, Fintype

variable {H : Type} {R : ℕ}

namespace LossProc

/-- The part of the draw that is the path of the process, for the link from `i` to `j`. -/
def part (i j : H) : LossProc → Part H R
  | outF => .outage i j
  | medF => .mediumStorm i
  | burstF => .stormLoss i j
  | chan => .channelStorm
  | outR => .outage j i
  | medR => .mediumStorm j
  | burstR => .stormLoss j i

/-- The path of the process in a draw, for the link from `i` to `j`. -/
def path (i j : H) (d : Draw H R) : LossProc → Time → ℝ
  | outF => d.outage i j
  | medF => d.mediumStorm i
  | burstF => d.stormLoss i j
  | chan => d.channelStorm
  | outR => d.outage j i
  | medR => d.mediumStorm j
  | burstR => d.stormLoss j i

/-- The value of the part of a process is a path. -/
def toPath (i j : H) : (x : LossProc) → (part (R := R) i j x).Val → Time → ℝ
  | outF => id
  | medF => id
  | burstF => id
  | chan => id
  | outR => id
  | medR => id
  | burstR => id

/-- The time of a message at which the process can lose it: its release onto the link, its access
to the shared channel, or its departure from the sending host. -/
def time (τ : MessageTimes) : LossProc → ℝ
  | outF => τ.1
  | outR => τ.1
  | chan => τ.2.2
  | _ => τ.2.1

/-- The parts of different processes are different, for different hosts. -/
theorem part_injective {i j : H} (hij : i ≠ j) : Function.Injective (part (R := R) i j) := by
  intro x y h
  cases x <;> cases y <;> first
    | rfl
    | (simp only [part, reduceCtorEq] at h; done)
    | (simp only [part, Part.outage.injEq, Part.mediumStorm.injEq, Part.stormLoss.injEq] at h
       exact absurd (by first | exact h | exact h.symm | exact h.1 | exact h.1.symm) hij)

variable {m : Told H R} {f : Member m} {i j : H}

/-- The parameters of the episodes of a process. -/
def episodes (sF : TwoPhaseLinkEpisodes m f i j) (sR : TwoPhaseLinkEpisodes m f j i) :
    LossProc → TwoPhaseEpisodes
  | outF => sF.outage
  | medF => sF.medium
  | burstF => sF.burst
  | chan => sF.channel
  | outR => sR.outage
  | medR => sR.medium
  | burstR => sR.burst

/-- The parameters of the episodes of every process are admissible. -/
theorem episodes_valid (sF : TwoPhaseLinkEpisodes m f i j) (sR : TwoPhaseLinkEpisodes m f j i)
    (x : LossProc) : (episodes sF sR x).Valid := by
  cases x
  exacts [sF.outage_valid, sF.medium_valid, sF.burst_valid, sF.channel_valid, sR.outage_valid,
    sR.medium_valid, sR.burst_valid]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- Every process is a process of episodes with its parameters. -/
theorem episodeProcess (hD : Prior m f P D) (sF : TwoPhaseLinkEpisodes m f i j)
    (sR : TwoPhaseLinkEpisodes m f j i) (x : LossProc) :
    EpisodeProcess (episodes sF sR x).rate (episodes sF sR x).law
      (fun ω => path i j (D ω) x) P := by
  cases x <;> simp only [episodes, path]
  · rw [sF.outage_rate, sF.outage_law]; exact episodeProcess_outage hD i j
  · rw [sF.medium_rate, sF.medium_law]; exact episodeProcess_mediumStorm hD i
  · rw [sF.burst_rate, sF.burst_law]; exact episodeProcess_stormLoss hD i j
  · rw [sF.channel_rate, sF.channel_law]; exact episodeProcess_channelStorm hD
  · rw [sR.outage_rate, sR.outage_law]; exact episodeProcess_outage hD j i
  · rw [sR.medium_rate, sR.medium_law]; exact episodeProcess_mediumStorm hD j
  · rw [sR.burst_rate, sR.burst_law]; exact episodeProcess_stormLoss hD j i

/-- The paths of the processes are independent. -/
theorem iIndepFun_path (hD : Prior m f P D) (hij : i ≠ j) :
    iIndepFun (fun x ω => path i j (D ω) x) P := by
  have h := ((hD.independent (GenerativeWorld.refOrientation H)).precomp
    (part_injective (R := R) hij)).comp (fun x => toPath i j x)
    (fun x => by cases x <;> exact measurable_id)
  convert h using 2 with x
  cases x <;> rfl

/-- The paths of the processes are measurable up to null sets. -/
theorem aemeasurable_path (hD : Prior m f P D) (i j : H) :
    AEMeasurable (fun ω => path i j (D ω)) P := by
  refine aemeasurable_pi_iff.mpr fun x => ?_
  cases x
  exacts [(hD.outage_law i j).aemeasurable_path, (hD.mediumStorm_law i).aemeasurable_path,
    (hD.stormLoss_law i j).aemeasurable_path, hD.channelStorm_law.aemeasurable_path,
    (hD.outage_law j i).aemeasurable_path, (hD.mediumStorm_law j).aemeasurable_path,
    (hD.stormLoss_law j i).aemeasurable_path]

end LossProc

/-- **The causes for which episodes lose a message**: an outage of its link, a storm on the medium
of the sending host with a burst of losses, or a storm on the shared channel with a burst of
losses; on the link (`true`) and on its reverse link (`false`). -/
def lossProcs : Bool × Fin 3 → Finset LossProc
  | (true, 0) => {.outF}
  | (true, 1) => {.medF, .burstF}
  | (true, 2) => {.chan, .burstF}
  | (false, 0) => {.outR}
  | (false, 1) => {.medR, .burstR}
  | (false, 2) => {.chan, .burstR}

/-- **A message may be lost to episodes** (`LostIn`): for some cause on the side `side`, all its
processes are active in the windows of length `β` that start at the times `τ`. -/
def LostIn (y : LossProc → ℝ → ℝ) (side : Bool) (τ : MessageTimes) (β : ℝ) : Prop :=
  ∃ k : Fin 3, ∀ x ∈ lossProcs (side, k), ActiveIn (y x) (x.time τ) β

/-- The times `τ'` of a message lie in the windows of length `β` that start at the times `τ`. -/
def InWindow (τ : MessageTimes) (β : ℝ) (τ' : MessageTimes) : Prop :=
  (τ.1 ≤ τ'.1 ∧ τ'.1 ≤ τ.1 + β) ∧ (τ.2.1 ≤ τ'.2.1 ∧ τ'.2.1 ≤ τ.2.1 + β)
    ∧ (τ.2.2 ≤ τ'.2.2 ∧ τ'.2.2 ≤ τ.2.2 + β)

/-- **A message lost to episodes at times in the windows may be lost in the windows**, on the link
from `i` to `j`. -/
theorem lostIn_of_lost {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Shaped f) {i j : H}
    {s : Time} {n : ℕ} (hl : d.lost f i j s n) (hdrop : d.dropped i j n = false)
    {τ : MessageTimes} {β : ℝ} (hτ : InWindow τ β (streamingMsgTimes f d i j s)) :
    LostIn (LossProc.path i j d) true τ β := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hτ
  rcases (streaming_lost_iff_episodeLoss_or_drop hd i j s n).1 hl with h | h
  · rcases h with ho | ⟨hm | hc, hb⟩
    · exact ⟨0, fun x hx => (Finset.mem_singleton.1 hx) ▸
        activeIn_of_backlogM_pos (hd.outage_monotone i j) (hd.outage_right i j) h1 h1' ho⟩
    · refine ⟨1, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact activeIn_of_backlogM_pos (hd.mediumStorm_monotone i) (hd.mediumStorm_right i) h2 h2'
          hm
      · rw [Finset.mem_singleton.1 hx]
        exact activeIn_of_backlogM_pos (hd.stormLoss_monotone i j) (hd.stormLoss_right i j) h2 h2'
          hb
    · refine ⟨2, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact activeIn_of_backlogM_pos hd.channelStorm_monotone hd.channelStorm_right h3 h3' hc
      · rw [Finset.mem_singleton.1 hx]
        exact activeIn_of_backlogM_pos (hd.stormLoss_monotone i j) (hd.stormLoss_right i j) h2 h2'
          hb
  · rw [hdrop] at h
    exact absurd h Bool.false_ne_true

/-- **A message lost to episodes at times in the windows may be lost in the windows**, on the
reverse link, from `j` to `i`. -/
theorem lostIn_reverse_of_lost {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Shaped f)
    {i j : H} {s : Time} {n : ℕ} (hl : d.lost f j i s n) (hdrop : d.dropped j i n = false)
    {τ : MessageTimes} {β : ℝ} (hτ : InWindow τ β (streamingMsgTimes f d j i s)) :
    LostIn (LossProc.path i j d) false τ β := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hτ
  rcases (streaming_lost_iff_episodeLoss_or_drop hd j i s n).1 hl with h | h
  · rcases h with ho | ⟨hm | hc, hb⟩
    · exact ⟨0, fun x hx => (Finset.mem_singleton.1 hx) ▸
        activeIn_of_backlogM_pos (hd.outage_monotone j i) (hd.outage_right j i) h1 h1' ho⟩
    · refine ⟨1, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact activeIn_of_backlogM_pos (hd.mediumStorm_monotone j) (hd.mediumStorm_right j) h2 h2'
          hm
      · rw [Finset.mem_singleton.1 hx]
        exact activeIn_of_backlogM_pos (hd.stormLoss_monotone j i) (hd.stormLoss_right j i) h2 h2'
          hb
    · refine ⟨2, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact activeIn_of_backlogM_pos hd.channelStorm_monotone hd.channelStorm_right h3 h3' hc
      · rw [Finset.mem_singleton.1 hx]
        exact activeIn_of_backlogM_pos (hd.stormLoss_monotone j i) (hd.stormLoss_right j i) h2 h2'
          hb
  · rw [hdrop] at h
    exact absurd h Bool.false_ne_true

/-- **The bound of the probability that a message or its request may be lost to episodes**: the sum
over the causes of the products of the bounds `onceIn` of their processes. -/
def roundOnce (ep : LossProc → TwoPhaseEpisodes) (β : ℝ) : ℝ :=
  ∑ c : Bool × Fin 3, ∏ x ∈ lossProcs c, onceIn (ep x) β

/-- **The bound of the probability that this happens in two rounds**: the sum over the pairs of
causes of the products over their processes, with `twiceIn` for the processes of both causes and
`onceIn` for the others. -/
def roundTwice (E : ℝ → ℝ) (ep : LossProc → TwoPhaseEpisodes) (β s : ℝ) : ℝ :=
  ∑ c : Bool × Fin 3, ∑ c' : Bool × Fin 3, ∏ x ∈ lossProcs c ∪ lossProcs c',
    if x ∈ lossProcs c ∧ x ∈ lossProcs c' then twiceIn E (ep x) β s else onceIn (ep x) β

/-- **The bound of the probability that two rounds `s` apart are lost to episodes** (`roundLoss`),
for windows of length `β` with gaps of at least `gap s` between those of rounds `s` apart; for
`s = 0`, that one round is. -/
def roundLoss (E : ℝ → ℝ) (ep : LossProc → TwoPhaseEpisodes) (β : ℝ) (gap : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then roundOnce ep β else roundTwice E ep β (gap s)

/-- **The windows of two rounds are at least `s` apart**: for every process of a cause of the first
and of a cause of the second round, the start of the second window is at least `s` after the start
of the first. -/
def SpacedRounds (τ τ' : Bool → MessageTimes) (s : ℝ) : Prop :=
  ∀ c c' : Bool × Fin 3, ∀ x ∈ lossProcs c, x ∈ lossProcs c' →
    x.time (τ c.1) + s ≤ x.time (τ' c'.1)

section RoundProbability

variable {m : Told H R} {f : Member m} {i j : H} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {D : Ω → Draw H R}

/-- `roundOnce` is nonnegative. -/
theorem roundOnce_nonneg {ep : LossProc → TwoPhaseEpisodes} (hep : ∀ x, (ep x).Valid) {β : ℝ}
    (hβ : 0 ≤ β) : 0 ≤ roundOnce ep β :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun x _ => onceIn_nonneg (hep x) hβ

/-- The factors of `roundTwice` are nonnegative. -/
theorem roundTwice_factor_nonneg {ep : LossProc → TwoPhaseEpisodes} (hep : ∀ x, (ep x).Valid)
    {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (c c' : Bool × Fin 3) (x : LossProc) :
    0 ≤ if x ∈ lossProcs c ∧ x ∈ lossProcs c' then twiceIn E (ep x) β s
      else onceIn (ep x) β := by
  split_ifs
  · exact twiceIn_nonneg (hep x) hE hβ hs
  · exact onceIn_nonneg (hep x) hβ

/-- `roundLoss` is nonnegative. -/
theorem roundLoss_nonneg {ep : LossProc → TwoPhaseEpisodes} (hep : ∀ x, (ep x).Valid)
    {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {β : ℝ} (hβ : 0 ≤ β) {gap : ℕ → ℝ}
    (hgap : ∀ s, 0 ≤ gap s) (s : ℕ) : 0 ≤ roundLoss E ep β gap s := by
  unfold roundLoss
  split_ifs
  · exact roundOnce_nonneg hep hβ
  · exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ => Finset.prod_nonneg fun x _ =>
      roundTwice_factor_nonneg hep hE hβ (hgap s) c c' x

/-- For windows of length zero, `roundOnce` is the sum of the bounds `lossOnce` of the link and of
its reverse link. -/
theorem roundOnce_zero (ep : LossProc → TwoPhaseEpisodes) :
    roundOnce ep 0 = lossOnce (ep .outF) (ep .medF) (ep .chan) (ep .burstF)
      + lossOnce (ep .outR) (ep .medR) (ep .chan) (ep .burstR) := by
  have h1 : (LossProc.medF : LossProc) ≠ .burstF := nofun
  have h2 : (LossProc.chan : LossProc) ≠ .burstF := nofun
  have h3 : (LossProc.medR : LossProc) ≠ .burstR := nofun
  have h4 : (LossProc.chan : LossProc) ≠ .burstR := nofun
  simp only [roundOnce, onceIn_zero, lossOnce, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_three, lossProcs, Finset.prod_singleton, Finset.prod_pair h1, Finset.prod_pair h2,
    Finset.prod_pair h3, Finset.prod_pair h4]
  ring

/-- **A message or its request may be lost to episodes with probability at most `roundOnce`**, for
fixed windows. -/
theorem measure_round_le (hD : Prior m f P D) (hij : i ≠ j) (sF : TwoPhaseLinkEpisodes m f i j)
    (sR : TwoPhaseLinkEpisodes m f j i) {β : ℝ} (hβ : 0 ≤ β) (τ : Bool → MessageTimes) :
    P {ω | ∃ side, LostIn (LossProc.path i j (D ω)) side (τ side) β}
      ≤ ENNReal.ofReal (roundOnce (LossProc.episodes sF sR) β) := by
  have hep := LossProc.episodes_valid sF sR
  have hcover : {ω | ∃ side, LostIn (LossProc.path i j (D ω)) side (τ side) β}
      ⊆ ⋃ c ∈ (Finset.univ : Finset (Bool × Fin 3)), ⋂ x ∈ lossProcs c,
        (fun ω => LossProc.path i j (D ω) x) ⁻¹' {z | ActiveIn z (x.time (τ c.1)) β} := by
    rintro ω ⟨side, k, hk⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ (side, k)))
      (Set.mem_iInter₂.2 fun x hx => hk x hx)
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [roundOnce, ENNReal.ofReal_sum_of_nonneg fun c _ =>
    Finset.prod_nonneg fun x _ => onceIn_nonneg (hep x) hβ]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [(LossProc.iIndepFun_path hD hij).measure_inter_preimage_eq_mul (lossProcs c)
    (sets := fun x => {z | ActiveIn z (x.time (τ c.1)) β})
      fun x _ => measurableSet_activeIn_fixed _ β,
    ENNReal.ofReal_prod_of_nonneg fun x _ => onceIn_nonneg (hep x) hβ]
  exact Finset.prod_le_prod fun x _ =>
    measure_activeIn_le (hep x) (LossProc.episodeProcess hD sF sR x) _ hβ

/-- **Two rounds may both be lost to episodes with probability at most `roundTwice`**, for fixed
windows at least `s` apart. -/
theorem measure_two_rounds_le (hD : Prior m f P D) (hij : i ≠ j)
    (sF : TwoPhaseLinkEpisodes m f i j) (sR : TwoPhaseLinkEpisodes m f j i) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    {τ τ' : Bool → MessageTimes} (hττ : SpacedRounds τ τ' (β + s)) :
    P {ω | (∃ side, LostIn (LossProc.path i j (D ω)) side (τ side) β)
        ∧ ∃ side, LostIn (LossProc.path i j (D ω)) side (τ' side) β}
      ≤ ENNReal.ofReal (roundTwice E (LossProc.episodes sF sR) β s) := by
  have hep := LossProc.episodes_valid sF sR
  have hnn := roundTwice_factor_nonneg hep hE hβ hs
  set B : Bool × Fin 3 → Bool × Fin 3 → LossProc → Set (ℝ → ℝ) := fun c c' x =>
    {z | (x ∈ lossProcs c → ActiveIn z (x.time (τ c.1)) β)
      ∧ (x ∈ lossProcs c' → ActiveIn z (x.time (τ' c'.1)) β)} with hB
  have hcover : {ω | (∃ side, LostIn (LossProc.path i j (D ω)) side (τ side) β)
        ∧ ∃ side, LostIn (LossProc.path i j (D ω)) side (τ' side) β}
      ⊆ ⋃ c ∈ (Finset.univ : Finset (Bool × Fin 3)),
        ⋃ c' ∈ (Finset.univ : Finset (Bool × Fin 3)), ⋂ x ∈ lossProcs c ∪ lossProcs c',
          (fun ω => LossProc.path i j (D ω) x) ⁻¹' B c c' x := by
    rintro ω ⟨⟨side, k, hk⟩, side', k', hk'⟩
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ (side, k))) (Set.mem_biUnion
      (Finset.mem_coe.2 (Finset.mem_univ (side', k'))) (Set.mem_iInter₂.2 fun x _ => ?_))
    exact ⟨fun h => hk x h, fun h => hk' x h⟩
  have hmeas : ∀ c c' x, MeasurableSet (B c c' x) := fun c c' x =>
    (MeasurableSet.imp (MeasurableSet.const _) (measurableSet_activeIn_fixed _ β)).inter
      (MeasurableSet.imp (MeasurableSet.const _) (measurableSet_activeIn_fixed _ β))
  have hone : ∀ c c', ∀ x ∈ lossProcs c ∪ lossProcs c',
      P ((fun ω => LossProc.path i j (D ω) x) ⁻¹' B c c' x)
        ≤ ENNReal.ofReal (if x ∈ lossProcs c ∧ x ∈ lossProcs c'
          then twiceIn E (LossProc.episodes sF sR x) β s
          else onceIn (LossProc.episodes sF sR x) β) := fun c c' x hx => by
    have hX := LossProc.episodeProcess hD sF sR x
    split_ifs with hcc
    · refine (measure_mono fun ω hω => ?_).trans (measure_two_activeIn_le (hep x) hE hX hβ hs
        ((add_assoc _ _ _).trans_le (hττ c c' x hcc.1 hcc.2)))
      exact ⟨hω.1 hcc.1, hω.2 hcc.2⟩
    · rcases Finset.mem_union.1 hx with h | h
      · refine (measure_mono ?_).trans (measure_activeIn_le (hep x) hX (x.time (τ c.1)) hβ)
        exact fun ω hω => hω.1 h
      · refine (measure_mono ?_).trans (measure_activeIn_le (hep x) hX (x.time (τ' c'.1)) hβ)
        exact fun ω hω => hω.2 h
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [roundTwice, ENNReal.ofReal_sum_of_nonneg fun c _ => Finset.sum_nonneg fun c' _ =>
    Finset.prod_nonneg fun x _ => hnn c c' x]
  refine Finset.sum_le_sum fun c _ => (measure_biUnion_finset_le _ _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun c' _ => Finset.prod_nonneg fun x _ => hnn c c' x]
  refine Finset.sum_le_sum fun c' _ => ?_
  rw [(LossProc.iIndepFun_path hD hij).measure_inter_preimage_eq_mul (lossProcs c ∪ lossProcs c')
    fun x _ => hmeas c c' x, ENNReal.ofReal_prod_of_nonneg fun x _ => hnn c c' x]
  exact Finset.prod_le_prod fun x hx => hone c c' x hx

end RoundProbability

end Rounds

/-! ## Windows that depend on the draw -/

section Schedules

variable {H : Type} {R : ℕ}

/-- The parts of the draw that the windows may depend on: all but the paths of the episodes that
lose messages on the link from `i` to `j` and on its reverse link, and the jitters and drops of
the messages. -/
def scheduleParts (i j : H) : Set (Part H R) :=
  {p | (∀ x, p ≠ LossProc.part i j x) ∧ (∀ a b, p ≠ .pktJitter a b)
    ∧ ∀ a b n, p ≠ .dropped a b n}

/-- The values of the parts of the draw that the windows may depend on. -/
def scheduleOf (i j : H) (d : Draw H R) : (p : scheduleParts (R := R) i j) → p.1.Val :=
  fun p => d.part (GenerativeWorld.refOrientation H) p.1

/-- The parts that the windows may depend on do not depend on the jitters and drops of the
messages. -/
theorem scheduleOf_maskDraw (i j : H) (c : H × H → ℕ) (d : Draw H R) :
    scheduleOf i j (maskDraw c d) = scheduleOf i j d := by
  funext ⟨p, hp⟩
  cases p
  case pktJitter a b => exact absurd rfl (hp.2.1 a b)
  case dropped a b n => exact absurd rfl (hp.2.2 a b n)
  all_goals rfl

/-- The paths of the episodes do not depend on the jitters and drops of the messages. -/
theorem LossProc.path_maskDraw (i j : H) (c : H × H → ℕ) (d : Draw H R) :
    LossProc.path i j (maskDraw c d) = LossProc.path i j d := by
  funext x
  cases x <;> rfl

/-- The parts that the windows may depend on are measurable functions of the draw. -/
theorem measurable_scheduleOf (i j : H) : Measurable (scheduleOf (R := R) i j) :=
  measurable_pi_iff.mpr fun p => measurable_part _ p.1

/-- The paths of the episodes are measurable functions of the draw. -/
theorem LossProc.measurable_path (i j : H) : Measurable (LossProc.path (R := R) i j) := by
  refine measurable_pi_iff.mpr fun x => ?_
  have hp := measurable_part (R := R) (GenerativeWorld.refOrientation H) (LossProc.part i j x)
  cases x <;> exact hp

variable {m : Told H R} {f : Member m} {i j : H} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {D : Ω → Draw H R}

/-- The parts that the windows may depend on are independent of the paths of the episodes. -/
theorem indepFun_scheduleOf_path (hD : Prior m f P D) (i j : H) :
    IndepFun (fun ω => scheduleOf i j (D ω)) (fun ω => LossProc.path i j (D ω)) P := by
  set T : Set (Part H R) := Set.range (LossProc.part i j) with hT
  have hdisj : Disjoint (scheduleParts (R := R) i j) T := Set.disjoint_left.mpr fun p hp hpT => by
    obtain ⟨x, rfl⟩ := hpT
    exact hp.1 x rfl
  exact indepFun_parts_of_disjoint hD (GenerativeWorld.refOrientation H) hdisj
    (φ₁ := fun z => z) (φ₂ := fun z x => LossProc.toPath i j x (z ⟨LossProc.part i j x, x, rfl⟩))
    measurable_id (measurable_pi_iff.mpr fun x => by
      have hp : Measurable fun z : (p : T) → p.1.Val => z ⟨LossProc.part i j x, x, rfl⟩ :=
        measurable_pi_apply _
      cases x <;> exact hp) |>.congr (ae_of_all _ fun _ => rfl) (ae_of_all _ fun ω => by
        funext x
        cases x <;> rfl)

/-- **A round may be lost to episodes** (`roundIn`): a message or its request may be lost in the
windows of length `β` that start at the times `τ`, which may depend on `scheduleOf`. -/
def roundIn (i j : H) (τ : ((p : scheduleParts (R := R) i j) → p.1.Val) → Bool → MessageTimes)
    (β : ℝ) : Set (Draw H R) :=
  {d | ∃ side, LostIn (LossProc.path i j d) side (τ (scheduleOf i j d) side) β}

/-- That a message may be lost in windows is measurable in the windows and the paths. -/
theorem measurableSet_lostIn (β : ℝ) (side : Bool) :
    MeasurableSet {q : MessageTimes × (LossProc → ℝ → ℝ) | LostIn q.2 side q.1 β} := by
  have hset : {q : MessageTimes × (LossProc → ℝ → ℝ) | LostIn q.2 side q.1 β}
      = ⋃ k : Fin 3, ⋂ x ∈ lossProcs (side, k), {q | ActiveIn (q.2 x) (x.time q.1) β} := by
    ext q
    simp only [LostIn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  rw [hset]
  refine MeasurableSet.iUnion fun k => Finset.measurableSet_biInter _ fun x _ => ?_
  refine measurableSet_activeIn ((measurable_pi_apply x).comp measurable_snd) ?_ β
  cases x <;> simp only [LossProc.time] <;> fun_prop

/-- That a round may be lost is measurable in the windows and the paths. -/
theorem measurableSet_round (β : ℝ) :
    MeasurableSet {q : (Bool → MessageTimes) × (LossProc → ℝ → ℝ) |
      ∃ side, LostIn q.2 side (q.1 side) β} := by
  have hset : {q : (Bool → MessageTimes) × (LossProc → ℝ → ℝ) |
      ∃ side, LostIn q.2 side (q.1 side) β}
      = ⋃ side : Bool, {q | LostIn q.2 side (q.1 side) β} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hset]
  refine MeasurableSet.iUnion fun side => ?_
  have hm : Measurable fun q : (Bool → MessageTimes) × (LossProc → ℝ → ℝ) => (q.1 side, q.2) :=
    ((measurable_pi_apply side).comp measurable_fst).prodMk measurable_snd
  exact hm (measurableSet_lostIn β side)

/-- The distance of the windows of two rounds is a measurable condition. -/
theorem measurableSet_spacedRounds (s : ℝ) :
    MeasurableSet {q : (Bool → MessageTimes) × (Bool → MessageTimes) |
      SpacedRounds q.1 q.2 s} := by
  have hset : {q : (Bool → MessageTimes) × (Bool → MessageTimes) | SpacedRounds q.1 q.2 s}
      = ⋂ c : Bool × Fin 3, ⋂ c' : Bool × Fin 3, ⋂ x ∈ lossProcs c, ⋂ (_ : x ∈ lossProcs c'),
        {q | x.time (q.1 c.1) + s ≤ x.time (q.2 c'.1)} := by
    ext q
    simp only [SpacedRounds, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => Finset.measurableSet_biInter _
    fun x _ => MeasurableSet.iInter fun _ => ?_
  refine measurableSet_le ?_ ?_ <;> cases x <;> simp only [LossProc.time] <;> fun_prop

/-- That a round may be lost does not depend on the jitters and drops of the messages. -/
theorem maskInvariant_roundIn
    {τ : ((p : scheduleParts (R := R) i j) → p.1.Val) → Bool → MessageTimes} (hτ : Measurable τ)
    (β : ℝ) : MaskInvariant (roundIn i j τ β) := by
  refine ⟨((hτ.comp (measurable_scheduleOf i j)).prodMk (LossProc.measurable_path i j))
    (measurableSet_round β), fun c d => ?_⟩
  simp only [roundIn, Set.mem_ofPred_eq, scheduleOf_maskDraw, LossProc.path_maskDraw]

/-- **A round may be lost with probability at most `roundOnce`.** -/
theorem measure_roundIn_le [Countable H] (hD : Prior m f P D) (hij : i ≠ j)
    (sF : TwoPhaseLinkEpisodes m f i j) (sR : TwoPhaseLinkEpisodes m f j i) {β : ℝ} (hβ : 0 ≤ β)
    {τ : ((p : scheduleParts (R := R) i j) → p.1.Val) → Bool → MessageTimes}
    (hτ : Measurable τ) :
    P {ω | D ω ∈ roundIn i j τ β} ≤ ENNReal.ofReal (roundOnce (LossProc.episodes sF sR) β) := by
  have _ := hD.prob
  have hsch : AEMeasurable (fun ω => τ (scheduleOf i j (D ω))) P :=
    (hτ.comp (measurable_scheduleOf i j)).comp_aemeasurable hD.aemeasurable
  exact measure_mem_le_of_indepFun hsch (LossProc.aemeasurable_path hD i j)
    ((indepFun_scheduleOf_path hD i j).comp hτ measurable_id) (measurableSet_round β)
    fun t => measure_round_le hD hij sF sR hβ t

/-- **Two rounds may both be lost with probability at most `roundTwice`**, when their windows are
at least `s` apart. -/
theorem measure_two_roundIn_le [Countable H] (hD : Prior m f P D) (hij : i ≠ j)
    (sF : TwoPhaseLinkEpisodes m f i j) (sR : TwoPhaseLinkEpisodes m f j i) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    {τ τ' : ((p : scheduleParts (R := R) i j) → p.1.Val) → Bool → MessageTimes}
    (hτ : Measurable τ) (hτ' : Measurable τ') :
    P {ω | SpacedRounds (τ (scheduleOf i j (D ω))) (τ' (scheduleOf i j (D ω))) (β + s)
        ∧ D ω ∈ roundIn i j τ β ∧ D ω ∈ roundIn i j τ' β}
      ≤ ENNReal.ofReal (roundTwice E (LossProc.episodes sF sR) β s) := by
  have _ := hD.prob
  have hsch : AEMeasurable (fun ω => (τ (scheduleOf i j (D ω)), τ' (scheduleOf i j (D ω)))) P :=
    ((hτ.prodMk hτ').comp (measurable_scheduleOf i j)).comp_aemeasurable hD.aemeasurable
  set S : Set (((Bool → MessageTimes) × (Bool → MessageTimes)) × (LossProc → ℝ → ℝ)) :=
    {q | SpacedRounds q.1.1 q.1.2 (β + s) ∧ (∃ side, LostIn q.2 side (q.1.1 side) β)
      ∧ ∃ side, LostIn q.2 side (q.1.2 side) β} with hSdef
  have hS : MeasurableSet S := by
    have h₁ : MeasurableSet {q : ((Bool → MessageTimes) × (Bool → MessageTimes))
        × (LossProc → ℝ → ℝ) | SpacedRounds q.1.1 q.1.2 (β + s)} :=
      measurable_fst (measurableSet_spacedRounds (β + s))
    have h₂ : MeasurableSet {q : ((Bool → MessageTimes) × (Bool → MessageTimes))
        × (LossProc → ℝ → ℝ) | ∃ side, LostIn q.2 side (q.1.1 side) β} :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (measurableSet_round β)
    have h₃ : MeasurableSet {q : ((Bool → MessageTimes) × (Bool → MessageTimes))
        × (LossProc → ℝ → ℝ) | ∃ side, LostIn q.2 side (q.1.2 side) β} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) (measurableSet_round β)
    exact h₁.inter (h₂.inter h₃)
  refine measure_mem_le_of_indepFun hsch (LossProc.aemeasurable_path hD i j)
    ((indepFun_scheduleOf_path hD i j).comp (hτ.prodMk hτ') measurable_id) hS fun t => ?_
  by_cases ht : SpacedRounds t.1 t.2 (β + s)
  · refine (measure_mono ?_).trans (measure_two_rounds_le hD hij sF sR hE hβ hs ht)
    exact fun ω hω => hω.2
  · have hempty : {ω | (t, LossProc.path i j (D ω)) ∈ S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => ht hω.1
    rw [hempty, measure_empty]
    exact zero_le

end Schedules

/-! ## A block that a run sends and requests again -/

section Rounds

variable {H : Type} {R : ℕ} {T : Type} [LinearOrder T] {q : T → Draw H R → H × H → ℕ}
  {m : Told H R} {f : Member m} {i j : H} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {D : Ω → Draw H R}

/-- **A block is missed in spite of the code and of the rounds of requests**
(`chosen_rounds_miss_le`). A run chooses messages `x a` (`ChosenMessage`), in any order. Attempt
`l < K` at the block consists of the messages of `M l`, a request and the retransmission that
answers it, say; it fails when one of them is dropped, or when the round may be lost to episodes
in the windows of length `β` that start at the times `τ l` (`roundIn`), which may depend on the
other parts of the draw (`scheduleOf`). The other symbols of the code block are the messages of `O`,
with windows `τO`. Outside an event `irregular`, the windows of rounds `s` apart are at least
`gap s` apart, and the block is missed only when all attempts fail and at least `r` messages of `O`
do. The drops of the messages of an attempt have probabilities that sum to at most `p`, and those
of the messages of `O` at most `p`. Then the block is missed with probability at most that of
`irregular` plus `attemptsBound K |O| r p (roundLoss E ep β gap)`, where `ep` are the episodes of
the link and of its reverse link and `E x` is an upper bound of `e^(-x)`. -/
theorem chosen_rounds_miss_le [Finite H] [DecidableEq H] [Countable T]
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t)) (hij : i ≠ j)
    (sF : TwoPhaseLinkEpisodes m f i j) (sR : TwoPhaseLinkEpisodes m f j i) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {K r : ℕ} {M : ℕ → Finset κ} {O : Finset κ}
    (hM : ∀ l < K, ∀ l' < K, l ≠ l' → Disjoint (M l) (M l')) (hO : ∀ l < K, Disjoint (M l) O)
    {β : ℝ} (hβ : 0 ≤ β)
    {τ : ℕ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Bool → MessageTimes}
    (hτ : ∀ l, Measurable (τ l))
    {τO : κ → ((p : scheduleParts (R := R) i j) → p.1.Val) → Bool → MessageTimes}
    (hτO : ∀ a, Measurable (τO a)) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) {p : ℝ} (hp0 : 0 ≤ p)
    (hpM : ∀ l < K, ∑ a ∈ M l, f.lossProbability (x a).link.1 (x a).link.2 ≤ p)
    (hpO : ∀ a ∈ O, f.lossProbability (x a).link.1 (x a).link.2 ≤ p) {missed irregular : Set Ω}
    (hspaced : ∀ ω ∉ irregular, ∀ a s, 1 ≤ s → a + s < K →
      SpacedRounds (τ a (scheduleOf i j (D ω))) (τ (a + s) (scheduleOf i j (D ω))) (β + gap s))
    (hall : ∀ ω ∈ missed, ω ∉ irregular → ∀ l < K, D ω ∈ roundIn i j (τ l) β
      ∨ ∃ a ∈ M l, D ω ∈ (x a).sentIn Set.univ {z | z.2 = true})
    (hcode : ∀ ω ∈ missed, ω ∉ irregular → ∃ S ⊆ O, S.card = r ∧ ∀ a ∈ S,
      D ω ∈ roundIn i j (τO a) β ∨ D ω ∈ (x a).sentIn Set.univ {z | z.2 = true}) :
    P missed ≤ P irregular + ENNReal.ofReal
      (attemptsBound K O.card r p (roundLoss E (LossProc.episodes sF sR) β gap)) := by
  set ep := LossProc.episodes sF sR
  have hep := LossProc.episodes_valid sF sR
  -- the drops of one message
  set A : Set (ℝ × Bool) := {z | z.2 = true} with hAdef
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton true)
  have hlaw : ∀ ℓ : H × H, drawLaw f ℓ A = ENNReal.ofReal (f.lossProbability ℓ.1 ℓ.2) := fun ℓ =>
    drawLaw_dropped f ℓ
  have hloss0 : ∀ ℓ : H × H, 0 ≤ f.lossProbability ℓ.1 ℓ.2 := fun ℓ => f.lossProbability_nonneg _ _
  -- the failures at their times: possible losses, with regular spacing
  set Reg : Set (Draw H R) := {d | ∀ a s, 1 ≤ s → a + s < K →
    SpacedRounds (τ a (scheduleOf i j d)) (τ (a + s) (scheduleOf i j d)) (β + gap s)} with hReg
  have hRegInv : MaskInvariant Reg := by
    refine ⟨?_, fun c d => by simp only [hReg, Set.mem_ofPred_eq, scheduleOf_maskDraw]⟩
    have hset : Reg = ⋂ a : ℕ, ⋂ s : ℕ, ⋂ (_ : 1 ≤ s), ⋂ (_ : a + s < K),
        {d | SpacedRounds (τ a (scheduleOf i j d)) (τ (a + s) (scheduleOf i j d))
          (β + gap s)} := by
      ext d
      simp only [hReg, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (((hτ a).comp (measurable_scheduleOf i j)).prodMk
        ((hτ (a + s)).comp (measurable_scheduleOf i j))) (measurableSet_spacedRounds _)
  have hinter : ∀ {B : Set (Draw H R)}, MaskInvariant B → MaskInvariant (B ∩ Reg) := fun hB =>
    ⟨hB.1.inter hRegInv.1, fun c d => and_congr (hB.2 c d) (hRegInv.2 c d)⟩
  have hpair : ∀ a s, a + s < K →
      P {ω | D ω ∈ roundIn i j (τ a) β ∩ Reg ∩ (roundIn i j (τ (a + s)) β ∩ Reg)}
        ≤ ENNReal.ofReal (roundLoss E ep β gap s) := fun a s has => by
    unfold roundLoss
    split_ifs with hs
    · refine (measure_mono ?_).trans (measure_roundIn_le hD hij sF sR hβ (hτ a))
      exact fun ω hω => hω.1.1
    · refine (measure_mono ?_).trans (measure_two_roundIn_le hD hij sF sR hE hβ (hgap s)
        (hτ a) (hτ (a + s)))
      exact fun ω hω => ⟨hω.1.2 a s (Nat.one_le_iff_ne_zero.2 hs) has, hω.1.1, hω.2.1⟩
  have hmain := chosen_attempts_fail_le hD hq hqm hmono x hdis hA
    (pm := fun a => ENNReal.ofReal (f.lossProbability (x a).link.1 (x a).link.2))
    (fun a => (hlaw (x a).link).le) (K := K) (r := r) (M := M) (O := O) hM hO
    (TA := fun l => roundIn i j (τ l) β ∩ Reg) (TO := fun a => roundIn i j (τO a) β)
    (fun l => hinter (maskInvariant_roundIn (hτ l) β)) (fun a => maskInvariant_roundIn (hτO a) β)
    hp0 (fun l hl => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hloss0 (x a).link]
      exact ENNReal.ofReal_le_ofReal (hpM l hl))
    (fun a ha => ENNReal.ofReal_le_ofReal (hpO a ha))
    (d := roundLoss E ep β gap) (roundLoss_nonneg hep hE hβ hgap) hpair
    (fun a _ => by
      have h := measure_roundIn_le hD hij sF sR hβ (hτO a)
      simpa only [roundLoss, ↓reduceIte] using h)
  refine (measure_mono (fun ω hω => ?_)).trans ((measure_union_le irregular
    {ω | (∀ l < K, D ω ∈ roundIn i j (τ l) β ∩ Reg ∨ ∃ a ∈ M l, D ω ∈ (x a).sentIn Set.univ A)
      ∧ ∃ S ⊆ O, S.card = r ∧ ∀ a ∈ S, D ω ∈ roundIn i j (τO a) β
        ∨ D ω ∈ (x a).sentIn Set.univ A}).trans (add_le_add le_rfl hmain))
  by_cases hirr : ω ∈ irregular
  · exact Or.inl hirr
  · exact Or.inr ⟨fun l hl => (hall ω hω hirr l hl).imp_left fun h => ⟨h, hspaced ω hirr⟩,
      hcode ω hω hirr⟩

end Rounds

/-! ## Windows at the times of the devices and of the clocks -/

section OnSchedule

variable {H : Type} {R : ℕ}

/-- **A quantity that does not depend on what loses messages** (`OnSchedule`): a measurable function
of the parts `scheduleOf i j` of the draw, for the draws whose splits of a round trip sum to one. -/
def OnSchedule (i j : H) {α : Type*} [MeasurableSpace α] (W : Draw H R → α) : Prop :=
  ∃ φ : ((p : scheduleParts (R := R) i j) → p.1.Val) → α, Measurable φ
    ∧ ∀ d : Draw H R, (∀ a b, d.split a b + d.split b a = 1) → W d = φ (scheduleOf i j d)

/-- The zero value of a part of the draw. -/
def zeroPart : (p : Part H R) → p.Val
  | .split _ => (0 : ℝ)
  | .offset _ => (0 : ℝ)
  | .logRate _ => (0 : ℝ)
  | .wander _ _ => fun _ => 0
  | .deviceLogRate _ => (0 : ℝ)
  | .deviceWander _ _ => fun _ => 0
  | .reportError _ => fun _ => 0
  | .deviceJitter _ => fun _ => 0
  | .jitterCount _ _ => fun _ => 0
  | .jitterLevel _ _ => fun _ => 0
  | .linkPaused _ _ => fun _ => 0
  | .outage _ _ => fun _ => 0
  | .dropped _ _ _ => false
  | .hostPaused _ => fun _ => 0
  | .reportQuant _ => fun _ => 0
  | .reportOutlier _ => fun _ => 0
  | .txJitterCount _ => fun _ => 0
  | .txJitterLevel _ => fun _ => 0
  | .rxJitterCount _ => fun _ => 0
  | .rxJitterLevel _ => fun _ => 0
  | .pktJitter _ _ => fun _ => 0
  | .mediumStorm _ => fun _ => 0
  | .stormLoss _ _ => fun _ => 0
  | .channelStorm => fun _ => 0

variable [DecidableEq H]

/-- The draw without the episodes that lose messages on the link from `i` to `j` and on its reverse
link, and without the jitters and drops of the messages. -/
def quietDraw (i j : H) (d : Draw H R) : Draw H R :=
  { d with
    outage := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then fun _ => 0 else d.outage a b
    stormLoss := fun a b =>
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then fun _ => 0 else d.stormLoss a b
    mediumStorm := fun h => if h = i ∨ h = j then fun _ => 0 else d.mediumStorm h
    channelStorm := fun _ => 0
    pktJitter := fun _ _ _ => 0
    dropped := fun _ _ _ => false }

/-- The draw with the parts `z` that the windows may depend on, and zero in the others. -/
def scheduleDraw (i j : H) (z : (p : scheduleParts (R := R) i j) → p.1.Val) : Draw H R := by
  classical
  exact Draw.ofParts fun p => if hp : p ∈ scheduleParts i j then z ⟨p, hp⟩ else zeroPart p

/-- The draw with given parts is a measurable function of them. -/
theorem measurable_scheduleDraw (i j : H) : Measurable (scheduleDraw (R := R) i j) := by
  classical
  refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
  by_cases hp : p ∈ scheduleParts i j
  · simp only [hp, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [hp, ↓reduceDIte]
    exact measurable_const

/-- The draw with the parts of `d` that the windows may depend on is the draw without what loses
messages. -/
theorem scheduleDraw_scheduleOf (i j : H) {d : Draw H R}
    (hd : ∀ a b, d.split a b + d.split b a = 1) :
    scheduleDraw i j (scheduleOf i j d) = quietDraw i j d := by
  classical
  have hpart : (fun p => if hp : p ∈ scheduleParts (R := R) i j
      then scheduleOf i j d ⟨p, hp⟩ else zeroPart p)
      = (quietDraw i j d).part (GenerativeWorld.refOrientation H) := by
    funext p
    have hin : ∀ p : Part H R, (∀ x, p ≠ LossProc.part i j x) → (∀ a b, p ≠ .pktJitter a b) →
        (∀ a b n, p ≠ .dropped a b n) → (quietDraw i j d).part (GenerativeWorld.refOrientation H) p
          = d.part (GenerativeWorld.refOrientation H) p →
        (if hp : p ∈ scheduleParts (R := R) i j then scheduleOf i j d ⟨p, hp⟩ else zeroPart p)
          = (quietDraw i j d).part (GenerativeWorld.refOrientation H) p :=
      fun p h1 h2 h3 h4 =>
        (dite_eq_left (show p ∈ scheduleParts i j from ⟨h1, h2, h3⟩)).trans h4.symm
    have hout : ∀ p : Part H R, p ∉ scheduleParts i j →
        zeroPart p = (quietDraw i j d).part (GenerativeWorld.refOrientation H) p →
        (if hp : p ∈ scheduleParts (R := R) i j then scheduleOf i j d ⟨p, hp⟩ else zeroPart p)
          = (quietDraw i j d).part (GenerativeWorld.refOrientation H) p :=
      fun p h1 h2 => (dite_eq_right h1).trans h2
    cases p with
    | outage a b =>
      by_cases h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · refine hout _ (fun hp => ?_) ?_
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp.1 .outF rfl
          · exact hp.1 .outR rfl
        · simp only [Draw.part, quietDraw, h, ↓reduceIte, zeroPart]
      · refine hin _ (fun x hx => h ?_) (fun _ _ => nofun) (fun _ _ _ => nofun) ?_
        · cases x <;> simp only [LossProc.part, reduceCtorEq, Part.outage.injEq] at hx
          · exact Or.inl hx
          · exact Or.inr hx
        · simp only [Draw.part, quietDraw, h, ↓reduceIte]
    | stormLoss a b =>
      by_cases h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · refine hout _ (fun hp => ?_) ?_
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp.1 .burstF rfl
          · exact hp.1 .burstR rfl
        · simp only [Draw.part, quietDraw, h, ↓reduceIte, zeroPart]
      · refine hin _ (fun x hx => h ?_) (fun _ _ => nofun) (fun _ _ _ => nofun) ?_
        · cases x <;> simp only [LossProc.part, reduceCtorEq, Part.stormLoss.injEq] at hx
          · exact Or.inl hx
          · exact Or.inr hx
        · simp only [Draw.part, quietDraw, h, ↓reduceIte]
    | mediumStorm a =>
      by_cases h : a = i ∨ a = j
      · refine hout _ (fun hp => ?_) ?_
        · rcases h with rfl | rfl
          · exact hp.1 .medF rfl
          · exact hp.1 .medR rfl
        · simp only [Draw.part, quietDraw, h, ↓reduceIte, zeroPart]
      · refine hin _ (fun x hx => h ?_) (fun _ _ => nofun) (fun _ _ _ => nofun) ?_
        · cases x <;> simp only [LossProc.part, reduceCtorEq, Part.mediumStorm.injEq] at hx
          · exact Or.inl hx
          · exact Or.inr hx
        · simp only [Draw.part, quietDraw, h, ↓reduceIte]
    | channelStorm => exact hout _ (fun hp => hp.1 .chan rfl) rfl
    | pktJitter a b => exact hout _ (fun hp => hp.2.1 a b rfl) rfl
    | dropped a b n => exact hout _ (fun hp => hp.2.2 a b n rfl) rfl
    | _ =>
      refine hin _ (fun x => ?_) (fun _ _ => ?_) (fun _ _ _ => ?_) rfl
      · cases x <;> exact nofun
      · exact nofun
      · exact nofun
  unfold scheduleDraw
  rw [hpart]
  exact Draw.ofParts_eq _ hd

/-- A measurable quantity of the draw that is the same without what loses messages does not depend
on it. -/
theorem OnSchedule.of_quietDraw {i j : H} {α : Type*} [MeasurableSpace α] {W : Draw H R → α}
    (hW : Measurable W) (h : ∀ d, W (quietDraw i j d) = W d) : OnSchedule i j W :=
  ⟨fun z => W (scheduleDraw i j z), hW.comp (measurable_scheduleDraw i j), fun d hd => by
    dsimp only
    rw [scheduleDraw_scheduleOf i j hd, h]⟩

variable {m : Told H R} (f : Member m) (i j : H)

/-- The capture of a frame does not depend on what loses messages. -/
theorem onSchedule_captureAtM (n : ℕ) : OnSchedule i j fun d : Draw H R => d.captureAtM f n :=
  .of_quietDraw (measurable_captureAtM f n) fun _ => rfl

/-- The handover of a block does not depend on what loses messages. -/
theorem onSchedule_handedAtM (b : ℕ) : OnSchedule i j fun d : Draw H R => d.handedAtM f b :=
  .of_quietDraw (measurable_handedAtM f b) fun _ => rfl

variable {i j}

omit [DecidableEq H] in
/-- A function of a quantity that does not depend on what loses messages does not either. -/
theorem OnSchedule.map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {W : Draw H R → α}
    (hW : OnSchedule i j W) {g : α → β} (hg : Measurable g) : OnSchedule i j fun d => g (W d) := by
  obtain ⟨φ, hφ, hφe⟩ := hW
  exact ⟨fun z => g (φ z), hg.comp hφ, fun d hd => congrArg g (hφe d hd)⟩

omit [DecidableEq H] in
/-- A shifted time does not depend on what loses messages if the time does not. -/
theorem OnSchedule.add_const {t : Draw H R → Time} (ht : OnSchedule i j t) (a : ℝ) :
    OnSchedule i j fun d => t d + a :=
  ht.map (measurable_id.add_const a)

omit [DecidableEq H] in
/-- The running maximum of times that do not depend on what loses messages does not either. -/
theorem OnSchedule.fifoMax {g : ℕ → Draw H R → Time} (hg : ∀ k, OnSchedule i j (g k)) (k : ℕ) :
    OnSchedule i j fun d => StreamingWorld.fifoMax (fun k' => g k' d) k := by
  choose φ hφ hφe using hg
  refine ⟨fun z => StreamingWorld.fifoMax (fun k' => φ k' z) k,
    Finset.measurable_range_sup'' fun k' _ => hφ k', fun d hd => ?_⟩
  simp only [hφe _ d hd]

/-- A quantity of the draw and of a quantity that does not depend on what loses messages does not
depend on it, when it is the same without what loses messages. -/
theorem OnSchedule.comp_draw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {t : Draw H R → α} (ht : OnSchedule i j t) {G : Draw H R → α → β}
    (hG : Measurable fun x : Draw H R × α => G x.1 x.2)
    (hq : ∀ d a, G (quietDraw i j d) a = G d a) : OnSchedule i j fun d => G d (t d) := by
  obtain ⟨φ, hφ, hφe⟩ := ht
  refine ⟨fun z => G (scheduleDraw i j z) (φ z),
    hG.comp ((measurable_scheduleDraw i j).prodMk hφ), fun d hd => ?_⟩
  dsimp only
  rw [scheduleDraw_scheduleOf i j hd, hq, ← hφe d hd]

/-- The reading of a clock does not depend on what loses messages if the time does not. -/
theorem OnSchedule.readingAtM {t : Draw H R → Time} (ht : OnSchedule i j t) (h : H) :
    OnSchedule i j fun d => Draw.readingAtM f d h (t d) :=
  ht.comp_draw (G := fun d s => Draw.readingAtM f d h s)
    (measurable_readingAtM_comp f h measurable_fst measurable_snd) fun _ _ => rfl

/-- The true time at which a clock reads a value does not depend on what loses messages if the value
does not. -/
theorem OnSchedule.timeOfM {c : Draw H R → ℝ} (hc : OnSchedule i j c) (h : H) :
    OnSchedule i j fun d => Draw.timeOfM f d h (c d) :=
  hc.comp_draw (G := fun d s => Draw.timeOfM f d h s)
    (measurable_invMonoM (fun q => (measurable_clockAdvanceM f h q).comp measurable_fst)
      (measurable_snd.sub ((measurable_pi_apply h).comp
        (measurable_draw_offset.comp measurable_fst)))) fun _ _ => rfl

/-- The times of a message do not depend on what loses messages if its sending does not. -/
theorem OnSchedule.streamingMsgTimesM {t : Draw H R → Time} (ht : OnSchedule i j t) (a b : H) :
    OnSchedule i j fun d => Adaptive.streamingMsgTimesM f d a b (t d) := by
  refine ht.comp_draw (G := fun d s => Adaptive.streamingMsgTimesM f d a b s) ?_ fun _ _ => rfl
  have hp : Measurable fun x : Draw H R × Time => x.1.hostPaused a :=
    (measurable_pi_apply a).comp (measurable_draw_hostPaused.comp measurable_fst)
  have hl : Measurable fun x : Draw H R × Time => x.1.linkPaused a b :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (measurable_draw_linkPaused.comp measurable_fst))
  have hs : Measurable fun x : Draw H R × Time => x.1.split a m.sender :=
    (measurable_pi_apply m.sender).comp ((measurable_pi_apply a).comp
      (measurable_draw_split.comp measurable_fst))
  exact (measurable_releasedM_comp hp hl measurable_snd).prodMk
    ((measurable_leavesM_comp hp measurable_snd).prodMk
      ((measurable_leavesM_comp hp measurable_snd).add (hs.mul_const _)))

end OnSchedule

end Unisono.Solutions.Adaptive

end
