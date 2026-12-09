/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.IdleSlots
public import Unisono.Solutions.Adaptive.MessageDelays

/-!
# Idle slots of the link of a message

A message from host `a` to host `b` is lost or delayed at `a` and on the link by five processes of
episodes: the outages of the link, the storms on the medium of `a` and on the shared channel, the
pauses of `a` and the pauses of the link. In the generative model these are independent, and each
is stable when the lengths of its episodes have a sub-exponential law with a rate below the limit
of Cramér. The bound of `lintegral_prod_idleSlot_le` then holds for them
(`lintegral_prod_laneIdle_le`): in slots of one length from any time on, the number of slots in
which all five are idle is large with a probability that tends to one exponentially fast.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-- **The processes of episodes at the sending host and on the link of a message**
(`LaneQueue`). -/
inductive LaneQueue
  | out
  | med
  | chan
  | host
  | link
  deriving DecidableEq, Fintype

namespace LaneQueue

instance : Nonempty LaneQueue := ⟨out⟩

variable {H : Type} {R : ℕ}

/-- The part of the draw that holds the path of a process, for messages from `a` to `b`. -/
def part (a b : H) : LaneQueue → Part H R
  | out => .outage a b
  | med => .mediumStorm a
  | chan => .channelStorm
  | host => .hostPaused a
  | link => .linkPaused a b

theorem part_injective (a b : H) : Function.Injective (part (R := R) a b) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- The path of a process in a draw. -/
def path (a b : H) (d : Draw H R) : LaneQueue → Time → ℝ
  | out => d.outage a b
  | med => d.mediumStorm a
  | chan => d.channelStorm
  | host => d.hostPaused a
  | link => d.linkPaused a b

variable {m : Told H R}

/-- The rate of the episodes of a process. -/
def rate (f : Member m) (a b : H) : LaneQueue → ℝ
  | out => f.outageRate a b
  | med => f.stormRate a
  | chan => f.channelStormRate
  | host => f.hostPauseRate a
  | link => f.linkPauseRate a b

/-- The law of the lengths of the episodes of a process. -/
def law (f : Member m) (a b : H) : LaneQueue → Measure ℝ
  | out => f.outageLength a b
  | med => f.stormLaw a
  | chan => f.channelStormLaw
  | host => f.hostPauseLength a
  | link => f.linkPauseLength a b

end LaneQueue

section Prior

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The paths of the processes are processes of episodes. -/
theorem laneQueue_episodeProcess (hD : Prior m f P D) (a b : H) (x : LaneQueue) :
    EpisodeProcess (LaneQueue.rate f a b x) (LaneQueue.law f a b x)
      (fun ω => LaneQueue.path a b (D ω) x) P := by
  cases x
  exacts [streaming_outage_episode hD a b, streaming_mediumStorm_episode hD a,
    streaming_channelStorm_episode hD, streaming_hostPaused_episode hD a,
    streaming_linkPaused_episode hD a b]

/-- The paths of the processes are measurable. -/
theorem laneQueue_aemeasurable (hD : Prior m f P D) (a b : H) (x : LaneQueue) :
    AEMeasurable (fun ω => LaneQueue.path a b (D ω) x) P := by
  cases x
  exacts [aemeasurable_part hD (GenerativeWorld.refOrientation H) (.outage a b),
    aemeasurable_part hD (GenerativeWorld.refOrientation H) (.mediumStorm a),
    aemeasurable_part hD (GenerativeWorld.refOrientation H) .channelStorm,
    aemeasurable_part hD (GenerativeWorld.refOrientation H) (.hostPaused a),
    aemeasurable_part hD (GenerativeWorld.refOrientation H) (.linkPaused a b)]

/-- **The paths of the processes are independent.** -/
theorem laneQueue_iIndepFun (hD : Prior m f P D) (a b : H) :
    iIndepFun (fun (x : LaneQueue) ω => LaneQueue.path a b (D ω) x) P := by
  have h := (hD.independent (GenerativeWorld.refOrientation H)).precomp
    (LaneQueue.part_injective (R := R) a b)
  have hg : ∀ x : LaneQueue, ∃ g : (LaneQueue.part (R := R) a b x).Val → Time → ℝ,
      Measurable g ∧ ∀ d : Draw H R,
        g (d.part (GenerativeWorld.refOrientation H) (LaneQueue.part a b x))
          = LaneQueue.path a b d x := fun x => by
    cases x <;> exact ⟨id, measurable_id, fun _ => rfl⟩
  choose g hgm hge using hg
  have h2 := h.comp g hgm
  refine h2.congr fun x => ae_of_all _ fun ω => ?_
  exact hge x (D ω)

/-- **Few slots in which the link of a message is idle are unlikely**
(`lintegral_prod_laneIdle_le`). -/
theorem lintegral_prod_laneIdle_le (hD : Prior m f P D) {θ M : ℝ} (hsub : MemberSubExp f θ M)
    (hst : MemberStable f θ M) (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M)
    (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ) (hsubC : SubExpLaw f.channelStormLaw θ M)
    (hstC : f.channelStormRate * (M - 1) ≤ θ) (a b : H) :
    ∃ Wd : ℝ, 1 ≤ Wd ∧ ∀ Wu : ℝ, 0 ≤ Wu → ∀ t₀ q : ℝ, 0 ≤ q → q < 1 → ∀ N : ℕ,
      ∫⁻ ω, ∏ j ∈ Finset.range N,
          (open Classical in
            if IdleSlot (LaneQueue.path a b (D ω)) t₀ Wd Wu j then ENNReal.ofReal q else 1) ∂P
        ≤ 2 * ENNReal.ofReal
          (1 - (1 - q) * (idleProb (LaneQueue.rate f a b) (Wd + Wu) / 8)) ^ N := by
  have _ := hD.prob
  have hμ : ∀ x : LaneQueue, SubExpLaw (LaneQueue.law f a b x) θ M := fun x => by
    cases x
    exacts [hsub.outage a b, hsubS a, hsubC, hsub.host a, hsub.link a b]
  have hs : ∀ x : LaneQueue, LaneQueue.rate f a b x * (M - 1) ≤ θ := fun x => by
    cases x
    exacts [hst.outage a b, hstS a, hstC, hst.host a, hst.link a b]
  exact lintegral_prod_idleSlot_le (laneQueue_episodeProcess hD a b)
    (laneQueue_aemeasurable hD a b) (laneQueue_iIndepFun hD a b) hμ hs

end Prior

end Unisono.Solutions.Adaptive
