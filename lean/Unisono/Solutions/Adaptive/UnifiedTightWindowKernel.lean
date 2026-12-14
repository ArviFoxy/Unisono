/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedAlgKernel

/-!
# Scoring a sender decision against subsequent physical delivery

Use the same delay grid and score at every stage. Only the source of the
miss probabilities changes. None of the physical observations below enter
the sender decision.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel

variable {K H : Type} {R : Nat} [WorldScalar K]

/-- The exact feedback history passed to the selector. A timer rollover
has already trimmed the completed rounds. Other updates use the open round. -/
def decisionHistory (old st : AlgState H R K) :=
  if old.epochId != st.epochId then st.roundHist else old.curRoundStats :: old.roundHist

def decisionStats (p : DerivedParams K) (old st : AlgState H R K) (r : Fin R) :=
  sumWindowStats p.knobs.latGrid ((decisionHistory old st).map fun row =>
    assocGet row r (AlgSpeakerStats.empty p.knobs.latGrid))

def committed (old st : AlgState H R K) : Bool :=
  !st.levels.isEmpty && (old.levels.isEmpty || st.switchFrame != old.switchFrame)

/-- Upper bound on the prior contribution in objective units for one speaker. -/
def priorCharge (cfg : AlgConfig H R K) (p : DerivedParams K) (st : AlgSpeakerStats K) : K :=
  let pen := sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  let k := max 1 p.knobs.priorBlocks
  sMul pen (sDiv (AlgScalar.ofNat k) (AlgScalar.ofNat (st.total + k)))

/-- A constant forecast cannot move the ranking of two deadlines. -/
def decisionPriorCharge [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (edges : List (H × AlgEdgeEst K)) (r : Fin R) (st : AlgSpeakerStats K) : K :=
  if coldSyncBlocked cfg p edges r st then s0 else priorCharge cfg p st

/-- Extra latency and tracking price when the downward limit raises a level.
Keep the sign of the tracking change, including moves toward the target. -/
def floorPrice (p : DerivedParams K) (target raw chosen : K) : K :=
  sMul (sSub chosen raw) (sAdd p.weights.latency
    (sMul p.weights.tracking (sSub (sAdd chosen raw) (sAdd target target))))

/-- Charge only the interval between the two deadlines. For a shorter
chosen delay, only dilution of the observed mass can hurt. For a longer
delay, only the model mass can hurt. The model contribution is the combined
gap minus the weighted observed gap, so it needs no second predictor. -/
def intervalCharge (cfg : AlgConfig H R K) (p : DerivedParams K) (n : Nat)
    (reported forecast : List K) (i j : Nat) : K :=
  let pen := sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  let k := max 1 p.knobs.priorBlocks
  let w := sDiv (AlgScalar.ofNat k) (AlgScalar.ofNat (n + k))
  let raw := sSub (reported.getD i s1) (reported.getD j s1)
  let combined := sSub (forecast.getD i s1) (forecast.getD j s1)
  sMul pen (if i ≤ j then sMul w raw else sSub (sMul (sSub s1 w) raw) combined)

/-- Direct contribution of the change in interval mass. This calculation
reads four survival probabilities and never evaluates either level score. -/
def intervalMovement (cfg : AlgConfig H R K) (p : DerivedParams K)
    (before after : List K) (i j : Nat) : K :=
  let pen := sAdd (sMul p.weights.missed cfg.rate)
    (sMul p.weights.discontinuities (sDiv cfg.rate (AlgScalar.ofNat cfg.capBlock)))
  let gap := fun t : List K => sSub (t.getD i s1) (t.getD j s1)
  sMul pen (sSub (gap after) (gap before))

/-- A block's required delay on the common grid, with the same request and
lookahead margins as the controller. Here arrival is the first time the
transport makes the block available, even when feedback never arrives. -/
def physicalBlock (cfg : AlgConfig H R K) (p : DerivedParams K) (r : Fin R)
    (capture : K) (arrival : Option K) (st : AlgSpeakerStats K) : AlgSpeakerStats K :=
  match arrival with
  | none => recordLost st
  | some t =>
    let d := sAdd (sAdd (sAdd (sSub t capture) (cfg.speakerLead r)) (cfg.outBlockDur r))
      (sAdd (sDiv (AlgScalar.ofNat p.lookahead) cfg.rate) p.knobs.delayPad)
    recordDelay p.knobs st d

/-- The raw miss fraction at every grid point, with zero for an empty
window. Losses and delays beyond the grid stay in the denominator. -/
def rawTable (grid : Nat) (st : AlgSpeakerStats K) : List K :=
  (List.range (max 1 grid + 1)).map fun j =>
    let onTime := ((List.range (j + 1)).map fun i => st.counts.getD i 0).sum
    sDiv (AlgScalar.ofNat (st.total - min st.total onTime)) (AlgScalar.ofNat (max 1 st.total))

structure WindowTerms (K : Type) where
  applied : K
  alternative : K
  hysteresis : K
  prior : K
  reporting : K
  drift : K
  rejected : K
  deriving Inhabited

/-- All terms are in score units summed over speakers. The signed changes
refer to the same pair of delay vectors. A common loss at both levels cancels.
The target at the decision is held fixed for this comparison. -/
def compareWindow [DecidableEq H] (cfg : AlgConfig H R K) (p : DerivedParams K)
    (tgt : K) (forecast reported past future : List (List K))
    (applied best alternative : List K) : WindowTerms K :=
  let score := fun tab => evalBayesErmScoreList cfg p tab tgt
  let gap := fun tab => sSub (score tab applied) (score tab alternative)
  let held := score forecast applied
  let opt := score forecast best
  let other := score forecast alternative
  let later := score future applied
  let ref := score future alternative
  let empirical := gap reported
  let physical := gap past
  ⟨later, ref, sSub held opt, sSub empirical (sSub held other),
    sSub physical empirical, sSub (sSub later ref) physical, sSub other opt⟩

end Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
