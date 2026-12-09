/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.StarLowerBound
public import Unisono.Spec.Models.StreamingCodedLower

/-!
# Star end-to-end lower bound in `StreamingWorld`

`Compared.end_to_end_lower_bound` adds three floors at the same deterministic horizons: the
peer-graph Bayes asymmetry floor on the synchronization weight, the level and disturbance floor, and
the receiver floor. For solutions that exchange messages only with the sender, this file puts the
star asymmetry floor of `StarLowerBound` in the place of the first. That floor cannot be added to
the other two directly: it is proved along times that depend on the draw, while the other two hold
in expectation at fixed horizons.

* **Far peers.** A star solution does not use the links between hosts other than the sender, so it
  has the same run in every member that differs from `f` only in their round-trip times
  (`StarEq.run_eq`, `StarEq.coded_run_eq`). A solution that is compared in `f` is therefore compared
  in `farPeers f ρ`, where these round-trip times are `ρ` (`Compared.farPeers`,
  `CodedCompared.farPeers`), and costs the same there.
* **The limit.** As `ρ` grows, the splits of these links say less and less about shifts of the
  hosts' timelines. The posterior of the shifts in the peer graph tends to that in the star, and the
  Bayes risk of the peer graph to at least the star risk (`starAsymRisk_le_liminf`). No other term
  of the end-to-end floor depends on `ρ` (`endToEndLowerFloor_farPeers`).
* **The bound.** `Compared.star_end_to_end_lower_bound` and
  `CodedCompared.star_end_to_end_lower_bound` hold under the conditions of the end-to-end bound in
  `f`, with its discretization error; `fixedDelay_star_end_to_end_lower_bound`,
  `controller_star_end_to_end_lower_bound`, `combined_star_end_to_end_lower_bound` and
  `core_no_peers_star_end_to_end_lower_bound` state it for the star solutions of the repository.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Baseline

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Spec.GenerativeWorld (refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ} {m : Told H R}

/-! ## Worlds that differ in the links between hosts other than the sender -/

/-- Two worlds that differ at most in the links between hosts other than the sender. -/
structure StarEq (w w' : World H R) : Prop where
  sender : w'.sender = w.sender
  host : w'.host = w.host
  clock : w'.clock = w.clock
  source : w'.source = w.source
  speaker : w'.speaker = w.speaker
  target : w'.target = w.target
  net : ∀ i j t q, (i = w.sender ∨ j = w.sender) →
    w'.network.deliver i j t q = w.network.deliver i j t q
      ∧ w'.network.reach i j t q = w.network.reach i j t q

private theorem StarEq.world_cost_eq {w w' : World H R} (h : StarEq w w')
    (p : Fin R → ℕ → Option ℝ) (c : Weights) : w'.cost p c = w.cost p c := by
  obtain ⟨-, -, -, hsrc, hspk, htgt, -⟩ := h
  cases w
  cases w'
  dsimp only at hsrc hspk htgt
  subst hsrc hspk htgt
  rfl

section Runs

variable {Msg : Type} [DecidableEq H] {w w' : World H R} (h : StarEq w w') (lookahead : ℕ+)
include h

/-- A star solution has the same run in two worlds that differ at most in the links between hosts
other than the sender. -/
theorem StarEq.run_eq {τ : Solution H R Msg} (hstar : τ.IsStar w.sender) :
    (∀ n, τ.states w' lookahead n = τ.states w lookahead n)
      ∧ τ.plays w' lookahead = τ.plays w lookahead :=
  star_states_eq_of_star_links_eq τ w w' lookahead hstar h.sender h.host h.clock h.source h.speaker
    h.target h.net

/-- It has the same cost in both. -/
theorem StarEq.cost_eq {τ : Solution H R Msg} (hstar : τ.IsStar w.sender) (c : Weights) :
    τ.cost w' lookahead c = τ.cost w lookahead c := by
  unfold Solution.cost
  rw [(h.run_eq lookahead hstar).2, h.world_cost_eq]

omit h in
/-- A coded solution is a *star* solution when every message goes either from the sender or to the
sender, as `Solution.IsStar`. -/
def _root_.Unisono.Spec.CodedTransport.CodedSolution.IsStar (τ : CodedSolution H R Msg)
    (sender : H) : Prop :=
  ∀ h view dst msg s, (dst, msg, s) ∈ (τ h view).sends → h = sender ∨ dst = sender

/-- A coded star solution has the same run in two worlds that differ at most in the links between
hosts other than the sender. -/
theorem StarEq.coded_run_eq {τ : CodedSolution H R Msg} (hstar : τ.IsStar w.sender) :
    (∀ n, τ.states w' lookahead n = τ.states w lookahead n)
      ∧ τ.plays w' lookahead = τ.plays w lookahead := by
  have hsendAll : ∀ (i : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
      (st : CodedState H R Msg), (∀ s ∈ sends, i = w.sender ∨ s.1 = w.sender) →
      st.sendAll w' i t held sends = st.sendAll w i t held sends := by
    intro i t held sends
    induction sends with
    | nil => intro st _; rfl
    | cons x l ih =>
      intro st hmem
      have hx := h.net i x.1 t (st.sentCount i x.1) (hmem x (List.mem_cons_self ..))
      have hsend : st.send w' i t x.1 x.2.1 (x.2.2.authorize held)
          = st.send w i t x.1 x.2.1 (x.2.2.authorize held) := by
        simp [CodedState.send, hx.1, hx.2]
      simp only [CodedState.sendAll, List.foldl_cons, hsend]
      exact ih _ fun s hs => hmem s (List.mem_cons_of_mem _ hs)
  have hhandle : ∀ (st : CodedState H R Msg) (i : H) (t : Time)
      (obs : Observation H R (Msg × CodedSend)),
      st.handle τ w' lookahead i t obs = st.handle τ w lookahead i t obs := by
    intro st i t obs
    have hobs : st.observe w' i t obs = st.observe w i t obs := by
      simp only [CodedState.observe, h.clock]
    dsimp only [CodedState.handle]
    rw [h.clock, h.speaker, hobs, hsendAll i t _ _ _ fun s hs => hstar i _ s.1 s.2.1 s.2.2 hs]
  have hkey : ∀ st : State H R (Msg × CodedSend), st.key w' = st.key w := fun st => by
    have hidx : w'.hostIndex = w.hostIndex := by
      funext i
      unfold World.hostIndex
      rw [h.sender, h.host]
    funext e
    cases e <;> simp [State.key, h.source, h.speaker, hidx]
  have hstates : ∀ n, τ.states w' lookahead n = τ.states w lookahead n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [CodedSolution.states, ih, CodedState.step, hkey, hhandle, h.sender, h.host,
        h.source, h.speaker, h.target, h.clock]
  refine ⟨hstates, ?_⟩
  funext r k
  classical
  unfold CodedSolution.plays
  simp only [h.speaker, hstates]

/-- It has the same cost in both. -/
theorem StarEq.coded_cost_eq {τ : CodedSolution H R Msg} (hstar : τ.IsStar w.sender)
    (c : Weights) : τ.cost w' lookahead c = τ.cost w lookahead c := by
  unfold CodedSolution.cost
  rw [(h.coded_run_eq lookahead hstar).2, h.world_cost_eq]

end Runs

/-! ## The member with far peers -/

/-- Member `f` with the round-trip times `r`. -/
private def withRoundTrip (f : Member m) (r : H → H → ℝ) (hr : ∀ i j, 0 < r i j)
    (hs : ∀ i j, r i j = r j i) : Member m :=
  { f with roundTrip := r, roundTrip_pos := hr, roundTrip_symm := hs }

private theorem reach_mem_of_shaped {f : Member m} {d : Draw H R} (hd : d.Shaped f) (i j : H)
    (s : Time) (q : ℕ) (a : Time) (h : d.delivery f i j s q = some a) :
    s < d.reaches f i j s q ∧ d.reaches f i j s q ≤ a := by
  classical
  have h1 : s ≤ d.leaves i s := le_add_of_nonneg_right (backlog_nonneg _ _)
  have h2 : d.leaves i s ≤ d.released i j s := le_add_of_nonneg_right (backlog_nonneg _ _)
  have h3 : d.released i j s < d.arrivesAtRx f i j s q := by
    have e1 := mul_nonneg (f.stormCoupling_nonneg i j)
      (backlog_nonneg (d.mediumStorm i) (d.leaves i s))
    have e2 := mul_nonneg (f.channelCoupling_nonneg i j)
      (backlog_nonneg d.channelStorm (d.channelTime f i s))
    have e3 : 0 ≤ d.txJitter i (d.leaves i s) := hd.txJitterLevel_nonneg i _
    have e4 := mul_pos (hd.split_mem i j).1 (f.roundTrip_pos i j)
    have e5 : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
          then f.stormJitterFactor i j else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
          then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) := by
      refine mul_nonneg (add_nonneg (add_nonneg zero_le_one ?_) ?_) (hd.jitterLevel_nonneg i j _)
      · split_ifs
        exacts [f.stormJitterFactor_nonneg i j, le_rfl]
      · split_ifs
        exacts [f.channelJitterFactor_nonneg i j, le_rfl]
    have e6 := hd.pktJitter_nonneg i j q
    unfold Draw.arrivesAtRx
    dsimp only
    linarith
  have h4 : d.arrivesAtRx f i j s q ≤ d.reaches f i j s q :=
    le_add_of_nonneg_right (hd.rxJitterLevel_nonneg j _)
  refine ⟨by linarith, ?_⟩
  unfold Draw.delivery at h
  split_ifs at h
  exact (le_add_of_nonneg_right (backlog_nonneg _ _)).trans_eq (Option.some.inj h)

/-- From the same draw, worlds built with two sets of round-trip times that agree on the links of
the sender. -/
private theorem exists_builds_starEq {f : Member m} {r r' : H → H → ℝ} {hr : ∀ i j, 0 < r i j}
    {hs : ∀ i j, r i j = r j i} (hr' : ∀ i j, 0 < r' i j) (hs' : ∀ i j, r' i j = r' j i)
    (hrr : ∀ i j, (i = m.sender ∨ j = m.sender) → r' i j = r i j) {d : Draw H R} {w : World H R}
    (hd : d.Shaped f) (hB : Builds m (withRoundTrip f r hr hs) d w) :
    ∃ w', Builds m (withRoundTrip f r' hr' hs') d w' ∧ StarEq w w' := by
  have hd' : d.Shaped (withRoundTrip f r' hr' hs') := { hd with }
  have hdel : ∀ i j t q, (i = m.sender ∨ j = m.sender) →
      d.delivery (withRoundTrip f r' hr' hs') i j t q
          = d.delivery (withRoundTrip f r hr hs) i j t q
        ∧ d.reaches (withRoundTrip f r' hr' hs') i j t q
          = d.reaches (withRoundTrip f r hr hs) i j t q := fun i j t q hij => by
    have hct : d.channelTime (withRoundTrip f r' hr' hs') i t
        = d.channelTime (withRoundTrip f r hr hs) i t := by
      simp only [Draw.channelTime, withRoundTrip, hrr i m.sender (Or.inr rfl)]
    have harr : d.arrivesAtRx (withRoundTrip f r' hr' hs') i j t q
        = d.arrivesAtRx (withRoundTrip f r hr hs) i j t q := by
      simp only [Draw.arrivesAtRx, hct]
      simp only [withRoundTrip, hrr i j hij]
    have hre : d.reaches (withRoundTrip f r' hr' hs') i j t q
        = d.reaches (withRoundTrip f r hr hs) i j t q := by
      simp only [Draw.reaches, harr]
    have hl : d.lost (withRoundTrip f r' hr' hs') i j t q
        ↔ d.lost (withRoundTrip f r hr hs) i j t q := by
      simp only [Draw.lost, hct]
    refine ⟨?_, hre⟩
    unfold Draw.delivery Draw.observed
    by_cases hlost : d.lost (withRoundTrip f r hr hs) i j t q
    · rw [ite_eq_left hlost, ite_eq_left (hl.2 hlost)]
    · rw [ite_eq_right hlost, ite_eq_right fun h => hlost (hl.1 h), hre]
  refine ⟨{ w with network :=
      { deliver := d.delivery (withRoundTrip f r' hr' hs')
        reach := d.reaches (withRoundTrip f r' hr' hs')
        reach_mem := reach_mem_of_shaped hd' } },
    { hB.toDevices with deliver := fun _ _ _ _ => rfl, reach := fun _ _ _ _ => rfl },
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i j t q hij => ?_⟩⟩
  rw [hB.deliver, hB.reach]
  exact hdel i j t q (by rwa [hB.sender_eq] at hij)

section FarPeers

variable [DecidableEq H] {f : Member m} {ρ : ℝ}

/-- Member `f` with the round-trip time `ρ` between any two hosts other than the sender. -/
def farPeers (f : Member m) (ρ : ℝ) (hρ : 0 < ρ) : Member m :=
  { f with
    roundTrip := fun i j => if i = m.sender ∨ j = m.sender then f.roundTrip i j else ρ
    roundTrip_pos := fun i j => by split_ifs; exacts [f.roundTrip_pos i j, hρ]
    roundTrip_symm := fun i j => by simp only [or_comm, f.roundTrip_symm i j] }

private theorem farPeers_roundTrip_sender (f : Member m) (hρ : 0 < ρ) (h : H) :
    (farPeers f ρ hρ).roundTrip m.sender h = f.roundTrip m.sender h := by
  simp [farPeers]

private theorem exists_builds_farPeers (hρ : 0 < ρ) {d : Draw H R} {w : World H R}
    (hd : d.Shaped f) (hB : Builds m f d w) :
    ∃ w', Builds m (farPeers f ρ hρ) d w' ∧ StarEq w w' :=
  exists_builds_starEq (f := f) (hr := f.roundTrip_pos) (hs := f.roundTrip_symm) _ _
    (fun _ _ hij => ite_eq_left hij) hd hB

private theorem exists_builds_of_farPeers {hρ : 0 < ρ} {d : Draw H R} {w : World H R}
    (hd : d.Shaped f) (hB : Builds m (farPeers f ρ hρ) d w) :
    ∃ w', Builds m f d w' ∧ StarEq w w' :=
  exists_builds_starEq (f := f) (r' := f.roundTrip) f.roundTrip_pos f.roundTrip_symm
    (fun _ _ hij => (ite_eq_left hij).symm) hd hB

/-- What holds almost surely in `f` and does not see the links between hosts other than the sender
holds almost surely in `farPeers f ρ`. -/
private theorem ae_farPeers {hρ : 0 < ρ} {p : World H R → Draw H R → Prop}
    (hp : ∀ (w w' : World H R) d, w.sender = m.sender → StarEq w w' → p w' d → p w d)
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R)
      (world : Ω → World H R), Prior m f P D → (∀ ω, Builds m f (D ω) (world ω)) →
        ∀ᵐ ω ∂P, p (world ω) (D ω))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R) (world : Ω → World H R)
    (hD : Prior m (farPeers f ρ hρ) P D) (hB : ∀ ω, Builds m (farPeers f ρ hρ) (D ω) (world ω)) :
    ∀ᵐ ω ∂P, p (world ω) (D ω) := by
  have hD' : Prior m f P D := { hD with }
  choose world' hB' heq using fun ω => exists_builds_of_farPeers (hD'.shaped ω) (hB ω)
  exact (h Ω P D world' hD' hB').mono fun ω hω => hp _ _ _ (hB ω).sender_eq (heq ω) hω

variable {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}

/-- A compared star solution is compared in the member with far peers. -/
theorem Compared.farPeers {τ : Solution H R Msg} (hτ : Compared m f lookahead c u Msg τ)
    (hstar : τ.IsStar m.sender) (hρ : 0 < ρ) :
    Compared m (farPeers f ρ hρ) lookahead c u Msg τ := by
  obtain ⟨F, hF, hFeq⟩ := hτ.measurable
  obtain ⟨S, G, hS, hG, hSG⟩ := hτ.playsMeasurable
  have hrun : ∀ {w w' : World H R}, w.sender = m.sender → StarEq w w' → _ := fun hs h =>
    h.run_eq lookahead (τ := τ) (hs ▸ hstar)
  exact ⟨⟨F, hF, ae_farPeers (p := fun w d => τ.cost w lookahead c = F d)
      (fun _ _ _ hs h hp => (h.cost_eq lookahead (hs ▸ hstar) c).symm.trans hp) hFeq⟩,
    ⟨S, G, hS, hG, fun Ω _ P D world hD hB r k => ae_farPeers
      (p := fun w d => ∀ x, τ.plays w lookahead r k = some x ↔ d ∈ S r k ∧ G r k d = x)
      (fun _ _ _ hs h hp => by rwa [(hrun hs h).2] at hp)
      (fun Ω _ P D world hD hB => hSG Ω P D world hD hB r k) Ω P D world hD hB⟩,
    ae_farPeers (p := fun w _ => τ.WithinStep w lookahead u)
      (fun _ _ _ hs h hp => by unfold Solution.WithinStep at hp ⊢; rwa [(hrun hs h).2] at hp)
      hτ.withinStep,
    ae_farPeers (p := fun w _ => τ.WithinBudget w lookahead m.messages m.frames)
      (fun _ _ _ hs h hp => by
        unfold Solution.WithinBudget at hp ⊢; simpa only [(hrun hs h).1] using hp)
      hτ.withinBudget, hτ.carriesFrames⟩

/-- A compared coded star solution is compared in the member with far peers. -/
theorem CodedCompared.farPeers {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ) (hstar : τ.IsStar m.sender) (hρ : 0 < ρ) :
    CodedCompared m (farPeers f ρ hρ) lookahead c u Msg τ := by
  obtain ⟨F, hF, hFeq⟩ := hτ.measurable
  obtain ⟨S, G, hS, hG, hSG⟩ := hτ.playsMeasurable
  have hrun : ∀ {w w' : World H R}, w.sender = m.sender → StarEq w w' → _ := fun hs h =>
    h.coded_run_eq lookahead (τ := τ) (hs ▸ hstar)
  exact ⟨⟨F, hF, ae_farPeers (p := fun w d => τ.cost w lookahead c = F d)
      (fun _ _ _ hs h hp => (h.coded_cost_eq lookahead (hs ▸ hstar) c).symm.trans hp) hFeq⟩,
    ⟨S, G, hS, hG, fun Ω _ P D world hD hB r k => ae_farPeers
      (p := fun w d => ∀ x, τ.plays w lookahead r k = some x ↔ d ∈ S r k ∧ G r k d = x)
      (fun _ _ _ hs h hp => by rwa [(hrun hs h).2] at hp)
      (fun Ω _ P D world hD hB => hSG Ω P D world hD hB r k) Ω P D world hD hB⟩,
    ae_farPeers (p := fun w _ => τ.WithinStep w lookahead u)
      (fun _ _ _ hs h hp => by unfold CodedSolution.WithinStep at hp ⊢; rwa [(hrun hs h).2] at hp)
      hτ.withinStep,
    ae_farPeers (p := fun w _ => τ.WithinBudget w lookahead m.messages m.frames)
      (fun _ _ _ hs h hp => by
        unfold CodedSolution.WithinBudget at hp ⊢; simpa only [(hrun hs h).1] using hp)
      hτ.withinBudget, hτ.carriesFrames⟩

end FarPeers

/-! ## The Bayes risk with far peers -/

section Limit

variable [Fintype H] [DecidableEq H] {f : Member m}

/-- The edge between the sender and host `h`. -/
private def starEdge (m : Told H R) (h : NonSender m) : Edge H := pairOf m.sender h.1 h.2.symm

omit [Fintype H] [DecidableEq H] in
private theorem starEdge_injective (m : Told H R) : Function.Injective (starEdge m) := by
  intro a b hab
  have h1 : s(m.sender, a.1) = s(m.sender, b.1) := congrArg Subtype.val hab
  rcases Sym2.eq_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
  · exact Subtype.ext h
  · exact absurd h.symm b.2

/-- The edges between two hosts other than the sender. -/
private def peerEdges (m : Told H R) : Finset (Edge H) := (Finset.univ.image (starEdge m))ᶜ

private theorem ne_sender_of_mem_peerEdges {z : Edge H} (hz : z ∈ peerEdges m) :
    (refOrientation H z).1.1 ≠ m.sender ∧ (refOrientation H z).1.2 ≠ m.sender := by
  have hz' : ∀ h, starEdge m h ≠ z := by simpa [peerEdges] using hz
  have hp := (refOrientation H z).2
  have hne : (refOrientation H z).1.1 ≠ (refOrientation H z).1.2 := fun h =>
    z.2 (by rw [← hp, h]; simp)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hz' ⟨(refOrientation H z).1.2, fun h' => hne (h.trans h'.symm)⟩
      (Subtype.ext ((congrArg (fun a => s(a, (refOrientation H z).1.2)) h.symm).trans hp))
  · exact hz' ⟨(refOrientation H z).1.1, fun h' => hne (h'.trans h.symm)⟩
      (Subtype.ext ((Sym2.eq_swap.trans
        (congrArg (fun a => s((refOrientation H z).1.1, a)) h.symm)).trans hp))

/-- The splits of the sender's links, from a vector of edge splits. -/
private def starSplitsOf (m : Told H R) (s : Edge H → ℝ) (h : NonSender m) : ℝ :=
  if (refOrientation H (starEdge m h)).1.1 = m.sender then s (starEdge m h)
  else 1 - s (starEdge m h)

omit [Fintype H] in
private theorem starSplitsOf_mem {s : Edge H → ℝ} (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1)
    (h : NonSender m) : starSplitsOf m s h ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 := hs (starEdge m h)
  unfold starSplitsOf
  split_ifs
  · exact h1
  · exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

omit [Fintype H] in
private theorem betaPDF_starEdge (f : Member m) {ρ : ℝ} (hρ : 0 < ρ) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) (h : NonSender m) :
    betaPDF (m.edgeShape (starEdge m h)) (m.edgeShape (starEdge m h))
        (shiftEdgeSplits m (farPeers f ρ hρ) s δ (starEdge m h))
      = betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1)
        (starSplitsOf m s h + δ h / f.roundTrip m.sender h.1) := by
  change betaPDF (m.pairShape m.sender h.1) (m.pairShape m.sender h.1) _ = _
  unfold shiftEdgeSplits starSplitsOf
  rcases refOrientation_pairOf m.sender h.1 h.2.symm with hp | hp
  · simp only [starEdge, hp, extendDelta_sender, extendDelta_of_ne m δ h.2, sub_zero, ite_true,
      farPeers_roundTrip_sender]
  · simp only [starEdge, hp, extendDelta_sender, extendDelta_of_ne m δ h.2, zero_sub, h.2,
      (farPeers f ρ hρ).roundTrip_symm h.1 m.sender, farPeers_roundTrip_sender, ite_false]
    rw [← GenerativeWorld.betaPDF_one_sub]
    congr 1
    ring

/-- The weight of a fiber with far peers: the weight of the star fiber times the densities of the
splits between the other hosts, which hardly change. -/
private theorem fiberWeight_farPeers (f : Member m) {ρ : ℝ} (hρ : 0 < ρ) (s : Edge H → ℝ)
    (δ : NonSender m → ℝ) :
    fiberWeight m (farPeers f ρ hρ) s δ = starFiberWeight m f (starSplitsOf m s) δ
      * ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z)
        (s z + (extendDelta m δ (refOrientation H z).1.2
          - extendDelta m δ (refOrientation H z).1.1) / ρ) := by
  unfold fiberWeight starFiberWeight
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image (starEdge m)),
    Finset.prod_image fun a _ b _ h => starEdge_injective m h]
  congr 1
  · exact Finset.prod_congr rfl fun h _ => betaPDF_starEdge f hρ s δ h
  · refine Finset.prod_congr rfl fun z hz => ?_
    obtain ⟨h1, h2⟩ := ne_sender_of_mem_peerEdges hz
    simp only [shiftEdgeSplits, farPeers, h1, h2, or_self, ite_false]

omit [Fintype H] [DecidableEq H] in
private theorem continuousAt_betaPDFReal (k : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (betaPDFReal k k) x := by
  have hev : betaPDFReal k k
      =ᶠ[𝓝 x] fun y => 1 / beta k k * y ^ (k - 1) * (1 - y) ^ (k - 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ite_eq_left hy
  refine ContinuousAt.congr ?_ hev.symm
  exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.1.ne'))).mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.2 hx.2).ne'))

/-- The densities of the splits between the other hosts change little when the splits do. -/
private theorem exists_peer_bounds {s : Edge H → ℝ} (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ r > 0, ∀ y : Edge H → ℝ, (∀ z, |y z| < r) →
      ENNReal.ofReal θ * ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z) (s z)
          ≤ ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z) (s z + y z)
        ∧ ENNReal.ofReal θ * ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z) (s z + y z)
          ≤ ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z) (s z) := by
  let Φ : (Edge H → ℝ) → ℝ := fun y =>
    ∏ z ∈ peerEdges m, betaPDFReal (m.edgeShape z) (m.edgeShape z) (s z + y z)
  have hof : ∀ y : Edge H → ℝ, ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z)
      (s z + y z) = ENNReal.ofReal (Φ y) := fun y =>
    (ENNReal.ofReal_prod_of_nonneg fun z _ => by
      by_cases hx : 0 < s z + y z ∧ s z + y z < 1
      · exact (betaPDFReal_pos hx.1 hx.2 (m.edgeShape_pos z) (m.edgeShape_pos z)).le
      · exact (ite_eq_right hx).ge).symm
  have hA0 : 0 < Φ 0 := Finset.prod_pos fun z _ => by
    rw [Pi.zero_apply, add_zero]
    exact betaPDFReal_pos (hs z).1 (hs z).2 (m.edgeShape_pos z) (m.edgeShape_pos z)
  have hc : ContinuousAt Φ 0 := by
    refine tendsto_finsetProd _ fun z _ => ?_
    have h1 : ContinuousAt (betaPDFReal (m.edgeShape z) (m.edgeShape z))
        (s z + (0 : Edge H → ℝ) z) := by
      rw [Pi.zero_apply, add_zero]
      exact continuousAt_betaPDFReal _ (hs z)
    exact ContinuousAt.comp (f := fun y : Edge H → ℝ => s z + y z) h1
      (continuousAt_const.add (continuous_apply z).continuousAt)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hc ((1 - θ) * Φ 0) (by nlinarith)
  refine ⟨r, hr, fun y hy => ?_⟩
  have hd := hball (x := y) ((dist_pi_lt_iff hr).2 fun z => by simpa [Real.dist_eq] using hy z)
  rw [Real.dist_eq, abs_lt] at hd
  have h0 := hof 0
  simp only [Pi.zero_apply, add_zero] at h0
  rw [hof, h0, ← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_mul hθ0.le]
  refine ⟨ENNReal.ofReal_le_ofReal (by linarith [hd.1]), ENNReal.ofReal_le_ofReal ?_⟩
  nlinarith [hd.2, mul_pos hθ0 hA0, sq_nonneg (1 - θ)]

/-- **The posterior of the shifts with far peers is close to that in the star**: for peers far
enough it is at least `θ²` times it. -/
private theorem exists_lintegral_fiber_farPeers_ge (f : Member m) {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ ρ₀ : ℝ, ∀ ρ (hρ : 0 < ρ), ρ₀ ≤ ρ → 0 < fiberZ m (farPeers f ρ hρ) s →
      fiberZ m (farPeers f ρ hρ) s < ⊤ → ∀ g : (NonSender m → ℝ) → ℝ≥0∞, Measurable g →
        ENNReal.ofReal θ * ENNReal.ofReal θ
            * ∫⁻ δ, g δ ∂(starFiberMeasure m f (starSplitsOf m s))
          ≤ ∫⁻ δ, g δ ∂(fiberMeasure m (farPeers f ρ hρ) s) := by
  obtain ⟨r, hr, hbd⟩ := exists_peer_bounds (m := m) hs hθ0 hθ1
  refine ⟨2 * maxHostRtt m f / r + 1, fun ρ hρ hρ₀ hpos hfin g hg => ?_⟩
  set ν := starFiberMeasure m f (starSplitsOf m s) with hν
  -- The density of the one with respect to the other, up to a constant factor.
  let Q : (NonSender m → ℝ) → ℝ≥0∞ := fun δ => ∏ z ∈ peerEdges m,
    betaPDF (m.edgeShape z) (m.edgeShape z) (s z + (extendDelta m δ (refOrientation H z).1.2
      - extendDelta m δ (refOrientation H z).1.1) / ρ)
  let A : ℝ≥0∞ := ∏ z ∈ peerEdges m, betaPDF (m.edgeShape z) (m.edgeShape z) (s z)
  have hbeta : ∀ k : ℝ, Measurable (betaPDF k k) := fun k =>
    (measurable_betaPDFReal k k).ennreal_ofReal
  have hQm : Measurable Q := Finset.measurable_prod _ fun z _ => (hbeta _).comp
    (measurable_const.add (((measurable_extendDelta m _).sub (measurable_extendDelta m _)).div_const
      ρ))
  have hSm : Measurable (starFiberWeight m f (starSplitsOf m s)) :=
    Finset.measurable_prod _ fun h _ => (hbeta _).comp
      (measurable_const.add ((measurable_pi_apply h).div_const _))
  have hZ0 : starFiberZ m f ≠ 0 := Finset.prod_ne_zero_iff.2 fun h _ =>
    (ENNReal.ofReal_pos.2 (f.roundTrip_pos _ _)).ne'
  have hZt : starFiberZ m f ≠ ⊤ := (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne
  set κ : ℝ≥0∞ := (fiberZ m (farPeers f ρ hρ) s)⁻¹ * starFiberZ m f with hκ
  have hlin : ∀ φ : (NonSender m → ℝ) → ℝ≥0∞, Measurable φ →
      ∫⁻ δ, φ δ ∂(fiberMeasure m (farPeers f ρ hρ) s) = κ * ∫⁻ δ, Q δ * φ δ ∂ν := fun φ hφ => by
    have hW : fiberWeight m (farPeers f ρ hρ) s = starFiberWeight m f (starSplitsOf m s) * Q :=
      funext fun δ => fiberWeight_farPeers f hρ s δ
    change _ = κ * ∫⁻ δ, (Q * φ) δ ∂ν
    rw [hν, starFiberMeasure_eq_withDensity, fiberMeasure, hW, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (hSm.mul hQm) hφ,
      lintegral_withDensity_eq_lintegral_mul _ hSm (hQm.mul hφ), smul_eq_mul, smul_eq_mul, hκ,
      mul_assoc (fiberZ m (farPeers f ρ hρ) s)⁻¹, ENNReal.mul_inv_cancel_left hZ0 hZt,
      mul_assoc (starFiberWeight m f (starSplitsOf m s))]
  have hone : κ * ∫⁻ δ, Q δ ∂ν = 1 := by
    have _ := isProbabilityMeasure_fiberMeasure hpos hfin
    simpa using (hlin (fun _ => 1) measurable_const).symm
  -- On the box of the star shifts the density is within a factor `θ` of `A`.
  have hbox : ∀ᵐ δ ∂ν, ENNReal.ofReal θ * A ≤ Q δ ∧ ENNReal.ofReal θ * Q δ ≤ A := by
    have hb : ∀ᵐ δ ∂ν, δ ∈ shiftBox m f := by
      rw [ae_iff]
      exact starFiberMeasure_compl_starShiftBox fun h => starSplitsOf_mem hs h
    filter_upwards [hb] with δ hδ
    have hy : ∀ z, |(extendDelta m δ (refOrientation H z).1.2
        - extendDelta m δ (refOrientation H z).1.1) / ρ| < r := fun z => by
      rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]
      have h1 := abs_extendDelta_le_maxHostRtt hδ (refOrientation H z).1.2
      have h2 := abs_extendDelta_le_maxHostRtt hδ (refOrientation H z).1.1
      have h3 := (div_lt_iff₀ hr).1 (show 2 * maxHostRtt m f / r < ρ by linarith)
      have h4 := abs_sub (extendDelta m δ (refOrientation H z).1.2)
        (extendDelta m δ (refOrientation H z).1.1)
      linarith [mul_comm ρ r]
    exact hbd _ hy
  have hθκ : ENNReal.ofReal θ ≤ κ * A := by
    calc ENNReal.ofReal θ = κ * ∫⁻ δ, ENNReal.ofReal θ * Q δ ∂ν := by
          rw [lintegral_const_mul _ hQm, mul_left_comm, hone, mul_one]
      _ ≤ κ * ∫⁻ _, A ∂ν := mul_le_mul_right (lintegral_mono_ae (hbox.mono fun _ h => h.2)) _
      _ = κ * A := by rw [lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal θ * ENNReal.ofReal θ * ∫⁻ δ, g δ ∂ν
      ≤ κ * A * ENNReal.ofReal θ * ∫⁻ δ, g δ ∂ν := mul_le_mul_left (mul_le_mul_left hθκ _) _
    _ = κ * ∫⁻ δ, ENNReal.ofReal θ * A * g δ ∂ν := by
        rw [lintegral_const_mul _ hg]
        ring
    _ ≤ κ * ∫⁻ δ, Q δ * g δ ∂ν :=
        mul_le_mul_right (lintegral_mono_ae (hbox.mono fun δ h => mul_le_mul_left h.1 _)) _
    _ = _ := (hlin g hg).symm

/-- If the posterior of member `g` is at least `κ` times the star posterior of `f`, its Bayes risk
is at least `κ` times the star risk, which is the least risk of a fixed estimate. -/
private theorem mul_starAsymRiskAt_le (f g : Member m) (c : Weights) (hR : 0 < R) {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m g s) (hfin : fiberZ m g s < ⊤)
    {κ : ℝ≥0∞} (hκ : ∀ φ : (NonSender m → ℝ) → ℝ≥0∞, Measurable φ →
      κ * ∫⁻ δ, φ δ ∂(starFiberMeasure m f (starSplitsOf m s)) ≤ ∫⁻ δ, φ δ ∂(fiberMeasure m g s)) :
    κ * ENNReal.ofReal (starAsymRiskAt m f c (starSplitsOf m s))
      ≤ ENNReal.ofReal (bayesAsymRiskAt m g c s) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let φ : (NonSender m → ℝ) → ℝ := fun δ =>
    shiftCost c fun r => extendDelta m δ (m.host r) - bayesShift m g s (m.host r)
  have hφm : Measurable φ := by
    have hx : ∀ r, Measurable fun δ : NonSender m → ℝ =>
        extendDelta m δ (m.host r) - bayesShift m g s (m.host r) := fun r =>
      (measurable_extendDelta m _).sub measurable_const
    unfold φ shiftCost varFin meanFin
    exact (measurable_const.mul ((Finset.measurable_sum _ fun r _ => (((hx r).sub
      ((Finset.measurable_sum _ fun r' _ => hx r').div_const _)).pow_const 2)).div_const _)).add
      (measurable_const.mul ((Finset.measurable_sum _ fun r _ => (hx r).pow_const 2).div_const _))
  have hφ0 : ∀ δ, 0 ≤ φ δ := fun δ => shiftCost_nonneg c _
  have hint : Integrable φ (fiberMeasure m g s) := by
    refine Integrable.of_bound hφm.aestronglyMeasurable (maxAsymFrameCost m g c) ?_
    have hbox : ∀ᵐ δ ∂(fiberMeasure m g s), δ ∈ shiftBox m g := by
      rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
    filter_upwards [hbox] with δ hδ
    rw [Real.norm_of_nonneg (hφ0 δ)]
    exact shiftCost_le_maxAsymFrameCost hs hpos hfin c hR hδ
  have hstar : starAsymRiskAt m f c (starSplitsOf m s)
      ≤ ∫ δ, φ δ ∂(starFiberMeasure m f (starSplitsOf m s)) := by
    have h := integral_frameCost_starGaugeShift (f := f) (fun h => starSplitsOf_mem hs h) c hR
      (fun r => -bayesShift m g s (m.host r)) 0
    have hfun : (fun δ => frameCost c (fun r => -bayesShift m g s (m.host r)
        + extendDelta m δ (m.host r)) 0) = φ := funext fun δ => by
      simp only [φ, shiftCost, frameCost, modal_sq_split hR, neg_add_eq_sub]
      ring
    rw [hfun] at h
    exact h ▸ le_add_of_nonneg_right (frameCost_nonneg _ _ _)
  calc κ * ENNReal.ofReal (starAsymRiskAt m f c (starSplitsOf m s))
      ≤ κ * ∫⁻ δ, ENNReal.ofReal (φ δ) ∂(starFiberMeasure m f (starSplitsOf m s)) := by
        refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal hstar).trans ?_) _
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0)
          hφm.aestronglyMeasurable]
        exact ENNReal.ofReal_toReal_le
    _ ≤ ∫⁻ δ, ENNReal.ofReal (φ δ) ∂(fiberMeasure m g s) := hκ _ hφm.ennreal_ofReal
    _ = ENNReal.ofReal (bayesAsymRiskAt m g c s) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hφ0)).symm

/-- **With far peers the Bayes risk of the peer graph tends to at least the star risk.** -/
theorem starAsymRisk_le_liminf (f : Member m) (c : Weights) (hR : 0 < R) :
    starAsymRisk m f c ≤ liminf (fun n : ℕ =>
      bayesAsymRisk m (farPeers f ((n : ℝ) + 1) (by positivity)) c) atTop := by
  have hae : ∀ᵐ s ∂(splitPrior m), starAsymRisk m f c ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal (bayesAsymRiskAt m (farPeers f ((n : ℝ) + 1) (by positivity)) c s)) atTop := by
    filter_upwards [ae_all_iff.2 fun n : ℕ =>
      ae_fiberZ_pos_lt_top m (farPeers f ((n : ℝ) + 1) (by positivity))] with s hZ
    refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
    have hat : a ≠ ⊤ := (ha.trans ENNReal.one_lt_top).ne
    have ha0 := ENNReal.toReal_nonneg (a := a)
    have ha1 : a.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 ha
    obtain ⟨ρ₀, h⟩ := exists_lintegral_fiber_farPeers_ge f (hZ 0).1 (θ := (1 + a.toReal) / 2)
      (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_ge ρ₀
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hmul := mul_starAsymRiskAt_le f _ c hR (hZ 0).1 (hZ n).2.1 (hZ n).2.2
      (h ((n : ℝ) + 1) (by positivity) (by linarith) (hZ n).2.1 (hZ n).2.2)
    rw [starAsymRisk_eq_ofReal, ← starAsymRiskAt_eq_ref m f c (starSplitsOf m s)]
    refine (mul_le_mul_left ?_ _).trans hmul
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine (ENNReal.ofReal_toReal hat).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [sq_nonneg (1 - a.toReal)]
  calc starAsymRisk m f c = ∫⁻ _, starAsymRisk m f c ∂(splitPrior m) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae hae
    _ ≤ _ := lintegral_liminf_le' fun n => aemeasurable_bayesAsymRiskAt m _ c hR

/-- A bound that holds with the Bayes risk for all far peers holds with the star risk. -/
private theorem star_add_le_of_farPeers (f : Member m) (c : Weights) (hR : 0 < R) {J X : ℝ≥0∞}
    (h : ∀ ρ (hρ : 0 < ρ), interiorProb m f * bayesAsymRisk m (farPeers f ρ hρ) c + J ≤ X) :
    interiorProb m f * starAsymRisk m f c + J ≤ X := by
  have hJX : J ≤ X := le_add_self.trans (h 1 one_pos)
  rcases eq_or_ne J ⊤ with rfl | hJ
  · exact le_top.trans hJX
  have hat : interiorProb m f ≠ ⊤ := (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne
  rcases eq_or_ne (interiorProb m f) 0 with ha | ha
  · rwa [ha, zero_mul, zero_add]
  have hle : starAsymRisk m f c ≤ (X - J) / interiorProb m f := by
    refine (starAsymRisk_le_liminf f c hR).trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b hb
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ((ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inl hat)).2 ?_)
    rw [mul_comm]
    exact ENNReal.le_sub_of_add_le_right hJ (h _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inl hat), mul_comm] at hle
  exact (add_le_add hle le_rfl).trans_eq (tsub_add_cancel_of_le hJX)

end Limit

/-! ## The star end-to-end lower bound -/

section EndToEnd

variable [Fintype H] [DecidableEq H] {f : Member m}

/-- **The star end-to-end floor**: the star asymmetry floor on the synchronization weight, plus the
level, disturbance and receiver floor of `endToEndLowerFloor`, with no cost counted twice. -/
def starEndToEndLowerFloor (m : Told H R) (f : Member m) (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * starAsymRisk m f (syncWeights c)
    + jointLevelAndRxFloor m f c (effMissedWeightE2E m f c C_lvl u)
        (localMissedWeightE2E m f c u) u C_lvl

private theorem maxSyncFrameCost_farPeers (f : Member m) {ρ : ℝ} (hρ : 0 < ρ) (c : Weights) :
    maxSyncFrameCost m (farPeers f ρ hρ) c = maxSyncFrameCost m f c := by
  unfold maxSyncFrameCost maxAsymFrameCost maxHostRtt
  simp only [farPeers_roundTrip_sender]

private theorem e2eLevelCap_farPeers (f : Member m) {ρ : ℝ} (hρ : 0 < ρ) (c : Weights) (C : ℝ) :
    e2eLevelCap m (farPeers f ρ hρ) c C = e2eLevelCap m f c C := by
  unfold e2eLevelCap
  rw [maxSyncFrameCost_farPeers]

private theorem effMissedWeightE2E_farPeers (f : Member m) {ρ : ℝ} (hρ : 0 < ρ) (c : Weights)
    (C u : ℝ) : effMissedWeightE2E m (farPeers f ρ hρ) c C u = effMissedWeightE2E m f c C u := by
  unfold effMissedWeightE2E syncMissWeight
  rw [e2eLevelCap_farPeers, maxSyncFrameCost_farPeers]

/-- **With far peers only the asymmetry part of the end-to-end floor changes.** -/
theorem endToEndLowerFloor_farPeers (f : Member m) {ρ : ℝ} (hρ : 0 < ρ) (c : Weights) (u C : ℝ) :
    endToEndLowerFloor m (farPeers f ρ hρ) c u C
      = interiorProb m f * bayesAsymRisk m (farPeers f ρ hρ) (syncWeights c)
        + jointLevelAndRxFloor m f c (effMissedWeightE2E m f c C u)
          (localMissedWeightE2E m f c u) u C := by
  have h1 : interiorProb m (farPeers f ρ hρ) = interiorProb m f := by
    unfold interiorProb
    simp only [farPeers_roundTrip_sender]
    rfl
  have h2 : localMissedWeightE2E m (farPeers f ρ hρ) c u = localMissedWeightE2E m f c u := by
    unfold localMissedWeightE2E syncMissWeight
    rw [maxSyncFrameCost_farPeers]
  have h3 : ∀ a b, jointLevelAndRxFloor m (farPeers f ρ hρ) c a b u C
      = jointLevelAndRxFloor m f c a b u C := fun a b => by
    unfold jointLevelAndRxFloor remoteLevelFloor hostClearProb v1Cont v2Cont v3Cont
      hostDisturbanceRaw hostDriftOffset
    simp only [farPeers_roundTrip_sender]
    rfl
  unfold endToEndLowerFloor
  rw [h1, h2, h3, effMissedWeightE2E_farPeers]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World H R}
  {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}

/-- **The star end-to-end lower bound**: every compared star solution costs at least the star
end-to-end floor, up to the discretization error of `Compared.end_to_end_lower_bound` and under the
same conditions. -/
theorem Compared.star_end_to_end_lower_bound {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ) (hstar : τ.IsStar m.sender) (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hC : 0 ≤ C_lvl) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u) :
    starEndToEndLowerFloor m f c u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ τ.expectedCost P world lookahead c := by
  rw [tsub_le_iff_right]
  obtain ⟨D, hD, hB⟩ := hW
  refine star_add_le_of_farPeers f (syncWeights c) hR fun ρ hρ => ?_
  choose world' hB' heq using fun ω => exists_builds_farPeers hρ (hD.shaped ω) (hB ω)
  have h := ((Compared.farPeers hτ hstar hρ).end_to_end_lower_bound (C_lvl := C_lvl)
    ⟨D, { hD with }, hB'⟩ hex hR hu0 hu1 hC hpos (by rwa [effMissedWeightE2E_farPeers])).trans
    (add_le_add τ.leastExpectedCost_le_expectedCost le_rfl)
  have hcost : τ.expectedCost P world' lookahead c = τ.expectedCost P world lookahead c :=
    lintegral_congr fun ω => (heq ω).cost_eq lookahead ((hB ω).sender_eq ▸ hstar) c
  rwa [endToEndLowerFloor_farPeers, e2eLevelCap_farPeers, hcost] at h

/-- **The star end-to-end lower bound for coded solutions**
(`Compared.star_end_to_end_lower_bound`). -/
theorem CodedCompared.star_end_to_end_lower_bound {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ) (hstar : τ.IsStar m.sender)
    (hW : Holds m f P world) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u) :
    starEndToEndLowerFloor m f c u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ τ.expectedCost P world lookahead c := by
  rw [tsub_le_iff_right]
  obtain ⟨D, hD, hB⟩ := hW
  refine star_add_le_of_farPeers f (syncWeights c) hR fun ρ hρ => ?_
  choose world' hB' heq using fun ω => exists_builds_farPeers hρ (hD.shaped ω) (hB ω)
  have h := ((CodedCompared.farPeers hτ hstar hρ).end_to_end_lower_bound (C_lvl := C_lvl)
    ⟨D, { hD with }, hB'⟩ hex hR hu0 hu1 hC hpos (by rwa [effMissedWeightE2E_farPeers])).trans
    (add_le_add τ.leastExpectedCost_le_expectedCost le_rfl)
  have hcost : τ.expectedCost P world' lookahead c = τ.expectedCost P world lookahead c :=
    lintegral_congr fun ω => (heq ω).coded_cost_eq lookahead ((hB ω).sender_eq ▸ hstar) c
  rwa [endToEndLowerFloor_farPeers, e2eLevelCap_farPeers, hcost] at h

/-! ## The star solutions of the repository -/

variable (hW : Holds m f P world) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
  (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
  (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
  (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
include hW hex hR hu0 hu1 hC hpos hwM_pos

/-- The star end-to-end lower bound for the fixed-delay baseline
(`Unisono.Solutions.FixedDelay.solution`). -/
theorem fixedDelay_star_end_to_end_lower_bound (p : Unisono.Solutions.FixedDelay.Params H)
    (hp : p.sender = m.sender)
    (hτ : Compared m f lookahead c u Unisono.Solutions.FixedDelay.Payload
      (Unisono.Solutions.FixedDelay.solution p)) :
    starEndToEndLowerFloor m f c u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ (Unisono.Solutions.FixedDelay.solution p : Solution H R _).expectedCost
          P world lookahead c :=
  Compared.star_end_to_end_lower_bound hτ (hp ▸ fixedDelay_isStar p) hW hex hR hu0 hu1 hC hpos
    hwM_pos

/-- The star end-to-end lower bound for the star controller
(`Unisono.Solutions.Controller.solution`). -/
theorem controller_star_end_to_end_lower_bound (p : Unisono.Solutions.FixedDelay.Params H)
    (hp : p.sender = m.sender) (clockEst : Unisono.Solutions.Controller.ClockEstimator)
    (deviceEst : Unisono.Solutions.Controller.DeviceEstimator)
    (levelRule : Unisono.Solutions.Controller.LevelRule H R)
    (hτ : Compared m f lookahead c u Unisono.Solutions.Controller.Payload
      (Unisono.Solutions.Controller.solution p clockEst deviceEst levelRule)) :
    starEndToEndLowerFloor m f c u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ (Unisono.Solutions.Controller.solution p clockEst deviceEst levelRule).expectedCost
          P world lookahead c :=
  Compared.star_end_to_end_lower_bound hτ
    (hp ▸ Unisono.Solutions.Controller.isStar p clockEst deviceEst levelRule)
    hW hex hR hu0 hu1 hC hpos hwM_pos

/-- The star end-to-end lower bound for the combined star controller
(`Unisono.Solutions.Controller.combined`). -/
theorem combined_star_end_to_end_lower_bound (p : Unisono.Solutions.FixedDelay.Params H)
    (hp : p.sender = m.sender) (t : Unisono.Solutions.Controller.TimingSettings)
    (q : Unisono.Solutions.Controller.LevelSettings) (share u_f J : ℝ)
    (hτ : Compared m f lookahead c u Unisono.Solutions.Controller.Payload
      (Unisono.Solutions.Controller.combined p t q share u_f J)) :
    starEndToEndLowerFloor m f c u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ (Unisono.Solutions.Controller.combined p t q share u_f J : Solution H R _).expectedCost
          P world lookahead c :=
  Compared.star_end_to_end_lower_bound hτ
    (hp ▸ Unisono.Solutions.Controller.combined_isStar p t q share u_f J)
    hW hex hR hu0 hu1 hC hpos hwM_pos

/-- The star end-to-end lower bound for the production core without peers
(`Unisono.Solutions.Core.solution`). -/
theorem core_no_peers_star_end_to_end_lower_bound (p : Unisono.Solutions.Core.Params H)
    (N M K : Aeneas.Std.Usize) (hp : p.sender = m.sender) (hno : ∀ h, p.peers h = [])
    (hτ : Compared m f lookahead c u Unisono.Solutions.Core.CoreMsg
      (Unisono.Solutions.Core.solution p N M K)) :
    starEndToEndLowerFloor m f c u C_lvl
        - ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
      ≤ (Unisono.Solutions.Core.solution p N M K : Solution H R _).expectedCost
          P world lookahead c :=
  Compared.star_end_to_end_lower_bound hτ
    (hp ▸ Unisono.Solutions.Core.isStar_of_no_peers p N M K hno)
    hW hex hR hu0 hu1 hC hpos hwM_pos

end EndToEnd

end Unisono.Solutions.Baseline
