/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedAlgorithm
public import Unisono.Solutions.Adaptive.UnifiedInvariants
public import Unisono.Solutions.Adaptive.AlgorithmMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Borel measurability and `UnifiedCompared` membership of `unifiedSolution` on `UnifiedWorld`

Establishes:
1. A generic measurable-world engine (`MeasurableWorld`) turning pointwise Borel measurability of
   world primitives on any measurable space `Ω` together with `CodedMeasurableSolution τ` into
   everywhere Borel measurability of `τ.states`, `τ.plays`, `World.accruedCost`, and `τ.cost`
   (handling time-varying `World.target n` natively with zero exceptional null set).
2. Full Borel measurability of every `unifiedWorld dep` primitive on `UnifiedSpace H R`
   (`unifiedWorld_measurableWorld`).
3. Standard Borel `MeasurableSpace` instances on `DevEst ℝ`, `UnifiedState H R ℝ`, and
   `UnifiedOutcome H R ℝ`, full Borel measurability of `unifiedStepHost`, and
   `unifiedSolution_codedMeasurable`.
4. The complete `UnifiedCompared` membership theorem (`unifiedSolution_unifiedCompared`)
   discharging all five fields (`measurableCost`, `measurableAccrued`, `withinStep`,
   `withinBudget`, `carriesFrames`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory Filter Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld
open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Optimal.ExactLaplacian
open scoped Unisono.Spec.StreamingWorld.RunMeasurable Unisono.Solutions.Adaptive ENNReal NNReal

/-! ## Section 1 — Shared measurability combinators -/

section Combinators

open Unisono.Spec.StreamingWorld.RunMeasurable

private instance instDiscreteListOfCountable {α : Type*} [Countable α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (List α) := by
  refine ⟨fun s => ?_⟩
  have hsing : ∀ l : List α, MeasurableSet ({l} : Set (List α)) := fun l => by
    rw [show ({l} : Set (List α)) = ⋂ k : ℕ, (fun l' : List α => l'[k]?) ⁻¹' {l[k]?} by
      ext l'; simp [List.ext_getElem?_iff]]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_singleton (l[k]?)).preimage (measurable_list_getElem?_const measurable_id k)
  rw [show s = ⋃ l ∈ s, ({l} : Set (List α)) by ext l; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun l _ => hsing l

private theorem measurable_of_comap {α β γ : Type*} {e : α → γ} [MeasurableSpace β]
    [mγ : MeasurableSpace γ] {f : β → α} (hf : Measurable fun x => e (f x)) :
    @Measurable β α _ (MeasurableSpace.comap e mγ) f := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hf

private theorem measurable_prod_sumElim {α₁ α₂ β γ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β] [MeasurableSpace γ]
    {f₁ : β × α₁ → γ} {f₂ : β × α₂ → γ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable fun q : β × (α₁ ⊕ α₂) =>
      Sum.elim (fun a₁ => f₁ (q.1, a₁)) (fun a₂ => f₂ (q.1, a₂)) q.2 := by
  rw [show (fun q : β × (α₁ ⊕ α₂) =>
        Sum.elim (fun a₁ => f₁ (q.1, a₁)) (fun a₂ => f₂ (q.1, a₂)) q.2)
      = (Sum.elim f₁ f₂) ∘ (MeasurableEquiv.prodSumDistrib β α₁ α₂) by
    funext ⟨x, s⟩; cases s <;> rfl]
  exact (h₁.sumElim h₂).comp (MeasurableEquiv.prodSumDistrib β α₁ α₂).measurable

private theorem measurable_const_list_map {ι β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (l : List ι) {g : β → ι → γ} (hg : ∀ a, Measurable fun x => g x a) :
    Measurable fun x => l.map (g x) := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih => simpa only [List.map_cons] using measurable_list_cons (hg a) ih

private theorem measurable_tsum_ennreal {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω => ∑' n, f n ω := by
  have heq : (fun ω => ∑' n, f n ω) = fun ω => ⨆ s : Finset ℕ, ∑ n ∈ s, f n ω :=
    funext fun ω => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hf n

/-- Joint measurability of `∫ u in (a x)..(b x), f (x, u)` for measurable bounds and jointly
measurable integrand. -/
private theorem measurable_intervalIntegral {α : Type*} [MeasurableSpace α]
    {f : α × ℝ → ℝ} {a b : α → ℝ}
    (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => ∫ u in a x..b x, f (x, u) := by
  have hIoc : ∀ {lo hi : α → ℝ}, Measurable lo → Measurable hi →
      Measurable fun x => ∫ u in Set.Ioc (lo x) (hi x), f (x, u) := by
    intro lo hi hlo hhi
    let g : α × ℝ → ℝ := fun q => if lo q.1 < q.2 ∧ q.2 ≤ hi q.1 then f q else 0
    have hg : Measurable g :=
      Measurable.ite
        ((measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hhi.comp measurable_fst)))
        hf measurable_const
    have heq : (fun x => ∫ u in Set.Ioc (lo x) (hi x), f (x, u))
        = fun x => ∫ u, g (x, u) ∂volume := by
      funext x
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; funext u
      by_cases hu : u ∈ Set.Ioc (lo x) (hi x)
      · rw [Set.indicator_of_mem hu]; exact (ite_eq_left hu).symm
      · rw [Set.indicator_of_notMem hu]; exact (ite_eq_right hu).symm
    rw [heq]
    exact hg.stronglyMeasurable.integral_prod_right.measurable
  change Measurable fun x =>
    (∫ u in Set.Ioc (a x) (b x), f (x, u)) - (∫ u in Set.Ioc (b x) (a x), f (x, u))
  exact (hIoc ha hb).sub (hIoc hb ha)

end Combinators

/-! ## Section 2 — Generic measurable-world coded-run engine (`MeasurableWorld`) -/

section GenericCodedRun

open Unisono.Spec.StreamingWorld.RunMeasurable

/-- A family of worlds `world : Ω → World H R` over a fixed known deployment `dep : Deployment H R`
whose clocks, devices, network deliveries, and target latencies are all everywhere Borel
measurable. -/
structure MeasurableWorld {H : Type} {R : ℕ} [DecidableEq H] {Ω : Type*} [MeasurableSpace Ω]
    (dep : Deployment H R) (world : Ω → World H R) : Prop where
  sender_eq : ∀ p, (world p).sender = dep.sender
  host_eq : ∀ p r, (world p).host r = dep.host r
  source_first_eq : ∀ p b, (world p).source.first b = b * dep.devBlockSize none
  speaker_first_eq : ∀ p r b,
    ((world p).speaker r).first b = b * dep.devBlockSize (some (dep.device r))
  clock_read : ∀ h, Measurable fun q : Ω × Time => ((world q.1).clock h).read q.2
  clock_timeAt : ∀ h, Measurable fun q : Ω × ℝ => ((world q.1).clock h).timeAt q.2
  capture : ∀ n, Measurable fun p => (world p).source.capture n
  handed : ∀ b, Measurable fun p => (world p).source.handed b
  source_reported : ∀ b, Measurable fun p => (world p).source.reported b
  source_kept : ∀ b, Measurable fun p => (world p).source.kept b
  target : ∀ n, Measurable fun p => (world p).target n
  out : ∀ r k, Measurable fun p => ((world p).speaker r).out k
  asked : ∀ r b, Measurable fun p => ((world p).speaker r).asked b
  speaker_reported : ∀ r b, Measurable fun p => ((world p).speaker r).reported b
  deliver : ∀ i j,
    Measurable fun q : (Ω × Time) × ℕ => (world q.1.1).network.deliver i j q.1.2 q.2
  reach : ∀ i j,
    Measurable fun q : (Ω × Time) × ℕ => (world q.1.1).network.reach i j q.1.2 q.2

section CodedAccessors

variable {H : Type} {R : ℕ} {Msg : Type} [MeasurableSpace H] [MeasurableSpace Msg]

private theorem measurable_state_mk_gen {β : Type*} [MeasurableSpace β]
    {views : β → H → List (Event H R (Msg × CodedSend))} {handedNext : β → ℕ}
    {askedNext : β → Fin R → ℕ} {inFlight : β → List (InFlight H (Msg × CodedSend))}
    {timers : β → List (Timer H)} {sentCount : β → H → H → ℕ}
    {held : β → H → Finset ℕ} {plays : β → Fin R → ℕ → Option ℝ} {sent : β → List (Sent H)}
    (h1 : Measurable views) (h2 : Measurable handedNext) (h3 : Measurable askedNext)
    (h4 : Measurable inFlight) (h5 : Measurable timers) (h6 : Measurable sentCount)
    (h7 : Measurable held) (h8 : Measurable plays) (h9 : Measurable sent) :
    Measurable fun x => State.mk (views x) (handedNext x) (askedNext x) (inFlight x)
      (timers x) (sentCount x) (held x) (plays x) (sent x) :=
  measurable_of_comap
    (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk (h7.prodMk
      (h8.prodMk h9))))))))

private theorem measurable_inFlight_mk_gen {β : Type*} [MeasurableSpace β]
    {a r : β → Time} {o d : β → H} {c : β → Msg × CodedSend} {fs : β → Finset ℕ}
    (ha : Measurable a) (hr : Measurable r) (ho : Measurable o) (hd : Measurable d)
    (hc : Measurable c) (hfs : Measurable fs) :
    Measurable fun x => InFlight.mk (a x) (r x) (o x) (d x) (c x) (fs x) :=
  measurable_of_comap (ha.prodMk (hr.prodMk (ho.prodMk (hd.prodMk (hc.prodMk hfs)))))

private theorem measurable_timer_mk_gen {β : Type*} [MeasurableSpace β]
    {t : β → Time} {h : β → H} (ht : Measurable t) (hh : Measurable h) :
    Measurable fun x => Timer.mk (t x) (h x) :=
  measurable_of_comap (ht.prodMk hh)

private theorem measurable_sent_mk_gen {β : Type*} [MeasurableSpace β]
    {t : β → Time} {o d : β → H} {fs : β → ℕ}
    (ht : Measurable t) (ho : Measurable o) (hd : Measurable d) (hfs : Measurable fs) :
    Measurable fun x => Sent.mk (t x) (o x) (d x) (fs x) :=
  measurable_of_comap (ht.prodMk (ho.prodMk (hd.prodMk hfs)))

private theorem measurable_event_mk_gen {β : Type*} [MeasurableSpace β]
    {r : β → ℝ} {obs : β → Observation H R (Msg × CodedSend)}
    (hr : Measurable r) (hobs : Measurable obs) :
    Measurable fun x => Event.mk (r x) (obs x) :=
  measurable_of_comap (hr.prodMk hobs)

private theorem measurable_obs_handed_gen {β : Type*} [MeasurableSpace β]
    {fs : β → List (ℕ × ℝ)} {rep : β → ℝ} (hfs : Measurable fs) (hrep : Measurable rep) :
    Measurable fun x => (Observation.handed (fs x) (rep x) : Observation H R (Msg × CodedSend)) :=
  measurable_of_comap (e := RunMeasurable.obsEmbed) (measurable_inl.comp (hfs.prodMk hrep))

private theorem measurable_obs_asked_gen {β : Type*} [MeasurableSpace β]
    {r : β → Fin R} {outs : β → List ℕ} {rep : β → ℝ}
    (hr : Measurable r) (houts : Measurable outs) (hrep : Measurable rep) :
    Measurable fun x =>
      (Observation.asked (r x) (outs x) (rep x) : Observation H R (Msg × CodedSend)) :=
  measurable_of_comap (e := RunMeasurable.obsEmbed)
    (measurable_inr.comp (measurable_inl.comp (hr.prodMk (houts.prodMk hrep))))

private theorem measurable_obs_received_gen {β : Type*} [MeasurableSpace β]
    {i : β → H} {c : β → Msg × CodedSend} {fs : β → Finset ℕ} {st : β → ℝ}
    (hi : Measurable i) (hc : Measurable c) (hfs : Measurable fs) (hst : Measurable st) :
    Measurable fun x =>
      (Observation.received (i x) (c x) (fs x) (st x) : Observation H R (Msg × CodedSend)) :=
  measurable_of_comap (e := RunMeasurable.obsEmbed) (measurable_inr.comp (measurable_inr.comp
    (measurable_inl.comp (hi.prodMk (hc.prodMk (hfs.prodMk hst))))))

private theorem measurable_obs_frames_gen :
    Measurable (Observation.frames (H := H) (R := R) (Msg := Msg × CodedSend)) := by
  have heq : Observation.frames (H := H) (R := R) (Msg := Msg × CodedSend)
      = (Sum.elim (fun p : List (ℕ × ℝ) × ℝ => (p.1.map Prod.fst).toFinset)
          (Sum.elim (fun _ : Fin R × List ℕ × ℝ => (∅ : Finset ℕ))
            (Sum.elim (fun p : H × (Msg × CodedSend) × Finset ℕ × ℝ => p.2.2.1)
              (fun _ : Unit => (∅ : Finset ℕ))))) ∘ RunMeasurable.obsEmbed := by
    funext o; cases o <;> rfl
  rw [heq]
  have h1 : Measurable fun p : List (ℕ × ℝ) × ℝ => (p.1.map Prod.fst).toFinset :=
    (Measurable.of_discrete (f := List.toFinset)).comp
      (measurable_list_map (measurable_fst.comp measurable_snd) measurable_fst)
  exact (Measurable.sumElim h1 (Measurable.sumElim measurable_const
    (Measurable.sumElim (measurable_fst.comp (measurable_snd.comp measurable_snd))
      measurable_const))).comp (comap_measurable _)

private theorem measurable_cst_views :
    Measurable fun st : CodedState H R Msg => st.views :=
  ((comap_measurable _).fst).comp measurable_codedState_toState
private theorem measurable_cst_handedNext :
    Measurable fun st : CodedState H R Msg => st.handedNext :=
  ((comap_measurable _).snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_askedNext :
    Measurable fun st : CodedState H R Msg => st.askedNext :=
  ((comap_measurable _).snd.snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_inFlight :
    Measurable fun st : CodedState H R Msg => st.inFlight :=
  ((comap_measurable _).snd.snd.snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_timers :
    Measurable fun st : CodedState H R Msg => st.timers :=
  ((comap_measurable _).snd.snd.snd.snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_sentCount :
    Measurable fun st : CodedState H R Msg => st.sentCount :=
  ((comap_measurable _).snd.snd.snd.snd.snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_held :
    Measurable fun st : CodedState H R Msg => st.held :=
  ((comap_measurable _).snd.snd.snd.snd.snd.snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_plays :
    Measurable fun st : CodedState H R Msg => st.plays :=
  ((comap_measurable _).snd.snd.snd.snd.snd.snd.snd.fst).comp measurable_codedState_toState
private theorem measurable_cst_sent :
    Measurable fun st : CodedState H R Msg => st.sent :=
  ((comap_measurable _).snd.snd.snd.snd.snd.snd.snd.snd).comp measurable_codedState_toState

private theorem measurable_inFlight_arrival_gen :
    Measurable (InFlight.arrival (H := H) (Msg := Msg × CodedSend)) := (comap_measurable _).fst
private theorem measurable_inFlight_reached_gen :
    Measurable (InFlight.reached (H := H) (Msg := Msg × CodedSend)) := (comap_measurable _).snd.fst
private theorem measurable_inFlight_origin_gen :
    Measurable (InFlight.origin (H := H) (Msg := Msg × CodedSend)) :=
  (comap_measurable _).snd.snd.fst
private theorem measurable_inFlight_dest_gen :
    Measurable (InFlight.destination (H := H) (Msg := Msg × CodedSend)) :=
  (comap_measurable _).snd.snd.snd.fst
private theorem measurable_inFlight_contents_gen :
    Measurable (InFlight.contents (H := H) (Msg := Msg × CodedSend)) :=
  (comap_measurable _).snd.snd.snd.snd.fst
private theorem measurable_timer_time_gen : Measurable (Timer.time (H := H)) :=
  (comap_measurable _).fst
private theorem measurable_timer_host_gen : Measurable (Timer.host (H := H)) :=
  (comap_measurable _).snd

end CodedAccessors

section CodedStepMeas

variable {H : Type} {R : ℕ} {Msg : Type} {Ω : Type*}
  [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace Msg] [MeasurableSpace Ω]

private theorem measurable_codedSendAll_gen {β : Type*} [MeasurableSpace β]
    {dep : Deployment H R} {world : Ω → World H R} (hw : MeasurableWorld dep world) (h : H)
    {p : β → Ω} {st : β → CodedState H R Msg} {t : β → Time} {held : β → Finset ℕ}
    {sends : β → List (H × Msg × CodedSend)}
    (hp : Measurable p) (hst : Measurable st) (ht : Measurable t)
    (hheld : Measurable held) (hsends : Measurable sends) :
    Measurable fun x : β => (st x).sendAll (world (p x)) h (t x) (held x) (sends x) := by
  unfold CodedState.sendAll
  have hauth : Measurable fun q : Finset ℕ × CodedSend => q.2.authorize q.1 :=
    measurable_from_prod_countable_left fun _ => Measurable.of_discrete
  have hper : ∀ j₀ : H, Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
      q.1.2.send (world (p q.1.1)) h (t q.1.1) j₀ q.2.1 (q.2.2.authorize (held q.1.1)) := by
    intro j₀
    unfold CodedState.send
    have hx : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) => q.1.1 :=
      measurable_fst.comp measurable_fst
    have hst' : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) => q.1.2 :=
      measurable_snd.comp measurable_fst
    have hp' := hp.comp hx
    have ht' := ht.comp hx
    have hs' : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        q.2.2.authorize (held q.1.1) :=
      hauth.comp ((hheld.comp hx).prodMk (measurable_snd.comp measurable_snd))
    have hcnt : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        q.1.2.sentCount h j₀ :=
      (measurable_pi_apply j₀).comp ((measurable_pi_apply h).comp
        (measurable_cst_sentCount.comp hst'))
    have hsc : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        Function.update q.1.2.sentCount h
          (Function.update (q.1.2.sentCount h) j₀ (q.1.2.sentCount h j₀ + 1)) :=
      measurable_function_update (measurable_cst_sentCount.comp hst') measurable_const
        (measurable_function_update ((measurable_pi_apply h).comp
          (measurable_cst_sentCount.comp hst')) measurable_const (hcnt.add measurable_const))
    have hdel : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        (world (p q.1.1)).network.deliver h j₀ (t q.1.1) (q.1.2.sentCount h j₀) :=
      (hw.deliver h j₀).comp ((hp'.prodMk ht').prodMk hcnt)
    have hrch : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        (world (p q.1.1)).network.reach h j₀ (t q.1.1) (q.1.2.sentCount h j₀) :=
      (hw.reach h j₀).comp ((hp'.prodMk ht').prodMk hcnt)
    have hinf : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        match (world (p q.1.1)).network.deliver h j₀ (t q.1.1) (q.1.2.sentCount h j₀) with
        | some a => q.1.2.inFlight ++ [InFlight.mk a
            ((world (p q.1.1)).network.reach h j₀ (t q.1.1) (q.1.2.sentCount h j₀))
            h j₀ (q.2.1, q.2.2.authorize (held q.1.1))
            (q.2.2.authorize (held q.1.1)).rawFrames]
        | none => q.1.2.inFlight := by
      have heq : (fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
            match (world (p q.1.1)).network.deliver h j₀ (t q.1.1) (q.1.2.sentCount h j₀) with
            | some a => q.1.2.inFlight ++ [InFlight.mk a
                ((world (p q.1.1)).network.reach h j₀ (t q.1.1) (q.1.2.sentCount h j₀))
                h j₀ (q.2.1, q.2.2.authorize (held q.1.1))
                (q.2.2.authorize (held q.1.1)).rawFrames]
            | none => q.1.2.inFlight)
          = fun q => ((world (p q.1.1)).network.deliver h j₀ (t q.1.1)
              (q.1.2.sentCount h j₀)).elim q.1.2.inFlight fun a => q.1.2.inFlight
                ++ [InFlight.mk a
                    ((world (p q.1.1)).network.reach h j₀ (t q.1.1) (q.1.2.sentCount h j₀))
                    h j₀ (q.2.1, q.2.2.authorize (held q.1.1))
                    (q.2.2.authorize (held q.1.1)).rawFrames] := by
        funext q; cases (world (p q.1.1)).network.deliver h j₀ (t q.1.1) (q.1.2.sentCount h j₀)
        <;> rfl
      rw [heq]
      refine measurable_option_elim (measurable_cst_inFlight.comp hst') ?_ hdel
      exact measurable_list_append (measurable_cst_inFlight.comp (hst'.comp measurable_fst))
        (measurable_list_cons
          (measurable_inFlight_mk_gen measurable_snd (hrch.comp measurable_fst)
            measurable_const measurable_const
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              (hs'.comp measurable_fst))
            ((Measurable.of_discrete (f := CodedSend.rawFrames)).comp (hs'.comp measurable_fst)))
          measurable_const)
    have hsent : Measurable fun q : (β × CodedState H R Msg) × (Msg × CodedSend) =>
        q.1.2.sent ++ [Sent.mk (t q.1.1) h j₀ (q.2.2.authorize (held q.1.1)).cost] :=
      measurable_list_append (measurable_cst_sent.comp hst')
        (measurable_list_cons (measurable_sent_mk_gen ht' measurable_const measurable_const
          ((Measurable.of_discrete (f := CodedSend.cost)).comp hs')) measurable_const)
    exact measurable_codedState_mk
      (measurable_state_mk_gen (measurable_cst_views.comp hst')
        (measurable_cst_handedNext.comp hst') (measurable_cst_askedNext.comp hst') hinf
        (measurable_cst_timers.comp hst') hsc (measurable_cst_held.comp hst')
        (measurable_cst_plays.comp hst') hsent)
      (measurable_codedState_symbols.comp hst')
  have heval : Measurable fun r : ((β × CodedState H R Msg) × (Msg × CodedSend)) × H =>
      r.1.1.2.send (world (p r.1.1.1)) h (t r.1.1.1) r.2 r.1.2.1
        (r.1.2.2.authorize (held r.1.1.1)) :=
    measurable_from_prod_countable_left hper
  have hstep : Measurable fun q : (β × CodedState H R Msg) × (H × Msg × CodedSend) =>
      q.1.2.send (world (p q.1.1)) h (t q.1.1) q.2.1 q.2.2.1 (q.2.2.2.authorize (held q.1.1)) :=
    heval.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))
  exact measurable_list_foldl hstep hst hsends

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_symbolsAfter_gen {β : Type*} [MeasurableSpace β] (h : H)
    {st : β → CodedState H R Msg} {obs : β → Observation H R (Msg × CodedSend)}
    (hst : Measurable st) (hobs : Measurable obs) :
    Measurable fun x => (st x).symbolsAfter h (obs x) := by
  classical
  let symh : β → FecGroup → Finset ℕ := fun x => (st x).symbols h
  have hsymh : Measurable symh := (measurable_pi_apply h).comp
    (measurable_codedState_symbols.comp hst)
  let recBranch : β × (H × (Msg × CodedSend) × Finset ℕ × ℝ) → FecGroup → Finset ℕ := fun q =>
    match q.2.2.1.2 with
    | .raw _ => symh q.1
    | .fec g i => Function.update (symh q.1) g (insert i (symh q.1 g))
  have hrec : Measurable recBranch := by
    have hby : Measurable fun r : (β × (H × (Msg × CodedSend) × Finset ℕ × ℝ)) × CodedSend =>
        match r.2 with
        | .raw _ => symh r.1.1
        | .fec g i => Function.update (symh r.1.1) g (insert i (symh r.1.1 g)) := by
      refine measurable_from_prod_countable_left fun sd => ?_
      cases sd with
      | raw _ => exact hsymh.comp measurable_fst
      | fec g i =>
        exact measurable_function_update (hsymh.comp measurable_fst) measurable_const
          ((Measurable.of_discrete (f := insert i)).comp
            ((measurable_pi_apply g).comp (hsymh.comp measurable_fst)))
    exact hby.comp (measurable_id.prodMk
      (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have heq : (fun x => (st x).symbolsAfter h (obs x))
      = (fun q : β × ((List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ)
            ⊕ (H × (Msg × CodedSend) × Finset ℕ × ℝ) ⊕ Unit) =>
          Sum.elim (fun _ => symh q.1)
            (Sum.elim (fun _ => symh q.1)
              (Sum.elim (fun y => recBranch (q.1, y)) (fun _ => symh q.1))) q.2)
        ∘ fun x => (x, RunMeasurable.obsEmbed (obs x)) := by
    funext x
    cases hox : obs x with
    | handed _ _ => simp [CodedState.symbolsAfter, hox, RunMeasurable.obsEmbed, symh]
    | asked _ _ _ => simp [CodedState.symbolsAfter, hox, RunMeasurable.obsEmbed, symh]
    | received i c fs stp =>
      rcases c with ⟨m, sd⟩
      cases sd <;> simp [CodedState.symbolsAfter, hox, RunMeasurable.obsEmbed, recBranch, symh]
    | timer => simp [CodedState.symbolsAfter, hox, RunMeasurable.obsEmbed, symh]
  rw [heq]
  have hsum : Measurable fun q : β × ((List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ)
      ⊕ (H × (Msg × CodedSend) × Finset ℕ × ℝ) ⊕ Unit) =>
      Sum.elim (fun _ => symh q.1)
        (Sum.elim (fun _ => symh q.1)
          (Sum.elim (fun y => recBranch (q.1, y)) (fun _ => symh q.1))) q.2 :=
    measurable_prod_sumElim (hsymh.comp measurable_fst)
      (measurable_prod_sumElim (hsymh.comp measurable_fst)
        (measurable_prod_sumElim hrec (hsymh.comp measurable_fst)))
  exact hsum.comp (measurable_id.prodMk ((comap_measurable RunMeasurable.obsEmbed).comp hobs))

private theorem measurable_codedHandle_gen {β : Type*} [MeasurableSpace β]
    {dep : Deployment H R} {world : Ω → World H R} (hw : MeasurableWorld dep world)
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ) (lookahead : ℕ+) (h : H)
    {p : β → Ω} {st : β → CodedState H R Msg} {t : β → Time}
    {obs : β → Observation H R (Msg × CodedSend)}
    (hp : Measurable p) (hst : Measurable st) (ht : Measurable t) (hobs : Measurable obs) :
    Measurable fun x => (st x).handle τ (world (p x)) lookahead h (t x) (obs x) := by
  unfold CodedState.handle CodedState.observe
  have hread : Measurable fun x => ((world (p x)).clock h).read (t x) :=
    (hw.clock_read h).comp (hp.prodMk ht)
  have hview : Measurable fun x =>
      (st x).views h ++ [Event.mk (((world (p x)).clock h).read (t x)) (obs x)] :=
    measurable_list_append ((measurable_pi_apply h).comp (measurable_cst_views.comp hst))
      (measurable_list_cons (measurable_event_mk_gen hread hobs) measurable_const)
  have hact : Measurable fun x =>
      τ h ((st x).views h ++ [Event.mk (((world (p x)).clock h).read (t x)) (obs x)]) :=
    (hτ h).comp hview
  have hheld : Measurable fun x => (st x).held h ∪ (obs x).frames :=
    (Measurable.of_discrete (f := fun q : Finset ℕ × Finset ℕ => q.1 ∪ q.2)).comp
      (((measurable_pi_apply h).comp (measurable_cst_held.comp hst)).prodMk
        (measurable_obs_frames_gen.comp hobs))
  have hobsSt : Measurable fun x =>
      ({ st x with
          views := Function.update (st x).views h
            ((st x).views h ++ [Event.mk (((world (p x)).clock h).read (t x)) (obs x)])
          held := Function.update (st x).held h ((st x).held h ∪ (obs x).frames)
          symbols := Function.update (st x).symbols h ((st x).symbolsAfter h (obs x)) } :
        CodedState H R Msg) :=
    measurable_codedState_mk
      (measurable_state_mk_gen
        (measurable_function_update (measurable_cst_views.comp hst) measurable_const hview)
        (measurable_cst_handedNext.comp hst) (measurable_cst_askedNext.comp hst)
        (measurable_cst_inFlight.comp hst) (measurable_cst_timers.comp hst)
        (measurable_cst_sentCount.comp hst)
        (measurable_function_update (measurable_cst_held.comp hst) measurable_const hheld)
        (measurable_cst_plays.comp hst) (measurable_cst_sent.comp hst))
      (measurable_function_update (measurable_codedState_symbols.comp hst) measurable_const
        (measurable_symbolsAfter_gen h hst hobs))
  have hafter := measurable_codedSendAll_gen hw h hp hobsSt ht hheld
    (measurable_codedAction_sends.comp hact)
  have htimers : Measurable fun x =>
      ((st x).observe (world (p x)) h (t x) (obs x) |>.sendAll (world (p x)) h (t x)
        ((st x).held h ∪ (obs x).frames) (τ h ((st x).views h ++ [Event.mk
          (((world (p x)).clock h).read (t x)) (obs x)])).sends).timers
      ++ ((τ h ((st x).views h ++ [Event.mk (((world (p x)).clock h).read (t x)) (obs x)])).timers
          |>.filterMap fun c =>
            if ((world (p x)).clock h).read (t x) < c then
              (((world (p x)).clock h).timeAt c).map fun u => Timer.mk u h
            else none) := by
    refine measurable_list_append (measurable_cst_timers.comp hafter) ?_
    refine measurable_list_filterMap ?_ (measurable_codedAction_timers.comp hact)
    exact Measurable.ite (measurableSet_lt (hread.comp measurable_fst) measurable_snd)
      (measurable_option_map (measurable_timer_mk_gen measurable_snd measurable_const)
        ((hw.clock_timeAt h).comp ((hp.comp measurable_fst).prodMk measurable_snd)))
      measurable_const
  have hplays : Measurable fun x =>
      match obs x with
      | .asked r outputs _ => fun r' k =>
          if r' = r ∧ k ∈ outputs then
            if t x < ((world (p x)).speaker r).out k then
              playable lookahead ((st x).held h ∪ (obs x).frames)
                ((τ h ((st x).views h ++ [Event.mk
                  (((world (p x)).clock h).read (t x)) (obs x)])).plays k)
            else none
          else ((st x).observe (world (p x)) h (t x) (obs x) |>.sendAll (world (p x)) h (t x)
            ((st x).held h ∪ (obs x).frames) (τ h ((st x).views h ++ [Event.mk
              (((world (p x)).clock h).read (t x)) (obs x)])).sends).plays r' k
      | _ => ((st x).observe (world (p x)) h (t x) (obs x) |>.sendAll (world (p x)) h (t x)
          ((st x).held h ∪ (obs x).frames) (τ h ((st x).views h ++ [Event.mk
            (((world (p x)).clock h).read (t x)) (obs x)])).sends).plays := by
    refine measurable_pi_iff.mpr fun r' => measurable_pi_iff.mpr fun k => ?_
    let fallback : β → Option ℝ := fun x =>
      ((st x).observe (world (p x)) h (t x) (obs x) |>.sendAll (world (p x)) h (t x)
        ((st x).held h ∪ (obs x).frames) (τ h ((st x).views h ++ [Event.mk
          (((world (p x)).clock h).read (t x)) (obs x)])).sends).plays r' k
    have hfb : Measurable fallback :=
      (measurable_pi_apply k).comp ((measurable_pi_apply r').comp
        (measurable_cst_plays.comp hafter))
    let askedBranch : β × (Fin R × List ℕ × ℝ) → Option ℝ := fun q =>
      if r' = q.2.1 ∧ k ∈ q.2.2.1 then
        if t q.1 < ((world (p q.1)).speaker r').out k then
          playable lookahead ((st q.1).held h ∪ (obs q.1).frames)
            ((τ h ((st q.1).views h ++ [Event.mk
              (((world (p q.1)).clock h).read (t q.1)) (obs q.1)])).plays k)
        else none
      else fallback q.1
    have hasked : Measurable askedBranch := by
      have hcond : MeasurableSet {q : β × (Fin R × List ℕ × ℝ) | r' = q.2.1 ∧ k ∈ q.2.2.1} := by
        have hdec : Measurable fun q : β × (Fin R × List ℕ × ℝ) =>
            decide (r' = q.2.1 ∧ k ∈ q.2.2.1) :=
          (Measurable.of_discrete (f := fun ro : Fin R × List ℕ => decide (r' = ro.1 ∧ k ∈ ro.2)))
            |>.comp ((measurable_fst.comp measurable_snd).prodMk
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        convert hdec (measurableSet_singleton true) using 1
        ext q; simp
      refine Measurable.ite hcond ?_ (hfb.comp measurable_fst)
      exact Measurable.ite
        (measurableSet_lt (ht.comp measurable_fst) ((hw.out r' k).comp (hp.comp measurable_fst)))
        (measurable_playable lookahead (hheld.comp measurable_fst)
          (((measurable_pi_apply k).comp (measurable_codedAction_plays.comp hact)).comp
            measurable_fst))
        measurable_const
    have heq : (fun x => (match obs x with
          | .asked r outputs _ => fun r'' k'' =>
              if r'' = r ∧ k'' ∈ outputs then
                if t x < ((world (p x)).speaker r).out k'' then
                  playable lookahead ((st x).held h ∪ (obs x).frames)
                    ((τ h ((st x).views h ++ [Event.mk
                      (((world (p x)).clock h).read (t x)) (obs x)])).plays k'')
                else none
              else ((st x).observe (world (p x)) h (t x) (obs x) |>.sendAll (world (p x)) h (t x)
                ((st x).held h ∪ (obs x).frames) (τ h ((st x).views h ++ [Event.mk
                  (((world (p x)).clock h).read (t x)) (obs x)])).sends).plays r'' k''
          | _ => ((st x).observe (world (p x)) h (t x) (obs x) |>.sendAll (world (p x)) h (t x)
              ((st x).held h ∪ (obs x).frames) (τ h ((st x).views h ++ [Event.mk
                (((world (p x)).clock h).read (t x)) (obs x)])).sends).plays) r' k)
        = (fun q : β × ((List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ)
              ⊕ (H × (Msg × CodedSend) × Finset ℕ × ℝ) ⊕ Unit) =>
            Sum.elim (fun _ => fallback q.1)
              (Sum.elim (fun y => askedBranch (q.1, y))
                (Sum.elim (fun _ => fallback q.1) (fun _ => fallback q.1))) q.2)
          ∘ fun x => (x, RunMeasurable.obsEmbed (obs x)) := by
      funext x
      cases hox : obs x with
      | handed _ _ => simp [hox, RunMeasurable.obsEmbed, fallback]
      | asked r outs rep =>
        simp only [Function.comp_apply, hox, RunMeasurable.obsEmbed, Sum.elim_inr, Sum.elim_inl,
          askedBranch]
        by_cases hmem : r' = r ∧ k ∈ outs
        · rcases hmem with ⟨hr', hk⟩
          subst hr'
          simp only [hk, and_self, ↓reduceIte]
        · simp only [hmem, ↓reduceIte, fallback, hox]
      | received _ _ _ _ => simp [hox, RunMeasurable.obsEmbed, fallback]
      | timer => simp [hox, RunMeasurable.obsEmbed, fallback]
    rw [heq]
    have hsum : Measurable fun q : β × ((List (ℕ × ℝ) × ℝ) ⊕ (Fin R × List ℕ × ℝ)
        ⊕ (H × (Msg × CodedSend) × Finset ℕ × ℝ) ⊕ Unit) =>
        Sum.elim (fun _ => fallback q.1)
          (Sum.elim (fun y => askedBranch (q.1, y))
            (Sum.elim (fun _ => fallback q.1) (fun _ => fallback q.1))) q.2 :=
      measurable_prod_sumElim (hfb.comp measurable_fst)
        (measurable_prod_sumElim hasked
          (measurable_prod_sumElim (hfb.comp measurable_fst) (hfb.comp measurable_fst)))
    exact hsum.comp (measurable_id.prodMk ((comap_measurable RunMeasurable.obsEmbed).comp hobs))
  exact measurable_codedState_mk
    (measurable_state_mk_gen (measurable_cst_views.comp hafter)
      (measurable_cst_handedNext.comp hafter) (measurable_cst_askedNext.comp hafter)
      (measurable_cst_inFlight.comp hafter) htimers (measurable_cst_sentCount.comp hafter)
      (measurable_cst_held.comp hafter) hplays (measurable_cst_sent.comp hafter))
    (measurable_codedState_symbols.comp hafter)

omit [DecidableEq H] in
private theorem measurable_codedBrought_gen {β : Type*} [MeasurableSpace β]
    {st : β → CodedState H R Msg} {m : β → InFlight H (Msg × CodedSend)}
    (hst : Measurable st) (hm : Measurable m) :
    Measurable fun x => (st x).brought (m x) := by
  have hby : Measurable fun q : β × (H × CodedSend) =>
      match q.2.2 with
      | .raw F => F
      | .fec g i => g.recovered (insert i ((st q.1).symbols q.2.1 g)) := by
    refine measurable_from_prod_countable_left fun ⟨dst, sd⟩ => ?_
    cases sd with
    | raw F => exact measurable_const
    | fec g i =>
      exact (Measurable.of_discrete (f := fun S => g.recovered (insert i S))).comp
        ((measurable_pi_apply g).comp ((measurable_pi_apply dst).comp
          (measurable_codedState_symbols.comp hst)))
  have hdst : Measurable fun x => (m x).destination := measurable_inFlight_dest_gen.comp hm
  have hsd : Measurable fun x => (m x).contents.2 :=
    (measurable_snd.comp measurable_inFlight_contents_gen).comp hm
  exact hby.comp (measurable_id.prodMk (hdst.prodMk hsd))

omit [Countable H] in
private theorem measurable_codedSchedule {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {st : Ω → CodedState H R Msg} (hst : Measurable st) :
    (Measurable fun p => earliest ((st p).toState.key (world p)) (st p).toState.due) ∧
    Measurable fun q : Ω × Due R => (st q.1).toState.key (world q.1) q.2 := by
  let hIdx : H → ℕ := fun h =>
    if h = dep.sender then 0
    else ((List.finRange R).find? fun r => decide (dep.host r = h)).elim (R + 1) fun r => 1 + r
  have hhIdx : ∀ p h, (world p).hostIndex h = hIdx h := fun p h => by
    unfold World.hostIndex
    simp only [hIdx, hw.sender_eq p, hw.host_eq p]
  have hdue : Measurable fun p => (st p).toState.due := by
    unfold State.due
    have h1 : Measurable fun p => Due.handed (R := R) (st p).handedNext :=
      Measurable.of_discrete.comp (measurable_cst_handedNext.comp hst)
    have h2 : Measurable fun p =>
        (List.finRange R).map fun r => Due.asked r ((st p).askedNext r) :=
      measurable_const_list_map (List.finRange R) fun r =>
        (Measurable.of_discrete (f := Due.asked r)).comp
          ((measurable_pi_apply r).comp (measurable_cst_askedNext.comp hst))
    have h3 : Measurable fun p =>
        (List.range (st p).inFlight.length).map (Due.arrival (R := R)) :=
      (Measurable.of_discrete (f := fun n => (List.range n).map (Due.arrival (R := R)))).comp
        (measurable_list_length (measurable_cst_inFlight.comp hst))
    have h4 : Measurable fun p =>
        (List.range (st p).timers.length).map (Due.timer (R := R)) :=
      (Measurable.of_discrete (f := fun n => (List.range n).map (Due.timer (R := R)))).comp
        (measurable_list_length (measurable_cst_timers.comp hst))
    exact measurable_list_append
      (measurable_list_append (measurable_list_cons h1 h2) h3) h4
  have hkey : Measurable fun q : Ω × Due R => (st q.1).toState.key (world q.1) q.2 := by
    refine measurable_from_prod_countable_left fun e => ?_
    cases e with
    | handed b => exact (hw.handed b).prodMk measurable_const
    | asked r b => exact (hw.asked r b).prodMk measurable_const
    | arrival q =>
      have hget := measurable_list_getElem?_const (measurable_cst_inFlight.comp hst) q
      have ht := measurable_option_getD (g := fun _ => (0 : Time)) measurable_const
        (measurable_option_map (h := fun (_ : Ω) (m : InFlight H (Msg × CodedSend)) => m.arrival)
          (measurable_inFlight_arrival_gen.comp measurable_snd) hget)
      have hrk : Measurable fun p =>
          1 + R + ((st p).inFlight[q]?.map fun m => (world p).hostIndex m.origin).getD 0 := by
        have heq : (fun p =>
              1 + R + ((st p).inFlight[q]?.map fun m => (world p).hostIndex m.origin).getD 0)
            = fun p => 1 + R + ((st p).inFlight[q]?.map fun m => hIdx m.origin).getD 0 := by
          funext p; simp only [hhIdx]
        rw [heq]
        exact measurable_const.add (measurable_option_getD measurable_const
          (measurable_option_map
            (h := fun (_ : Ω) (m : InFlight H (Msg × CodedSend)) => hIdx m.origin)
            ((Measurable.of_discrete (f := hIdx)).comp
              (measurable_inFlight_origin_gen.comp measurable_snd)) hget))
      exact ht.prodMk hrk
    | timer q =>
      have hget := measurable_list_getElem?_const (measurable_cst_timers.comp hst) q
      have ht := measurable_option_getD (g := fun _ => (0 : Time)) measurable_const
        (measurable_option_map (h := fun (_ : Ω) (u : Timer H) => u.time)
          (measurable_timer_time_gen.comp measurable_snd) hget)
      exact ht.prodMk measurable_const
  exact ⟨measurable_earliest hkey hdue, hkey⟩

private theorem measurable_codedStep_gen {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) {st : Ω → CodedState H R Msg} (hst : Measurable st) :
    Measurable fun p => (st p).step τ (world p) lookahead := by
  have hearl := (measurable_codedSchedule hw hst).1
  let dispatch : Ω → Option (Due R) → CodedState H R Msg := fun p e =>
    match e with
    | some (.handed b) =>
        { (st p).handle τ (world p) lookahead (world p).sender ((world p).source.handed b)
            (.handed (((world p).source.brings b).map fun n => (n, (world p).target n))
              ((world p).source.reported b)) with
          handedNext := b + 1 }
    | some (.asked r b) =>
        { (st p).handle τ (world p) lookahead ((world p).host r) (((world p).speaker r).asked b)
            (.asked r (((world p).speaker r).block b) (((world p).speaker r).reported b)) with
          askedNext := Function.update (st p).askedNext r (b + 1) }
    | some (.arrival q) =>
        match (st p).inFlight[q]? with
        | some m => ({ st p with inFlight := (st p).inFlight.eraseIdx q }).handle τ (world p)
            lookahead m.destination m.arrival
            (.received m.origin m.contents ((st p).brought m)
              (((world p).clock m.destination).read m.reached))
        | none => st p
    | some (.timer q) =>
        match (st p).timers[q]? with
        | some u => ({ st p with timers := (st p).timers.eraseIdx q }).handle τ (world p)
            lookahead u.host u.time .timer
        | none => st p
    | none => st p
  have hdisp : ∀ e : Option (Due R), Measurable fun p => dispatch p e := by
    intro e
    cases e with
    | none => exact hst
    | some e =>
      cases e with
      | handed b =>
        dsimp only [dispatch]
        have hblk : ∀ p, (world p).source.block b
            = List.range' (b * dep.devBlockSize none) (dep.devBlockSize none) := fun p => by
          unfold CaptureDevice.block
          rw [hw.source_first_eq p b, hw.source_first_eq p (b + 1)]
          simp only [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
        have hbr : Measurable fun p =>
            ((world p).source.brings b).map fun n => (n, (world p).target n) := by
          have heq : (fun p => ((world p).source.brings b).map fun n => (n, (world p).target n))
              = fun p => if (world p).source.kept b = true then
                  (List.range' (b * dep.devBlockSize none) (dep.devBlockSize none)).map
                    fun n => (n, (world p).target n)
                else [] := by
            funext p; unfold CaptureDevice.brings; rw [hblk p]
            cases (world p).source.kept b <;> rfl
          rw [heq]
          exact Measurable.ite ((measurableSet_singleton true).preimage (hw.source_kept b))
            (measurable_const_list_map _ fun n => measurable_const.prodMk (hw.target n))
            measurable_const
        have hh := measurable_codedHandle_gen hw hτ lookahead dep.sender measurable_id hst
          (hw.handed b) (measurable_obs_handed_gen hbr (hw.source_reported b))
        have hrew : (fun p =>
              { (st p).handle τ (world p) lookahead (world p).sender ((world p).source.handed b)
                  (.handed (((world p).source.brings b).map fun n => (n, (world p).target n))
                    ((world p).source.reported b)) with
                handedNext := b + 1 })
            = fun p =>
              { (st p).handle τ (world p) lookahead dep.sender ((world p).source.handed b)
                  (.handed (((world p).source.brings b).map fun n => (n, (world p).target n))
                    ((world p).source.reported b)) with
                handedNext := b + 1 } := by
          funext p; rw [hw.sender_eq p]
        rw [hrew]
        exact measurable_codedState_mk
          (measurable_state_mk_gen (measurable_cst_views.comp hh) measurable_const
            (measurable_cst_askedNext.comp hh) (measurable_cst_inFlight.comp hh)
            (measurable_cst_timers.comp hh) (measurable_cst_sentCount.comp hh)
            (measurable_cst_held.comp hh) (measurable_cst_plays.comp hh)
            (measurable_cst_sent.comp hh))
          (measurable_codedState_symbols.comp hh)
      | asked r b =>
        dsimp only [dispatch]
        have hblk : ∀ p, ((world p).speaker r).block b
            = List.range' (b * dep.devBlockSize (some (dep.device r)))
                (dep.devBlockSize (some (dep.device r))) := fun p => by
          unfold PlaybackDevice.block
          rw [hw.speaker_first_eq p r b, hw.speaker_first_eq p r (b + 1)]
          simp only [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
        have hrew : (fun p =>
              { (st p).handle τ (world p) lookahead ((world p).host r)
                  (((world p).speaker r).asked b)
                  (.asked r (((world p).speaker r).block b) (((world p).speaker r).reported b)) with
                askedNext := Function.update (st p).askedNext r (b + 1) })
            = fun p =>
              { (st p).handle τ (world p) lookahead (dep.host r) (((world p).speaker r).asked b)
                  (.asked r (List.range' (b * dep.devBlockSize (some (dep.device r)))
                      (dep.devBlockSize (some (dep.device r))))
                    (((world p).speaker r).reported b)) with
                askedNext := Function.update (st p).askedNext r (b + 1) } := by
          funext p; rw [hw.host_eq p r, hblk p]
        rw [hrew]
        have hh := measurable_codedHandle_gen hw hτ lookahead (dep.host r) measurable_id hst
          (hw.asked r b) (measurable_obs_asked_gen (measurable_const (a := r))
            (measurable_const (a := List.range' (b * dep.devBlockSize (some (dep.device r)))
              (dep.devBlockSize (some (dep.device r)))))
            (hw.speaker_reported r b))
        exact measurable_codedState_mk
          (measurable_state_mk_gen (measurable_cst_views.comp hh)
            (measurable_cst_handedNext.comp hh)
            (measurable_function_update (measurable_cst_askedNext.comp hst) measurable_const
              measurable_const)
            (measurable_cst_inFlight.comp hh) (measurable_cst_timers.comp hh)
            (measurable_cst_sentCount.comp hh) (measurable_cst_held.comp hh)
            (measurable_cst_plays.comp hh) (measurable_cst_sent.comp hh))
          (measurable_codedState_symbols.comp hh)
      | arrival q =>
        dsimp only [dispatch]
        have hget := measurable_list_getElem?_const (measurable_cst_inFlight.comp hst) q
        let st' : Ω → CodedState H R Msg := fun p =>
          { st p with inFlight := (st p).inFlight.eraseIdx q }
        have hst' : Measurable st' :=
          measurable_codedState_mk
            (measurable_state_mk_gen (measurable_cst_views.comp hst)
              (measurable_cst_handedNext.comp hst) (measurable_cst_askedNext.comp hst)
              (measurable_list_eraseIdx (measurable_cst_inFlight.comp hst) measurable_const)
              (measurable_cst_timers.comp hst) (measurable_cst_sentCount.comp hst)
              (measurable_cst_held.comp hst) (measurable_cst_plays.comp hst)
              (measurable_cst_sent.comp hst))
            (measurable_codedState_symbols.comp hst)
        let fArr : Ω → InFlight H (Msg × CodedSend) → CodedState H R Msg := fun p m =>
          (st' p).handle τ (world p) lookahead m.destination m.arrival
            (.received m.origin m.contents ((st p).brought m)
              (((world p).clock m.destination).read m.reached))
        have hfArr : Measurable (Function.uncurry fArr) := by
          have hper : ∀ h₀ : H, Measurable fun r : Ω × InFlight H (Msg × CodedSend) =>
              (st' r.1).handle τ (world r.1) lookahead h₀ r.2.arrival
                (.received r.2.origin r.2.contents ((st r.1).brought r.2)
                  (((world r.1).clock h₀).read r.2.reached)) := fun h₀ =>
            measurable_codedHandle_gen hw hτ lookahead h₀ measurable_fst (hst'.comp measurable_fst)
              (measurable_inFlight_arrival_gen.comp measurable_snd)
              (measurable_obs_received_gen
                (measurable_inFlight_origin_gen.comp measurable_snd)
                (measurable_inFlight_contents_gen.comp measurable_snd)
                (measurable_codedBrought_gen (hst.comp measurable_fst) measurable_snd)
                ((hw.clock_read h₀).comp (measurable_fst.prodMk
                  (measurable_inFlight_reached_gen.comp measurable_snd))))
          have heval : Measurable fun r : (Ω × InFlight H (Msg × CodedSend)) × H =>
              (st' r.1.1).handle τ (world r.1.1) lookahead r.2 r.1.2.arrival
                (.received r.1.2.origin r.1.2.contents ((st r.1.1).brought r.1.2)
                  (((world r.1.1).clock r.2).read r.1.2.reached)) :=
            measurable_from_prod_countable_left hper
          exact heval.comp (measurable_id.prodMk
            (measurable_inFlight_dest_gen.comp measurable_snd))
        have heq : (fun p => match (st p).inFlight[q]? with
              | some m => (st' p).handle τ (world p) lookahead m.destination m.arrival
                  (.received m.origin m.contents ((st p).brought m)
                    (((world p).clock m.destination).read m.reached))
              | none => st p)
            = fun p => ((st p).inFlight[q]?).elim (st p) (fArr p) := by
          funext p; cases (st p).inFlight[q]? <;> rfl
        rw [heq]
        exact measurable_option_elim hst hfArr hget
      | timer q =>
        dsimp only [dispatch]
        have hget := measurable_list_getElem?_const (measurable_cst_timers.comp hst) q
        let st' : Ω → CodedState H R Msg := fun p =>
          { st p with timers := (st p).timers.eraseIdx q }
        have hst' : Measurable st' :=
          measurable_codedState_mk
            (measurable_state_mk_gen (measurable_cst_views.comp hst)
              (measurable_cst_handedNext.comp hst) (measurable_cst_askedNext.comp hst)
              (measurable_cst_inFlight.comp hst)
              (measurable_list_eraseIdx (measurable_cst_timers.comp hst) measurable_const)
              (measurable_cst_sentCount.comp hst) (measurable_cst_held.comp hst)
              (measurable_cst_plays.comp hst) (measurable_cst_sent.comp hst))
            (measurable_codedState_symbols.comp hst)
        let fTim : Ω → Timer H → CodedState H R Msg := fun p u =>
          (st' p).handle τ (world p) lookahead u.host u.time .timer
        have hfTim : Measurable (Function.uncurry fTim) := by
          have hper : ∀ h₀ : H, Measurable fun r : Ω × Timer H =>
              (st' r.1).handle τ (world r.1) lookahead h₀ r.2.time .timer := fun h₀ =>
            measurable_codedHandle_gen hw hτ lookahead h₀ measurable_fst (hst'.comp measurable_fst)
              (measurable_timer_time_gen.comp measurable_snd) measurable_const
          have heval : Measurable fun r : (Ω × Timer H) × H =>
              (st' r.1.1).handle τ (world r.1.1) lookahead r.2 r.1.2.time .timer :=
            measurable_from_prod_countable_left hper
          exact heval.comp (measurable_id.prodMk (measurable_timer_host_gen.comp measurable_snd))
        have heq : (fun p => match (st p).timers[q]? with
              | some u => (st' p).handle τ (world p) lookahead u.host u.time .timer
              | none => st p)
            = fun p => ((st p).timers[q]?).elim (st p) (fTim p) := by
          funext p; cases (st p).timers[q]? <;> rfl
        rw [heq]
        exact measurable_option_elim hst hfTim hget
  have heval : Measurable fun q : Ω × Option (Due R) => dispatch q.1 q.2 :=
    measurable_from_prod_countable_left hdisp
  exact heval.comp (measurable_id.prodMk hearl)

/-- **Stepwise coded run measurability** for any `MeasurableWorld` and any
`CodedMeasurableSolution`. -/
theorem measurable_codedStates_of_world {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) (n : ℕ) :
    Measurable fun p => τ.states (world p) lookahead n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_codedStep_gen hw hτ lookahead ih

/-- Packet decisions use the true event time of the scheduled step. -/
theorem measurable_codedEventTime_of_world {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) (n : ℕ) :
    Measurable fun p => τ.eventTime (world p) lookahead n := by
  let st := fun p => τ.states (world p) lookahead n
  obtain ⟨he, hk⟩ := measurable_codedSchedule hw (measurable_codedStates_of_world hw hτ lookahead n)
  convert measurable_option_elim (g := fun _ => (0 : Time))
    (h := fun p d => ((st p).toState.key (world p) d).1) measurable_const hk.fst he using 1
  funext p
  unfold CodedSolution.eventTime st
  cases earliest ((τ.states (world p) lookahead n).toState.key (world p))
    (τ.states (world p) lookahead n).toState.due <;> rfl

/-- **Everywhere playback measurability** for any `MeasurableWorld` and any
`CodedMeasurableSolution`: produces measurable `(S, G)` matching `τ.plays (world p) lookahead`
at every single outcome `p : Ω`. -/
theorem measurable_codedPlays_of_world {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) :
    ∃ (S : Fin R → ℕ → Set Ω) (G : Fin R → ℕ → Ω → ℝ),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧
      ∀ p r k, τ.plays (world p) lookahead r k = playsSG S G p r k := by
  classical
  let askedEv : Fin R → ℕ → ℕ → Set Ω := fun r k n =>
    {p | k < (τ.states (world p) lookahead n).askedNext r * dep.devBlockSize (some (dep.device r))}
  have hasked_m : ∀ r k n, MeasurableSet (askedEv r k n) := fun r k n =>
    measurableSet_lt measurable_const
      (((measurable_pi_apply r).comp
        (measurable_cst_askedNext.comp
          (measurable_codedStates_of_world hw hτ lookahead n))).mul_const _)
  let firstStep : Fin R → ℕ → ℕ → Set Ω := fun r k n =>
    askedEv r k n ∩ ⋂ j < n, (askedEv r k j)ᶜ
  have hfirst_m : ∀ r k n, MeasurableSet (firstStep r k n) := fun r k n =>
    (hasked_m r k n).inter
      (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hasked_m r k j).compl)
  let playsAt : Fin R → ℕ → ℕ → Ω → Option ℝ := fun r k n p =>
    (τ.states (world p) lookahead n).plays r k
  have hplaysAt_m : ∀ r k n, Measurable (playsAt r k n) := fun r k n =>
    (measurable_pi_apply k).comp ((measurable_pi_apply r).comp
      (measurable_cst_plays.comp (measurable_codedStates_of_world hw hτ lookahead n)))
  let S : Fin R → ℕ → Set Ω := fun r k =>
    ⋃ n : ℕ, firstStep r k n ∩ {p | (playsAt r k n p).isSome}
  let G : Fin R → ℕ → Ω → ℝ := fun r k p =>
    limsup (fun N : ℕ => ∑ n ∈ Finset.range N,
      if p ∈ firstStep r k n then (playsAt r k n p).getD 0 else 0) atTop
  have hSm : ∀ r k, MeasurableSet (S r k) := fun r k =>
    MeasurableSet.iUnion fun n =>
      (hfirst_m r k n).inter (measurableSet_option_isSome (hplaysAt_m r k n))
  have hGm : ∀ r k, Measurable (G r k) := fun r k =>
    Measurable.limsup fun N => Finset.measurable_sum (Finset.range N) fun n _ =>
      Measurable.ite (hfirst_m r k n)
        (measurable_option_getD measurable_const (hplaysAt_m r k n)) measurable_const
  refine ⟨S, G, hSm, hGm, fun p r k => ?_⟩
  unfold CodedSolution.plays playsSG
  have hfirst_eq : ∀ n, ((world p).speaker r).first ((τ.states (world p) lookahead n).askedNext r)
      = (τ.states (world p) lookahead n).askedNext r * dep.devBlockSize (some (dep.device r)) :=
    fun n => hw.speaker_first_eq p r _
  by_cases hex : ∃ n, k < ((world p).speaker r).first ((τ.states (world p) lookahead n).askedNext r)
  · rw [dite_eq_left hex]
    set n₀ := Nat.find hex
    have hn₀_mem : p ∈ firstStep r k n₀ := by
      refine ⟨?_, Set.mem_iInter₂.mpr fun j hj hja => ?_⟩
      · change k < (τ.states (world p) lookahead n₀).askedNext r
            * dep.devBlockSize (some (dep.device r))
        rw [← hfirst_eq n₀]; exact Nat.find_spec hex
      · exact Nat.find_min hex hj (by rw [hfirst_eq j]; exact hja)
    have hn₀_uniq : ∀ n, p ∈ firstStep r k n ↔ n = n₀ := fun n => by
      constructor
      · intro hn
        rcases lt_trichotomy n n₀ with hlt | rfl | hgt
        · exact absurd hn.1 (Set.mem_iInter₂.mp hn₀_mem.2 n hlt)
        · rfl
        · exact absurd hn₀_mem.1 (Set.mem_iInter₂.mp hn.2 n₀ hgt)
      · rintro rfl; exact hn₀_mem
    have hG_eq : G r k p = (playsAt r k n₀ p).getD 0 := by
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ n ∈ Finset.range N, if p ∈ firstStep r k n then (playsAt r k n p).getD 0 else 0)
            = (playsAt r k n₀ p).getD 0 := by
        filter_upwards [eventually_ge_atTop (n₀ + 1)] with N hN
        rw [Finset.sum_eq_single n₀]
        · rw [ite_eq_left hn₀_mem]
        · intro b _ hne; exact ite_eq_right (fun hb => hne ((hn₀_uniq b).mp hb))
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq
    have hS_iff : p ∈ S r k ↔ (playsAt r k n₀ p).isSome := by
      simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨n, hn, hs⟩ => (hn₀_uniq n).mp hn ▸ hs, fun hs => ⟨n₀, hn₀_mem, hs⟩⟩
    cases hp0 : playsAt r k n₀ p with
    | none =>
      have hnotS : p ∉ S r k := by rw [hS_iff, hp0]; simp
      rw [ite_eq_right hnotS]; exact hp0
    | some y =>
      have hS : p ∈ S r k := by rw [hS_iff, hp0]; simp
      rw [ite_eq_left hS, hG_eq, hp0]; exact hp0
  · rw [dite_eq_right hex]
    have hnotS : p ∉ S r k := by
      simp only [S, Set.mem_iUnion, Set.mem_inter_iff, not_exists, not_and]
      intro n hn _
      exact hex ⟨n, by rw [hfirst_eq n]; exact hn.1⟩
    rw [ite_eq_right hnotS]

end CodedStepMeas

section AccruedAndCostMeas

variable {H : Type} {R : ℕ} {Ω : Type*} [DecidableEq H] [MeasurableSpace Ω]

private theorem measurableSet_playsCont_gen {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    MeasurableSet {p : Ω | PlaysContinuously (playsSG S G p r) k} := by
  have heq : {p : Ω | PlaysContinuously (playsSG S G p r) k}
      = S r k ∩ S r (k + 1) ∩ {p | G r k p < G r (k + 1) p}
        ∩ {p | G r (k + 1) p < G r k p + 2} := by
    ext p; simp only [PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2⟩
      by_cases h1' : p ∈ S r k <;> by_cases h2' : p ∈ S r (k + 1) <;> simp_all
    · rintro ⟨⟨⟨h1', h2'⟩, h1⟩, h2⟩
      exact ⟨G r k p, G r (k + 1) p, by simp [h1'], by simp [h2'], h1, h2⟩
  rw [heq]
  exact (((hS r k).inter (hS r (k + 1))).inter (measurableSet_lt (hG r k) (hG r (k + 1)))).inter
    (measurableSet_lt (hG r (k + 1)) ((hG r k).add measurable_const))

private theorem measurable_playTime_gen {out : Ω → Fin R → ℕ → Time}
    {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hout : ∀ r k, Measurable fun p => out p r k)
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (n : ℕ) :
    MeasurableSet {p : Ω | (Spec.playTime (out p r) (playsSG S G p r) n).isSome}
    ∧ Measurable fun p : Ω => (Spec.playTime (out p r) (playsSG S G p r) n).getD 0 := by
  classical
  let cov : ℕ → Set Ω := fun k => {p | Covers (playsSG S G p r) k n}
  have hcov : ∀ k, MeasurableSet (cov k) := fun k => by
    have heq : cov k = {p | PlaysContinuously (playsSG S G p r) k}
        ∩ {p | G r k p ≤ (n : ℝ)} ∩ {p | (n : ℝ) ≤ G r (k + 1) p} := by
      ext p
      simp only [cov, Covers, PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hx, hy, h1, h2, h3, h4⟩
        by_cases h1' : p ∈ S r k <;> by_cases h2' : p ∈ S r (k + 1) <;> simp_all
      · rintro ⟨⟨⟨x, y, hx, hy, h1, h2⟩, h3⟩, h4⟩
        by_cases h1' : p ∈ S r k <;> by_cases h2' : p ∈ S r (k + 1) <;> simp_all
    rw [heq]
    exact ((measurableSet_playsCont_gen hS hG r k).inter
      (measurableSet_le (hG r k) measurable_const)).inter
      (measurableSet_le measurable_const (hG r (k + 1)))
  let firstSet : ℕ → Set Ω := fun k => cov k ∩ ⋂ j < k, (cov j)ᶜ
  have hfirst : ∀ k, MeasurableSet (firstSet k) := fun k =>
    (hcov k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hcov j).compl)
  let valAt : ℕ → Ω → ℝ := fun k p =>
    out p r k + ((n : ℝ) - G r k p) / (G r (k + 1) p - G r k p) * (out p r (k + 1) - out p r k)
  have hval : ∀ k, Measurable (valAt k) := fun k =>
    (hout r k).add (((measurable_const.sub (hG r k)).div ((hG r (k + 1)).sub (hG r k))).mul
      ((hout r (k + 1)).sub (hout r k)))
  have hpt : ∀ p,
      ((Spec.playTime (out p r) (playsSG S G p r) n).isSome ↔ ∃ k, p ∈ firstSet k)
      ∧ (Spec.playTime (out p r) (playsSG S G p r) n).getD 0
          = limsup (fun N : ℕ =>
              ∑ k ∈ Finset.range N, if p ∈ firstSet k then valAt k p else 0) atTop := by
    intro p
    by_cases hex : ∃ k, Covers (playsSG S G p r) k n
    · set k₀ := Nat.find hex
      have hk₀ : Covers (playsSG S G p r) k₀ n := Nat.find_spec hex
      have hmin : ∀ j < k₀, ¬ Covers (playsSG S G p r) j n := fun j hj => Nat.find_min hex hj
      obtain ⟨x, y, hx, hy, h1, h2, h3, h4⟩ := hk₀
      have hmem₀ : p ∈ firstSet k₀ := ⟨⟨x, y, hx, hy, h1, h2, h3, h4⟩, by simpa [cov] using hmin⟩
      have huniq : ∀ k, p ∈ firstSet k ↔ k = k₀ := fun k => by
        constructor
        · rintro ⟨hk, hkmin⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmin k hlt hk
          · exact (Set.mem_iInter₂.mp hkmin k₀ hgt) ⟨x, y, hx, hy, h1, h2, h3, h4⟩
        · rintro rfl; exact hmem₀
      have hSk₀ : p ∈ S r k₀ := by by_contra h; simp [playsSG, h] at hx
      have hSk₁ : p ∈ S r (k₀ + 1) := by by_contra h; simp [playsSG, h] at hy
      have hxG : G r k₀ p = x := by simpa [playsSG, hSk₀] using hx
      have hyG : G r (k₀ + 1) p = y := by simpa [playsSG, hSk₁] using hy
      have hpt0 : Spec.playTime (out p r) (playsSG S G p r) n = some (valAt k₀ p) := by
        unfold Spec.playTime; rw [dite_eq_left hex]
        change (match playsSG S G p r k₀, playsSG S G p r (k₀ + 1) with
          | some x, some y =>
              some (out p r k₀ + (n - x) / (y - x) * (out p r (k₀ + 1) - out p r k₀))
          | _, _ => none) = some (valAt k₀ p)
        rw [hx, hy, ← hxG, ← hyG]
      refine ⟨by simp [hpt0]; exact ⟨k₀, hmem₀⟩, ?_⟩
      rw [hpt0, Option.getD_some]
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ k ∈ Finset.range N, if p ∈ firstSet k then valAt k p else 0) = valAt k₀ p := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hmem₀]
        · intro k _ hne; rw [ite_eq_right (mt (huniq k).mp hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq.symm
    · have hpt0 : Spec.playTime (out p r) (playsSG S G p r) n = none := by
        unfold Spec.playTime; rw [dite_eq_right hex]
      have hno : ∀ k, p ∉ firstSet k := fun k ⟨hk, _⟩ => hex ⟨k, hk⟩
      refine ⟨by simp [hpt0]; exact hno, ?_⟩
      rw [hpt0, Option.getD_none]
      have hzero : (fun N : ℕ => ∑ k ∈ Finset.range N, if p ∈ firstSet k then valAt k p else 0)
          = fun _ => 0 := funext fun N => Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)
      rw [hzero]; exact tendsto_const_nhds.limsup_eq.symm
  refine ⟨?_, ?_⟩
  · have hset : {p : Ω | (Spec.playTime (out p r) (playsSG S G p r) n).isSome}
        = ⋃ k, firstSet k := by
      ext p; exact (hpt p).1.trans Set.mem_iUnion.symm
    rw [hset]; exact MeasurableSet.iUnion hfirst
  · have hfun : (fun p => (Spec.playTime (out p r) (playsSG S G p r) n).getD 0)
        = fun p => limsup (fun N : ℕ =>
            ∑ k ∈ Finset.range N, if p ∈ firstSet k then valAt k p else 0) atTop :=
      funext fun p => (hpt p).2
    rw [hfun]
    exact Measurable.limsup fun N => Finset.measurable_sum _ fun k _ =>
      Measurable.ite (hfirst k) (hval k) measurable_const

private theorem measurable_missedAt_gen {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun p : Ω => (missedAt (playsSG S G p r) k : ℝ≥0∞) := by
  classical
  let lastSet : ℕ → Set Ω := fun j => S r j ∩ ⋂ i ∈ Finset.Ioo j k, (S r i)ᶜ
  have hlast : ∀ j, MeasurableSet (lastSet j) := fun j =>
    (hS r j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hS r i).compl)
  let missWith : ℕ → Ω → ℝ≥0∞ := fun j p =>
    (((⌊G r k p - G r j p - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat
      + ⌊1 - (G r k p - G r j p)⌋.toNat : ℕ) : ℝ≥0∞)
  have hmiss : ∀ j, Measurable (missWith j) := fun j => by
    have hd : Measurable fun p => G r k p - G r j p := (hG r k).sub (hG r j)
    have h1 : Measurable fun p => (⌊G r k p - G r j p - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        ((Int.measurable_floor.comp (hd.sub measurable_const)).sub measurable_const)
    have h2 : Measurable fun p => ⌊1 - (G r k p - G r j p)⌋.toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (Int.measurable_floor.comp (measurable_const.sub hd))
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (h1.add h2)
  have heq : (fun p : Ω => (missedAt (playsSG S G p r) k : ℝ≥0∞))
      = fun p => if p ∈ S r k then
          ∑ j ∈ Finset.range k, if p ∈ lastSet j then missWith j p else 0
        else 1 := by
    funext p; unfold missedAt
    by_cases hSk : p ∈ S r k
    · rw [ite_eq_left hSk, show playsSG S G p r k = some (G r k p) by simp [playsSG, hSk]]
      dsimp only
      by_cases hex : ∃ j < k, (playsSG S G p r j).isSome
      · rw [ite_eq_left hex]
        set j₀ := Nat.findGreatest (fun j => (playsSG S G p r j).isSome) (k - 1)
        obtain ⟨j₁, hj₁, hj₁s⟩ := hex
        have hj₀_le : j₀ ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hj₀_lt : j₀ < k := by omega
        have hj₀_some : (playsSG S G p r j₀).isSome :=
          Nat.findGreatest_spec (P := fun j => (playsSG S G p r j).isSome)
            (m := j₁) (by omega) hj₁s
        have hSj₀ : p ∈ S r j₀ := by by_contra h; simp [playsSG, h] at hj₀_some
        have hmem₀ : p ∈ lastSet j₀ := by
          refine ⟨hSj₀, Set.mem_iInter₂.mpr fun i hi hSi => ?_⟩
          rw [Finset.mem_Ioo] at hi
          have his : (playsSG S G p r i).isSome := by simp [playsSG, hSi]
          have hle := Nat.le_findGreatest (P := fun j => (playsSG S G p r j).isSome)
            (n := k - 1) (by omega) his
          omega
        have huniq : ∀ j ∈ Finset.range k, p ∈ lastSet j → j = j₀ := fun j hj hlj => by
          rw [Finset.mem_range] at hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (Set.mem_iInter₂.mp hlj.2 j₀ (Finset.mem_Ioo.mpr ⟨hlt, hj₀_lt⟩)) hSj₀
          · have hjs : (playsSG S G p r j).isSome := by simp [playsSG, hlj.1]
            have hle := Nat.le_findGreatest (P := fun i => (playsSG S G p r i).isSome)
              (n := k - 1) (by omega) hjs
            omega
        rw [show playsSG S G p r j₀ = some (G r j₀ p) by simp [playsSG, hSj₀],
          Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
        · intro j hj hne; rw [ite_eq_right (fun h => hne (huniq j hj h))]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      · rw [ite_eq_right hex, Nat.cast_zero]
        symm
        exact Finset.sum_eq_zero fun j hj => ite_eq_right fun hlj =>
          hex ⟨j, Finset.mem_range.mp hj, by simp [playsSG, hlj.1]⟩
    · rw [ite_eq_right hSk, show playsSG S G p r k = none by simp [playsSG, hSk]]; simp
  rw [heq]
  exact Measurable.ite (hS r k)
    (Finset.measurable_sum _ fun j _ => Measurable.ite (hlast j) (hmiss j) measurable_const)
    measurable_const

private theorem measurable_roughness_gen {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun p : Ω => (world p).roughnessCost (playsSG S G p) r k := by
  classical
  have hcont : ∀ j, MeasurableSet {p : Ω | PlaysContinuously (playsSG S G p r) j} :=
    fun j => measurableSet_playsCont_gen hS hG r j
  have hcap_at : ∀ j, Measurable fun p : Ω => (world p).captured (G r j p) := fun j => by
    unfold World.captured
    have hfl : Measurable fun p => ⌊G r j p⌋₊ := Nat.measurable_floor.comp (hG r j)
    have hcapS : ∀ s : ℕ, Measurable fun p => (world p).source.capture (⌊G r j p⌋₊ + s) := fun s =>
      (measurable_from_prod_countable_left
        (f := fun q : Ω × ℕ => (world q.1).source.capture (q.2 + s))
        fun n => hw.capture (n + s)).comp (measurable_id.prodMk hfl)
    have hc0 : Measurable fun p => (world p).source.capture ⌊G r j p⌋₊ := by simpa using hcapS 0
    exact hc0.add (((hG r j).sub (Measurable.of_discrete.comp hfl)).mul ((hcapS 1).sub hc0))
  let spd : ℕ → Ω → ℝ := fun j p =>
    ((world p).captured (G r (j + 1) p) - (world p).captured (G r j p))
      / (((world p).speaker r).out (j + 1) - ((world p).speaker r).out j)
  have hspd : ∀ j, Measurable (spd j) := fun j =>
    ((hcap_at (j + 1)).sub (hcap_at j)).div ((hw.out r (j + 1)).sub (hw.out r j))
  have hspd_eq : ∀ p j, PlaysContinuously (playsSG S G p r) j →
      (world p).speed (playsSG S G p) r j = some (spd j p) := by
    intro p j ⟨x, y, hx, hy, h1, h2⟩
    have hSj : p ∈ S r j := by by_contra h; simp [playsSG, h] at hx
    have hSj1 : p ∈ S r (j + 1) := by by_contra h; simp [playsSG, h] at hy
    have hxG : G r j p = x := by simpa [playsSG, hSj] using hx
    have hyG : G r (j + 1) p = y := by simpa [playsSG, hSj1] using hy
    unfold World.speed; rw [hx, hy]; dsimp only
    rw [ite_eq_left ⟨h1, h2⟩, ← hxG, ← hyG]
  have heq : (fun p => (world p).roughnessCost (playsSG S G p) r k)
      = fun p => if PlaysContinuously (playsSG S G p r) k then
          ∑' j : ℕ,
            if k < j ∧ PlaysContinuously (playsSG S G p r) j
                ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G p r) i then
              ENNReal.ofReal ((spd j p - spd k p) ^ 2
                / ((((world p).speaker r).out j + ((world p).speaker r).out (j + 1)
                    - ((world p).speaker r).out k - ((world p).speaker r).out (k + 1)) / 2))
            else 0
        else 0 := by
    funext p; unfold World.roughnessCost
    by_cases hck : PlaysContinuously (playsSG S G p r) k
    · rw [ite_eq_left hck, hspd_eq p k hck]; unfold nextContinuous
      by_cases hex : ∃ j, k < j ∧ PlaysContinuously (playsSG S G p r) j
      · rw [dite_eq_left hex]
        set j₀ := Nat.find hex
        have hj₀ := Nat.find_spec hex
        have hmin : ∀ i, k < i → i < j₀ → ¬ PlaysContinuously (playsSG S G p r) i :=
          fun i h1 h2 hc => Nat.find_min hex h2 ⟨h1, hc⟩
        dsimp only; rw [hspd_eq p j₀ hj₀.2]; dsimp only
        rw [tsum_eq_single j₀]
        · rw [ite_eq_left ⟨hj₀.1, hj₀.2, hmin⟩]
        · intro j hne
          refine ite_eq_right fun ⟨h1, h2, h3⟩ => ?_
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex hlt ⟨h1, h2⟩
          · exact h3 j₀ hj₀.1 hgt hj₀.2
      · rw [dite_eq_right hex]; dsimp only; symm
        exact tsum_eq_zero_iff.mpr fun j => ite_eq_right fun ⟨h1, h2, _⟩ => hex ⟨j, h1, h2⟩
    · rw [ite_eq_right hck]
      have hnone : (world p).speed (playsSG S G p) r k = none := by
        unfold World.speed
        cases h1 : playsSG S G p r k with
        | none => rfl
        | some x =>
          cases h2 : playsSG S G p r (k + 1) with
          | none => rfl
          | some y =>
            dsimp only
            exact ite_eq_right fun ⟨a, b⟩ => hck ⟨x, y, h1, h2, a, b⟩
      rw [hnone]
  rw [heq]
  refine Measurable.ite (hcont k) (measurable_tsum_ennreal fun j => ?_) measurable_const
  have hcond : MeasurableSet {p : Ω | k < j ∧ PlaysContinuously (playsSG S G p r) j
      ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G p r) i} := by
    by_cases hkj : k < j
    · have hs : {p : Ω | k < j ∧ PlaysContinuously (playsSG S G p r) j
            ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G p r) i}
          = {p | PlaysContinuously (playsSG S G p r) j}
            ∩ ⋂ i ∈ Finset.Ioo k j, {p | PlaysContinuously (playsSG S G p r) i}ᶜ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_Ioo,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, fun i ⟨a, b⟩ => h2 i a b⟩,
          fun ⟨h1, h2⟩ => ⟨hkj, h1, fun i a b => h2 i ⟨a, b⟩⟩⟩
      rw [hs]
      exact (hcont j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hcont i).compl)
    · rw [show {p : Ω | k < j ∧ PlaysContinuously (playsSG S G p r) j
          ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G p r) i} = ∅ by
        ext p; simp [hkj]]
      exact MeasurableSet.empty
  exact Measurable.ite hcond (ENNReal.measurable_ofReal.comp
    ((((hspd j).sub (hspd k)).pow_const 2).div
      (((((hw.out r j).add (hw.out r (j + 1))).sub (hw.out r k)).sub
        (hw.out r (k + 1))).div_const 2)))
    measurable_const

private theorem measurable_syncCost_gen {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (n : ℕ) :
    Measurable fun p : Ω => (world p).syncCost (playsSG S G p) n := by
  have hpt := fun r => measurable_playTime_gen (out := fun p r k => ((world p).speaker r).out k)
    hw.out hS hG r n
  unfold World.syncCost World.pairCost World.playTime
  refine measurable_const.mul (Finset.measurable_sum _ fun pr _ => ?_)
  have hm : Measurable fun p =>
      if p ∈ {p | (Spec.playTime ((world p).speaker pr.1).out (playsSG S G p pr.1) n).isSome}
          ∩ {p | (Spec.playTime ((world p).speaker pr.2).out (playsSG S G p pr.2) n).isSome} then
        ENNReal.ofReal (((Spec.playTime ((world p).speaker pr.1).out (playsSG S G p pr.1) n).getD 0
          - (Spec.playTime ((world p).speaker pr.2).out (playsSG S G p pr.2) n).getD 0) ^ 2)
      else 0 :=
    Measurable.ite ((hpt pr.1).1.inter (hpt pr.2).1)
      (ENNReal.measurable_ofReal.comp (((hpt pr.1).2.sub (hpt pr.2).2).pow_const 2))
      measurable_const
  convert hm using 1; funext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hopt : ∀ o₁ o₂ : Option Time,
      (match o₁, o₂ with | some t₁, some t₂ => ENNReal.ofReal ((t₁ - t₂) ^ 2) | _, _ => 0)
        = if o₁.isSome ∧ o₂.isSome then ENNReal.ofReal ((o₁.getD 0 - o₂.getD 0) ^ 2) else 0 :=
    fun o₁ o₂ => by cases o₁ <;> cases o₂ <;> simp
  exact hopt _ _

private theorem measurable_latencyCost_gen {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (n : ℕ) :
    Measurable fun p : Ω => (world p).latencyCost (playsSG S G p) n := by
  have hpt := fun r => measurable_playTime_gen (out := fun p r k => ((world p).speaker r).out k)
    hw.out hS hG r n
  unfold World.latencyCost World.latencyAt World.latency World.playTime
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
  have hm : Measurable fun p =>
      if p ∈ {p | (Spec.playTime ((world p).speaker r).out (playsSG S G p r) n).isSome} then
        ENNReal.ofReal ((Spec.playTime ((world p).speaker r).out (playsSG S G p r) n).getD 0
          - (world p).source.capture n)
      else 0 :=
    Measurable.ite (hpt r).1
      (ENNReal.measurable_ofReal.comp ((hpt r).2.sub (hw.capture n))) measurable_const
  convert hm using 1; funext p
  simp only [Set.mem_ofPred_eq]
  have hopt : ∀ o : Option Time,
      (match o.map (· - (world p).source.capture n) with | some l => ENNReal.ofReal l | none => 0)
        = if o.isSome then ENNReal.ofReal (o.getD 0 - (world p).source.capture n) else 0 :=
    fun o => by cases o <;> simp
  exact hopt _

private theorem measurable_trackingCost_gen {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (n : ℕ) :
    Measurable fun p : Ω => (world p).trackingCost (playsSG S G p) n := by
  have hpt := fun r => measurable_playTime_gen (out := fun p r k => ((world p).speaker r).out k)
    hw.out hS hG r n
  unfold World.trackingCost World.trackingAt World.latency World.playTime
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
  have hm : Measurable fun p =>
      if p ∈ {p | (Spec.playTime ((world p).speaker r).out (playsSG S G p r) n).isSome} then
        ENNReal.ofReal (((Spec.playTime ((world p).speaker r).out (playsSG S G p r) n).getD 0
          - (world p).source.capture n - (world p).target n) ^ 2)
      else 0 :=
    Measurable.ite (hpt r).1
      (ENNReal.measurable_ofReal.comp
        ((((hpt r).2.sub (hw.capture n)).sub (hw.target n)).pow_const 2))
      measurable_const
  convert hm using 1; funext p
  simp only [Set.mem_ofPred_eq]
  have hopt : ∀ o : Option Time,
      (match o.map (· - (world p).source.capture n) with
        | some l => ENNReal.ofReal ((l - (world p).target n) ^ 2) | none => 0)
        = if o.isSome then ENNReal.ofReal ((o.getD 0 - (world p).source.capture n
            - (world p).target n) ^ 2) else 0 :=
    fun o => by cases o <;> simp
  exact hopt _

/-- **Joint finite-horizon accrued-cost measurability** for any `MeasurableWorld` (including
time-varying `World.target n`) and any measurable playback `(S, G)`. -/
theorem measurable_accruedCost_of_SG {dep : Deployment H R} {world : Ω → World H R}
    (hw : MeasurableWorld dep world) (c : Weights)
    {S : Fin R → ℕ → Set Ω} {G : Fin R → ℕ → Ω → ℝ}
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) :
    Measurable fun q : Time × Ω => (world q.2).accruedCost (playsSG S G q.2) c q.1 := by
  have hframes : ∀ {cost : Ω → ℕ → ℝ≥0∞}, (∀ n, Measurable fun p => cost p n) →
      Measurable fun q : Time × Ω => (world q.2).accruedFrames (cost q.2) q.1 := by
    intro cost hc
    unfold World.accruedFrames
    exact measurable_tsum_ennreal fun n =>
      Measurable.ite (measurableSet_lt ((hw.capture n).comp measurable_snd) measurable_fst)
        (((hc n).comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp
            (((hw.capture (n + 1)).sub (hw.capture n)).comp measurable_snd)))
        measurable_const
  have houts : ∀ {cost : Ω → Fin R → ℕ → ℝ≥0∞}, (∀ r k, Measurable fun p => cost p r k) →
      Measurable fun q : Time × Ω => (world q.2).accruedOutputs (cost q.2) q.1 := by
    intro cost hc
    unfold World.accruedOutputs
    exact measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      measurable_tsum_ennreal fun k =>
        Measurable.ite (measurableSet_lt ((hw.out r k).comp measurable_snd) measurable_fst)
          ((hc r k).comp measurable_snd) measurable_const)
  have hdisc : ∀ r k, Measurable fun p => (discontinuityAt (playsSG S G p r) k : ℝ≥0∞) := by
    intro r k
    classical
    have heq : (fun p => (discontinuityAt (playsSG S G p r) k : ℝ≥0∞))
        = fun p => if p ∈ S r k ∩ {p | PlaysContinuously (playsSG S G p r) k}ᶜ then 1 else 0 := by
      funext p; unfold discontinuityAt
      by_cases h1 : p ∈ S r k
      · by_cases h2 : PlaysContinuously (playsSG S G p r) k <;> simp [playsSG, h1, h2]
      · simp [playsSG, h1]
    rw [heq]
    exact Measurable.ite ((hS r k).inter (measurableSet_playsCont_gen hS hG r k).compl)
      measurable_const measurable_const
  have h1 : Measurable fun q : Time × Ω =>
      (c.sync : ℝ≥0∞) * (world q.2).accruedFrames ((world q.2).syncCost (playsSG S G q.2)) q.1 :=
    measurable_const.mul (hframes (measurable_syncCost_gen hw hS hG))
  have h2 : Measurable fun q : Time × Ω =>
      (c.latency : ℝ≥0∞)
        * (world q.2).accruedFrames ((world q.2).latencyCost (playsSG S G q.2)) q.1 :=
    measurable_const.mul (hframes (measurable_latencyCost_gen hw hS hG))
  have h3 : Measurable fun q : Time × Ω =>
      (c.tracking : ℝ≥0∞)
        * (world q.2).accruedFrames ((world q.2).trackingCost (playsSG S G q.2)) q.1 :=
    measurable_const.mul (hframes (measurable_trackingCost_gen hw hS hG))
  have h4 : Measurable fun q : Time × Ω =>
      (c.roughness : ℝ≥0∞)
        * (world q.2).accruedOutputs ((world q.2).roughnessCost (playsSG S G q.2)) q.1 :=
    measurable_const.mul (houts (measurable_roughness_gen hw hS hG))
  have h5 : Measurable fun q : Time × Ω =>
      (c.missed : ℝ≥0∞)
        * (world q.2).accruedOutputs (fun r k => (missedAt (playsSG S G q.2 r) k : ℝ≥0∞)) q.1 :=
    measurable_const.mul (houts (measurable_missedAt_gen hS hG))
  have h6 : Measurable fun q : Time × Ω =>
      (c.discontinuities : ℝ≥0∞)
        * (world q.2).accruedOutputs
            (fun r k => (discontinuityAt (playsSG S G q.2 r) k : ℝ≥0∞)) q.1 :=
    measurable_const.mul (houts hdisc)
  unfold World.accruedCost
  exact ((((h1.add h2).add h3).add h4).add h5).add h6

private theorem measurable_longRun_of_monotone {acc : Ω → Time → ℝ≥0∞}
    (hmono : ∀ p, Monotone (acc p)) (hmeas : ∀ T : Time, Measurable fun p => acc p T) :
    Measurable fun p => longRun (acc p) := by
  have heq : (fun p => longRun (acc p))
      = fun p => limsup (fun n : ℕ => acc p (n : ℝ) / ENNReal.ofReal (n : ℝ)) atTop :=
    funext fun p => longRun_eq_nat (hmono p)
  rw [heq]
  exact Measurable.limsup fun n => (hmeas (n : ℝ)).div_const _

/-- **Everywhere joint finite-horizon accrued-cost measurability** for any `MeasurableWorld` and
any `CodedMeasurableSolution`. -/
theorem measurable_accruedCost_joint_of_world {Msg : Type}
    [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg]
    {dep : Deployment H R} {world : Ω → World H R} (hw : MeasurableWorld dep world)
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) (c : Weights) :
    Measurable fun q : Time × Ω =>
      (world q.2).accruedCost (τ.plays (world q.2) lookahead) c q.1 := by
  obtain ⟨S, G, hS, hG, hSG⟩ := measurable_codedPlays_of_world hw hτ lookahead
  have hpeq : ∀ p, τ.plays (world p) lookahead = playsSG S G p := fun p =>
    funext fun r => funext fun k => hSG p r k
  have heq : (fun q : Time × Ω => (world q.2).accruedCost (τ.plays (world q.2) lookahead) c q.1)
      = fun q => (world q.2).accruedCost (playsSG S G q.2) c q.1 :=
    funext fun ⟨T, p⟩ => congrArg (fun pl => (world p).accruedCost pl c T) (hpeq p)
  rw [heq]
  exact measurable_accruedCost_of_SG hw c hS hG

private theorem measurable_fixed_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    Measurable fun b => f (a, b) :=
  hf.comp (measurable_const.prodMk measurable_id)

/-- **Everywhere fixed-horizon accrued-cost measurability** for any `MeasurableWorld` and any
`CodedMeasurableSolution`. -/
theorem measurable_accruedCost_of_world {Msg : Type}
    [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg]
    {dep : Deployment H R} {world : Ω → World H R} (hw : MeasurableWorld dep world)
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) (c : Weights) (T : Time) :
    Measurable fun p => (world p).accruedCost (τ.plays (world p) lookahead) c T :=
  measurable_fixed_fst (f := fun q : Time × Ω =>
      (world q.2).accruedCost (τ.plays (world q.2) lookahead) c q.1)
    (measurable_accruedCost_joint_of_world hw hτ lookahead c) T

/-- **Everywhere long-run cost measurability** for any `MeasurableWorld` and any
`CodedMeasurableSolution`. -/
theorem measurable_cost_of_world {Msg : Type}
    [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] [MeasurableSpace Msg]
    {dep : Deployment H R} {world : Ω → World H R} (hw : MeasurableWorld dep world)
    {τ : CodedSolution H R Msg} (hτ : CodedMeasurableSolution τ)
    (lookahead : ℕ+) (c : Weights) :
    Measurable fun p => τ.cost (world p) lookahead c := by
  have hacc := measurable_accruedCost_of_world hw hτ lookahead c
  have hcost_eq : (fun p => τ.cost (world p) lookahead c)
      = fun p => longRun ((world p).accruedCost (τ.plays (world p) lookahead) c) :=
    funext fun _ => rfl
  rw [hcost_eq]
  exact measurable_longRun_of_monotone (fun p => World.accruedCost_monotone _ _ _) hacc

end AccruedAndCostMeas

end GenericCodedRun

/-! ## Section 3 — Measurability of `unifiedWorld dep` primitives -/

section UnifiedWorldMeas

open Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec.GenerativeWorld (Cells pausedPath pausedPath_zero pausedPath_monotone
  pausedPath_rightContinuous measurable_pausedPath Tame backlog isBacklog_backlog
  valueAfter valueAfter_eq measurable_valueAfter backlogM backlogM_eq measurable_backlogM
  handledAt)
open Unisono.Spec.StreamingWorld (continuous_tanh invMonoM invMonoM_eq measurable_invMonoM
  fifoMax clockAdvance_tendsto_atTop_of_bdd clockAdvance_tendsto_atBot_of_bdd)

section ProcessHelpers

private theorem measurable_pausedPath_pi : Measurable pausedPath :=
  measurable_pi_iff.mpr measurable_pausedPath

private theorem measurable_pausedPath_uncurry :
    Measurable fun p : Cells × Time => pausedPath p.1 p.2 := by
  have heq : (fun p : Cells × Time => pausedPath p.1 p.2)
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2)
        ∘ fun p : Cells × Time => (pausedPath p.1, p.2) :=
    funext fun ⟨ω, t⟩ => (valueAfter_eq (pausedPath_rightContinuous ω t)).symm
  rw [heq]
  exact measurable_valueAfter.comp ((measurable_pausedPath_pi.comp measurable_fst).prodMk
    measurable_snd)

private theorem measurable_stationaryPath_uncurry :
    Measurable fun p : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 p.1 p.2 := by
  have heq : (fun p : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 p.1 p.2)
      = (fun q : (Time → ℝ) × ℝ => valueAfter q.1 q.2)
        ∘ fun p : (ℝ≥0 → ℝ) × Time => (stationaryPath 1 1 p.1, p.2) :=
    funext fun ⟨y, t⟩ => (valueAfter_eq ((continuous_stationaryPath 1 1 y).continuousWithinAt)).symm
  rw [heq]
  exact measurable_valueAfter.comp
    (((measurable_stationaryPath 1 1).comp measurable_fst).prodMk measurable_snd)

private theorem measurable_extractHyperCoord {H : Type} {R : ℕ} (c : HyperCoord H R) :
    Measurable (extractHyperCoord c) := by
  cases c <;> first
    | exact measurable_pausedPath_pi
    | exact measurable_stationaryPath 1 1
    | exact measurable_id

theorem measurable_extractHyper {H : Type} {R : ℕ} :
    Measurable (extractHyper (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c => (measurable_extractHyperCoord c).comp (measurable_pi_apply c)

private theorem measurable_extractDynCoord {H : Type} {R : ℕ} (c : DynCoord H R) :
    Measurable (extractDynCoord c) := by
  cases c <;> first
    | exact measurable_pausedPath_pi
    | exact measurable_stationaryPath 1 1
    | exact measurable_id

theorem measurable_extractDyn {H : Type} {R : ℕ} :
    Measurable (extractDyn (H := H) (R := R)) :=
  measurable_pi_iff.mpr fun c => (measurable_extractDynCoord c).comp (measurable_pi_apply c)

private theorem measurable_real_tanh : Measurable Real.tanh := continuous_tanh.measurable

private theorem measurable_logNorm {β : Type*} [MeasurableSpace β] {μ σ g : β → ℝ}
    (hμ : Measurable μ) (hσ : Measurable σ) (hg : Measurable g) :
    Measurable fun x => PathSample.logNorm (μ x) (σ x) (g x) :=
  Real.measurable_exp.comp (hμ.add (hσ.mul hg))

private theorem measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {h : β × γ → δ} {f : α → β} {g : α → γ}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => h (f x, g x) :=
  hh.comp (hf.prodMk hg)

private theorem measurable_scaledBand_comp {β : Type*} [MeasurableSpace β]
    {ν τ t : β → ℝ} {Z : β → Time → ℝ}
    (hν : Measurable ν) (hτ : Measurable τ) (ht : Measurable t)
    (hZ : Measurable fun q : β × Time => Z q.1 q.2) :
    Measurable fun x => scaledBand (ν x) (τ x) (Z x) (t x) := by
  unfold scaledBand StreamingWorld.smoothBand
  refine (hν.div hτ).mul (measurable_intervalIntegral
    (f := fun q : β × ℝ => Real.tanh (Z q.1 (q.2 / τ q.1)))
    (a := fun x => t x - τ x) (b := t) ?_ (ht.sub hτ) ht)
  exact measurable_real_tanh.comp
    (measurable_comp_prod hZ measurable_fst (measurable_snd.div (hτ.comp measurable_fst)))

private theorem measurable_clockAdvance_comp {β : Type*} [MeasurableSpace β]
    {ρ : β → Time → ℝ} {t : β → Time}
    (hρ : Measurable fun q : β × Time => ρ q.1 q.2) (ht : Measurable t) :
    Measurable fun x => clockAdvance (ρ x) (t x) := by
  unfold clockAdvance
  exact measurable_intervalIntegral (Real.measurable_exp.comp hρ) measurable_const ht

private theorem measurable_clockAdvanceTime_comp {β : Type*} [MeasurableSpace β]
    {ρ : β → Time → ℝ} {y : β → ℝ}
    (hρ : Measurable fun q : β × Time => ρ q.1 q.2) (hy : Measurable y)
    (hcont : ∀ x, Continuous (ρ x))
    (htop : ∀ x, Tendsto (clockAdvance (ρ x)) atTop atTop)
    (hbot : ∀ x, Tendsto (clockAdvance (ρ x)) atBot atBot) :
    Measurable fun x => clockAdvanceTime (ρ x) (y x) := by
  have heq : (fun x => clockAdvanceTime (ρ x) (y x))
      = fun x => invMonoM (clockAdvance (ρ x)) (y x) := by
    funext x
    have hsurj := clockAdvance_surjective (hcont x) (htop x) (hbot x)
    exact (invMonoM_eq (clockAdvance_strictMono (hcont x))
      (clockAdvance_clockAdvanceTime hsurj (y x))).symm
  rw [heq]
  exact measurable_invMonoM (fun q => measurable_clockAdvance_comp hρ measurable_const) hy

private theorem measurable_regimeIdx_comp {β : Type*} [MeasurableSpace β]
    {sw : β → Time → ℝ} {lam t : β → ℝ}
    (hsw : Measurable fun q : β × Time => sw q.1 q.2)
    (hlam : Measurable lam) (ht : Measurable t) :
    Measurable fun x => regimeIdx (sw x) (lam x) (t x) :=
  Int.measurable_floor.comp (hsw.comp (measurable_id.prodMk (hlam.mul ht)))

private theorem measurable_cumIntensity_comp {β : Type*} [MeasurableSpace β]
    {sw : β → Time → ℝ} {lam t : β → ℝ} {rate : β → ℤ → ℝ}
    (hsw : Measurable fun q : β × Time => sw q.1 q.2) (hlam : Measurable lam)
    (hrate : ∀ m : ℤ, Measurable fun x => rate x m) (ht : Measurable t) :
    Measurable fun x => cumIntensity (sw x) (lam x) (rate x) (t x) := by
  unfold cumIntensity
  refine measurable_intervalIntegral
    (f := fun q : β × ℝ => rate q.1 (regimeIdx (sw q.1) (lam q.1) q.2))
    (a := fun _ => (0 : ℝ)) (b := t) ?_ measurable_const ht
  have heval : Measurable fun q : β × ℤ => rate q.1 q.2 :=
    measurable_from_prod_countable_left hrate
  have hidx : Measurable fun q : β × Time => regimeIdx (sw q.1) (lam q.1) q.2 :=
    measurable_regimeIdx_comp
      (measurable_comp_prod hsw (measurable_fst.comp measurable_fst) measurable_snd)
      (hlam.comp measurable_fst) measurable_snd
  exact measurable_comp_prod heval measurable_fst hidx

private theorem measurable_regimeCumIntensity_comp {β : Type*} [MeasurableSpace β]
    {sw : β → Time → ℝ} {lam t : β → ℝ} {pr : β → ℤ → Time → ℝ} (m : ℤ)
    (hsw : Measurable fun q : β × Time => sw q.1 q.2) (hlam : Measurable lam)
    (hpr : Measurable fun q : β × Time => pr q.1 m q.2) (ht : Measurable t) :
    Measurable fun x => regimeCumIntensity (sw x) (lam x) (pr x) m (t x) := by
  unfold regimeCumIntensity
  refine measurable_intervalIntegral
    (f := fun q : β × ℝ => if regimeIdx (sw q.1) (lam q.1) q.2 = m then pr q.1 m q.2 else 0)
    (a := fun _ => (0 : ℝ)) (b := t) ?_ measurable_const ht
  have hidx : Measurable fun q : β × Time => regimeIdx (sw q.1) (lam q.1) q.2 :=
    measurable_regimeIdx_comp
      (measurable_comp_prod hsw (measurable_fst.comp measurable_fst) measurable_snd)
      (hlam.comp measurable_fst) measurable_snd
  exact Measurable.ite (hidx (measurableSet_singleton m)) hpr measurable_const

private theorem continuousWithinAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {A : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) A t) :
    ContinuousWithinAt (fun u => ∑ i ∈ s, f i u) A t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u :=
      funext fun u => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem switchedCoxRaw_rightContinuous {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswr : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (hp₁r : ∀ m u, ContinuousWithinAt (path₁ m) (Set.Ici u) u)
    (hp₂r : ∀ m u, ContinuousWithinAt (path₂ m) (Set.Ici u) u) (t : Time) :
    ContinuousWithinAt (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂)
      (Set.Ici t) t := by
  let m₀ : ℤ := regimeIdx sw lamSw t
  have hmul_t : Tendsto (fun u => lamSw * u) (𝓝[Set.Ici t] t)
      (𝓝[Set.Ici (lamSw * t)] (lamSw * t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u hu => mul_le_mul_of_nonneg_left hu hlam)
  have hev_lt : ∀ᶠ u in 𝓝[Set.Ici t] t, sw (lamSw * u) < (m₀ : ℝ) + 1 :=
    hmul_t.eventually
      ((hswr (lamSw * t)).tendsto.eventually (Iio_mem_nhds (Int.lt_floor_add_one _)))
  have hev_eq : ∀ᶠ u in 𝓝[Set.Ici t] t, regimeIdx sw lamSw u = m₀ := by
    filter_upwards [hev_lt, self_mem_nhdsWithin] with u hlt hu
    have hge : (m₀ : ℝ) ≤ sw (lamSw * u) :=
      (Int.floor_le (sw (lamSw * t))).trans (hswm (mul_le_mul_of_nonneg_left hu hlam))
    exact Int.floor_eq_iff.mpr ⟨hge, hlt⟩
  let S : Finset ℤ := Finset.Icc (min 0 m₀) (max 0 m₀)
  have hev_sum : switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂
      =ᶠ[𝓝[Set.Ici t] t] fun u => ∑ m ∈ S,
        (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m u)
          + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m u)) :=
    hev_eq.mono fun u hu => switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂
      hp₁0 hp₂0 (by rw [hu])
  have hsum_rc : ContinuousWithinAt (fun u => ∑ m ∈ S,
        (mean₁ m * path₁ m (regimeCumIntensity sw lamSw rate₁ m u)
          + mean₂ m * path₂ m (regimeCumIntensity sw lamSw rate₂ m u))) (Set.Ici t) t := by
    refine continuousWithinAt_finset_sum' S fun m _ => ContinuousWithinAt.add ?_ ?_
    · have hrc₁ : Continuous (regimeCumIntensity sw lamSw rate₁ m) :=
        intervalIntegral.continuous_primitive
          (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)) 0
      have hmrc₁ : Monotone (regimeCumIntensity sw lamSw rate₁ m) :=
        regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
      exact continuousWithinAt_const.mul
        ((hp₁r m _).comp hrc₁.continuousWithinAt fun u hu => hmrc₁ hu)
    · have hrc₂ : Continuous (regimeCumIntensity sw lamSw rate₂ m) :=
        intervalIntegral.continuous_primitive
          (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)) 0
      have hmrc₂ : Monotone (regimeCumIntensity sw lamSw rate₂ m) :=
        regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
      exact continuousWithinAt_const.mul
        ((hp₂r m _).comp hrc₂.continuousWithinAt fun u hu => hmrc₂ hu)
  exact hsum_rc.congr_of_eventuallyEq hev_sum
    (switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0 Finset.Subset.rfl)

private theorem switchedCox_rightContinuous {sw : Time → ℝ}
    (hsw0 : sw 0 = 0) (hswm : Monotone sw) (hswr : ∀ u, ContinuousWithinAt sw (Set.Ici u) u)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    (hp₁r : ∀ m u, ContinuousWithinAt (path₁ m) (Set.Ici u) u)
    (hp₂r : ∀ m u, ContinuousWithinAt (path₂ m) (Set.Ici u) u) (t : Time) :
    ContinuousWithinAt (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂)
      (Set.Ici t) t := by
  unfold switchedCox; dsimp only
  split_ifs
  · exact switchedCoxRaw_rightContinuous hsw0 hswm hswr hlam hcont₁ hcont₂ hnn₁ hnn₂
      hbdd₁ hbdd₂ hp₁0 hp₂0 hp₁r hp₂r t
  · exact continuousWithinAt_const

private theorem measurable_switchedCox_of_regular {β : Type*} [MeasurableSpace β]
    {sw : β → Time → ℝ} {lam : β → ℝ}
    {rate₁ rate₂ : β → ℤ → Time → ℝ} {mean₁ mean₂ : β → ℤ → ℝ}
    {path₁ path₂ : β → ℤ → Time → ℝ} {M₁ M₂ : β → ℤ → ℝ}
    (hsw : Measurable fun q : β × Time => sw q.1 q.2) (hlam : Measurable lam)
    (hr₁ : ∀ m, Measurable fun q : β × Time => rate₁ q.1 m q.2)
    (hr₂ : ∀ m, Measurable fun q : β × Time => rate₂ q.1 m q.2)
    (hm₁ : ∀ m, Measurable fun x => mean₁ x m) (hm₂ : ∀ m, Measurable fun x => mean₂ x m)
    (hp₁ : ∀ m, Measurable fun q : β × Time => path₁ q.1 m q.2)
    (hp₂ : ∀ m, Measurable fun q : β × Time => path₂ q.1 m q.2)
    (hsw0 : ∀ x, sw x 0 = 0) (hswm : ∀ x, Monotone (sw x))
    (hswr : ∀ x u, ContinuousWithinAt (sw x) (Set.Ici u) u)
    (hlam0 : ∀ x, 0 ≤ lam x)
    (hcont₁ : ∀ x m, Continuous (rate₁ x m)) (hcont₂ : ∀ x m, Continuous (rate₂ x m))
    (hnn₁ : ∀ x m u, 0 ≤ rate₁ x m u) (hnn₂ : ∀ x m u, 0 ≤ rate₂ x m u)
    (hbdd₁ : ∀ x m u, rate₁ x m u ≤ M₁ x m) (hbdd₂ : ∀ x m u, rate₂ x m u ≤ M₂ x m)
    (hmn₁ : ∀ x m, 0 ≤ mean₁ x m) (hmn₂ : ∀ x m, 0 ≤ mean₂ x m)
    (hp₁0 : ∀ x m, path₁ x m 0 = 0) (hp₂0 : ∀ x m, path₂ x m 0 = 0)
    (hp₁m : ∀ x m, Monotone (path₁ x m)) (hp₂m : ∀ x m, Monotone (path₂ x m))
    (hp₁r : ∀ x m u, ContinuousWithinAt (path₁ x m) (Set.Ici u) u)
    (hp₂r : ∀ x m u, ContinuousWithinAt (path₂ x m) (Set.Ici u) u) :
    Measurable (fun x => switchedCox (sw x) (lam x) (rate₁ x) (rate₂ x)
      (mean₁ x) (mean₂ x) (path₁ x) (path₂ x))
    ∧ ∀ x t, ContinuousWithinAt
        (switchedCox (sw x) (lam x) (rate₁ x) (rate₂ x) (mean₁ x) (mean₂ x) (path₁ x) (path₂ x))
        (Set.Ici t) t := by
  let raw : β → Time → ℝ := fun x =>
    switchedCoxRaw (sw x) (lam x) (rate₁ x) (rate₂ x) (mean₁ x) (mean₂ x) (path₁ x) (path₂ x)
  have hraw_at : ∀ t : Time, Measurable fun x => raw x t := fun t => by
    have hsum : ∀ k : ℤ, Measurable fun x =>
        ∑ m ∈ Finset.Icc (min 0 k) (max 0 k),
          (mean₁ x m * path₁ x m (regimeCumIntensity (sw x) (lam x) (rate₁ x) m t)
            + mean₂ x m * path₂ x m (regimeCumIntensity (sw x) (lam x) (rate₂ x) m t)) := fun k =>
      Finset.measurable_sum _ fun m _ =>
        ((hm₁ m).mul (measurable_comp_prod (hp₁ m) measurable_id
            (measurable_regimeCumIntensity_comp m hsw hlam (hr₁ m)
              (measurable_const (a := t))))).add
          ((hm₂ m).mul (measurable_comp_prod (hp₂ m) measurable_id
            (measurable_regimeCumIntensity_comp m hsw hlam (hr₂ m)
              (measurable_const (a := t)))))
    have heval : Measurable fun q : β × ℤ =>
        ∑ m ∈ Finset.Icc (min 0 q.2) (max 0 q.2),
          (mean₁ q.1 m * path₁ q.1 m (regimeCumIntensity (sw q.1) (lam q.1) (rate₁ q.1) m t)
            + mean₂ q.1 m * path₂ q.1 m (regimeCumIntensity (sw q.1) (lam q.1) (rate₂ q.1) m t)) :=
      measurable_from_prod_countable_left hsum
    exact measurable_comp_prod heval measurable_id
      (measurable_regimeIdx_comp hsw hlam (measurable_const (a := t)))
  have htame : MeasurableSet {x : β | Tame (raw x)} := by
    have heq : {x : β | Tame (raw x)}
        = ⋃ B : ℕ, ⋂ n : ℕ, {x : β | raw x 0 - raw x (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
      ext x; simp [Tame]
    rw [heq]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (((hraw_at 0).sub (hraw_at (-(n : ℝ)))).sub measurable_const)
        measurable_const
  have hmono : ∀ x, Monotone (raw x) := fun x =>
    switchedCoxRaw_monotone (hsw0 x) (hswm x) (hlam0 x) (hcont₁ x) (hcont₂ x) (hnn₁ x) (hnn₂ x)
      (hbdd₁ x) (hbdd₂ x) (hmn₁ x) (hmn₂ x) (hp₁0 x) (hp₂0 x) (hp₁m x) (hp₂m x)
  refine ⟨measurable_pi_iff.mpr fun t => ?_, fun x t =>
    switchedCox_rightContinuous (hsw0 x) (hswm x) (hswr x) (hlam0 x) (hcont₁ x) (hcont₂ x)
      (hnn₁ x) (hnn₂ x) (hbdd₁ x) (hbdd₂ x) (hp₁0 x) (hp₂0 x) (hp₁r x) (hp₂r x) t⟩
  classical
  have heq : (fun x => switchedCox (sw x) (lam x) (rate₁ x) (rate₂ x)
        (mean₁ x) (mean₂ x) (path₁ x) (path₂ x) t)
      = fun x => if Tame (raw x) then raw x t else 0 := by
    funext x; unfold switchedCox
    by_cases ht : Tame (raw x)
    · rw [ite_eq_left ⟨ht, hmono x⟩, ite_eq_left ht]
    · rw [ite_eq_right (fun h => ht h.1), ite_eq_right ht]
  rw [heq]
  exact Measurable.ite htame (hraw_at t) measurable_const

private theorem measurable_switchedCox_twoPhase {β : Type*} [MeasurableSpace β]
    {swCells : β → Cells} {lam : β → ℝ}
    {load : β → ℤ → Time → ℝ} {w d₁ d₂ : β → ℤ → ℝ} {c₁ c₂ : β → ℤ → Cells}
    (hswC : Measurable swCells) (hlam : Measurable lam)
    (hload : ∀ m, Measurable fun q : β × Time => load q.1 m q.2)
    (hw : ∀ m, Measurable fun x => w x m)
    (hd₁ : ∀ m, Measurable fun x => d₁ x m) (hd₂ : ∀ m, Measurable fun x => d₂ x m)
    (hc₁ : ∀ m, Measurable fun x => c₁ x m) (hc₂ : ∀ m, Measurable fun x => c₂ x m)
    (hlam0 : ∀ x, 0 ≤ lam x)
    (hload_cont : ∀ x m, Continuous (load x m))
    (hload_nn : ∀ x m u, 0 ≤ load x m u) (hload_le : ∀ x m u, load x m u ≤ 1)
    (hw_pos : ∀ x m, 0 < w x m) (hw_lt : ∀ x m, w x m < 1)
    (hd₁_pos : ∀ x m, 0 < d₁ x m) (hd₂_pos : ∀ x m, 0 < d₂ x m) :
    let r₁ : β → ℤ → Time → ℝ := fun x m t =>
      w x m * load x m t / (w x m * d₁ x m + (1 - w x m) * d₂ x m)
    let r₂ : β → ℤ → Time → ℝ := fun x m t =>
      (1 - w x m) * load x m t / (w x m * d₁ x m + (1 - w x m) * d₂ x m)
    Measurable (fun x => switchedCox (pausedPath (swCells x)) (lam x) (r₁ x) (r₂ x)
      (d₁ x) (d₂ x) (fun m => pausedPath (c₁ x m)) (fun m => pausedPath (c₂ x m)))
    ∧ ∀ x t, ContinuousWithinAt
        (switchedCox (pausedPath (swCells x)) (lam x) (r₁ x) (r₂ x)
          (d₁ x) (d₂ x) (fun m => pausedPath (c₁ x m)) (fun m => pausedPath (c₂ x m)))
        (Set.Ici t) t := by
  intro r₁ r₂
  have hμ_pos : ∀ x m, 0 < w x m * d₁ x m + (1 - w x m) * d₂ x m := fun x m =>
    add_pos (mul_pos (hw_pos x m) (hd₁_pos x m))
      (mul_pos (sub_pos.mpr (hw_lt x m)) (hd₂_pos x m))
  refine measurable_switchedCox_of_regular
    (M₁ := fun x m => w x m / (w x m * d₁ x m + (1 - w x m) * d₂ x m))
    (M₂ := fun x m => (1 - w x m) / (w x m * d₁ x m + (1 - w x m) * d₂ x m))
    (measurable_pausedPath_uncurry.comp ((hswC.comp measurable_fst).prodMk measurable_snd))
    hlam
    (fun m => (((hw m).comp measurable_fst).mul (hload m)).div
      ((((hw m).mul (hd₁ m)).add ((measurable_const.sub (hw m)).mul (hd₂ m))).comp measurable_fst))
    (fun m => (((measurable_const.sub (hw m)).comp measurable_fst).mul (hload m)).div
      ((((hw m).mul (hd₁ m)).add ((measurable_const.sub (hw m)).mul (hd₂ m))).comp measurable_fst))
    hd₁ hd₂
    (fun m => measurable_pausedPath_uncurry.comp
      (((hc₁ m).comp measurable_fst).prodMk measurable_snd))
    (fun m => measurable_pausedPath_uncurry.comp
      (((hc₂ m).comp measurable_fst).prodMk measurable_snd))
    (fun x => pausedPath_zero _) (fun x => pausedPath_monotone _)
    (fun x u => pausedPath_rightContinuous _ u) hlam0
    (fun x m => (continuous_const.mul (hload_cont x m)).div_const _)
    (fun x m => (continuous_const.mul (hload_cont x m)).div_const _)
    (fun x m u => div_nonneg (mul_nonneg (hw_pos x m).le (hload_nn x m u)) (hμ_pos x m).le)
    (fun x m u => div_nonneg (mul_nonneg (sub_pos.mpr (hw_lt x m)).le (hload_nn x m u))
      (hμ_pos x m).le)
    (fun x m u => div_le_div_of_nonneg_right
      (by nlinarith [hw_pos x m, hload_le x m u]) (hμ_pos x m).le)
    (fun x m u => div_le_div_of_nonneg_right
      (by nlinarith [hw_lt x m, hload_le x m u]) (hμ_pos x m).le)
    (fun x m => (hd₁_pos x m).le) (fun x m => (hd₂_pos x m).le)
    (fun _ _ => pausedPath_zero _) (fun _ _ => pausedPath_zero _)
    (fun _ _ => pausedPath_monotone _) (fun _ _ => pausedPath_monotone _)
    (fun _ _ u => pausedPath_rightContinuous _ u) (fun _ _ u => pausedPath_rightContinuous _ u)

private theorem measurable_backlog_of_rightCont {β : Type*} [MeasurableSpace β]
    {X : β → Time → ℝ} {τ : β → Time}
    (hX : Measurable X) (ht : ∀ x, Tame (X x)) (hm : ∀ x, Monotone (X x))
    (hr : ∀ x t, ContinuousWithinAt (X x) (Set.Ici t) t) (hτ : Measurable τ) :
    Measurable fun x => backlog (X x) (τ x) := by
  have heq : (fun x => backlog (X x) (τ x)) = fun x => backlogM (X x) (τ x) :=
    funext fun x => (backlogM_eq (hm x) (hr x) (isBacklog_backlog (ht x) (hm x) (τ x))).symm
  rw [heq]
  exact measurable_comp_prod (h := fun q : (Time → ℝ) × Time => backlogM q.1 q.2)
    measurable_backlogM hX hτ

private theorem measurable_fifoMax {β : Type*} [MeasurableSpace β]
    {g : β → ℕ → Time} (hg : ∀ b, Measurable fun x => g x b) (b : ℕ) :
    Measurable fun x => fifoMax (g x) b := by
  induction b with
  | zero =>
    have heq : (fun x => fifoMax (g x) 0) = fun x => g x 0 :=
      funext fun x => by simp [fifoMax]
    rw [heq]; exact hg 0
  | succ b ih =>
    have heq : (fun x => fifoMax (g x) (b + 1)) = fun x => max (g x (b + 1)) (fifoMax (g x) b) := by
      funext x; unfold fifoMax
      refine le_antisymm (Finset.sup'_le _ _ fun k hk => ?_) (max_le ?_ ?_)
      · have hlt : k < b + 2 := Finset.mem_range.mp hk
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hk'
        · exact le_max_left _ _
        · exact (Finset.le_sup' (g x) (Finset.mem_range.mpr hk')).trans (le_max_right _ _)
      · exact Finset.le_sup' (g x) (Finset.mem_range.mpr (Nat.lt_succ_self _))
      · exact Finset.sup'_le _ _ fun k hk =>
          Finset.le_sup' (g x) (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    rw [heq]
    exact (hg (b + 1)).max ih

end ProcessHelpers

section UnifiedPrimitives

variable {H : Type} {R : ℕ}

private abbrev hyp (p : UnifiedSpace H R) : HyperPaths H R := extractHyper p.1
private abbrev dyn (p : UnifiedSpace H R) : DynPaths H R := extractDyn p.2

private theorem measurable_rawH (c : HyperCoord H R) :
    Measurable fun p : UnifiedSpace H R => p.1 c :=
  (measurable_pi_apply c).comp measurable_fst

private theorem measurable_rawD (c : DynCoord H R) :
    Measurable fun p : UnifiedSpace H R => p.2 c :=
  (measurable_pi_apply c).comp measurable_snd

private theorem measurable_paused_eval {β : Type*} [MeasurableSpace β]
    {c : β → Cells} {t : β → Time} (hc : Measurable c) (ht : Measurable t) :
    Measurable fun x => pausedPath (c x) (t x) :=
  measurable_pausedPath_uncurry.comp (hc.prodMk ht)

private theorem measurable_gp_eval {β : Type*} [MeasurableSpace β]
    {c : β → (ℝ≥0 → ℝ)} {t : β → Time} (hc : Measurable c) (ht : Measurable t) :
    Measurable fun x => stationaryPath 1 1 (c x) (t x) :=
  measurable_stationaryPath_uncurry.comp (hc.prodMk ht)

private theorem measurable_int_lookup {β : Type*} [MeasurableSpace β]
    {f : β → ℤ → ℝ} {idx : β → ℤ}
    (hf : ∀ m : ℤ, Measurable fun x => f x m) (hidx : Measurable idx) :
    Measurable fun x => f x (idx x) :=
  measurable_comp_prod (measurable_from_prod_countable_left (f := fun q : β × ℤ => f q.1 q.2) hf)
    measurable_id hidx

private theorem measurable_backlog_of_pair {β : Type*} [MeasurableSpace β]
    {X : UnifiedSpace H R → Time → ℝ}
    (hX : Measurable X ∧ ∀ p t, ContinuousWithinAt (X p) (Set.Ici t) t)
    (ht : ∀ p, Tame (X p)) (hm : ∀ p, Monotone (X p))
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (X (q x)) (τ x) :=
  measurable_backlog_of_rightCont (hX.1.comp hq) (fun x => ht (q x)) (fun x => hm (q x))
    (fun x t => hX.2 (q x) t) hτ

/-! ### Scalar hyperpriors and static link/host/device scales -/

private theorem measurable_xiNet (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiNet (hyp p) h :=
  (measurable_const.mul (measurable_rawH .xiGlobalNet)).add
    (measurable_const.mul (measurable_rawH (.xiHostNet h)))

private theorem measurable_xiOs (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiOs (hyp p) h :=
  measurable_rawH (.xiHostOs h)

private theorem measurable_xiCh :
    Measurable fun p : UnifiedSpace H R => PathSample.xiCh (hyp p) :=
  measurable_rawH .xiChannel

private theorem measurable_xiPairNet (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiPairNet (hyp p) i j :=
  (measurable_xiNet i).max (measurable_xiNet j)

private theorem measurable_xiPair [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.xiPair (hyp p) i j := by
  unfold PathSample.xiPair
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]; exact measurable_rawH (.xiPairRoute (GenerativeWorld.pairOf i j h))

private theorem measurable_baseRtt [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.baseRtt (hyp p) i j := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    exact measurable_logNorm
      (measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).add
        (measurable_const.mul (measurable_rawH (.xiPairRoute (GenerativeWorld.pairOf i j h)))))))
      measurable_const (measurable_rawH (.pairBaseRttG (GenerativeWorld.pairOf i j h)))

private theorem measurable_splitSpread [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.splitSpread (hyp p) i j := by
  unfold PathSample.splitSpread
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    refine measurable_const.mul (measurable_sigmoid.comp ?_)
    exact (measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).add
      (measurable_const.mul (measurable_rawH (.xiPairRoute (GenerativeWorld.pairOf i j h)))))))
      |>.add (measurable_const.mul
        (measurable_rawH (.pairSplitSpreadG (GenerativeWorld.pairOf i j h))))

theorem measurable_baseSplit [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j := by
  unfold PathSample.baseSplit
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have heta : Measurable fun p : UnifiedSpace H R =>
        PathSample.splitSpread (hyp p) i j * dyn p (.pairSplitG (GenerativeWorld.pairOf i j h)) :=
      (measurable_splitSpread i j).mul
        (measurable_rawD (.pairSplitG (GenerativeWorld.pairOf i j h)))
    by_cases hor : (GenerativeWorld.refOrientation H (GenerativeWorld.pairOf i j h)).1 = (i, j)
    · simp only [hor, ↓reduceIte]; exact measurable_sigmoid.comp heta
    · simp only [hor, ↓reduceIte]; exact measurable_sigmoid.comp heta.neg

private theorem measurable_hostNicScale (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostNicScale (hyp p) h :=
  measurable_logNorm (measurable_const.add (measurable_const.mul (measurable_xiNet h)))
    measurable_const (measurable_rawH (.hostNicScaleG h))

private theorem measurable_txNicBase (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.txNicBase (hyp p) (dyn p) h :=
  (measurable_const.mul (measurable_hostNicScale h)).mul
    (measurable_sigmoid.comp (measurable_const.mul (measurable_rawD (.hostNicSplitG h))))

private theorem measurable_rxNicBase (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.rxNicBase (hyp p) (dyn p) h :=
  (measurable_const.mul (measurable_hostNicScale h)).mul
    (measurable_sigmoid.comp (measurable_const.mul (measurable_rawD (.hostNicSplitG h))))

private theorem measurable_hostSkewScale (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostSkewScale (hyp p) h :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.hostSkewScaleG h))

private theorem measurable_hostWanderAmp (h : H) (k : Fin 2) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostWanderAmp (hyp p) h k :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.hostWanderAmpG h k))

private theorem measurable_hostWanderTime (h : H) (k : Fin 2) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostWanderTime (hyp p) h k :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.hostWanderTimeG h k))

private theorem measurable_hostOffsetScale (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostOffsetScale (hyp p) h :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.hostOffsetScaleG h))

private theorem measurable_devSkewScale (x : Option (Fin R)) :
    Measurable fun p : UnifiedSpace H R => PathSample.devSkewScale (hyp p) x :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.devSkewScaleG x))

private theorem measurable_devWanderAmp (x : Option (Fin R)) (k : Fin 2) :
    Measurable fun p : UnifiedSpace H R => PathSample.devWanderAmp (hyp p) x k :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.devWanderAmpG x k))

private theorem measurable_devWanderTime (x : Option (Fin R)) (k : Fin 2) :
    Measurable fun p : UnifiedSpace H R => PathSample.devWanderTime (hyp p) x k :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.devWanderTimeG x k))

private theorem measurable_devStartTime (d : Fin R) :
    Measurable fun p : UnifiedSpace H R => PathSample.devStartTime (dyn p) d :=
  measurable_const.mul (measurable_rawD (.devStartG d))

/-! ### Clocks, device oscillators, and sample/request times -/

private theorem measurable_rawHostLogRateAt {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.rawHostLogRateAt (hyp (q x)) (dyn (q x)) h (t x) := by
  unfold PathSample.rawHostLogRateAt
  refine (((measurable_hostSkewScale h).mul (measurable_rawD (.hostLogRateG h))).comp hq).add
    (Finset.measurable_sum _ fun k _ => ?_)
  exact measurable_scaledBand_comp
    ((measurable_hostWanderAmp h k).comp hq)
    ((measurable_hostWanderTime h k).comp hq)
    ht
    (measurable_gp_eval ((measurable_rawD (.hostWanderGP h k)).comp (hq.comp measurable_fst))
      measurable_snd)

private theorem measurable_ownDevLogRateAt (x : Option (Fin R)) :
    Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.ownDevLogRateAt (hyp q.1) (dyn q.1) x q.2 := by
  unfold PathSample.ownDevLogRateAt
  refine (((measurable_devSkewScale x).mul (measurable_rawD (.devLogRateG x))).comp
    measurable_fst).add (Finset.measurable_sum _ fun k _ => ?_)
  exact measurable_scaledBand_comp
    ((measurable_devWanderAmp x k).comp measurable_fst)
    ((measurable_devWanderTime x k).comp measurable_fst)
    measurable_snd
    (measurable_gp_eval ((measurable_rawD (.devWanderGP x k)).comp
      (measurable_fst.comp measurable_fst)) measurable_snd)

private theorem measurable_hostLogRateAt {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.hostLogRateAt (hyp (q x)) (dyn (q x)) h (t x) :=
  continuous_clampLogRate.measurable.comp (measurable_rawHostLogRateAt h hq ht)

private theorem measurable_devLogRateAt (dep : Deployment H R) (x : Option (Fin R)) :
    Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.devLogRateAt (hyp q.1) (dyn q.1) dep x q.2 := by
  unfold PathSample.devLogRateAt
  have hα : Measurable fun q : UnifiedSpace H R × Time =>
      sigmoid (hyp q.1 (.devHostCouplingG x)) :=
    (measurable_sigmoid.comp (measurable_rawH (.devHostCouplingG x))).comp measurable_fst
  exact continuous_clampLogRate.measurable.comp
    ((hα.mul (measurable_rawHostLogRateAt (PathSample.devHost dep x) measurable_fst
      measurable_snd)).add ((measurable_const.sub hα).mul (measurable_ownDevLogRateAt x)))

private theorem measurable_hostReading (h : H) :
    Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.hostReading (hyp q.1) (dyn q.1) h q.2 := by
  unfold PathSample.hostReading
  refine (((measurable_hostOffsetScale h).mul (measurable_rawD (.hostOffsetG h))).comp
    measurable_fst).add ?_
  have hq : Measurable fun r : (UnifiedSpace H R × Time) × Time => r.1.1 :=
    measurable_fst.comp measurable_fst
  have hρ : Measurable fun r : (UnifiedSpace H R × Time) × Time =>
      PathSample.hostLogRateAt (hyp r.1.1) (dyn r.1.1) h r.2 :=
    measurable_hostLogRateAt h hq measurable_snd
  exact measurable_clockAdvance_comp (β := UnifiedSpace H R × Time)
    (ρ := fun q => PathSample.hostLogRateAt (hyp q.1) (dyn q.1) h)
    (t := Prod.snd) hρ measurable_snd

private theorem hostReading_surjective (p : UnifiedSpace H R) (h : H) :
    Function.Surjective (PathSample.hostReading (hyp p) (dyn p) h) := by
  have hreg := extractRegular p.1 p.2
  have hcont := PathSample.continuous_hostLogRateAt (hyp p) (dyn p) hreg h
  have hbdd := PathSample.abs_hostLogRateAt_le (hyp p) (dyn p) h
  have htop : Tendsto (PathSample.hostReading (hyp p) (dyn p) h) atTop atTop := by
    unfold PathSample.hostReading
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [(clockAdvance_tendsto_atTop_of_bdd hcont hbdd).eventually_ge_atTop
      (b - PathSample.hostOffsetScale (hyp p) h * dyn p (.hostOffsetG h))] with t ht
    linarith
  have hbot : Tendsto (PathSample.hostReading (hyp p) (dyn p) h) atBot atBot := by
    unfold PathSample.hostReading
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [(clockAdvance_tendsto_atBot_of_bdd hcont hbdd).eventually_le_atBot
      (b - PathSample.hostOffsetScale (hyp p) h * dyn p (.hostOffsetG h))] with t ht
    linarith
  exact (PathSample.hostReading_continuous (hyp p) (dyn p) hreg h).surjective htop hbot

private theorem measurable_hostClock_timeAt [DecidableEq H] (dep : Deployment H R) (h : H) :
    Measurable fun q : UnifiedSpace H R × ℝ => ((unifiedWorld dep q.1).clock h).timeAt q.2 := by
  have heq : (fun q : UnifiedSpace H R × ℝ => ((unifiedWorld dep q.1).clock h).timeAt q.2)
      = fun q => some (invMonoM (PathSample.hostReading (hyp q.1) (dyn q.1) h) q.2) := by
    funext ⟨p, c⟩
    unfold Clock.timeAt
    have hex : ∃ t, ((unifiedWorld dep p).clock h).read t = c := hostReading_surjective p h c
    rw [dite_eq_left hex, Option.some.injEq]
    exact (invMonoM_eq
      (PathSample.hostReading_strictMono (hyp p) (dyn p) (extractRegular p.1 p.2) h)
      hex.choose_spec).symm
  rw [heq]
  exact measurable_some.comp (measurable_invMonoM
    (fun t => measurable_comp_prod (h := fun r : UnifiedSpace H R × Time =>
        PathSample.hostReading (hyp r.1) (dyn r.1) h r.2)
      (measurable_hostReading h) measurable_fst (measurable_const (a := t)))
    measurable_snd)

private theorem measurable_devTimeOf {β : Type*} [MeasurableSpace β] (dep : Deployment H R)
    (x : Option (Fin R)) {q : β → UnifiedSpace H R} {t₀ a : β → ℝ}
    (hq : Measurable q) (ht₀ : Measurable t₀) (ha : Measurable a) :
    Measurable fun z => PathSample.devTimeOf (hyp (q z)) (dyn (q z)) dep x (t₀ z) (a z) := by
  unfold PathSample.devTimeOf
  have hρ : Measurable fun r : β × Time =>
      PathSample.devLogRateAt (hyp (q r.1)) (dyn (q r.1)) dep x r.2 :=
    measurable_comp_prod (h := fun r : UnifiedSpace H R × Time =>
        PathSample.devLogRateAt (hyp r.1) (dyn r.1) dep x r.2)
      (measurable_devLogRateAt dep x) (hq.comp measurable_fst) measurable_snd
  exact measurable_clockAdvanceTime_comp hρ ((measurable_clockAdvance_comp hρ ht₀).add ha)
    (fun z => PathSample.continuous_devLogRateAt (hyp (q z)) (dyn (q z))
      (extractRegular (q z).1 (q z).2) dep x)
    (fun z => clockAdvance_tendsto_atTop_of_bdd
      (PathSample.continuous_devLogRateAt (hyp (q z)) (dyn (q z))
        (extractRegular (q z).1 (q z).2) dep x)
      (PathSample.abs_devLogRateAt_le (hyp (q z)) (dyn (q z)) dep x))
    (fun z => clockAdvance_tendsto_atBot_of_bdd
      (PathSample.continuous_devLogRateAt (hyp (q z)) (dyn (q z))
        (extractRegular (q z).1 (q z).2) dep x)
      (PathSample.abs_devLogRateAt_le (hyp (q z)) (dyn (q z)) dep x))

private theorem measurable_captureAt (dep : Deployment H R) (n : ℕ) :
    Measurable fun p : UnifiedSpace H R => PathSample.captureAt (hyp p) (dyn p) dep n :=
  measurable_devTimeOf dep none measurable_id measurable_const measurable_const

private theorem measurable_outAt (dep : Deployment H R) (r : Fin R) (k : ℕ) :
    Measurable fun p : UnifiedSpace H R => PathSample.outAt (hyp p) (dyn p) dep r k :=
  measurable_devTimeOf dep (some (dep.device r)) measurable_id
    (measurable_devStartTime (dep.device r)) measurable_const

private theorem measurable_requestAt (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => PathSample.requestAt (hyp p) (dyn p) dep r b :=
  measurable_devTimeOf dep (some (dep.device r)) measurable_id
    (measurable_devStartTime (dep.device r)) measurable_const

/-! ### Regime switches and continuous modulating GPs -/

private theorem measurable_hostSwRate (h : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.hostSwRate (hyp p) h :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.swHostRateG h))

private theorem measurable_linkSwRate (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.linkSwRate (hyp p) i j :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH (.swLinkRateG i j))

private theorem measurable_chSwRate :
    Measurable fun p : UnifiedSpace H R => PathSample.chSwRate (hyp p) :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH .swChannelRateG)

private theorem measurable_targetSwRate :
    Measurable fun p : UnifiedSpace H R => PathSample.targetSwRate (hyp p) :=
  measurable_logNorm measurable_const measurable_const (measurable_rawH .swTargetRateG)

private theorem measurable_hostRegime {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.hostRegime (hyp (q x)) h (t x) :=
  measurable_regimeIdx_comp
    (measurable_paused_eval ((measurable_rawH (.swHostCells h)).comp (hq.comp measurable_fst))
      measurable_snd)
    ((measurable_hostSwRate h).comp hq) ht

private theorem measurable_linkRegime {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.linkRegime (hyp (q x)) i j (t x) :=
  measurable_regimeIdx_comp
    (measurable_paused_eval ((measurable_rawH (.swLinkCells i j)).comp (hq.comp measurable_fst))
      measurable_snd)
    ((measurable_linkSwRate i j).comp hq) ht

private theorem measurable_targetRegime {β : Type*} [MeasurableSpace β]
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.targetRegime (hyp (q x)) (t x) :=
  measurable_regimeIdx_comp
    (measurable_paused_eval ((measurable_rawH .swTargetCells).comp (hq.comp measurable_fst))
      measurable_snd)
    (measurable_targetSwRate.comp hq) ht

private theorem measurable_hostGP {β : Type*} [MeasurableSpace β] (h : H) (idx : Fin 4)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.hostGP (hyp (q x)) h idx (t x) :=
  measurable_gp_eval ((measurable_rawH (.hostModGP h idx)).comp hq)
    (ht.div ((measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.hostModTimeG h idx))).comp hq))

private theorem continuous_hostGP (p : UnifiedSpace H R) (h : H) (idx : Fin 4) :
    Continuous (PathSample.hostGP (hyp p) h idx) :=
  (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)

private theorem measurable_linkGP {β : Type*} [MeasurableSpace β] (i j : H) (idx : Fin 7)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.linkGP (hyp (q x)) i j idx (t x) :=
  measurable_gp_eval ((measurable_rawH (.linkModGP i j idx)).comp hq)
    (ht.div ((measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.linkModTimeG i j idx))).comp hq))

private theorem continuous_linkGP (p : UnifiedSpace H R) (i j : H) (idx : Fin 7) :
    Continuous (PathSample.linkGP (hyp p) i j idx) :=
  (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)

private theorem measurable_pairGP {β : Type*} [MeasurableSpace β] [DecidableEq H] (i j : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.pairGP (hyp (q x)) i j (t x) := by
  unfold PathSample.pairGP
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    exact measurable_gp_eval
      ((measurable_rawH (.pairModGP (GenerativeWorld.pairOf i j h))).comp hq)
      (ht.div ((measurable_logNorm measurable_const measurable_const
        (measurable_rawH (.pairModTimeG (GenerativeWorld.pairOf i j h)))).comp hq))

private theorem measurable_devGP {β : Type*} [MeasurableSpace β] (x : Option (Fin R)) (idx : Fin 3)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun z => PathSample.devGP (hyp (q z)) x idx (t z) :=
  measurable_gp_eval ((measurable_rawH (.devModGP x idx)).comp hq)
    (ht.div ((measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.devModTimeG x idx))).comp hq))

private theorem measurable_chGP {β : Type*} [MeasurableSpace β]
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.chGP (hyp (q x)) (t x) :=
  measurable_gp_eval ((measurable_rawH .chModGP).comp hq)
    (ht.div ((measurable_logNorm measurable_const measurable_const
      (measurable_rawH .chModTimeG)).comp hq))

private theorem continuous_chGP (p : UnifiedSpace H R) :
    Continuous (PathSample.chGP (hyp p)) :=
  (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)

/-! ### All regime-switched GP-modulated Cox episode processes -/

private theorem measurable_hostBlockLoad (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun q : UnifiedSpace H R × Time => PathSample.hostBlockLoad (hyp q.1) h m q.2 k := by
  unfold PathSample.hostBlockLoad softmaxLoad
  have ha0 : Measurable fun q : UnifiedSpace H R × Time =>
      (-7 + (3 / 2) * PathSample.xiOs (hyp q.1) h + (2 / 5) * hyp q.1 (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * hyp q.1 (.hostRegimeParam h 1 m))
            * Real.tanh (PathSample.hostGP (hyp q.1) h 0 q.2) :=
    (((measurable_const.add (measurable_const.mul (measurable_xiOs h))).add
      (measurable_const.mul (measurable_rawH (.hostRegimeParam h 0 m)))).comp measurable_fst).add
      (((measurable_sigmoid.comp (measurable_const.mul
          (measurable_rawH (.hostRegimeParam h 1 m)))).comp measurable_fst).mul
        (measurable_real_tanh.comp (measurable_hostGP h 0 measurable_fst measurable_snd)))
  have ha1 : Measurable fun q : UnifiedSpace H R × Time =>
      (-65 / 10 + 2 * PathSample.xiNet (hyp q.1) h + (2 / 5) * hyp q.1 (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * hyp q.1 (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP (hyp q.1) h 1 q.2) :=
    (((measurable_const.add (measurable_const.mul (measurable_xiNet h))).add
      (measurable_const.mul (measurable_rawH (.hostRegimeParam h 2 m)))).comp measurable_fst).add
      (((measurable_sigmoid.comp (measurable_const.mul
          (measurable_rawH (.hostRegimeParam h 3 m)))).comp measurable_fst).mul
        (measurable_real_tanh.comp (measurable_hostGP h 1 measurable_fst measurable_snd)))
  have ha : ∀ j : Fin 2, Measurable fun q : UnifiedSpace H R × Time =>
      if j = 0 then
        (-7 + (3 / 2) * PathSample.xiOs (hyp q.1) h + (2 / 5) * hyp q.1 (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * hyp q.1 (.hostRegimeParam h 1 m))
              * Real.tanh (PathSample.hostGP (hyp q.1) h 0 q.2)
      else
        (-65 / 10 + 2 * PathSample.xiNet (hyp q.1) h + (2 / 5) * hyp q.1 (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2) * hyp q.1 (.hostRegimeParam h 3 m))
              * Real.tanh (PathSample.hostGP (hyp q.1) h 1 q.2) := fun j => by
    fin_cases j
    · simpa using ha0
    · simpa using ha1
  exact measurable_const.mul ((Real.measurable_exp.comp (ha k)).div
    (measurable_const.add (Finset.measurable_sum _ fun j _ => Real.measurable_exp.comp (ha j))))

private theorem continuous_hostBlockLoad (p : UnifiedSpace H R) (h : H) (m : ℤ) (k : Fin 2) :
    Continuous (fun t => PathSample.hostBlockLoad (hyp p) h m t k) := by
  unfold PathSample.hostBlockLoad softmaxLoad
  have ha : ∀ j : Fin 2, Continuous fun t =>
      if j = 0 then
        (-7 + (3 / 2) * PathSample.xiOs (hyp p) h + (2 / 5) * hyp p (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * hyp p (.hostRegimeParam h 1 m))
              * Real.tanh (PathSample.hostGP (hyp p) h 0 t)
      else
        (-65 / 10 + 2 * PathSample.xiNet (hyp p) h + (2 / 5) * hyp p (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2) * hyp p (.hostRegimeParam h 3 m))
              * Real.tanh (PathSample.hostGP (hyp p) h 1 t) := fun j => by
    fin_cases j
    · exact continuous_const.add
        (continuous_const.mul (continuous_tanh.comp (continuous_hostGP p h 0)))
    · exact continuous_const.add
        (continuous_const.mul (continuous_tanh.comp (continuous_hostGP p h 1)))
  refine continuous_const.mul ((Real.continuous_exp.comp (ha k)).div
    (continuous_const.add (by
      simp_rw [Fin.sum_univ_two]
      exact (Real.continuous_exp.comp (ha 0)).add (Real.continuous_exp.comp (ha 1))))
    fun t => (softmaxLoad_denom_pos _).ne')

private theorem hostBlockLoad_bounds (p : UnifiedSpace H R) (h : H) (m : ℤ) (t : Time) (k : Fin 2) :
    0 ≤ PathSample.hostBlockLoad (hyp p) h m t k
    ∧ PathSample.hostBlockLoad (hyp p) h m t k ≤ 1 := by
  unfold PathSample.hostBlockLoad
  have h1 := softmaxLoad_pos (fun j : Fin 2 =>
    if j = 0 then
      (-7 + (3 / 2) * PathSample.xiOs (hyp p) h + (2 / 5) * hyp p (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * hyp p (.hostRegimeParam h 1 m))
            * Real.tanh (PathSample.hostGP (hyp p) h 0 t)
    else
      (-65 / 10 + 2 * PathSample.xiNet (hyp p) h + (2 / 5) * hyp p (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * hyp p (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP (hyp p) h 1 t)) k
  have h2 := softmaxLoad_lt_one (fun j : Fin 2 =>
    if j = 0 then
      (-7 + (3 / 2) * PathSample.xiOs (hyp p) h + (2 / 5) * hyp p (.hostRegimeParam h 0 m))
        + sigmoid ((1 / 2) * hyp p (.hostRegimeParam h 1 m))
            * Real.tanh (PathSample.hostGP (hyp p) h 0 t)
    else
      (-65 / 10 + 2 * PathSample.xiNet (hyp p) h + (2 / 5) * hyp p (.hostRegimeParam h 2 m))
        + sigmoid ((1 / 2) * hyp p (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP (hyp p) h 1 t)) k
  exact ⟨by linarith, by linarith⟩

private theorem measurable_linkBlockLoad (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.linkBlockLoad (hyp q.1) i j m q.2 k := by
  unfold PathSample.linkBlockLoad softmaxLoad
  have ha0 : Measurable fun q : UnifiedSpace H R × Time =>
      (-6 + (7 / 5) * PathSample.xiPairNet (hyp q.1) i j
          + (2 / 5) * hyp q.1 (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * hyp q.1 (.linkRegimeParam i j 1 m))
            * Real.tanh (PathSample.linkGP (hyp q.1) i j 0 q.2) :=
    (((measurable_const.add (measurable_const.mul (measurable_xiPairNet i j))).add
      (measurable_const.mul (measurable_rawH (.linkRegimeParam i j 0 m)))).comp
        measurable_fst).add
      (((measurable_sigmoid.comp (measurable_const.mul
          (measurable_rawH (.linkRegimeParam i j 1 m)))).comp measurable_fst).mul
        (measurable_real_tanh.comp (measurable_linkGP i j 0 measurable_fst measurable_snd)))
  have ha1 : Measurable fun q : UnifiedSpace H R × Time =>
      (-7 + 2 * PathSample.xiPairNet (hyp q.1) i j
          + (2 / 5) * hyp q.1 (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * hyp q.1 (.linkRegimeParam i j 3 m))
            * Real.tanh (PathSample.linkGP (hyp q.1) i j 1 q.2) :=
    (((measurable_const.add (measurable_const.mul (measurable_xiPairNet i j))).add
      (measurable_const.mul (measurable_rawH (.linkRegimeParam i j 2 m)))).comp
        measurable_fst).add
      (((measurable_sigmoid.comp (measurable_const.mul
          (measurable_rawH (.linkRegimeParam i j 3 m)))).comp measurable_fst).mul
        (measurable_real_tanh.comp (measurable_linkGP i j 1 measurable_fst measurable_snd)))
  have ha : ∀ l : Fin 2, Measurable fun q : UnifiedSpace H R × Time =>
      if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet (hyp q.1) i j
            + (2 / 5) * hyp q.1 (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * hyp q.1 (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (hyp q.1) i j 0 q.2)
      else
        (-7 + 2 * PathSample.xiPairNet (hyp q.1) i j
            + (2 / 5) * hyp q.1 (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * hyp q.1 (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (hyp q.1) i j 1 q.2) := fun l => by
    fin_cases l
    · simpa using ha0
    · simpa using ha1
  exact measurable_const.mul ((Real.measurable_exp.comp (ha k)).div
    (measurable_const.add (Finset.measurable_sum _ fun l _ => Real.measurable_exp.comp (ha l))))

private theorem continuous_linkBlockLoad (p : UnifiedSpace H R) (i j : H) (m : ℤ) (k : Fin 2) :
    Continuous (fun t => PathSample.linkBlockLoad (hyp p) i j m t k) := by
  unfold PathSample.linkBlockLoad softmaxLoad
  have ha : ∀ l : Fin 2, Continuous fun t =>
      if l = 0 then
        (-6 + (7 / 5) * PathSample.xiPairNet (hyp p) i j
            + (2 / 5) * hyp p (.linkRegimeParam i j 0 m))
          + sigmoid ((1 / 2) * hyp p (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (hyp p) i j 0 t)
      else
        (-7 + 2 * PathSample.xiPairNet (hyp p) i j
            + (2 / 5) * hyp p (.linkRegimeParam i j 2 m))
          + sigmoid ((1 / 2) * hyp p (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (hyp p) i j 1 t) := fun l => by
    fin_cases l
    · exact continuous_const.add
        (continuous_const.mul (continuous_tanh.comp (continuous_linkGP p i j 0)))
    · exact continuous_const.add
        (continuous_const.mul (continuous_tanh.comp (continuous_linkGP p i j 1)))
  refine continuous_const.mul ((Real.continuous_exp.comp (ha k)).div
    (continuous_const.add (by
      simp_rw [Fin.sum_univ_two]
      exact (Real.continuous_exp.comp (ha 0)).add (Real.continuous_exp.comp (ha 1))))
    fun t => (softmaxLoad_denom_pos _).ne')

private theorem linkBlockLoad_bounds (p : UnifiedSpace H R) (i j : H) (m : ℤ) (t : Time)
    (k : Fin 2) :
    0 ≤ PathSample.linkBlockLoad (hyp p) i j m t k
    ∧ PathSample.linkBlockLoad (hyp p) i j m t k ≤ 1 := by
  unfold PathSample.linkBlockLoad
  have h1 := softmaxLoad_pos (fun l : Fin 2 =>
    if l = 0 then
      (-6 + (7 / 5) * PathSample.xiPairNet (hyp p) i j
          + (2 / 5) * hyp p (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * hyp p (.linkRegimeParam i j 1 m))
            * Real.tanh (PathSample.linkGP (hyp p) i j 0 t)
    else
      (-7 + 2 * PathSample.xiPairNet (hyp p) i j
          + (2 / 5) * hyp p (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * hyp p (.linkRegimeParam i j 3 m))
            * Real.tanh (PathSample.linkGP (hyp p) i j 1 t)) k
  have h2 := softmaxLoad_lt_one (fun l : Fin 2 =>
    if l = 0 then
      (-6 + (7 / 5) * PathSample.xiPairNet (hyp p) i j
          + (2 / 5) * hyp p (.linkRegimeParam i j 0 m))
        + sigmoid ((1 / 2) * hyp p (.linkRegimeParam i j 1 m))
            * Real.tanh (PathSample.linkGP (hyp p) i j 0 t)
    else
      (-7 + 2 * PathSample.xiPairNet (hyp p) i j
          + (2 / 5) * hyp p (.linkRegimeParam i j 2 m))
        + sigmoid ((1 / 2) * hyp p (.linkRegimeParam i j 3 m))
            * Real.tanh (PathSample.linkGP (hyp p) i j 1 t)) k
  exact ⟨by linarith, by linarith⟩

private theorem measurable_hostPaused (h : H) :
    Measurable (fun p : UnifiedSpace H R => PathSample.hostPaused (hyp p) (dyn p) h)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.hostPaused (hyp p) (dyn p) h) (Set.Ici t) t := by
  unfold PathSample.hostPaused
  exact measurable_switchedCox_twoPhase
    (measurable_rawH (.swHostCells h)) (measurable_hostSwRate h)
    (fun m => measurable_hostBlockLoad h m 0)
    (fun m => measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_rawH (.hostRegimeParam h 6 m)))))
    (fun m => measurable_logNorm (measurable_const.add (measurable_const.mul (measurable_xiOs h)))
      measurable_const (measurable_rawH (.hostRegimeParam h 4 m)))
    (fun m => measurable_logNorm (measurable_const.add (measurable_const.mul (measurable_xiOs h)))
      measurable_const (measurable_rawH (.hostRegimeParam h 5 m)))
    (fun m => measurable_rawD (.hostPauseCells h 0 m))
    (fun m => measurable_rawD (.hostPauseCells h 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun p m => continuous_hostBlockLoad p h m 0)
    (fun p m u => (hostBlockLoad_bounds p h m u 0).1)
    (fun p m u => (hostBlockLoad_bounds p h m u 0).2)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_mediumStorm (h : H) :
    Measurable (fun p : UnifiedSpace H R => PathSample.mediumStorm (hyp p) (dyn p) h)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.mediumStorm (hyp p) (dyn p) h) (Set.Ici t) t := by
  unfold PathSample.mediumStorm
  exact measurable_switchedCox_twoPhase
    (measurable_rawH (.swHostCells h)) (measurable_hostSwRate h)
    (fun m => measurable_hostBlockLoad h m 1)
    (fun m => measurable_sigmoid.comp ((measurable_const.sub
      (measurable_const.mul (measurable_xiNet h))).add
        (measurable_const.mul (measurable_rawH (.hostRegimeParam h 9 m)))))
    (fun m => measurable_logNorm (measurable_const.add (measurable_const.mul (measurable_xiNet h)))
      measurable_const (measurable_rawH (.hostRegimeParam h 7 m)))
    (fun m => measurable_logNorm (measurable_const.add (measurable_const.mul (measurable_xiNet h)))
      measurable_const (measurable_rawH (.hostRegimeParam h 8 m)))
    (fun m => measurable_rawD (.hostStormCells h 0 m))
    (fun m => measurable_rawD (.hostStormCells h 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun p m => continuous_hostBlockLoad p h m 1)
    (fun p m u => (hostBlockLoad_bounds p h m u 1).1)
    (fun p m u => (hostBlockLoad_bounds p h m u 1).2)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_linkPaused (i j : H) :
    Measurable (fun p : UnifiedSpace H R => PathSample.linkPaused (hyp p) (dyn p) i j)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.linkPaused (hyp p) (dyn p) i j) (Set.Ici t) t := by
  unfold PathSample.linkPaused
  exact measurable_switchedCox_twoPhase
    (measurable_rawH (.swLinkCells i j)) (measurable_linkSwRate i j)
    (fun m => measurable_linkBlockLoad i j m 0)
    (fun m => measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_rawH (.linkRegimeParam i j 6 m)))))
    (fun m => measurable_logNorm
      (measurable_const.add (measurable_const.mul (measurable_xiPairNet i j)))
      measurable_const (measurable_rawH (.linkRegimeParam i j 4 m)))
    (fun m => measurable_logNorm
      (measurable_const.add (measurable_const.mul (measurable_xiPairNet i j)))
      measurable_const (measurable_rawH (.linkRegimeParam i j 5 m)))
    (fun m => measurable_rawD (.linkPauseCells i j 0 m))
    (fun m => measurable_rawD (.linkPauseCells i j 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun p m => continuous_linkBlockLoad p i j m 0)
    (fun p m u => (linkBlockLoad_bounds p i j m u 0).1)
    (fun p m u => (linkBlockLoad_bounds p i j m u 0).2)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_outage (i j : H) :
    Measurable (fun p : UnifiedSpace H R => PathSample.outage (hyp p) (dyn p) i j)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.outage (hyp p) (dyn p) i j) (Set.Ici t) t := by
  unfold PathSample.outage
  exact measurable_switchedCox_twoPhase
    (measurable_rawH (.swLinkCells i j)) (measurable_linkSwRate i j)
    (fun m => measurable_linkBlockLoad i j m 1)
    (fun m => measurable_sigmoid.comp ((measurable_const.sub
      (measurable_const.mul (measurable_xiPairNet i j))).add
        (measurable_const.mul (measurable_rawH (.linkRegimeParam i j 9 m)))))
    (fun m => measurable_logNorm
      (measurable_const.add (measurable_const.mul (measurable_xiPairNet i j)))
      measurable_const (measurable_rawH (.linkRegimeParam i j 7 m)))
    (fun m => measurable_logNorm
      (measurable_const.add (measurable_const.mul (measurable_xiPairNet i j)))
      measurable_const (measurable_rawH (.linkRegimeParam i j 8 m)))
    (fun m => measurable_rawD (.outageCells i j 0 m))
    (fun m => measurable_rawD (.outageCells i j 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun p m => continuous_linkBlockLoad p i j m 1)
    (fun p m u => (linkBlockLoad_bounds p i j m u 1).1)
    (fun p m u => (linkBlockLoad_bounds p i j m u 1).2)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_stormLoss (i j : H) :
    Measurable (fun p : UnifiedSpace H R => PathSample.stormLoss (hyp p) (dyn p) i j)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.stormLoss (hyp p) (dyn p) i j) (Set.Ici t) t := by
  unfold PathSample.stormLoss
  exact measurable_switchedCox_twoPhase
    (measurable_rawH (.swLinkCells i j)) (measurable_linkSwRate i j)
    (fun m => measurable_const.mul (measurable_sigmoid.comp
      ((((measurable_const.add (measurable_const.mul (measurable_xiPairNet i j))).add
        (measurable_const.mul (measurable_rawH (.linkRegimeParam i j 10 m)))).comp
          measurable_fst).add
        (((measurable_sigmoid.comp (measurable_const.mul
            (measurable_rawH (.linkRegimeParam i j 11 m)))).comp measurable_fst).mul
          (measurable_real_tanh.comp (measurable_linkGP i j 2 measurable_fst measurable_snd))))))
    (fun m => measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_rawH (.linkRegimeParam i j 14 m)))))
    (fun m => measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.linkRegimeParam i j 12 m)))
    (fun m => measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.linkRegimeParam i j 13 m)))
    (fun m => measurable_rawD (.stormLossCells i j 0 m))
    (fun m => measurable_rawD (.stormLossCells i j 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun p m => continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
      (continuous_const.mul (continuous_tanh.comp (continuous_linkGP p i j 2))))))
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le).trans (by norm_num))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_channelStorm :
    Measurable (fun p : UnifiedSpace H R => PathSample.channelStorm (hyp p) (dyn p))
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.channelStorm (hyp p) (dyn p)) (Set.Ici t) t := by
  unfold PathSample.channelStorm
  exact measurable_switchedCox_twoPhase
    (measurable_rawH .swChannelCells) measurable_chSwRate
    (fun m => measurable_const.mul (measurable_sigmoid.comp
      ((((measurable_const.add (measurable_const.mul measurable_xiCh)).add
        (measurable_const.mul (measurable_rawH (.chRegimeParam 0 m)))).comp
          measurable_fst).add
        (((measurable_sigmoid.comp (measurable_const.mul
            (measurable_rawH (.chRegimeParam 1 m)))).comp measurable_fst).mul
          (measurable_real_tanh.comp (measurable_chGP measurable_fst measurable_snd))))))
    (fun m => measurable_sigmoid.comp ((measurable_const.sub
      (measurable_const.mul measurable_xiCh)).add
        (measurable_const.mul (measurable_rawH (.chRegimeParam 4 m)))))
    (fun m => measurable_logNorm (measurable_const.add (measurable_const.mul measurable_xiCh))
      measurable_const (measurable_rawH (.chRegimeParam 2 m)))
    (fun m => measurable_logNorm (measurable_const.add (measurable_const.mul measurable_xiCh))
      measurable_const (measurable_rawH (.chRegimeParam 3 m)))
    (fun m => measurable_rawD (.chStormCells 0 m))
    (fun m => measurable_rawD (.chStormCells 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun p _ => continuous_const.mul (continuous_sigmoid.comp (continuous_const.add
      (continuous_const.mul (continuous_tanh.comp (continuous_chGP p))))))
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le).trans (by norm_num))
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_macHolPaused (i j : H) :
    Measurable (fun p : UnifiedSpace H R => PathSample.macHolPaused (hyp p) (dyn p) i j)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.macHolPaused (hyp p) (dyn p) i j) (Set.Ici t) t := by
  have hpt : ∀ p : UnifiedSpace H R, PathSample.macHolPaused (hyp p) (dyn p) i j
      = switchedCox (hyp p (.swLinkCells i j)) (PathSample.linkSwRate (hyp p) i j)
          (fun m _ => (1 / 2 : ℝ) * PathSample.macHolLoad (hyp p) i j m
            / ((1 / 2) * PathSample.macHolMean (hyp p) i j m
              + (1 - 1 / 2) * PathSample.macHolMean (hyp p) i j m))
          (fun m _ => (1 - 1 / 2 : ℝ) * PathSample.macHolLoad (hyp p) i j m
            / ((1 / 2) * PathSample.macHolMean (hyp p) i j m
              + (1 - 1 / 2) * PathSample.macHolMean (hyp p) i j m))
          (PathSample.macHolMean (hyp p) i j) (PathSample.macHolMean (hyp p) i j)
          (fun m => dyn p (.macHolCells i j 0 m)) (fun m => dyn p (.macHolCells i j 1 m)) := by
    intro p; unfold PathSample.macHolPaused; dsimp only
    have hr1 : (fun m (_ : Time) => PathSample.macHolLoad (hyp p) i j m
          / (2 * PathSample.macHolMean (hyp p) i j m))
        = fun m _ => (1 / 2 : ℝ) * PathSample.macHolLoad (hyp p) i j m
            / ((1 / 2) * PathSample.macHolMean (hyp p) i j m
              + (1 - 1 / 2) * PathSample.macHolMean (hyp p) i j m) := by funext m _; ring
    have hr2 : (fun m (_ : Time) => PathSample.macHolLoad (hyp p) i j m
          / (2 * PathSample.macHolMean (hyp p) i j m))
        = fun m _ => (1 - 1 / 2 : ℝ) * PathSample.macHolLoad (hyp p) i j m
            / ((1 / 2) * PathSample.macHolMean (hyp p) i j m
              + (1 - 1 / 2) * PathSample.macHolMean (hyp p) i j m) := by funext m _; ring
    exact congrArg (fun f => switchedCox _ _ f _ _ _ _ _) hr1 |>.trans
      (congrArg (fun f => switchedCox _ _ _ f _ _ _ _) hr2)
  simp_rw [hpt]
  have hm_load : ∀ m : ℤ, Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.macHolLoad (hyp q.1) i j m := fun m => by
    unfold PathSample.macHolLoad
    exact (measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul (measurable_xiPairNet i j))).add
        (measurable_const.mul (measurable_rawH (.linkMacHolParam i j 0 m)))))).comp measurable_fst
  have hm_mean : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      PathSample.macHolMean (hyp p) i j m := fun m => by
    unfold PathSample.macHolMean
    exact measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.linkMacHolParam i j 1 m))
  exact measurable_switchedCox_twoPhase
    (load := fun p m _ => PathSample.macHolLoad (hyp p) i j m)
    (w := fun _ _ => (1 / 2 : ℝ))
    (measurable_rawH (.swLinkCells i j)) (measurable_linkSwRate i j)
    hm_load (fun _ => measurable_const) hm_mean hm_mean
    (fun m => measurable_rawD (.macHolCells i j 0 m))
    (fun m => measurable_rawD (.macHolCells i j 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ _ => continuous_const)
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le).trans (by norm_num))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_devBiasEp (dep : Deployment H R) (x : Option (Fin R)) :
    Measurable (fun p : UnifiedSpace H R => PathSample.devBiasEp (hyp p) (dyn p) dep x)
    ∧ ∀ (p : UnifiedSpace H R) (t : Time),
        ContinuousWithinAt (PathSample.devBiasEp (hyp p) (dyn p) dep x) (Set.Ici t) t := by
  set h := PathSample.devHost dep x
  have hpt : ∀ p : UnifiedSpace H R, PathSample.devBiasEp (hyp p) (dyn p) dep x
      = switchedCox (hyp p (.swHostCells h)) (PathSample.hostSwRate (hyp p) h)
          (fun m _ => (1 / 2 : ℝ) * PathSample.devBiasLoad (hyp p) dep x m
            / ((1 / 2) * PathSample.devBiasMean (hyp p) x m
              + (1 - 1 / 2) * PathSample.devBiasMean (hyp p) x m))
          (fun m _ => (1 - 1 / 2 : ℝ) * PathSample.devBiasLoad (hyp p) dep x m
            / ((1 / 2) * PathSample.devBiasMean (hyp p) x m
              + (1 - 1 / 2) * PathSample.devBiasMean (hyp p) x m))
          (PathSample.devBiasMean (hyp p) x) (PathSample.devBiasMean (hyp p) x)
          (fun m => dyn p (.devBiasCells x 0 m)) (fun m => dyn p (.devBiasCells x 1 m)) := by
    intro p; unfold PathSample.devBiasEp; dsimp only
    have hr1 : (fun m (_ : Time) => PathSample.devBiasLoad (hyp p) dep x m
          / (2 * PathSample.devBiasMean (hyp p) x m))
        = fun m _ => (1 / 2 : ℝ) * PathSample.devBiasLoad (hyp p) dep x m
            / ((1 / 2) * PathSample.devBiasMean (hyp p) x m
              + (1 - 1 / 2) * PathSample.devBiasMean (hyp p) x m) := by funext m _; ring
    have hr2 : (fun m (_ : Time) => PathSample.devBiasLoad (hyp p) dep x m
          / (2 * PathSample.devBiasMean (hyp p) x m))
        = fun m _ => (1 - 1 / 2 : ℝ) * PathSample.devBiasLoad (hyp p) dep x m
            / ((1 / 2) * PathSample.devBiasMean (hyp p) x m
              + (1 - 1 / 2) * PathSample.devBiasMean (hyp p) x m) := by funext m _; ring
    exact congrArg (fun f => switchedCox _ _ f _ _ _ _ _) hr1 |>.trans
      (congrArg (fun f => switchedCox _ _ _ f _ _ _ _) hr2)
  simp_rw [hpt]
  have hm_load : ∀ m : ℤ, Measurable fun q : UnifiedSpace H R × Time =>
      PathSample.devBiasLoad (hyp q.1) dep x m := fun m => by
    unfold PathSample.devBiasLoad
    exact (measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul (measurable_xiOs h))).add
        (measurable_const.mul (measurable_rawH (.devBiasParam x 0 m)))))).comp measurable_fst
  have hm_mean : ∀ m : ℤ, Measurable fun p : UnifiedSpace H R =>
      PathSample.devBiasMean (hyp p) x m := fun m => by
    unfold PathSample.devBiasMean
    exact measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.devBiasParam x 1 m))
  exact measurable_switchedCox_twoPhase
    (load := fun p m _ => PathSample.devBiasLoad (hyp p) dep x m)
    (w := fun _ _ => (1 / 2 : ℝ))
    (measurable_rawH (.swHostCells h)) (measurable_hostSwRate h)
    hm_load (fun _ => measurable_const) hm_mean hm_mean
    (fun m => measurable_rawD (.devBiasCells x 0 m))
    (fun m => measurable_rawD (.devBiasCells x 1 m))
    (fun _ => (PathSample.logNorm_pos _ _ _).le)
    (fun _ _ => continuous_const)
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le).trans (by norm_num))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)

private theorem measurable_backlog_macHolPaused {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.macHolPaused (hyp (q x)) (dyn (q x)) i j) (τ x) :=
  measurable_backlog_of_pair (measurable_macHolPaused i j) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_backlog_devBiasEp {β : Type*} [MeasurableSpace β]
    (dep : Deployment H R) (d : Option (Fin R))
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.devBiasEp (hyp (q x)) (dyn (q x)) dep d) (τ x) :=
  measurable_backlog_of_pair (measurable_devBiasEp dep d) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_beaconWait {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => PathSample.beaconWait (hyp (q x)) (dyn (q x)) i j (τ x) := by
  unfold PathSample.beaconWait PathSample.beaconPeriod PathSample.beaconAmp
  have hT : Measurable fun x =>
      PathSample.logNorm (Real.log (1 / 10)) (1 / 5) (hyp (q x) (.linkBeaconPerG i j)) :=
    (measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.linkBeaconPerG i j))).comp hq
  have hm := measurable_linkRegime i j hq hτ
  have hamp : Measurable fun x => (9 / 10 : ℝ) * sigmoid (-12 + 4 * PathSample.xiPairNet (hyp (q x))
      i j + (2 / 5) * hyp (q x) (.linkBeaconAmpParam i j (PathSample.linkRegime (hyp (q x)) i j
        (τ x)))) :=
    measurable_const.mul (measurable_sigmoid.comp
      ((measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).comp hq))).add
        (measurable_const.mul (measurable_int_lookup
          (fun m => (measurable_rawH (.linkBeaconAmpParam i j m)).comp hq) hm))))
  exact (hamp.mul hT).mul (measurable_const.sub (measurable_fract.comp
    ((hτ.div hT).add ((measurable_rawD (.linkBeaconPhaseU i j)).comp hq))))

private theorem measurable_devBiasStep (dep : Deployment H R) (x : Option (Fin R))
    {t : UnifiedSpace H R → Time} (ht : Measurable t) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devBiasStep (hyp p) (dyn p) dep x (t p) := by
  unfold PathSample.devBiasStep
  let h := PathSample.devHost dep x
  have hm := measurable_hostRegime h measurable_id ht
  have hamp : Measurable fun p : UnifiedSpace H R =>
      PathSample.logNorm (Real.log (1 / 20)) (1 / 2)
        (hyp p (.devBiasParam x 2 (PathSample.hostRegime (hyp p) h (t p)))) :=
    measurable_logNorm measurable_const measurable_const
      (measurable_int_lookup (fun m => measurable_rawH (.devBiasParam x 2 m)) hm)
  have hsgn : Measurable fun p : UnifiedSpace H R =>
      if 0 ≤ hyp p (.devBiasParam x 3 (PathSample.hostRegime (hyp p) h (t p))) then (1 : ℝ)
      else -1 :=
    Measurable.ite (measurableSet_le measurable_const
      (measurable_int_lookup (fun m => measurable_rawH (.devBiasParam x 3 m)) hm))
      measurable_const measurable_const
  exact Measurable.ite
    (measurableSet_lt measurable_const (measurable_backlog_devBiasEp dep x measurable_id ht))
    (hsgn.mul hamp) measurable_const

private theorem measurable_backlog_hostPaused {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.hostPaused (hyp (q x)) (dyn (q x)) h) (τ x) :=
  measurable_backlog_of_pair (measurable_hostPaused h) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_backlog_mediumStorm {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.mediumStorm (hyp (q x)) (dyn (q x)) h) (τ x) :=
  measurable_backlog_of_pair (measurable_mediumStorm h) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_backlog_linkPaused {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.linkPaused (hyp (q x)) (dyn (q x)) i j) (τ x) :=
  measurable_backlog_of_pair (measurable_linkPaused i j) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_backlog_outage {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.outage (hyp (q x)) (dyn (q x)) i j) (τ x) :=
  measurable_backlog_of_pair (measurable_outage i j) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_backlog_stormLoss {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.stormLoss (hyp (q x)) (dyn (q x)) i j) (τ x) :=
  measurable_backlog_of_pair (measurable_stormLoss i j) (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

private theorem measurable_backlog_channelStorm {β : Type*} [MeasurableSpace β]
    {q : β → UnifiedSpace H R} {τ : β → Time} (hq : Measurable q) (hτ : Measurable τ) :
    Measurable fun x => backlog (PathSample.channelStorm (hyp (q x)) (dyn (q x))) (τ x) :=
  measurable_backlog_of_pair measurable_channelStorm (fun _ => switchedCox_tame ..)
    (fun _ => switchedCox_monotone ..) hq hτ

/-! ### Dynamic link baseline, jitter, MAC retries, storm couplings, drops, and delivery -/

private theorem measurable_dynBaseDelay {β : Type*} [MeasurableSpace β] [DecidableEq H] (i j : H)
    {q : β → UnifiedSpace H R} {rel ct : β → Time}
    (hq : Measurable q) (hrel : Measurable rel) (hct : Measurable ct) :
    Measurable fun x => PathSample.dynBaseDelay (hyp (q x)) (dyn (q x)) i j (rel x) (ct x) := by
  unfold PathSample.dynBaseDelay
  have hm := measurable_linkRegime i j hq hrel
  have hp15 := measurable_int_lookup
    (fun m => (measurable_rawH (.linkRegimeParam i j 15 m)).comp hq) hm
  have hp16 := measurable_int_lookup
    (fun m => (measurable_rawH (.linkRegimeParam i j 16 m)).comp hq) hm
  have hp18 := measurable_int_lookup
    (fun m => (measurable_rawH (.linkRegimeParam i j 18 m)).comp hq) hm
  have hwn := (measurable_xiPairNet i j).comp hq
  have hjmpClk : Measurable fun x => cumIntensity (hyp (q x) (.swLinkCells i j))
      (PathSample.linkSwRate (hyp (q x)) i j) (PathSample.routeJumpRate (hyp (q x)) i j) (rel x) :=
    measurable_cumIntensity_comp
      (measurable_paused_eval ((measurable_rawH (.swLinkCells i j)).comp (hq.comp measurable_fst))
        measurable_snd)
      ((measurable_linkSwRate i j).comp hq)
      (fun m => (measurable_logNorm measurable_const measurable_const
        (measurable_rawH (.linkRegimeParam i j 17 m))).comp hq) hrel
  have hjmpIdx : Measurable fun x =>
      ⌊dyn (q x) (.routeJumpCount i j) (cumIntensity (hyp (q x) (.swLinkCells i j))
        (PathSample.linkSwRate (hyp (q x)) i j)
        (PathSample.routeJumpRate (hyp (q x)) i j) (rel x))⌋ :=
    Int.measurable_floor.comp
      (measurable_paused_eval ((measurable_rawD (.routeJumpCount i j)).comp hq) hjmpClk)
  have hjmpExp := measurable_int_lookup (fun n => (measurable_rawD (.routeJumpExp i j n)).comp hq)
    hjmpIdx
  refine (((measurable_logNorm (measurable_const.add (measurable_const.mul hwn)) measurable_const
    hp15).mul (continuous_unitMod.measurable.comp (measurable_pairGP i j hq hct))).add
    ((measurable_logNorm (measurable_const.add (measurable_const.mul
      (hwn.add (measurable_const.mul ((measurable_xiPair i j).comp hq))))) measurable_const
      hp16).mul (continuous_unitMod.measurable.comp (measurable_linkGP i j 3 hq hrel)))).add
    ((measurable_logNorm (measurable_const.add (measurable_const.mul hwn)) measurable_const
      hp18).mul (measurable_const.max hjmpExp))

private theorem measurable_txJitter {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.txJitter (hyp (q x)) (dyn (q x)) h (t x) := by
  unfold PathSample.txJitter
  have hm := measurable_hostRegime h hq ht
  have hclk : Measurable fun x => cumIntensity (hyp (q x) (.swHostCells h))
      (PathSample.hostSwRate (hyp (q x)) h) (PathSample.txJitRate (hyp (q x)) h) (t x) :=
    measurable_cumIntensity_comp
      (measurable_paused_eval ((measurable_rawH (.swHostCells h)).comp (hq.comp measurable_fst))
        measurable_snd)
      ((measurable_hostSwRate h).comp hq)
      (fun m => (measurable_logNorm
        (measurable_const.add (measurable_const.mul (measurable_xiNet h)))
        measurable_const (measurable_rawH (.hostRegimeParam h 10 m))).comp hq) ht
  refine ((measurable_logNorm (measurable_const.add (measurable_const.mul
    ((measurable_xiNet h).comp hq))) measurable_const
    (measurable_int_lookup (fun m => (measurable_rawH (.hostRegimeParam h 11 m)).comp hq) hm)).mul
    (Real.measurable_exp.comp ((measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_int_lookup
        (fun m => (measurable_rawH (.hostRegimeParam h 12 m)).comp hq) hm)))).mul
      (measurable_real_tanh.comp (measurable_hostGP h 2 hq ht))))).mul
    (measurable_const.max (measurable_int_lookup
      (fun n => (measurable_rawD (.txJitExp h n)).comp hq)
      (Int.measurable_floor.comp
        (measurable_paused_eval ((measurable_rawD (.txJitCount h)).comp hq) hclk))))

private theorem measurable_rxJitter {β : Type*} [MeasurableSpace β] (h : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.rxJitter (hyp (q x)) (dyn (q x)) h (t x) := by
  unfold PathSample.rxJitter
  have hm := measurable_hostRegime h hq ht
  have hclk : Measurable fun x => cumIntensity (hyp (q x) (.swHostCells h))
      (PathSample.hostSwRate (hyp (q x)) h) (PathSample.rxJitRate (hyp (q x)) h) (t x) :=
    measurable_cumIntensity_comp
      (measurable_paused_eval ((measurable_rawH (.swHostCells h)).comp (hq.comp measurable_fst))
        measurable_snd)
      ((measurable_hostSwRate h).comp hq)
      (fun m => (measurable_logNorm
        (measurable_const.add (measurable_const.mul (measurable_xiNet h)))
        measurable_const (measurable_rawH (.hostRegimeParam h 13 m))).comp hq) ht
  refine ((measurable_logNorm (measurable_const.add (measurable_const.mul
    ((measurable_xiNet h).comp hq))) measurable_const
    (measurable_int_lookup (fun m => (measurable_rawH (.hostRegimeParam h 14 m)).comp hq) hm)).mul
    (Real.measurable_exp.comp ((measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_int_lookup
        (fun m => (measurable_rawH (.hostRegimeParam h 15 m)).comp hq) hm)))).mul
      (measurable_real_tanh.comp (measurable_hostGP h 3 hq ht))))).mul
    (measurable_const.max (measurable_int_lookup
      (fun n => (measurable_rawD (.rxJitExp h n)).comp hq)
      (Int.measurable_floor.comp
        (measurable_paused_eval ((measurable_rawD (.rxJitCount h)).comp hq) hclk))))

private theorem measurable_ownJitter {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.ownJitter (hyp (q x)) (dyn (q x)) i j (t x) := by
  unfold PathSample.ownJitter
  have hm := measurable_linkRegime i j hq ht
  have hclk : Measurable fun x => cumIntensity (hyp (q x) (.swLinkCells i j))
      (PathSample.linkSwRate (hyp (q x)) i j) (PathSample.ownJitRate (hyp (q x)) i j) (t x) :=
    measurable_cumIntensity_comp
      (measurable_paused_eval ((measurable_rawH (.swLinkCells i j)).comp (hq.comp measurable_fst))
        measurable_snd)
      ((measurable_linkSwRate i j).comp hq)
      (fun m => (measurable_logNorm (measurable_const.add
        (measurable_const.mul (measurable_xiPairNet i j)))
        measurable_const (measurable_rawH (.linkRegimeParam i j 19 m))).comp hq) ht
  refine ((measurable_logNorm (measurable_const.add (measurable_const.mul
    ((measurable_xiPairNet i j).comp hq))) measurable_const
    (measurable_int_lookup (fun m => (measurable_rawH (.linkRegimeParam i j 20 m)).comp hq) hm)).mul
    (Real.measurable_exp.comp ((measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_int_lookup
        (fun m => (measurable_rawH (.linkRegimeParam i j 21 m)).comp hq) hm)))).mul
      (measurable_real_tanh.comp (measurable_linkGP i j 4 hq ht))))).mul
    (measurable_const.max (measurable_int_lookup
      (fun n => (measurable_rawD (.ownJitExp i j n)).comp hq)
      (Int.measurable_floor.comp
        (measurable_paused_eval ((measurable_rawD (.ownJitCount i j)).comp hq) hclk))))

private theorem measurable_pktJitter {β : Type*} [MeasurableSpace β] (i j : H) (n : ℕ)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.pktJitter (hyp (q x)) (dyn (q x)) i j (t x) n := by
  unfold PathSample.pktJitter
  have hm := measurable_linkRegime i j hq ht
  refine ((measurable_logNorm (measurable_const.add (measurable_const.mul
    ((measurable_xiPairNet i j).comp hq))) measurable_const
    (measurable_int_lookup (fun m => (measurable_rawH (.linkRegimeParam i j 22 m)).comp hq) hm)).mul
    (Real.measurable_exp.comp ((measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul (measurable_int_lookup
        (fun m => (measurable_rawH (.linkRegimeParam i j 23 m)).comp hq) hm)))).mul
      (measurable_real_tanh.comp (measurable_linkGP i j 5 hq ht))))).mul
    (measurable_const.max ((measurable_rawD (.pktJitExp i j n)).comp hq))

private theorem measurable_macFailProb {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {rel ct sb chb : β → Time}
    (hq : Measurable q) (hrel : Measurable rel) (hct : Measurable ct)
    (hsb : Measurable sb) (hchb : Measurable chb) :
    Measurable fun x => PathSample.macFailProb (hyp (q x)) i j (rel x) (ct x) (sb x) (chb x) := by
  unfold PathSample.macFailProb
  have hm := measurable_linkRegime i j hq hrel
  have hboost : Measurable fun x =>
      (if 0 < sb x then (1 : ℝ) else 0) + (if 0 < chb x then (1 : ℝ) else 0) :=
    (Measurable.ite (measurableSet_lt measurable_const hsb) measurable_const measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const)
  refine measurable_const.mul (measurable_sigmoid.comp ?_)
  exact ((((measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).comp hq))).add
    (measurable_const.mul (measurable_int_lookup
      (fun m => (measurable_rawH (.linkRegimeParam i j 28 m)).comp hq) hm))).add
    (measurable_const.mul (measurable_real_tanh.comp (measurable_linkGP i j 6 hq hrel)))).add
    (measurable_const.mul (measurable_real_tanh.comp (measurable_chGP hq hct)))).add hboost

private theorem measurable_macRetryBackoff {β : Type*} [MeasurableSpace β]
    {p u : β → ℝ} (hp : Measurable p) (hu : Measurable u) :
    Measurable fun x => macRetryBackoff (p x) (u x) := by
  unfold macRetryBackoff
  exact Measurable.ite (measurableSet_lt hu (hp.pow_const 4)) measurable_const
    (Measurable.ite (measurableSet_lt hu (hp.pow_const 3)) measurable_const
      (Measurable.ite (measurableSet_lt hu (hp.pow_const 2)) measurable_const
        (Measurable.ite (measurableSet_lt hu hp) measurable_const measurable_const)))

private theorem measurable_macRetryDelay {β : Type*} [MeasurableSpace β] (i j : H) (n : ℕ)
    {q : β → UnifiedSpace H R} {rel ct sb chb : β → Time}
    (hq : Measurable q) (hrel : Measurable rel) (hct : Measurable ct)
    (hsb : Measurable sb) (hchb : Measurable chb) :
    Measurable fun x =>
      PathSample.macRetryDelay (hyp (q x)) (dyn (q x)) i j (rel x) (ct x) (sb x) (chb x) n := by
  unfold PathSample.macRetryDelay PathSample.macRetrySlot
  have hm := measurable_linkRegime i j hq hrel
  refine ((measurable_macRetryBackoff (measurable_macFailProb i j hq hrel hct hsb hchb)
    ((measurable_rawD (.pktMacU i j n)).comp hq)).mul
    (measurable_logNorm (measurable_const.add (measurable_const.mul
      ((measurable_xiPairNet i j).comp hq))) measurable_const
      (measurable_int_lookup (fun m => (measurable_rawH (.linkRegimeParam i j 29 m)).comp hq)
        hm))).mul (measurable_const.max ((measurable_rawD (.pktMacExp i j n)).comp hq))

private theorem measurable_stormCouplingAt {β : Type*} [MeasurableSpace β] (i : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.stormCouplingAt (hyp (q x)) i (t x) := by
  unfold PathSample.stormCouplingAt
  have hm := measurable_hostRegime i hq ht
  exact (measurable_sigmoid.comp ((measurable_const.add (measurable_const.mul
    ((measurable_xiNet i).comp hq))).add (measurable_const.mul
      (measurable_int_lookup (fun m => (measurable_rawH (.hostRegimeParam i 16 m)).comp hq) hm))))
    |>.mul (Real.measurable_exp.comp (measurable_const.mul
      (measurable_real_tanh.comp (measurable_hostGP i 1 hq ht))))

private theorem measurable_stormJitterFactorAt {β : Type*} [MeasurableSpace β] (i : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.stormJitterFactorAt (hyp (q x)) i (t x) := by
  unfold PathSample.stormJitterFactorAt
  have hm := measurable_hostRegime i hq ht
  exact (measurable_logNorm (measurable_const.add (measurable_const.mul
    ((measurable_xiNet i).comp hq))) measurable_const
    (measurable_int_lookup (fun m => (measurable_rawH (.hostRegimeParam i 17 m)).comp hq) hm))
    |>.mul (Real.measurable_exp.comp (measurable_const.mul
      (measurable_real_tanh.comp (measurable_hostGP i 1 hq ht))))

private theorem measurable_channelCouplingAt {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {rel ct : β → Time}
    (hq : Measurable q) (hrel : Measurable rel) (hct : Measurable ct) :
    Measurable fun x => PathSample.channelCouplingAt (hyp (q x)) i j (rel x) (ct x) := by
  unfold PathSample.channelCouplingAt
  have hm := measurable_linkRegime i j hq hrel
  exact (measurable_sigmoid.comp ((measurable_const.add (measurable_const.mul
    ((measurable_xiPairNet i j).comp hq))).add (measurable_const.mul
      (measurable_int_lookup (fun m => (measurable_rawH (.linkRegimeParam i j 24 m)).comp hq) hm))))
    |>.mul (Real.measurable_exp.comp (measurable_const.mul
      (measurable_real_tanh.comp (measurable_chGP hq hct))))

private theorem measurable_channelJitterFactorAt {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {rel ct : β → Time}
    (hq : Measurable q) (hrel : Measurable rel) (hct : Measurable ct) :
    Measurable fun x => PathSample.channelJitterFactorAt (hyp (q x)) i j (rel x) (ct x) := by
  unfold PathSample.channelJitterFactorAt
  have hm := measurable_linkRegime i j hq hrel
  exact (measurable_logNorm (measurable_const.add (measurable_const.mul
    ((measurable_xiPairNet i j).comp hq))) measurable_const
    (measurable_int_lookup (fun m => (measurable_rawH (.linkRegimeParam i j 25 m)).comp hq) hm))
    |>.mul (Real.measurable_exp.comp (measurable_const.mul
      (measurable_real_tanh.comp (measurable_chGP hq hct))))

private theorem measurable_dropProbAt {β : Type*} [MeasurableSpace β] (i j : H)
    {q : β → UnifiedSpace H R} {t : β → Time} (hq : Measurable q) (ht : Measurable t) :
    Measurable fun x => PathSample.dropProbAt (hyp (q x)) i j (t x) := by
  unfold PathSample.dropProbAt
  have hm := measurable_linkRegime i j hq ht
  refine measurable_sigmoid.comp ?_
  exact ((measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).comp hq))).add
    (measurable_const.mul (measurable_int_lookup
      (fun m => (measurable_rawH (.linkRegimeParam i j 26 m)).comp hq) hm))).add
    ((measurable_sigmoid.comp (measurable_const.mul (measurable_int_lookup
      (fun m => (measurable_rawH (.linkRegimeParam i j 27 m)).comp hq) hm))).mul
      (measurable_real_tanh.comp (measurable_linkGP i j 6 hq ht)))

private theorem measurable_leaves (i : H) :
    Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.leaves (hyp x.1) (dyn x.1) i x.2 :=
  measurable_snd.add (measurable_backlog_hostPaused i measurable_fst measurable_snd)

theorem measurable_released (i j : H) :
    Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.released (extractHyper x.1.1) (extractDyn x.1.2) i j x.2 :=
  (measurable_leaves i).add (measurable_backlog_linkPaused i j measurable_fst (measurable_leaves i))

private theorem measurable_channelTime [DecidableEq H] (dep : Deployment H R) (i : H) :
    Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.channelTime (hyp x.1) (dyn x.1) dep i x.2 :=
  (measurable_leaves i).add
    (((measurable_baseSplit i dep.sender).mul
      (measurable_baseRtt i dep.sender)).comp measurable_fst)

/-- MAC time at the actual release, including both storm backlogs. -/
def macDelayAtSend [DecidableEq H] (dep : Deployment H R) (i j : H) (q : ℕ)
    (p : UnifiedSpace H R) (s : Time) : Time :=
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let ct := PathSample.channelTime θ ω dep i s
  PathSample.macRetryDelay θ ω i j (PathSample.released θ ω i j s) ct
    (GenerativeWorld.backlog (PathSample.mediumStorm θ ω i) (PathSample.leaves θ ω i s))
    (GenerativeWorld.backlog (PathSample.channelStorm θ ω) ct) q

theorem measurable_macDelayAtSend [DecidableEq H] (dep : Deployment H R) (i j : H) (q : ℕ) :
    Measurable fun x : UnifiedSpace H R × Time => macDelayAtSend dep i j q x.1 x.2 := by
  have hct := measurable_channelTime dep i
  exact measurable_macRetryDelay i j q measurable_fst (measurable_released i j) hct
    (measurable_backlog_mediumStorm i measurable_fst (measurable_leaves i))
    (measurable_backlog_channelStorm measurable_fst hct)

private theorem measurableSet_lost_fixed [DecidableEq H] (dep : Deployment H R)
    (i j : H) (n : ℕ) :
    MeasurableSet {x : UnifiedSpace H R × Time |
      PathSample.lost (hyp x.1) (dyn x.1) dep i j x.2 n} := by
  have hlv := measurable_leaves (R := R) i
  have hrel := measurable_released (R := R) i j
  have hct := measurable_channelTime dep i
  have hsb := measurable_backlog_mediumStorm (R := R) i measurable_fst hlv
  have hchb := measurable_backlog_channelStorm (R := R) measurable_fst hct
  have h1 : MeasurableSet {x : UnifiedSpace H R × Time |
      0 < backlog (PathSample.outage (hyp x.1) (dyn x.1) i j)
        (PathSample.released (hyp x.1) (dyn x.1) i j x.2)} :=
    measurableSet_lt measurable_const (measurable_backlog_outage i j measurable_fst hrel)
  have h2 : MeasurableSet {x : UnifiedSpace H R × Time |
      dyn x.1 (.pktMacU i j n)
        < PathSample.macFailProb (hyp x.1) i j (PathSample.released (hyp x.1) (dyn x.1) i j x.2)
            (PathSample.channelTime (hyp x.1) (dyn x.1) dep i x.2)
            (backlog (PathSample.mediumStorm (hyp x.1) (dyn x.1) i)
              (PathSample.leaves (hyp x.1) (dyn x.1) i x.2))
            (backlog (PathSample.channelStorm (hyp x.1) (dyn x.1))
              (PathSample.channelTime (hyp x.1) (dyn x.1) dep i x.2)) ^ 5} :=
    measurableSet_lt ((measurable_rawD (.pktMacU i j n)).comp measurable_fst)
      ((measurable_macFailProb i j measurable_fst hrel hct hsb hchb).pow_const 5)
  have h3 : MeasurableSet {x : UnifiedSpace H R × Time |
      dyn x.1 (.pktDropU i j n)
        < PathSample.dropProbAt (hyp x.1) i j
            (PathSample.released (hyp x.1) (dyn x.1) i j x.2)} :=
    measurableSet_lt ((measurable_rawD (.pktDropU i j n)).comp measurable_fst)
      (measurable_dropProbAt i j measurable_fst hrel)
  have h4 : MeasurableSet {x : UnifiedSpace H R × Time |
      (0 < backlog (PathSample.mediumStorm (hyp x.1) (dyn x.1) i)
            (PathSample.leaves (hyp x.1) (dyn x.1) i x.2)
        ∨ 0 < backlog (PathSample.channelStorm (hyp x.1) (dyn x.1))
            (PathSample.channelTime (hyp x.1) (dyn x.1) dep i x.2))
      ∧ 0 < backlog (PathSample.stormLoss (hyp x.1) (dyn x.1) i j)
          (PathSample.leaves (hyp x.1) (dyn x.1) i x.2)} :=
    ((measurableSet_lt measurable_const hsb).union (measurableSet_lt measurable_const hchb)).inter
      (measurableSet_lt measurable_const (measurable_backlog_stormLoss i j measurable_fst hlv))
  exact h1.union (h2.union (h3.union h4))

private theorem measurable_arrivesAtRx_fixed [DecidableEq H] (dep : Deployment H R)
    (i j : H) (n : ℕ) :
    Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.arrivesAtRx (hyp x.1) (dyn x.1) dep i j x.2 n := by
  unfold PathSample.arrivesAtRx
  have hlv := measurable_leaves (R := R) i
  have hrel := measurable_released (R := R) i j
  have hct := measurable_channelTime dep i
  have hsb := measurable_backlog_mediumStorm (R := R) i measurable_fst hlv
  have hchb := measurable_backlog_channelStorm (R := R) measurable_fst hct
  have hjsc : Measurable fun x : UnifiedSpace H R × Time =>
      1 + (if 0 < backlog (PathSample.mediumStorm (hyp x.1) (dyn x.1) i)
              (PathSample.leaves (hyp x.1) (dyn x.1) i x.2)
            then PathSample.stormJitterFactorAt (hyp x.1) i
              (PathSample.leaves (hyp x.1) (dyn x.1) i x.2) else 0)
        + (if 0 < backlog (PathSample.channelStorm (hyp x.1) (dyn x.1))
              (PathSample.channelTime (hyp x.1) (dyn x.1) dep i x.2)
            then PathSample.channelJitterFactorAt (hyp x.1) i j
              (PathSample.released (hyp x.1) (dyn x.1) i j x.2)
              (PathSample.channelTime (hyp x.1) (dyn x.1) dep i x.2) else 0) :=
    (measurable_const.add (Measurable.ite (measurableSet_lt measurable_const hsb)
      (measurable_stormJitterFactorAt i measurable_fst hlv) measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const hchb)
        (measurable_channelJitterFactorAt i j measurable_fst hrel hct) measurable_const)
  have hhol : Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.released (hyp x.1) (dyn x.1) i j x.2
        + backlog (PathSample.macHolPaused (hyp x.1) (dyn x.1) i j)
            (PathSample.released (hyp x.1) (dyn x.1) i j x.2) :=
    hrel.add (measurable_backlog_macHolPaused i j measurable_fst hrel)
  have htx : Measurable fun x : UnifiedSpace H R × Time =>
      (PathSample.released (hyp x.1) (dyn x.1) i j x.2
        + backlog (PathSample.macHolPaused (hyp x.1) (dyn x.1) i j)
            (PathSample.released (hyp x.1) (dyn x.1) i j x.2))
        + PathSample.beaconWait (hyp x.1) (dyn x.1) i j
            (PathSample.released (hyp x.1) (dyn x.1) i j x.2
              + backlog (PathSample.macHolPaused (hyp x.1) (dyn x.1) i j)
                  (PathSample.released (hyp x.1) (dyn x.1) i j x.2)) :=
    hhol.add (measurable_beaconWait i j measurable_fst hhol)
  exact ((((((((htx.add ((measurable_txNicBase i).comp measurable_fst)).add
    ((measurable_stormCouplingAt i measurable_fst hlv).mul hsb)).add
    ((measurable_channelCouplingAt i j measurable_fst hrel hct).mul hchb)).add
    (measurable_txJitter i measurable_fst hlv)).add
    (((measurable_baseSplit i j).mul (measurable_baseRtt i j)).comp measurable_fst)).add
    (measurable_dynBaseDelay i j measurable_fst hrel hct)).add
    (measurable_macRetryDelay i j n measurable_fst hrel hct hsb hchb)).add
    (hjsc.mul (measurable_ownJitter i j measurable_fst hrel))).add
    (measurable_pktJitter i j n measurable_fst hrel)

private theorem measurable_reaches_fixed [DecidableEq H] (dep : Deployment H R)
    (i j : H) (n : ℕ) :
    Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.reaches (hyp x.1) (dyn x.1) dep i j x.2 n := by
  unfold PathSample.reaches
  have ha := measurable_arrivesAtRx_fixed dep i j n
  exact (ha.add ((measurable_rxNicBase j).comp measurable_fst)).add
    (measurable_rxJitter j measurable_fst ha)

private theorem measurable_observed_fixed [DecidableEq H] (dep : Deployment H R)
    (i j : H) (n : ℕ) :
    Measurable fun x : UnifiedSpace H R × Time =>
      PathSample.observed (hyp x.1) (dyn x.1) dep i j x.2 n :=
  (measurable_reaches_fixed dep i j n).add
    (measurable_backlog_hostPaused j measurable_fst (measurable_reaches_fixed dep i j n))

private theorem measurable_delivery [DecidableEq H] (dep : Deployment H R) (i j : H) :
    Measurable fun z : (UnifiedSpace H R × Time) × ℕ =>
      PathSample.delivery (hyp z.1.1) (dyn z.1.1) dep i j z.1.2 z.2 :=
  measurable_from_prod_countable_left fun n => by
    unfold PathSample.delivery
    exact Measurable.ite (measurableSet_lost_fixed dep i j n) measurable_const
      (measurable_some.comp (measurable_observed_fixed dep i j n))

private theorem measurable_reaches [DecidableEq H] (dep : Deployment H R) (i j : H) :
    Measurable fun z : (UnifiedSpace H R × Time) × ℕ =>
      PathSample.reaches (hyp z.1.1) (dyn z.1.1) dep i j z.1.2 z.2 :=
  measurable_from_prod_countable_left fun n => measurable_reaches_fixed dep i j n

/-! ### Device callbacks, timestamp reports, capture buffer, and time-varying target latency -/

private theorem measurable_devCbJitter (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {t : UnifiedSpace H R → Time} (ht : Measurable t) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (hyp p) (dyn p) dep x b (t p) := by
  unfold PathSample.devCbJitter
  have hm := measurable_hostRegime (PathSample.devHost dep x) measurable_id ht
  refine ((measurable_logNorm (measurable_const.add (measurable_const.mul
    (measurable_xiOs (PathSample.devHost dep x)))) measurable_const
    (measurable_int_lookup (fun m => measurable_rawH (.devRegimeParam x 0 m)) hm)).mul
    (Real.measurable_exp.comp ((measurable_sigmoid.comp (measurable_const.add
      (measurable_const.mul
        (measurable_int_lookup (fun m => measurable_rawH (.devRegimeParam x 1 m)) hm)))).mul
      (measurable_real_tanh.comp (measurable_devGP x 0 measurable_id ht))))).mul
    (measurable_const.max (measurable_rawD (.devCbExp x b)))

private theorem measurable_capturePrePause (dep : Deployment H R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => PathSample.capturePrePause (hyp p) (dyn p) dep b := by
  unfold PathSample.capturePrePause
  refine measurable_fifoMax (fun b' => ?_) b
  have hlast := measurable_captureAt dep ((b' + 1) * dep.devBlockSize none - 1)
  exact hlast.add (measurable_devCbJitter dep none b' hlast)

private theorem measurable_speakerPrePause (dep : Deployment H R) (r : Fin R) (b : ℕ) :
    Measurable fun p : UnifiedSpace H R => PathSample.speakerPrePause (hyp p) (dyn p) dep r b := by
  unfold PathSample.speakerPrePause
  refine measurable_fifoMax (fun b' => ?_) b
  have hreq := measurable_requestAt dep r b'
  exact hreq.add (measurable_devCbJitter dep (some (dep.device r)) b' hreq)

private theorem measurable_devTotalReportErr (dep : Deployment H R) (x : Option (Fin R)) (b : ℕ)
    {t q : UnifiedSpace H R → Time} (ht : Measurable t) (hq : Measurable q) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.devTotalReportErr (hyp p) (dyn p) dep x b (t p) (q p) := by
  unfold PathSample.devTotalReportErr
  let h := PathSample.devHost dep x
  have hm := measurable_hostRegime h measurable_id ht
  refine Measurable.add (Measurable.add (Measurable.add (Measurable.add ?_ ?_) ?_) ?_) ?_
  · refine ((measurable_logNorm measurable_const measurable_const
      (measurable_int_lookup (fun m => measurable_rawH (.devRegimeParam x 2 m)) hm)).mul
      (Real.measurable_exp.comp ((measurable_sigmoid.comp (measurable_const.add
        (measurable_const.mul (measurable_int_lookup
          (fun m => measurable_rawH (.devRegimeParam x 3 m)) hm)))).mul
        (measurable_real_tanh.comp (measurable_devGP x 1 measurable_id ht))))).mul
      (measurable_gp_eval (measurable_rawD (.devReportGP x))
        (ht.div (measurable_logNorm measurable_const measurable_const
          (measurable_rawH (.devReportTimeG x)))))
  · exact (measurable_logNorm measurable_const measurable_const
      (measurable_rawH (.devQuantStepG x))).mul
      ((measurable_fract.comp ((ht.div (measurable_logNorm measurable_const measurable_const
        (measurable_rawH (.devQuantStepG x)))).add (measurable_rawD (.devQuantU x 0)))).sub
        measurable_const)
  · exact Measurable.ite (measurableSet_lt (measurable_rawD (.devOutU x b))
      (measurable_const.mul (measurable_sigmoid.comp (((measurable_const.add
        (measurable_const.mul (measurable_xiOs h))).add
        (measurable_const.mul (measurable_int_lookup
          (fun m => measurable_rawH (.devRegimeParam x 4 m)) hm))).add
        (measurable_const.mul (measurable_real_tanh.comp
          (measurable_devGP x 2 measurable_id ht)))))))
      ((measurable_logNorm measurable_const measurable_const
        (measurable_int_lookup (fun m => measurable_rawH (.devRegimeParam x 5 m)) hm)).mul
        (measurable_rawD (.devOutJumpG x b))) measurable_const
  · exact ((measurable_logNorm (measurable_const.add (measurable_const.mul (measurable_xiOs h)))
      measurable_const
      (measurable_int_lookup (fun m => measurable_rawH (.devRegimeParam x 6 m)) hm)).mul
      (measurable_real_tanh.comp
        (measurable_int_lookup (fun m => measurable_rawH (.devRegimeParam x 7 m)) hm))).mul
      (measurable_backlog_hostPaused h measurable_id hq)
  · exact measurable_devBiasStep dep x ht

private theorem measurable_targetLatencyAt {t : UnifiedSpace H R → Time} (ht : Measurable t) :
    Measurable fun p : UnifiedSpace H R => PathSample.targetLatencyAt (hyp p) (t p) := by
  unfold PathSample.targetLatencyAt
  have hm := measurable_targetRegime measurable_id ht
  exact measurable_logNorm measurable_const measurable_const
    (measurable_int_lookup (fun m => measurable_rawH (.targetRegimeParam 0 m)) hm)

/-- **Every primitive observable of `unifiedWorld dep` is everywhere Borel measurable on
`UnifiedSpace H R`.** -/
theorem unifiedWorld_measurableWorld [DecidableEq H] (dep : Deployment H R) :
    MeasurableWorld dep (unifiedWorld dep) where
  sender_eq _ := rfl
  host_eq _ _ := rfl
  source_first_eq _ _ := rfl
  speaker_first_eq _ _ _ := rfl
  clock_read h := measurable_hostReading h
  clock_timeAt h := measurable_hostClock_timeAt dep h
  capture n := measurable_captureAt dep n
  handed b := (measurable_capturePrePause dep b).add
    (measurable_backlog_hostPaused dep.sender measurable_id (measurable_capturePrePause dep b))
  source_reported b :=
    (measurable_comp_prod (h := fun r : UnifiedSpace H R × Time =>
        PathSample.hostReading (hyp r.1) (dyn r.1) dep.sender r.2)
      (measurable_hostReading dep.sender) measurable_id
      (measurable_captureAt dep (b * dep.devBlockSize none))).add
      (measurable_devTotalReportErr dep none b
        (measurable_captureAt dep (b * dep.devBlockSize none))
        (measurable_capturePrePause dep b))
  source_kept b := by
    have hhan : Measurable fun p : UnifiedSpace H R =>
        handledAt (PathSample.hostPaused (hyp p) (dyn p) dep.sender)
          (PathSample.capturePrePause (hyp p) (dyn p) dep b) :=
      (measurable_capturePrePause dep b).add
        (measurable_backlog_hostPaused dep.sender measurable_id (measurable_capturePrePause dep b))
    have hcap := measurable_captureAt dep ((b + dep.captureBuffer) * dep.devBlockSize none)
    have heq : (fun p : UnifiedSpace H R => (unifiedWorld dep p).source.kept b)
        = fun p => if handledAt (PathSample.hostPaused (hyp p) (dyn p) dep.sender)
            (PathSample.capturePrePause (hyp p) (dyn p) dep b)
            < PathSample.captureAt (hyp p) (dyn p) dep
                ((b + dep.captureBuffer) * dep.devBlockSize none) then true else false := by
      funext p
      change decide _ = _
      by_cases hlt : handledAt (PathSample.hostPaused (hyp p) (dyn p) dep.sender)
          (PathSample.capturePrePause (hyp p) (dyn p) dep b)
          < PathSample.captureAt (hyp p) (dyn p) dep
              ((b + dep.captureBuffer) * dep.devBlockSize none) <;> simp [hlt]
    rw [heq]
    exact Measurable.ite (measurableSet_lt hhan hcap) measurable_const measurable_const
  target n := measurable_targetLatencyAt (measurable_captureAt dep n)
  out r k := measurable_outAt dep r k
  asked r b := (measurable_speakerPrePause dep r b).add
    (measurable_backlog_hostPaused (dep.host r) measurable_id
      (measurable_speakerPrePause dep r b))
  speaker_reported r b :=
    (measurable_comp_prod (h := fun r' : UnifiedSpace H R × Time =>
        PathSample.hostReading (hyp r'.1) (dyn r'.1) (dep.host r) r'.2)
      (measurable_hostReading (dep.host r)) measurable_id
      (measurable_outAt dep r (b * dep.devBlockSize (some (dep.device r))))).add
      (measurable_devTotalReportErr dep (some (dep.device r)) b
        (measurable_outAt dep r (b * dep.devBlockSize (some (dep.device r))))
        (measurable_speakerPrePause dep r b))
  deliver i j := measurable_delivery dep i j
  reach i j := measurable_reaches dep i j

/-- Measurability and right continuity for counting busy blocks on a path-dependent clock. -/
structure WorkMeasurable (X : UnifiedSpace H R → Time → ℝ) : Prop where
  path : Measurable X
  right : ∀ p t, ContinuousWithinAt (X p) (Set.Ici t) t
  busy : ∀ {τ : UnifiedSpace H R → Time}, Measurable τ →
    Measurable fun p => backlog (X p) (τ p)

theorem workMeasurable_hostPaused (h : H) :
    WorkMeasurable (fun p : UnifiedSpace H R =>
      PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) h) :=
  ⟨(measurable_hostPaused h).1, (measurable_hostPaused h).2,
    fun ht => measurable_backlog_hostPaused h measurable_id ht⟩

theorem workMeasurable_linkPaused (i j : H) :
    WorkMeasurable (fun p : UnifiedSpace H R =>
      PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j) :=
  ⟨(measurable_linkPaused i j).1, (measurable_linkPaused i j).2,
    fun ht => measurable_backlog_linkPaused i j measurable_id ht⟩

theorem workMeasurable_outage (i j : H) :
    WorkMeasurable (fun p : UnifiedSpace H R =>
      PathSample.outage (extractHyper p.1) (extractDyn p.2) i j) :=
  ⟨(measurable_outage i j).1, (measurable_outage i j).2,
    fun ht => measurable_backlog_outage i j measurable_id ht⟩

theorem workMeasurable_mediumStorm (h : H) :
    WorkMeasurable (fun p : UnifiedSpace H R =>
      PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) h) :=
  ⟨(measurable_mediumStorm h).1, (measurable_mediumStorm h).2,
    fun ht => measurable_backlog_mediumStorm h measurable_id ht⟩

theorem workMeasurable_channelStorm :
    WorkMeasurable (fun p : UnifiedSpace H R =>
      PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)) :=
  ⟨(measurable_channelStorm).1, (measurable_channelStorm).2,
    fun ht => measurable_backlog_channelStorm measurable_id ht⟩

theorem measurable_captureQueue (dep : Deployment H R) (b : ℕ) :
    Measurable (fun p : UnifiedSpace H R =>
      PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep b) ∧
    Measurable (fun p : UnifiedSpace H R =>
      PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
          ((b+1) * dep.devBlockSize none - 1))) :=
  ⟨measurable_capturePrePause dep b, measurable_devCbJitter dep none b (measurable_captureAt dep _)⟩

end UnifiedPrimitives

end UnifiedWorldMeas

/-! ## Section 4 — Borel measurability of `unifiedStepHost` and `unifiedSolution` -/

/-- Product embedding of `DevEst ℝ`. -/
def devEstEmbed (e : DevEst ℝ) : ℕ × ℝ × ℝ := (e.refBlock, e.origin, e.devSlope)

/-- Standard Borel `MeasurableSpace` on `DevEst ℝ`. -/
instance instMeasurableSpaceDevEst : MeasurableSpace (DevEst ℝ) :=
  MeasurableSpace.comap devEstEmbed inferInstance

/-- Product Borel `MeasurableSpace` on `UnifiedState H R ℝ`, generated by its eight field groups. -/
instance instMeasurableSpaceUnifiedState {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (UnifiedState H R ℝ) :=
  MeasurableSpace.comap (fun s : UnifiedState H R ℝ => (s.log, s.ticking, s.probes, s.edges))
      inferInstance
  ⊔ MeasurableSpace.comap (fun s : UnifiedState H R ℝ => (s.blue, s.blueRef, s.sync, s.ready))
      inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : UnifiedState H R ℝ =>
        (s.capRing, s.capCount, s.lastCapEst, s.lastTarget, s.outRing, s.outCount, s.lastSpkEst))
      inferInstance
  ⊔ MeasurableSpace.comap (fun s : UnifiedState H R ℝ => (s.cache, s.held, s.lastRetx))
      inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : UnifiedState H R ℝ =>
        (s.capRef, s.capRefRx, s.pongFence, s.rxMax, s.rxSeen, s.missing)) inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : UnifiedState H R ℝ => (s.epochId, s.epochStart, s.epochCap)) inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : UnifiedState H R ℝ => (s.curRoundStats, s.roundHist)) inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : UnifiedState H R ℝ => (s.excess, s.lastPlayed, s.lqr, s.needTop, s.pend))
      inferInstance
  ⊔ MeasurableSpace.comap
      (fun s : UnifiedState H R ℝ => (s.capSlowRing, s.outSlowRing, s.fecPar, s.dstNacks))
      inferInstance

/-- Standard Borel `MeasurableSpace` on `UnifiedOutcome H R ℝ`. -/
instance instMeasurableSpaceUnifiedOutcome {H : Type} {R : ℕ} [MeasurableSpace H] :
    MeasurableSpace (UnifiedOutcome H R ℝ) :=
  MeasurableSpace.comap (fun o : UnifiedOutcome H R ℝ => (o.state, o.ctrl, o.audio, o.plays))
    inferInstance

section UnifiedAlgMeas

open Unisono.Spec.StreamingWorld.RunMeasurable

private instance instDiscreteFinSpeakerStats {R : ℕ} :
    DiscreteMeasurableSpace (Fin R → SpeakerStats) := by
  refine ⟨fun s => ?_⟩
  have hsing : ∀ f : Fin R → SpeakerStats, MeasurableSet ({f} : Set (Fin R → SpeakerStats)) :=
    fun f => by
      rw [show ({f} : Set (Fin R → SpeakerStats)) = ⋂ r : Fin R, (fun g => g r) ⁻¹' {f r} by
        ext g; simp [funext_iff]]
      exact MeasurableSet.iInter fun r => (measurableSet_singleton (f r)).preimage
        (measurable_pi_apply r)
  rw [show s = ⋃ f ∈ s, ({f} : Set (Fin R → SpeakerStats)) by ext f; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun f _ => hsing f

/-! ### Private combinators & projections for Section 4 -/

section AlgComb

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem measurable_decide' {p : β → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : Measurable fun x => decide (p x) := by
  rw [show (fun x => decide (p x)) = fun x => if p x then true else false by
    funext x; by_cases hx : p x <;> simp [hx]]
  exact Measurable.ite hp measurable_const measurable_const

private theorem measurable_cond' {p : β → Bool} {f g : β → α}
    (hp : Measurable p) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => if p x then f x else g x :=
  Measurable.ite ((measurableSet_singleton true).preimage hp) hf hg

private theorem measurable_natCast' {f : β → ℕ} (hf : Measurable f) :
    Measurable fun x => (f x : ℝ) :=
  (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hf

private theorem measurable_pi_eval' {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {f : β → ι → α} {i : β → ι}
    (hf : Measurable f) (hi : Measurable i) : Measurable fun x => f x (i x) :=
  (measurable_from_prod_countable_left (f := fun p : (ι → α) × ι => p.1 p.2)
    fun j => measurable_pi_apply j).comp (hf.prodMk hi)

private theorem measurable_option_or' {f g : β → Option α}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => (f x).or (g x) := by
  rw [show (fun x => (f x).or (g x)) = fun x => (f x).elim (g x) some by
    funext x; cases f x <;> rfl]
  exact measurable_option_elim hg (measurable_some.comp measurable_snd) hf

private theorem measurable_option_all' {q : β → α → Bool} {f : β → Option α}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable f) :
    Measurable fun x => (f x).all (q x) := by
  rw [show (fun x => (f x).all (q x)) = fun x => (f x).elim true (q x) by
    funext x; cases f x <;> rfl]
  exact measurable_option_elim measurable_const hq hf

private theorem measurable_list_take' {l : β → List α} {n : β → ℕ}
    (hl : Measurable l) (hn : Measurable n) : Measurable fun x => (l x).take (n x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · rw [show (fun x => ((l x).take (n x)).length) = fun x => min (n x) (l x).length from
      funext fun _ => List.length_take]
    exact hn.min (measurable_list_length hl)
  · rw [show (fun x => ((l x).take (n x))[k]?) = fun x => if k < n x then (l x)[k]? else none from
      funext fun _ => List.getElem?_take]
    exact Measurable.ite (measurableSet_lt measurable_const hn)
      (measurable_list_getElem?_const hl k) measurable_const

private theorem measurable_list_drop' {l : β → List α} {n : β → ℕ}
    (hl : Measurable l) (hn : Measurable n) : Measurable fun x => (l x).drop (n x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · rw [show (fun x => ((l x).drop (n x)).length) = fun x => (l x).length - n x from
      funext fun _ => List.length_drop]
    exact (measurable_list_length hl).sub hn
  · rw [show (fun x => ((l x).drop (n x))[k]?) = fun x => (l x)[n x + k]? from
      funext fun _ => List.getElem?_drop]
    exact measurable_list_getElem? hl (hn.add measurable_const)

private theorem measurable_list_zip' {l₁ : β → List α} {l₂ : β → List γ}
    (hl₁ : Measurable l₁) (hl₂ : Measurable l₂) : Measurable fun x => (l₁ x).zip (l₂ x) := by
  rw [measurable_list_iff]
  refine ⟨?_, fun k => ?_⟩
  · rw [show (fun x => ((l₁ x).zip (l₂ x)).length) = fun x => min (l₁ x).length (l₂ x).length from
      funext fun _ => List.length_zip]
    exact (measurable_list_length hl₁).min (measurable_list_length hl₂)
  · have hzip : ∀ (l₁ : List α) (l₂ : List γ) (k : ℕ),
        (l₁.zip l₂)[k]? = (l₁[k]?).elim none fun a => (l₂[k]?).map fun b => (a, b) := by
      intro l₁; induction l₁ with
      | nil => intro l₂ k; simp
      | cons a tl₁ ih =>
        intro l₂ k
        cases l₂ with
        | nil => cases k with
            | zero => simp
            | succ n =>
              simp only [List.zip_nil_right, List.getElem?_nil, List.getElem?_cons_succ]
              cases tl₁[n]? <;> rfl
        | cons b tl₂ =>
          cases k with
          | zero => simp
          | succ k => simp [ih]
    have hget : (fun x => ((l₁ x).zip (l₂ x))[k]?)
        = fun x => ((l₁ x)[k]?).elim none fun a => ((l₂ x)[k]?).map fun b => (a, b) :=
      funext fun x => hzip (l₁ x) (l₂ x) k
    rw [hget]
    exact measurable_option_elim measurable_const
      (measurable_option_map ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        ((measurable_list_getElem?_const hl₂ k).comp measurable_fst))
      (measurable_list_getElem?_const hl₁ k)

private theorem measurable_list_head?' {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).head? := by
  rw [show (fun x => (l x).head?) = fun x => (l x)[0]? from funext fun _ => List.head?_eq_getElem?]
  exact measurable_list_getElem?_const hl 0

private theorem measurable_list_getLast?' {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).getLast? := by
  rw [show (fun x => (l x).getLast?) = fun x => (l x).foldl (fun _ a => some a) none by
    funext x
    have haux : ∀ (xs : List α) (a : α),
        xs.foldl (fun _ b => some b) (some a) = some (xs.getLast?.getD a) := by
      intro xs; induction xs with
      | nil => intro a; rfl
      | cons b tl ih =>
        intro a; rw [List.foldl_cons, ih b]
        cases tl with
        | nil => rfl
        | cons c tl' =>
          have hne : (c :: tl') ≠ [] := List.cons_ne_nil _ _
          simp [List.getLast?_eq_some_getLast hne]
    cases h : l x with
    | nil => rfl
    | cons a tl =>
      rw [List.foldl_cons, haux tl a]
      cases tl with
      | nil => rfl
      | cons c tl' =>
        have hne : (c :: tl') ≠ [] := List.cons_ne_nil _ _
        simp [List.getLast?_eq_some_getLast hne]]
  exact measurable_list_foldl (measurable_some.comp measurable_snd) measurable_const hl

private theorem measurable_list_isEmpty' {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).isEmpty := by
  rw [show (fun x => (l x).isEmpty) = fun x => decide ((l x).length = 0) by
    funext x; cases l x <;> simp]
  exact (Measurable.of_discrete (f := fun n : ℕ => decide (n = 0))).comp (measurable_list_length hl)

private theorem measurable_list_filter' {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).filter (q x) := by
  rw [show (fun x => (l x).filter (q x))
      = fun x => (l x).filterMap (fun a => if q x a then some a else none) by
    funext x; induction l x with
    | nil => rfl
    | cons a tl ih => simp only [List.filter_cons, List.filterMap_cons]; cases q x a <;> simp [ih]]
  exact measurable_list_filterMap (measurable_cond' hq (measurable_some.comp measurable_snd)
    measurable_const) hl

private theorem measurable_list_find?' {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).find? (q x) := by
  rw [show (fun x => (l x).find? (q x))
      = fun x => (l x).foldl (fun acc a => acc.elim (if q x a then some a else none) some) none by
    funext x
    have hsome : ∀ (xs : List α) (y : α),
        xs.foldl (fun acc a => acc.elim (if q x a then some a else none) some) (some y) = some y :=
      fun xs => by induction xs with
        | nil => intro _; rfl
        | cons a tl ih => intro y; rw [List.foldl_cons]; exact ih y
    induction l x with
    | nil => rfl
    | cons a tl ih =>
      rw [List.find?_cons, List.foldl_cons]
      cases hqa : q x a with | true => simp [hsome] | false => simpa using ih]
  refine measurable_list_foldl ?_ measurable_const hl
  exact measurable_option_elim
    (measurable_cond' (hq.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_some.comp measurable_snd) measurable_const)
    (measurable_some.comp measurable_snd) (measurable_snd.comp measurable_fst)

private theorem measurable_list_any' {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).any (q x) := by
  rw [show (fun x => (l x).any (q x)) = fun x => ((l x).find? (q x)).isSome by
    funext x; induction l x with
    | nil => rfl
    | cons a tl ih => rw [List.any_cons, List.find?_cons]; cases q x a <;> simp [ih]]
  exact measurable_option_isSome (measurable_list_find?' hq hl)

private theorem measurable_list_all' {q : β → α → Bool} {l : β → List α}
    (hq : Measurable (Function.uncurry q)) (hl : Measurable l) :
    Measurable fun x => (l x).all (q x) := by
  rw [show (fun x => (l x).all (q x)) = fun x => !((l x).any fun a => !(q x a)) by
    funext x; induction l x with
    | nil => rfl
    | cons a tl ih => simp [ih]]
  exact (Measurable.of_discrete (f := Bool.not)).comp
    (measurable_list_any' ((Measurable.of_discrete (f := Bool.not)).comp hq) hl)

private theorem measurable_map_of' {g : α → γ} {l : β → List α}
    (hg : Measurable g) (hl : Measurable l) : Measurable fun x => (l x).map g :=
  measurable_list_map (g := fun _ => g) (hg.comp measurable_snd) hl

private theorem measurable_const_list_filterMap' {ι : Type*} (l : List ι) {g : β → ι → Option γ}
    (hg : ∀ a, Measurable fun x => g x a) : Measurable fun x => l.filterMap (g x) := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih =>
    rw [show (fun x => (a :: tl).filterMap (g x))
        = fun x => (g x a).elim (tl.filterMap (g x)) (fun c => c :: tl.filterMap (g x)) by
      funext x; cases h : g x a <;> simp [h]]
    exact measurable_option_elim ih
      (measurable_list_cons measurable_snd (ih.comp measurable_fst)) (hg a)

private theorem measurable_const_list_flatMap' {ι : Type*} (l : List ι) {g : β → ι → List γ}
    (hg : ∀ a, Measurable fun x => g x a) : Measurable fun x => l.flatMap (g x) := by
  induction l with
  | nil => exact measurable_const
  | cons a tl ih => simpa only [List.flatMap_cons] using measurable_list_append (hg a) ih

private theorem measurable_const_list_foldl' {ι : Type*} (l : List ι)
    {step : β → γ → ι → γ} {init : β → γ}
    (hstep : ∀ a, Measurable fun p : β × γ => step p.1 p.2 a) (hinit : Measurable init) :
    Measurable fun x => l.foldl (step x) (init x) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    have h1 : Measurable fun x => step x (init x) a :=
      (hstep a).comp (measurable_id.prodMk hinit)
    simpa only [List.foldl_cons] using ih h1

private theorem measurable_list_argmin_param {f : β → α → ℝ}
    (hf : Measurable (Function.uncurry f)) {l : β → List α} (hl : Measurable l) :
    Measurable fun x => (l x).argmin (f x) := by
  unfold List.argmin
  refine measurable_list_foldl ?_ measurable_const hl
  rw [show (fun p : (β × Option α) × α => List.argAux (fun b c => f p.1.1 b < f p.1.1 c) p.1.2 p.2)
      = fun p => p.1.2.elim (some p.2) fun c => if f p.1.1 p.2 < f p.1.1 c then some p.2 else some c
      by funext ⟨⟨_, a⟩, b⟩; cases a <;> rfl]
  refine measurable_option_elim (measurable_some.comp measurable_snd) ?_
    (measurable_snd.comp measurable_fst)
  exact Measurable.ite
    (measurableSet_lt
      (hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
      (hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
    (measurable_some.comp (measurable_snd.comp measurable_fst))
    (measurable_some.comp measurable_snd)

private theorem measurable_pushBounded' {α' : Type} [MeasurableSpace α'] (cap : ℕ)
    {a : β → α'} {l : β → List α'} (ha : Measurable a) (hl : Measurable l) :
    Measurable fun x => pushBounded cap (a x) (l x) :=
  measurable_list_drop' (measurable_list_append hl (measurable_list_cons ha measurable_const))
    (((measurable_list_length hl).add measurable_const).sub measurable_const)

end AlgComb

section StructProj4

variable {H : Type} {R : ℕ} {β γ : Type*} [MeasurableSpace H] [MeasurableSpace β]
  [MeasurableSpace γ]

private theorem de_mk {b : β → ℕ} {o s : β → ℝ}
    (hb : Measurable b) (ho : Measurable o) (hs : Measurable s) :
    Measurable fun x => (⟨b x, o x, s x⟩ : DevEst ℝ) :=
  measurable_of_comap (hb.prodMk (ho.prodMk hs))
private theorem de_refBlock : Measurable (DevEst.refBlock (K := ℝ)) := (comap_measurable _).fst
private theorem de_origin : Measurable (DevEst.origin (K := ℝ)) := (comap_measurable _).snd.fst
private theorem de_devSlope : Measurable (DevEst.devSlope (K := ℝ)) := (comap_measurable _).snd.snd

private theorem measurable_devEst_readAt (rate blockDur : ℝ) {e : β → DevEst ℝ} {idx : β → ℕ}
    (he : Measurable e) (hidx : Measurable idx) :
    Measurable fun x => (e x).readAt rate blockDur (idx x) := by
  unfold DevEst.readAt
  have hnom : Measurable fun x => (idx x : ℝ) / rate :=
    (measurable_natCast' hidx).div measurable_const
  exact ((de_origin.comp he).add hnom).add
    ((de_devSlope.comp he).mul (hnom.sub ((measurable_natCast' (de_refBlock.comp he)).mul
      measurable_const)))

private theorem ee_mk' {o s r m : β → ℝ} (ho : Measurable o) (hs : Measurable s)
    (hr : Measurable r) (hm : Measurable m) :
    Measurable fun x => (⟨o x, s x, r x, m x⟩ : EdgeEst ℝ) :=
  measurable_of_comap (ho.prodMk (hs.prodMk (hr.prodMk hm)))
private theorem ee_off' : Measurable (EdgeEst.off (K := ℝ)) := (comap_measurable _).fst
private theorem ee_slope' : Measurable (EdgeEst.slope (K := ℝ)) := (comap_measurable _).snd.fst
private theorem ee_ref' : Measurable (EdgeEst.refTime (K := ℝ)) := (comap_measurable _).snd.snd.fst
private theorem ee_rtt' : Measurable (EdgeEst.minRtt (K := ℝ)) := (comap_measurable _).snd.snd.snd
private theorem ee_offsetAt' : Measurable (Function.uncurry (EdgeEst.offsetAt (K := ℝ))) :=
  (ee_off'.comp measurable_fst).add
    ((ee_slope'.comp measurable_fst).mul (measurable_snd.sub (ee_ref'.comp measurable_fst)))

private theorem eo_mk' {t1 t2 t3 t4 : β → ℝ} (h1 : Measurable t1) (h2 : Measurable t2)
    (h3 : Measurable t3) (h4 : Measurable t4) :
    Measurable fun x => (⟨t1 x, t2 x, t3 x, t4 x⟩ : EdgeObs ℝ) :=
  measurable_of_comap (h1.prodMk (h2.prodMk (h3.prodMk h4)))
private theorem eo_send' : Measurable (EdgeObs.sendTime (K := ℝ)) := (comap_measurable _).fst
private theorem eo_replyRecv' : Measurable (EdgeObs.replyRecvTime (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem eo_replySend' : Measurable (EdgeObs.replySendTime (K := ℝ)) :=
  (comap_measurable _).snd.snd.fst
private theorem eo_recv' : Measurable (EdgeObs.recvTime (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd
private theorem eo_replyLag' : Measurable (EdgeObs.replyLag (K := ℝ)) :=
  eo_replySend'.sub eo_replyRecv'
private theorem eo_rtt' : Measurable (EdgeObs.rtt (K := ℝ)) :=
  (eo_recv'.sub eo_send').sub eo_replyLag'
private theorem eo_offsetEst' : Measurable (EdgeObs.offsetEst (K := ℝ)) :=
  ((eo_replyRecv'.sub eo_send').add (eo_replySend'.sub eo_recv')).div_const 2
private theorem eo_midTime' : Measurable (EdgeObs.midTime (K := ℝ)) :=
  (eo_send'.add eo_recv').div_const 2

private theorem si_mk' {o s r : β → ℝ} {ls : β → List (Fin R × ℝ)} {ep : β → ℕ} {rd : β → Bool}
    (ho : Measurable o) (hs : Measurable s) (hr : Measurable r)
    (hls : Measurable ls) (hep : Measurable ep) (hrd : Measurable rd) :
    Measurable fun x => (⟨o x, s x, r x, ls x, ep x, rd x⟩ : SyncInfo R ℝ) :=
  measurable_of_comap (ho.prodMk (hs.prodMk (hr.prodMk (hls.prodMk (hep.prodMk hrd)))))
private theorem si_off' : Measurable (SyncInfo.off (R := R) (K := ℝ)) := (comap_measurable _).fst
private theorem si_slope' : Measurable (SyncInfo.slope (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem si_ref' : Measurable (SyncInfo.refTime (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.fst
private theorem si_levels' : Measurable (SyncInfo.levels (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd.fst
private theorem si_epochId' : Measurable (SyncInfo.epochId (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd.snd.fst
private theorem si_ready' : Measurable (SyncInfo.ready (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd.snd.snd

private theorem msg_ping' {t1 : β → ℝ} (ht1 : Measurable t1) :
    Measurable fun x => (Msg.ping (t1 x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inl.comp ht1)
private theorem msg_pong' {t1 t2 t3 : β → ℝ}
    (h1 : Measurable t1) (h2 : Measurable t2) (h3 : Measurable t3) :
    Measurable fun x => (Msg.pong (t1 x) (t2 x) (t3 x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inl.comp (h1.prodMk (h2.prodMk h3))))
private theorem msg_edgeReport' {peer : β → H} {e : β → EdgeEst ℝ}
    (hp : Measurable peer) (he : Measurable e) :
    Measurable fun x => (Msg.edgeReport (peer x) (e x) : Msg H R ℝ) :=
  measurable_of_comap
    (measurable_inr.comp (measurable_inr.comp (measurable_inl.comp (hp.prodMk he))))
private theorem msg_sync' {info : β → SyncInfo R ℝ} (hi : Measurable info) :
    Measurable fun x => (Msg.sync (info x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
    (measurable_inl.comp hi))))
private theorem msg_audio' {seq first : β → ℕ} {cap tgt : β → ℝ}
    {fresh : β → Bool} {info : β → SyncInfo R ℝ}
    (h1 : Measurable seq) (h2 : Measurable first) (h3 : Measurable cap)
    (h4 : Measurable tgt) (h5 : Measurable fresh) (h6 : Measurable info) :
    Measurable fun x =>
      (Msg.audio (seq x) (first x) (cap x) (tgt x) (fresh x) (info x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
    (measurable_inr.comp (measurable_inl.comp
      (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h6))))))))))
private theorem msg_feedback' {ep : β → ℕ} {miss : β → List ℕ}
    {stats : β → List (Fin R × SpeakerStats)}
    (hep : Measurable ep) (hm : Measurable miss) (hs : Measurable stats) :
    Measurable fun x => (Msg.feedback (ep x) (miss x) (stats x) : Msg H R ℝ) :=
  measurable_of_comap (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp
    (measurable_inr.comp (measurable_inr.comp (hep.prodMk (hm.prodMk hs)))))))

private def msgCase' (gPing : ℝ → γ) (gPong : ℝ × ℝ × ℝ → γ) (gEdge : H × EdgeEst ℝ → γ)
    (gSync : SyncInfo R ℝ → γ) (gAudio : ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ → γ)
    (gFb : ℕ × List ℕ × List (Fin R × SpeakerStats) → γ) : Msg H R ℝ → γ
  | .ping t1 => gPing t1
  | .pong t1 t2 t3 => gPong (t1, t2, t3)
  | .edgeReport peer e => gEdge (peer, e)
  | .sync info => gSync info
  | .audio seq first cap tgt fresh info => gAudio (seq, first, cap, tgt, fresh, info)
  | .feedback ep miss stats => gFb (ep, miss, stats)

private theorem measurable_msgCase' {f : β → Msg H R ℝ} (hf : Measurable f)
    {gPing : β → ℝ → γ} {gPong : β → ℝ × ℝ × ℝ → γ} {gEdge : β → H × EdgeEst ℝ → γ}
    {gSync : β → SyncInfo R ℝ → γ} {gAudio : β → ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ → γ}
    {gFb : β → ℕ × List ℕ × List (Fin R × SpeakerStats) → γ}
    (hPing : Measurable (Function.uncurry gPing)) (hPong : Measurable (Function.uncurry gPong))
    (hEdge : Measurable (Function.uncurry gEdge)) (hSync : Measurable (Function.uncurry gSync))
    (hAudio : Measurable (Function.uncurry gAudio)) (hFb : Measurable (Function.uncurry gFb)) :
    Measurable fun x =>
      msgCase' (gPing x) (gPong x) (gEdge x) (gSync x) (gAudio x) (gFb x) (f x) := by
  have h1 : Measurable fun p : β × MsgCode H R ℝ =>
      Sum.elim (gPing p.1) (Sum.elim (gPong p.1) (Sum.elim (gEdge p.1)
        (Sum.elim (gSync p.1) (Sum.elim (gAudio p.1) (gFb p.1))))) p.2 :=
    measurable_prod_sumElim hPing (measurable_prod_sumElim hPong
      (measurable_prod_sumElim hEdge (measurable_prod_sumElim hSync
        (measurable_prod_sumElim hAudio hFb))))
  rw [show (fun x => msgCase' (gPing x) (gPong x) (gEdge x) (gSync x) (gAudio x) (gFb x) (f x))
      = (fun p : β × MsgCode H R ℝ =>
          Sum.elim (gPing p.1) (Sum.elim (gPong p.1) (Sum.elim (gEdge p.1)
            (Sum.elim (gSync p.1) (Sum.elim (gAudio p.1) (gFb p.1))))) p.2)
        ∘ fun x => (x, Msg.embed (f x)) by
    funext x; cases hfx : f x <;> simp [hfx, msgCase', Msg.embed]]
  exact h1.comp (measurable_id.prodMk ((comap_measurable Msg.embed).comp hf))

private def obsCase' (gH : List (ℕ × ℝ) × ℝ → γ) (gA : Fin R × List ℕ × ℝ → γ)
    (gR : H × Msg H R ℝ × List ℕ × ℝ → γ) (gT : Unit → γ) : Obs H R ℝ → γ
  | .handed fs rep => gH (fs, rep)
  | .asked r outs rep => gA (r, outs, rep)
  | .received o c b st => gR (o, c, b, st)
  | .timer => gT ()

private theorem measurable_obsCase' {f : β → Obs H R ℝ} (hf : Measurable f)
    {gH : β → List (ℕ × ℝ) × ℝ → γ} {gA : β → Fin R × List ℕ × ℝ → γ}
    {gR : β → H × Msg H R ℝ × List ℕ × ℝ → γ} {gT : β → Unit → γ}
    (hH : Measurable (Function.uncurry gH)) (hA : Measurable (Function.uncurry gA))
    (hR : Measurable (Function.uncurry gR)) (hT : Measurable (Function.uncurry gT)) :
    Measurable fun x => obsCase' (gH x) (gA x) (gR x) (gT x) (f x) := by
  have h1 : Measurable fun p : β × ObsCode H R ℝ =>
      Sum.elim (gH p.1) (Sum.elim (gA p.1) (Sum.elim (gR p.1) (gT p.1))) p.2 :=
    measurable_prod_sumElim hH (measurable_prod_sumElim hA (measurable_prod_sumElim hR hT))
  rw [show (fun x => obsCase' (gH x) (gA x) (gR x) (gT x) (f x))
      = (fun p : β × ObsCode H R ℝ =>
          Sum.elim (gH p.1) (Sum.elim (gA p.1) (Sum.elim (gR p.1) (gT p.1))) p.2)
        ∘ fun x => (x, Adaptive.obsEmbed (f x)) by
    funext x; cases hfx : f x <;> simp [hfx, obsCase', Adaptive.obsEmbed]]
  exact h1.comp (measurable_id.prodMk ((comap_measurable Adaptive.obsEmbed).comp hf))

private theorem he_reading' : Measurable (HostEvent.reading (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).fst
private theorem he_obs' : Measurable (HostEvent.obs (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd
private theorem ha_mk' {s : β → List (H × Msg H R ℝ × Option (ℕ × ℕ))}
    {t : β → List ℝ} {p : β → List (ℕ × ℝ)}
    (hs : Measurable s) (ht : Measurable t) (hp : Measurable p) :
    Measurable fun x => (⟨s x, t x, p x⟩ : HostAction H R ℝ) :=
  measurable_of_comap (hs.prodMk (ht.prodMk hp))

private theorem uout_mk {st : β → UnifiedState H R ℝ} {ctrl : β → List (H × Msg H R ℝ)}
    {audio : β → List (H × Msg H R ℝ × ℕ × ℕ)} {plays : β → List (ℕ × ℝ)}
    (hst : Measurable st) (hc : Measurable ctrl) (ha : Measurable audio) (hp : Measurable plays) :
    Measurable fun x => (⟨st x, ctrl x, audio x, plays x⟩ : UnifiedOutcome H R ℝ) :=
  measurable_of_comap (hst.prodMk (hc.prodMk (ha.prodMk hp)))
private theorem uout_state : Measurable (UnifiedOutcome.state (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).fst
private theorem uout_ctrl : Measurable (UnifiedOutcome.ctrl (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.fst
private theorem uout_audio : Measurable (UnifiedOutcome.audio (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.fst
private theorem uout_plays : Measurable (UnifiedOutcome.plays (H := H) (R := R) (K := ℝ)) :=
  (comap_measurable _).snd.snd.snd

/-! ### `UnifiedState H R ℝ` group projections and record-update builder -/

private theorem us_g1a :
    Measurable fun s : UnifiedState H R ℝ => (s.log, s.ticking, s.probes, s.edges) :=
  measurable_iff_comap_le.mpr (by repeat first | exact le_rfl | apply le_sup_of_le_left)
private theorem us_g1b :
    Measurable fun s : UnifiedState H R ℝ => (s.blue, s.blueRef, s.sync, s.ready) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g2 : Measurable fun s : UnifiedState H R ℝ =>
    (s.capRing, s.capCount, s.lastCapEst, s.lastTarget, s.outRing, s.outCount, s.lastSpkEst) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g3a :
    Measurable fun s : UnifiedState H R ℝ => (s.cache, s.held, s.lastRetx) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g3b :
    Measurable fun s : UnifiedState H R ℝ =>
      (s.capRef, s.capRefRx, s.pongFence, s.rxMax, s.rxSeen, s.missing) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g4a :
    Measurable fun s : UnifiedState H R ℝ => (s.epochId, s.epochStart, s.epochCap) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g4b :
    Measurable fun s : UnifiedState H R ℝ => (s.curRoundStats, s.roundHist) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g5 :
    Measurable fun s : UnifiedState H R ℝ =>
      (s.excess, s.lastPlayed, s.lqr, s.needTop, s.pend) :=
  measurable_iff_comap_le.mpr
    (by repeat first | exact le_sup_of_le_right le_rfl | apply le_sup_of_le_left)
private theorem us_g6 :
    Measurable fun s : UnifiedState H R ℝ =>
      (s.capSlowRing, s.outSlowRing, s.fecPar, s.dstNacks) :=
  measurable_iff_comap_le.mpr (le_sup_of_le_right le_rfl)

private theorem us_log : Measurable (UnifiedState.log (H := H) (R := R) (K := ℝ)) := us_g1a.fst
private theorem us_ticking : Measurable (UnifiedState.ticking (H := H) (R := R) (K := ℝ)) :=
  us_g1a.snd.fst
private theorem us_probes : Measurable (UnifiedState.probes (H := H) (R := R) (K := ℝ)) :=
  us_g1a.snd.snd.fst
private theorem us_edges : Measurable (UnifiedState.edges (H := H) (R := R) (K := ℝ)) :=
  us_g1a.snd.snd.snd
private theorem us_blue : Measurable (UnifiedState.blue (H := H) (R := R) (K := ℝ)) := us_g1b.fst
private theorem us_blueRef : Measurable (UnifiedState.blueRef (H := H) (R := R) (K := ℝ)) :=
  us_g1b.snd.fst
private theorem us_sync : Measurable (UnifiedState.sync (H := H) (R := R) (K := ℝ)) :=
  us_g1b.snd.snd.fst
private theorem us_ready : Measurable (UnifiedState.ready (H := H) (R := R) (K := ℝ)) :=
  us_g1b.snd.snd.snd
private theorem us_capRing : Measurable (UnifiedState.capRing (H := H) (R := R) (K := ℝ)) :=
  us_g2.fst
private theorem us_capCount : Measurable (UnifiedState.capCount (H := H) (R := R) (K := ℝ)) :=
  us_g2.snd.fst
private theorem us_lastCapEst : Measurable (UnifiedState.lastCapEst (H := H) (R := R) (K := ℝ)) :=
  us_g2.snd.snd.fst
private theorem us_lastTarget : Measurable (UnifiedState.lastTarget (H := H) (R := R) (K := ℝ)) :=
  us_g2.snd.snd.snd.fst
private theorem us_outRing : Measurable (UnifiedState.outRing (H := H) (R := R) (K := ℝ)) :=
  us_g2.snd.snd.snd.snd.fst
private theorem us_outCount : Measurable (UnifiedState.outCount (H := H) (R := R) (K := ℝ)) :=
  us_g2.snd.snd.snd.snd.snd.fst
private theorem us_lastSpkEst : Measurable (UnifiedState.lastSpkEst (H := H) (R := R) (K := ℝ)) :=
  us_g2.snd.snd.snd.snd.snd.snd
private theorem us_cache : Measurable (UnifiedState.cache (H := H) (R := R) (K := ℝ)) := us_g3a.fst
private theorem us_held : Measurable (UnifiedState.held (H := H) (R := R) (K := ℝ)) :=
  us_g3a.snd.fst
private theorem us_lastRetx : Measurable (UnifiedState.lastRetx (H := H) (R := R) (K := ℝ)) :=
  us_g3a.snd.snd
private theorem us_capRef : Measurable (UnifiedState.capRef (H := H) (R := R) (K := ℝ)) :=
  us_g3b.fst
private theorem us_capRefRx : Measurable (UnifiedState.capRefRx (H := H) (R := R) (K := ℝ)) :=
  us_g3b.snd.fst
private theorem us_pongFence : Measurable (UnifiedState.pongFence (H := H) (R := R) (K := ℝ)) :=
  us_g3b.snd.snd.fst
private theorem us_rxMax : Measurable (UnifiedState.rxMax (H := H) (R := R) (K := ℝ)) :=
  us_g3b.snd.snd.snd.fst
private theorem us_rxSeen : Measurable (UnifiedState.rxSeen (H := H) (R := R) (K := ℝ)) :=
  us_g3b.snd.snd.snd.snd.fst
private theorem us_missing : Measurable (UnifiedState.missing (H := H) (R := R) (K := ℝ)) :=
  us_g3b.snd.snd.snd.snd.snd
private theorem us_epochId : Measurable (UnifiedState.epochId (H := H) (R := R) (K := ℝ)) :=
  us_g4a.fst
private theorem us_epochStart : Measurable (UnifiedState.epochStart (H := H) (R := R) (K := ℝ)) :=
  us_g4a.snd.fst
private theorem us_epochCap : Measurable (UnifiedState.epochCap (H := H) (R := R) (K := ℝ)) :=
  us_g4a.snd.snd
private theorem us_curRoundStats :
    Measurable (UnifiedState.curRoundStats (H := H) (R := R) (K := ℝ)) := us_g4b.fst
private theorem us_roundHist : Measurable (UnifiedState.roundHist (H := H) (R := R) (K := ℝ)) :=
  us_g4b.snd
private theorem us_excess : Measurable (UnifiedState.excess (H := H) (R := R) (K := ℝ)) :=
  us_g5.fst
private theorem us_lastPlayed : Measurable (UnifiedState.lastPlayed (H := H) (R := R) (K := ℝ)) :=
  us_g5.snd.fst
private theorem us_lqr : Measurable (UnifiedState.lqr (H := H) (R := R) (K := ℝ)) :=
  us_g5.snd.snd.fst
private theorem us_needTop : Measurable (UnifiedState.needTop (H := H) (R := R) (K := ℝ)) :=
  us_g5.snd.snd.snd.fst
private theorem us_pend : Measurable (UnifiedState.pend (H := H) (R := R) (K := ℝ)) :=
  us_g5.snd.snd.snd.snd
private theorem us_capSlowRing :
    Measurable (UnifiedState.capSlowRing (H := H) (R := R) (K := ℝ)) := us_g6.fst
private theorem us_outSlowRing :
    Measurable (UnifiedState.outSlowRing (H := H) (R := R) (K := ℝ)) := us_g6.snd.fst
private theorem us_fecPar :
    Measurable (UnifiedState.fecPar (H := H) (R := R) (K := ℝ)) := us_g6.snd.snd.fst
private theorem us_dstNacks :
    Measurable (UnifiedState.dstNacks (H := H) (R := R) (K := ℝ)) := us_g6.snd.snd.snd

private theorem us_with {f : β → UnifiedState H R ℝ}
    (h1a : Measurable fun x => ((f x).log, (f x).ticking, (f x).probes, (f x).edges) := by
      try dsimp only; exact us_g1a.comp (by assumption))
    (h1b : Measurable fun x => ((f x).blue, (f x).blueRef, (f x).sync, (f x).ready) := by
      try dsimp only; exact us_g1b.comp (by assumption))
    (h2 : Measurable fun x => ((f x).capRing, (f x).capCount, (f x).lastCapEst, (f x).lastTarget,
      (f x).outRing, (f x).outCount, (f x).lastSpkEst) := by
      try dsimp only; exact us_g2.comp (by assumption))
    (h3a : Measurable fun x => ((f x).cache, (f x).held, (f x).lastRetx) := by
      try dsimp only; exact us_g3a.comp (by assumption))
    (h3b : Measurable fun x =>
      ((f x).capRef, (f x).capRefRx, (f x).pongFence, (f x).rxMax, (f x).rxSeen, (f x).missing) :=
      by try dsimp only; exact us_g3b.comp (by assumption))
    (h4a : Measurable fun x => ((f x).epochId, (f x).epochStart, (f x).epochCap) := by
      try dsimp only; exact us_g4a.comp (by assumption))
    (h4b : Measurable fun x => ((f x).curRoundStats, (f x).roundHist) := by
      try dsimp only; exact us_g4b.comp (by assumption))
    (h5 : Measurable fun x =>
      ((f x).excess, (f x).lastPlayed, (f x).lqr, (f x).needTop, (f x).pend) := by
      try dsimp only; exact us_g5.comp (by assumption))
    (h6 : Measurable fun x =>
      ((f x).capSlowRing, (f x).outSlowRing, (f x).fecPar, (f x).dstNacks) := by
      try dsimp only; exact us_g6.comp (by assumption)) :
    Measurable f := by
  rw [measurable_iff_comap_le, instMeasurableSpaceUnifiedState]
  simp only [MeasurableSpace.comap_sup, sup_le_iff, MeasurableSpace.comap_comp]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨measurable_iff_comap_le.mp h1a, measurable_iff_comap_le.mp h1b⟩,
    measurable_iff_comap_le.mp h2⟩, measurable_iff_comap_le.mp h3a⟩,
    measurable_iff_comap_le.mp h3b⟩, measurable_iff_comap_le.mp h4a⟩,
    measurable_iff_comap_le.mp h4b⟩, measurable_iff_comap_le.mp h5⟩,
    measurable_iff_comap_le.mp h6⟩

end StructProj4

/-! ### Component measurability theorems for `UnifiedAlgorithm` -/

section Components4

variable {H : Type} {R : ℕ} {β : Type*} [MeasurableSpace β]

/-- Borel measurability of `compFwdDelay`. -/
theorem measurable_compFwdDelay {now s : β → ℝ} {x : β → EdgeObs ℝ}
    (hnow : Measurable now) (hs : Measurable s) (hx : Measurable x) :
    Measurable fun q => compFwdDelay (now q) (s q) (x q) :=
  ((eo_replyRecv'.comp hx).sub (eo_send'.comp hx)).sub
    (hs.mul ((eo_send'.comp hx).sub hnow))

/-- Borel measurability of `compBwdDelay`. -/
theorem measurable_compBwdDelay {now s : β → ℝ} {x : β → EdgeObs ℝ}
    (hnow : Measurable now) (hs : Measurable s) (hx : Measurable x) :
    Measurable fun q => compBwdDelay (now q) (s q) (x q) :=
  ((eo_recv'.comp hx).sub (eo_replySend'.comp hx)).add
    (hs.mul ((eo_recv'.comp hx).sub hnow))

/-- Borel measurability of `evalSlopeCand`. -/
theorem measurable_evalSlopeCand {now s : β → ℝ} {recent : β → List (EdgeObs ℝ)}
    (hnow : Measurable now) (hs : Measurable s) (hrec : Measurable recent) :
    Measurable fun q => evalSlopeCand (now q) (recent q) (s q) := by
  have hfN : Measurable fun q => (recent q).argmin (compFwdDelay (now q) (s q)) :=
    measurable_list_argmin_param
      (measurable_compFwdDelay (hnow.comp measurable_fst) (hs.comp measurable_fst) measurable_snd)
      hrec
  have hbN : Measurable fun q => (recent q).argmin (compBwdDelay (now q) (s q)) :=
    measurable_list_argmin_param
      (measurable_compBwdDelay (hnow.comp measurable_fst) (hs.comp measurable_fst) measurable_snd)
      hrec
  have heq : (fun q => evalSlopeCand (now q) (recent q) (s q))
      = fun q => ((recent q).argmin (compFwdDelay (now q) (s q))).elim none fun fN =>
          ((recent q).argmin (compBwdDelay (now q) (s q))).elim none fun bN =>
            if fN.sendTime ≤ now q ∧ bN.recvTime ≤ now q then
              let f := compFwdDelay (now q) (s q) fN
              let b := compBwdDelay (now q) (s q) bN
              some (f + b, (f - b) / 2, s q)
            else none := by
    funext q; unfold evalSlopeCand
    cases (recent q).argmin (compFwdDelay (now q) (s q)) <;>
      cases (recent q).argmin (compBwdDelay (now q) (s q)) <;> rfl
  rw [heq]
  refine measurable_option_elim measurable_const ?_ hfN
  refine measurable_option_elim measurable_const ?_ (hbN.comp measurable_fst)
  have hnow' : Measurable fun z : (β × EdgeObs ℝ) × EdgeObs ℝ => now z.1.1 :=
    hnow.comp (measurable_fst.comp measurable_fst)
  have hs' : Measurable fun z : (β × EdgeObs ℝ) × EdgeObs ℝ => s z.1.1 :=
    hs.comp (measurable_fst.comp measurable_fst)
  have hf : Measurable fun z : (β × EdgeObs ℝ) × EdgeObs ℝ =>
      compFwdDelay (now z.1.1) (s z.1.1) z.1.2 :=
    measurable_compFwdDelay hnow' hs' (measurable_snd.comp measurable_fst)
  have hb : Measurable fun z : (β × EdgeObs ℝ) × EdgeObs ℝ =>
      compBwdDelay (now z.1.1) (s z.1.1) z.2 :=
    measurable_compBwdDelay hnow' hs' measurable_snd
  have hcond := (measurableSet_le (eo_send'.comp (measurable_snd.comp measurable_fst)) hnow').inter
    (measurableSet_le (eo_recv'.comp measurable_snd) hnow')
  exact Measurable.ite hcond
    (measurable_some.comp ((hf.add hb).prodMk (((hf.sub hb).div_const 2).prodMk hs')))
    measurable_const

/-- Borel measurability of `bestSlopeCand`. -/
theorem measurable_bestSlopeCand {l : β → List (ℝ × ℝ × ℝ)} (hl : Measurable l) :
    Measurable fun x => bestSlopeCand (l x) := by
  have hfold : ∀ (xs : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ × ℝ),
      xs.foldl (fun (acc : Option (ℝ × ℝ × ℝ)) cur =>
        acc.elim (some cur) fun best => if best.1 < cur.1 then some cur else some best) (some b)
      = some (xs.foldl (fun best cur => if best.1 < cur.1 then cur else best) b) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro b; rw [List.foldl_cons, List.foldl_cons]
      dsimp only [Option.elim]
      split_ifs <;> exact ih _
  have heq : (fun x => bestSlopeCand (l x))
      = fun x => (l x).foldl (fun (acc : Option (ℝ × ℝ × ℝ)) cur =>
          acc.elim (some cur) fun best => if best.1 < cur.1 then some cur else some best) none := by
    funext x; cases h : l x with
    | nil => rfl
    | cons a tl => simp [bestSlopeCand, hfold]
  rw [heq]
  refine measurable_list_foldl ?_ measurable_const hl
  refine measurable_option_elim (measurable_some.comp measurable_snd) ?_
    (measurable_snd.comp measurable_fst)
  exact Measurable.ite
    (measurableSet_lt (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    (measurable_some.comp (measurable_snd.comp measurable_fst))
    (measurable_some.comp measurable_snd)

/-- Borel measurability of `bestSlopeCandPen`. -/
theorem measurable_bestSlopeCandPen {pen : β → ℝ} {l : β → List (ℝ × ℝ × ℝ)}
    (hpen : Measurable pen) (hl : Measurable l) :
    Measurable fun x => bestSlopeCandPen (pen x) (l x) := by
  have hscore : Measurable fun q : ℝ × (ℝ × ℝ × ℝ) => slopeCandScore q.1 q.2 := by
    unfold slopeCandScore
    exact (measurable_fst.comp measurable_snd).sub
      (measurable_fst.mul
        (Measurable.ite (measurableSet_le measurable_const
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
          ((measurable_snd.comp (measurable_snd.comp measurable_snd)).neg)))
  have hfold : ∀ (penV : ℝ) (xs : List (ℝ × ℝ × ℝ)) (b : ℝ × ℝ × ℝ),
      xs.foldl (fun (acc : Option (ℝ × ℝ × ℝ)) cur =>
        acc.elim (some cur) fun best =>
          if slopeCandScore penV best < slopeCandScore penV cur
          then some cur else some best) (some b)
      = some (xs.foldl (fun best cur =>
          if slopeCandScore penV best < slopeCandScore penV cur then cur else best) b) := by
    intro penV xs; induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro b; rw [List.foldl_cons, List.foldl_cons]
      dsimp only [Option.elim]
      split_ifs <;> exact ih _
  have heq : (fun x => bestSlopeCandPen (pen x) (l x))
      = fun x => (l x).foldl (fun (acc : Option (ℝ × ℝ × ℝ)) cur =>
          acc.elim (some cur) fun best =>
            if slopeCandScore (pen x) best < slopeCandScore (pen x) cur
            then some cur else some best) none := by
    funext x; cases h : l x with
    | nil => rfl
    | cons a tl => simp [bestSlopeCandPen, hfold]
  rw [heq]
  refine measurable_list_foldl ?_ measurable_const hl
  refine measurable_option_elim (measurable_some.comp measurable_snd) ?_
    (measurable_snd.comp measurable_fst)
  exact Measurable.ite
    (measurableSet_lt
      (hscore.comp ((hpen.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        measurable_snd))
      (hscore.comp ((hpen.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))))
    (measurable_some.comp (measurable_snd.comp measurable_fst))
    (measurable_some.comp measurable_snd)

private theorem list_flatMap_eq_foldl {α γ : Type*} (f : α → List γ) (l : List α) :
    l.flatMap f = l.foldl (fun acc x => acc ++ f x) [] := by
  have key : ∀ (l : List α) (acc : List γ),
      acc ++ l.flatMap f = l.foldl (fun a x => a ++ f x) acc := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons a tl ih =>
      intro acc; simp only [List.flatMap_cons, List.foldl_cons, ← List.append_assoc]; exact ih _
  simpa using key l []

private theorem measurable_pairSlopeKnots (knotEnds : ℕ+) {l : β → List (EdgeObs ℝ)}
    (hl : Measurable l) :
    Measurable fun q => pairSlopeKnots knotEnds (l q) := by
  unfold pairSlopeKnots
  have hends : Measurable fun q =>
      (l q).take (knotEnds : ℕ) ++ (l q).drop ((l q).length - (knotEnds : ℕ)) :=
    measurable_list_append (measurable_list_take' hl measurable_const)
      (measurable_list_drop' hl
        ((Measurable.of_discrete (f := fun n : ℕ => n - (knotEnds : ℕ))).comp
          (measurable_list_length hl)))
  have hcl : Measurable (clampSkew : ℝ → ℝ) := by
    unfold clampSkew; exact measurable_const.max (measurable_const.min measurable_id)
  have hpair : Measurable fun p : EdgeObs ℝ × EdgeObs ℝ =>
      (if p.1.sendTime < p.2.sendTime then
        [clampSkew (((p.2.replyRecvTime - p.2.sendTime) - (p.1.replyRecvTime - p.1.sendTime))
          / (p.2.sendTime - p.1.sendTime))]
      else []) ++
      (if p.1.recvTime < p.2.recvTime then
        [clampSkew (-(((p.2.recvTime - p.2.replySendTime) - (p.1.recvTime - p.1.replySendTime))
          / (p.2.recvTime - p.1.recvTime)))]
      else []) :=
    measurable_list_append
      (Measurable.ite
        (measurableSet_lt (eo_send'.comp measurable_fst) (eo_send'.comp measurable_snd))
        (measurable_list_cons
          (hcl.comp ((((eo_replyRecv'.comp measurable_snd).sub (eo_send'.comp measurable_snd)).sub
            ((eo_replyRecv'.comp measurable_fst).sub (eo_send'.comp measurable_fst))).div
            ((eo_send'.comp measurable_snd).sub (eo_send'.comp measurable_fst))))
          measurable_const)
        measurable_const)
      (Measurable.ite
        (measurableSet_lt (eo_recv'.comp measurable_fst) (eo_recv'.comp measurable_snd))
        (measurable_list_cons
          (hcl.comp (((((eo_recv'.comp measurable_snd).sub (eo_replySend'.comp measurable_snd)).sub
            ((eo_recv'.comp measurable_fst).sub (eo_replySend'.comp measurable_fst))).div
            ((eo_recv'.comp measurable_snd).sub (eo_recv'.comp measurable_fst))).neg))
          measurable_const)
        measurable_const)
  have hinner : Measurable fun q : List (EdgeObs ℝ) × EdgeObs ℝ =>
      q.1.foldl (fun acc y => acc ++
        ((if q.2.sendTime < y.sendTime then
          [clampSkew (((y.replyRecvTime - y.sendTime) - (q.2.replyRecvTime - q.2.sendTime))
            / (y.sendTime - q.2.sendTime))]
        else []) ++
        (if q.2.recvTime < y.recvTime then
          [clampSkew (-(((y.recvTime - y.replySendTime) - (q.2.recvTime - q.2.replySendTime))
            / (y.recvTime - q.2.recvTime)))]
        else []))) [] := by
    refine measurable_list_foldl ?_ measurable_const measurable_fst
    exact measurable_list_append (measurable_snd.comp measurable_fst)
      (hpair.comp ((measurable_snd.comp
        (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  simp_rw [list_flatMap_eq_foldl]
  refine measurable_list_foldl ?_ measurable_const hends
  exact measurable_list_append (measurable_snd.comp measurable_fst)
    (hinner.comp ((hends.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))

/-- Borel measurability of `driftCompOneWayEst`. -/
theorem measurable_driftCompOneWayEst (slopeGridHalf knotEnds : ℕ+)
    (slopePenFrac maxReplyLag rttFloor : ℝ)
    {now tCut : β → ℝ} {xs : β → List (EdgeObs ℝ)}
    (hnow : Measurable now) (htCut : Measurable tCut) (hxs : Measurable xs) :
    Measurable fun q => driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor
      (now q) (tCut q) (xs q) := by
  let valid : β → List (EdgeObs ℝ) := fun q => validExchanges maxReplyLag (xs q)
  have hvalid : Measurable valid := by
    dsimp only [valid, validExchanges]
    exact measurable_list_filter'
      (q := fun _ y => decide (0 ≤ y.replyLag ∧ y.replyLag ≤ maxReplyLag ∧ 0 < y.rtt))
      (measurable_decide'
        ((measurableSet_le measurable_const (eo_replyLag'.comp measurable_snd)).inter
          ((measurableSet_le (eo_replyLag'.comp measurable_snd) measurable_const).inter
            (measurableSet_lt measurable_const (eo_rtt'.comp measurable_snd))))) hxs
  let recent : β → List (EdgeObs ℝ) := fun q =>
    (valid q).filter fun y => decide (tCut q ≤ y.sendTime)
  have hrec : Measurable recent :=
    measurable_list_filter' (measurable_decide' (measurableSet_le (htCut.comp measurable_fst)
      (eo_send'.comp measurable_snd))) hvalid
  have harg : Measurable fun q => (valid q).argmin EdgeObs.rtt :=
    measurable_list_argmin_param (f := fun (_ : β) (y : EdgeObs ℝ) => y.rtt)
      (show Measurable (Function.uncurry fun (_ : β) (y : EdgeObs ℝ) => y.rtt) from
        eo_rtt'.comp measurable_snd)
      hvalid
  let fb : EdgeObs ℝ → Option (EdgeEst ℝ) := fun best =>
    some ⟨best.offsetEst, 0, best.midTime, max rttFloor best.rtt⟩
  have hfb : Measurable fb :=
    measurable_some.comp (ee_mk' eo_offsetEst' measurable_const eo_midTime'
      (measurable_const.max eo_rtt'))
  have hpen : Measurable fun q => slopePenFrac * max (0 : ℝ) (now q - tCut q) :=
    measurable_const.mul (measurable_const.max (hnow.sub htCut))
  have hslopes : Measurable fun q =>
      slopeGrid (K := ℝ) slopeGridHalf ++ pairSlopeKnots knotEnds (recent q) :=
    measurable_list_append measurable_const (measurable_pairSlopeKnots knotEnds hrec)
  have hcands : Measurable fun q =>
      (slopeGrid (K := ℝ) slopeGridHalf ++ pairSlopeKnots knotEnds (recent q)).filterMap
        (evalSlopeCand (now q) (recent q)) :=
    measurable_list_filterMap
      (measurable_evalSlopeCand (hnow.comp measurable_fst) measurable_snd
        (hrec.comp measurable_fst))
      hslopes
  have hbestC : Measurable fun q =>
      bestSlopeCandPen (slopePenFrac * max 0 (now q - tCut q))
        ((slopeGrid (K := ℝ) slopeGridHalf ++ pairSlopeKnots knotEnds (recent q)).filterMap
          (evalSlopeCand (now q) (recent q))) :=
    measurable_bestSlopeCandPen hpen hcands
  have heq : (fun q => driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor
        (now q) (tCut q) (xs q))
      = fun q => ((valid q).argmin EdgeObs.rtt).elim none fun best =>
          if (recent q).length = 0 then fb best
          else if (recent q).length = 1 then ((recent q).head?.elim (fb best) fb)
          else (bestSlopeCandPen (slopePenFrac * max 0 (now q - tCut q))
              ((slopeGrid (K := ℝ) slopeGridHalf ++ pairSlopeKnots knotEnds (recent q)).filterMap
                (evalSlopeCand (now q) (recent q))))
            |>.elim (fb best) fun c => some ⟨c.2.1, c.2.2, now q, max rttFloor c.1⟩ := by
    funext q; unfold driftCompOneWayEst
    dsimp only [valid, recent, fb]
    cases (validExchanges maxReplyLag (xs q)).argmin EdgeObs.rtt with
    | none => rfl
    | some best =>
      dsimp only [Option.elim]
      split
      · rename_i h; simp [h]
      · rename_i a h; simp [h]
      · rename_i h1 h2
        have hlen0 : (recent q).length ≠ 0 := fun h0 => h1 (List.eq_nil_of_length_eq_zero h0)
        have hlen1 : (recent q).length ≠ 1 := fun h1' => by
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1'; exact h2 a ha
        dsimp only [recent, valid] at hlen0 hlen1
        simp only [hlen0, hlen1, ↓reduceIte]
        cases bestSlopeCandPen (slopePenFrac * max 0 (now q - tCut q))
          ((slopeGrid (K := ℝ) slopeGridHalf ++ pairSlopeKnots knotEnds
            (List.filter (fun x => decide (tCut q ≤ x.sendTime))
              (validExchanges maxReplyLag (xs q)))).filterMap (evalSlopeCand (now q)
          (List.filter (fun x => decide (tCut q ≤ x.sendTime))
            (validExchanges maxReplyLag (xs q))))) <;> rfl
  rw [heq]
  refine measurable_option_elim measurable_const ?_ harg
  refine Measurable.ite
    (measurableSet_eq_fun ((measurable_list_length hrec).comp measurable_fst) measurable_const)
    (hfb.comp measurable_snd) ?_
  refine Measurable.ite
    (measurableSet_eq_fun ((measurable_list_length hrec).comp measurable_fst) measurable_const)
    (measurable_option_elim (hfb.comp measurable_snd) (hfb.comp measurable_snd)
      ((measurable_list_head?' hrec).comp measurable_fst)) ?_
  refine measurable_option_elim (hfb.comp measurable_snd) ?_ (hbestC.comp measurable_fst)
  exact measurable_some.comp (ee_mk' (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
    (hnow.comp (measurable_fst.comp measurable_fst))
    (measurable_const.max (measurable_fst.comp measurable_snd)))

/-- Borel measurability of `unifiedPeerEdge`. -/
theorem measurable_unifiedPeerEdge (slopeGridHalf knotEnds : ℕ+) (slopePenFrac : ℝ)
    (p : ProtocolParams ℝ) {now : β → ℝ} {xs : β → List (EdgeObs ℝ)}
    (hnow : Measurable now) (hxs : Measurable xs) :
    Measurable fun q => unifiedPeerEdge slopeGridHalf knotEnds slopePenFrac p (now q) (xs q) :=
  measurable_driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac p.maxReplyLag p.rttFloor
    hnow (hnow.sub measurable_const) hxs

/-- Borel measurability of `clampSkew`. -/
theorem measurable_clampSkew {s : β → ℝ} (hs : Measurable s) :
    Measurable fun x => clampSkew (s x) :=
  measurable_const.max (measurable_const.min hs)

/-- Borel measurability of `halfWindowSlopes`. -/
theorem measurable_halfWindowSlopes (D : ℝ) {acc : β → List (ℕ × ℝ)} (hacc : Measurable acc) :
    Measurable fun x => halfWindowSlopes D (acc x) := by
  unfold halfWindowSlopes
  have hhalf : Measurable fun x => (acc x).length / 2 :=
    (Measurable.of_discrete (f := fun n : ℕ => n / 2)).comp (measurable_list_length hacc)
  have hleft := measurable_list_take' hacc hhalf
  have hright := measurable_list_drop' hacc ((measurable_list_length hacc).sub hhalf)
  refine measurable_list_filterMap ?_ (measurable_list_zip' hleft hright)
  have hb₁ : Measurable fun q : β × (ℕ × ℝ) × (ℕ × ℝ) => q.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hr₁ : Measurable fun q : β × (ℕ × ℝ) × (ℕ × ℝ) => q.2.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hb₂ : Measurable fun q : β × (ℕ × ℝ) × (ℕ × ℝ) => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hr₂ : Measurable fun q : β × (ℕ × ℝ) × (ℕ × ℝ) => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt hb₁ hb₂)
    (measurable_some.comp (measurable_clampSkew
      ((hr₂.sub hr₁).div ((measurable_natCast' (hb₂.sub hb₁)).mul measurable_const))))
    measurable_const

/-- Borel measurability of `deviceFilter`. -/
theorem measurable_deviceFilter (win : ℕ) (tol D : ℝ)
    {ring : β → List (ℕ × ℝ × ℝ)} (hring : Measurable ring) :
    Measurable fun x => deviceFilter win tol D (ring x) := by
  let accBlocks : β → List ℕ := fun x =>
    (((ring x).drop ((ring x).length - win)).map Prod.fst).filter
      (pauseGateAccepts win tol D (ringValue D Prod.fst (ring x)))
  have hblocks : Measurable fun x => ((ring x).drop ((ring x).length - win)).map Prod.fst :=
    measurable_map_of' measurable_fst
      (measurable_list_drop' hring ((measurable_list_length hring).sub measurable_const))
  have htcb : ∀ j, Measurable fun x => ringValue D Prod.fst (ring x) j := fun j =>
    (measurable_ringValue D measurable_fst hring).comp (measurable_id.prodMk measurable_const)
  have haccB : Measurable accBlocks :=
    measurable_list_filter' (measurable_pauseGateAccepts win tol D htcb) hblocks
  let acc : β → List (ℕ × ℝ) := fun x =>
    (accBlocks x).map fun b => (b, ringValue D Prod.snd (ring x) b - (b : ℝ) * D)
  have hacc : Measurable acc :=
    measurable_list_map
      (measurable_snd.prodMk ((measurable_ringValue D measurable_snd hring).sub
        ((measurable_natCast' measurable_snd).mul measurable_const))) haccB
  have heq : (fun x => deviceFilter win tol D (ring x))
      = fun x => (acc x).getLast?.elim none fun br =>
          let slopes := halfWindowSlopes D (acc x)
          let slope := if slopes.isEmpty then 0 else medianOf slopes
          let origs := (acc x).map fun (b, r) => r - slope * (((b : ℝ) - (br.1 : ℝ)) * D)
          some ⟨br.1, medianOf origs, slope⟩ := by
    funext x; unfold deviceFilter
    dsimp only [acc, accBlocks]
    cases (((((ring x).drop ((ring x).length - win)).map Prod.fst).filter
        (pauseGateAccepts win tol D (ringValue D Prod.fst (ring x)))).map
        fun b => (b, ringValue D Prod.snd (ring x) b - (b : ℝ) * D)).getLast? with
    | none => rfl
    | some br => rfl
  rw [heq]
  refine measurable_option_elim measurable_const ?_ (measurable_list_getLast?' hacc)
  have hslopes : Measurable fun q : β × (ℕ × ℝ) => halfWindowSlopes D (acc q.1) :=
    measurable_halfWindowSlopes D (hacc.comp measurable_fst)
  have hslope : Measurable fun q : β × (ℕ × ℝ) =>
      if (halfWindowSlopes D (acc q.1)).isEmpty then (0 : ℝ)
      else medianOf (halfWindowSlopes D (acc q.1)) :=
    measurable_cond' (measurable_list_isEmpty' hslopes) measurable_const
      (measurable_medianOf hslopes)
  have horigs : Measurable fun q : β × (ℕ × ℝ) =>
      (acc q.1).map fun br => br.2 - (if (halfWindowSlopes D (acc q.1)).isEmpty then 0
        else medianOf (halfWindowSlopes D (acc q.1))) * (((br.1 : ℝ) - (q.2.1 : ℝ)) * D) :=
    measurable_list_map
      ((measurable_snd.comp measurable_snd).sub
        ((hslope.comp measurable_fst).mul
          (((measurable_natCast' (measurable_fst.comp measurable_snd)).sub
            (measurable_natCast' (measurable_fst.comp (measurable_snd.comp measurable_fst)))).mul
            measurable_const)))
      (hacc.comp measurable_fst)
  exact measurable_some.comp (de_mk (measurable_fst.comp measurable_snd)
    (measurable_medianOf horigs) hslope)

/-- `blindBlueSolve` coincides identically with `blueSolve` on `cfg.toNeutralTold` (whose
`pairShape` is identically zero). -/
theorem blindBlueSolve_eq_blueSolve [DecidableEq H] (cfg : UnifiedConfig H R ℝ)
    (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) :
    blindBlueSolve cfg p edges now = blueSolve cfg.toNeutralTold p edges now := by
  unfold blindBlueSolve blueSolve
  dsimp only
  have hw : (fun u v => if u = v then (0 : ℝ) else
        ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
          measuredEdgeWeight p.rttFloor e.minRtt).getD 0)
      = fun u v => if u = v then (0 : ℝ) else
        ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
          (2 * cfg.toNeutralTold.pairShape u v + 1)
            * measuredEdgeWeight p.rttFloor e.minRtt).getD 0 := by
    funext u v; simp [UnifiedConfig.toNeutralTold]
  rw [hw]; rfl

/-- Borel measurability of `blindBlueSolve`. -/
theorem measurable_blindBlueSolve [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ)
    {edges : β → List (H × H × EdgeEst ℝ)} {now : β → ℝ}
    (hedges : Measurable edges) (hnow : Measurable now) :
    Measurable fun x => blindBlueSolve cfg p (edges x) (now x) := by
  rw [show (fun x => blindBlueSolve cfg p (edges x) (now x))
      = fun x => blueSolve cfg.toNeutralTold p (edges x) (now x) from
    funext fun x => blindBlueSolve_eq_blueSolve cfg p (edges x) (now x)]
  exact measurable_blueSolve cfg.toNeutralTold p hedges hnow

/-- Borel measurability of `SpeakerStats.addN`. -/
theorem measurable_speakerStats_addN (latGrid : ℕ+) {a b : β → SpeakerStats}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => SpeakerStats.addN latGrid (a x) (b x) :=
  (Measurable.of_discrete (f := fun q : SpeakerStats × SpeakerStats =>
    SpeakerStats.addN latGrid q.1 q.2)).comp (ha.prodMk hb)

/-- Borel measurability of `sumSpeakerStats`. -/
theorem measurable_sumSpeakerStats (latGrid : ℕ+) {xs : β → List SpeakerStats}
    (hxs : Measurable xs) :
    Measurable fun x => sumSpeakerStats latGrid (xs x) :=
  (Measurable.of_discrete (f := sumSpeakerStats latGrid)).comp hxs

/-- Borel measurability of `devSafeReport`. -/
theorem measurable_devSafeReport (cbJitterTol biasTol refOff : ℝ) {now adjRep : β → ℝ}
    (hnow : Measurable now) (hadj : Measurable adjRep) :
    Measurable fun x => devSafeReport cbJitterTol biasTol refOff (now x) (adjRep x) := by
  unfold devSafeReport
  have hanc : Measurable fun x => now x + refOff := hnow.add measurable_const
  exact Measurable.ite
    ((measurableSet_le (hanc.sub measurable_const) hadj).inter
      (measurableSet_le hadj (hanc.add measurable_const)))
    hadj hanc

/-- Borel measurability of `updateSlowRing`. -/
theorem measurable_updateSlowRing (slowCap : ℕ+) (stride : ℕ) {slowRing acc : β → List (ℕ × ℝ)}
    (hslow : Measurable slowRing) (hacc : Measurable acc) :
    Measurable fun x => updateSlowRing slowCap stride (slowRing x) (acc x) := by
  have heq : (fun x => updateSlowRing slowCap stride (slowRing x) (acc x))
      = fun x => (acc x).getLast?.elim (slowRing x) fun br =>
          let canPush := (slowRing x).getLast?.elim true fun bl => decide (bl.1 + stride ≤ br.1)
          if canPush then pushBounded (slowCap : ℕ) br (slowRing x) else slowRing x := by
    funext x; unfold updateSlowRing
    cases (acc x).getLast? with
    | none => rfl
    | some br =>
        cases (slowRing x).getLast? with
        | none => rfl
        | some bl => rfl
  rw [heq]
  refine measurable_option_elim hslow ?_ (measurable_list_getLast?' hacc)
  have hcan : Measurable fun q : β × (ℕ × ℝ) =>
      (slowRing q.1).getLast?.elim true fun bl => decide (bl.1 + stride ≤ q.2.1) :=
    measurable_option_elim measurable_const
      (measurable_decide' (measurableSet_le
        ((measurable_fst.comp measurable_snd).add measurable_const)
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
      (measurable_list_getLast?' (hslow.comp measurable_fst))
  exact measurable_cond' hcan
    (measurable_pushBounded' (slowCap : ℕ) measurable_snd (hslow.comp measurable_fst))
    (hslow.comp measurable_fst)

/-- Borel measurability of `deviceFilterWithSlow`. -/
theorem measurable_deviceFilterWithSlow (slowCap slowMinAnchors : ℕ+) (win stride : ℕ)
    (tol D : ℝ) {ring : β → List (ℕ × ℝ × ℝ)} {slowRing : β → List (ℕ × ℝ)}
    (hring : Measurable ring) (hslow : Measurable slowRing) :
    Measurable fun x =>
      deviceFilterWithSlow slowCap slowMinAnchors win stride tol D (ring x) (slowRing x) := by
  let accBlocks : β → List ℕ := fun x =>
    (((ring x).drop ((ring x).length - win)).map Prod.fst).filter
      (pauseGateAccepts win tol D (ringValue D Prod.fst (ring x)))
  have hblocks : Measurable fun x => ((ring x).drop ((ring x).length - win)).map Prod.fst :=
    measurable_map_of' measurable_fst (measurable_list_drop' hring
      ((measurable_list_length hring).sub measurable_const))
  have htcb : ∀ b : ℕ, Measurable fun x => ringValue D Prod.fst (ring x) b := fun b =>
    (measurable_ringValue D measurable_fst hring).comp (measurable_id.prodMk measurable_const)
  have haccB : Measurable accBlocks :=
    measurable_list_filter' (measurable_pauseGateAccepts win tol D htcb) hblocks
  let acc : β → List (ℕ × ℝ) := fun x =>
    (accBlocks x).map fun b => (b, ringValue D Prod.snd (ring x) b - (b : ℝ) * D)
  have hacc : Measurable acc :=
    measurable_list_map
      (measurable_snd.prodMk ((measurable_ringValue D measurable_snd hring).sub
        ((measurable_natCast' measurable_snd).mul measurable_const))) haccB
  let nextSlow : β → List (ℕ × ℝ) := fun x => updateSlowRing slowCap stride (slowRing x) (acc x)
  have hnextSlow : Measurable nextSlow := measurable_updateSlowRing slowCap stride hslow hacc
  have hest : Measurable fun x =>
      (acc x).getLast?.elim (none : Option (DevEst ℝ)) fun br =>
        let slopeSrc := if (slowMinAnchors : ℕ) ≤ (nextSlow x).length then nextSlow x else acc x
        let slopes := halfWindowSlopes D slopeSrc
        let slope := if slopes.isEmpty then 0 else medianOf slopes
        let origs := (acc x).map fun (b, r) => r - slope * (((b : ℝ) - (br.1 : ℝ)) * D)
        some ⟨br.1, medianOf origs, slope⟩ := by
    refine measurable_option_elim measurable_const ?_ (measurable_list_getLast?' hacc)
    have hsrc : Measurable fun q : β × (ℕ × ℝ) =>
        if (slowMinAnchors : ℕ) ≤ (nextSlow q.1).length then nextSlow q.1 else acc q.1 :=
      Measurable.ite (measurableSet_le measurable_const
        (measurable_list_length (hnextSlow.comp measurable_fst)))
        (hnextSlow.comp measurable_fst) (hacc.comp measurable_fst)
    have hslopes : Measurable fun q : β × (ℕ × ℝ) =>
        halfWindowSlopes D
          (if (slowMinAnchors : ℕ) ≤ (nextSlow q.1).length then nextSlow q.1 else acc q.1) :=
      measurable_halfWindowSlopes D hsrc
    have hslope : Measurable fun q : β × (ℕ × ℝ) =>
        if (halfWindowSlopes D
          (if (slowMinAnchors : ℕ) ≤ (nextSlow q.1).length
            then nextSlow q.1 else acc q.1)).isEmpty
        then (0 : ℝ)
        else medianOf (halfWindowSlopes D
          (if (slowMinAnchors : ℕ) ≤ (nextSlow q.1).length then nextSlow q.1 else acc q.1)) :=
      measurable_cond' (measurable_list_isEmpty' hslopes) measurable_const
        (measurable_medianOf hslopes)
    have horigs : Measurable fun q : β × (ℕ × ℝ) =>
        (acc q.1).map fun br => br.2 - (if (halfWindowSlopes D
          (if (slowMinAnchors : ℕ) ≤ (nextSlow q.1).length
            then nextSlow q.1 else acc q.1)).isEmpty
          then 0 else medianOf (halfWindowSlopes D
            (if (slowMinAnchors : ℕ) ≤ (nextSlow q.1).length then nextSlow q.1 else acc q.1)))
          * (((br.1 : ℝ) - (q.2.1 : ℝ)) * D) :=
      measurable_list_map
        ((measurable_snd.comp measurable_snd).sub
          ((hslope.comp measurable_fst).mul
            (((measurable_natCast' (measurable_fst.comp measurable_snd)).sub
              (measurable_natCast' (measurable_fst.comp (measurable_snd.comp measurable_fst)))).mul
              measurable_const)))
        (hacc.comp measurable_fst)
    exact measurable_some.comp (de_mk (measurable_fst.comp measurable_snd)
      (measurable_medianOf horigs) hslope)
  have heq : (fun x =>
        deviceFilterWithSlow slowCap slowMinAnchors win stride tol D (ring x) (slowRing x))
      = fun x =>
          ((acc x).getLast?.elim (none : Option (DevEst ℝ)) fun br =>
            let slopeSrc := if (slowMinAnchors : ℕ) ≤ (nextSlow x).length then nextSlow x else acc x
            let slopes := halfWindowSlopes D slopeSrc
            let slope := if slopes.isEmpty then 0 else medianOf slopes
            let origs := (acc x).map fun (b, r) => r - slope * (((b : ℝ) - (br.1 : ℝ)) * D)
            some ⟨br.1, medianOf origs, slope⟩,
          nextSlow x) := by
    funext x; unfold deviceFilterWithSlow
    dsimp only [nextSlow, acc, accBlocks]
    cases (((((ring x).drop ((ring x).length - win)).map Prod.fst).filter
        (pauseGateAccepts win tol D (ringValue D Prod.fst (ring x)))).map
        fun b => (b, ringValue D Prod.snd (ring x) b - (b : ℝ) * D)).getLast? <;> rfl
  rw [heq]
  exact hest.prodMk hnextSlow

/-- Borel measurability of `recordRecoveredUnified`. -/
theorem measurable_recordRecoveredUnified (latGrid : ℕ+) (maxLat : ℝ) {s : β → SpeakerStats}
    {d : β → ℝ} (hs : Measurable s) (hd : Measurable d) :
    Measurable fun x => recordRecoveredUnified latGrid maxLat (s x) (d x) := by
  have hb : Measurable fun x => unifiedBucketIdx latGrid maxLat (d x) := by
    unfold unifiedBucketIdx
    exact measurable_list_find?'
      (measurable_decide' (measurableSet_le (hd.comp measurable_fst)
        ((Measurable.of_discrete (f := unifiedLatencyGrid latGrid maxLat)).comp measurable_snd)))
      measurable_const
  have heq : (fun x => recordRecoveredUnified latGrid maxLat (s x) (d x))
      = fun x => (unifiedBucketIdx latGrid maxLat (d x)).elim
          ({ s x with unrecovered := (s x).unrecovered + 1, total := (s x).total + 1 })
          (fun j => { s x with
            counts := (s x).counts.set j.val ((s x).counts.getD j.val 0 + 1)
            total := (s x).total + 1 }) := by
    funext x; unfold recordRecoveredUnified; cases unifiedBucketIdx latGrid maxLat (d x) <;> rfl
  rw [heq]
  exact measurable_option_elim
    ((Measurable.of_discrete (f := fun st : SpeakerStats =>
      ({ st with
          unrecovered := st.unrecovered + 1, total := st.total + 1 } : SpeakerStats))).comp hs)
    ((Measurable.of_discrete (f := fun q : SpeakerStats × Fin ((latGrid : ℕ) + 1) =>
      ({ q.1 with
        counts := q.1.counts.set q.2.val (q.1.counts.getD q.2.val 0 + 1)
        total := q.1.total + 1 } : SpeakerStats))).comp
      ((hs.comp measurable_fst).prodMk measurable_snd))
    hb

/-- Borel measurability of `argminFin` for measurable score families (polymorphic in `n : ℕ`
so `List.finRange (n + 1)` is never unfolded). -/
private theorem measurable_argminFin {n : ℕ} {f : β → Fin (n + 1) → ℝ}
    (hf : ∀ j, Measurable fun x => f x j) :
    Measurable fun x => argminFin (f x) := by
  unfold argminFin
  refine measurable_list_foldl ?_ measurable_const (measurable_const (a := List.finRange (n + 1)))
  have hfj : Measurable fun z : (β × Fin (n + 1)) × Fin (n + 1) => f z.1.1 z.2 :=
    (measurable_from_prod_countable_left (f := fun q : β × Fin (n + 1) => f q.1 q.2) hf).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hfb : Measurable fun z : (β × Fin (n + 1)) × Fin (n + 1) => f z.1.1 z.1.2 :=
    (measurable_from_prod_countable_left (f := fun q : β × Fin (n + 1) => f q.1 q.2) hf).comp
      measurable_fst
  have hmin : (fun z : (β × Fin (n + 1)) × Fin (n + 1) => minStep (f z.1.1) z.1.2 z.2)
      = fun z => if f z.1.1 z.2 < f z.1.1 z.1.2 then z.2 else z.1.2 := rfl
  rw [hmin]
  exact Measurable.ite (measurableSet_lt hfj hfb) measurable_snd
    (measurable_snd.comp measurable_fst)

/-- Borel measurability of `coupledIdx` for measurable cost families (polymorphic in `K : ℕ`
so `Fin (K + 1)` is never unfolded). -/
private theorem measurable_coupledIdx {K : ℕ} {cost : β → Fin R → Fin (K + 1) → Fin (K + 1) → ℝ}
    (hcost : ∀ r m j, Measurable fun x => cost x r m j) (r : Fin R) :
    Measurable fun x => coupledIdx (cost x) r := by
  have hbest : ∀ m r', Measurable fun x => bestLevelIdx (cost x) m r' := fun m r' =>
    measurable_argminFin fun j => hcost r' m j
  have hcentre : Measurable fun x => bestCentreIdx (cost x) := by
    unfold bestCentreIdx
    refine measurable_argminFin fun m => ?_
    unfold centreCost
    refine Finset.measurable_sum Finset.univ fun r' _ => ?_
    exact (measurable_from_prod_countable_left
      (f := fun q : β × Fin (K + 1) => cost q.1 r' m q.2)
      (fun j => hcost r' m j)).comp (measurable_id.prodMk (hbest m r'))
  unfold coupledIdx
  exact (measurable_from_prod_countable_left
    (f := fun q : β × Fin (K + 1) => bestLevelIdx (cost q.1) q.2 r)
    (fun m => hbest m r)).comp (measurable_id.prodMk hcentre)

private theorem chooseWindowExcess_eq_of_sync_zero {R : ℕ} (latGrid : ℕ+)
    (p : ProtocolParams ℝ) (tgt : ℝ) (ws : Fin R → SpeakerStats) (hs : p.weights.sync = 0) :
    chooseWindowExcess latGrid p tgt ws
      = fun r => unifiedLatencyGrid latGrid p.maxLat
          (argminFin (excessLevelCostFromTab latGrid p tgt ws
            (fun r' => suffixStrictSums (ws r').counts) r 0)) := by
  dsimp only [chooseWindowExcess]
  simp only [hs, ↓reduceIte]

private theorem chooseWindowExcess_eq_of_sync_ne {R : ℕ} (latGrid : ℕ+)
    (p : ProtocolParams ℝ) (tgt : ℝ) (ws : Fin R → SpeakerStats) (hs : p.weights.sync ≠ 0) :
    chooseWindowExcess latGrid p tgt ws
      = fun r => unifiedLatencyGrid latGrid p.maxLat
          (@coupledIdx ℝ _ Real.instAddCommMonoid R (latGrid : ℕ)
            (excessLevelCostFromTab latGrid p tgt ws
              (fun r' => suffixStrictSums (ws r').counts)) r) := by
  dsimp only [chooseWindowExcess]
  simp only [hs, ↓reduceIte]

/-- Borel measurability of `chooseWindowExcess` (jointly in live `tgtLat` and `winStats`). -/
theorem measurable_chooseWindowExcess (latGrid : ℕ+) (p : ProtocolParams ℝ)
    {tgtLat : β → ℝ} {winStats : β → Fin R → SpeakerStats}
    (htgt : Measurable tgtLat) (hw : Measurable winStats) :
    Measurable fun x => chooseWindowExcess latGrid p (tgtLat x) (winStats x) := by
  have hfixed : ∀ ws0 : Fin R → SpeakerStats,
      Measurable fun tgt : ℝ => chooseWindowExcess latGrid p tgt ws0 := fun ws0 => by
    have hlin : Measurable fun tgt : ℝ => unifiedExcessLinearWeight p tgt := by
      unfold unifiedExcessLinearWeight
      by_cases hT : p.weights.tracking = 0
      · simp only [hT, ↓reduceIte]; exact measurable_const
      · simp only [hT, ↓reduceIte]
        exact measurable_const.max (measurable_const.sub (measurable_const.mul measurable_id))
    have hcost : ∀ r m j, Measurable fun tgt : ℝ =>
        excessLevelCostFromTab latGrid p tgt ws0
          (fun r' => suffixStrictSums (ws0 r').counts) r m j :=
      fun r m j => by
        unfold excessLevelCostFromTab
        exact (measurable_const.add ((hlin.mul measurable_const).add measurable_const)).add
          measurable_const
    by_cases hs : p.weights.sync = 0
    · have heq : (fun tgt : ℝ => chooseWindowExcess latGrid p tgt ws0) =
          fun tgt r => unifiedLatencyGrid latGrid p.maxLat
            (argminFin (excessLevelCostFromTab latGrid p tgt ws0
              (fun r' => suffixStrictSums (ws0 r').counts) r 0)) :=
        funext fun tgt => chooseWindowExcess_eq_of_sync_zero latGrid p tgt ws0 hs
      rw [heq]
      exact measurable_pi_iff.mpr fun r =>
        (Measurable.of_discrete (f := unifiedLatencyGrid latGrid p.maxLat)).comp
          (measurable_argminFin (n := (latGrid : ℕ)) fun j => hcost r 0 j)
    · have heq : (fun tgt : ℝ => chooseWindowExcess latGrid p tgt ws0) =
          fun tgt r => unifiedLatencyGrid latGrid p.maxLat
            (coupledIdx (excessLevelCostFromTab latGrid p tgt ws0
              (fun r' => suffixStrictSums (ws0 r').counts)) r) :=
        funext fun tgt => chooseWindowExcess_eq_of_sync_ne latGrid p tgt ws0 hs
      rw [heq]
      exact measurable_pi_iff.mpr fun r =>
        (Measurable.of_discrete (f := unifiedLatencyGrid latGrid p.maxLat)).comp
          (measurable_coupledIdx (K := (latGrid : ℕ)) hcost r)
  have hjoint : Measurable fun q : ℝ × (Fin R → SpeakerStats) =>
      chooseWindowExcess latGrid p q.1 q.2 :=
    measurable_from_prod_countable_left hfixed
  exact Measurable.comp (f := fun x => (tgtLat x, winStats x)) hjoint (htgt.prodMk hw)

end Components4

/-! ### Handlers and `unifiedStepHost` measurability -/

section Handlers4

variable {H : Type} {R : ℕ} {β : Type*}
  [DecidableEq H] [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
  [MeasurableSpace β]

private theorem measurable_unifiedSyncFor (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ)
    {st : β → UnifiedState H R ℝ} (hst : Measurable st) (dst : H) :
    Measurable fun x => unifiedSyncFor cfg p (st x) dst := by
  unfold unifiedSyncFor
  refine si_mk' ((measurable_pi_apply dst).comp (us_blue.comp hst)).fst
    ((measurable_pi_apply dst).comp (us_blue.comp hst)).snd (us_blueRef.comp hst) ?_
    (us_epochId.comp hst) ?_
  · exact measurable_const_list_map (List.finRange R) fun r =>
      measurable_const.prodMk ((measurable_pi_apply r).comp (us_excess.comp hst))
  · exact measurable_option_isSome (measurable_edgeLookup
      (measurable_freshEdges p.adaptTime (us_blueRef.comp hst) (us_edges.comp hst)) cfg.sender dst)

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_unifiedApplySync (latGrid : ℕ+) {st : β → UnifiedState H R ℝ}
    {info : β → SyncInfo R ℝ} (hst : Measurable st) (hinfo : Measurable info) :
    Measurable fun x => unifiedApplySync latGrid (st x) (info x) := by
  let accept : β → Bool := fun x =>
    ((st x).sync).elim true fun prev =>
      !prev.ready
        || ((info x).ready && decide (prev.epochId < (info x).epochId)
            && decide (prev.refTime ≤ (info x).refTime))
  have hacc : Measurable accept := by
    refine measurable_option_elim measurable_const ?_ (us_sync.comp hst)
    have h1 : Measurable fun q : β × SyncInfo R ℝ => !q.2.ready :=
      (Measurable.of_discrete (f := Bool.not)).comp (si_ready'.comp measurable_snd)
    have h2 : Measurable fun q : β × SyncInfo R ℝ => (info q.1).ready :=
      si_ready'.comp (hinfo.comp measurable_fst)
    have h2e : Measurable fun q : β × SyncInfo R ℝ =>
        decide (q.2.epochId < (info q.1).epochId) :=
      measurable_decide'
        (measurableSet_lt (si_epochId'.comp measurable_snd)
          (si_epochId'.comp (hinfo.comp measurable_fst)))
    have h3 : Measurable fun q : β × SyncInfo R ℝ => decide (q.2.refTime ≤ (info q.1).refTime) :=
      measurable_decide'
        (measurableSet_le (si_ref'.comp measurable_snd) (si_ref'.comp (hinfo.comp measurable_fst)))
    exact (Measurable.of_discrete
        (f := fun t : Bool × Bool × Bool × Bool => t.1 || (t.2.1 && t.2.2.1 && t.2.2.2)))
      |>.comp (h1.prodMk (h2.prodMk (h2e.prodMk h3)))
  have hrot : MeasurableSet {x : β | (st x).epochId < (info x).epochId} :=
    measurableSet_lt (us_epochId.comp hst) (si_epochId'.comp hinfo)
  let nextExcess : β → Fin R → ℝ := fun x =>
    if (st x).epochId < (info x).epochId then
      (info x).levels.foldl (fun f p => Function.update f p.1 p.2) (st x).excess
    else (st x).excess
  have hne : Measurable nextExcess :=
    Measurable.ite hrot
      (measurable_list_foldl
        (measurable_function_update (measurable_snd.comp measurable_fst)
          (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
        (us_excess.comp hst) (si_levels'.comp hinfo))
      (us_excess.comp hst)
  have hns : Measurable fun x =>
      if (st x).epochId < (info x).epochId then fun _ : Fin R => SpeakerStats.emptyN latGrid
      else (st x).curRoundStats :=
    Measurable.ite hrot measurable_const (us_curRoundStats.comp hst)
  have hnep : Measurable fun x =>
      if (st x).epochId < (info x).epochId then (info x).epochId else (st x).epochId :=
    Measurable.ite hrot (si_epochId'.comp hinfo) (us_epochId.comp hst)
  have heq : (fun x => unifiedApplySync latGrid (st x) (info x))
      = fun x =>
          let nextStats := if (st x).epochId < (info x).epochId
            then fun _ => SpeakerStats.emptyN latGrid else (st x).curRoundStats
          let nextEpoch := if (st x).epochId < (info x).epochId then (info x).epochId
            else (st x).epochId
          if accept x then
            { st x with
              sync := some (info x), ready := (st x).ready || (info x).ready
              epochId := nextEpoch, excess := nextExcess x, curRoundStats := nextStats }
          else
            { st x with
              epochId := nextEpoch, excess := nextExcess x, curRoundStats := nextStats } := by
    funext x; unfold unifiedApplySync
    dsimp only [accept, nextExcess]
    refine if_congr ?_ rfl rfl
    cases (st x).sync with
    | none => rfl
    | some prev => simp [Bool.or_eq_true, Bool.and_eq_true]
  rw [heq]
  refine measurable_cond' hacc ?_ ?_
  · refine us_with (h1b := ?_) (h4a := ?_) (h4b := ?_) (h5 := ?_) <;> dsimp only
    · exact (us_blue.comp hst).prodMk ((us_blueRef.comp hst).prodMk
        ((measurable_some.comp hinfo).prodMk
          ((Measurable.of_discrete (f := fun ab : Bool × Bool => ab.1 || ab.2)).comp
            ((us_ready.comp hst).prodMk (si_ready'.comp hinfo)))))
    · exact hnep.prodMk ((us_epochStart.comp hst).prodMk (us_epochCap.comp hst))
    · exact hns.prodMk (us_roundHist.comp hst)
    · exact hne.prodMk ((us_lastPlayed.comp hst).prodMk ((us_lqr.comp hst).prodMk
        ((us_needTop.comp hst).prodMk (us_pend.comp hst))))
  · refine us_with (h4a := ?_) (h4b := ?_) (h5 := ?_) <;> dsimp only
    · exact hnep.prodMk ((us_epochStart.comp hst).prodMk (us_epochCap.comp hst))
    · exact hns.prodMk (us_roundHist.comp hst)
    · exact hne.prodMk ((us_lastPlayed.comp hst).prodMk ((us_lqr.comp hst).prodMk
        ((us_needTop.comp hst).prodMk (us_pend.comp hst))))

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_unifiedOffsetFromSender (cfg : UnifiedConfig H R ℝ) (h : H)
    {st : β → UnifiedState H R ℝ} {t : β → ℝ} (hst : Measurable st) (ht : Measurable t) :
    Measurable fun x => unifiedOffsetFromSender cfg h (st x) (t x) := by
  by_cases hh : h = cfg.sender
  · have heq : (fun x => unifiedOffsetFromSender cfg h (st x) (t x)) = fun _ => 0 :=
      funext fun _ => by simp [unifiedOffsetFromSender, hh]
    rw [heq]; exact measurable_const
  · have heq : (fun x => unifiedOffsetFromSender cfg h (st x) (t x))
        = fun x => (st x).sync.elim (0 : ℝ) fun info =>
            let s := max (-(2 * maxRelSkew)) (min (2 * maxRelSkew) info.slope)
            info.off + s * (t x - info.off - info.refTime) / (1 + s) := by
      funext x; unfold unifiedOffsetFromSender; simp only [hh, ↓reduceIte]
      cases (st x).sync <;> rfl
    rw [heq]
    refine measurable_option_elim measurable_const ?_ (us_sync.comp hst)
    have hoff : Measurable fun q : β × SyncInfo R ℝ => q.2.off := si_off'.comp measurable_snd
    have hsl0 : Measurable fun q : β × SyncInfo R ℝ => q.2.slope := si_slope'.comp measurable_snd
    have hsl : Measurable fun q : β × SyncInfo R ℝ =>
        max (-(2 * maxRelSkew)) (min (2 * maxRelSkew) q.2.slope) :=
      measurable_const.max (measurable_const.min hsl0)
    have href : Measurable fun q : β × SyncInfo R ℝ => q.2.refTime := si_ref'.comp measurable_snd
    have hdiff := ((ht.comp measurable_fst).sub hoff).sub href
    have hdenom := (measurable_const (a := (1 : ℝ))).add hsl
    exact hoff.add ((hsl.mul hdiff).div hdenom)

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_unifiedNeededExcess (cfg : UnifiedConfig H R ℝ) (delayPad : ℝ)
    (p : ProtocolParams ℝ) {st : β → UnifiedState H R ℝ} (hst : Measurable st) (r : Fin R)
    {s : β → ℕ} (hs : Measurable s) :
    Measurable fun x => unifiedNeededExcess cfg delayPad p (st x) r (s x) := by
  unfold unifiedNeededExcess
  exact Measurable.ite
    (measurableSet_lt
      ((Measurable.of_discrete (f := fun n : ℕ => ((n * cfg.capBlock : ℕ) : ℝ))).comp hs)
      (((measurable_pi_apply r).comp (us_needTop.comp hst)).add measurable_const))
    (measurable_const.min
      (((measurable_pi_apply r).comp (us_excess.comp hst)).add measurable_const))
    measurable_const

private theorem measurable_unifiedPaddedExcess (maxLat pad : ℝ)
    {baseTgt rawNoPad neededExc : β → ℝ} (hb : Measurable baseTgt) (hr : Measurable rawNoPad)
    (hn : Measurable neededExc) :
    Measurable fun x => unifiedPaddedExcess maxLat pad (baseTgt x) (rawNoPad x) (neededExc x) := by
  unfold unifiedPaddedExcess
  exact Measurable.ite (measurableSet_lt measurable_const (hr.sub hb)) (hr.sub hb)
    (measurable_const.min ((measurable_const.max ((hr.add measurable_const).sub hb)).max hn))

omit [DecidableEq H] [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_unifiedAgeBounded (rate : ℝ) (capBlock lookahead : ℕ)
    (maxLat ageSlack : ℝ) {capRef : β → Option (ℕ × ℝ × ℝ)} {cand : β → ℝ}
    (hcap : Measurable capRef) (hcand : Measurable cand) :
    Measurable fun x =>
      unifiedAgeBounded rate capBlock lookahead maxLat ageSlack (capRef x) (cand x) := by
  rw [show (fun x => unifiedAgeBounded rate capBlock lookahead maxLat ageSlack (capRef x) (cand x))
      = fun x => (capRef x).elim false fun c =>
          decide ((c.1 : ℝ) ≤ cand x + (maxLat + ageSlack) * rate
            ∧ cand x ≤ (c.1 : ℝ) + capBlock + lookahead) by
    funext x; unfold unifiedAgeBounded; cases capRef x <;> rfl]
  refine measurable_option_elim measurable_const ?_ hcap
  exact measurable_decide'
    ((measurableSet_le (measurable_natCast' (measurable_fst.comp measurable_snd))
        ((hcand.comp measurable_fst).add measurable_const)).inter
      (measurableSet_le (hcand.comp measurable_fst)
        (((measurable_natCast' (measurable_fst.comp measurable_snd)).add measurable_const).add
          measurable_const)))

private theorem measurable_unifiedBaseTarget (p : ProtocolParams ℝ)
    {tgt : β → ℝ} (htgt : Measurable tgt) :
    Measurable fun x => unifiedBaseTarget p (tgt x) := by
  unfold unifiedBaseTarget
  split_ifs
  · exact htgt
  · exact measurable_const
  · exact measurable_const.max (htgt.sub measurable_const)

/-- Borel measurability of `unifiedStepHanded`. -/
theorem measurable_unifiedStepHanded (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    {st : β → UnifiedState H R ℝ} {now : β → ℝ} {frames : β → List (ℕ × ℝ)} {rep : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now)
    (hframes : Measurable frames) (hrep : Measurable rep) :
    Measurable fun x => unifiedStepHanded cfg up h (st x) (now x) (frames x) (rep x) := by
  let p := up.base
  let b : β → ℕ := fun x => (st x).capCount
  let first : β → ℕ := fun x => ((frames x).head?.map Prod.fst).getD (b x * cfg.capBlock)
  let tgtLat : β → ℝ := fun x => ((frames x).head?.map Prod.snd).getD (st x).lastTarget
  let safeReported : β → ℝ := fun x =>
    devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur)
      (now x) (rep x)
  let ring : β → List (ℕ × ℝ × ℝ) := fun x =>
    pushBounded (2 * p.devWin)
      (b x, now x, safeReported x - ((first x : ℝ) - ((b x * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
      (st x).capRing
  let filt : β → Option (DevEst ℝ) × List (ℕ × ℝ) := fun x =>
    deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin up.capSlowStride
      (gateTol physRateBound p.devWin cfg.blockDur) cfg.blockDur (ring x) (st x).capSlowRing
  let nextCapEst : β → Option (DevEst ℝ) := fun x => (filt x).1.or (st x).lastCapEst
  let nextCapSlow : β → List (ℕ × ℝ) := fun x => (filt x).2
  let rawCapRead : β → ℝ := fun x =>
    (nextCapEst x).elim ((first x : ℝ) / cfg.rate) fun e => e.readAt cfg.rate cfg.blockDur (first x)
  let capRead : β → ℝ := fun x => max (now x - 2 * cfg.capBufDur) (min (now x) (rawCapRead x))
  let lost : β → Bool := fun x => (frames x).isEmpty
  let cache : β → List (ℕ × ℕ × ℝ × ℝ) := fun x =>
    if lost x then (st x).cache
    else pushBounded p.cacheCap (b x, first x, capRead x, tgtLat x) (st x).cache
  let stats1 : β → Fin R → SpeakerStats := fun x =>
    (cfg.speakersOn h).foldl (fun acc r =>
      let rawDNoPad := now x - capRead x + cfg.speakerLead r + cfg.outBlockDur r
        + ((p.lookahead : ℕ) : ℝ) / cfg.rate
      let excD := unifiedPaddedExcess p.maxLat up.knobs.delayPad (unifiedBaseTarget p (tgtLat x))
        rawDNoPad (unifiedNeededExcess cfg up.knobs.delayPad p (st x) r (b x))
      Function.update acc r
        (if lost x then (acc r).recordUnrecovered
         else recordRecoveredUnified up.knobs.latGrid p.maxLat (acc r) excD))
      (st x).curRoundStats
  have hb : Measurable b := us_capCount.comp hst
  have hlost : Measurable lost := measurable_list_isEmpty' hframes
  have hfirst : Measurable first := measurable_option_getD
    ((Measurable.of_discrete (f := fun n : ℕ => n * cfg.capBlock)).comp hb)
    (measurable_option_map (measurable_fst.comp measurable_snd) (measurable_list_head?' hframes))
  have htgt : Measurable tgtLat := measurable_option_getD (us_lastTarget.comp hst)
    (measurable_option_map (measurable_snd.comp measurable_snd) (measurable_list_head?' hframes))
  have hsafe : Measurable safeReported :=
    measurable_devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur) hnow hrep
  have hring : Measurable ring := measurable_pushBounded' (2 * p.devWin)
    (hb.prodMk (hnow.prodMk (hsafe.sub (((measurable_natCast' hfirst).sub
      ((Measurable.of_discrete (f := fun n : ℕ => ((n * cfg.capBlock : ℕ) : ℝ))).comp hb)).div
        measurable_const)))) (us_capRing.comp hst)
  have hfilt : Measurable filt :=
    measurable_deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin
      up.capSlowStride _ _ hring (us_capSlowRing.comp hst)
  have hnextCap : Measurable nextCapEst := measurable_option_or' hfilt.fst (us_lastCapEst.comp hst)
  have hnextSlow : Measurable nextCapSlow := hfilt.snd
  have hrawCapRead : Measurable rawCapRead :=
    measurable_option_elim ((measurable_natCast' hfirst).div measurable_const)
      (measurable_devEst_readAt cfg.rate cfg.blockDur measurable_snd (hfirst.comp measurable_fst))
      hnextCap
  have hcapRead : Measurable capRead :=
    (hnow.sub measurable_const).max (hnow.min hrawCapRead)
  have hcache : Measurable cache := measurable_cond' hlost (us_cache.comp hst)
    (measurable_pushBounded' p.cacheCap
      (hb.prodMk (hfirst.prodMk (hcapRead.prodMk htgt))) (us_cache.comp hst))
  have hstats1 : Measurable stats1 := measurable_const_list_foldl' (cfg.speakersOn h) (fun r => by
    have hexc : Measurable fun q : β × (Fin R → SpeakerStats) =>
        unifiedPaddedExcess p.maxLat up.knobs.delayPad (unifiedBaseTarget p (tgtLat q.1))
          (now q.1 - capRead q.1 + cfg.speakerLead r + cfg.outBlockDur r
            + ((p.lookahead : ℕ) : ℝ) / cfg.rate)
          (unifiedNeededExcess cfg up.knobs.delayPad p (st q.1) r (b q.1)) :=
      measurable_unifiedPaddedExcess p.maxLat up.knobs.delayPad
        (measurable_unifiedBaseTarget p (htgt.comp measurable_fst))
        ((((((hnow.comp measurable_fst).sub (hcapRead.comp measurable_fst)).add
          measurable_const).add measurable_const).add measurable_const))
        (measurable_unifiedNeededExcess cfg up.knobs.delayPad p (hst.comp measurable_fst) r
          (hb.comp measurable_fst))
    exact measurable_function_update measurable_snd measurable_const
      (measurable_cond' (hlost.comp measurable_fst)
        ((Measurable.of_discrete (f := SpeakerStats.recordUnrecovered)).comp
          ((measurable_pi_apply r).comp measurable_snd))
        (measurable_recordRecoveredUnified up.knobs.latGrid p.maxLat
          ((measurable_pi_apply r).comp measurable_snd) hexc))) (us_curRoundStats.comp hst)
  have hheld := (Measurable.of_discrete (f := fun q : List (ℕ × ℕ) × List ℕ =>
    addHeld p.cacheCap q.1 q.2)).comp
      ((us_held.comp hst).prodMk (measurable_map_of' measurable_fst hframes))
  have haudio : Measurable fun x =>
      cfg.remotes.flatMap fun dst =>
        let info := unifiedSyncFor cfg p (st x) dst
        if lost x then []
        else
          let sys := (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true info :
            Msg H R ℝ), b x / (p.fecK : ℕ), b x % (p.fecK : ℕ))
          let effPar := min p.fecParities ((st x).fecPar dst)
          let parities :=
            match pacedParityIdx (p.fecK : ℕ) effPar (b x) with
            | some j =>
                let prevG := b x / (p.fecK : ℕ) - 1
                if groupCached ((st x).cache.map Prod.fst) (prevG * (p.fecK : ℕ) + (p.fecK : ℕ))
                    (p.fecK : ℕ) = true then
                  [(dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true info : Msg H R ℝ),
                    prevG, (p.fecK : ℕ) + j)]
                else []
            | none => []
          sys :: parities := by
    refine measurable_const_list_flatMap' cfg.remotes fun dst => ?_
    have hinfo := measurable_unifiedSyncFor cfg p hst dst
    have hmsg : Measurable fun x =>
        (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true
          (unifiedSyncFor cfg p (st x) dst) : Msg H R ℝ) :=
      msg_audio' hb hfirst hcapRead htgt measurable_const hinfo
    have hsys : Measurable fun x =>
        (dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true
          (unifiedSyncFor cfg p (st x) dst) : Msg H R ℝ),
          b x / (p.fecK : ℕ), b x % (p.fecK : ℕ)) :=
      measurable_const.prodMk (hmsg.prodMk
        (((Measurable.of_discrete (f := fun n : ℕ => n / (p.fecK : ℕ))).comp hb).prodMk
          ((Measurable.of_discrete (f := fun n : ℕ => n % (p.fecK : ℕ))).comp hb)))
    have hpIdx : Measurable fun x =>
        pacedParityIdx (p.fecK : ℕ) (min p.fecParities ((st x).fecPar dst)) (b x) :=
      (Measurable.of_discrete (f := fun q : ℕ × ℕ =>
        pacedParityIdx (p.fecK : ℕ) (min p.fecParities q.1) q.2)).comp
          (((measurable_pi_apply dst).comp (us_fecPar.comp hst)).prodMk hb)
    have hgc : MeasurableSet {x : β |
        groupCached ((st x).cache.map Prod.fst)
          ((b x / (p.fecK : ℕ) - 1) * (p.fecK : ℕ) + (p.fecK : ℕ)) (p.fecK : ℕ) = true} :=
      measurableSet_eq_fun
        ((Measurable.of_discrete (f := fun q : List ℕ × ℕ =>
          groupCached q.1 ((q.2 / (p.fecK : ℕ) - 1) * (p.fecK : ℕ) + (p.fecK : ℕ))
            (p.fecK : ℕ))).comp
            ((measurable_map_of' measurable_fst (us_cache.comp hst)).prodMk hb))
        measurable_const
    have hpar_eq : (fun x =>
          match pacedParityIdx (p.fecK : ℕ) (min p.fecParities ((st x).fecPar dst)) (b x) with
          | some j =>
              let prevG := b x / (p.fecK : ℕ) - 1
              if groupCached ((st x).cache.map Prod.fst) (prevG * (p.fecK : ℕ) + (p.fecK : ℕ))
                  (p.fecK : ℕ) = true then
                [(dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true
                  (unifiedSyncFor cfg p (st x) dst) : Msg H R ℝ), prevG, (p.fecK : ℕ) + j)]
              else []
          | none => [])
        = fun x =>
            (pacedParityIdx (p.fecK : ℕ) (min p.fecParities ((st x).fecPar dst)) (b x)).elim []
              fun j =>
                let prevG := b x / (p.fecK : ℕ) - 1
                if groupCached ((st x).cache.map Prod.fst) (prevG * (p.fecK : ℕ) + (p.fecK : ℕ))
                    (p.fecK : ℕ) = true then
                  [(dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true
                    (unifiedSyncFor cfg p (st x) dst) : Msg H R ℝ), prevG, (p.fecK : ℕ) + j)]
                else [] := by
      funext x
      cases pacedParityIdx (p.fecK : ℕ) (min p.fecParities ((st x).fecPar dst)) (b x) <;> rfl
    have hpar : Measurable fun x =>
        match pacedParityIdx (p.fecK : ℕ) (min p.fecParities ((st x).fecPar dst)) (b x) with
        | some j =>
            let prevG := b x / (p.fecK : ℕ) - 1
            if groupCached ((st x).cache.map Prod.fst) (prevG * (p.fecK : ℕ) + (p.fecK : ℕ))
                (p.fecK : ℕ) = true then
              [(dst, (Msg.audio (b x) (first x) (capRead x) (tgtLat x) true
                (unifiedSyncFor cfg p (st x) dst) : Msg H R ℝ), prevG, (p.fecK : ℕ) + j)]
            else []
        | none => [] := by
      rw [hpar_eq]
      refine measurable_option_elim measurable_const ?_ hpIdx
      refine Measurable.ite (hgc.preimage measurable_fst) ?_ measurable_const
      exact measurable_list_cons
        (measurable_const.prodMk ((hmsg.comp measurable_fst).prodMk
          (((Measurable.of_discrete (f := fun n : ℕ => n / (p.fecK : ℕ) - 1)).comp
            (hb.comp measurable_fst)).prodMk
            ((Measurable.of_discrete (f := fun j : ℕ => (p.fecK : ℕ) + j)).comp measurable_snd))))
        measurable_const
    exact measurable_cond' hlost measurable_const (measurable_list_cons hsys hpar)
  have heq : (fun x => unifiedStepHanded cfg up h (st x) (now x) (frames x) (rep x))
      = fun x => ⟨{ st x with
            capRing := ring x, capCount := b x + 1, lastCapEst := nextCapEst x
            lastTarget := tgtLat x, capSlowRing := nextCapSlow x, cache := cache x
            held := addHeld p.cacheCap (st x).held ((frames x).map Prod.fst)
            capRef := if lost x then (st x).capRef else some (first x, capRead x, tgtLat x)
            capRefRx := if lost x then (st x).capRefRx else now x
            curRoundStats := stats1 x },
          [],
          cfg.remotes.flatMap fun dst =>
            let info := unifiedSyncFor cfg p (st x) dst
            if lost x then []
            else
              let sys := (dst, Msg.audio (b x) (first x) (capRead x) (tgtLat x) true info,
                b x / (p.fecK : ℕ), b x % (p.fecK : ℕ))
              let effPar := min p.fecParities ((st x).fecPar dst)
              let parities :=
                match pacedParityIdx (p.fecK : ℕ) effPar (b x) with
                | some j =>
                    let prevG := b x / (p.fecK : ℕ) - 1
                    if groupCached ((st x).cache.map Prod.fst) (prevG * (p.fecK : ℕ) + (p.fecK : ℕ))
                        (p.fecK : ℕ) = true then
                      [(dst, Msg.audio (b x) (first x) (capRead x) (tgtLat x) true info,
                        prevG, (p.fecK : ℕ) + j)]
                    else []
                | none => []
              sys :: parities,
          []⟩ := by
    funext x; unfold unifiedStepHanded
    dsimp only [p, b, first, tgtLat, safeReported, ring, filt, nextCapEst, nextCapSlow,
      lost, cache, stats1, capRead, rawCapRead]
    cases (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors up.base.devWin
      up.capSlowStride (gateTol physRateBound up.base.devWin cfg.blockDur) cfg.blockDur
      (pushBounded (2 * up.base.devWin) ((st x).capCount, now x,
        devSafeReport up.knobs.cbJitterTol
          (devBiasTol up.knobs.biasTolFloor cfg.blockDur (-cfg.blockDur)) (-cfg.blockDur)
          (now x) (rep x)
          - (((((frames x).head?.map Prod.fst).getD ((st x).capCount * cfg.capBlock) : ℕ) : ℝ)
            - (((st x).capCount * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
        (st x).capRing) (st x).capSlowRing).1.or (st x).lastCapEst <;> rfl
  rw [heq]
  refine uout_mk ?_ measurable_const haudio measurable_const
  refine us_with (h2 := ?_) (h3a := ?_) (h3b := ?_) (h4b := ?_) (h6 := ?_) <;> dsimp only
  · exact hring.prodMk ((hb.add measurable_const).prodMk (hnextCap.prodMk (htgt.prodMk
      ((us_outRing.comp hst).prodMk ((us_outCount.comp hst).prodMk (us_lastSpkEst.comp hst))))))
  · exact hcache.prodMk (hheld.prodMk (us_lastRetx.comp hst))
  · exact (measurable_cond' hlost (us_capRef.comp hst)
        (measurable_some.comp (hfirst.prodMk (hcapRead.prodMk htgt)))).prodMk
      ((measurable_cond' hlost (us_capRefRx.comp hst) hnow).prodMk
        ((us_pongFence.comp hst).prodMk
          ((us_rxMax.comp hst).prodMk ((us_rxSeen.comp hst).prodMk (us_missing.comp hst)))))
  · exact hstats1.prodMk (us_roundHist.comp hst)
  · exact hnextSlow.prodMk ((us_outSlowRing.comp hst).prodMk
      ((us_fecPar.comp hst).prodMk (us_dstNacks.comp hst)))

omit [Countable H] [DiscreteMeasurableSpace H] in
private theorem measurable_unifiedStepAsked_fixed (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (r0 : Fin R) {st : β → UnifiedState H R ℝ} {now : β → ℝ}
    {outputs : β → List ℕ} {rep : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now)
    (houts : Measurable outputs) (hrep : Measurable rep) :
    Measurable fun x =>
      unifiedStepAsked Nat.floor cfg up h (st x) (now x) r0 (outputs x) (rep x) := by
  let p := up.base
  let b : β → ℕ := fun x => (st x).outCount r0
  let first : β → ℕ := fun x => (outputs x).head?.getD 0
  let outD := cfg.outBlockDur r0
  let safeReported : β → ℝ := fun x =>
    devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r0)) (cfg.speakerLead r0)
      (now x) (rep x)
  let ring : β → List (ℕ × ℝ × ℝ) := fun x => pushBounded (2 * p.devWin)
    (b x, now x, safeReported x - ((first x : ℝ) - ((b x * cfg.outBlock r0 : ℕ) : ℝ)) / cfg.rate)
    ((st x).outRing r0)
  let outStride := devSlowStride Nat.floor up.knobs.slowStrideDur outD
  let filt : β → Option (DevEst ℝ) × List (ℕ × ℝ) := fun x =>
    deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin outStride
      (gateTol physRateBound p.devWin outD) outD (ring x) ((st x).outSlowRing r0)
  let nextSpkEst : β → Option (DevEst ℝ) := fun x => (filt x).1.or ((st x).lastSpkEst r0)
  let nextOutSlow : β → List (ℕ × ℝ) := fun x => (filt x).2
  let guard : β → ℝ → Bool := fun x y =>
    (decide (h = cfg.sender) || (st x).ready) && candPlayable Nat.floor p.lookahead (st x).held y
      && unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
          (st x).capRef y
      && decide (now x - (st x).capRefRx ≤ (p.maxLat + up.knobs.ageSlack) * physRateBound)
  let rawTarget : β → ℕ → ℝ := fun x j =>
    (st x).capRef.elim 0 fun cref =>
      let outRead := (nextSpkEst x).elim ((j : ℝ) / cfg.rate) fun e =>
        e.readAt cfg.rate outD j
      let lvl := max 0 (min (unifiedBaseTarget p cref.2.2 + (st x).excess r0) p.maxLat)
      (cref.1 : ℝ) + (outRead - unifiedOffsetFromSender cfg h (st x) outRead - cref.2.1 - lvl)
        * cfg.rate
  let target : β → ℕ → ℝ := fun x j =>
    unifiedClampBlockTarget cfg.rate p.speedBound p.maxLat up.knobs.ageSlack up.knobs.clampDur
      (st x).capRef ((st x).lastPlayed r0) (first x) (rawTarget x) j
  have hb : Measurable b := (measurable_pi_apply r0).comp (us_outCount.comp hst)
  have hfirst : Measurable first := measurable_option_getD measurable_const
    (measurable_list_head?' houts)
  have hsafe : Measurable safeReported :=
    measurable_devSafeReport up.knobs.cbJitterTol
      (devBiasTol up.knobs.biasTolFloor outD (cfg.speakerLead r0)) (cfg.speakerLead r0) hnow hrep
  have hring : Measurable ring := measurable_pushBounded' (2 * p.devWin)
    (hb.prodMk (hnow.prodMk (hsafe.sub (((measurable_natCast' hfirst).sub
      ((Measurable.of_discrete (f := fun n : ℕ => ((n * cfg.outBlock r0 : ℕ) : ℝ))).comp hb)).div
        measurable_const)))) ((measurable_pi_apply r0).comp (us_outRing.comp hst))
  have hfilt : Measurable filt :=
    measurable_deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors p.devWin
      outStride _ _ hring ((measurable_pi_apply r0).comp (us_outSlowRing.comp hst))
  have hnextSpk : Measurable nextSpkEst := measurable_option_or' hfilt.fst
    ((measurable_pi_apply r0).comp (us_lastSpkEst.comp hst))
  have hnextSlow : Measurable nextOutSlow := hfilt.snd
  have haged : Measurable fun q : β × ℝ =>
      unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
        (st q.1).capRef q.2 :=
    measurable_unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
      ((us_capRef.comp hst).comp measurable_fst) measurable_snd
  have hfresh : Measurable fun q : β × ℝ =>
      decide (now q.1 - (st q.1).capRefRx ≤ (p.maxLat + up.knobs.ageSlack) * physRateBound) :=
    measurable_decide' (measurableSet_le
      ((hnow.comp measurable_fst).sub ((us_capRefRx.comp hst).comp measurable_fst))
      measurable_const)
  have hguard : Measurable (Function.uncurry guard) :=
    (Measurable.of_discrete (f := fun t : Bool × Bool × Bool × Bool =>
      (decide (h = cfg.sender) || t.1) && t.2.1 && t.2.2.1 && t.2.2.2)).comp
      (((us_ready.comp hst).comp measurable_fst).prodMk
        ((measurable_candPlayable p.lookahead ((us_held.comp hst).comp measurable_fst)
          measurable_snd).prodMk (haged.prodMk hfresh)))
  have hrawTarget : Measurable (Function.uncurry rawTarget) := by
    refine measurable_option_elim measurable_const ?_ ((us_capRef.comp hst).comp measurable_fst)
    have houtRead : Measurable fun z : (β × ℕ) × (ℕ × ℝ × ℝ) =>
        (nextSpkEst z.1.1).elim ((z.1.2 : ℝ) / cfg.rate) fun e =>
          e.readAt cfg.rate (cfg.outBlockDur r0) z.1.2 :=
      measurable_option_elim
        ((measurable_natCast' (measurable_snd.comp measurable_fst)).div measurable_const)
        (measurable_devEst_readAt cfg.rate (cfg.outBlockDur r0) measurable_snd
          (measurable_snd.comp (measurable_fst.comp measurable_fst)))
        (hnextSpk.comp (measurable_fst.comp measurable_fst))
    have hoff := measurable_unifiedOffsetFromSender cfg h
      (hst.comp (measurable_fst.comp measurable_fst)) houtRead
    have hlvl : Measurable fun z : (β × ℕ) × (ℕ × ℝ × ℝ) =>
        max 0 (min (unifiedBaseTarget p z.2.2.2 + (st z.1.1).excess r0) p.maxLat) :=
      measurable_const.max
        (((measurable_unifiedBaseTarget p
            (measurable_snd.comp (measurable_snd.comp measurable_snd))).add
          ((measurable_pi_apply r0).comp (us_excess.comp
            (hst.comp (measurable_fst.comp measurable_fst))))).min measurable_const)
    exact (measurable_natCast' (measurable_fst.comp measurable_snd)).add
      ((((houtRead.sub hoff).sub (measurable_fst.comp (measurable_snd.comp measurable_snd))).sub
        hlvl).mul measurable_const)
  have htarget : Measurable (Function.uncurry target) := by
    have hraw0 : Measurable fun x : β => rawTarget x (first x) :=
      hrawTarget.comp (measurable_id.prodMk hfirst)
    let notTooOld : β → ℝ → Bool := fun x v =>
      match (st x).capRef with
      | none => false
      | some (ref, _, _) => decide ((ref : ℝ) ≤ v + (p.maxLat + up.knobs.ageSlack) * cfg.rate)
    have hnto : Measurable fun q : β × (ℕ × ℝ) => notTooOld q.1 (q.2.2 + 1 + p.speedBound) := by
      have heqN : (fun q : β × (ℕ × ℝ) => notTooOld q.1 (q.2.2 + 1 + p.speedBound))
          = fun q => ((st q.1).capRef).elim false fun cref =>
              decide ((cref.1 : ℝ)
                ≤ (q.2.2 + 1 + p.speedBound) + (p.maxLat + up.knobs.ageSlack) * cfg.rate) := by
        funext q; dsimp only [notTooOld]
        cases (st q.1).capRef with
        | none => rfl
        | some cref => rcases cref with ⟨a, b, c⟩; rfl
      rw [heqN]
      refine measurable_option_elim measurable_const ?_ ((us_capRef.comp hst).comp measurable_fst)
      exact measurable_decide' (measurableSet_le
        (measurable_natCast' (measurable_fst.comp measurable_snd))
        ((((measurable_snd.comp (measurable_snd.comp measurable_fst)).add measurable_const).add
          measurable_const).add measurable_const))
    have hanch : Measurable fun x : β =>
        match (st x).lastPlayed r0 with
        | none => max 0 (rawTarget x (first x))
        | some (kLast, xLast) =>
            if first x = kLast + 1 ∧ notTooOld x (xLast + 1 + p.speedBound) = true then xLast + 1
            else max (xLast + 1 + p.speedBound) (max 0 (rawTarget x (first x))) := by
      have heqA : (fun x : β =>
          match (st x).lastPlayed r0 with
          | none => max 0 (rawTarget x (first x))
          | some (kLast, xLast) =>
              if first x = kLast + 1 ∧ notTooOld x (xLast + 1 + p.speedBound) = true
              then xLast + 1
              else max (xLast + 1 + p.speedBound) (max 0 (rawTarget x (first x))))
          = fun x => ((st x).lastPlayed r0).elim (max 0 (rawTarget x (first x))) fun p0 =>
              if first x = p0.1 + 1 ∧ notTooOld x (p0.2 + 1 + p.speedBound) = true then p0.2 + 1
              else max (p0.2 + 1 + p.speedBound) (max 0 (rawTarget x (first x))) := by
        funext x; rcases (st x).lastPlayed r0 with _ | ⟨_, _⟩ <;> rfl
      rw [heqA]
      refine measurable_option_elim (measurable_const.max hraw0) ?_
        ((measurable_pi_apply r0).comp (us_lastPlayed.comp hst))
      exact Measurable.ite
        ((measurableSet_eq_fun (hfirst.comp measurable_fst)
          ((Measurable.of_discrete (f := fun n : ℕ => n + 1)).comp
            (measurable_fst.comp measurable_snd))).inter
          (measurableSet_eq_fun hnto (measurable_const (a := true))))
        ((measurable_snd.comp measurable_snd).add measurable_const)
        ((((measurable_snd.comp measurable_snd).add measurable_const).add measurable_const).max
          (measurable_const.max (hraw0.comp measurable_fst)))
    have hpred : Measurable fun q : β × ℕ =>
        (match (st q.1).lastPlayed r0 with
          | none => max 0 (rawTarget q.1 (first q.1))
          | some (kLast, xLast) =>
              if first q.1 = kLast + 1 ∧ notTooOld q.1 (xLast + 1 + p.speedBound) = true
              then xLast + 1
              else max (xLast + 1 + p.speedBound) (max 0 (rawTarget q.1 (first q.1))))
        + ((q.2 : ℝ) - (first q.1 : ℝ)) :=
      (hanch.comp measurable_fst).add
        ((measurable_natCast' measurable_snd).sub
          (measurable_natCast' (hfirst.comp measurable_fst)))
    have hclT : Measurable fun q : β × ℕ =>
        max ((match (st q.1).lastPlayed r0 with
            | none => max 0 (rawTarget q.1 (first q.1))
            | some (kLast, xLast) =>
                if first q.1 = kLast + 1 ∧ notTooOld q.1 (xLast + 1 + p.speedBound) = true
                then xLast + 1
                else max (xLast + 1 + p.speedBound) (max 0 (rawTarget q.1 (first q.1))))
          + ((q.2 : ℝ) - (first q.1 : ℝ)) - up.knobs.clampDur * cfg.rate)
          (min ((match (st q.1).lastPlayed r0 with
              | none => max 0 (rawTarget q.1 (first q.1))
              | some (kLast, xLast) =>
                  if first q.1 = kLast + 1 ∧ notTooOld q.1 (xLast + 1 + p.speedBound) = true
                  then xLast + 1
                  else max (xLast + 1 + p.speedBound) (max 0 (rawTarget q.1 (first q.1))))
            + ((q.2 : ℝ) - (first q.1 : ℝ)) + up.knobs.clampDur * cfg.rate)
            (rawTarget q.1 q.2)) :=
      (hpred.sub measurable_const).max ((hpred.add measurable_const).min hrawTarget)
    convert hclT using 1
    funext ⟨x, j⟩
    dsimp only [Function.uncurry, target, unifiedClampBlockTarget, notTooOld]
    rcases (st x).lastPlayed r0 with _ | ⟨kLast, xLast⟩
    · rfl
    · dsimp only
      obtain hcap | ⟨ref, a, b', hcap⟩ :
          (st x).capRef = none ∨ ∃ ref a b', (st x).capRef = some (ref, a, b') := by
        cases (st x).capRef with
        | none => exact Or.inl rfl
        | some v => exact Or.inr ⟨v.1, v.2.1, v.2.2, rfl⟩
      · simp [hcap]
      · by_cases h1 : first x = kLast + 1 <;>
          by_cases h2 : (ref : ℝ)
            ≤ xLast + 1 + p.speedBound + (p.maxLat + up.knobs.ageSlack) * cfg.rate <;>
          simp [hcap, h1, h2]
  have hpb : Measurable fun x =>
      playBlock p (guard x) (target x) ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x) :=
    measurable_playBlock p hguard htarget ((measurable_pi_apply r0).comp (us_lastPlayed.comp hst))
      ((measurable_pi_apply r0).comp (us_lqr.comp hst)) houts
  have htop : Measurable fun x =>
      playTop p (guard x)
        (unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
          (st x).capRef)
        (target x) ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x) ((st x).needTop r0) :=
    measurable_playTop p hguard haged htarget
      ((measurable_pi_apply r0).comp (us_lastPlayed.comp hst))
      ((measurable_pi_apply r0).comp (us_lqr.comp hst)) houts
      ((measurable_pi_apply r0).comp (us_needTop.comp hst))
  have heq : (fun x => unifiedStepAsked Nat.floor cfg up h (st x) (now x) r0 (outputs x) (rep x))
      = fun x =>
          let pb := playBlock p (guard x) (target x) ((st x).lastPlayed r0) ((st x).lqr r0)
            (outputs x)
          ⟨{ st x with
              outRing := Function.update (st x).outRing r0 (ring x)
              outCount := Function.update (st x).outCount r0 (b x + 1)
              lastSpkEst := Function.update (st x).lastSpkEst r0 (nextSpkEst x)
              outSlowRing := Function.update (st x).outSlowRing r0 (nextOutSlow x)
              lastPlayed := Function.update (st x).lastPlayed r0 pb.1
              lqr := Function.update (st x).lqr r0 pb.2.1
              needTop := Function.update (st x).needTop r0
                (playTop p (guard x)
                  (unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
                    (st x).capRef)
                  (target x) ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x)
                  ((st x).needTop r0)) },
            [], [], pb.2.2⟩ := by
    funext x; unfold unifiedStepAsked
    have hfn : ∀ (f g : ℕ → ℝ), f = g →
        (let pb := playBlock p (guard x) f ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x)
         (⟨{ st x with
              outRing := Function.update (st x).outRing r0 (ring x)
              outCount := Function.update (st x).outCount r0 (b x + 1)
              lastSpkEst := Function.update (st x).lastSpkEst r0 (nextSpkEst x)
              outSlowRing := Function.update (st x).outSlowRing r0 (nextOutSlow x)
              lastPlayed := Function.update (st x).lastPlayed r0 pb.1
              lqr := Function.update (st x).lqr r0 pb.2.1
              needTop := Function.update (st x).needTop r0
                (playTop p (guard x)
                  (unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
                    (st x).capRef) f
                  ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x) ((st x).needTop r0)) },
            [], [], pb.2.2⟩ : UnifiedOutcome H R ℝ))
        = (let pb := playBlock p (guard x) g ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x)
           ⟨{ st x with
              outRing := Function.update (st x).outRing r0 (ring x)
              outCount := Function.update (st x).outCount r0 (b x + 1)
              lastSpkEst := Function.update (st x).lastSpkEst r0 (nextSpkEst x)
              outSlowRing := Function.update (st x).outSlowRing r0 (nextOutSlow x)
              lastPlayed := Function.update (st x).lastPlayed r0 pb.1
              lqr := Function.update (st x).lqr r0 pb.2.1
              needTop := Function.update (st x).needTop r0
                (playTop p (guard x)
                  (unifiedAgeBounded cfg.rate cfg.capBlock p.lookahead p.maxLat up.knobs.ageSlack
                    (st x).capRef) g
                  ((st x).lastPlayed r0) ((st x).lqr r0) (outputs x) ((st x).needTop r0)) },
            [], [], pb.2.2⟩) := by
      rintro f g rfl; rfl
    apply hfn
    funext j; dsimp only [target, rawTarget, unifiedClampBlockTarget, p, b, first, outD,
      safeReported, ring, outStride, filt, nextSpkEst]
    cases (st x).capRef with
    | none => rfl
    | some cref =>
      rcases cref with ⟨ref, refRead, tgtLat⟩
      cases (deviceFilterWithSlow up.knobs.devSlowCap up.knobs.slowMinAnchors up.base.devWin
        (devSlowStride Nat.floor up.knobs.slowStrideDur (cfg.outBlockDur r0))
        (gateTol physRateBound up.base.devWin (cfg.outBlockDur r0))
        (cfg.outBlockDur r0) (pushBounded (2 * up.base.devWin) ((st x).outCount r0, now x,
          devSafeReport up.knobs.cbJitterTol
            (devBiasTol up.knobs.biasTolFloor (cfg.outBlockDur r0) (cfg.speakerLead r0))
            (cfg.speakerLead r0) (now x) (rep x) - (((outputs x).head?.getD 0 : ℝ)
            - (((st x).outCount r0 * cfg.outBlock r0 : ℕ) : ℝ)) / cfg.rate)
          ((st x).outRing r0)) ((st x).outSlowRing r0)).1.or ((st x).lastSpkEst r0) <;> rfl
  rw [heq]
  refine uout_mk ?_ measurable_const measurable_const hpb.snd.snd
  refine us_with (h2 := ?_) (h5 := ?_) (h6 := ?_) <;> dsimp only
  · exact (us_capRing.comp hst).prodMk ((us_capCount.comp hst).prodMk
      ((us_lastCapEst.comp hst).prodMk ((us_lastTarget.comp hst).prodMk
        ((measurable_function_update (us_outRing.comp hst) measurable_const hring).prodMk
          ((measurable_function_update (us_outCount.comp hst) measurable_const
              (hb.add measurable_const)).prodMk
            (measurable_function_update (us_lastSpkEst.comp hst) measurable_const hnextSpk))))))
  · exact (us_excess.comp hst).prodMk
      ((measurable_function_update (us_lastPlayed.comp hst) measurable_const hpb.fst).prodMk
        ((measurable_function_update (us_lqr.comp hst) measurable_const hpb.snd.fst).prodMk
          ((measurable_function_update (us_needTop.comp hst) measurable_const htop).prodMk
            (us_pend.comp hst))))
  · exact (us_capSlowRing.comp hst).prodMk
      ((measurable_function_update (us_outSlowRing.comp hst) measurable_const hnextSlow).prodMk
        ((us_fecPar.comp hst).prodMk (us_dstNacks.comp hst)))

omit [Countable H] [DiscreteMeasurableSpace H] in
/-- Borel measurability of `unifiedStepAsked`. -/
theorem measurable_unifiedStepAsked (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    {st : β → UnifiedState H R ℝ} {now : β → ℝ} {r : β → Fin R}
    {outputs : β → List ℕ} {rep : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now) (hr : Measurable r)
    (houts : Measurable outputs) (hrep : Measurable rep) :
    Measurable fun x =>
      unifiedStepAsked Nat.floor cfg up h (st x) (now x) (r x) (outputs x) (rep x) :=
  (measurable_from_prod_countable_left
    (f := fun q : β × Fin R =>
      unifiedStepAsked Nat.floor cfg up h (st q.1) (now q.1) q.2 (outputs q.1) (rep q.1))
    fun r0 => measurable_unifiedStepAsked_fixed cfg up h r0 hst hnow houts hrep).comp
      (measurable_id.prodMk hr)

/-- Borel measurability of `unifiedReceivePong`. -/
theorem measurable_unifiedReceivePong (cfg : UnifiedConfig H R ℝ) (knobs : UnifiedKnobs ℝ)
    (p : ProtocolParams ℝ) (h : H) {origin : β → H} {st : β → UnifiedState H R ℝ}
    {now : β → ℝ} {obs : β → EdgeObs ℝ}
    (horig : Measurable origin) (hst : Measurable st) (hnow : Measurable now)
    (hobs : Measurable obs) :
    Measurable fun x => unifiedReceivePong cfg knobs p h (origin x) (st x) (now x) (obs x) := by
  refine (measurable_from_prod_countable_left
    (f := fun q : β × H => unifiedReceivePong cfg knobs p h q.2 (st q.1) (now q.1) (obs q.1))
    fun orig0 => ?_).comp (measurable_id.prodMk horig)
  unfold unifiedReceivePong
  let kept : β → List (EdgeObs ℝ) := fun x =>
    ((st x).probes orig0 ++ [obs x]).filter fun y => decide (now x - p.adaptTime ≤ y.sendTime)
  have hkept : Measurable kept :=
    measurable_list_filter'
      (measurable_decide' (measurableSet_le ((hnow.comp measurable_fst).sub measurable_const)
        (eo_send'.comp measurable_snd)))
      (measurable_list_append ((measurable_pi_apply orig0).comp (us_probes.comp hst))
        (measurable_list_cons hobs measurable_const))
  let st1 : β → UnifiedState H R ℝ := fun x =>
    { st x with
      probes := Function.update (st x).probes orig0
        ((kept x).drop ((kept x).length - p.probeCap)) }
  have hst1 : Measurable st1 := by
    dsimp only [st1]
    refine us_with (h1a := ?_); dsimp only
    exact (us_log.comp hst).prodMk ((us_ticking.comp hst).prodMk
      ((measurable_function_update (us_probes.comp hst) measurable_const
        (measurable_list_drop' hkept ((measurable_list_length hkept).sub measurable_const))).prodMk
        (us_edges.comp hst)))
  by_cases hh : h = cfg.sender
  · have hwas : Measurable fun x =>
        (edgeLookup (freshEdges p.adaptTime (st x).blueRef (st x).edges) cfg.sender orig0).isSome :=
      measurable_option_isSome (measurable_edgeLookup
        (measurable_freshEdges p.adaptTime (us_blueRef.comp hst) (us_edges.comp hst))
        cfg.sender orig0)
    have hpe : Measurable fun x =>
        unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac p (now x)
          ((st1 x).probes orig0) :=
      measurable_unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac p hnow
        ((measurable_pi_apply orig0).comp (us_probes.comp hst1))
    have heq : (fun x => unifiedReceivePong cfg knobs p h orig0 (st x) (now x) (obs x))
        = fun x => (unifiedPeerEdge knobs.slopeGridHalf knobs.knotEnds knobs.slopePenFrac
              p (now x) ((st1 x).probes orig0)).elim (st1 x, []) fun e =>
            let edges := setEdge (st1 x).edges cfg.sender orig0 e
            let st2 :=
              { st1 x with
                edges := edges, blue := blindBlueSolve cfg p edges (now x), blueRef := now x }
            let syncNow : List (H × Msg H R ℝ) :=
              if !(edgeLookup (freshEdges p.adaptTime (st x).blueRef (st x).edges)
                  cfg.sender orig0).isSome
              then [(orig0, (Msg.sync (unifiedSyncFor cfg p st2 orig0) : Msg H R ℝ))] else []
            (st2, syncNow) := by
      funext x; unfold unifiedReceivePong
      simp only [hh, ↓reduceIte]
      split
      · rename_i e he; rw [he]; rfl
      · rename_i he; rw [he]; rfl
    change Measurable fun x => unifiedReceivePong cfg knobs p h orig0 (st x) (now x) (obs x)
    rw [heq]
    refine measurable_option_elim (hst1.prodMk measurable_const) ?_ hpe
    have hedges : Measurable fun q : β × EdgeEst ℝ =>
        setEdge (st1 q.1).edges cfg.sender orig0 q.2 :=
      measurable_setEdge ((us_edges.comp hst1).comp measurable_fst) measurable_const
        measurable_const measurable_snd
    have hst2 : Measurable fun q : β × EdgeEst ℝ =>
        ({ st1 q.1 with
            edges := setEdge (st1 q.1).edges cfg.sender orig0 q.2
            blue := blindBlueSolve cfg p (setEdge (st1 q.1).edges cfg.sender orig0 q.2) (now q.1)
            blueRef := now q.1 } : UnifiedState H R ℝ) := by
      have hst1' : Measurable fun q : β × EdgeEst ℝ => st1 q.1 := hst1.comp measurable_fst
      refine us_with (h1a := ?_) (h1b := ?_) <;> dsimp only
      · exact (us_log.comp hst1').prodMk ((us_ticking.comp hst1').prodMk
          ((us_probes.comp hst1').prodMk hedges))
      · exact (measurable_blindBlueSolve cfg p hedges (hnow.comp measurable_fst)).prodMk
          ((hnow.comp measurable_fst).prodMk
            ((us_sync.comp hst1').prodMk (us_ready.comp hst1')))
    exact hst2.prodMk (measurable_cond'
      ((Measurable.of_discrete (f := Bool.not)).comp (hwas.comp measurable_fst))
      (measurable_list_cons (measurable_const.prodMk
        (msg_sync' (measurable_unifiedSyncFor cfg p hst2 orig0))) measurable_const)
      measurable_const)
  · simp only [hh, ↓reduceIte]
    have hcond : MeasurableSet {x : β |
        orig0 = cfg.sender
          ∧ now x - (obs x).sendTime ≤ (2 * p.maxLat + knobs.ageSlack) * physRateBound} :=
      (MeasurableSet.const (orig0 = cfg.sender)).inter
        (measurableSet_le (hnow.sub (eo_send'.comp hobs)) measurable_const)
    have hst2 : Measurable fun x =>
        if orig0 = cfg.sender
            ∧ now x - (obs x).sendTime ≤ (2 * p.maxLat + knobs.ageSlack) * physRateBound
        then { st1 x with pongFence := some ((obs x).sendTime, (obs x).replySendTime, now x) }
        else st1 x := by
      refine Measurable.ite hcond ?_ hst1
      refine us_with (h3b := ?_); dsimp only
      exact (us_capRef.comp hst1).prodMk ((us_capRefRx.comp hst1).prodMk
        ((measurable_some.comp ((eo_send'.comp hobs).prodMk
          ((eo_replySend'.comp hobs).prodMk hnow))).prodMk
          ((us_rxMax.comp hst1).prodMk ((us_rxSeen.comp hst1).prodMk (us_missing.comp hst1)))))
    exact hst2.prodMk measurable_const

omit [Countable H] [DiscreteMeasurableSpace H] in
/-- Borel measurability of `unifiedReceiveAudio`. -/
theorem measurable_unifiedReceiveAudio (cfg : UnifiedConfig H R ℝ) (knobs : UnifiedKnobs ℝ)
    (p : ProtocolParams ℝ) (h : H)
    {st : β → UnifiedState H R ℝ} {now : β → ℝ} {seq first : β → ℕ}
    {capRead tgtLat : β → ℝ} {brought : β → List ℕ}
    (hst : Measurable st) (hnow : Measurable now) (hseq : Measurable seq)
    (hfirst : Measurable first) (hcap : Measurable capRead) (htgt : Measurable tgtLat)
    (hbrought : Measurable brought) :
    Measurable fun x =>
      unifiedReceiveAudio cfg knobs p h (st x) (now x) (seq x) (first x) (capRead x) (tgtLat x)
        (brought x) := by
  unfold unifiedReceiveAudio
  have hdisc : Measurable fun x =>
      let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
      let start := ((st x).rxMax.map (· + 1)).getD 0
      let maxBrought := broughtBlocks.foldl max (seq x)
      let top := max maxBrought ((st x).rxMax.getD maxBrought)
      let newlyArrived := broughtBlocks.filter fun s =>
        decide (s ∉ (st x).rxSeen ∧ (start ≤ s ∨ s ∈ (st x).missing))
      let seen := ((st x).rxSeen ++ broughtBlocks).dedup
      let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
      let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
      let effGrace := p.cacheCap - 1
      let expired := open1.filter fun s => decide (s + effGrace ≤ top)
      (top, newlyArrived, expired,
        seen.filter fun s => decide (top < s + p.cacheCap),
        open1.filter fun s => decide (top < s + effGrace)) :=
    (Measurable.of_discrete (f := fun q : List ℕ × Option ℕ × ℕ × List ℕ × List ℕ =>
      let broughtBlocks := (q.1.map fun n => n / cfg.capBlock).dedup
      let start := (q.2.1.map (· + 1)).getD 0
      let maxBrought := broughtBlocks.foldl max q.2.2.1
      let top := max maxBrought (q.2.1.getD maxBrought)
      let newlyArrived := broughtBlocks.filter fun s =>
        decide (s ∉ q.2.2.2.1 ∧ (start ≤ s ∨ s ∈ q.2.2.2.2))
      let seen := (q.2.2.2.1 ++ broughtBlocks).dedup
      let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
      let open1 := sortNat ((q.2.2.2.2 ++ gap).filter fun s => decide (s ∉ seen))
      let effGrace := p.cacheCap - 1
      let expired := open1.filter fun s => decide (s + effGrace ≤ top)
      (top, newlyArrived, expired,
        seen.filter fun s => decide (top < s + p.cacheCap),
        open1.filter fun s => decide (top < s + effGrace)))).comp
      (hbrought.prodMk ((us_rxMax.comp hst).prodMk (hseq.prodMk
        ((us_rxSeen.comp hst).prodMk (us_missing.comp hst)))))
  have htop := hdisc.fst
  have hnew := hdisc.snd.fst
  have hexp := hdisc.snd.snd.fst
  have hrxSeen := hdisc.snd.snd.snd.fst
  have hmiss := hdisc.snd.snd.snd.snd
  have hsAfterArr : Measurable fun x =>
      (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
       let start := ((st x).rxMax.map (· + 1)).getD 0
       let newlyArrived := broughtBlocks.filter fun s =>
         decide (s ∉ (st x).rxSeen ∧ (start ≤ s ∨ s ∈ (st x).missing))
       newlyArrived).foldl (fun acc (s : ℕ) =>
        let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
        let netDelay := now x - unifiedOffsetFromSender cfg h (st x) (now x) - capReadS
        (cfg.speakersOn h).foldl (fun acc2 r =>
          let rawDNoPad := netDelay + cfg.speakerLead r + cfg.outBlockDur r
            + ((p.lookahead : ℕ) : ℝ) / cfg.rate
          let excD := unifiedPaddedExcess p.maxLat knobs.delayPad
            (unifiedBaseTarget p (tgtLat x)) rawDNoPad
            (unifiedNeededExcess cfg knobs.delayPad p (st x) r s)
          Function.update acc2 r (recordRecoveredUnified knobs.latGrid p.maxLat (acc2 r) excD))
            acc)
        (st x).curRoundStats := by
    refine measurable_list_foldl ?_ (us_curRoundStats.comp hst) hnew
    have hq1 : Measurable fun z : (β × (Fin R → SpeakerStats)) × ℕ => z.1.1 :=
      measurable_fst.comp measurable_fst
    have hcapS : Measurable fun z : (β × (Fin R → SpeakerStats)) × ℕ =>
        capRead z.1.1 - ((seq z.1.1 : ℝ) - (z.2 : ℝ)) * cfg.blockDur :=
      (hcap.comp hq1).sub (((measurable_natCast' (hseq.comp hq1)).sub
        (measurable_natCast' measurable_snd)).mul measurable_const)
    have hnet : Measurable fun z : (β × (Fin R → SpeakerStats)) × ℕ =>
        now z.1.1 - unifiedOffsetFromSender cfg h (st z.1.1) (now z.1.1)
          - (capRead z.1.1 - ((seq z.1.1 : ℝ) - (z.2 : ℝ)) * cfg.blockDur) :=
      ((hnow.comp hq1).sub (measurable_unifiedOffsetFromSender cfg h (hst.comp hq1)
        (hnow.comp hq1))).sub hcapS
    refine measurable_const_list_foldl' (cfg.speakersOn h) (fun r => ?_)
      (measurable_snd.comp measurable_fst)
    have hexc : Measurable fun w : ((β × (Fin R → SpeakerStats)) × ℕ) × (Fin R → SpeakerStats) =>
        unifiedPaddedExcess p.maxLat knobs.delayPad (unifiedBaseTarget p (tgtLat w.1.1.1))
          ((now w.1.1.1 - unifiedOffsetFromSender cfg h (st w.1.1.1) (now w.1.1.1)
            - (capRead w.1.1.1 - ((seq w.1.1.1 : ℝ) - (w.1.2 : ℝ)) * cfg.blockDur))
            + cfg.speakerLead r + cfg.outBlockDur r + ((p.lookahead : ℕ) : ℝ) / cfg.rate)
          (unifiedNeededExcess cfg knobs.delayPad p (st w.1.1.1) r w.1.2) :=
      measurable_unifiedPaddedExcess p.maxLat knobs.delayPad
        (measurable_unifiedBaseTarget p (htgt.comp (hq1.comp measurable_fst)))
        (((((hnet.comp measurable_fst).add measurable_const).add measurable_const).add
          measurable_const))
        (measurable_unifiedNeededExcess cfg knobs.delayPad p (hst.comp (hq1.comp measurable_fst)) r
          (measurable_snd.comp measurable_fst))
    exact measurable_function_update measurable_snd measurable_const
      (measurable_recordRecoveredUnified knobs.latGrid p.maxLat
        ((measurable_pi_apply r).comp measurable_snd) hexc)
  have hstats1 : Measurable fun x =>
      if (st x).ready then
        (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
         let start := ((st x).rxMax.map (· + 1)).getD 0
         let maxBrought := broughtBlocks.foldl max (seq x)
         let top := max maxBrought ((st x).rxMax.getD maxBrought)
         let seen := ((st x).rxSeen ++ broughtBlocks).dedup
         let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
         let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
         open1.filter fun s => decide (s + (p.cacheCap - 1) ≤ top)).foldl
          (fun acc _ => (cfg.speakersOn h).foldl (fun acc2 r =>
            Function.update acc2 r (acc2 r).recordUnrecovered) acc)
          ((let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
            let start := ((st x).rxMax.map (· + 1)).getD 0
            broughtBlocks.filter fun s =>
              decide (s ∉ (st x).rxSeen ∧ (start ≤ s ∨ s ∈ (st x).missing))).foldl
            (fun acc (s : ℕ) =>
              let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
              let netDelay := now x - unifiedOffsetFromSender cfg h (st x) (now x) - capReadS
              (cfg.speakersOn h).foldl (fun acc2 r =>
                let rawDNoPad := netDelay + cfg.speakerLead r + cfg.outBlockDur r
                  + ((p.lookahead : ℕ) : ℝ) / cfg.rate
                let excD := unifiedPaddedExcess p.maxLat knobs.delayPad
                  (unifiedBaseTarget p (tgtLat x)) rawDNoPad
                  (unifiedNeededExcess cfg knobs.delayPad p (st x) r s)
                Function.update acc2 r
                  (recordRecoveredUnified knobs.latGrid p.maxLat (acc2 r) excD)) acc)
            (st x).curRoundStats)
      else (st x).curRoundStats :=
    measurable_cond' (us_ready.comp hst)
      ((Measurable.of_discrete (f := fun q : List ℕ × (Fin R → SpeakerStats) =>
        q.1.foldl (fun (acc : Fin R → SpeakerStats) _ =>
          (cfg.speakersOn h).foldl (fun (acc2 : Fin R → SpeakerStats) r =>
            Function.update acc2 r (acc2 r).recordUnrecovered) acc) q.2)).comp
        (hexp.prodMk hsAfterArr))
      (us_curRoundStats.comp hst)
  let fenceCap : ℝ :=
    (2 * p.maxLat + 2 * cfg.capBufDur + 2 * p.tick + 2 * knobs.ageSlack) * physRateBound
  have hfenced : Measurable fun x =>
      match (st x).pongFence with
      | none => false
      | some (_, t3, t4) => decide (now x - t4 ≤ fenceCap ∧ t3 - capRead x ≤ fenceCap) := by
    have heq : (fun x =>
        match (st x).pongFence with
        | none => false
        | some (_, t3, t4) => decide (now x - t4 ≤ fenceCap ∧ t3 - capRead x ≤ fenceCap))
        = fun x => ((st x).pongFence).elim false fun q =>
            decide (now x - q.2.2 ≤ fenceCap ∧ q.2.1 - capRead x ≤ fenceCap) := by
      funext x; cases (st x).pongFence with
      | none => rfl
      | some q => rcases q with ⟨a, b, c⟩; rfl
    rw [heq]
    exact measurable_option_elim measurable_const
      (measurable_decide' ((measurableSet_le
        ((hnow.comp measurable_fst).sub (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_const).inter
        (measurableSet_le
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
            (hcap.comp measurable_fst))
          measurable_const)))
      (us_pongFence.comp hst)
  have hupd : Measurable fun x =>
      (st x).rxMax.all (· ≤ seq x) &&
        match (st x).pongFence with
        | none => false
        | some (_, t3, t4) => decide (now x - t4 ≤ fenceCap ∧ t3 - capRead x ≤ fenceCap) :=
    (Measurable.of_discrete (f := fun q : Bool × Bool => q.1 && q.2)).comp
      ((measurable_option_all'
        (measurable_decide' (measurableSet_le measurable_snd (hseq.comp measurable_fst)))
        (us_rxMax.comp hst)).prodMk hfenced)
  have hcapRef : Measurable fun x =>
      if ((st x).rxMax.all (· ≤ seq x) &&
          match (st x).pongFence with
          | none => false
          | some (_, t3, t4) => decide (now x - t4 ≤ fenceCap ∧ t3 - capRead x ≤ fenceCap))
      then some (first x, capRead x, tgtLat x) else (st x).capRef :=
    measurable_cond' hupd (measurable_some.comp (hfirst.prodMk (hcap.prodMk htgt)))
      (us_capRef.comp hst)
  have hcapRefRx : Measurable fun x =>
      if ((st x).rxMax.all (· ≤ seq x) &&
          match (st x).pongFence with
          | none => false
          | some (_, t3, t4) => decide (now x - t4 ≤ fenceCap ∧ t3 - capRead x ≤ fenceCap))
      then now x else (st x).capRefRx :=
    measurable_cond' hupd hnow (us_capRefRx.comp hst)
  have hnack : Measurable fun x =>
      if !(let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
           let start := ((st x).rxMax.map (· + 1)).getD 0
           let maxBrought := broughtBlocks.foldl max (seq x)
           let top := max maxBrought ((st x).rxMax.getD maxBrought)
           let seen := ((st x).rxSeen ++ broughtBlocks).dedup
           (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)).isEmpty
          ∧ !(let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
              let start := ((st x).rxMax.map (· + 1)).getD 0
              let maxBrought := broughtBlocks.foldl max (seq x)
              let top := max maxBrought ((st x).rxMax.getD maxBrought)
              let seen := ((st x).rxSeen ++ broughtBlocks).dedup
              let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
              let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
              open1.filter fun s => decide (top < s + (p.cacheCap - 1))).isEmpty then
        [(cfg.sender, (Msg.feedback (st x).epochId
          (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
           let start := ((st x).rxMax.map (· + 1)).getD 0
           let maxBrought := broughtBlocks.foldl max (seq x)
           let top := max maxBrought ((st x).rxMax.getD maxBrought)
           let seen := ((st x).rxSeen ++ broughtBlocks).dedup
           let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
           let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
           open1.filter fun s => decide (top < s + (p.cacheCap - 1)))
          ((cfg.speakersOn h).map fun r => (r,
            (if (st x).ready then
              (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
               let start := ((st x).rxMax.map (· + 1)).getD 0
               let maxBrought := broughtBlocks.foldl max (seq x)
               let top := max maxBrought ((st x).rxMax.getD maxBrought)
               let seen := ((st x).rxSeen ++ broughtBlocks).dedup
               let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
               let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
               open1.filter fun s => decide (s + (p.cacheCap - 1) ≤ top)).foldl
                (fun acc _ => (cfg.speakersOn h).foldl (fun acc2 r =>
                  Function.update acc2 r (acc2 r).recordUnrecovered) acc)
                ((let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
                  let start := ((st x).rxMax.map (· + 1)).getD 0
                  broughtBlocks.filter fun s =>
                    decide (s ∉ (st x).rxSeen ∧ (start ≤ s ∨ s ∈ (st x).missing))).foldl
                  (fun acc (s : ℕ) =>
                    let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
                    let netDelay := now x - unifiedOffsetFromSender cfg h (st x) (now x) - capReadS
                    (cfg.speakersOn h).foldl (fun acc2 r =>
                      let rawDNoPad := netDelay + cfg.speakerLead r + cfg.outBlockDur r
                        + ((p.lookahead : ℕ) : ℝ) / cfg.rate
                      let excD := unifiedPaddedExcess p.maxLat knobs.delayPad
                        (unifiedBaseTarget p (tgtLat x)) rawDNoPad
                        (unifiedNeededExcess cfg knobs.delayPad p (st x) r s)
                      Function.update acc2 r
                        (recordRecoveredUnified knobs.latGrid p.maxLat (acc2 r) excD)) acc)
                  (st x).curRoundStats)
            else (st x).curRoundStats) r)) : Msg H R ℝ))]
      else [] := by
    have hfbMsg : Measurable fun x =>
        (Msg.feedback (st x).epochId
          (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
           let start := ((st x).rxMax.map (· + 1)).getD 0
           let maxBrought := broughtBlocks.foldl max (seq x)
           let top := max maxBrought ((st x).rxMax.getD maxBrought)
           let seen := ((st x).rxSeen ++ broughtBlocks).dedup
           let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
           let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
           open1.filter fun s => decide (top < s + (p.cacheCap - 1)))
          ((cfg.speakersOn h).map fun r => (r,
            (if (st x).ready then
              (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
               let start := ((st x).rxMax.map (· + 1)).getD 0
               let maxBrought := broughtBlocks.foldl max (seq x)
               let top := max maxBrought ((st x).rxMax.getD maxBrought)
               let seen := ((st x).rxSeen ++ broughtBlocks).dedup
               let gap := (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)
               let open1 := sortNat (((st x).missing ++ gap).filter fun s => decide (s ∉ seen))
               open1.filter fun s => decide (s + (p.cacheCap - 1) ≤ top)).foldl
                (fun acc _ => (cfg.speakersOn h).foldl (fun acc2 r =>
                  Function.update acc2 r (acc2 r).recordUnrecovered) acc)
                ((let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
                  let start := ((st x).rxMax.map (· + 1)).getD 0
                  broughtBlocks.filter fun s =>
                    decide (s ∉ (st x).rxSeen ∧ (start ≤ s ∨ s ∈ (st x).missing))).foldl
                  (fun acc (s : ℕ) =>
                    let capReadS := capRead x - ((seq x : ℝ) - (s : ℝ)) * cfg.blockDur
                    let netDelay := now x - unifiedOffsetFromSender cfg h (st x) (now x) - capReadS
                    (cfg.speakersOn h).foldl (fun acc2 r =>
                      let rawDNoPad := netDelay + cfg.speakerLead r + cfg.outBlockDur r
                        + ((p.lookahead : ℕ) : ℝ) / cfg.rate
                      let excD := unifiedPaddedExcess p.maxLat knobs.delayPad
                        (unifiedBaseTarget p (tgtLat x)) rawDNoPad
                        (unifiedNeededExcess cfg knobs.delayPad p (st x) r s)
                      Function.update acc2 r
                        (recordRecoveredUnified knobs.latGrid p.maxLat (acc2 r) excD)) acc)
                  (st x).curRoundStats)
            else (st x).curRoundStats) r)) : Msg H R ℝ) :=
      msg_feedback' (us_epochId.comp hst) hmiss
        (measurable_const_list_map (cfg.speakersOn h) fun r =>
          measurable_const.prodMk ((measurable_pi_apply r).comp hstats1))
    refine Measurable.ite ?_
      (measurable_list_cons (measurable_const.prodMk hfbMsg) measurable_const) measurable_const
    have hgap : Measurable fun x =>
        (let broughtBlocks := ((brought x).map fun n => n / cfg.capBlock).dedup
         let start := ((st x).rxMax.map (· + 1)).getD 0
         let maxBrought := broughtBlocks.foldl max (seq x)
         let top := max maxBrought ((st x).rxMax.getD maxBrought)
         let seen := ((st x).rxSeen ++ broughtBlocks).dedup
         (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen)) :=
      (Measurable.of_discrete (f := fun q : List ℕ × Option ℕ × ℕ × List ℕ × List ℕ =>
        let broughtBlocks := (q.1.map fun n => n / cfg.capBlock).dedup
        let start := (q.2.1.map (· + 1)).getD 0
        let maxBrought := broughtBlocks.foldl max q.2.2.1
        let top := max maxBrought (q.2.1.getD maxBrought)
        let seen := (q.2.2.2.1 ++ broughtBlocks).dedup
        (List.range' start (top + 1 - start)).filter fun s => decide (s ∉ seen))).comp
        (hbrought.prodMk ((us_rxMax.comp hst).prodMk (hseq.prodMk
          ((us_rxSeen.comp hst).prodMk (us_missing.comp hst)))))
    exact (measurableSet_eq_fun
        ((Measurable.of_discrete (f := fun b : Bool => !b)).comp (measurable_list_isEmpty' hgap))
        (measurable_const (a := true))).inter
      (measurableSet_eq_fun
        ((Measurable.of_discrete (f := fun b : Bool => !b)).comp (measurable_list_isEmpty' hmiss))
        (measurable_const (a := true)))
  refine Measurable.prodMk ?_ hnack
  refine us_with (h3b := ?_) (h4b := ?_) <;> dsimp only
  · dsimp only [fenceCap] at hcapRef hcapRefRx
    convert hcapRef.prodMk (hcapRefRx.prodMk ((us_pongFence.comp hst).prodMk
      ((measurable_some.comp htop).prodMk (hrxSeen.prodMk hmiss)))) using 1
    funext x; dsimp only [Function.comp_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      · rcases (st x).pongFence with _ | ⟨_, _, _⟩ <;> rfl
  · exact hstats1.prodMk (us_roundHist.comp hst)

/-- Borel measurability of `unifiedReceiveFeedback`. -/
theorem measurable_unifiedReceiveFeedback (cfg : UnifiedConfig H R ℝ) (knobs : UnifiedKnobs ℝ)
    (p : ProtocolParams ℝ)
    {origin : β → H} {st : β → UnifiedState H R ℝ} {now : β → ℝ} {fbEpoch : β → ℕ}
    {missing : β → List ℕ} {stats : β → List (Fin R × SpeakerStats)}
    (horig : Measurable origin) (hst : Measurable st) (hnow : Measurable now)
    (hfb : Measurable fbEpoch) (hmiss : Measurable missing) (hstats : Measurable stats) :
    Measurable fun x =>
      unifiedReceiveFeedback cfg knobs p (origin x) (st x) (now x) (fbEpoch x) (missing x)
        (stats x) := by
  refine (measurable_from_prod_countable_left
    (f := fun q : β × H =>
      unifiedReceiveFeedback cfg knobs p q.2 (st q.1) (now q.1) (fbEpoch q.1) (missing q.1)
        (stats q.1))
    fun orig0 => ?_).comp (measurable_id.prodMk horig)
  unfold unifiedReceiveFeedback
  have hnextStats : Measurable fun x =>
      if fbEpoch x = (st x).epochId then
        (stats x).foldl (fun (acc : Fin R → SpeakerStats) y =>
          if (acc y.1).total ≤ y.2.total then Function.update acc y.1 y.2 else acc)
          (st x).curRoundStats
      else (st x).curRoundStats :=
    Measurable.ite (measurableSet_eq_fun hfb (us_epochId.comp hst))
      ((Measurable.of_discrete (f := fun q : List (Fin R × SpeakerStats) × (Fin R → SpeakerStats) =>
        q.1.foldl (fun (acc : Fin R → SpeakerStats) (y : Fin R × SpeakerStats) =>
          if (acc y.1).total ≤ y.2.total then Function.update acc y.1 y.2 else acc) q.2)).comp
        (hstats.prodMk (us_curRoundStats.comp hst)))
      (us_curRoundStats.comp hst)
  have hqAll : Measurable fun x => sortNat (missing x).dedup :=
    (Measurable.of_discrete (f := fun l : List ℕ => sortNat l.dedup)).comp hmiss
  have hnewNacks : Measurable fun x => (st x).dstNacks orig0 + (sortNat (missing x).dedup).length :=
    ((measurable_pi_apply orig0).comp (us_dstNacks.comp hst)).add (measurable_list_length hqAll)
  have hnextNacks : Measurable fun x =>
      if (sortNat (missing x).dedup).isEmpty then (st x).dstNacks
      else Function.update (st x).dstNacks orig0
        ((st x).dstNacks orig0 + (sortNat (missing x).dedup).length) :=
    measurable_cond' (measurable_list_isEmpty' hqAll) (us_dstNacks.comp hst)
      (measurable_function_update (us_dstNacks.comp hst) measurable_const hnewNacks)
  have hnextFec : Measurable fun x =>
      if (sortNat (missing x).dedup).isEmpty then (st x).fecPar
      else Function.update (st x).fecPar orig0
        (max ((st x).fecPar orig0)
          (min p.fecParities
            (if (knobs.fecHighNacks : ℕ)
                ≤ (st x).dstNacks orig0 + (sortNat (missing x).dedup).length
              then 2 else 1))) :=
    measurable_cond' (measurable_list_isEmpty' hqAll) (us_fecPar.comp hst)
      (measurable_function_update (us_fecPar.comp hst) measurable_const
        (((measurable_pi_apply orig0).comp (us_fecPar.comp hst)).max
          ((Measurable.of_discrete
            (f := fun n : ℕ => min p.fecParities (if (knobs.fecHighNacks : ℕ) ≤ n then 2 else 1)))
            |>.comp hnewNacks)))
  let st1' : β → UnifiedState H R ℝ := fun x =>
    let qAll := sortNat (missing x).dedup
    let newNacks := (st x).dstNacks orig0 + qAll.length
    { st x with
      curRoundStats :=
        if fbEpoch x = (st x).epochId then
          (stats x).foldl (fun (acc : Fin R → SpeakerStats) y =>
            if (acc y.1).total ≤ y.2.total then Function.update acc y.1 y.2 else acc)
            (st x).curRoundStats
        else (st x).curRoundStats
      dstNacks := if qAll.isEmpty then (st x).dstNacks
        else Function.update (st x).dstNacks orig0 newNacks
      fecPar := if qAll.isEmpty then (st x).fecPar
        else Function.update (st x).fecPar orig0
          (max ((st x).fecPar orig0)
            (min p.fecParities (if (knobs.fecHighNacks : ℕ) ≤ newNacks then 2 else 1))) }
  have hst1 : Measurable st1' := by
    dsimp only [st1']
    refine us_with (h4b := ?_) (h6 := ?_) <;> dsimp only
    · exact hnextStats.prodMk (us_roundHist.comp hst)
    · exact (us_capSlowRing.comp hst).prodMk ((us_outSlowRing.comp hst).prodMk
        (hnextFec.prodMk hnextNacks))
  have hinfo : Measurable fun x => unifiedSyncFor cfg p (st1' x) orig0 :=
    measurable_unifiedSyncFor cfg p hst1 orig0
  have hpaced : Measurable fun x =>
      ((st x).log .audioRetx orig0).all fun y => decide (knobs.retxPace ≤ now x - y.1) :=
    measurable_list_all'
      (measurable_decide' (measurableSet_le measurable_const
        ((hnow.comp measurable_fst).sub (measurable_fst.comp measurable_snd))))
      ((measurable_pi_apply orig0).comp ((measurable_pi_apply Lane.audioRetx).comp
        (us_log.comp hst)))
  have hfold : Measurable fun x =>
      (sortNat (missing x).dedup).foldl
        (fun (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) (s : ℕ) =>
          if acc.1.length < p.arqBatchCap ∧ !onRetxCooldown p.retxCooldown acc.2 (now x) s then
            match (st x).cache.find? fun e => decide (e.1 = s ∧ now x - e.2.2.1 ≤ p.maxLat) with
            | some e =>
                (acc.1 ++ [(orig0, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
                    (unifiedSyncFor cfg p (st1' x) orig0), e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
                  recordRetx p.cacheCap acc.2 s (now x))
            | none => acc
          else acc)
        ([], (st x).lastRetx orig0) := by
    refine measurable_list_foldl ?_
      (measurable_const.prodMk ((measurable_pi_apply orig0).comp (us_lastRetx.comp hst))) hqAll
    let qx : ((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ) → β := fun z => z.1.1
    have hqx : Measurable qx := measurable_fst.comp measurable_fst
    have hacc1 : Measurable fun z : (β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ =>
        z.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hacc2 : Measurable fun z : (β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ =>
        z.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hcool : Measurable fun z : (β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ =>
        onRetxCooldown p.retxCooldown z.1.2.2 (now z.1.1) z.2 := by
      unfold onRetxCooldown
      refine measurable_list_any' (measurable_decide'
        ((measurableSet_eq_fun (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_fst)).inter
          (measurableSet_le ((hnow.comp (hqx.comp measurable_fst)).sub
            (measurable_snd.comp measurable_snd)) measurable_const))) hacc2
    have hcond : MeasurableSet {z : (β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ |
        z.1.2.1.length < p.arqBatchCap ∧ !onRetxCooldown p.retxCooldown z.1.2.2 (now z.1.1) z.2} :=
      (measurableSet_lt (measurable_list_length hacc1) measurable_const).inter
        ((measurableSet_singleton true).preimage
          ((Measurable.of_discrete (f := Bool.not)).comp hcool))
    have hfind : Measurable fun z : (β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ =>
        (st z.1.1).cache.find? fun e => decide (e.1 = z.2 ∧ now z.1.1 - e.2.2.1 ≤ p.maxLat) :=
      measurable_list_find?'
        (measurable_decide' ((measurableSet_eq_fun (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_fst)).inter
          (measurableSet_le ((hnow.comp (hqx.comp measurable_fst)).sub
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
            measurable_const)))
        (us_cache.comp (hst.comp hqx))
    have hstep_eq : (fun z : (β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ =>
          if z.1.2.1.length < p.arqBatchCap
              ∧ !onRetxCooldown p.retxCooldown z.1.2.2 (now z.1.1) z.2 then
            match (st z.1.1).cache.find? fun e =>
                decide (e.1 = z.2 ∧ now z.1.1 - e.2.2.1 ≤ p.maxLat) with
            | some e =>
                (z.1.2.1 ++ [(orig0, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
                    (unifiedSyncFor cfg p (st1' z.1.1) orig0),
                    e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
                  recordRetx p.cacheCap z.1.2.2 z.2 (now z.1.1))
            | none => z.1.2
          else z.1.2)
        = fun z =>
            if z.1.2.1.length < p.arqBatchCap
                ∧ !onRetxCooldown p.retxCooldown z.1.2.2 (now z.1.1) z.2 then
              ((st z.1.1).cache.find? fun e =>
                  decide (e.1 = z.2 ∧ now z.1.1 - e.2.2.1 ≤ p.maxLat)).elim z.1.2 fun e =>
                (z.1.2.1 ++ [(orig0, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
                    (unifiedSyncFor cfg p (st1' z.1.1) orig0),
                    e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
                  recordRetx p.cacheCap z.1.2.2 z.2 (now z.1.1))
            else z.1.2 := by
      funext z; split_ifs <;> try rfl
      cases (st z.1.1).cache.find? _ <;> rfl
    rw [hstep_eq]
    refine Measurable.ite hcond ?_ (measurable_snd.comp measurable_fst)
    refine measurable_option_elim (measurable_snd.comp measurable_fst) ?_ hfind
    have he1 : Measurable fun w : (((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ)
        × (ℕ × ℕ × ℝ × ℝ)) => w.2.1 := measurable_fst.comp measurable_snd
    have he21 : Measurable fun w : (((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ)
        × (ℕ × ℕ × ℝ × ℝ)) => w.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have he221 : Measurable fun w : (((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ)
        × (ℕ × ℕ × ℝ × ℝ)) => w.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have he222 : Measurable fun w : (((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ)
        × (ℕ × ℕ × ℝ × ℝ)) => w.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hmsg := msg_audio' (H := H) he1 he21 he221 he222 (measurable_const (a := false))
      (hinfo.comp (hqx.comp measurable_fst))
    have hitem : Measurable fun w : (((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ)
        × (ℕ × ℕ × ℝ × ℝ)) =>
        (orig0, (Msg.audio w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 false
          (unifiedSyncFor cfg p (st1' w.1.1.1) orig0) : Msg H R ℝ),
          w.2.1 / (p.fecK : ℕ), w.2.1 % (p.fecK : ℕ)) :=
      measurable_const.prodMk (hmsg.prodMk
        (((Measurable.of_discrete (f := fun n : ℕ => n / (p.fecK : ℕ))).comp he1).prodMk
          ((Measurable.of_discrete (f := fun n : ℕ => n % (p.fecK : ℕ))).comp he1)))
    have hrec : Measurable fun w : (((β × (List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ))) × ℕ)
        × (ℕ × ℕ × ℝ × ℝ)) => recordRetx p.cacheCap w.1.1.2.2 w.1.2 (now w.1.1.1) := by
      unfold recordRetx
      exact measurable_pushBounded' p.cacheCap
        ((measurable_snd.comp measurable_fst).prodMk (hnow.comp (hqx.comp measurable_fst)))
        (measurable_list_filter'
          ((Measurable.of_discrete (f := Bool.not)).comp (measurable_decide'
            (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
              (measurable_snd.comp (measurable_fst.comp measurable_fst)))))
          (hacc2.comp measurable_fst))
    exact (measurable_list_append (hacc1.comp measurable_fst)
      (measurable_list_cons hitem measurable_const)).prodMk hrec
  let res : β → List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) := fun x =>
    if ((st x).log .audioRetx orig0).all fun y => decide (knobs.retxPace ≤ now x - y.1) then
      (sortNat (missing x).dedup).foldl
        (fun (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) (s : ℕ) =>
          if acc.1.length < p.arqBatchCap ∧ !onRetxCooldown p.retxCooldown acc.2 (now x) s then
            match (st x).cache.find? fun e => decide (e.1 = s ∧ now x - e.2.2.1 ≤ p.maxLat) with
            | some e =>
                (acc.1 ++ [(orig0, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false
                    (unifiedSyncFor cfg p (st1' x) orig0),
                    e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ))],
                  recordRetx p.cacheCap acc.2 s (now x))
            | none => acc
          else acc)
        ([], (st x).lastRetx orig0)
    else ([], (st x).lastRetx orig0)
  have hres : Measurable res :=
    measurable_cond' hpaced hfold
      (measurable_const.prodMk ((measurable_pi_apply orig0).comp (us_lastRetx.comp hst)))
  have heq : (fun x => unifiedReceiveFeedback cfg knobs p orig0 (st x) (now x) (fbEpoch x)
        (missing x) (stats x))
      = fun x => ({ st1' x with lastRetx := Function.update (st x).lastRetx orig0 (res x).2 },
          (res x).1) := by
    funext x; unfold unifiedReceiveFeedback
    have hpair : ∀ (r₁ r₂ : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)), r₁ = r₂ →
        (({ st1' x with lastRetx := Function.update (st x).lastRetx orig0 r₁.2 }, r₁.1)
          : UnifiedState H R ℝ × List (H × Msg H R ℝ × ℕ × ℕ))
        = ({ st1' x with lastRetx := Function.update (st x).lastRetx orig0 r₂.2 }, r₂.1) := by
      rintro r _ rfl; rfl
    apply hpair
    dsimp only [res]
    refine if_congr (by simp only [List.all_eq_true, decide_eq_true_eq]) ?_ rfl
    congr 1; funext acc s
    refine if_congr Iff.rfl ?_ rfl
    split
    · rename_i e he; rw [he]
    · rename_i he; rw [he]
  change Measurable fun x =>
    unifiedReceiveFeedback cfg knobs p orig0 (st x) (now x) (fbEpoch x) (missing x) (stats x)
  rw [heq]
  refine Measurable.prodMk ?_ hres.fst
  dsimp only [st1']
  refine us_with (h3a := ?_) (h4b := ?_) (h6 := ?_) <;> dsimp only
  · exact (us_cache.comp hst).prodMk ((us_held.comp hst).prodMk
      (measurable_function_update (us_lastRetx.comp hst) measurable_const hres.snd))
  · exact hnextStats.prodMk (us_roundHist.comp hst)
  · exact (us_capSlowRing.comp hst).prodMk ((us_outSlowRing.comp hst).prodMk
      (hnextFec.prodMk hnextNacks))

/-- Borel measurability of `unifiedStepReceived`. -/
theorem measurable_unifiedStepReceived (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    {st : β → UnifiedState H R ℝ} {now : β → ℝ} {origin : β → H}
    {contents : β → Msg H R ℝ} {brought : β → List ℕ} {stamp : β → ℝ}
    (hst : Measurable st) (hnow : Measurable now) (horig : Measurable origin)
    (hcont : Measurable contents) (hbrought : Measurable brought) (hstamp : Measurable stamp) :
    Measurable fun x =>
      unifiedStepReceived cfg up h (st x) (now x) (origin x) (contents x)
        (brought x) (stamp x) := by
  let p := up.base
  let st0 : β → UnifiedState H R ℝ := fun x =>
    { st x with held := addHeld p.cacheCap (st x).held (brought x) }
  have hst0 : Measurable st0 := by
    dsimp only [st0]
    refine us_with (h3a := ?_); dsimp only
    exact (us_cache.comp hst).prodMk
      (((Measurable.of_discrete (f := fun q : List (ℕ × ℕ) × List ℕ =>
        addHeld p.cacheCap q.1 q.2)).comp ((us_held.comp hst).prodMk hbrought)).prodMk
        (us_lastRetx.comp hst))
  have heq : (fun x => unifiedStepReceived cfg up h (st x) (now x) (origin x) (contents x)
        (brought x) (stamp x))
      = fun x => msgCase'
          (fun t1 => ⟨if ((st0 x).pend (origin x)).all fun y => decide (y.1 < t1)
            then { st0 x with pend := Function.update (st0 x).pend (origin x) (some (t1, stamp x)) }
            else st0 x, [], [], []⟩)
          (fun t =>
            let res := unifiedReceivePong cfg up.knobs p h (origin x) (st0 x) (now x)
              (⟨t.1, t.2.1, t.2.2, stamp x⟩ : EdgeObs ℝ)
            ⟨res.1, res.2, [], []⟩)
          (fun pe =>
            let ref := min (now x) (pe.2.refTime
              - ((edgeLookup (st0 x).edges cfg.sender (origin x)).map fun eo =>
                  eo.offsetAt (now x)).getD 0)
            if h = cfg.sender ∧ origin x ≠ pe.1 ∧ pe.1 ≠ cfg.sender ∧ 0 < pe.2.minRtt
                ∧ (edgeLookup (st0 x).edges cfg.sender (origin x)).isSome
                ∧ ((edgeLookup (st0 x).edges (origin x) pe.1).all fun old =>
                    decide (old.refTime ≤ ref)) then
              let edges := setEdge (st0 x).edges (origin x) pe.1
                ⟨pe.2.off, pe.2.slope, ref, pe.2.minRtt⟩
              ⟨{ st0 x with edges, blue := blindBlueSolve cfg p edges (now x), blueRef := now x },
                [], [], []⟩
            else ⟨st0 x, [], [], []⟩)
          (fun info => ⟨if h = cfg.sender then st0 x
            else unifiedApplySync up.knobs.latGrid (st0 x) info, [], [], []⟩)
          (fun a => if h = cfg.sender ∨ origin x ≠ cfg.sender then ⟨st0 x, [], [], []⟩
            else
              let res := unifiedReceiveAudio cfg up.knobs p h
                (unifiedApplySync up.knobs.latGrid (st0 x) a.2.2.2.2.2) (now x)
                a.1 a.2.1 a.2.2.1 a.2.2.2.1 (brought x)
              ⟨res.1, res.2, [], []⟩)
          (fun fb => if h = cfg.sender then
              let res := unifiedReceiveFeedback cfg up.knobs p (origin x) (st0 x) (now x)
                fb.1 fb.2.1 fb.2.2
              ⟨res.1, [], res.2, []⟩
            else ⟨st0 x, [], [], []⟩)
          (contents x) := by
    funext x; unfold unifiedStepReceived; cases contents x <;> rfl
  rw [heq]
  refine measurable_msgCase' hcont ?_ ?_ ?_ ?_ ?_ ?_
  · have hpendO : Measurable fun q : β × ℝ => (st0 q.1).pend (origin q.1) :=
      measurable_pi_eval' (us_pend.comp (hst0.comp measurable_fst)) (horig.comp measurable_fst)
    have hcond : Measurable fun q : β × ℝ =>
        ((st0 q.1).pend (origin q.1)).all fun y => decide (y.1 < q.2) :=
      measurable_option_all'
        (measurable_decide' (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_fst))) hpendO
    refine uout_mk (measurable_cond' hcond ?_ (hst0.comp measurable_fst))
      measurable_const measurable_const measurable_const
    have hst0' : Measurable fun q : β × ℝ => st0 q.1 := hst0.comp measurable_fst
    refine us_with (h5 := ?_); dsimp only
    exact (us_excess.comp hst0').prodMk ((us_lastPlayed.comp hst0').prodMk
      ((us_lqr.comp hst0').prodMk ((us_needTop.comp hst0').prodMk
        (measurable_function_update (us_pend.comp hst0') (horig.comp measurable_fst)
          (measurable_some.comp (measurable_snd.prodMk (hstamp.comp measurable_fst)))))))
  · have hres := measurable_unifiedReceivePong cfg up.knobs p h (horig.comp measurable_fst)
      (hst0.comp measurable_fst) (hnow.comp measurable_fst)
      (eo_mk' (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)) (hstamp.comp measurable_fst))
    exact uout_mk hres.fst hres.snd measurable_const measurable_const
  · have hst0' : Measurable fun q : β × H × EdgeEst ℝ => st0 q.1 := hst0.comp measurable_fst
    have horig' : Measurable fun q : β × H × EdgeEst ℝ => origin q.1 := horig.comp measurable_fst
    have hpeer' : Measurable fun q : β × H × EdgeEst ℝ => q.2.1 :=
      measurable_fst.comp measurable_snd
    have he' : Measurable fun q : β × H × EdgeEst ℝ => q.2.2 :=
      measurable_snd.comp measurable_snd
    have hnow' : Measurable fun q : β × H × EdgeEst ℝ => now q.1 := hnow.comp measurable_fst
    have helSO : Measurable fun q : β × H × EdgeEst ℝ =>
        edgeLookup (st0 q.1).edges cfg.sender (origin q.1) :=
      (measurable_from_prod_countable_left
        (f := fun z : (β × H × EdgeEst ℝ) × H => edgeLookup (st0 z.1.1).edges cfg.sender z.2)
        fun orig0 => measurable_edgeLookup (us_edges.comp hst0') cfg.sender orig0).comp
        (measurable_id.prodMk horig')
    have helOP : Measurable fun q : β × H × EdgeEst ℝ =>
        edgeLookup (st0 q.1).edges (origin q.1) q.2.1 :=
      (measurable_from_prod_countable_left
        (f := fun z : (β × H × EdgeEst ℝ) × (H × H) => edgeLookup (st0 z.1.1).edges z.2.1 z.2.2)
        fun uv => measurable_edgeLookup (us_edges.comp hst0') uv.1 uv.2).comp
        (measurable_id.prodMk (horig'.prodMk hpeer'))
    have href : Measurable fun q : β × H × EdgeEst ℝ =>
        min (now q.1) (q.2.2.refTime
          - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map fun eo =>
              eo.offsetAt (now q.1)).getD 0) :=
      hnow'.min ((ee_ref'.comp he').sub (measurable_option_getD measurable_const
        (measurable_option_map
          (ee_offsetAt'.comp (measurable_snd.prodMk (hnow'.comp measurable_fst))) helSO)))
    have hcond : MeasurableSet {q : β × H × EdgeEst ℝ |
        h = cfg.sender ∧ origin q.1 ≠ q.2.1 ∧ q.2.1 ≠ cfg.sender ∧ 0 < q.2.2.minRtt
          ∧ (edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).isSome
          ∧ ((edgeLookup (st0 q.1).edges (origin q.1) q.2.1).all fun old =>
              decide (old.refTime ≤ min (now q.1) (q.2.2.refTime
                - ((edgeLookup (st0 q.1).edges cfg.sender (origin q.1)).map fun eo =>
                    eo.offsetAt (now q.1)).getD 0)))} :=
      (MeasurableSet.const (h = cfg.sender)).inter
        ((measurableSet_eq_fun horig' hpeer').compl.inter
          ((measurableSet_eq_fun hpeer' measurable_const).compl.inter
            ((measurableSet_lt measurable_const (ee_rtt'.comp he')).inter
              (((measurableSet_singleton true).preimage (measurable_option_isSome helSO)).inter
                ((measurableSet_singleton true).preimage
                  (measurable_option_all'
                    (measurable_decide' (measurableSet_le (ee_ref'.comp measurable_snd)
                      (href.comp measurable_fst))) helOP))))))
    refine Measurable.ite hcond ?_
      (uout_mk hst0' measurable_const measurable_const measurable_const)
    have hedges := measurable_setEdge (us_edges.comp hst0') horig' hpeer'
      (ee_mk' (ee_off'.comp he') (ee_slope'.comp he') href (ee_rtt'.comp he'))
    refine uout_mk ?_ measurable_const measurable_const measurable_const
    refine us_with (h1a := ?_) (h1b := ?_) <;> dsimp only
    · exact (us_log.comp hst0').prodMk ((us_ticking.comp hst0').prodMk
        ((us_probes.comp hst0').prodMk hedges))
    · exact (measurable_blindBlueSolve cfg p hedges hnow').prodMk
        (hnow'.prodMk ((us_sync.comp hst0').prodMk (us_ready.comp hst0')))
  · by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]
      exact uout_mk (hst0.comp measurable_fst) measurable_const measurable_const measurable_const
    · simp only [hh, ↓reduceIte]
      exact uout_mk
        (measurable_unifiedApplySync up.knobs.latGrid (hst0.comp measurable_fst) measurable_snd)
        measurable_const measurable_const measurable_const
  · refine Measurable.ite
      ((MeasurableSet.const (h = cfg.sender)).union
        (measurableSet_eq_fun (horig.comp measurable_fst) measurable_const).compl)
      (uout_mk (hst0.comp measurable_fst) measurable_const measurable_const measurable_const) ?_
    have hres : Measurable fun q : β × ℕ × ℕ × ℝ × ℝ × Bool × SyncInfo R ℝ =>
        unifiedReceiveAudio cfg up.knobs p h
          (unifiedApplySync up.knobs.latGrid (st0 q.1) q.2.2.2.2.2.2) (now q.1)
          q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 (brought q.1) :=
      measurable_unifiedReceiveAudio cfg up.knobs p h
        (measurable_unifiedApplySync up.knobs.latGrid (hst0.comp measurable_fst)
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
        (hnow.comp measurable_fst)
        (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd))))
        (hbrought.comp measurable_fst)
    exact uout_mk hres.fst hres.snd measurable_const measurable_const
  · by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]
      have hres := measurable_unifiedReceiveFeedback cfg up.knobs p (horig.comp measurable_fst)
        (hst0.comp measurable_fst) (hnow.comp measurable_fst)
        (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact uout_mk hres.fst measurable_const hres.snd measurable_const
    · simp only [hh, ↓reduceIte]
      exact uout_mk (hst0.comp measurable_fst) measurable_const measurable_const measurable_const

/-- Borel measurability of `unifiedStepTimer`. -/
theorem measurable_unifiedStepTimer (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H)
    {st : β → UnifiedState H R ℝ} {now : β → ℝ} (hst : Measurable st) (hnow : Measurable now) :
    Measurable fun x => unifiedStepTimer cfg up h (st x) (now x) := by
  unfold unifiedStepTimer
  let p := up.base
  have hpings : Measurable fun x =>
      (cfg.peers h).map fun d => (d, (Msg.ping (now x) : Msg H R ℝ)) :=
    measurable_const_list_map (cfg.peers h) fun _ => measurable_const.prodMk (msg_ping' hnow)
  have hpongs : Measurable fun x => (cfg.peers h).filterMap fun d =>
      ((st x).pend d).map fun y => (d, (Msg.pong y.1 y.2 (now x) : Msg H R ℝ)) :=
    measurable_const_list_filterMap' (cfg.peers h) fun d =>
      measurable_option_map (measurable_const.prodMk
        (msg_pong' (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
          (hnow.comp measurable_fst)))
        ((measurable_pi_apply d).comp (us_pend.comp hst))
  by_cases hh : h = cfg.sender
  · rw [hh] at hpings hpongs
    simp only [hh, ↓reduceIte]
    have hact := measurable_freshEdges p.adaptTime hnow (us_edges.comp hst)
    have hrb : Measurable fun x => (st x).capCount - (st x).epochCap :=
      (us_capCount.comp hst).sub (us_epochCap.comp hst)
    have hrd : Measurable fun x =>
        decide (0 < (st x).capCount - (st x).epochCap
          ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur) :=
      measurable_decide' ((measurableSet_lt measurable_const hrb).inter
        (measurableSet_le measurable_const ((measurable_natCast' hrb).mul measurable_const)))
    have hnhist : Measurable fun x =>
        if decide (0 < (st x).capCount - (st x).epochCap
            ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur)
        then pushBounded up.ermWindow (st x).curRoundStats (st x).roundHist
        else (st x).roundHist :=
      measurable_cond' hrd
        (measurable_pushBounded' up.ermWindow (us_curRoundStats.comp hst) (us_roundHist.comp hst))
        (us_roundHist.comp hst)
    have hwin : Measurable fun x => fun r : Fin R => sumSpeakerStats up.knobs.latGrid ((
        if decide (0 < (st x).capCount - (st x).epochCap
            ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur)
        then pushBounded up.ermWindow (st x).curRoundStats (st x).roundHist
        else (st x).roundHist).map (· r)) :=
      measurable_pi_iff.mpr fun r =>
        measurable_sumSpeakerStats up.knobs.latGrid
          (measurable_map_of' (measurable_pi_apply r) hnhist)
    have hnewExc : Measurable fun x =>
        if decide (0 < (st x).capCount - (st x).epochCap
            ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur)
        then chooseWindowExcess up.knobs.latGrid p (st x).lastTarget
          (fun r => sumSpeakerStats up.knobs.latGrid ((
            if decide (0 < (st x).capCount - (st x).epochCap
                ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur)
            then pushBounded up.ermWindow (st x).curRoundStats (st x).roundHist
            else (st x).roundHist).map (· r)))
        else (st x).excess :=
      measurable_cond' hrd
        (measurable_chooseWindowExcess up.knobs.latGrid p (us_lastTarget.comp hst) hwin)
        (us_excess.comp hst)
    have hnextFec : Measurable fun x =>
        if decide (0 < (st x).capCount - (st x).epochCap
            ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur)
        then fun d =>
          let nacks := (st x).dstNacks d
          if nacks = 0 then (st x).fecPar d - 1
          else if nacks * (up.knobs.fecLowNackInv : ℕ) ≤ (st x).capCount - (st x).epochCap
            then min p.fecParities 1
          else p.fecParities
        else (st x).fecPar := by
      refine measurable_cond' hrd (measurable_pi_iff.mpr fun d => ?_) (us_fecPar.comp hst)
      exact (Measurable.of_discrete (f := fun q : ℕ × ℕ × ℕ =>
        if q.1 = 0 then q.2.1 - 1
        else if q.1 * (up.knobs.fecLowNackInv : ℕ) ≤ q.2.2 then min p.fecParities 1
        else p.fecParities)).comp
          (((measurable_pi_apply d).comp (us_dstNacks.comp hst)).prodMk
            (((measurable_pi_apply d).comp (us_fecPar.comp hst)).prodMk hrb))
    have hnextNacks : Measurable fun x =>
        if decide (0 < (st x).capCount - (st x).epochCap
            ∧ p.adaptTime ≤ (((st x).capCount - (st x).epochCap : ℕ) : ℝ) * cfg.blockDur)
        then fun _ : H => (0 : ℕ)
        else (st x).dstNacks :=
      measurable_cond' hrd measurable_const (us_dstNacks.comp hst)
    let st1 : β → UnifiedState H R ℝ := fun x =>
      let roundBlocks := (st x).capCount - (st x).epochCap
      let roundDone := decide (0 < roundBlocks ∧ p.adaptTime ≤ (roundBlocks : ℝ) * cfg.blockDur)
      let nextHist := if roundDone
        then pushBounded up.ermWindow (st x).curRoundStats (st x).roundHist else (st x).roundHist
      { st x with
        edges := freshEdges p.adaptTime (now x) (st x).edges
        blue := blindBlueSolve cfg p (freshEdges p.adaptTime (now x) (st x).edges) (now x)
        blueRef := now x
        epochId := if roundDone then (st x).epochId + 1 else (st x).epochId
        epochStart := if roundDone then now x else (st x).epochStart
        epochCap := if roundDone then (st x).capCount else (st x).epochCap
        roundHist := nextHist
        curRoundStats := if roundDone then fun _ => SpeakerStats.emptyN up.knobs.latGrid
          else (st x).curRoundStats
        excess := if roundDone
          then chooseWindowExcess up.knobs.latGrid p (st x).lastTarget
            (fun r => sumSpeakerStats up.knobs.latGrid (nextHist.map (· r)))
          else (st x).excess
        fecPar := if roundDone then fun d =>
            let nacks := (st x).dstNacks d
            if nacks = 0 then (st x).fecPar d - 1
            else if nacks * (up.knobs.fecLowNackInv : ℕ) ≤ roundBlocks then min p.fecParities 1
            else p.fecParities
          else (st x).fecPar
        dstNacks := if roundDone then fun _ => 0 else (st x).dstNacks }
    have hst1 : Measurable st1 := by
      dsimp only [st1]
      refine us_with (h1a := ?_) (h1b := ?_) (h4a := ?_) (h4b := ?_) (h5 := ?_) (h6 := ?_)
        <;> dsimp only
      · exact (us_log.comp hst).prodMk ((us_ticking.comp hst).prodMk
          ((us_probes.comp hst).prodMk hact))
      · exact (measurable_blindBlueSolve cfg p hact hnow).prodMk
          (hnow.prodMk ((us_sync.comp hst).prodMk (us_ready.comp hst)))
      · exact (measurable_cond' hrd ((us_epochId.comp hst).add measurable_const)
            (us_epochId.comp hst)).prodMk
          ((measurable_cond' hrd hnow (us_epochStart.comp hst)).prodMk
            (measurable_cond' hrd (us_capCount.comp hst) (us_epochCap.comp hst)))
      · exact (measurable_cond' hrd measurable_const (us_curRoundStats.comp hst)).prodMk hnhist
      · exact hnewExc.prodMk ((us_lastPlayed.comp hst).prodMk ((us_lqr.comp hst).prodMk
          ((us_needTop.comp hst).prodMk (us_pend.comp hst))))
      · exact (us_capSlowRing.comp hst).prodMk ((us_outSlowRing.comp hst).prodMk
          (hnextFec.prodMk hnextNacks))
    have hsyncs : Measurable fun x =>
        cfg.remotes.map fun d => (d, (Msg.sync (unifiedSyncFor cfg p (st1 x) d) : Msg H R ℝ)) :=
      measurable_const_list_map cfg.remotes fun d =>
        measurable_const.prodMk (msg_sync' (measurable_unifiedSyncFor cfg p hst1 d))
    exact uout_mk hst1 (measurable_list_append (measurable_list_append hpings hsyncs) hpongs)
      measurable_const measurable_const
  · simp only [hh, ↓reduceIte]
    have hreps : Measurable fun x =>
        if (st x).ready then
          (cfg.peers h).filterMap fun d =>
            if d = cfg.sender then none
            else (unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              p (now x) ((st x).probes d)).map fun e =>
              (cfg.sender, (Msg.edgeReport d e : Msg H R ℝ))
        else [] :=
      measurable_cond' (us_ready.comp hst)
        (measurable_const_list_filterMap' (cfg.peers h) fun d => by
          by_cases hd : d = cfg.sender
          · simp [hd]
          · simp only [hd, ↓reduceIte]
            exact measurable_option_map
              (measurable_const.prodMk (msg_edgeReport' measurable_const measurable_snd))
              (measurable_unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds
                up.knobs.slopePenFrac p hnow
                ((measurable_pi_apply d).comp (us_probes.comp hst))))
        measurable_const
    have hhas : Measurable fun x =>
        (cfg.speakersOn h).any fun r => 0 < ((st x).curRoundStats r).total :=
      (Measurable.of_discrete (f := fun f : Fin R → SpeakerStats =>
        (cfg.speakersOn h).any fun r => 0 < (f r).total)).comp (us_curRoundStats.comp hst)
    have hfb : Measurable fun x =>
        if !((cfg.speakersOn h).any fun r => 0 < ((st x).curRoundStats r).total)
            ∧ (st x).missing.isEmpty then []
        else [(cfg.sender, (Msg.feedback (st x).epochId (st x).missing
          ((cfg.speakersOn h).map fun r => (r, (st x).curRoundStats r)) : Msg H R ℝ))] :=
      Measurable.ite
        (((measurableSet_singleton true).preimage
            ((Measurable.of_discrete (f := Bool.not)).comp hhas)).inter
          ((measurableSet_singleton true).preimage
            (measurable_list_isEmpty' (us_missing.comp hst))))
        measurable_const
        (measurable_list_cons (measurable_const.prodMk (msg_feedback' (us_epochId.comp hst)
          (us_missing.comp hst)
          (measurable_const_list_map (cfg.speakersOn h) fun r =>
            measurable_const.prodMk ((measurable_pi_apply r).comp (us_curRoundStats.comp hst)))))
          measurable_const)
    exact uout_mk hst
      (measurable_list_append (measurable_list_append (measurable_list_append hpings hreps) hfb)
        hpongs)
      measurable_const measurable_const

private theorem measurable_unifiedStepHost_out (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) :
    Measurable fun q : UnifiedState H R ℝ × HostEvent H R ℝ =>
      obsCase' (fun a => unifiedStepHanded cfg up h q.1 q.2.reading a.1 a.2)
        (fun a => unifiedStepAsked Nat.floor cfg up h q.1 q.2.reading a.1 a.2.1 a.2.2)
        (fun a => unifiedStepReceived cfg up h q.1 q.2.reading a.1 a.2.1 a.2.2.1 a.2.2.2)
        (fun _ => unifiedStepTimer cfg up h q.1 q.2.reading) q.2.obs := by
  refine measurable_obsCase' (he_obs'.comp measurable_snd) ?_ ?_ ?_ ?_
  · exact measurable_unifiedStepHanded cfg up h (measurable_fst.comp measurable_fst)
      (he_reading'.comp (measurable_snd.comp measurable_fst))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  · exact measurable_unifiedStepAsked cfg up h (measurable_fst.comp measurable_fst)
      (he_reading'.comp (measurable_snd.comp measurable_fst))
      (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  · exact measurable_unifiedStepReceived cfg up h (measurable_fst.comp measurable_fst)
      (he_reading'.comp (measurable_snd.comp measurable_fst))
      (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_unifiedStepTimer cfg up h (measurable_fst.comp measurable_fst)
      (he_reading'.comp (measurable_snd.comp measurable_fst))

/-- **Borel measurability of `unifiedStepHost`:** `(st, e) ↦ unifiedStepHost Nat.floor Int.floor
cfg up h st e` is Borel measurable on `UnifiedState H R ℝ × HostEvent H R ℝ`. -/
theorem measurable_unifiedStepHost (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) :
    Measurable fun q : UnifiedState H R ℝ × HostEvent H R ℝ =>
      unifiedStepHost Nat.floor Int.floor cfg up h q.1 q.2 := by
  let p := up.base
  let stInit : UnifiedState H R ℝ × HostEvent H R ℝ → UnifiedState H R ℝ := fun q =>
    if q.1.ticking then q.1 else { q.1 with epochStart := q.2.reading }
  let out : UnifiedState H R ℝ × HostEvent H R ℝ → UnifiedOutcome H R ℝ := fun q =>
    let s := stInit q
    obsCase' (fun a => unifiedStepHanded cfg up h s q.2.reading a.1 a.2)
      (fun a => unifiedStepAsked Nat.floor cfg up h s q.2.reading a.1 a.2.1 a.2.2)
      (fun a => unifiedStepReceived cfg up h s q.2.reading a.1 a.2.1 a.2.2.1 a.2.2.2)
      (fun _ => unifiedStepTimer cfg up h s q.2.reading) q.2.obs
  let isTmr : UnifiedState H R ℝ × HostEvent H R ℝ → Bool := fun q =>
    obsCase' (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => true) q.2.obs
  rw [show (fun q : UnifiedState H R ℝ × HostEvent H R ℝ =>
        unifiedStepHost Nat.floor Int.floor cfg up h q.1 q.2)
      = fun q =>
        let o := out q
        let audio := if h = cfg.sender then o.audio else []
        let cands := audio.map (fun a => (a.1, a.2.1, some a.2.2))
          ++ o.ctrl.map fun c => (c.1, c.2, none)
        let gated := gateSends (unifiedLaneBudget p) (fun s => if s.isSome then cfg.capBlock else 0)
          physRateBound q.2.reading o.state.log cands
        let tick := isTmr q || !o.state.ticking
        ({ o.state with log := gated.1, ticking := true },
          ⟨gated.2, if tick then [nextTimer Int.floor p.tick q.2.reading] else [], o.plays⟩) by
    funext ⟨st, ⟨rd, obs⟩⟩; unfold unifiedStepHost; cases obs <;> rfl]
  have hstInit : Measurable stInit := by
    have hfst : Measurable (Prod.fst : UnifiedState H R ℝ × HostEvent H R ℝ → UnifiedState H R ℝ) :=
      measurable_fst
    refine measurable_cond' (us_ticking.comp hfst) hfst ?_
    refine us_with (h4a := ?_); dsimp only
    exact (us_epochId.comp hfst).prodMk
      ((he_reading'.comp measurable_snd).prodMk (us_epochCap.comp hfst))
  have hout : Measurable out :=
    (measurable_unifiedStepHost_out cfg up h).comp (hstInit.prodMk measurable_snd)
  have hostSt := uout_state.comp hout
  have haudio : Measurable fun q : UnifiedState H R ℝ × HostEvent H R ℝ =>
      if h = cfg.sender then (out q).audio else [] := by
    by_cases hh : h = cfg.sender
    · simp only [hh, ↓reduceIte]; exact uout_audio.comp hout
    · simp only [hh, ↓reduceIte]; exact measurable_const
  have hcands := measurable_list_append
    (measurable_map_of' (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_some.comp (measurable_snd.comp measurable_snd)))) haudio)
    (measurable_map_of' (measurable_fst.prodMk (measurable_snd.prodMk
      (measurable_const (a := (none : Option (ℕ × ℕ)))))) (uout_ctrl.comp hout))
  have hgated := measurable_gateSends (unifiedLaneBudget p)
    (fun s => if s.isSome then cfg.capBlock else 0) physRateBound
    (he_reading'.comp measurable_snd) (us_log.comp hostSt) hcands
  have hisTmr : Measurable isTmr := measurable_obsCase' (he_obs'.comp measurable_snd)
    measurable_const measurable_const measurable_const measurable_const
  have htick := (Measurable.of_discrete (f := fun ab : Bool × Bool => ab.1 || !ab.2)).comp
    (hisTmr.prodMk (us_ticking.comp hostSt))
  have htimers := measurable_cond' htick
    (measurable_list_cons (measurable_nextTimer p.tick (he_reading'.comp measurable_snd))
      (measurable_const (a := ([] : List ℝ)))) (measurable_const (a := ([] : List ℝ)))
  refine Measurable.prodMk ?_ (ha_mk' hgated.snd htimers (uout_plays.comp hout))
  refine us_with (h1a := ?_); dsimp only
  exact hgated.fst.prodMk (measurable_const.prodMk
    ((us_probes.comp hostSt).prodMk (us_edges.comp hostSt)))

/-- Borel measurability of `runUnifiedHostStep` over a host's event history. -/
theorem measurable_runUnifiedHostStep (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ) (h : H) :
    Measurable (runUnifiedHostStep Nat.floor Int.floor cfg up h) :=
  measurable_list_foldl
    ((measurable_unifiedStepHost cfg up h).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    measurable_const measurable_id

/-- **`CodedMeasurableSolution` for `unifiedSolution`:** every host's action map is Borel
measurable from its coded event history to `CodedAction H (Msg H R ℝ)`. -/
theorem unifiedSolution_codedMeasurable (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) :
    CodedMeasurableSolution (unifiedSolution dep lookahead c u knobs) := fun h =>
  (measurable_toCodedAction (paramsOfDeployment dep lookahead c u knobs).base.fecK
    (UnifiedConfig.ofDeployment dep).capBlock).comp
    (measurable_snd.comp ((measurable_runUnifiedHostStep (UnifiedConfig.ofDeployment dep)
      (paramsOfDeployment dep lookahead c u knobs) h).comp
      (measurable_map_of' measurable_toHostEvent measurable_id)))

end Handlers4

end UnifiedAlgMeas

/-! ## Section 5 — Complete `UnifiedCompared` membership theorem -/

section UnifiedComparedSec

variable {H : Type} {R : ℕ}

/-- **Joint finite-horizon accrued-cost measurability** of `unifiedSolution`. -/
theorem unifiedSolution_accruedCost_measurable_joint [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) :
    Measurable fun q : Time × UnifiedSpace H R =>
      (unifiedWorld dep q.2).accruedCost
        ((unifiedSolution dep lookahead c u knobs).plays
          (unifiedWorld dep q.2) lookahead) c q.1 := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_accruedCost_joint_of_world (unifiedWorld_measurableWorld dep)
    (unifiedSolution_codedMeasurable dep lookahead c u knobs) lookahead c

/-- **Fixed-horizon accrued-cost measurability** of `unifiedSolution` on `UnifiedSpace H R`. -/
theorem unifiedSolution_accruedCost_measurable [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ)
    (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost
        ((unifiedSolution dep lookahead c u knobs).plays
          (unifiedWorld dep p) lookahead) c T := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_accruedCost_of_world (unifiedWorld_measurableWorld dep)
    (unifiedSolution_codedMeasurable dep lookahead c u knobs) lookahead c T

/-- **Long-run cost measurability** of `unifiedSolution` on `UnifiedSpace H R`. -/
theorem unifiedSolution_cost_measurable [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedSolution dep lookahead c u knobs).cost
        (unifiedWorld dep p) lookahead c := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  exact measurable_cost_of_world (unifiedWorld_measurableWorld dep)
    (unifiedSolution_codedMeasurable dep lookahead c u knobs) lookahead c

/-- **Complete `UnifiedCompared` membership theorem for `unifiedSolution` on `UnifiedWorld`**,
discharging all five fields (`measurableCost`, `measurableAccrued`, `withinStep`, `withinBudget`,
`carriesFrames`). -/
theorem unifiedSolution_unifiedCompared [DecidableEq H] [Fintype H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) {u : ℝ} {knobs : UnifiedKnobs ℝ}
    (hu0 : 0 ≤ u) (hT : 0 < knobs.adaptTime) :
    UnifiedCompared dep lookahead c u (Msg H R ℝ)
      (unifiedSolution dep lookahead c u knobs) := by
  have _ := hT
  exact
    { measurableCost := unifiedSolution_cost_measurable dep lookahead c u knobs
      measurableAccrued := fun T =>
        unifiedSolution_accruedCost_measurable dep lookahead c u knobs T
      withinStep := Filter.Eventually.of_forall fun p =>
        unifiedSolution_withinStep dep lookahead c hu0 knobs
          (unifiedWorld dep p) lookahead
      withinBudget := Filter.Eventually.of_forall fun p =>
        unifiedSolution_withinBudget dep lookahead c u knobs p lookahead
      carriesFrames := unifiedSolution_carriesFrames dep lookahead c u knobs }

end UnifiedComparedSec

end Unisono.Solutions.Adaptive.Unified
