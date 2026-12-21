-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.CodedSpaces
public import Unisono.Spec.MeasurableTime
public import Unisono.Spec.Models.UnifiedWorld
public import Unisono.Spec.Processes.MeasurableDelay
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.SubGaussian
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory Filter Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.Streaming
open Unisono.Solutions.Adaptive
open scoped Unisono.Spec.Streaming.RunMeasurable Unisono.Solutions.Adaptive ENNReal NNReal

section Combinators

open Unisono.Spec.Streaming.RunMeasurable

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

section GenericCodedRun

open Unisono.Spec.Streaming.RunMeasurable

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

section UnifiedWorldMeas

open Unisono.Spec.Streaming.RunMeasurable
open Unisono.Spec.Processes (Cells pausedPath pausedPath_zero pausedPath_monotone
  pausedPath_rightContinuous measurable_pausedPath Tame backlog isBacklog_backlog
  valueAfter valueAfter_eq measurable_valueAfter backlogM backlogM_eq measurable_backlogM
  handledAt)
open Unisono.Spec.Streaming (continuous_tanh invMonoM invMonoM_eq measurable_invMonoM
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
  unfold scaledBand Streaming.smoothBand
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
  · simp only [h, ↓reduceDIte]; exact measurable_rawH (.xiPairRoute (Processes.pairOf i j h))

private theorem measurable_baseRtt [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.baseRtt (hyp p) i j := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    exact measurable_logNorm
      (measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).add
        (measurable_const.mul (measurable_rawH (.xiPairRoute (Processes.pairOf i j h)))))))
      measurable_const (measurable_rawH (.pairBaseRttG (Processes.pairOf i j h)))

private theorem measurable_splitSpread [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.splitSpread (hyp p) i j := by
  unfold PathSample.splitSpread
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    refine measurable_const.mul (measurable_sigmoid.comp ?_)
    exact (measurable_const.add (measurable_const.mul ((measurable_xiPairNet i j).add
      (measurable_const.mul (measurable_rawH (.xiPairRoute (Processes.pairOf i j h)))))))
      |>.add (measurable_const.mul
        (measurable_rawH (.pairSplitSpreadG (Processes.pairOf i j h))))

theorem measurable_baseSplit [DecidableEq H] (i j : H) :
    Measurable fun p : UnifiedSpace H R => PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j := by
  unfold PathSample.baseSplit
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have heta : Measurable fun p : UnifiedSpace H R =>
        PathSample.splitSpread (hyp p) i j * dyn p (.pairSplitG (Processes.pairOf i j h)) :=
      (measurable_splitSpread i j).mul
        (measurable_rawD (.pairSplitG (Processes.pairOf i j h)))
    by_cases hor : (Processes.refOrientation H (Processes.pairOf i j h)).1 = (i, j)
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
  simp +instances only [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior, one_mul]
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
      ((measurable_rawH (.pairModGP (Processes.pairOf i j h))).comp hq)
      (ht.div ((measurable_logNorm measurable_const measurable_const
        (measurable_rawH (.pairModTimeG (Processes.pairOf i j h)))).comp hq))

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
  prior_values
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
  prior_values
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
    (fun _ _ _ => mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_lt_one _).le).trans (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]))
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
    (fun _ _ _ => mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_lt_one _).le).trans (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]))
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
    (fun _ _ _ => mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_lt_one _).le).trans (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]))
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
    (fun _ _ _ => mul_nonneg (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_pos _).le)
    (fun _ _ _ => (mul_le_of_le_one_right (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]) (sigmoid_lt_one _).le).trans (by norm_num +instances [Unisono.Spec.ProofPrior.law, Unisono.Spec.proofPrior]))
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
    (measurable_const.mul (measurable_real_tanh.comp (measurable_chGP hq hct)))).add (measurable_const.mul hboost)

private theorem measurable_macRetryBackoff {β : Type*} [MeasurableSpace β]
    {p u : β → ℝ} (hp : Measurable p) (hu : Measurable u) :
    Measurable fun x => macRetryBackoff (p x) (u x) := by
  simp_rw [ProofPrior.backoff_eq]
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
    (Processes.backlog (PathSample.mediumStorm θ ω i) (PathSample.leaves θ ω i s))
    (Processes.backlog (PathSample.channelStorm θ ω) ct) q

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
    (measurable_int_lookup (fun m => measurable_rawH (.targetRegimeParam m)) hm)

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

end Unisono.Solutions.Adaptive.Unified
