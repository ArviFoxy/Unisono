/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightPhysical
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
import Unisono.Solutions.Adaptive.UnifiedTightSyncStop
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# Averaging original packet losses under adaptive transmission

The controller picks an ordinal using its observation history. Refresh just
that packet's two uniforms. The rest of the network, including the environment
at the random handover time, is unchanged. Later retransmissions may depend on
these draws, so their credits stay inside the full-prior integral.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_measurableWorld measurable_codedStates_of_world)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel

variable {H : Type} {R : ℕ}
section Refresh

/-- Redrawing one raw coordinate preserves the product law, also for the
dependent family of path, cell and scalar coordinates in UnifiedWorld. -/
private theorem redraw_dyn (c : DynCoord H R) :
    MeasurePreserving (fun z : DynSpace H R × c.Val => Function.update z.1 c z.2)
      (dynMeasure.prod (dynCoordLaw c)) dynMeasure := by
  have hm : Measurable fun z : DynSpace H R × c.Val => Function.update z.1 c z.2 := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases h : k = c
    · subst k; simpa only [Function.update_self] using
        (measurable_snd : Measurable fun z : DynSpace H R × c.Val => z.2)
    simp only [Function.update_of_ne h]
    exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi dynCoordLaw fun s t ht => ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  by_cases hc : c ∈ s
  · have he : (fun z : DynSpace H R × c.Val => Function.update z.1 c z.2) ⁻¹'
        Set.pi (s : Set (DynCoord H R)) t =
        Set.pi (↑(s.erase c) : Set (DynCoord H R)) t ×ˢ t c := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, mem_erase]
      constructor
      · intro h
        exact ⟨fun k hk => by simpa only [Function.update_of_ne hk.1] using h k hk.2,
          by simpa only [Function.update_self] using h c hc⟩
      · rintro ⟨h,hc'⟩ k hk
        by_cases e : k = c
        · subst k; simpa only [Function.update_self] using hc'
        simpa only [Function.update_of_ne e] using h k ⟨e,hk⟩
    rw [he, Measure.prod_prod, dynMeasure, Measure.infinitePi_pi _ (fun i _ => ht i),
      prod_erase_mul _ _ hc]
  · have he : (fun z : DynSpace H R × c.Val => Function.update z.1 c z.2) ⁻¹'
        Set.pi (s : Set (DynCoord H R)) t =
        Set.pi (s : Set (DynCoord H R)) t ×ˢ (Set.univ : Set c.Val) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, Set.mem_univ, and_true]
      exact forall_congr' fun k => forall_congr' fun hk => by
        rw [Function.update_of_ne (show k ≠ c by rintro rfl; contradiction)]
    rw [he, Measure.prod_prod, measure_univ, mul_one, dynMeasure,
      Measure.infinitePi_pi _ (fun i _ => ht i)]



private def refresh (c : DynCoord H R) (p : UnifiedSpace H R) (a : c.Val) : UnifiedSpace H R :=
  (p.1, Function.update p.2 c a)

private def avg (c : DynCoord H R) (f : UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :=
  ∫⁻ a, f (refresh c p a) ∂dynCoordLaw c

private theorem measurable_avg (c : DynCoord H R) {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    Measurable (avg c f) :=
  Measurable.lintegral_prod_right' (hf.comp ((measurable_fst.comp measurable_fst).prodMk
    ((redraw_dyn c).measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))

private theorem lintegral_avg (c : DynCoord H R) {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, avg c f p ∂unifiedMeasure = ∫⁻ p, f p ∂unifiedMeasure := by
  rw [unifiedMeasure, lintegral_prod _ (measurable_avg c hf).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun θ => ?_
  have hθ : Measurable (fun ω : DynSpace H R => f (θ,ω)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have h := (redraw_dyn c).measurable
  change (∫⁻ ω, ∫⁻ a, f (θ, Function.update ω c a) ∂dynCoordLaw c ∂dynMeasure) = _
  rw [← lintegral_prod (fun z : DynSpace H R × c.Val => f (θ, Function.update z.1 c z.2))
      (hθ.comp h).aemeasurable]
  exact (redraw_dyn c).lintegral_comp hθ

private theorem uniform_if {m : ℝ} (hm : m ≤ 1) (a b : ℝ≥0∞) :
    (∫⁻ u, if u < m then a else b ∂unitUniform) =
      a * ENNReal.ofReal m + b * (1 - ENNReal.ofReal m) := by
  have h : unitUniform (Set.Iio m) = ENNReal.ofReal m := by
    unfold unitUniform
    rw [cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    have hs : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio m = Set.Ioo 0 m := by
      ext u
      exact ⟨fun hu => ⟨hu.1.1,hu.2⟩, fun hu => ⟨⟨hu.1,hu.2.trans_le hm⟩,hu.2⟩⟩
    rw [hs, Real.volume_Ioo, sub_zero]
  change (∫⁻ u, (Set.Iio m).piecewise (fun _ => a) (fun _ => b) u ∂unitUniform) = _
  rw [lintegral_piecewise measurableSet_Iio.nullMeasurableSet, setLIntegral_const, setLIntegral_const,
    prob_compl_eq_one_sub measurableSet_Iio,h]

private theorem sample_avg (x : LossInputs ℝ) (hm : x.mac ∈ Set.Icc (0 : ℝ) 1)
    (hd : x.drop ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ u, ∫⁻ v, if (x.sample u v).isSome then (1 : ℝ≥0∞) else 0
      ∂unitUniform ∂unitUniform) = ENNReal.ofReal x.risk := by
  by_cases h : x.outage || x.storm
  · simp only [LossInputs.risk, h, ite_true]
    rcases Bool.or_eq_true_iff.mp h with ho | hs
    · simp [LossInputs.sample, packetLoss, ho, show (s1 : ℝ) = 1 from rfl]
    · cases ho : x.outage <;> simp [LossInputs.sample, packetLoss, ho, hs, show (s1 : ℝ) = 1 from rfl]
  obtain ⟨ho,hs⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
  have he (u v : ℝ) : (if (x.sample u v).isSome then (1 : ℝ≥0∞) else 0) =
      if u < x.mac then 1 else if v < x.drop then 1 else 0 := by
    change (if (packetLoss x.outage x.storm (decide (u < x.mac))
      (decide (v < x.drop))).isSome then (1 : ℝ≥0∞) else 0) = _
    by_cases hu : u < x.mac <;> by_cases hv : v < x.drop <;> simp [packetLoss,ho,hs,hu,hv]
  have hi (u : ℝ) : (∫⁻ v, if (x.sample u v).isSome then (1 : ℝ≥0∞) else 0 ∂unitUniform)
      = if u < x.mac then 1 else ENNReal.ofReal x.drop := by
    simp_rw [he]
    split
    · simp
    · simp [uniform_if hd.2]
  simp_rw [hi]
  rw [uniform_if hm.2, one_mul, LossInputs.risk, ite_eq_right h]
  change _ = ENNReal.ofReal (x.mac + (1 - x.mac) * x.drop)
  rw [ENNReal.ofReal_add hm.1 (mul_nonneg (sub_nonneg.mpr hm.2) hd.1),
    ENNReal.ofReal_mul (sub_nonneg.mpr hm.2), ENNReal.ofReal_sub 1 hm.1,
    ENNReal.ofReal_one, mul_comm (ENNReal.ofReal x.drop)]

end Refresh

section Capacity

private theorem ceilSlots_eq (x : ℝ) : ceilSlots x = ⌈x⌉₊ := by
  change (if decide ((⌊x⌋₊ : ℝ) < x) then ⌊x⌋₊ + 1 else ⌊x⌋₊) = _
  simp only [decide_eq_true_eq]
  split
  next h => exact le_antisymm (Nat.lt_ceil.mpr h) (Nat.ceil_le_floor_add_one x)
  next h => exact le_antisymm (Nat.floor_le_ceil x) (Nat.ceil_le.mpr (le_of_not_gt h))

/-- Connect the evaluator's sufficient message and frame capacities
to the symbolic predicate used by the adaptive sender proof. -/
theorem freshCapacity_iff (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) :
    freshCapacity (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) ↔
      tightFreshAudioBudgetOk dep la c kn := by
  have ht : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  simp only [freshCapacity, freshSlots, ceilSlots_eq, ht, maxClockLogRateK_eq,
    tightFreshAudioBudgetOk, tightMaxKeptPerPhysSec, Nat.add_sub_cancel, decide_eq_true_eq,
    capBlock_eq]
  rfl

end Capacity

variable [DecidableEq H]
section Index

private theorem index_ge {Msg : Type} (dst : H) (sym : ℕ × ℕ) {q start : ℕ}
    {batch : List (H × Msg × Option (ℕ × ℕ))} (h : systematicIndex dst sym start batch = some q) :
    start ≤ q := by
  induction batch generalizing start with
  | nil => contradiction
  | cons hd _ ih =>
    rcases hd with ⟨d,m,o⟩
    rw [systematicIndex] at h
    split at h
    · split at h
      · exact le_of_eq (Option.some.inj h)
      · exact Nat.le_of_succ_le (ih h)
    · exact ih h

private theorem index_erase {Msg : Type} (dst : H) (sym : ℕ × ℕ)
    (batch : List (H × Msg × Option (ℕ × ℕ))) (start : ℕ) :
    systematicIndex dst sym start (batch.map (fun s => (s.1, (), s.2.2))) =
      systematicIndex dst sym start batch := by
  induction batch generalizing start with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨d,m,o⟩
    simp only [List.map_cons, systematicIndex, ih]

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ)

private theorem handoverStep_eq (p : UnifiedSpace H R) (n : ℕ) :
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep p
    handoverStep dep la c hk p b = n ↔
      (σ.states w la n).handedNext = b ∧ (σ.states w la (n+1)).handedNext = b+1 := by
  intro σ w
  have ha := (Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk p la b)).1
  have hb := (handover_facts dep la c hk p b).2.1
  constructor
  · rintro rfl; exact ⟨ha,hb⟩
  rintro ⟨hx,hy⟩
  have hm : Monotone (fun m => (σ.states w la m).handedNext) := by
    refine monotone_nat_of_le_succ fun m => ?_
    rcases handedNext_succ σ w la m with he | ⟨_,he⟩
    · exact he.ge
    · exact (Nat.le_succ _).trans he.ge
  apply le_antisymm
  · exact le_of_not_gt fun h => (Nat.not_succ_le_self b)
      (hy.ge.trans ((hm h).trans ha.le))
  · exact le_of_not_gt fun h => (Nat.not_succ_le_self b)
      (hb.ge.trans ((hm h).trans hx.le))

private theorem measurable_originalIndex :
    Measurable fun p => originalIndex dep la c hk p r b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let σ := unifiedTightSolution dep la c kn
  let st := fun p n => σ.states (unifiedWorld dep p) la n
  let n := fun p => handoverStep dep la c hk p b
  have hm (m : ℕ) : Measurable fun p => st p m :=
    measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la m
  have hh (m : ℕ) : Measurable fun p => (st p m).handedNext :=
    (comap_measurable _).snd.fst.comp (measurable_codedState_toState.comp (hm m))
  have hn : Measurable n := by
    refine measurable_to_countable fun y => ?_
    change MeasurableSet {p | handoverStep dep la c hk p b = n y}
    simp_rw [handoverStep_eq]
    exact (measurableSet_eq_fun (hh (n y)) measurable_const).inter
      (measurableSet_eq_fun (hh (n y + 1)) measurable_const)
  have hs : Measurable (Function.uncurry st) :=
    measurable_from_prod_countable_left hm
  have hcnt : Measurable fun p => (st p (n p)).sentCount dep.sender (dep.host r) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
      ((comap_measurable _).snd.snd.snd.snd.snd.fst.comp (measurable_codedState_toState.comp
        (hs.comp (measurable_id.prodMk hn)))))
  have hv : Measurable fun p => (st p (n p+1)).views dep.sender :=
    (measurable_pi_apply _).comp ((comap_measurable _).fst.comp (measurable_codedState_toState.comp
      (hs.comp (measurable_id.prodMk (hn.add_const 1)))))
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  have hbatch : Measurable (handoverBatch dep la c hk · b) := by
    convert (measurable_tightBatch cfg tp dep.sender).comp hv using 1
    funext p
    dsimp only [Function.comp_apply, st, n, σ]
    rw [handover_views dep la c hk p b]
    simp only [List.map_append, List.map_cons, List.map_nil, runHostStep, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rfl
  let B := List (H × Unit × Option (ℕ × ℕ))
  have he : Measurable fun p => (handoverBatch dep la c hk p b).map
      (fun s => (s.1, (), s.2.2)) :=
    measurable_list_map ((measurable_fst.comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))) hbatch
  let k := tp.fecK
  let : MeasurableSingletonClass B := ⟨fun l => by
    rw [show ({l} : Set B) = ⋂ k : ℕ, (fun u : B => u[k]?) ⁻¹' {l[k]?} by
      ext u; simp; exact List.ext_getElem?_iff]
    exact MeasurableSet.iInter fun k =>
      (measurableSet_singleton _).preimage (measurable_list_getElem?_const measurable_id k)⟩
  have hi : Measurable fun z : ℕ × B => systematicIndex (dep.host r) (b/k,b%k) z.1 z.2 :=
    measurable_from_prod_countable_left fun _ => Measurable.of_discrete
  convert hi.comp (hcnt.prodMk he) using 1
  funext p
  exact (index_erase _ _ _ _).symm


/-- The batch, its starting count and the time of this handover are
fixed before any unused packet coordinate on this link is inspected. -/
private theorem index_unaffected (θ : HyperSpace H R) (q : ℕ) {ω ω' : DynSpace H R}
    (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe dep.sender (dep.host r) q d → ω d = ω' d)
    (hi : originalIndex dep la c hk (θ,ω) r b = some q) :
    originalIndex dep la c hk (θ,ω') r b = some q := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep (θ,ω)
  let w' := unifiedWorld dep (θ,ω')
  let n := handoverStep dep la c hk (θ,ω) b
  have hq : (σ.states w la n).sentCount dep.sender (dep.host r) ≤ q :=
    index_ge _ _ hi
  have hs : σ.states w la n = σ.states w' la n :=
    states_eq_of_pktCoords_eq_lt σ dep la θ dep.sender (dep.host r) q heq n hq
  obtain ⟨hclk,hsrc,hsp,htgt,_⟩ := unifiedWorld_eq_off_pktGe dep θ dep.sender (dep.host r) q heq
  have hkey (st : State H R (AlgMsg H R ℝ × CodedSend)) : st.key w = st.key w' := by
    unfold w w'
    funext d
    cases d with
    | handed _ => simp only [State.key,hsrc]
    | asked _ _ => simp only [State.key,hsp]
    | arrival _ => rfl
    | timer _ => rfl
  have h0 : (σ.states w la n).handedNext = b ∧
      earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due = some (.handed b) :=
    Classical.choose_spec (unifiedTightSolution_exists_handed_step dep la c hk (θ,ω) la b)
  rw [hkey,hs] at h0
  have hn : handoverStep dep la c hk (θ,ω') b = n := by
    refine (handoverStep_eq dep la c hk b _ n).mpr ⟨h0.1,?_⟩
    change (σ.states w' la (n+1)).handedNext = _
    rw [CodedSolution.states, CodedState.step, h0.2]
  unfold σ w w' at hs
  unfold originalIndex handoverBatch senderAt tightHostStateAt at hi ⊢
  rw [hn]
  unfold n at hs ⊢
  dsimp only at hi
  rw [hs,hsrc,hclk,htgt] at hi
  exact hi

end Index

section Environment
open PathSample

private theorem inputs_unaffected (dep : Deployment H R) (i j : H) (q : ℕ)
    (θ : HyperSpace H R) {ω ω' : DynSpace H R}
    (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe i j q d → ω d = ω' d)
    (t : Time) : lossInputsAt dep (θ,ω) i j t = lossInputsAt dep (θ,ω') i j t := by
  have he (d : DynCoord H R) (h : ¬ isLinkPktCoordGe i j q d) :
      extractDyn ω d = extractDyn ω' d := by unfold extractDyn; rw [heq d h]
  have hh : hostPaused (extractHyper θ) (extractDyn ω) i =
      hostPaused (extractHyper θ) (extractDyn ω') i := by
    funext s; unfold hostPaused; simp only [he (.hostPauseCells i _ _) id]
  have hl : linkPaused (extractHyper θ) (extractDyn ω) i j =
      linkPaused (extractHyper θ) (extractDyn ω') i j := by
    funext s; unfold linkPaused; simp only [he (.linkPauseCells i j _ _) id]
  have hm : mediumStorm (extractHyper θ) (extractDyn ω) i =
      mediumStorm (extractHyper θ) (extractDyn ω') i := by
    funext s; unfold mediumStorm; simp only [he (.hostStormCells i _ _) id]
  have hc : channelStorm (extractHyper θ) (extractDyn ω) =
      channelStorm (extractHyper θ) (extractDyn ω') := by
    funext s; unfold channelStorm; simp only [he (.chStormCells _ _) id]
  have ho : outage (extractHyper θ) (extractDyn ω) i j =
      outage (extractHyper θ) (extractDyn ω') i j := by
    funext s; unfold outage; simp only [he (.outageCells i j _ _) id]
  have hs : stormLoss (extractHyper θ) (extractDyn ω) i j =
      stormLoss (extractHyper θ) (extractDyn ω') i j := by
    funext s; unfold stormLoss; simp only [he (.stormLossCells i j _ _) id]
  simp only [lossInputsAt, released, channelTime, leaves, baseSplit,
    he (.pairSplitG _) id, hh,hl,hm,hc,ho,hs]
  rfl

private theorem inputs_valid (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H) (s : Time) :
    let x := lossInputsAt dep p i j s
    x.mac ∈ Set.Icc (0 : ℝ) 1 ∧ x.drop ∈ Set.Icc (0 : ℝ) 1 := by
  have hm (a : ℝ) : (3/5 * sigmoid a)^5 ∈ Set.Icc (0 : ℝ) 1 := by
    have hp := mul_nonneg (show (0 : ℝ) ≤ 3/5 by norm_num) (sigmoid_pos a).le
    exact ⟨pow_nonneg hp _,pow_le_one₀ hp (by linarith only [sigmoid_lt_one a])⟩
  exact ⟨hm _,(sigmoid_pos _).le,(sigmoid_lt_one _).le⟩

end Environment

section Slot
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b q : ℕ) (T : Time)

private def selected (p : UnifiedSpace H R) : Prop :=
  dep.host r ≠ dep.sender ∧ (unifiedWorld dep p).source.handed b < T ∧
    originalIndex dep la c hk p r b = some q

private def slotLoss (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if selected dep la c hk r b q T p then
    if (lossAtSend dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b) q).isSome then 1 else 0
  else 0

omit [Fintype H] in
private theorem measurable_noDelivery {Ω : Type} [MeasurableSpace Ω] {w : Ω → World H R}
    (hw : Adaptive.Unified.MeasurableWorld dep w) :
    MeasurableSet {p | (w p).network.deliver dep.sender (dep.host r) ((w p).source.handed b) q = none} := by
  have hd := (hw.deliver dep.sender (dep.host r)).comp
    ((measurable_id.prodMk (hw.handed b)).prodMk (measurable_const (a := q)))
  refine (measurableSet_option_isSome hd).compl.congr ?_
  ext p
  simp [Option.isSome_iff_ne_none]

private theorem measurable_slotLoss :
    Measurable (slotLoss dep la c hk r b q T) := by
  have hw := unifiedWorld_measurableWorld dep
  have hsel : MeasurableSet {p | selected dep la c hk r b q T p} :=
    (MeasurableSet.const _).inter ((measurableSet_lt (hw.handed b) measurable_const).inter
      (measurableSet_eq_fun (measurable_originalIndex dep la c hk r b) measurable_const))
  have hl : MeasurableSet {p | (lossAtSend dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b) q).isSome} := by
    have he (p : UnifiedSpace H R) (s : Time) :
        (lossAtSend dep p dep.sender (dep.host r) s q).isSome ↔
        (unifiedWorld dep p).network.deliver dep.sender (dep.host r) s q = none := by
      rw [Option.isSome_iff_ne_none, ne_eq, lossAtSend_none, not_not]
      change _ ↔ PathSample.delivery _ _ _ _ _ _ _ = _
      rw [PathSample.delivery]
      split
      next h => exact iff_of_true h rfl
      next h => exact iff_of_false h (by nofun)
    simp_rw [he]
    exact measurable_noDelivery dep r b q hw
  exact Measurable.ite hsel (Measurable.ite hl measurable_const measurable_const) measurable_const

private theorem refresh_slot (p : UnifiedSpace H R) (u v : ℝ) :
    let i := dep.sender
    let j := dep.host r
    let x := lossInputsAt dep p i j ((unifiedWorld dep p).source.handed b)
    slotLoss dep la c hk r b q T (refresh (.pktDropU i j q) (refresh (.pktMacU i j q) p u) v) =
      if selected dep la c hk r b q T p then
        if (x.sample u v).isSome then 1 else 0
      else 0 := by
  intro i j x
  let ω' : DynSpace H R := Function.update (Function.update p.2 (.pktMacU i j q) u) (.pktDropU i j q) v
  have heq (d : DynCoord H R) (hd : ¬ isLinkPktCoordGe i j q d) : p.2 d = ω' d := by
    have hm : d ≠ .pktMacU i j q := by rintro rfl; exact hd ⟨rfl,rfl,le_rfl⟩
    have hv : d ≠ .pktDropU i j q := by rintro rfl; exact hd ⟨rfl,rfl,le_rfl⟩
    unfold ω'
    rw [Function.update_of_ne hv, Function.update_of_ne hm]
  have hsrc : (unifiedWorld dep p).source = (unifiedWorld dep (p.1,ω')).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 i j q heq).2.1
  have hi : originalIndex dep la c hk p r b = some q ↔
      originalIndex dep la c hk (p.1,ω') r b = some q :=
    ⟨index_unaffected dep la c hk r b _ q heq,
      index_unaffected dep la c hk r b _ q (fun d hd => (heq d hd).symm)⟩
  have hsel : selected dep la c hk r b q T (p.1,ω') ↔ selected dep la c hk r b q T p := by
    unfold selected
    rw [hsrc,hi]
  have hinput : lossInputsAt dep (p.1,ω') i j ((unifiedWorld dep (p.1,ω')).source.handed b) = x := by
    rw [← hsrc]
    exact (inputs_unaffected dep i j q p.1 heq _).symm
  have hmu : ω' (.pktMacU i j q) = u := by
    unfold ω'
    rw [Function.update_of_ne (by nofun), Function.update_self]
  have hdv : ω' (.pktDropU i j q) = v := Function.update_self ..
  change slotLoss dep la c hk r b q T (p.1,ω') = _
  unfold slotLoss lossAtSend
  dsimp only
  rw [if_congr hsel rfl rfl, hinput]
  unfold i j at hmu hdv
  simp only [hmu, hdv]

private def slotRisk (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if selected dep la c hk r b q T p then
    ENNReal.ofReal (lossInputsAt dep p dep.sender (dep.host r)
      ((unifiedWorld dep p).source.handed b)).risk
  else 0

private theorem slotRisk_eq :
    slotRisk dep la c hk r b q T = avg (.pktMacU dep.sender (dep.host r) q)
      (avg (.pktDropU dep.sender (dep.host r) q) (slotLoss dep la c hk r b q T)) := by
  funext p
  let i := dep.sender
  let j := dep.host r
  let s := (unifiedWorld dep p).source.handed b
  let x := lossInputsAt dep p i j s
  change _ = ∫⁻ u, ∫⁻ v, slotLoss dep la c hk r b q T
    (refresh (.pktDropU i j q) (refresh (.pktMacU i j q) p u) v) ∂unitUniform ∂unitUniform
  unfold i j
  have he := refresh_slot dep la c hk r b q T p
  dsimp only at he
  simp_rw [he]
  unfold slotRisk
  split
  · exact (sample_avg x (inputs_valid dep p i j s).1 (inputs_valid dep p i j s).2).symm
  · simp

private theorem measurable_slotRisk :
    Measurable (slotRisk dep la c hk r b q T) := by
  rw [slotRisk_eq]
  exact measurable_avg _ (measurable_avg _ (measurable_slotLoss ..))

private theorem lintegral_slotLoss :
    ∫⁻ p, slotLoss dep la c hk r b q T p ∂unifiedMeasure =
      ∫⁻ p, slotRisk dep la c hk r b q T p ∂unifiedMeasure := by
  rw [slotRisk_eq, lintegral_avg _ (measurable_avg _ (measurable_slotLoss ..)),
    lintegral_avg _ (measurable_slotLoss ..)]

end Slot

section Exposure
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ) (T : Time)

/-- Every original lost on the wire, even when the handover itself
was already late. Exclude local capture and unsent originals. -/
def originalLost (p : UnifiedSpace H R) : Bool :=
  if dep.host r = dep.sender then false else
    (originalIndex dep la c hk p r b).any fun q =>
      (lossAtSend dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) q).isSome

/-- No ordinal or per-packet draw appears in the risk. Only the emission
decision depends on the algorithm, and the timing is the physical handover. -/
def originalRisk (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    if (originalIndex dep la c hk p r b).isSome then
      ENNReal.ofReal (lossInputsAt dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b)).risk
    else 0

private theorem sum_slotLoss (p : UnifiedSpace H R) :
    (∑' q, slotLoss dep la c hk r b q T p) =
      if b ∈ handoversBefore dep p T then ((originalLost dep la c hk r b p).toNat : ℝ≥0∞)
      else 0 := by
  simp only [mem_handoversBefore]
  by_cases hr : dep.host r = dep.sender
  · simp [slotLoss,selected,originalLost,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [slotLoss,selected,originalLost,hr,h]
  | some q =>
    rw [tsum_eq_single q (fun k hk' => by simp [slotLoss,selected,h,Ne.symm hk'])]
    simp only [slotLoss,selected,originalLost,hr,h,Option.any_some]
    cases (lossAtSend dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) q).isSome <;>
      simp [hr]
    split_ifs <;> first | rfl | contradiction

private theorem sum_slotRisk (p : UnifiedSpace H R) :
    (∑' q, slotRisk dep la c hk r b q T p) =
      if b ∈ handoversBefore dep p T then originalRisk dep la c hk r b p else 0 := by
  simp only [mem_handoversBefore]
  by_cases hr : dep.host r = dep.sender
  · simp [slotRisk,selected,originalRisk,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [slotRisk,selected,originalRisk,hr,h]
  | some q =>
    rw [tsum_eq_single q (fun k hk' => by simp [slotRisk,selected,h,Ne.symm hk'])]
    simp [slotRisk,selected,originalRisk,hr,h]
    split_ifs <;> first | rfl | contradiction

/-- Original packet loss is integrated at the actual adaptive ordinal,
for any source block and any horizon, under the full joint prior. -/
theorem lintegral_originalLost :
    (∫⁻ p, if b ∈ handoversBefore dep p T then ((originalLost dep la c hk r b p).toNat : ℝ≥0∞)
      else 0 ∂unifiedMeasure) =
    ∫⁻ p, if b ∈ handoversBefore dep p T then originalRisk dep la c hk r b p else 0 ∂unifiedMeasure := by
  simp_rw [← sum_slotLoss, ← sum_slotRisk]
  rw [lintegral_tsum (fun q => (measurable_slotLoss dep la c hk r b q T).aemeasurable),
    lintegral_tsum (fun q => (measurable_slotRisk dep la c hk r b q T).aemeasurable)]
  exact tsum_congr fun q => lintegral_slotLoss dep la c hk r b q T

omit [DecidableEq H] [Fintype H] in
private theorem sum_handed (f : ℕ → UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :
    (∑ b ∈ handoversBefore dep p T, f b p) =
      ∑' b, if b ∈ handoversBefore dep p T then f b p else 0 := by
  rw [tsum_eq_sum (s := handoversBefore dep p T) fun _ hb => ite_eq_right hb]
  exact sum_congr rfl fun _ hb => (ite_eq_left hb).symm

def lostFrames (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (originalLost dep la c hk r b p).toNat

def riskFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, originalRisk dep la c hk r b p

private theorem lostFrames_eq (p : UnifiedSpace H R) :
    (lostFrames dep la c hk r T p : ℝ≥0∞) = (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' q, slotLoss dep la c hk r b q T p := by
  simp_rw [lostFrames, Nat.cast_mul, Nat.cast_sum, sum_slotLoss]
  rw [sum_handed dep T (fun b p => ((originalLost dep la c hk r b p).toNat : ℝ≥0∞))]

private theorem riskFrames_eq (p : UnifiedSpace H R) :
    riskFrames dep la c hk r T p = (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' q, slotRisk dep la c hk r b q T p := by
  simp_rw [riskFrames, sum_slotRisk]
  rw [sum_handed dep T (originalRisk dep la c hk r)]

theorem measurable_lostFrames :
    Measurable fun p => (lostFrames dep la c hk r T p : ℝ≥0∞) := by
  simp_rw [lostFrames_eq]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ => measurable_slotLoss ..)

theorem measurable_riskFrames : Measurable (riskFrames dep la c hk r T) := by
  rw [funext (riskFrames_eq dep la c hk r T)]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ => measurable_slotRisk ..)

theorem lintegral_lostFrames :
    ∫⁻ p, (lostFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure =
      ∫⁻ p, riskFrames dep la c hk r T p ∂unifiedMeasure := by
  simp_rw [lostFrames_eq, riskFrames_eq]
  have hl (b : ℕ) : Measurable fun p => ∑' q, slotLoss dep la c hk r b q T p :=
    Measurable.tsum fun q => measurable_slotLoss dep la c hk r b q T
  have hr (b : ℕ) : Measurable fun p => ∑' q, slotRisk dep la c hk r b q T p :=
    Measurable.tsum fun q => measurable_slotRisk dep la c hk r b q T
  rw [lintegral_const_mul _ (Measurable.tsum (L := .unconditional ℕ) hl), lintegral_const_mul _ (Measurable.tsum (L := .unconditional ℕ) hr),
    lintegral_tsum (fun b => (hl b).aemeasurable), lintegral_tsum (fun b => (hr b).aemeasurable)]
  congr 1
  refine tsum_congr fun b => ?_
  simp_rw [sum_slotLoss,sum_slotRisk]
  exact lintegral_originalLost dep la c hk r b T

/-- The same charge at every retained remote handover. This depends on
the physical path alone, independently of the controller and its history. -/
def handoverRisk (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    if (unifiedWorld dep p).source.kept b then
      ENNReal.ofReal (lossInputsAt dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b)).risk
    else 0

omit [Fintype H] in
private theorem no_frames_no_sends (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now reported : ℝ) :
    (stepHost cfg tp h st ⟨now,.handed [] reported⟩).2.sends = [] := by
  have he : (stepHanded cfg tp h st now [] reported).audio = [] := by
    simp [stepHanded]
  have hc : (stepHanded cfg tp h st now [] reported).ctrl = [] := rfl
  simp only [stepHost,he,hc,ite_self,List.map_nil,List.append_nil]
  rfl

private theorem originalIndex_none (p : UnifiedSpace H R)
    (h : (unifiedWorld dep p).source.kept b = false) :
    originalIndex dep la c hk p r b = none := by
  have he : handoverBatch dep la c hk p b = [] := by
    simp only [handoverBatch,CaptureDevice.brings,h,Bool.false_eq_true,↓reduceIte,List.map_nil]
    exact no_frames_no_sends ..
  simp only [originalIndex,he,systematicIndex]

theorem originalRisk_le_handoverRisk (p : UnifiedSpace H R) :
    originalRisk dep la c hk r b p ≤ handoverRisk dep r b p := by
  unfold originalRisk handoverRisk
  cases h : (unifiedWorld dep p).source.kept b
  · simp [originalIndex_none dep la c hk r b p h]
  · split_ifs <;> first | exact le_rfl | exact bot_le | contradiction

theorem originalRisk_of_budget (hb : tightFreshAudioBudgetOk dep la c kn) (p : UnifiedSpace H R) :
    originalRisk dep la c hk r b p = handoverRisk dep r b p := by
  unfold originalRisk handoverRisk
  by_cases hr : dep.host r = dep.sender
  · simp only [hr,↓reduceIte]
  cases h : (unifiedWorld dep p).source.kept b
  · simp [originalIndex_none dep la c hk r b p h]
  · simp [originalIndex_of_budget dep la c hk p r b hb hr h]

/-- The physical term is an upper bound on *sent packet losses* for
all bandwidth budgets. Throttling still has a separate cost in otherLateFrames. -/
theorem lintegral_lostFrames_le_handoverRisk :
    ∫⁻ p, (lostFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure ≤
      ∫⁻ p, (AlgConfig.ofDeployment dep).capBlock *
        ∑ b ∈ handoversBefore dep p T, handoverRisk dep r b p ∂unifiedMeasure := by
  rw [lintegral_lostFrames]
  exact lintegral_mono fun p => mul_le_mul_right
    (sum_le_sum fun b _ => originalRisk_le_handoverRisk dep la c hk r b p) _

/-- In the explicit fresh-audio budget region the purely physical
expression is exact. The equality integrates over the entire prior. -/
theorem lintegral_lostFrames_of_budget (hb : tightFreshAudioBudgetOk dep la c kn) :
    ∫⁻ p, (lostFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure =
      ∫⁻ p, (AlgConfig.ofDeployment dep).capBlock *
        ∑ b ∈ handoversBefore dep p T, handoverRisk dep r b p ∂unifiedMeasure := by
  rw [lintegral_lostFrames]
  simp only [riskFrames,originalRisk_of_budget dep la c hk r _ hb]

end Exposure

section Accounting
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (T : Time) (p : UnifiedSpace H R)

/-- A missing original is a failure even when an earlier source failure
takes precedence in the cause table. -/
private theorem originalLost_failed (b : ℕ) (level : ℝ)
    (h : originalLost dep la c hk r b p) :
    (originalFailure dep la c hk p r b level).isSome := by
  unfold originalLost at h
  split at h
  · contradiction
  next hr =>
    cases hi : originalIndex dep la c hk p r b with
    | none => simp [hi] at h
    | some q =>
      simp only [hi,Option.any_some] at h
      obtain ⟨why,hw⟩ := Option.isSome_iff_exists.mp h
      have hp : originalPath dep la c hk p r b = .lost why := by
        simp only [originalPath,hr,hi,channelPacket,hw,↓reduceIte]
      simp only [originalFailure, Adaptive.UnifiedTightPhysicalKernel.failure, hp]
      split_ifs <;> rfl

def lateFrames : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (physicalLate dep la c hk p r b
      (physicalPrice dep la c hk p r b)).toNat

/-- Credit a lost original only with a timely authorized copy or enough
timely distinct symbols. The future schedule can depend on this loss. -/
def repairedLossFrames : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (originalLost dep la c hk r b p &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat

def otherLateFrames : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (!originalLost dep la c hk r b p &&
      physicalLate dep la c hk p r b (physicalPrice dep la c hk p r b)).toNat

theorem lateFrames_balance :
    lateFrames dep la c hk r T p + repairedLossFrames dep la c hk r T p =
      lostFrames dep la c hk r T p + otherLateFrames dep la c hk r T p := by
  unfold lateFrames repairedLossFrames lostFrames otherLateFrames
  rw [← Nat.mul_add, ← Nat.mul_add, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun b _ => ?_)
  cases h : originalLost dep la c hk r b p
  · simp
  · have he := originalLost_failed dep la c hk r p b (physicalPrice dep la c hk p r b) h
    simp only [physicalLate,he]
    cases (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;> rfl

def playbackMaximum : ℕ :=
  physicalMaximum dep la c hk p r (handoversBefore dep p T)
    (range (Nat.find (unifiedWorld_output_exists dep p T r)))

/-- Replace residual late blocks by their playback charge, retaining both
sides of the adjustment so that no credit disappears on taking means. -/
def playbackDebit : ℕ :=
  otherLateFrames dep la c hk r T p +
    (playbackMaximum dep la c hk r T p - lateFrames dep la c hk r T p)

def playbackCredit : ℕ :=
  repairedLossFrames dep la c hk r T p +
    (lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)

theorem playback_balance :
    playbackMaximum dep la c hk r T p + playbackCredit dep la c hk r T p =
      lostFrames dep la c hk r T p + playbackDebit dep la c hk r T p := by
  have h := lateFrames_balance dep la c hk r T p
  unfold playbackDebit playbackCredit
  omega

omit [Fintype H] in
private theorem handovers_card_le :
    (handoversBefore dep p T).card ≤ ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  let src := (unifiedWorld dep p).source
  rw [← card_range ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊]
  apply card_le_card
  intro b hb
  have hcap : src.capture b ≤ src.handed b := by
    refine le_trans (src.capture_strictMono.monotone ?_) (src.handed_after b)
    exact Nat.le_sub_one_of_lt (src.first_strictMono.id_le (b+1))
  have hlt := Adaptive.Unified.unifiedWorld_capture_lt_bound dep p
    (hcap.trans_lt ((mem_handoversBefore dep p T b).mp hb))
  exact mem_range.mpr (Nat.cast_lt.mp (hlt.trans_le (Nat.le_ceil _)))

private theorem credit_le :
    playbackCredit dep la c hk r T p ≤
      2 * (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  have h (f : ℕ → Bool) : (AlgConfig.ofDeployment dep).capBlock *
      (∑ b ∈ handoversBefore dep p T, (f b).toNat) ≤
      (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
    refine Nat.mul_le_mul_left _ (le_trans ?_ (handovers_card_le dep T p))
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (sum_le_sum fun b (_ : b ∈ handoversBefore dep p T) => Bool.toNat_le (f b))
  unfold playbackCredit repairedLossFrames lateFrames
  rw [mul_assoc, two_mul]
  exact Nat.add_le_add (h _) (le_trans (Nat.sub_le _ _) (h _))

end Accounting

section Prior
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (T : Time)

omit [DecidableEq H] [Fintype H] in
private def roomMean (f : Fin R → UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, f r p

omit [DecidableEq H] [Fintype H] in
private theorem mean_add (f g : Fin R → UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :
    roomMean f p + roomMean g p = roomMean (fun r p => f r p + g r p) p := by
  rw [roomMean,roomMean,roomMean,sum_add_distrib,mul_add]

omit [DecidableEq H] [Fintype H] in
private theorem lintegral_mean {f : Fin R → UnifiedSpace H R → ℝ≥0∞} (hf : ∀ r, Measurable (f r)) :
    ∫⁻ p, roomMean f p ∂unifiedMeasure =
      (R : ℝ≥0∞)⁻¹ * ∑ r, ∫⁻ p, f r p ∂unifiedMeasure := by
  unfold roomMean
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hf r),
    lintegral_finsetSum _ fun r _ => hf r]

private theorem credit_finite :
    (∫⁻ p, roomMean (fun r p => ↑(playbackCredit dep la c hk r T p)) p ∂unifiedMeasure) ≠ ⊤ := by
  let N := 2 * (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊
  suffices (∫⁻ p, roomMean (fun r p => ↑(playbackCredit dep la c hk r T p)) p ∂unifiedMeasure) ≤
      ∫⁻ _ : UnifiedSpace H R, (N : ℝ≥0∞) ∂unifiedMeasure by
    exact (this.trans_lt (lintegral_const_lt_top (ENNReal.natCast_ne_top _))).ne
  refine lintegral_mono fun p => ?_
  calc
    _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _ : Fin R, (N : ℝ≥0∞) := mul_le_mul_right
      (sum_le_sum fun r _ => Nat.cast_le.mpr (credit_le dep la c hk r T p)) _
    _ ≤ (N : ℝ≥0∞) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le

/-- Unconditional expected charge through time T. The first term has
already integrated out both packet uniforms at each selected ordinal.
The two playback adjustments and the repair credit use the joint law. -/
def averagedPacketCharge : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * (∑ r, ∫⁻ p, riskFrames dep la c hk r T p ∂unifiedMeasure) +
  (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (playbackDebit dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure) -
  (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (playbackCredit dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure)

theorem playback_le_averagedPacketCharge :
    (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (playbackMaximum dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure)
      ≤ averagedPacketCharge dep la c hk T := by
  let f := fun r p => (playbackMaximum dep la c hk r T p : ℝ≥0∞)
  let g := fun r p => (playbackCredit dep la c hk r T p : ℝ≥0∞)
  let l := fun r p => (lostFrames dep la c hk r T p : ℝ≥0∞)
  let d := fun r p => (playbackDebit dep la c hk r T p : ℝ≥0∞)
  have hl (r) : Measurable (l r) := measurable_lostFrames dep la c hk r T
  have hm : Measurable (roomMean l) := measurable_const.mul (Finset.measurable_sum _ fun r _ => hl r)
  have hb (p) : roomMean f p + roomMean g p = roomMean l p + roomMean d p := by
    rw [mean_add,mean_add]
    refine congrArg (_ * ·) (sum_congr rfl fun r _ => ?_)
    dsimp only [f,g,l,d]
    rw [← Nat.cast_add, playback_balance, Nat.cast_add]
  apply ENNReal.le_sub_of_add_le_right (credit_finite dep la c hk T)
  refine (le_lintegral_add (μ := unifiedMeasure) (roomMean f) (roomMean g)).trans ?_
  simp_rw [hb]
  rw [lintegral_add_left hm, lintegral_mean hl]
  dsimp only [l]
  simp_rw [lintegral_lostFrames]
  exact le_rfl

/-- Full-prior missed frames per speaker per second. No independence
between links, separate times or retries is used. -/
theorem unifiedTightSolution_longRun_missed_averaged :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      longRun (averagedPacketCharge dep la c hk) := by
  refine (unifiedTightSolution_longRun_missed_physical dep la c hk).trans ?_
  unfold physicalRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (playback_le_averagedPacketCharge dep la c hk t) _)

end Prior

end Unisono.Solutions.Tight
