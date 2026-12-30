-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightPhysical
import Unisono.Solutions.Adaptive.UnifiedTightMeasurable
public import Unisono.Solutions.Adaptive.UnifiedTightSyncStop
import Unisono.Solutions.Adaptive.UnifiedPlayoutBound

/-!
# Averaging original losses and first recoveries under adaptive transmission

The controller picks an ordinal using its observation history. Refresh just
that packet's two uniforms. The rest of the network, including the environment
at the random handover time, is unchanged. A later transmission can depend
on this loss. Credit it at the first send that makes recovery possible,
using the actual prefix and the retry mass at its own send time. The original
loss and the recovery are averaged separately under the same full prior.
-/
@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.Streaming.RunMeasurable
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

def redrawCoordinate (c : DynCoord H R) (p : UnifiedSpace H R) (a : c.Val) : UnifiedSpace H R :=
  (p.1, Function.update p.2 c a)

def averageCoordinate (c : DynCoord H R) (f : UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :=
  ∫⁻ a, f (redrawCoordinate c p a) ∂dynCoordLaw c

theorem measurable_avg (c : DynCoord H R) {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    Measurable (averageCoordinate c f) :=
  Measurable.lintegral_prod_right' (hf.comp ((measurable_fst.comp measurable_fst).prodMk
    ((redraw_dyn c).measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))

theorem lintegral_avg (c : DynCoord H R) {f : UnifiedSpace H R → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, averageCoordinate c f p ∂unifiedMeasure = ∫⁻ p, f p ∂unifiedMeasure := by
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

private theorem uniform_Iio {m : ℝ} (hm : m ≤ 1) :
    unitUniform (Set.Iio m) = ENNReal.ofReal m := by
  unfold unitUniform
  rw [cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hs : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio m = Set.Ioo 0 m := by
    ext u
    exact ⟨fun hu => ⟨hu.1.1,hu.2⟩, fun hu => ⟨⟨hu.1,hu.2.trans_le hm⟩,hu.2⟩⟩
  rw [hs, Real.volume_Ioo, sub_zero]

private theorem uniform_if {m : ℝ} (hm : m ≤ 1) (a b : ℝ≥0∞) :
    (∫⁻ u, if u < m then a else b ∂unitUniform) =
      a * ENNReal.ofReal m + b * (1 - ENNReal.ofReal m) := by
  have h := uniform_Iio hm
  change (∫⁻ u, (Set.Iio m).piecewise (fun _ => a) (fun _ => b) u ∂unitUniform) = _
  rw [lintegral_piecewise measurableSet_Iio.nullMeasurableSet, setLIntegral_const, setLIntegral_const,
    prob_compl_eq_one_sub measurableSet_Iio,h]

theorem sample_avg (x : LossInputs ℝ) (hm : x.mac ∈ Set.Icc (0 : ℝ) 1)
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

/-- Connect the evaluator's sufficient message and frame capacities
to the symbolic predicate used by the adaptive sender proof. -/
theorem freshCapacity_iff (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) :
    freshCapacity (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) ↔
      tightFreshAudioBudgetOk dep la c kn := by
  have ht : (sQ 2 1 : ℝ) = 2 := by
    change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2
    norm_num
  simp only [freshCapacity, freshSlots, freshSpan, ceilSlots_eq, ht, maxClockLogRateK_eq,
    tightFreshAudioBudgetOk, tightMaxKeptPerPhysSec, Nat.add_sub_cancel, decide_eq_true_eq,
    capBlock_eq]
  rfl

/-- Under the full-window capacity test a denied copy implies that
recent traffic exceeds the span in messages or payload. -/
theorem spareWindowFits_or_overflow [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) (h : spareWindowFits cfg p) :
    let recent := (assocGet st.log (.audioRetx,dst) []).filter fun x =>
      AlgScalar.lt (sSub now physRateBoundK) x.1
    spareCopy cfg p st dst now ∨ freshSpan cfg < recent.length ∨
      freshSpan cfg * cfg.capBlock < recent.foldl (fun n x => n + x.2) 0 := by
  intro recent
  let used := recent.foldl (fun n x => n + x.2) 0
  refine or_iff_not_imp_right.mpr ?_
  intro small
  obtain ⟨hm,hf⟩ := not_or.mp small
  have hb : 0 < cfg.capBlock := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  obtain ⟨hm',hf'⟩ := lt_min_iff.mp (of_decide_eq_true h)
  change p.arqReserve + p.cacheCap + freshSpan cfg + 1 ≤ p.retxFrames / cfg.capBlock at hf'
  rw [Nat.le_div_iff_mul_le hb, Nat.succ_mul, Nat.add_mul] at hf'
  apply decide_eq_true
  change p.arqReserve + p.cacheCap <
    min (p.retxMsgs - recent.length) ((p.retxFrames - used) / cfg.capBlock)
  refine lt_min (by omega) ?_
  change p.arqReserve + p.cacheCap + 1 ≤ (p.retxFrames - used) / cfg.capBlock
  rw [Nat.le_div_iff_mul_le hb, Nat.succ_mul]
  change ¬ freshSpan cfg * cfg.capBlock < used at hf
  omega

/-- Meeting the spare budget implies that the fresh lane is fully
funded. The retry budgets are the remainders after that reservation. -/
theorem spareWindowFits_fresh (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (h : spareWindowFits (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)) :
    tightFreshAudioBudgetOk dep la c kn := by
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let m := cfg.messages - tp.pingMsgs - tp.pongMsgs - tp.syncMsgs - tp.fbMsgs
  let need := freshReserve (freshSpan cfg) tp.fecK tp.fecParities
  have hm : tp.freshMsgs = min m need := rfl
  have hf : tp.freshFrames = min cfg.frames (tp.freshMsgs * cfg.capBlock) := rfl
  have hc : 0 < cfg.capBlock := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hp : 0 < min tp.retxMsgs (tp.retxFrames / cfg.capBlock) :=
    lt_of_le_of_lt (Nat.zero_le _) (of_decide_eq_true h)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  change 0 < m - tp.freshMsgs at h₁
  have hfull : tp.freshMsgs = need := by omega
  change 1 ≤ (cfg.frames - tp.freshFrames) / cfg.capBlock at h₂
  rw [Nat.le_div_iff_mul_le hc, one_mul] at h₂
  rw [← freshCapacity_iff, freshCapacity, decide_eq_true_eq]
  change need ≤ tp.freshMsgs ∧ need * cfg.capBlock ≤ tp.freshFrames
  rw [hfull] at hf ⊢
  exact ⟨le_rfl, by omega⟩

/-- Audio slots remaining after control traffic, measured in whole blocks. -/
def audioSlots (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) : ℕ :=
  min (cfg.messages - tp.pingMsgs - tp.pongMsgs - tp.syncMsgs - tp.fbMsgs)
    (cfg.frames / cfg.capBlock)

/-- The inversion is exact for the conservative reserve. This is the
largest quota with at most one repair per handover that fits it. -/
theorem parityLimit_spec {span k slots : ℕ} (h : span + 2 ≤ slots) (n : ℕ) :
    n ≤ parityLimit span k slots ↔ n ≤ k ∧ freshReserve span k n ≤ slots := by
  rw [parityLimit, le_min_iff, Nat.le_div_iff_mul_le (show 0 < span / k + 1 from Nat.succ_pos _),
    freshReserve]
  omega

/-- For every topology the two-dimensional budget check reduces to a
single headroom test. At any supported quota the fresh lane is large
enough for all the systematic packets and enabled parity packets. -/
theorem tightFreshAudioBudgetOk_iff_slots (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    tightFreshAudioBudgetOk dep la c kn ∧ n ≤ tp.fecParities ↔
      n ≤ tp.fecK ∧ freshReserve (freshSpan cfg) tp.fecK n ≤ audioSlots cfg tp := by
  intro cfg tp
  let span := freshSpan cfg
  let slots := audioSlots cfg tp
  let m := cfg.messages - tp.pingMsgs - tp.pongMsgs - tp.syncMsgs - tp.fbMsgs
  let need := freshReserve span tp.fecK tp.fecParities
  have he : tp.fecParities = parityLimit span tp.fecK slots := rfl
  have hm : tp.freshMsgs = min m need := rfl
  have hf : tp.freshFrames = min cfg.frames (tp.freshMsgs * cfg.capBlock) := rfl
  have hc : 0 < cfg.capBlock := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hbudget : tightFreshAudioBudgetOk dep la c kn ↔ need ≤ slots := by
    rw [← freshCapacity_iff, freshCapacity, decide_eq_true_eq]
    change need ≤ tp.freshMsgs ∧ need * cfg.capBlock ≤ tp.freshFrames ↔
      need ≤ min m (cfg.frames / cfg.capBlock)
    rw [hf, hm, le_min_iff, le_min_iff, le_min_iff, Nat.le_div_iff_mul_le hc]
    exact ⟨fun h => ⟨h.1.1,h.2.1⟩, fun h => ⟨⟨h.1,le_rfl⟩,h.2,
      Nat.mul_le_mul_right _ (le_min h.1 le_rfl)⟩⟩
  rw [hbudget, he]
  constructor
  · rintro ⟨h,hn⟩
    have h0 : span + 2 ≤ slots := le_trans (by unfold need freshReserve; omega) h
    exact (parityLimit_spec h0 n).mp hn
  · intro h
    have h0 : span + 2 ≤ slots := le_trans (by unfold freshReserve; omega) h.2
    exact ⟨((parityLimit_spec h0 tp.fecParities).mp he.le).2, (parityLimit_spec h0 n).mpr h⟩

private theorem insertNat_spec (x : ℕ) {xs : List ℕ} (h : xs.Pairwise (· < ·)) :
    (insertNat x xs).Pairwise (· < ·) ∧ (insertNat x xs).toFinset = insert x xs.toFinset := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.pairwise_cons.mp h
    rw [insertNat]
    split
    next hxy =>
      refine ⟨List.pairwise_cons.mpr ⟨?_,h⟩,List.toFinset_cons⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      exact hxy.trans (hy z hz)
    split
    next hxy =>
      obtain rfl := beq_iff_eq.mp hxy
      exact ⟨h,by simp⟩
    next hxy =>
      obtain ⟨hp,he⟩ := ih hys
      refine ⟨List.pairwise_cons.mpr ⟨?_,hp⟩,by rw [List.toFinset_cons,he,List.toFinset_cons,
        Finset.insert_comm]⟩
      intro z hz
      rw [← List.mem_toFinset,he,Finset.mem_insert,List.mem_toFinset] at hz
      rcases hz with rfl | hz
      · rw [beq_iff_eq] at hxy
        omega
      exact hy z hz

private theorem sortDedupNat_spec (xs : List ℕ) :
    (sortDedupNat xs).Pairwise (· < ·) ∧ (sortDedupNat xs).toFinset = xs.toFinset := by
  induction xs using List.reverseRecOn with
  | nil => simp [sortDedupNat]
  | append_singleton xs x ih =>
    have he : sortDedupNat (xs ++ [x]) = insertNat x (sortDedupNat xs) := by
      rw [sortDedupNat,List.foldl_append]; rfl
    rw [he]
    obtain ⟨hs,hf⟩ := insertNat_spec x ih.1
    exact ⟨hs,by rw [hf,ih.2]; ext; simp⟩

/-- A single receive step enumerates at most one grace window of new IDs. -/
theorem liveBlockRange_length (grace start top : ℕ) :
    (liveBlockRange grace start top).length ≤ grace := by
  rw [liveBlockRange, List.length_range']
  omega

private theorem mem_liveBlockRange (grace start top b : ℕ) :
    b ∈ liveBlockRange grace start top ↔ start ≤ b ∧ b ≤ top ∧ top < b + grace := by
  rw [liveBlockRange, List.mem_range'_1]
  omega

/-- Old requests survive until their deadline or delivery. A parity packet
can close a hole in either the retained or the newly exposed interval. -/
theorem receiveGaps_mem (grace start top b : ℕ) (previous brought : List ℕ) :
    b ∈ (receiveGaps grace start top previous brought).2.2 ↔
      (b ∈ previous ∨ start ≤ b ∧ b ≤ top) ∧ b ∉ brought ∧ top < b + grace := by
  simp only [receiveGaps, List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, mem_liveBlockRange]
  tauto

/-- The addition to each fresh loss counter counts exactly the undelivered
IDs that aged out. A carried block inside a long outage is credited once. -/
theorem receiveGaps_losses (grace start top capBlock : ℕ) (previous frames : List ℕ)
    (hp : previous.Nodup) :
    let bs := extractBroughtBlocks capBlock frames
    (receiveGaps grace start top previous bs).2.1 =
      ((previous.toFinset.filter fun b => b + grace ≤ top) \ bs.toFinset).card +
      (Ico start (top + 1 - grace) \ bs.toFinset).card := by
  intro bs
  have hd : bs.Nodup := by
    unfold bs extractBroughtBlocks
    exact (sortDedupNat_spec _).1.imp (fun h => ne_of_lt h)
  let cut := max start (top + 1 - grace)
  let old := (previous.filter fun b => !(bs.contains b)).filter fun b => decide (b + grace ≤ top)
  let arr := bs.filter fun b => decide (start ≤ b ∧ b < cut)
  have ho : old.toFinset = (previous.toFinset.filter fun b => b + grace ≤ top) \ bs.toFinset := by
    ext b
    simp only [old, List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have ha : arr.toFinset = bs.toFinset ∩ Ico start (top + 1 - grace) := by
    ext b
    simp only [arr, cut, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_inter, mem_Ico]
    exact and_congr_right fun _ => by omega
  change old.length + (cut - start - arr.length) = _
  rw [← ho, List.toFinset_card_of_nodup ((hp.filter _).filter _), card_sdiff, Nat.card_Ico,
    ← ha, List.toFinset_card_of_nodup (hd.filter _),
    show cut - start = top + 1 - grace - start by unfold cut; omega]

private def GapWindow (grace nextId : ℕ) (ids : List ℕ) : Prop :=
  ids.Pairwise (· < ·) ∧ ∀ b ∈ ids, nextId - grace ≤ b ∧ b < nextId

private theorem receiveGaps_window {grace start top : ℕ} {previous : List ℕ}
    (h : GapWindow grace start previous) (ht : start ≤ top + 1) (bs : List ℕ) :
    GapWindow grace (top + 1) (receiveGaps grace start top previous bs).2.2 := by
  constructor
  · refine List.pairwise_append.mpr ⟨(h.1.filter _).filter _, ?_, ?_⟩
    · exact (List.pairwise_lt_range' 1 (by decide)).filter _
    · intro i hi j hj
      have hi' := (h.2 i (List.mem_filter.mp (List.mem_filter.mp hi).1).1).2
      have hj' := ((mem_liveBlockRange _ _ _ _).mp (List.mem_filter.mp hj).1).1
      exact hi'.trans_le hj'
  · intro b hb
    obtain ⟨ho, _, hd⟩ := (receiveGaps_mem ..).mp hb
    rcases ho with ho | ho
    · have := (h.2 b ho).2
      omega
    · omega

private theorem GapWindow.length_le {grace nextId : ℕ} {ids : List ℕ}
    (h : GapWindow grace nextId ids) : ids.length ≤ grace := by
  have hs : ids.toFinset ⊆ Ico (nextId - grace) nextId :=
    fun b hb => mem_Ico.mpr (h.2 b (List.mem_toFinset.mp hb))
  have hn : ids.Nodup := h.1.imp (fun hj => ne_of_lt hj)
  have hc := card_le_card hs
  rw [List.toFinset_card_of_nodup hn, Nat.card_Ico] at hc
  omega

section Receiver
variable {K : Type} [WorldScalar K] [DecidableEq H]

private def receiverWindow (p : DerivedParams K) (st : AlgState H R K) : Prop :=
  GapWindow p.grace ((st.rxMax.map (· + 1)).getD 0) st.missing

private theorem receiveAudio_window (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (hst : receiverWindow p st) (now : K) (seq first : ℕ)
    (capRead tgtLat : K) (brought : List ℕ) :
    receiverWindow p (receiveAudio cfg p h st now seq first capRead tgtLat brought).1 := by
  let bs := extractBroughtBlocks cfg.capBlock brought
  let mx := bs.foldl max seq
  let top := max mx (st.rxMax.getD mx)
  have ht : (st.rxMax.map (· + 1)).getD 0 ≤ top + 1 := by
    unfold top
    cases st.rxMax with
    | none => exact Nat.zero_le _
    | some n => exact Nat.succ_le_succ (le_max_right mx n)
  exact receiveGaps_window hst ht bs

variable [WorldPrior K]

private theorem stepHost_window (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (st : AlgState H R K) (hst : receiverWindow p st) (e : AlgEvent H R K) :
    receiverWindow p (stepHost cfg p h st e).1 := by
  rcases e with ⟨now, obs⟩
  cases obs with
  | handed | asked => exact hst
  | timer =>
    dsimp only [stepHost, stepTimer]
    split <;> exact hst
  | received origin contents brought stamp =>
    cases contents with
    | ping | sync | feedback =>
      dsimp only [stepHost, stepReceived]
      split <;> exact hst
    | pong t1 t2 t3 =>
      dsimp only [stepHost, stepReceived]
      by_cases hh : h = cfg.sender
      · rw [ite_eq_left hh]
        cases (updatePeerSync p.knobs p.syncSlopeCap now t1 t2 t3 stamp
          (assocGet st.peerSync origin PeerSyncState.empty)).2 <;> exact hst
      · rw [ite_eq_right hh]
        split <;> exact hst
    | audio seq first capRead tgtLat fresh info =>
      dsimp only [stepHost, stepReceived]
      split
      · exact hst
      · exact receiveAudio_window cfg p h
          (applySync p.knobs now { st with held := addHeldFrames cfg.capBlock p.cacheCap st.held brought }
            info) hst now seq first capRead tgtLat brought

/-- All causal observation histories, including arbitrary outages and reordering.
Both scalar implementations store at most one grace window of distinct requests. -/
theorem runHostStep_missing (cfg : AlgConfig H R K) (p : DerivedParams K) (h : H)
    (view : List (AlgEvent H R K)) :
    let ids := (runHostStep cfg p h view).1.missing
    ids.Pairwise (· < ·) ∧ ids.length ≤ p.grace := by
  have hw : receiverWindow p (runHostStep cfg p h view).1 := by
    induction view using List.reverseRecOn with
    | nil => exact ⟨List.Pairwise.nil, fun _ hb => by cases hb⟩
    | append_singleton xs x ih =>
      rw [runHostStep, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact stepHost_window cfg p h _ ih x
  exact ⟨hw.1, GapWindow.length_le hw⟩

end Receiver

private def groupCount (k : ℕ) (xs : List ℕ) (g : ℕ) :=
  (xs.toFinset.filter fun b => b / k = g).card

/-- The running count is exact for any possible continuation of the sorted
report. The running maximum bounds each group, with the converse as well. -/
private theorem demand_scan (k : ℕ) {xs : List ℕ} (hs : xs.Pairwise (· < ·)) :
    let a := xs.foldl (groupDemandStep k) (0,0,0)
    (∀ y, (∀ z ∈ xs, z ≤ y) →
      groupCount k xs (y/k) = if y/k = a.1 then a.2.1 else 0) ∧
    (∀ n, a.2.2 ≤ n ↔ ∀ g, groupCount k xs g ≤ n) := by
  induction xs using List.reverseRecOn with
  | nil => simp [groupCount]
  | append_singleton xs x ih =>
    obtain ⟨hxs,_,hlt⟩ := List.pairwise_append.mp hs
    have hlt' (z) (hz : z ∈ xs) : z < x := hlt z hz x (List.mem_singleton_self _)
    let a := xs.foldl (groupDemandStep k) (0,0,0)
    let t := groupCount k xs (x/k) + 1
    obtain ⟨hrun,hpeak⟩ := ih hxs
    have ht : groupDemandStep k a x = (x/k,t,max a.2.2 t) := by
      have ha : groupCount k xs (x/k) = if x/k = a.1 then a.2.1 else 0 :=
        hrun x fun z hz => (hlt' z hz).le
      simp only [groupDemandStep,beq_iff_eq,t,ha]
      split <;> rfl
    have hcount (g) : groupCount k (xs ++ [x]) g =
        if x/k = g then t else groupCount k xs g := by
      have he : (xs ++ [x]).toFinset = insert x xs.toFinset := by ext; simp
      unfold groupCount
      rw [he,Finset.filter_insert]
      split
      next hg =>
        subst g
        exact Finset.card_insert_of_notMem (fun h =>
          (lt_irrefl x) (hlt' x (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
      rfl
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ht]
    constructor
    · intro y hy
      have hxy := Nat.div_le_div_right (c := k) (hy x (by simp))
      rw [hcount]
      by_cases h : x/k = y/k
      · simp [h]
      have he : (xs.toFinset.filter fun b => b / k = y/k) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun {z} hz he => ?_
        have hz' := Nat.div_le_div_right (c := k) (hlt' z (List.mem_toFinset.mp hz)).le
        omega
      simp [h, Ne.symm h, groupCount, he]
    · intro n
      change max a.2.2 t ≤ n ↔ _
      rw [max_le_iff,hpeak]
      constructor
      · rintro ⟨ha,hb⟩ g
        rw [hcount]
        split <;> [exact hb; exact ha g]
      intro h
      have ht' : t ≤ n := by simpa only [hcount,↓reduceIte] using h (x/k)
      refine ⟨fun g => ?_,ht'⟩
      by_cases hg : x/k = g
      · subst g; exact le_trans (Nat.le_succ _) ht'
      simpa only [hcount,hg,↓reduceIte] using h g

/-- A request for at least n symbols requires enough wire capacity and
at least n distinct holes in one group. Repeated reports only affect the
activation threshold. This describes the new request, before combining
it with the outstanding quota for this destination. -/
theorem feedbackParity_spec (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (reports n : ℕ) (missing : List ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep la c kn
    tightFreshAudioBudgetOk dep la c kn ∧
      n ≤ feedbackParity tp reports (sortDedupNat missing) ↔
      (n ≤ tp.fecK ∧ freshReserve (freshSpan cfg) tp.fecK n ≤ audioSlots cfg tp) ∧
      (1 < n → max 1 kn.fecHighNacks ≤ reports) ∧
      ∃ g, n ≤ (missing.toFinset.filter fun b => b / tp.fecK = g).card := by
  intro cfg tp
  obtain ⟨hs,he⟩ := sortDedupNat_spec missing
  have hd : n ≤ groupDemand tp.fecK (sortDedupNat missing) ↔
      ∃ g, n ≤ (missing.toFinset.filter fun b => b / tp.fecK = g).card := by
    cases n with
    | zero => exact iff_of_true (Nat.zero_le _) ⟨0,Nat.zero_le _⟩
    | succ m =>
      have h := not_congr ((demand_scan tp.fecK hs).2 m)
      simpa only [groupDemand,groupCount,he,not_forall,not_le,Nat.succ_le_iff] using h
  have hcap := tightFreshAudioBudgetOk_iff_slots dep la c kn n
  dsimp only at hcap
  rw [← hd,← hcap,feedbackParity,le_min_iff]
  have ht : tp.knobs = kn := rfl
  rw [ht,← and_assoc]
  refine and_congr Iff.rfl ?_
  split <;> omega

end Capacity

variable [DecidableEq H]
section Index

theorem systematicIndex_ge {Msg : Type} (dst : H) (sym : ℕ × ℕ) {q start : ℕ}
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

section History
variable [pop : WorldPrior ℝ] [TimingSupport pop]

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

theorem measurable_handoverStep :
    Measurable fun p => handoverStep dep la c hk p b := by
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
  refine measurable_to_countable fun y => ?_
  change MeasurableSet {p | handoverStep dep la c hk p b = n y}
  simp_rw [handoverStep_eq]
  exact (measurableSet_eq_fun (hh (n y)) measurable_const).inter
    (measurableSet_eq_fun (hh (n y + 1)) measurable_const)

/-- Packet ordinals in this source handover, including earlier sends in
the same batch. This interval distinguishes simultaneous events even if
the sender's clock reads the same time for both. -/
def sentInHandover (q : ℕ) (p : UnifiedSpace H R) : Prop :=
  let σ := unifiedTightSolution dep la c kn
  let n := handoverStep dep la c hk p b
  let count := fun m => (σ.states (unifiedWorld dep p) la m).sentCount dep.sender (dep.host r)
  count n ≤ q ∧ q < count (n + 1)

private theorem measurable_handoverCount (offset : ℕ) :
    Measurable fun p => ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p)
      la (handoverStep dep la c hk p b + offset)).sentCount dep.sender (dep.host r) := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let σ := unifiedTightSolution dep la c kn
  let st := fun p n => σ.states (unifiedWorld dep p) la n
  have hm (n : ℕ) : Measurable fun p => st p n :=
    measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la n
  have hs : Measurable (Function.uncurry st) := measurable_from_prod_countable_left hm
  have hn := (measurable_handoverStep dep la c hk b).add_const offset
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
    ((comap_measurable _).snd.snd.snd.snd.snd.fst.comp (measurable_codedState_toState.comp
      (hs.comp (measurable_id.prodMk hn)))))

theorem measurable_sentInHandover (q : ℕ) :
    MeasurableSet {p | sentInHandover dep la c hk r b q p} := by
  have hc := measurable_handoverCount dep la c hk r b
  exact (measurableSet_le (hc 0) measurable_const).inter
    (measurableSet_lt measurable_const (hc 1))

/-- The sender's local event history including this handover. The state
after the event records exactly the input used to choose the action. -/
def handoverView (p : UnifiedSpace H R) :=
  ((unifiedTightSolution dep la c kn).states (unifiedWorld dep p)
    la (handoverStep dep la c hk p b + 1)).views dep.sender

theorem measurable_handoverView [MeasurableSpace H] [DiscreteMeasurableSpace H] :
    Measurable (handoverView dep la c hk b) := by
  let σ := unifiedTightSolution dep la c kn
  let st := fun p n => σ.states (unifiedWorld dep p) la n
  let n := fun p => handoverStep dep la c hk p b
  have hm (m : ℕ) : Measurable fun p => st p m :=
    measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
      (unifiedTightSolution_codedMeasurable dep la c kn) la m
  have hn : Measurable n := measurable_handoverStep dep la c hk b
  have hs : Measurable (Function.uncurry st) :=
    measurable_from_prod_countable_left hm
  exact (measurable_pi_apply _).comp ((comap_measurable _).fst.comp (measurable_codedState_toState.comp
      (hs.comp (measurable_id.prodMk (hn.add_const 1)))))

end History

theorem measurable_originalIndex [population : WorldPrior ℝ] [TimingSupport population] :
    Measurable fun p => originalIndex dep la c hk p r b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let σ := unifiedTightSolution dep la c kn
  let st := fun p n => σ.states (unifiedWorld dep p) la n
  let n := fun p => handoverStep dep la c hk p b
  have hcnt : Measurable fun p => (st p (n p)).sentCount dep.sender (dep.host r) :=
    measurable_handoverCount dep la c hk r b 0
  have hv : Measurable fun p => (st p (n p+1)).views dep.sender :=
    measurable_handoverView dep la c hk b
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
theorem index_unaffected [population : WorldPrior ℝ] [TimingSupport population] (θ : HyperSpace H R) (q : ℕ) {ω ω' : DynSpace H R}
    (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe dep.sender (dep.host r) q d → ω d = ω' d)
    (hi : originalIndex dep la c hk (θ,ω) r b = some q) :
    originalIndex dep la c hk (θ,ω') r b = some q ∧
      physicalPrice dep la c hk (θ,ω) r b = physicalPrice dep la c hk (θ,ω') r b := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep (θ,ω)
  let w' := unifiedWorld dep (θ,ω')
  let n := handoverStep dep la c hk (θ,ω) b
  have hq : (σ.states w la n).sentCount dep.sender (dep.host r) ≤ q :=
    systematicIndex_ge _ _ hi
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
  constructor
  case right =>
    unfold physicalPrice senderAt tightHostStateAt
    dsimp only
    rw [handover_views dep la c hk (θ,ω) b,handover_views dep la c hk (θ,ω') b,hn]
    unfold n at hs ⊢
    rw [hs,hsrc,hclk,htgt]
  unfold originalIndex handoverBatch senderAt tightHostStateAt at hi ⊢
  rw [hn]
  unfold n at hs ⊢
  dsimp only at hi
  rw [hs,hsrc,hclk,htgt] at hi
  exact hi

end Index

section Environment
open PathSample

open Unisono.Spec.Processes (backlog)

def macRateAt [WorldPrior ℝ] (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H) (s : Time) : ℝ :=
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let lv := leaves θ ω i s
  let rel := released θ ω i j s
  let ct := channelTime θ ω dep i s
  macFailProb θ i j rel ct (backlog (mediumStorm θ ω i) lv) (backlog (channelStorm θ ω) ct)

def macSlotAt [WorldPrior ℝ] (p : UnifiedSpace H R) (i j : H) (s : Time) : ℝ :=
  macRetrySlot (extractHyper p.1) i j (released (extractHyper p.1) (extractDyn p.2) i j s)

private theorem packet_params_unaffected [WorldPrior ℝ] (dep : Deployment H R) (i j : H) (q : ℕ)
    (θ : HyperSpace H R) {ω ω' : DynSpace H R}
    (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe i j q d → ω d = ω' d)
    (t : Time) : lossInputsAt dep (θ,ω) i j t = lossInputsAt dep (θ,ω') i j t ∧
      macRateAt dep (θ,ω) i j t = macRateAt dep (θ,ω') i j t ∧
      macSlotAt (θ,ω) i j t = macSlotAt (θ,ω') i j t := by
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
  simp only [lossInputsAt, macRateAt, macSlotAt, released, channelTime, leaves, baseSplit,
    he (.pairSplitG _) id, hh,hl,hm,hc,ho,hs]
  repeat' constructor

theorem inputs_unaffected [WorldPrior ℝ] (dep : Deployment H R) (i j : H) (q : ℕ)
    (θ : HyperSpace H R) {ω ω' : DynSpace H R}
    (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe i j q d → ω d = ω' d)
    (t : Time) : lossInputsAt dep (θ,ω) i j t = lossInputsAt dep (θ,ω') i j t :=
  (packet_params_unaffected dep i j q θ heq t).1

theorem inputs_valid [population : WorldPrior ℝ] [support : TimingSupport population] (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H) (s : Time) :
    let x := lossInputsAt dep p i j s
    x.mac ∈ Set.Icc (0 : ℝ) 1 ∧ x.drop ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := support.fractions population.failureCap (by simp [WorldPrior.fractions])
  have hm (a : ℝ) : (population.failureCap * sigmoid a) ^ (population.retryLimit + 1)
      ∈ Set.Icc (0 : ℝ) 1 := by
    have hp := mul_nonneg hc.1.le (sigmoid_pos a).le
    exact ⟨pow_nonneg hp _,pow_le_one₀ hp
      ((mul_le_of_le_one_right hc.1.le (sigmoid_lt_one a).le).trans hc.2.le)⟩
  exact ⟨hm _,(sigmoid_pos _).le,(sigmoid_lt_one _).le⟩

end Environment

section Slot
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b q : ℕ) (T : Time)

def originalSelected [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : Prop :=
  dep.host r ≠ dep.sender ∧ (unifiedWorld dep p).source.handed b < T ∧
    originalIndex dep la c hk p r b = some q

/-- Test a packet at a fixed offset from the original. Selection still
uses the original ordinal. A send witness is needed to interpret a
nonzero offset as a repair. -/
def offsetLoss [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b q T p then
    if (lossAtSend dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b) (q + off)).isSome then 1 else 0
  else 0

def slotLoss [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  offsetLoss dep la c hk r b q T 0 p

omit [Fintype H] in
private theorem measurable_noDelivery {Ω : Type} [MeasurableSpace Ω] {w : Ω → World H R}
    (hw : Adaptive.Unified.MeasurableWorld dep w) :
    MeasurableSet {p | (w p).network.deliver dep.sender (dep.host r) ((w p).source.handed b) q = none} := by
  have hd := (hw.deliver dep.sender (dep.host r)).comp
    ((measurable_id.prodMk (hw.handed b)).prodMk (measurable_const (a := q)))
  refine (measurableSet_option_isSome hd).compl.congr ?_
  ext p
  simp [Option.isSome_iff_ne_none]

theorem measurable_originalSelected [population : WorldPrior ℝ] [TimingSupport population] :
    MeasurableSet {p | originalSelected dep la c hk r b q T p} := by
  have hw := unifiedWorld_measurableWorld dep
  exact (MeasurableSet.const _).inter ((measurableSet_lt (hw.handed b) measurable_const).inter
      (measurableSet_eq_fun (measurable_originalIndex dep la c hk r b) measurable_const))

omit [Fintype H] in
theorem measurable_lost_at_handover [population : WorldPrior ℝ] [TimingSupport population] :
    MeasurableSet {p | (lossAtSend dep p dep.sender (dep.host r)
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
  exact measurable_noDelivery dep r b q (unifiedWorld_measurableWorld dep)

theorem measurable_offsetLoss [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) :
    Measurable (offsetLoss dep la c hk r b q T off) := by
  have hsel := measurable_originalSelected dep la c hk r b q T
  have hl := measurable_lost_at_handover dep r b (q + off)
  exact Measurable.ite hsel (Measurable.ite hl measurable_const measurable_const) measurable_const


theorem measurable_slotLoss [population : WorldPrior ℝ] [TimingSupport population] :
    Measurable (slotLoss dep la c hk r b q T) :=
  measurable_offsetLoss dep la c hk r b q T 0

private theorem selection_off_packet [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) {ω' : DynSpace H R}
    (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe dep.sender (dep.host r) q d → p.2 d = ω' d) :
    (originalSelected dep la c hk r b q T (p.1,ω') ↔ originalSelected dep la c hk r b q T p) ∧
    (originalSelected dep la c hk r b q T p →
      physicalPrice dep la c hk (p.1,ω') r b = physicalPrice dep la c hk p r b) := by
  let i := dep.sender
  let j := dep.host r
  have hsrc : (unifiedWorld dep p).source = (unifiedWorld dep (p.1,ω')).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 i j q heq).2.1
  have hi : originalIndex dep la c hk p r b = some q ↔
      originalIndex dep la c hk (p.1,ω') r b = some q :=
    ⟨fun h => (index_unaffected dep la c hk r b _ q heq h).1,
      fun h => (index_unaffected dep la c hk r b _ q (fun d hd => (heq d hd).symm) h).1⟩
  have hsel : originalSelected dep la c hk r b q T (p.1,ω') ↔ originalSelected dep la c hk r b q T p := by
    unfold originalSelected
    rw [hsrc,hi]
  exact ⟨hsel, fun h => (index_unaffected dep la c hk r b _ q heq h.2.2).2.symm⟩

private theorem refresh_offset [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) (p : UnifiedSpace H R) (u v : ℝ) :
    let i := dep.sender
    let j := dep.host r
    let x := lossInputsAt dep p i j ((unifiedWorld dep p).source.handed b)
    offsetLoss dep la c hk r b q T off (redrawCoordinate (.pktDropU i j (q + off)) (redrawCoordinate (.pktMacU i j (q + off)) p u) v) =
      if originalSelected dep la c hk r b q T p then
        if (x.sample u v).isSome then 1 else 0
      else 0 := by
  intro i j x
  let ω' : DynSpace H R := Function.update (Function.update p.2 (.pktMacU i j (q + off)) u) (.pktDropU i j (q + off)) v
  have heq (d : DynCoord H R) (hd : ¬ isLinkPktCoordGe i j q d) : p.2 d = ω' d := by
    have hm : d ≠ .pktMacU i j (q + off) := by rintro rfl; exact hd ⟨rfl,rfl,Nat.le_add_right _ _⟩
    have hv : d ≠ .pktDropU i j (q + off) := by rintro rfl; exact hd ⟨rfl,rfl,Nat.le_add_right _ _⟩
    unfold ω'
    rw [Function.update_of_ne hv, Function.update_of_ne hm]
  have hsrc : (unifiedWorld dep p).source = (unifiedWorld dep (p.1,ω')).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 i j q heq).2.1
  have hsel := (selection_off_packet dep la c hk r b q T p heq).1
  have hinput : lossInputsAt dep (p.1,ω') i j ((unifiedWorld dep (p.1,ω')).source.handed b) = x := by
    rw [← hsrc]
    exact (inputs_unaffected dep i j q p.1 heq _).symm
  have hmu : ω' (.pktMacU i j (q + off)) = u := by
    unfold ω'
    rw [Function.update_of_ne (by nofun), Function.update_self]
  have hdv : ω' (.pktDropU i j (q + off)) = v := Function.update_self ..
  change offsetLoss dep la c hk r b q T off (p.1,ω') = _
  unfold offsetLoss lossAtSend
  dsimp only
  rw [if_congr hsel rfl rfl, hinput]
  unfold i j at hmu hdv
  simp only [hmu, hdv]

def slotRisk [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b q T p then
    ENNReal.ofReal (lossInputsAt dep p dep.sender (dep.host r)
      ((unifiedWorld dep p).source.handed b)).risk
  else 0

theorem slotRisk_offset [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) :
    slotRisk dep la c hk r b q T = averageCoordinate (.pktMacU dep.sender (dep.host r) (q + off))
      (averageCoordinate (.pktDropU dep.sender (dep.host r) (q + off)) (offsetLoss dep la c hk r b q T off)) := by
  funext p
  let i := dep.sender
  let j := dep.host r
  let s := (unifiedWorld dep p).source.handed b
  let x := lossInputsAt dep p i j s
  change _ = ∫⁻ u, ∫⁻ v, offsetLoss dep la c hk r b q T off
    (redrawCoordinate (.pktDropU i j (q + off)) (redrawCoordinate (.pktMacU i j (q + off)) p u) v) ∂unitUniform ∂unitUniform
  unfold i j
  have he := refresh_offset dep la c hk r b q T off p
  dsimp only at he
  simp_rw [he]
  unfold slotRisk
  split
  · exact (sample_avg x (inputs_valid dep p i j s).1 (inputs_valid dep p i j s).2).symm
  · simp


theorem slotRisk_eq [population : WorldPrior ℝ] [TimingSupport population] :
    slotRisk dep la c hk r b q T = averageCoordinate (.pktMacU dep.sender (dep.host r) q)
      (averageCoordinate (.pktDropU dep.sender (dep.host r) q) (slotLoss dep la c hk r b q T)) :=
  slotRisk_offset dep la c hk r b q T 0

theorem measurable_slotRisk [population : WorldPrior ℝ] [TimingSupport population] :
    Measurable (slotRisk dep la c hk r b q T) := by
  rw [slotRisk_eq]
  exact measurable_avg _ (measurable_avg _ (measurable_slotLoss ..))

private theorem lintegral_slotLoss [population : WorldPrior ℝ] [TimingSupport population] :
    ∫⁻ p, slotLoss dep la c hk r b q T p ∂unifiedMeasure =
      ∫⁻ p, slotRisk dep la c hk r b q T p ∂unifiedMeasure := by
  rw [slotRisk_eq, lintegral_avg _ (measurable_avg _ (measurable_slotLoss ..)),
    lintegral_avg _ (measurable_slotLoss ..)]

end Slot

section Exposure
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ) (T : Time)

def offsetLost [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) (p : UnifiedSpace H R) : Bool :=
  if dep.host r = dep.sender then false else
    (originalIndex dep la c hk p r b).any fun q =>
      (lossAtSend dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) (q + off)).isSome

/-- Every original lost on the wire, even when the handover itself
was already late. Exclude local capture and unsent originals. -/
def originalLost [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : Bool :=
  offsetLost dep la c hk r b 0 p

/-- No ordinal or per-packet draw appears in the risk. Only the emission
decision depends on the algorithm, and the timing is the physical handover. -/
def originalRisk [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    if (originalIndex dep la c hk p r b).isSome then
      ENNReal.ofReal (lossInputsAt dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b)).risk
    else 0

theorem sum_offsetLoss [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) (p : UnifiedSpace H R) :
    (∑' q, offsetLoss dep la c hk r b q T off p) =
      if b ∈ handoversBefore dep p T then ((offsetLost dep la c hk r b off p).toNat : ℝ≥0∞)
      else 0 := by
  simp only [mem_handoversBefore]
  by_cases hr : dep.host r = dep.sender
  · simp [offsetLoss,originalSelected,offsetLost,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [offsetLoss,originalSelected,offsetLost,hr,h]
  | some q =>
    rw [tsum_eq_single q (fun k hk' => by simp [offsetLoss,originalSelected,h,Ne.symm hk'])]
    simp only [offsetLoss,originalSelected,offsetLost,hr,h,Option.any_some]
    cases (lossAtSend dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) (q + off)).isSome <;>
      simp [hr]
    split_ifs <;> first | rfl | contradiction


theorem sum_slotLoss [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (∑' q, slotLoss dep la c hk r b q T p) =
      if b ∈ handoversBefore dep p T then ((originalLost dep la c hk r b p).toNat : ℝ≥0∞)
      else 0 :=
  sum_offsetLoss dep la c hk r b T 0 p

theorem sum_slotRisk [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (∑' q, slotRisk dep la c hk r b q T p) =
      if b ∈ handoversBefore dep p T then originalRisk dep la c hk r b p else 0 := by
  simp only [mem_handoversBefore]
  by_cases hr : dep.host r = dep.sender
  · simp [slotRisk,originalSelected,originalRisk,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [slotRisk,originalSelected,originalRisk,hr,h]
  | some q =>
    rw [tsum_eq_single q (fun k hk' => by simp [slotRisk,originalSelected,h,Ne.symm hk'])]
    simp [slotRisk,originalSelected,originalRisk,hr,h]
    split_ifs <;> first | rfl | contradiction

/-- Original packet loss is integrated at the actual adaptive ordinal,
for any source block and any horizon, under the full joint prior. -/
theorem lintegral_originalLost [population : WorldPrior ℝ] [TimingSupport population] :
    (∫⁻ p, if b ∈ handoversBefore dep p T then ((originalLost dep la c hk r b p).toNat : ℝ≥0∞)
      else 0 ∂unifiedMeasure) =
    ∫⁻ p, if b ∈ handoversBefore dep p T then originalRisk dep la c hk r b p else 0 ∂unifiedMeasure := by
  simp_rw [← sum_slotLoss, ← sum_slotRisk]
  rw [lintegral_tsum (fun q => (measurable_slotLoss dep la c hk r b q T).aemeasurable),
    lintegral_tsum (fun q => (measurable_slotRisk dep la c hk r b q T).aemeasurable)]
  exact tsum_congr fun q => lintegral_slotLoss dep la c hk r b q T

omit [DecidableEq H] [Fintype H] in
theorem sum_handed [population : WorldPrior ℝ] [TimingSupport population] (f : ℕ → UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :
    (∑ b ∈ handoversBefore dep p T, f b p) =
      ∑' b, if b ∈ handoversBefore dep p T then f b p else 0 := by
  rw [tsum_eq_sum (s := handoversBefore dep p T) fun _ hb => ite_eq_right hb]
  exact sum_congr rfl fun _ hb => (ite_eq_left hb).symm

def lostFrames [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (originalLost dep la c hk r b p).toNat

def riskFrames [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, originalRisk dep la c hk r b p

private theorem lostFrames_eq [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (lostFrames dep la c hk r T p : ℝ≥0∞) = (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' q, slotLoss dep la c hk r b q T p := by
  simp_rw [lostFrames, Nat.cast_mul, Nat.cast_sum, sum_slotLoss]
  rw [sum_handed dep T (fun b p => ((originalLost dep la c hk r b p).toNat : ℝ≥0∞))]

private theorem riskFrames_eq [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    riskFrames dep la c hk r T p = (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' q, slotRisk dep la c hk r b q T p := by
  simp_rw [riskFrames, sum_slotRisk]
  rw [sum_handed dep T (fun b => originalRisk dep la c hk r b)]

theorem measurable_lostFrames [population : WorldPrior ℝ] [TimingSupport population] :
    Measurable fun p => (lostFrames dep la c hk r T p : ℝ≥0∞) := by
  simp_rw [lostFrames_eq]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ => measurable_slotLoss ..)

theorem measurable_riskFrames [population : WorldPrior ℝ] [TimingSupport population] : Measurable (riskFrames dep la c hk r T) := by
  rw [funext (riskFrames_eq dep la c hk r T)]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ => measurable_slotRisk ..)

theorem lintegral_lostFrames [population : WorldPrior ℝ] [TimingSupport population] :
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
def handoverRisk [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    if (unifiedWorld dep p).source.kept b then
      ENNReal.ofReal (lossInputsAt dep p dep.sender (dep.host r)
        ((unifiedWorld dep p).source.handed b)).risk
    else 0

omit [Fintype H] in
private theorem no_frames_no_sends [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now reported : ℝ) :
    (stepHost cfg tp h st ⟨now,.handed [] reported⟩).2.sends = [] := by
  have he : (stepHanded cfg tp h st now [] reported).audio = [] := by
    simp [stepHanded]
  have hc : (stepHanded cfg tp h st now [] reported).ctrl = [] := rfl
  simp only [stepHost,he,hc,ite_self,List.map_nil,List.append_nil]
  rfl

theorem originalIndex_none [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R)
    (h : (unifiedWorld dep p).source.kept b = false) :
    originalIndex dep la c hk p r b = none := by
  have he : handoverBatch dep la c hk p b = [] := by
    simp only [handoverBatch,CaptureDevice.brings,h,Bool.false_eq_true,↓reduceIte,List.map_nil]
    exact no_frames_no_sends ..
  simp only [originalIndex,he,systematicIndex]

theorem originalRisk_le_handoverRisk [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    originalRisk dep la c hk r b p ≤ handoverRisk dep r b p := by
  unfold originalRisk handoverRisk
  cases h : (unifiedWorld dep p).source.kept b
  · simp [originalIndex_none dep la c hk r b p h]
  · split_ifs <;> first | exact le_rfl | exact bot_le | contradiction

theorem originalRisk_of_budget [population : WorldPrior ℝ] [TimingSupport population] (hb : tightFreshAudioBudgetOk dep la c kn) (p : UnifiedSpace H R) :
    originalRisk dep la c hk r b p = handoverRisk dep r b p := by
  unfold originalRisk handoverRisk
  by_cases hr : dep.host r = dep.sender
  · simp only [hr,↓reduceIte]
  cases h : (unifiedWorld dep p).source.kept b
  · simp [originalIndex_none dep la c hk r b p h]
  · simp [originalIndex_of_budget dep la c hk p r b hb hr h]

/-- The physical term is an upper bound on *sent packet losses* for
all bandwidth budgets. Throttling still has a separate cost in otherLateFrames. -/
theorem lintegral_lostFrames_le_handoverRisk [population : WorldPrior ℝ] [TimingSupport population] :
    ∫⁻ p, (lostFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure ≤
      ∫⁻ p, (AlgConfig.ofDeployment dep).capBlock *
        ∑ b ∈ handoversBefore dep p T, handoverRisk dep r b p ∂unifiedMeasure := by
  rw [lintegral_lostFrames]
  exact lintegral_mono fun p => mul_le_mul_right
    (sum_le_sum fun b _ => originalRisk_le_handoverRisk dep la c hk r b p) _

/-- In the explicit fresh-audio budget region the purely physical
expression is exact. The equality integrates over the entire prior. -/
theorem lintegral_lostFrames_of_budget [population : WorldPrior ℝ] [TimingSupport population] (hb : tightFreshAudioBudgetOk dep la c kn) :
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
private theorem originalLost_failed [population : WorldPrior ℝ] [TimingSupport population] (b : ℕ) (level : ℝ)
    (h : originalLost dep la c hk r b p) :
    (originalFailure dep la c hk p r b level).isSome := by
  unfold originalLost offsetLost at h
  split at h
  · contradiction
  next hr =>
    cases hi : originalIndex dep la c hk p r b with
    | none => simp [hi] at h
    | some q =>
      simp only [hi,Option.any_some,Nat.add_zero] at h
      obtain ⟨why,hw⟩ := Option.isSome_iff_exists.mp h
      have hp : originalPath dep la c hk p r b = .lost why := by
        simp only [originalPath,hr,hi,channelPacket,hw,↓reduceIte]
      simp only [originalFailure, Adaptive.UnifiedTightPhysicalKernel.failure, hp]
      split_ifs <;> rfl

def lateFrames [population : WorldPrior ℝ] [TimingSupport population] : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (physicalLate dep la c hk p r b
      (physicalPrice dep la c hk p r b)).toNat

/-- Credit a lost original only with a timely authorized copy or enough
timely distinct symbols. The future schedule can depend on this loss. -/
def repairedLossFrames [population : WorldPrior ℝ] [TimingSupport population] : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (originalLost dep la c hk r b p &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat

def otherLateFrames [population : WorldPrior ℝ] [TimingSupport population] : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, (!originalLost dep la c hk r b p &&
      physicalLate dep la c hk p r b (physicalPrice dep la c hk p r b)).toNat

theorem lateFrames_balance [population : WorldPrior ℝ] [TimingSupport population] :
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

/-- Replace residual late blocks by their playback charge, retaining both
sides of the adjustment so that no credit disappears on taking means. -/
def playbackDebit [population : WorldPrior ℝ] [TimingSupport population] : ℕ :=
  otherLateFrames dep la c hk r T p +
    (playbackMaximum dep la c hk r T p - lateFrames dep la c hk r T p)

def playbackCredit [population : WorldPrior ℝ] [TimingSupport population] : ℕ :=
  repairedLossFrames dep la c hk r T p +
    (lateFrames dep la c hk r T p - playbackMaximum dep la c hk r T p)

theorem playback_balance [population : WorldPrior ℝ] [TimingSupport population] :
    playbackMaximum dep la c hk r T p + playbackCredit dep la c hk r T p =
      lostFrames dep la c hk r T p + playbackDebit dep la c hk r T p := by
  have h := lateFrames_balance dep la c hk r T p
  unfold playbackDebit playbackCredit
  omega

section PopulationHandovers
variable [population : WorldPrior ℝ] [TimingSupport population]

omit [Fintype H] in
/-- A completed handover consumes a whole source block. Counting the
last captured frame avoids an extra block-size factor in rate bounds. -/
theorem handoverFrames_le :
    (AlgConfig.ofDeployment dep).capBlock * (handoversBefore dep p T).card ≤
      ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  let B := dep.devBlockSize none
  let N := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊
  have hB : 0 < B := dep.devBlockSize_pos none
  have he : (AlgConfig.ofDeployment dep).capBlock = B := Nat.max_eq_right hB
  rw [he,mul_comm,← Nat.le_div_iff_mul_le hB,← card_range (N / B)]
  apply card_le_card
  intro b hb
  have hcap := (unifiedWorld dep p).source.handed_after b
  have hlt := Adaptive.Unified.unifiedWorld_capture_lt_bound dep p
    (hcap.trans_lt ((mem_handoversBefore dep p T b).mp hb))
  have hn : (b+1)*B - 1 < N := Nat.lt_ceil.mpr hlt
  rw [mem_range]
  exact (Nat.le_div_iff_mul_le hB).mpr (by change (b+1)*B ≤ N; omega)

end PopulationHandovers

omit [Fintype H] in
theorem handovers_card_le [population : WorldPrior ℝ] [TimingSupport population] :
    (handoversBefore dep p T).card ≤ ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ :=
  le_trans (Nat.le_mul_of_pos_left _ (le_max_left 1 _)) (handoverFrames_le dep T p)

private theorem credit_le [population : WorldPrior ℝ] [TimingSupport population] :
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
def roomMean (f : Fin R → UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, f r p

omit [DecidableEq H] [Fintype H] in
private theorem mean_add (f g : Fin R → UnifiedSpace H R → ℝ≥0∞) (p : UnifiedSpace H R) :
    roomMean f p + roomMean g p = roomMean (fun r p => f r p + g r p) p := by
  rw [roomMean,roomMean,roomMean,sum_add_distrib,mul_add]

omit [DecidableEq H] [Fintype H] in
theorem lintegral_mean {f : Fin R → UnifiedSpace H R → ℝ≥0∞} (hf : ∀ r, Measurable (f r)) :
    ∫⁻ p, roomMean f p ∂unifiedMeasure =
      (R : ℝ≥0∞)⁻¹ * ∑ r, ∫⁻ p, f r p ∂unifiedMeasure := by
  unfold roomMean
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hf r),
    lintegral_finsetSum _ fun r _ => hf r]

omit [DecidableEq H] [Fintype H] in
theorem roomMean_le {f : Fin R → UnifiedSpace H R → ℕ} {N : ℕ}
    (h : ∀ r p, f r p ≤ N) :
    (∫⁻ p, roomMean (fun r p => ↑(f r p)) p ∂unifiedMeasure) ≤ (N : ℝ≥0∞) := by
  suffices (∫⁻ p, roomMean (fun r p => ↑(f r p)) p ∂unifiedMeasure) ≤
      ∫⁻ _ : UnifiedSpace H R, (N : ℝ≥0∞) ∂unifiedMeasure by simpa using this
  refine lintegral_mono fun p => ?_
  calc
    _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _ : Fin R, (N : ℝ≥0∞) := mul_le_mul_right
      (sum_le_sum fun r _ => Nat.cast_le.mpr (h r p)) _
    _ ≤ (N : ℝ≥0∞) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le

omit [DecidableEq H] [Fintype H] in
theorem roomMean_finite {f : Fin R → UnifiedSpace H R → ℕ} {N : ℕ}
    (h : ∀ r p, f r p ≤ N) :
    (∫⁻ p, roomMean (fun r p => ↑(f r p)) p ∂unifiedMeasure) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (roomMean_le h)

/-- Unconditional expected charge through time T. The first term has
already integrated out both packet uniforms at each selected ordinal.
The two playback adjustments and the repair credit use the joint law. -/
def averagedPacketCharge [population : WorldPrior ℝ] [TimingSupport population] : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * (∑ r, ∫⁻ p, riskFrames dep la c hk r T p ∂unifiedMeasure) +
  (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (playbackDebit dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure) -
  (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (playbackCredit dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure)

theorem playback_le_averagedPacketCharge [population : WorldPrior ℝ] [TimingSupport population] :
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
  apply ENNReal.le_sub_of_add_le_right (roomMean_finite (fun r p => credit_le dep la c hk r T p))
  refine (le_lintegral_add (μ := unifiedMeasure) (roomMean f) (roomMean g)).trans ?_
  simp_rw [hb]
  rw [lintegral_add_left hm, lintegral_mean hl]
  dsimp only [l]
  simp_rw [lintegral_lostFrames]
  exact le_rfl

/-- Full-prior missed frames per speaker per second. No independence
between links, separate times or retries is used. -/
theorem unifiedTightSolution_longRun_missed_averaged [population : WorldPrior ℝ] [TimingSupport population] :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      longRun (fun T => averagedPacketCharge dep la c hk T) := by
  refine (unifiedTightSolution_longRun_missed_physical dep la c hk).trans ?_
  unfold physicalRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (playback_le_averagedPacketCharge dep la c hk t) _)

end Prior

section Prefix
open Unisono.Solutions.Adaptive (sendsAt numberAt countTo fecGroup)
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ)

/-- The packet prefix is ordered by sends on the directed link. Each
arrival is still tested against the command at this block's handover. -/
def timelyThrough [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (q i : ℕ) : Prop :=
  let w := unifiedWorld dep p
  let σ := unifiedTightSolution dep la c kn
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let k := DerivedParams.fecKPos tp
  ∃ n l, numberAt σ w la dep.sender (dep.host r) n l ≤ q ∧
    (∃ msg cs, (sendsAt σ w la n dep.sender)[l]? = some (dep.host r,msg,cs) ∧
      CodedSend.authorize ((σ.states w la (n+1)).held dep.sender) cs =
        .fec (fecGroup k cfg.capBlock (b / k)) i) ∧
    ∃ t, w.network.deliver dep.sender (dep.host r) (σ.eventTime w la n)
        (numberAt σ w la dep.sender (dep.host r) n l) = some t ∧
      physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) t ≤
        physicalPrice dep la c hk p r b

private theorem measurable_price [population : WorldPrior ℝ] [TimingSupport population] : Measurable fun p => physicalPrice dep la c hk p r b := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let σ := unifiedTightSolution dep la c kn
  let st := fun p n => σ.states (unifiedWorld dep p) la n
  have hm : Measurable (Function.uncurry st) :=
    measurable_from_prod_countable_left fun n =>
      measurable_codedStates_of_world (unifiedWorld_measurableWorld dep)
        (unifiedTightSolution_codedMeasurable dep la c kn) la n
  have hs := hm.comp (measurable_id.prodMk ((measurable_handoverStep dep la c hk b).add_const 1))
  exact (measurable_tightGrid (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
    dep.sender r).comp ((measurable_pi_apply _).comp ((comap_measurable _).fst.comp
      (measurable_codedState_toState.comp hs)))

omit [Fintype H] [DecidableEq H] in
private theorem measurable_code {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [Countable H] [DiscreteMeasurableSpace H] [MeasurableSpace M]
    {a : Ω → List (H × M × CodedSend)} {held : Ω → Finset ℕ}
    (ha : Measurable a) (hh : Measurable held) (l : ℕ) (dst : H) (code : CodedSend) :
    MeasurableSet {p | ∃ msg cs, (a p)[l]? = some (dst,msg,cs) ∧
      CodedSend.authorize (held p) cs = code} := by
  let send := fun p => (a p)[l]?.map fun s => (s.1,s.2.2)
  have hm : Measurable send := measurable_option_map
    (h := fun _ s => (s.1,s.2.2))
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))) (measurable_list_getElem?_const ha l)
  let S := {z : Option (H × CodedSend) × Finset ℕ |
    ∃ cs, z.1 = some (dst,cs) ∧ CodedSend.authorize z.2 cs = code}
  refine ((Set.to_countable S).measurableSet.preimage (hm.prodMk hh)).congr ?_
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, send]
  cases (a p)[l]? with
  | none => simp
  | some x => rcases x with ⟨d,m,s⟩; simp

omit [Fintype H] in
private theorem measurable_countTo {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] [MeasurableSpace M]
    {a : Ω → List (H × M × CodedSend)} (ha : Measurable a) (l : ℕ) (d : H) :
    Measurable fun p => countTo (a p) l d := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have hj : Measurable fun p => ((a p)[j]?).map Prod.fst :=
    measurable_option_map (h := fun (_ : Ω) (s : H × M × CodedSend) => s.1)
      (measurable_fst.comp measurable_snd) (measurable_list_getElem?_const ha j)
  exact Measurable.ite (hj (measurableSet_singleton (some d))) measurable_const measurable_const

theorem measurable_deadline [population : WorldPrior ℝ] [TimingSupport population] {t : UnifiedSpace H R → Option Time} (ht : Measurable t) :
    MeasurableSet {p | ∃ a, t p = some a ∧ physicalDelay (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c kn) r
      ((unifiedWorld dep p).source.capture (b * (AlgConfig.ofDeployment dep).capBlock)) a ≤
      physicalPrice dep la c hk p r b} := by
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  have hd : Measurable fun p => physicalDelay cfg tp r
      ((unifiedWorld dep p).source.capture (b * cfg.capBlock)) ((t p).getD 0) := by
    have ha := measurable_option_getD (g := fun _ => (0 : Time)) measurable_const ht
    have hb := (unifiedWorld_measurableWorld dep).capture (b * cfg.capBlock)
    exact (((ha.sub hb).add_const (cfg.speakerLead r)).add_const (cfg.outBlockDur r)).add_const
      (sAdd (sDiv (AlgScalar.ofNat tp.lookahead) cfg.rate) tp.knobs.delayPad)
  refine ((measurableSet_option_isSome ht).inter
    (measurableSet_le hd (measurable_price dep la c hk r b))).congr ?_
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  cases t p <;> simp [cfg,tp]

omit [Fintype H] in
private theorem measurable_send_code {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [Countable H] [DiscreteMeasurableSpace H] [MeasurableSpace M]
    {w : Ω → World H R} {σ : CodedSolution H R M} (hw : Adaptive.Unified.MeasurableWorld dep w)
    (hσ : Streaming.CodedMeasurableSolution σ) (n l : ℕ) (code : CodedSend)
    : (Measurable fun p => numberAt σ (w p) la dep.sender (dep.host r) n l) ∧
      MeasurableSet {p | ∃ msg cs, (sendsAt σ (w p) la n dep.sender)[l]? = some (dep.host r,msg,cs) ∧
        CodedSend.authorize ((σ.states (w p) la (n+1)).held dep.sender) cs = code} := by
  let st := fun p n => σ.states (w p) la n
  have hs (n) : Measurable fun p => (st p n).toState :=
    measurable_codedState_toState.comp (measurable_codedStates_of_world hw hσ la n)
  have hv (n) : Measurable fun p => (st p n).views dep.sender :=
    (measurable_pi_apply _).comp ((comap_measurable _).fst.comp (hs n))
  have ha : Measurable fun p => sendsAt σ (w p) la n dep.sender :=
    Measurable.ite (measurableSet_eq_fun (measurable_list_length (hv (n+1)))
      (measurable_list_length (hv n))) measurable_const
        (measurable_codedAction_sends.comp ((hσ _).comp (hv (n+1))))
  have hn : Measurable fun p => numberAt σ (w p) la dep.sender (dep.host r) n l := by
    have hm : Measurable fun p => (st p n).sentCount dep.sender (dep.host r) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
        ((comap_measurable _).snd.snd.snd.snd.snd.fst.comp (hs n)))
    exact hm.add (measurable_countTo ha l (dep.host r))
  have hh : Measurable fun p => (st p (n+1)).held dep.sender :=
    (measurable_pi_apply _).comp ((comap_measurable _).snd.snd.snd.snd.snd.snd.fst.comp (hs (n+1)))
  exact ⟨hn, measurable_code ha hh l (dep.host r) code⟩

omit [Fintype H] in
private theorem measurable_attempt {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [Countable H] [DiscreteMeasurableSpace H] [MeasurableSpace M]
    {w : Ω → World H R} {σ : CodedSolution H R M} (hw : Adaptive.Unified.MeasurableWorld dep w)
    (hσ : Streaming.CodedMeasurableSolution σ) (n l q : ℕ) (code : CodedSend)
    (P : Ω → Time → Prop)
    (hp : ∀ {t : Ω → Option Time}, Measurable t → MeasurableSet {p | ∃ a, t p = some a ∧ P p a}) :
    MeasurableSet {p | numberAt σ (w p) la dep.sender (dep.host r) n l ≤ q ∧
      (∃ msg cs, (sendsAt σ (w p) la n dep.sender)[l]? = some (dep.host r,msg,cs) ∧
        CodedSend.authorize ((σ.states (w p) la (n+1)).held dep.sender) cs = code) ∧
      ∃ a, (w p).network.deliver dep.sender (dep.host r) (σ.eventTime (w p) la n)
        (numberAt σ (w p) la dep.sender (dep.host r) n l) = some a ∧ P p a} := by
  obtain ⟨hn,hcode⟩ := measurable_send_code dep la r hw hσ n l code
  let arrival := fun p => (w p).network.deliver dep.sender (dep.host r) (σ.eventTime (w p) la n)
    (numberAt σ (w p) la dep.sender (dep.host r) n l)
  have ht : Measurable arrival := (hw.deliver dep.sender (dep.host r)).comp ((measurable_id.prodMk
    (Adaptive.Unified.measurable_codedEventTime_of_world hw hσ la n)).prodMk hn)
  exact (measurableSet_le hn (measurable_const (a := q))).inter
    (hcode.inter (hp ht))

theorem measurable_timelyThrough [population : WorldPrior ℝ] [TimingSupport population] (q i : ℕ) :
    MeasurableSet {p | timelyThrough dep la c hk r b p q i} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let k := DerivedParams.fecKPos tp
  let code := CodedSend.fec (fecGroup k cfg.capBlock (b/k)) i
  let P := fun p a => physicalDelay cfg tp r
    ((unifiedWorld dep p).source.capture (b * cfg.capBlock)) a ≤ physicalPrice dep la c hk p r b
  simp only [timelyThrough, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun l => ?_
  exact measurable_attempt dep la r (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) n l q code P
    (fun ht => measurable_deadline dep la c hk r b ht)

def recoveredThrough [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (q : ℕ) : Prop :=
  let tp := tightParamsOfDeployment dep la c kn
  (repair (DerivedParams.fecKPos tp) tp.fecParities b
    (fun i => decide (timelyThrough dep la c hk r b p q i))).isSome

theorem measurable_recoveredThrough [population : WorldPrior ℝ] [TimingSupport population] (q : ℕ) :
    MeasurableSet {p | recoveredThrough dep la c hk r b p q} := by
  let tp := tightParamsOfDeployment dep la c kn
  let k := (DerivedParams.fecKPos tp : ℕ)
  let hit := fun p i => decide (timelyThrough dep la c hk r b p q i)
  have hm (i : ℕ) : Measurable fun p => hit p i := by
    have he : (fun p => hit p i) = fun p =>
        if timelyThrough dep la c hk r b p q i then true else false := by
      funext p; by_cases h : timelyThrough dep la c hk r b p q i <;> simp [hit,h]
    rw [he]
    exact Measurable.ite (measurable_timelyThrough dep la c hk r b q i)
      measurable_const measurable_const
  have ht : Measurable fun p => ∑ i ∈ range tp.fecParities, (hit p (k+i)).toNat :=
    Finset.measurable_sum _ fun i _ => (Measurable.of_discrete (f := Bool.toNat)).comp (hm (k+i))
  have hd : Measurable fun p => ∑ i ∈ range k, (!(hit p i)).toNat :=
    Finset.measurable_sum _ fun i _ =>
      (Measurable.of_discrete (f := fun x : Bool => (!x).toNat)).comp (hm i)
  refine (((measurableSet_eq_fun (hm (b%k)) (measurable_const (a := true))).compl.inter
    (measurableSet_lt ht hd)).compl).congr ?_
  ext p
  change (¬ ((¬hit p (b%k) = true) ∧ (∑ i ∈ range tp.fecParities, (hit p (k+i)).toNat) <
    ∑ i ∈ range k, (!(hit p i)).toNat)) ↔ _
  rw [← repair_shortfall, Bool.not_eq_false]
  rfl

theorem through_iff [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (i : ℕ) :
    (∃ q, timelyThrough dep la c hk r b p q i) ↔
    timelySymbol dep la c kn p r b (physicalPrice dep la c hk p r b) i := by
  constructor
  · rintro ⟨_,n,l,_,⟨msg,cs,hs,ha⟩,t,hd,ht⟩
    exact ⟨n,l,msg,cs,t,hs,ha,hd,ht⟩
  · rintro ⟨n,l,msg,cs,t,hs,ha,hd,ht⟩
    exact ⟨_,n,l,le_rfl,⟨msg,cs,hs,ha⟩,t,hd,ht⟩

private theorem through_mono [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) {q q' i : ℕ} (h : q ≤ q')
    (ht : timelyThrough dep la c hk r b p q i) : timelyThrough dep la c hk r b p q' i := by
  obtain ⟨n,l,hq,hs⟩ := ht
  exact ⟨n,l,hq.trans h,hs⟩

private theorem repair_mono (k parity b : ℕ) (f g : ℕ → Bool)
    (h : ∀ i, f i → g i) (hf : (repair k parity b f).isSome) :
    (repair k parity b g).isSome := by
  by_contra he
  have hg := (repair_shortfall k parity b g).mp (Bool.eq_false_iff.mpr he)
  have h1 : (∑ i ∈ range parity, (f (k+i)).toNat) ≤ ∑ i ∈ range parity, (g (k+i)).toNat := by
    refine sum_le_sum fun i _ => ?_
    have he' := h (k+i)
    revert he'
    cases f (k+i) <;> cases g (k+i) <;> simp
  have h2 : (∑ i ∈ range k, (!(g i)).toNat) ≤ ∑ i ∈ range k, (!(f i)).toNat := by
    refine sum_le_sum fun i _ => ?_
    have he' := h i
    revert he'
    cases f i <;> cases g i <;> simp
  exact Bool.eq_false_iff.mp ((repair_shortfall k parity b f).mpr
    ⟨mt (h _) hg.1, h1.trans_lt (hg.2.trans_le h2)⟩) hf

/-- Every repair has a finite witnessing prefix, regardless of how many
further sends are made. A prefix can never lose rank. -/
theorem exists_recoveredThrough [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (∃ q, recoveredThrough dep la c hk r b p q) ↔
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome := by
  let tp := tightParamsOfDeployment dep la c kn
  let k := (DerivedParams.fecKPos tp : ℕ)
  let A := fun i => timelySymbol dep la c kn p r b (physicalPrice dep la c hk p r b) i
  let F := timelyThrough dep la c hk r b p
  constructor
  · rintro ⟨q,hq⟩
    refine repair_mono k tp.fecParities b (fun i => decide (F q i)) (fun i => decide (A i)) ?_ hq
    exact fun i hi => decide_eq_true ((through_iff dep la c hk r b p i).mp ⟨q,of_decide_eq_true hi⟩)
  · intro h
    have hex (i : ℕ) : ∃ q, A i → F q i := by
      by_cases hi : A i
      · obtain ⟨q,hq⟩ := (through_iff dep la c hk r b p i).mpr hi
        exact ⟨q,fun _ => hq⟩
      exact ⟨0,fun h' => absurd h' hi⟩
    choose idx hi using hex
    let s := insert (b%k) (range (k+tp.fecParities))
    let q := s.sup idx
    have he (i : ℕ) (hm : i ∈ s) : decide (F q i) = decide (A i) := by
      apply decide_eq_decide.mpr
      exact ⟨fun h' => (through_iff dep la c hk r b p i).mp ⟨q,h'⟩,
        fun h' => through_mono dep la c hk r b p (le_sup hm) (hi i h')⟩
    have hl : (List.range (k+tp.fecParities)).filter (fun i => decide (F q i)) =
        (List.range (k+tp.fecParities)).filter (fun i => decide (A i)) :=
      List.filter_congr fun i hm => he i (mem_insert_of_mem (mem_range.mpr (List.mem_range.mp hm)))
    refine ⟨q,?_⟩
    change (repair k tp.fecParities b fun i => decide (F q i)).isSome
    rw [repair, he _ (mem_insert_self ..), hl]
    exact h

def firstRepair [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (q : ℕ) : Prop :=
  recoveredThrough dep la c hk r b p q ∧
    ¬∃ j, j < q ∧ recoveredThrough dep la c hk r b p j

theorem measurable_firstRepair [population : WorldPrior ℝ] [TimingSupport population] (q : ℕ) :
    MeasurableSet {p | firstRepair dep la c hk r b p q} := by
  unfold firstRepair
  rw [Set.ofPred_and]
  refine (measurable_recoveredThrough dep la c hk r b q).inter ?_
  change MeasurableSet {p | ∃ j, j < q ∧ recoveredThrough dep la c hk r b p j}ᶜ
  apply MeasurableSet.compl
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j =>
    (MeasurableSet.const _).inter (measurable_recoveredThrough dep la c hk r b j)

/-- Allocate the entire repair to one send. This ordering is causal even
if a later packet overtakes an earlier one on the network. -/
theorem first_sum [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (a : ℝ≥0∞) :
    (∑' q, if firstRepair dep la c hk r b p q then a else 0) =
    if (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome then a else 0 := by
  rw [if_congr (exists_recoveredThrough dep la c hk r b p).symm rfl rfl]
  split
  next he =>
    have h : firstRepair dep la c hk r b p (Nat.find he) := by
      refine ⟨Nat.find_spec he,?_⟩
      rintro ⟨j,hj,hr⟩
      exact Nat.find_min he hj hr
    rw [tsum_eq_single (Nat.find he), ite_eq_left h]
    intro q hq
    apply ite_eq_right
    intro h'
    exact hq (le_antisymm (le_of_not_gt (fun hlt => h'.2 ⟨_,hlt,h.1⟩)) (Nat.find_min' he h'.1))
  next he =>
    have hn (q : ℕ) : ¬firstRepair dep la c hk r b p q := fun h => he ⟨q,h.1⟩
    simp [hn]

variable (T : Time)

/-- Joint event for original ordinal j and first recovery at q. -/
def recoveryEvent [population : WorldPrior ℝ] [TimingSupport population] (j q : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if firstRepair dep la c hk r b p q then slotLoss dep la c hk r b j T p else 0

theorem measurable_recoveryEvent [population : WorldPrior ℝ] [TimingSupport population] (j q : ℕ) :
    Measurable (recoveryEvent dep la c hk r b T j q) :=
  Measurable.ite (measurable_firstRepair dep la c hk r b q)
    (measurable_slotLoss ..) measurable_const

/-- Average over both uniforms of a possible repair packet, preserving
its shared environment and the entire joint law. A group already
decodable up through the original is charged directly. -/
def recoveryMass [population : WorldPrior ℝ] [TimingSupport population] (j q : ℕ) : UnifiedSpace H R → ℝ≥0∞ :=
  let f := recoveryEvent dep la c hk r b T j q
  if j < q then averageCoordinate (.pktMacU dep.sender (dep.host r) q)
    (averageCoordinate (.pktDropU dep.sender (dep.host r) q) f)
  else f

theorem measurable_recoveryMass [population : WorldPrior ℝ] [TimingSupport population] (j q : ℕ) :
    Measurable (recoveryMass dep la c hk r b T j q) := by
  unfold recoveryMass
  dsimp only
  split
  · exact measurable_avg _ (measurable_avg _ (measurable_recoveryEvent ..))
  exact measurable_recoveryEvent ..

theorem lintegral_recoveryEvent [population : WorldPrior ℝ] [TimingSupport population] (j q : ℕ) :
    ∫⁻ p, recoveryEvent dep la c hk r b T j q p ∂unifiedMeasure =
      ∫⁻ p, recoveryMass dep la c hk r b T j q p ∂unifiedMeasure := by
  by_cases h : j < q
  · simp only [recoveryMass,h,↓reduceIte]
    rw [lintegral_avg _ (measurable_avg _ (measurable_recoveryEvent ..)),
      lintegral_avg _ (measurable_recoveryEvent ..)]
  simp only [recoveryMass,h,↓reduceIte]

private theorem recovery_sum [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (∑' j, ∑' q, recoveryEvent dep la c hk r b T j q p) =
    if b ∈ handoversBefore dep p T then
      ((originalLost dep la c hk r b p &&
        (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat : ℝ≥0∞)
    else 0 := by
  simp only [recoveryEvent, first_sum]
  cases he : (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome
  · simp
  simp [sum_slotLoss]

end Prefix

section Recovery
variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (T : Time)

/-- Sum the expected increments. This need not be a pathwise credit:
a failed attempt can have positive mass, followed by another attempt. -/
def averagedRepairFrames [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑' b, ∑' j, ∑' q, recoveryMass dep la c hk r b T j q p

private theorem repairedLossFrames_eq [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (repairedLossFrames dep la c hk r T p : ℝ≥0∞) =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, recoveryEvent dep la c hk r b T j q p := by
  simp only [repairedLossFrames, Nat.cast_mul, Nat.cast_sum, recovery_sum]
  rw [sum_handed dep T (fun b p => ((originalLost dep la c hk r b p &&
    (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat : ℝ≥0∞))]

theorem measurable_repairedLossFrames [population : WorldPrior ℝ] [TimingSupport population] :
    Measurable fun p => (repairedLossFrames dep la c hk r T p : ℝ≥0∞) := by
  simp_rw [repairedLossFrames_eq]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_recoveryEvent ..)

omit [DecidableEq H] [Fintype H] in
private theorem sum_integrals {f g : ℕ → UnifiedSpace H R → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (he : ∀ j, ∫⁻ p, f j p ∂unifiedMeasure = ∫⁻ p, g j p ∂unifiedMeasure) :
    ∫⁻ p, ∑' j, f j p ∂unifiedMeasure = ∫⁻ p, ∑' j, g j p ∂unifiedMeasure := by
  rw [lintegral_tsum (fun j => (hf j).aemeasurable), lintegral_tsum (fun j => (hg j).aemeasurable)]
  exact tsum_congr he

omit [DecidableEq H] [Fintype H] in
/-- Lift a per-send identity through the block, selection and attempt sums. -/
theorem frame_integrals {f g : ℕ → ℕ → ℕ → UnifiedSpace H R → ℝ≥0∞} (size : ℝ≥0∞)
    (hf : ∀ b j q, Measurable (f b j q)) (hg : ∀ b j q, Measurable (g b j q))
    (heq : ∀ b j q, ∫⁻ p, f b j q p ∂unifiedMeasure = ∫⁻ p, g b j q p ∂unifiedMeasure) :
    ∫⁻ p, size * ∑' b, ∑' j, ∑' q, f b j q p ∂unifiedMeasure =
      ∫⁻ p, size * ∑' b, ∑' j, ∑' q, g b j q p ∂unifiedMeasure := by
  have he (b j : ℕ) : Measurable fun p => ∑' q, f b j q p :=
    Measurable.tsum (hf b j)
  have hm (b j : ℕ) : Measurable fun p => ∑' q, g b j q p :=
    Measurable.tsum (hg b j)
  have he' (b : ℕ) : Measurable fun p => ∑' j, ∑' q, f b j q p :=
    Measurable.tsum (he b)
  have hm' (b : ℕ) : Measurable fun p => ∑' j, ∑' q, g b j q p :=
    Measurable.tsum (hm b)
  rw [lintegral_const_mul _ (Measurable.tsum (L := .unconditional ℕ) he'),
      lintegral_const_mul _ (Measurable.tsum (L := .unconditional ℕ) hm')]
  congr 1
  exact sum_integrals he' hm' fun b => sum_integrals (he b) (hm b) fun j =>
    sum_integrals (hf b j)
      (hg b j) (heq b j)

/-- Full-prior first-success identity. The ordinal, symbol and
deadline are all those of the actual adaptive run. -/
theorem lintegral_repairedLossFrames [population : WorldPrior ℝ] [TimingSupport population] :
    ∫⁻ p, (repairedLossFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure =
      ∫⁻ p, averagedRepairFrames dep la c hk r T p ∂unifiedMeasure := by
  simp only [repairedLossFrames_eq, averagedRepairFrames]
  exact frame_integrals _ (fun b => measurable_recoveryEvent dep la c hk r b T)
    (fun b => measurable_recoveryMass dep la c hk r b T)
    (fun b => lintegral_recoveryEvent dep la c hk r b T)

/-- Debit and credit are expectations before subtraction. Never
subtract a random repair mass from the original risk pointwise. -/
def recoveryPacketCharge [population : WorldPrior ℝ] [TimingSupport population] : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * (∑ r, ∫⁻ p, riskFrames dep la c hk r T p ∂unifiedMeasure) +
    (∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, (playbackDebit dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure) -
    ((R : ℝ≥0∞)⁻¹ * (∑ r, ∫⁻ p, averagedRepairFrames dep la c hk r T p ∂unifiedMeasure) +
      ∫⁻ p, (R : ℝ≥0∞)⁻¹ * ∑ r, ((lateFrames dep la c hk r T p -
        playbackMaximum dep la c hk r T p : ℕ) : ℝ≥0∞) ∂unifiedMeasure)

theorem averagedPacketCharge_eq_recoveryPacketCharge [population : WorldPrior ℝ] [TimingSupport population] :
    averagedPacketCharge dep la c hk T = recoveryPacketCharge dep la c hk T := by
  let f := fun r p => (repairedLossFrames dep la c hk r T p : ℝ≥0∞)
  let g := fun r p => ((lateFrames dep la c hk r T p -
    playbackMaximum dep la c hk r T p : ℕ) : ℝ≥0∞)
  have hf (r) : Measurable (f r) := measurable_repairedLossFrames dep la c hk r T
  have hm : Measurable (roomMean f) :=
    measurable_const.mul (Finset.measurable_sum _ fun r _ => hf r)
  have he (p) : roomMean (fun r p => (playbackCredit dep la c hk r T p : ℝ≥0∞)) p =
      roomMean f p + roomMean g p := by
    rw [mean_add]
    simp only [roomMean, playbackCredit, Nat.cast_add, f, g]
  unfold averagedPacketCharge recoveryPacketCharge
  change _ - (∫⁻ p, roomMean (fun r p => (playbackCredit dep la c hk r T p : ℝ≥0∞)) p
    ∂unifiedMeasure) = _
  simp_rw [he]
  rw [lintegral_add_left hm, lintegral_mean hf]
  dsimp only [f]
  simp_rw [lintegral_repairedLossFrames]
  rfl

/-- Unconditional missed audio on the full prior, with both original
losses and first successful recoveries averaged at their own ordinals. -/
theorem unifiedTightSolution_longRun_missed_recovery [population : WorldPrior ℝ] [TimingSupport population] :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤
      longRun (fun T => recoveryPacketCharge dep la c hk T) := by
  rw [← funext (fun T => averagedPacketCharge_eq_recoveryPacketCharge dep la c hk T)]
  exact unifiedTightSolution_longRun_missed_averaged dep la c hk

end Recovery

section Retries

private def above (f : ℝ → Bool) (lo : ℝ) :=
  ∫⁻ u, if u < lo then (0 : ℝ≥0∞) else if f u then 1 else 0 ∂unitUniform

private def bandValue (f : ℝ → Bool) (hi lo : ℝ) := if f lo then hi - lo else 0

private theorem above_step {f : ℝ → Bool} {hi lo : ℝ}
    (hl : 0 ≤ lo) (hh : lo ≤ hi) (hu : hi ≤ 1)
    (he : ∀ u, lo ≤ u → u < hi → f u = f lo) :
    above f lo = above f hi + ENNReal.ofReal (bandValue f hi lo) := by
  let s := Set.Iio hi \ Set.Iio lo
  let a : ℝ≥0∞ := if f lo then 1 else 0
  have hs : MeasurableSet s := measurableSet_Iio.diff measurableSet_Iio
  have h (u : ℝ) : (if u < lo then (0 : ℝ≥0∞) else if f u then 1 else 0) =
      (if u < hi then 0 else if f u then 1 else 0) + s.indicator (fun _ => a) u := by
    by_cases hx : u < lo
    · simp [s, hx, hx.trans_le hh]
    by_cases hy : u < hi
    · rw [Set.indicator_of_mem (show u ∈ s from ⟨hy,hx⟩)]
      simp [a, hx, hy, he u (le_of_not_gt hx) hy]
    simp [s, hx, hy]
  unfold above
  simp_rw [h]
  rw [lintegral_add_right _ ((measurable_const (a := a)).indicator hs), lintegral_indicator_const hs]
  have hμ : unitUniform s = ENNReal.ofReal (hi-lo) := by
    unfold s
    rw [measure_sdiff (Set.Iio_subset_Iio hh) measurableSet_Iio.nullMeasurableSet
        (measure_ne_top _ _), uniform_Iio hu, uniform_Iio (hh.trans hu), ENNReal.ofReal_sub _ hl]
  rw [hμ]
  cases hz : f lo <;> simp [bandValue,a,hz]

-- The first two coordinates of retrySteps give the next threshold and
-- the scale of the next backoff. Neither depends on the packet uniform.
abbrev macSteps (p u : ℝ) :=
  retrySteps (· * ·) (· + ·) (fun x y => decide (x < y)) 0 1 p u

private theorem macSteps_data (p u : ℝ) (n : ℕ) :
    (macSteps p u n).1 = p ^ (n+1) ∧ (macSteps p u n).2.1 = 2 ^ n := by
  induction n with
  | zero => exact ⟨(pow_one p).symm, (pow_zero _).symm⟩
  | succ n ih =>
    change (macSteps p u n).1 * p = _ ∧
      (macSteps p u n).2.1 + (macSteps p u n).2.1 = _
    rw [ih.1, ih.2, pow_succ p (n+1), pow_succ (2 : ℝ) n, mul_two]
    exact ⟨rfl,rfl⟩

theorem macSteps_next (p u : ℝ) (n : ℕ) :
    (macSteps p u (n+1)).2.2 =
      if u < p ^ (n+1) then 2 ^ n else (macSteps p u n).2.2 := by
  change (if decide (u < (macSteps p u n).1) then (macSteps p u n).2.1
    else (macSteps p u n).2.2) = _
  simp only [(macSteps_data p u n).1, (macSteps_data p u n).2, decide_eq_true_eq]

private theorem macSteps_stable {p u : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) {k n : ℕ}
    (h : k ≤ n) (hl : p ^ (k+1) ≤ u) :
    (macSteps p u n).2.2 = (macSteps p u k).2.2 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [macSteps_next, ite_eq_right (not_lt.mpr
      ((pow_le_pow_of_le_one hp hu (Nat.succ_le_succ hn)).trans hl)), ih]

variable [pop : WorldPrior ℝ]

private theorem backoff_first {p u : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hl : p ≤ u) :
    macRetryBackoff p u = 0 :=
  macSteps_stable hp hu (Nat.zero_le pop.retryLimit) (by simpa using hl)

/-- Successful retry `k+1` occupies exactly the interval between consecutive
powers of the failure probability. Later tests leave this interval alone. -/
private theorem backoff_band {p u : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) {k : ℕ}
    (hk : k < pop.retryLimit) (hl : p ^ (k+2) ≤ u) (hh : u < p ^ (k+1)) :
    macRetryBackoff p u = 2 ^ k := by
  change (macSteps p u pop.retryLimit).2.2 = _
  rw [macSteps_stable hp hu (k := k+1) hk hl, macSteps_next, ite_eq_left hh]

omit pop in
private theorem bands_end (p : ℝ) (band : ℝ → ℝ) (n : ℕ) :
    (retryBands p band n).2 = p ^ (n+1) := by
  induction n with
  | zero => exact (pow_one p).symm
  | succ n ih =>
    change (retryBands p band n).2 * p = _
    rw [ih, pow_succ p (n+1)]

private def bandSum (p : ℝ) (f : ℝ → Bool) (n : ℕ) :=
  (retryBands p (fun hi => bandValue f hi (hi*p)) n).1

omit pop in
private theorem bandSum_zero (p : ℝ) (f : ℝ → Bool) :
    bandSum p f 0 = bandValue f 1 p := by
  change bandValue f 1 (1*p) = _
  rw [one_mul]

omit pop in
private theorem bandSum_step (p : ℝ) (f : ℝ → Bool) (n : ℕ) :
    bandSum p f (n+1) = bandSum p f n + bandValue f (p^(n+1)) (p^(n+2)) := by
  let z := (retryBands p (fun hi => bandValue f hi (hi*p)) n).2
  change bandSum p f n + bandValue f z (z*p) = _
  rw [show z = p^(n+1) from bands_end .., pow_succ p (n+1)]

omit pop in
private theorem bandSum_nonneg {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (f : ℝ → Bool) (n : ℕ) :
    0 ≤ bandSum p f n := by
  have hn {a b : ℝ} (h : b ≤ a) : 0 ≤ bandValue f a b := by
    unfold bandValue
    split
    · exact sub_nonneg.mpr h
    · exact le_rfl
  induction n with
  | zero => rw [bandSum_zero]; exact hn hu
  | succ n ih =>
    rw [bandSum_step]
    exact add_nonneg ih (hn (pow_le_pow_of_le_one hp hu (Nat.le_succ _)))

private theorem retry_total {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (f : ℝ → Bool)
    (hf : ∀ u v, macRetryBackoff p u = macRetryBackoff p v → f u = f v)
    (n : ℕ) (hn : n ≤ pop.retryLimit) :
    above f (p^(n+1)) = ENNReal.ofReal (bandSum p f n) := by
  induction n with
  | zero =>
    rw [bandSum_zero, pow_one]
    have he (u : ℝ) : (if u < p then (0 : ℝ≥0∞) else if f u then 1 else 0) =
        (if u < p then 0 else if f p then 1 else 0) := by
      split
      · rfl
      next h =>
        rw [hf u p ((backoff_first hp hu (le_of_not_gt h)).trans (backoff_first hp hu le_rfl).symm)]
    unfold above
    simp_rw [he]
    rw [uniform_if hu]
    cases hx : f p <;> simp [bandValue,hx,ENNReal.ofReal_sub _ hp]
  | succ n ih =>
    have hpow : p^(n+2) ≤ p^(n+1) := pow_le_pow_of_le_one hp hu (Nat.le_succ _)
    have hband : 0 ≤ bandValue f (p^(n+1)) (p^(n+2)) := by
      unfold bandValue
      split
      · exact sub_nonneg.mpr hpow
      · exact le_rfl
    rw [above_step (pow_nonneg hp _) hpow (pow_le_one₀ hp hu),
      ih ((Nat.le_succ n).trans hn), bandSum_step, ENNReal.ofReal_add (bandSum_nonneg hp hu f n) hband]
    intro u hl hh
    exact hf _ _ ((backoff_band hp hu hn hl hh).trans
      (backoff_band hp hu hn le_rfl (hl.trans_lt hh)).symm)

/-- The MAC and the independent drop draw can be integrated together.
Within one retry interval the physical observation time is fixed. -/
theorem retryMass_integral {p d : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → Bool)
    (hf : ∀ u v, macRetryBackoff p u = macRetryBackoff p v → f u = f v) :
    (∫⁻ u, ∫⁻ v, if v < d then (0 : ℝ≥0∞) else if u < p^(pop.retryLimit+1) then 0 else if f u then 1 else 0
      ∂unitUniform ∂unitUniform) = ENNReal.ofReal (retryMass p d f) := by
  simp_rw [uniform_if hd.2, zero_mul, zero_add]
  rw [lintegral_mul_const' _ _ (by finiteness)]
  change above f (p^(pop.retryLimit+1)) * _ = _
  rw [retry_total hp.1 hp.2 f hf _ le_rfl, mul_comm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hd.1,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hd.2)]
  rfl

open Unisono.Solutions.Adaptive.UnifiedBoundKernel (retryDelayMass retrySeries)

private def lateBand (weight scale slack e : ℝ) : ℝ≥0∞ :=
  (Set.Ioi (slack / scale)).indicator (fun _ => ENNReal.ofReal weight) e

omit pop in
private theorem measurable_lateBand (w t h : ℝ) : Measurable (lateBand w t h) :=
  measurable_const.indicator measurableSet_Ioi

omit pop in
private theorem lateBand_integral {w t h : ℝ} (hw : 0 ≤ w) (ht : 0 < t) (hh : 0 ≤ h) :
    ∫⁻ e, lateBand w t h e ∂unitExp = ENNReal.ofReal (w * Real.exp (-h / t)) := by
  unfold lateBand
  rw [lintegral_indicator_const measurableSet_Ioi, unitExp_Ioi (div_nonneg hh ht.le),
    neg_div, ENNReal.ofReal_mul hw]

private theorem lateBand_eq {p t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (e a b : ℝ)
    (hb : 0 < macRetryBackoff p b) :
    ENNReal.ofReal (bandValue (fun u => decide (h < macRetryBackoff p u * t * max 0 e)) a b) =
      lateBand (a-b) (macRetryBackoff p b * t) h e := by
  have he : h < macRetryBackoff p b * t * max 0 e ↔ h / (macRetryBackoff p b * t) < e := by
    rw [mul_comm, ← div_lt_iff₀ (mul_pos hb ht), lt_max_iff,
      or_iff_right (not_lt.mpr (div_nonneg hh (mul_pos hb ht).le))]
  simp only [lateBand, Set.indicator, Set.mem_Ioi, bandValue, decide_eq_true_eq, he]
  split <;> simp

section DelaySeries
omit pop

-- A successful retry k+1 has backoff 2^k. Keep the expansion local to
-- the proof so the shared evaluator still needs only one exponential.
private def delaySum (p t h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => delaySum p t h n +
      (p^(n+1) - p^(n+2)) * Real.exp (-h / (2^n * t))

private theorem delaySum_nonneg {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (t h : ℝ) (n : ℕ) :
    0 ≤ delaySum p t h n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg ih (mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_of_le_one hp hu (Nat.le_succ _))) (Real.exp_pos _).le)

private theorem series_extend (p x : ℝ) (n : ℕ) :
    (retrySeries p x (n+1)).1 = (retrySeries p (x*x) n).1 ∧
    (retrySeries p x (n+1)).2 = (retrySeries p (x*x) n).2 + p^(n+1)*x := by
  induction n with
  | zero =>
    change x*x = x*x ∧ x*x + p*x = x*x + p^1*x
    rw [pow_one]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    let a := retrySeries p x (n+1)
    let b := retrySeries p (x*x) n
    change a.1 = b.1 ∧ a.2 = b.2 + p^(n+1)*x at ih
    change a.1*a.1 = b.1*b.1 ∧ a.1*a.1 + p*a.2 = b.1*b.1 + p*b.2 + p^(n+2)*x
    rw [ih.1, ih.2, pow_succ p (n+1)]
    exact ⟨rfl, by ring⟩

private theorem delaySum_series (p t h : ℝ) (n : ℕ) :
    delaySum p t h (n+1) =
      p*(1-p)*(retrySeries p (Real.exp (-h / (2^n*t))) n).2 := by
  induction n with
  | zero =>
    change 0 + (p^1-p^2) * Real.exp (-h / (2^0*t)) = p*(1-p)*Real.exp (-h / (2^0*t))
    ring
  | succ n ih =>
    have hhalf : Real.exp (-h / (2^(n+1)*t)) * Real.exp (-h / (2^(n+1)*t)) =
        Real.exp (-h / (2^n*t)) := by
      rw [← Real.exp_add, pow_succ]
      congr 1
      ring
    rw [delaySum, (series_extend ..).2, hhalf, ih, pow_succ p (n+2)]
    ring

private theorem delaySum_le {p t h : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ht : 0 < t)
    (hh : 0 ≤ h) (m n : ℕ) (hn : n ≤ m) :
    delaySum p t h n ≤ (p - p^(n+1)) * Real.exp (-h / (2^(m-1)*t)) := by
  induction n with
  | zero => simp only [delaySum, Nat.zero_add, pow_one, sub_self, zero_mul, le_refl]
  | succ n ih =>
    have hs : p^(n+2) ≤ p^(n+1) := pow_le_pow_of_le_one hp hu (Nat.le_succ (n+1))
    have he : Real.exp (-h / (2^n*t)) ≤ Real.exp (-h / (2^(m-1)*t)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hh (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) ht.le)
    rw [delaySum]
    refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs))).trans ?_
    exact le_of_eq (by ring)

end DelaySeries

private theorem retryDelayMass_eq (p t h : ℝ) :
    retryDelayMass p t h = delaySum p t h pop.retryLimit := by
  unfold retryDelayMass
  cases pop.retryLimit with
  | zero => rfl
  | succ n =>
    have hs : (sQ (2 ^ n) 1 : ℝ) = 2 ^ n := by
      change (((2 : ℤ) ^ n : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = _
      norm_num
    rw [delaySum_series]
    change p*(1-p)*(retrySeries p (Real.exp (-(h / (sQ (2^n) 1*t)))) n).2 = _
    rw [hs, neg_div]

/-- Charge each successful retry at the delay tail of the last permitted retry.
When no retry is allowed the prefactor vanishes. -/
theorem retryDelayMass_le_longest {p t h : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : 0 < t) (hh : 0 ≤ h) :
    retryDelayMass p t h ≤
      (p - p^(pop.retryLimit+1)) * Real.exp (-h / (2^(pop.retryLimit-1)*t)) := by
  rw [retryDelayMass_eq]
  exact delaySum_le hp hu ht hh _ _ le_rfl

private theorem bandSum_integral {p t h : ℝ} (hp : 0 < p) (hu : p < 1) (ht : 0 < t)
    (hh : 0 ≤ h) (n : ℕ) (hn : n ≤ pop.retryLimit) :
    (∫⁻ e, ENNReal.ofReal (bandSum p
      (fun u => decide (h < macRetryBackoff p u * t * max 0 e)) n) ∂unitExp) =
    ENNReal.ofReal (delaySum p t h n) := by
  induction n with
  | zero =>
    simp only [bandSum_zero, bandValue, backoff_first hp.le hu.le le_rfl, zero_mul,
      decide_eq_true_eq, ite_eq_right (not_lt.mpr hh), ENNReal.ofReal_zero,
      lintegral_zero, delaySum]
  | succ n ih =>
    have hpow : p^(n+2) < p^(n+1) := by
      rw [pow_succ p (n+1)]
      exact mul_lt_of_lt_one_right (pow_pos hp _) hu
    have hb := backoff_band hp.le hu.le hn le_rfl hpow
    have he (e : ℝ) :
        let f := fun u => decide (h < macRetryBackoff p u * t * max 0 e)
        ENNReal.ofReal (bandSum p f (n+1)) = ENNReal.ofReal (bandSum p f n)
          + lateBand (p^(n+1)-p^(n+2)) (2^n*t) h e := by
      intro f
      have hval : 0 ≤ bandValue f (p^(n+1)) (p^(n+2)) := by
        unfold bandValue
        split
        · exact sub_nonneg.mpr hpow.le
        · exact le_rfl
      rw [bandSum_step, ENNReal.ofReal_add (bandSum_nonneg hp.le hu.le _ _) hval]
      unfold f
      rw [lateBand_eq ht hh e _ _ (by rw [hb]; positivity), hb]
    simp_rw [he]
    have hw := sub_nonneg.mpr hpow.le
    rw [lintegral_add_right _ (measurable_lateBand ..), ih (by omega),
      lateBand_integral hw (by positivity) hh,
      ← ENNReal.ofReal_add (delaySum_nonneg hp.le hu.le t h n) (mul_nonneg hw (Real.exp_pos _).le)]
    rfl

/-- Integrating the same retry test used to price repairs gives the
single-exponential forecast, discounted for independent drops. -/
theorem retryDelayMass_integral {p d t h : ℝ} (hp : 0 < p) (hu : p < 1)
    (hd : d ≤ 1) (ht : 0 < t) (hh : 0 ≤ h) :
    (∫⁻ e, ENNReal.ofReal (retryMass p d
        (fun u => decide (h < macRetryBackoff p u * t * max 0 e))) ∂unitExp) =
      ENNReal.ofReal ((1-d) * retryDelayMass p t h) := by
  change (∫⁻ e, ENNReal.ofReal ((1-d) * bandSum p
    (fun u => decide (h < macRetryBackoff p u * t * max 0 e)) pop.retryLimit) ∂unitExp) = _
  simp_rw [ENNReal.ofReal_mul (sub_nonneg.mpr hd)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, bandSum_integral hp hu ht hh _ le_rfl,
    retryDelayMass_eq]

end Retries

section SendTime

open Unisono.Solutions.Adaptive (coded_step handle_views_eq sendsAt numberAt countTo
  countTo_le countTo_succ)

variable {M : Type} (σ : CodedSolution H R M) (w : World H R) (la : ℕ+) (i j : H)

theorem sent_step (n : ℕ) :
    (σ.states w la (n+1)).sentCount i j = (σ.states w la n).sentCount i j +
      (sendsAt σ w la n i).countP (fun x => decide (x.1 = j)) := by
  obtain ⟨h,obs,st,hv,hc,_,_,_,hv',hc',_⟩ := coded_step σ w la n
  have send (t : Time) (held : Finset ℕ) (xs : List (H × M × CodedSend)) (s : CodedState H R M) :
      (s.sendAll w h t held xs).sentCount i j = s.sentCount i j +
        if i = h then xs.countP (fun x => decide (x.1 = j)) else 0 := by
    induction xs generalizing s with
    | nil => simp [CodedState.sendAll]
    | cons x xs ih =>
      change ((s.send w h t x.1 x.2.1 (x.2.2.authorize held)).sendAll w h t held xs).sentCount i j = _
      rw [ih]
      by_cases hi : i = h
      · subst i
        by_cases hj : x.1 = j
        · simp [CodedState.send, hj]; omega
        simp [CodedState.send, hj, Ne.symm hj]
      simp [CodedState.send,hi]
  rw [hc', sendsAt, hv', handle_views_eq]
  change ((st.observe w h _ obs).sendAll w h _ _ _).sentCount i j = _
  rw [send]
  by_cases he : i = h
  · subst i
    simp [CodedState.observe,hv,hc]
  simp [CodedState.observe,he,hv,hc]

/-- The send time of one directed packet ordinal, including control
traffic. The choice is irrelevant if this ordinal is never emitted. -/
def issuedAt (q : ℕ) : Time :=
  if he : ∃ n, q < (σ.states w la (n+1)).sentCount i j then σ.eventTime w la (Nat.find he)
  else 0

private theorem issuedStep_eq {n l : ℕ} {msg : M} {cs : CodedSend}
    (hs : (sendsAt σ w la n i)[l]? = some (j,msg,cs)) :
    ∃ he : ∃ m, numberAt σ w la i j n l < (σ.states w la (m+1)).sentCount i j,
      Nat.find he = n := by
  have hm : Monotone (fun m => (σ.states w la m).sentCount i j) :=
    monotone_nat_of_le_succ fun m => (Nat.le_add_right _ _).trans (sent_step σ w la i j m).ge
  have hx : numberAt σ w la i j n l < (σ.states w la (n+1)).sentCount i j := by
    rw [sent_step, numberAt]
    have hu := countTo_le (sendsAt σ w la n i) (l+1) j
    rw [countTo_succ hs rfl] at hu
    exact Nat.add_lt_add_left hu _
  have he : ∃ m, numberAt σ w la i j n l < (σ.states w la (m+1)).sentCount i j := ⟨n,hx⟩
  have hn : Nat.find he = n := by
    refine le_antisymm (Nat.find_min' he hx) (le_of_not_gt fun h => ?_)
    exact (not_lt_of_ge ((hm h).trans (Nat.le_add_right _ _))) (Nat.find_spec he)
  exact ⟨he,hn⟩

private theorem issuedAt_eq {n l : ℕ} {msg : M} {cs : CodedSend}
    (hs : (sendsAt σ w la n i)[l]? = some (j,msg,cs)) :
    issuedAt σ w la i j (numberAt σ w la i j n l) = σ.eventTime w la n := by
  obtain ⟨he,hn⟩ := issuedStep_eq σ w la i j hs
  rw [issuedAt,dite_eq_left he,hn]

private theorem same_decision (w' : World H R) (hc : w.clock = w'.clock)
    (hs : w.source = w'.source) (hd : w.speaker = w'.speaker) (ht : w.target = w'.target)
    (hi : w.sender = w'.sender) (hj : w.host = w'.host)
    (n : ℕ) (he : σ.states w la n = σ.states w' la n) :
    σ.eventTime w la n = σ.eventTime w' la n ∧
    sendsAt σ w la n i = sendsAt σ w' la n i ∧
    (σ.states w la (n+1)).held i = (σ.states w' la (n+1)).held i := by
  have hk (st : State H R (M × CodedSend)) : st.key w = st.key w' := by
    funext d
    cases d with
    | handed _ => simp only [State.key,hs]
    | asked _ _ => simp only [State.key,hd]
    | arrival _ => simp only [State.key, World.hostIndex, hi,hj]
    | timer _ => rfl
  have hp (st : CodedState H R M) :
      (st.step σ w la).views = (st.step σ w' la).views ∧
      (st.step σ w la).held i = (st.step σ w' la).held i := by
    unfold CodedState.step
    rw [hk]
    cases earliest (st.toState.key w') st.toState.due with
    | none => exact ⟨rfl,rfl⟩
    | some d =>
      dsimp only
      cases d with
      | handed b => simp only [hi,hs,ht,handle_views_eq,CodedState.handle_held,hc,and_self]
      | asked r b => simp only [hj,hd,handle_views_eq,CodedState.handle_held,hc,and_self]
      | arrival m =>
        dsimp only
        cases st.inFlight[m]? <;>
          simp only [handle_views_eq,CodedState.handle_held,hc,and_self]
      | timer m =>
        dsimp only
        cases st.timers[m]? <;> simp only [handle_views_eq,CodedState.handle_held,hc,and_self]
  constructor
  · unfold CodedSolution.eventTime
    rw [he,hk]
  unfold sendsAt
  simp only [CodedSolution.states,he,(hp _).1,(hp _).2,and_true]
  rfl

end SendTime

section Opportunity
open Unisono.Solutions.Adaptive (sendsAt numberAt countTo fecGroup)
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b q : ℕ)

/-- A symbol authorized to leave at q, even when the network loses it. -/
def offered [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (p : UnifiedSpace H R) (i : ℕ) : Prop :=
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let k := DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn)
  ∃ n l msg cs, numberAt σ w la dep.sender (dep.host r) n l = q ∧
    (sendsAt σ w la n dep.sender)[l]? = some (dep.host r,msg,cs) ∧
    CodedSend.authorize ((σ.states w la (n+1)).held dep.sender) cs =
      .fec (fecGroup k (AlgConfig.ofDeployment dep).capBlock (b/k)) i

omit [Fintype H] in
/-- A directed packet ordinal identifies at most one authorized symbol,
including when a batch interleaves multiple destinations. -/
theorem offered_unique [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (p : UnifiedSpace H R) {i i' : ℕ}
    (hi : offered dep la c r b q kn p i) (hi' : offered dep la c r b q kn p i') : i = i' := by
  let σ := unifiedTightSolution dep la c kn
  let w := unifiedWorld dep p
  let dst := dep.host r
  obtain ⟨n,l,m,s,hq,hs,ha⟩ := hi
  obtain ⟨n',l',m',s',hq',hs',ha'⟩ := hi'
  have hn := issuedStep_eq σ w la dep.sender dst hs
  have hn' := issuedStep_eq σ w la dep.sender dst hs'
  rw [hq] at hn
  rw [hq'] at hn'
  obtain ⟨_,hn⟩ := hn
  obtain ⟨_,hn'⟩ := hn'
  have hn'' := hn.symm.trans hn'
  clear hn hn'
  subst n'
  unfold numberAt at hq hq'
  have hl := Nat.add_left_cancel (hq.trans hq'.symm)
  have hm := Unisono.Solutions.Adaptive.countTo_mono (sendsAt σ w la n dep.sender) dst
  have he : l = l' := by
    rcases lt_trichotomy l l' with h | h | h
    · have hx := hm (show l+1 ≤ l' from h)
      dsimp only [σ,w,dst] at hx
      rw [Unisono.Solutions.Adaptive.countTo_succ (j := dep.host r) hs rfl,hl] at hx
      exact (Nat.not_succ_le_self _ hx).elim
    · exact h
    · have hx := hm (show l'+1 ≤ l from h)
      dsimp only [σ,w,dst] at hx
      rw [Unisono.Solutions.Adaptive.countTo_succ (j := dep.host r) hs' rfl,← hl] at hx
      exact (Nat.not_succ_le_self _ hx).elim
  subst l'
  obtain rfl : s = s' := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))).2).2
  exact (CodedSend.fec.inj (ha.symm.trans ha')).2

theorem measurable_offered [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (i : ℕ) :
    MeasurableSet {p | offered dep la c r b q kn p i} := by
  let : MeasurableSpace H := ⊤
  let : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  let k := DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn)
  let code := CodedSend.fec (fecGroup k (AlgConfig.ofDeployment dep).capBlock (b/k)) i
  simp only [offered, exists_and_left, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun l => ?_
  obtain ⟨hn,hc⟩ := measurable_send_code dep la r (unifiedWorld_measurableWorld dep)
    (unifiedTightSolution_codedMeasurable dep la c kn) n l code
  exact (hn (measurableSet_singleton q)).inter hc

def sendInstant [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (p : UnifiedSpace H R) :=
  issuedAt (unifiedTightSolution dep la c kn) (unifiedWorld dep p) la dep.sender (dep.host r) q

def packetTimely [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : Prop :=
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let w := unifiedWorld dep p
  ∃ t, w.network.deliver dep.sender (dep.host r) (sendInstant dep la c r q kn p) q = some t ∧
    physicalDelay cfg tp r (w.source.capture (b * cfg.capBlock)) t ≤ physicalPrice dep la c hk p r b

/-- The prefix strictly before q is empty at ordinal zero. -/
def timelyBefore [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (i : ℕ) : Prop :=
  0 < q ∧ timelyThrough dep la c hk r b p (q-1) i

def recoveredBefore [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : Prop :=
  let tp := tightParamsOfDeployment dep la c kn
  (repair (DerivedParams.fecKPos tp) tp.fecParities b fun i =>
    decide (timelyBefore dep la c hk r b q p i)).isSome

theorem recoveredBefore_iff [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    (∃ j, j < q ∧ recoveredThrough dep la c hk r b p j) ↔
      recoveredBefore dep la c hk r b q p := by
  by_cases hq : 0 < q
  · simp only [recoveredBefore,timelyBefore,hq,true_and]
    constructor
    · rintro ⟨j,hj,hr⟩
      refine repair_mono _ _ _ _ _ ?_ hr
      exact fun i hi => decide_eq_true (through_mono dep la c hk r b p
        (Nat.le_sub_one_of_lt hj) (of_decide_eq_true hi))
    exact fun h => ⟨q-1,by omega,h⟩
  have hp := (DerivedParams.fecKPos (tightParamsOfDeployment dep la c kn)).pos
  have hzero : q = 0 := by omega
  simp [hzero,recoveredBefore,timelyBefore,repair,Nat.not_le.mpr hp]

/-- This next symbol, if timely, would turn an unrecovered block into
a recovered block. The test excludes duplicates and excess parity. -/
def pivotal [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : Prop :=
  let tp := tightParamsOfDeployment dep la c kn
  ¬recoveredBefore dep la c hk r b q p ∧
    (repair (DerivedParams.fecKPos tp) tp.fecParities b fun i =>
      decide (timelyBefore dep la c hk r b q p i ∨ offered dep la c r b q kn p i)).isSome

theorem through_succ [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (i : ℕ) :
    timelyThrough dep la c hk r b p q i ↔
      timelyBefore dep la c hk r b q p i ∨
        offered dep la c r b q kn p i ∧ packetTimely dep la c hk r b q p := by
  constructor
  · rintro ⟨n,l,hle,⟨m,s,hs,ha⟩,t,hd,ht⟩
    rcases hle.eq_or_lt with h | h
    · refine Or.inr ⟨⟨n,l,m,s,h,hs,ha⟩,t,?_,ht⟩
      dsimp only [sendInstant]
      rw [← h,issuedAt_eq _ _ _ _ _ hs]
      exact hd
    exact .inl ⟨Nat.zero_lt_of_lt h,n,l,Nat.le_sub_one_of_lt h,⟨m,s,hs,ha⟩,t,hd,ht⟩
  · rintro (⟨_,ht⟩ | ⟨⟨n,l,m,s,h,hs,ha⟩,t,hd,ht⟩)
    · exact through_mono dep la c hk r b p (Nat.sub_le _ _) ht
    refine ⟨n,l,h.le,⟨m,s,hs,ha⟩,t,?_,ht⟩
    dsimp only [sendInstant] at hd
    rw [← h,issuedAt_eq _ _ _ _ _ hs] at hd
    exact hd

theorem firstRepair_iff [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    firstRepair dep la c hk r b p q ↔
      pivotal dep la c hk r b q p ∧ packetTimely dep la c hk r b q p := by
  rw [firstRepair,recoveredBefore_iff]
  by_cases h : packetTimely dep la c hk r b q p
  · have hr := through_succ dep la c hk r b q p
    simp only [h,and_true] at hr
    have hf : (fun i => decide (timelyThrough dep la c hk r b p q i)) =
        fun i => decide (timelyBefore dep la c hk r b q p i ∨ offered dep la c r b q kn p i) :=
      funext fun i => decide_eq_decide.mpr (hr i)
    simp only [pivotal,recoveredThrough,hf,h,true_and,and_comm]
  have hr := through_succ dep la c hk r b q p
  simp only [h,and_false,or_false] at hr
  have hf : timelyThrough dep la c hk r b p q = timelyBefore dep la c hk r b q p :=
    funext fun i => propext (hr i)
  simp only [recoveredThrough,recoveredBefore,hf,h,and_false,and_not_self]

private theorem pivotal_offer [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (h : pivotal dep la c hk r b q p) :
    ∃ i, offered dep la c r b q kn p i := by
  by_contra he
  have hn (i) : ¬offered dep la c r b q kn p i := fun hi => he ⟨i,hi⟩
  have h' := h.2
  simp only [hn,or_false] at h'
  exact h.1 h'

variable (θ : HyperSpace H R) {ω ω' : DynSpace H R}
  (heq : ∀ d : DynCoord H R, ¬ isLinkPktCoordGe dep.sender (dep.host r) q d → ω d = ω' d)

include heq in
omit [Fintype H] in
private theorem transfer_decision [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (n l : ℕ)
    (h : numberAt (unifiedTightSolution dep la c kn) (unifiedWorld dep (θ,ω))
      la dep.sender (dep.host r) n l ≤ q) :
    let σ := unifiedTightSolution dep la c kn
    let w := unifiedWorld dep (θ,ω)
    let w' := unifiedWorld dep (θ,ω')
    σ.eventTime w la n = σ.eventTime w' la n ∧
    sendsAt σ w la n dep.sender = sendsAt σ w' la n dep.sender ∧
    (σ.states w la (n+1)).held dep.sender = (σ.states w' la (n+1)).held dep.sender ∧
    numberAt σ w la dep.sender (dep.host r) n l =
      numberAt σ w' la dep.sender (dep.host r) n l := by
  intro σ w w'
  have hle : (σ.states w la n).sentCount dep.sender (dep.host r) ≤ q :=
    (Nat.le_add_right _ _).trans h
  have hs : σ.states w la n = σ.states w' la n :=
    states_eq_of_pktCoords_eq_lt σ dep la θ dep.sender (dep.host r) q heq n hle
  obtain ⟨hc,hd,hsp,ht,_⟩ := unifiedWorld_eq_off_pktGe dep θ dep.sender (dep.host r) q heq
  obtain ⟨he,ha,hh⟩ := same_decision σ w la dep.sender w' hc hd hsp ht rfl rfl n hs
  refine ⟨he,ha,hh,?_⟩
  unfold numberAt
  rw [ha,hs]

include heq in
omit [Fintype H] in
private theorem transfer_offer [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (i : ℕ)
    (h : offered dep la c r b q kn (θ,ω) i) :
    offered dep la c r b q kn (θ,ω') i ∧
      sendInstant dep la c r q kn (θ,ω) = sendInstant dep la c r q kn (θ,ω') := by
  obtain ⟨n,l,m,s,hq,hs,ha⟩ := h
  obtain ⟨ht,he,hh,hn⟩ := transfer_decision dep la c r q θ heq kn n l hq.le
  have hs' := hs
  rw [he] at hs'
  refine ⟨⟨n,l,m,s,hn.symm.trans hq,hs',by rw [← hh]; exact ha⟩,?_⟩
  unfold sendInstant
  conv_lhs => rw [← hq,issuedAt_eq _ _ _ _ _ hs]
  rw [← hq, hn,issuedAt_eq _ _ _ _ _ hs']
  exact ht

include heq in
theorem transfer_earlier [population : WorldPrior ℝ] [TimingSupport population] (hq : 0 < q)
    (hprice : physicalPrice dep la c hk (θ,ω) r b = physicalPrice dep la c hk (θ,ω') r b)
    (i : ℕ) (h : timelyThrough dep la c hk r b (θ,ω) (q-1) i) :
    timelyThrough dep la c hk r b (θ,ω') (q-1) i := by
  obtain ⟨n,l,hle,⟨m,s,hs,ha⟩,t,hd,ht⟩ := h
  obtain ⟨he,hb,hh,hn⟩ := transfer_decision dep la c r q θ heq kn n l
    (hle.trans (Nat.sub_le _ _))
  obtain ⟨_,hsrc,_,_,hnet⟩ := unifiedWorld_eq_off_pktGe dep θ dep.sender (dep.host r) q heq
  rw [(hnet _ _ _ _ (.inr (.inr (hle.trans_lt (Nat.sub_lt hq (by decide)))))).1,he,hn] at hd
  rw [hprice,hsrc] at ht
  rw [hb] at hs
  rw [hh] at ha
  exact ⟨n,l,hn.ge.trans hle,⟨m,s,hs,ha⟩,t,hd,ht⟩

include heq in
private theorem transfer_pivotal [population : WorldPrior ℝ] [TimingSupport population]
    (hp : physicalPrice dep la c hk (θ,ω) r b = physicalPrice dep la c hk (θ,ω') r b) :
    pivotal dep la c hk r b q (θ,ω) ↔ pivotal dep la c hk r b q (θ,ω') := by
  have hrev := fun d hd => (heq d hd).symm
  have h1 : timelyBefore dep la c hk r b q (θ,ω) =
      timelyBefore dep la c hk r b q (θ,ω') := funext fun i => propext
    (and_congr_right fun hq =>
      ⟨transfer_earlier dep la c hk r b q θ heq hq hp i,
        transfer_earlier dep la c hk r b q θ hrev hq hp.symm i⟩)
  have h2 : offered dep la c r b q kn (θ,ω) = offered dep la c r b q kn (θ,ω') :=
    funext fun i => propext
      ⟨fun h => (transfer_offer dep la c r b q θ heq kn i h).1,
       fun h => (transfer_offer dep la c r b q θ hrev kn i h).1⟩
  simp only [pivotal,recoveredBefore,h1,h2]

end Opportunity

section PhysicalRetry
open PathSample
open Unisono.Spec.Processes (backlog)

variable (dep : Deployment H R) (p : UnifiedSpace H R) (i j : H) (q : ℕ) (s : Time)

/-- Redraw the retry and independent drop uniforms of one transmission.
In particular, neither the jitter nor the retry slot is redrawn. -/
def redrawPacket (u v : ℝ) : UnifiedSpace H R :=
  redrawCoordinate (.pktDropU i j q) (redrawCoordinate (.pktMacU i j q) p u) v

omit [DecidableEq H] in
theorem redraw_off (u v : ℝ) {m : ℕ} (hm : m ≤ q) (d : DynCoord H R)
    (hd : ¬isLinkPktCoordGe i j m d) :
    p.2 d = (redrawPacket p i j q u v).2 d := by
  have ha : d ≠ .pktMacU i j q := by rintro rfl; exact hd ⟨rfl,rfl,hm⟩
  have hb : d ≠ .pktDropU i j q := by rintro rfl; exact hd ⟨rfl,rfl,hm⟩
  simp only [redrawPacket,redrawCoordinate,Function.update_of_ne hb,Function.update_of_ne ha]

private theorem macRateAt_valid [population : WorldPrior ℝ] [support : TimingSupport population] :
    macRateAt dep p i j s ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc := support.fractions population.failureCap (by simp [WorldPrior.fractions])
  exact ⟨mul_pos hc.1 (sigmoid_pos _),
    (mul_le_of_le_one_right hc.1.le (sigmoid_lt_one _).le).trans_lt hc.2⟩

def retryObservation [WorldPrior ℝ] (u v : ℝ) : Time :=
  observed (extractHyper p.1) (extractDyn (redrawPacket p i j q u v).2) dep i j s q

private theorem retryObservation_eq [WorldPrior ℝ] (u v u' v' : ℝ)
    (h : macRetryBackoff (macRateAt dep p i j s) u = macRetryBackoff (macRateAt dep p i j s) u') :
    retryObservation dep p i j q s u v = retryObservation dep p i j q s u' v' := by
  have he (a b : ℝ) (d : DynCoord H R) (hd : ¬ isLinkPktCoordGe i j q d) :
      extractDyn (redrawPacket p i j q a b).2 d = extractDyn p.2 d := by
    unfold extractDyn
    rw [← redraw_off p i j q a b le_rfl d hd]
  have hj (a b : ℝ) : extractDyn (redrawPacket p i j q a b).2 (.pktJitExp i j q) =
      extractDyn p.2 (.pktJitExp i j q) := by
    unfold extractDyn redrawPacket redrawCoordinate; dsimp only
    rw [Function.update_of_ne (by nofun),Function.update_of_ne (by nofun)]
  have hx (a b : ℝ) : extractDyn (redrawPacket p i j q a b).2 (.pktMacExp i j q) =
      extractDyn p.2 (.pktMacExp i j q) := by
    unfold extractDyn redrawPacket redrawCoordinate; dsimp only
    rw [Function.update_of_ne (by nofun),Function.update_of_ne (by nofun)]
  have hm (a b : ℝ) : extractDyn (redrawPacket p i j q a b).2 (.pktMacU i j q) = a := by
    change Function.update (Function.update p.2 (.pktMacU i j q) a) (.pktDropU i j q) b
      (.pktMacU i j q) = a
    rw [Function.update_of_ne (by nofun),Function.update_self]
  have hp (a b : ℝ) (x : H) : hostPaused (extractHyper p.1)
      (extractDyn (redrawPacket p i j q a b).2) x = hostPaused (extractHyper p.1) (extractDyn p.2) x := by
    funext t; unfold hostPaused; simp only [he a b (.hostPauseCells x _ _) id]
  have hl (a b : ℝ) : linkPaused (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i j =
      linkPaused (extractHyper p.1) (extractDyn p.2) i j := by
    funext t; unfold linkPaused; simp only [he a b (.linkPauseCells i j _ _) id]
  have hs (a b : ℝ) : mediumStorm (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i =
      mediumStorm (extractHyper p.1) (extractDyn p.2) i := by
    funext t; unfold mediumStorm; simp only [he a b (.hostStormCells i _ _) id]
  have hc (a b : ℝ) : channelStorm (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) =
      channelStorm (extractHyper p.1) (extractDyn p.2) := by
    funext t; unfold channelStorm; simp only [he a b (.chStormCells _ _) id]
  have heq (a b : ℝ) : baseSplit (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) =
      baseSplit (extractHyper p.1) (extractDyn p.2) := by
    funext x y; unfold baseSplit; simp only [he a b (.pairSplitG _) id]
  have txJit_eq (a b t : ℝ) :
      txJitter (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i t =
      txJitter (extractHyper p.1) (extractDyn p.2) i t := by
    unfold txJitter
    rw [he a b (.txJitCount i) id]
    simp only [he a b (.txJitExp i _) id]
  have rxJit_eq (a b t : ℝ) :
      rxJitter (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) j t =
      rxJitter (extractHyper p.1) (extractDyn p.2) j t := by
    unfold rxJitter
    rw [he a b (.rxJitCount j) id]
    simp only [he a b (.rxJitExp j _) id]
  have routeJump_eq (a b r t : ℝ) :
      dynBaseDelay (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i j r t =
      dynBaseDelay (extractHyper p.1) (extractDyn p.2) i j r t := by
    unfold dynBaseDelay
    rw [he a b (.routeJumpCount i j) id]
    simp only [he a b (.routeJumpExp i j _) id]
  have ownJit_eq (a b t : ℝ) :
      ownJitter (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i j t =
      ownJitter (extractHyper p.1) (extractDyn p.2) i j t := by
    unfold ownJitter
    rw [he a b (.ownJitCount i j) id]
    simp only [he a b (.ownJitExp i j _) id]
  have hmhol (a b : ℝ) : macHolPaused (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i j =
      macHolPaused (extractHyper p.1) (extractDyn p.2) i j := by
    funext t; unfold macHolPaused; simp only [he a b (.macHolCells i j _ _) id]
  have hbeacon (a b t : ℝ) :
      beaconWait (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i j t =
      beaconWait (extractHyper p.1) (extractDyn p.2) i j t := by
    unfold beaconWait
    rw [he a b (.linkBeaconPhaseU i j) id]
  have hpj (a b t : ℝ) :
      pktJitter (extractHyper p.1) (extractDyn (redrawPacket p i j q a b).2) i j t q =
      pktJitter (extractHyper p.1) (extractDyn p.2) i j t q := by
    unfold pktJitter
    rw [hj]
  simp only [macRateAt, released,channelTime,leaves] at h
  simp only [retryObservation, observed,reaches,arrivesAtRx,released,channelTime,leaves,hp,hl,hs,hc,heq,
    macRetryDelay,hm,h,txNicBase,rxNicBase,txJit_eq,rxJit_eq,routeJump_eq,ownJit_eq,
    hpj,hbeacon,hmhol,hx,he _ _ (.hostNicSplitG _) id]

end PhysicalRetry

section RetryBudget
open Unisono.Solutions.Adaptive.UnifiedBoundKernel (retryDelayMass)
open Unisono.Solutions.Adaptive.Unified (macDelayAtSend measurable_macDelayAtSend)
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel (physicalDelay)

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b q : ℕ) (T : Time)

/-- Time available at handover under the sender's committed price.
An overrun here uses the retry delay alone, before any repair credit. -/
def retrySlack [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let src := (unifiedWorld dep p).source
  max 0 (physicalPrice dep la c hk p r b -
    physicalDelay cfg (tightParamsOfDeployment dep la c kn) r
      (src.capture (b * cfg.capBlock)) (src.handed b))

def retryOverrun [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b q T p then
    if slotLoss dep la c hk r b q T p = 1 then 0 else
      if retrySlack dep la c hk r b p < macDelayAtSend dep dep.sender (dep.host r) q p
        ((unifiedWorld dep p).source.handed b) then 1 else 0
  else 0

def retryOverrunRisk [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) : ℝ≥0∞ :=
  let i := dep.sender
  let j := dep.host r
  let s := (unifiedWorld dep p).source.handed b
  let x := lossInputsAt dep p i j s
  if originalSelected dep la c hk r b q T p then
    if x.outage || x.storm then 0 else
      ENNReal.ofReal ((1 - x.drop) * retryDelayMass (macRateAt dep p i j s)
        (macSlotAt p i j s) (retrySlack dep la c hk r b p))
  else 0

private theorem measurable_retryOverrun [population : WorldPrior ℝ] [TimingSupport population] : Measurable (retryOverrun dep la c hk r b q T) := by
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  have hw := unifiedWorld_measurableWorld dep
  have ha := hw.handed b
  have hb := hw.capture (b * cfg.capBlock)
  have hd := (((ha.sub hb).add_const (cfg.speakerLead r)).add_const (cfg.outBlockDur r)).add_const
    (sAdd (sDiv (AlgScalar.ofNat tp.lookahead) cfg.rate) tp.knobs.delayPad)
  have hs : Measurable (retrySlack dep la c hk r b) :=
    measurable_const.max ((measurable_price dep la c hk r b).sub hd)
  have hm := (measurable_macDelayAtSend dep dep.sender (dep.host r) q).comp (measurable_id.prodMk ha)
  exact Measurable.ite (measurable_originalSelected ..)
    (Measurable.ite (measurableSet_eq_fun (measurable_slotLoss ..) measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt hs hm) measurable_const measurable_const))
    measurable_const

private theorem refresh_overrun [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) (e u v : ℝ) :
    let i := dep.sender
    let j := dep.host r
    let s := (unifiedWorld dep p).source.handed b
    let x := lossInputsAt dep p i j s
    let z := redrawPacket (redrawCoordinate (.pktMacExp i j q) p e) i j q u v
    retryOverrun dep la c hk r b q T z =
      if originalSelected dep la c hk r b q T p then
        if (x.sample u v).isSome then 0 else
          if retrySlack dep la c hk r b p <
            macRetryBackoff (macRateAt dep p i j s) u * macSlotAt p i j s * max 0 e then 1 else 0
      else 0 := by
  intro i j s x z
  have he (d : DynCoord H R) (hd : ¬ isLinkPktCoordGe i j q d) : p.2 d = z.2 d := by
    refine Eq.trans ?_ (redraw_off (redrawCoordinate (.pktMacExp i j q) p e) i j q u v le_rfl d hd)
    have hn : d ≠ .pktMacExp i j q := by rintro rfl; exact hd ⟨rfl,rfl,le_rfl⟩
    exact (Function.update_of_ne hn _ _).symm
  have hs : (unifiedWorld dep z).source = (unifiedWorld dep p).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 i j q he).2.1.symm
  obtain ⟨hsel,hprice⟩ := selection_off_packet dep la c hk r b q T p (ω' := z.2) he
  change originalSelected dep la c hk r b q T z ↔ originalSelected dep la c hk r b q T p at hsel
  change originalSelected dep la c hk r b q T p →
    physicalPrice dep la c hk z r b = physicalPrice dep la c hk p r b at hprice
  unfold retryOverrun
  rw [if_congr hsel rfl rfl]
  by_cases h : originalSelected dep la c hk r b q T p
  · rw [ite_eq_left h, ite_eq_left h]
    have ha : retrySlack dep la c hk r b z = retrySlack dep la c hk r b p := by
      unfold retrySlack
      rw [hs,hprice h]
    obtain ⟨hx,hm,ht⟩ := packet_params_unaffected dep i j q p.1 he s
    change x = lossInputsAt dep z i j s at hx
    change macRateAt dep p i j s = macRateAt dep z i j s at hm
    change macSlotAt p i j s = macSlotAt z i j s at ht
    have hu : z.2 (.pktMacU i j q) = u := by
      unfold z redrawPacket redrawCoordinate
      dsimp only
      rw [Function.update_of_ne (by nofun), Function.update_self]
    have hv : z.2 (.pktDropU i j q) = v := Function.update_self ..
    have he' : z.2 (.pktMacExp i j q) = e := by
      unfold z redrawPacket redrawCoordinate
      dsimp only
      rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun), Function.update_self]
    unfold slotLoss offsetLoss
    rw [ite_eq_left (hsel.mpr h), hs, ha]
    change (if (if ((lossInputsAt dep z i j s).sample (z.2 (.pktMacU i j q))
      (z.2 (.pktDropU i j q))).isSome then (1 : ℝ≥0∞) else 0) = 1 then 0 else
        if retrySlack dep la c hk r b p < macRetryBackoff (macRateAt dep z i j s)
          (z.2 (.pktMacU i j q)) * macSlotAt z i j s * max 0 (z.2 (.pktMacExp i j q))
        then 1 else 0) = _
    rw [← hx, ← hm, ← ht, hu, hv, he']
    cases (x.sample u v).isSome <;> simp
  · rw [ite_eq_right h, ite_eq_right h]

private theorem average_retryOverrun [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R) :
    let i := dep.sender
    let j := dep.host r
    averageCoordinate (.pktMacExp i j q) (averageCoordinate (.pktMacU i j q)
      (averageCoordinate (.pktDropU i j q) (retryOverrun dep la c hk r b q T))) p =
        retryOverrunRisk dep la c hk r b q T p := by
  intro i j
  let s := (unifiedWorld dep p).source.handed b
  let x := lossInputsAt dep p i j s
  let m := macRateAt dep p i j s
  let t := macSlotAt p i j s
  let h := retrySlack dep la c hk r b p
  change (∫⁻ e, ∫⁻ u, ∫⁻ v, retryOverrun dep la c hk r b q T
    (redrawPacket (redrawCoordinate (.pktMacExp i j q) p e) i j q u v)
      ∂unitUniform ∂unitUniform ∂unitExp) = _
  have hr := refresh_overrun dep la c hk r b q T p
  dsimp only at hr
  unfold i j
  simp_rw [hr]
  unfold retryOverrunRisk
  dsimp only
  by_cases ha : originalSelected dep la c hk r b q T p
  · simp only [ha, ↓reduceIte]
    change (∫⁻ e, ∫⁻ u, ∫⁻ v, if (x.sample u v).isSome then (0 : ℝ≥0∞)
      else if h < macRetryBackoff m u * t * max 0 e then 1 else 0
      ∂unitUniform ∂unitUniform ∂unitExp) =
      if x.outage || x.storm then 0 else ENNReal.ofReal ((1-x.drop) * retryDelayMass m t h)
    by_cases ho : x.outage || x.storm
    · rw [ite_eq_left ho]
      rcases Bool.or_eq_true_iff.mp ho with ho | hs
      · simp [LossInputs.sample, packetLoss, ho]
      cases ho : x.outage <;> simp [LossInputs.sample, packetLoss, ho, hs]
    obtain ⟨ho',hs⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ho)
    have hd : x.drop ∈ Set.Icc (0 : ℝ) 1 := (inputs_valid dep p i j s).2
    obtain ⟨hp, hu⟩ : m ∈ Set.Ioo (0 : ℝ) 1 := macRateAt_valid ..
    have ht : 0 < t := PathSample.logNorm_pos _ _ _
    have hh : 0 ≤ h := le_max_left _ _
    rw [ite_eq_right ho, ← retryDelayMass_integral hp hu hd.2 ht hh]
    refine lintegral_congr fun e => ?_
    rw [← retryMass_integral ⟨hp.le,hu.le⟩ hd _ (fun u v huv => by rw [huv])]
    refine lintegral_congr fun u => lintegral_congr fun v => ?_
    change (if (packetLoss x.outage x.storm (decide (u < m^(WorldPrior.retryLimit (K := ℝ) + 1))) (decide (v < x.drop))).isSome
      then (0 : ℝ≥0∞) else _) = _
    by_cases hm : u < m^(WorldPrior.retryLimit (K := ℝ) + 1) <;> by_cases hv : v < x.drop <;> simp [packetLoss, ho', hs, hm, hv]
  · simp [ha]

/-- Unconditional cost in packet units of lost originals and disjoint
retry overruns. The price and the packet number are chosen by the live
sender. Loss includes exhaustion, outage, storms and independent drops.
The retry term charges only packets surviving all of them. -/
theorem lintegral_loss_add_retryOverrun [population : WorldPrior ℝ] [TimingSupport population] :
    (∫⁻ p, slotLoss dep la c hk r b q T p + retryOverrun dep la c hk r b q T p ∂unifiedMeasure) =
    ∫⁻ p, slotRisk dep la c hk r b q T p + retryOverrunRisk dep la c hk r b q T p ∂unifiedMeasure := by
  have hm := measurable_retryOverrun dep la c hk r b q T
  have he := average_retryOverrun dep la c hk r b q T
  dsimp only at he
  rw [lintegral_add_left (measurable_slotLoss ..), lintegral_add_left (measurable_slotRisk ..),
    lintegral_slotLoss]
  simp_rw [← he]
  rw [lintegral_avg _ (measurable_avg _ (measurable_avg _ hm)),
    lintegral_avg _ (measurable_avg _ hm), lintegral_avg _ hm]

private theorem retryOverrun_failed [population : WorldPrior ℝ] [TimingSupport population] (p : UnifiedSpace H R)
    (he : retryOverrun dep la c hk r b q T p ≠ 0) :
    (originalFailure dep la c hk p r b (physicalPrice dep la c hk p r b)).isSome := by
  let i := dep.sender
  let j := dep.host r
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  let s := (unifiedWorld dep p).source.handed b
  let a := (unifiedWorld dep p).source.capture (b * cfg.capBlock)
  let price := physicalPrice dep la c hk p r b
  let obs := PathSample.observed θ ω dep i j s q
  have ha : originalSelected dep la c hk r b q T p := by
    by_contra h
    simp [retryOverrun,h] at he
  have hs : retrySlack dep la c hk r b p < macDelayAtSend dep i j q p s := by
    by_contra h
    unfold i j s at h
    simp [retryOverrun,h] at he
  have hm : s + macDelayAtSend dep i j q p s ≤ obs := by
    refine le_trans ?_ (PathSample.reaches_le_observed θ ω dep i j s q)
    refine le_trans ?_ (s_add_propagation_add_retry_le_reaches θ ω dep i j s q)
    exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (PathSample.baseSplit_pos θ ω i j).le (PathSample.baseRtt_nonneg θ i j))) le_rfl
  have hl : price < physicalDelay cfg tp r a obs := by
    have hd : price - physicalDelay cfg tp r a s < macDelayAtSend dep i j q p s :=
      lt_of_le_of_lt (le_max_right _ _) hs
    let pad := sAdd (sDiv (AlgScalar.ofNat tp.lookahead) cfg.rate) tp.knobs.delayPad
    change price - (s - a + cfg.speakerLead r + cfg.outBlockDur r + pad) < _ at hd
    change price < obs - a + cfg.speakerLead r + cfg.outBlockDur r + pad
    linarith only [hd,hm]
  have hn : AlgScalar.le (physicalDelay cfg tp r a obs) price ≠ true :=
    fun h => not_le_of_gt hl (of_decide_eq_true h)
  rcases ha with ⟨hr,_,hi⟩
  simp only [originalFailure, Adaptive.UnifiedTightPhysicalKernel.failure, originalPath,
    hr, ↓reduceIte, hi, channelPacket]
  split
  · rfl
  split
  · rfl
  cases lossAtSend dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) q with
  | some _ => rfl
  | none =>
    dsimp only
    split
    next hh => exact absurd hh hn
    split <;> rfl

/-- Exact split at each original send. The remaining term retains late
deliveries with shorter retries. Give back all modeled failures saved by
a timely copy or a full-rank group, even if the repair depends on the loss. -/
theorem lintegral_selectedLate_retry_balance [population : WorldPrior ℝ] [TimingSupport population] :
    let late := fun p => if originalSelected dep la c hk r b q T p then
      ((physicalLate dep la c hk p r b (physicalPrice dep la c hk p r b)).toNat : ℝ≥0∞) else 0
    let debit := fun p => slotLoss dep la c hk r b q T p + retryOverrun dep la c hk r b q T p
    let saved := fun p => if (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome
      then debit p else 0
    let rest := fun p => if debit p = 0 then late p else 0
    (∫⁻ p, late p ∂unifiedMeasure) + (∫⁻ p, saved p ∂unifiedMeasure) =
      (∫⁻ p, slotRisk dep la c hk r b q T p + retryOverrunRisk dep la c hk r b q T p ∂unifiedMeasure)
        + ∫⁻ p, rest p ∂unifiedMeasure := by
  intro late debit saved rest
  have hd : Measurable debit :=
    (measurable_slotLoss ..).add (measurable_retryOverrun ..)
  have hm : MeasurableSet {p | (wireRepair dep la c kn p r b
      (physicalPrice dep la c hk p r b)).isSome} := by
    simp_rw [← exists_recoveredThrough dep la c hk r b, Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun n => measurable_recoveredThrough dep la c hk r b n)
  have hs : Measurable saved := Measurable.ite hm hd measurable_const
  rw [← lintegral_loss_add_retryOverrun, ← lintegral_add_right _ hs, ← lintegral_add_left hd]
  refine lintegral_congr fun p => ?_
  by_cases h : debit p = 0
  · simp [saved, rest, h]
  have ha : originalSelected dep la c hk r b q T p := by
    by_contra hn
    simp [debit, slotLoss,offsetLoss, retryOverrun, hn] at h
  have hf : (originalFailure dep la c hk p r b (physicalPrice dep la c hk p r b)).isSome := by
    by_cases he : retryOverrun dep la c hk r b q T p = 0
    · have hl : originalLost dep la c hk r b p := by
        simpa [debit, he, slotLoss,offsetLoss,Nat.add_zero, ha, originalLost,offsetLost, ha.1, ha.2.2, Option.isSome_iff_ne_none] using h
      exact originalLost_failed dep la c hk r p b _ hl
    exact retryOverrun_failed dep la c hk r b q T p he
  have hu : debit p = 1 := by
    simp only [debit, retryOverrun, slotLoss,offsetLoss,Nat.add_zero, ha, ↓reduceIte] at h ⊢
    cases he : (lossAtSend dep p dep.sender (dep.host r)
      ((unifiedWorld dep p).source.handed b) q).isSome <;> simp [he] at h ⊢
    exact h
  simp only [rest, saved, late, ha, physicalLate, hf, hu, one_ne_zero, ↓reduceIte, add_zero]
  cases (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;> simp

end RetryBudget

section LocalCredit

open PathSample
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

private theorem refreshed_delivery [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (p : UnifiedSpace H R)
    (i j : H) (q : ℕ) (s u v : ℝ) :
    (unifiedWorld dep (redrawPacket p i j q u v)).network.deliver i j s q =
      if ((lossInputsAt dep p i j s).sample u v).isSome then none
      else some (retryObservation dep p i j q s u 1) := by
  let z := redrawPacket p i j q u v
  have he : lossInputsAt dep z i j s = lossInputsAt dep p i j s :=
    (inputs_unaffected dep i j q p.1 (redraw_off p i j q u v le_rfl) s).symm
  have hu : z.2 (.pktMacU i j q) = u := by
    unfold z redrawPacket redrawCoordinate
    dsimp only
    rw [Function.update_of_ne (by nofun),Function.update_self]
  have hv : z.2 (.pktDropU i j q) = v := Function.update_self ..
  have hl : lost (extractHyper z.1) (extractDyn z.2) dep i j s q ↔
      ((lossInputsAt dep p i j s).sample u v).isSome := by
    rw [← he,← hu,← hv,Option.isSome_iff_ne_none,ne_eq]
    change _ ↔ ¬lossAtSend dep z i j s q = none
    rw [lossAtSend_none,not_not]
  change delivery (extractHyper z.1) (extractDyn z.2) dep i j s q = _
  rw [delivery,if_congr hl rfl rfl]
  exact if_congr Iff.rfl rfl (congrArg some (retryObservation_eq dep p i j q s u v u 1 rfl))

variable [Fintype H] (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (b : ℕ) (T : Time) (j q : ℕ) (p : UnifiedSpace H R)

omit [Fintype H] in
/-- A packet's own MAC and drop draws cannot determine its symbol. -/
theorem refreshed_offer [population : WorldPrior ℝ] [TimingSupport population] (kn : TightKnobs ℝ) (i : ℕ) (u v : ℝ) :
    offered dep la c r b q kn (redrawPacket p dep.sender (dep.host r) q u v) i ↔
      offered dep la c r b q kn p i := by
  have he := redraw_off p dep.sender (dep.host r) q u v le_rfl
  exact ⟨fun h => (transfer_offer dep la c r b q p.1 (fun d hd => (he d hd).symm) kn i h).1,
    fun h => (transfer_offer dep la c r b q p.1 he kn i h).1⟩

/-- Refreshing the selected packet or any later one preserves both
the choice of original and its committed deadline. -/
theorem refreshed_selection [population : WorldPrior ℝ] [TimingSupport population] (hj : j ≤ q) (u v : ℝ) :
    let z := redrawPacket p dep.sender (dep.host r) q u v
    (originalSelected dep la c hk r b j T p ↔ originalSelected dep la c hk r b j T z) ∧
      (originalSelected dep la c hk r b j T p →
        physicalPrice dep la c hk p r b = physicalPrice dep la c hk z r b) := by
  intro z
  let i := dep.sender
  let d := dep.host r
  have he := redraw_off p i d q u v hj
  obtain ⟨hsel,hprice⟩ := selection_off_packet dep la c hk r b j T p he
  exact ⟨hsel.symm, fun h => (hprice h).symm⟩

theorem earlier_offset [population : WorldPrior ℝ] [TimingSupport population] (off : ℕ) (hj : j + off < q) (u v : ℝ) :
    let z := redrawPacket p dep.sender (dep.host r) q u v
    offsetLoss dep la c hk r b j T off z = offsetLoss dep la c hk r b j T off p ∧
      (offsetLoss dep la c hk r b j T off p = 1 →
        physicalPrice dep la c hk p r b = physicalPrice dep la c hk z r b) := by
  intro z
  have hj0 : j ≤ q := by omega
  let i := dep.sender
  let d := dep.host r
  have he := redraw_off p i d q u v hj0
  have hs : (unifiedWorld dep p).source = (unifiedWorld dep z).source :=
    (unifiedWorld_eq_off_pktGe dep p.1 i d j he).2.1
  obtain ⟨hsel,hp⟩ := refreshed_selection dep la c hk r b T j q p hj0 u v
  have hl : lossAtSend dep p i d ((unifiedWorld dep p).source.handed b) (j + off) =
      lossAtSend dep z i d ((unifiedWorld dep z).source.handed b) (j + off) := by
    have hm := redraw_off p i d q u v le_rfl
    have hnot : ¬q ≤ j + off := not_le.mpr hj
    have hx := inputs_unaffected dep i d j p.1 he ((unifiedWorld dep z).source.handed b)
    unfold lossAtSend
    rw [hs]
    rw [hx,hm (.pktMacU i d (j + off)) (fun h => hnot h.2.2),
      hm (.pktDropU i d (j + off)) (fun h => hnot h.2.2)]
    rfl
  constructor
  · unfold offsetLoss
    unfold i d at hl
    rw [if_congr hsel rfl rfl,hl]
  intro h
  by_cases h' : originalSelected dep la c hk r b j T p
  · exact hp h'
  simp [offsetLoss,h'] at h


theorem earlier_loss [population : WorldPrior ℝ] [TimingSupport population] (hj : j < q) (u v : ℝ) :
    let z := redrawPacket p dep.sender (dep.host r) q u v
    slotLoss dep la c hk r b j T z = slotLoss dep la c hk r b j T p ∧
      (slotLoss dep la c hk r b j T p = 1 →
        physicalPrice dep la c hk p r b = physicalPrice dep la c hk z r b) :=
  earlier_offset dep la c hk r b T j q p 0 hj u v

/-- Test one backoff against this particular block's command. The
retry, jitter and receiver-pause clocks use their original coordinates. -/
def retryOnTime [population : WorldPrior ℝ] [TimingSupport population] (s u : ℝ) : Bool :=
  let cfg := AlgConfig.ofDeployment dep
  let tp := tightParamsOfDeployment dep la c kn
  decide (physicalDelay cfg tp r ((unifiedWorld dep p).source.capture (b * cfg.capBlock))
    (retryObservation dep p dep.sender (dep.host r) q s u 1) ≤ physicalPrice dep la c hk p r b)

theorem slotLoss_cases [population : WorldPrior ℝ] [TimingSupport population] :
    slotLoss dep la c hk r b j T p = 0 ∨ slotLoss dep la c hk r b j T p = 1 := by
  unfold slotLoss offsetLoss
  split_ifs <;> simp

/-- On fixing the price, only the current channel outcome remains
random in this first-recovery event under a two-coordinate refresh. -/
theorem refreshed_first [population : WorldPrior ℝ] [TimingSupport population] (u v : ℝ)
    (hprice : physicalPrice dep la c hk p r b =
      physicalPrice dep la c hk (redrawPacket p dep.sender (dep.host r) q u v) r b) :
    let s := sendInstant dep la c r q kn p
    let x := lossInputsAt dep p dep.sender (dep.host r) s
    firstRepair dep la c hk r b (redrawPacket p dep.sender (dep.host r) q u v) q ↔
      pivotal dep la c hk r b q p ∧ ¬(x.sample u v).isSome ∧
        retryOnTime dep la c hk r b q p s u := by
  intro s x
  let z := redrawPacket p dep.sender (dep.host r) q u v
  have he := redraw_off p dep.sender (dep.host r) q u v le_rfl
  rw [firstRepair_iff]
  change pivotal dep la c hk r b q z ∧ packetTimely dep la c hk r b q z ↔ _
  have hpiv : pivotal dep la c hk r b q p ↔ pivotal dep la c hk r b q z :=
    transfer_pivotal dep la c hk r b q p.1 he hprice
  by_cases hpv : pivotal dep la c hk r b q p
  · obtain ⟨i,hi⟩ := pivotal_offer dep la c hk r b q p hpv
    have hs : s = sendInstant dep la c r q kn z :=
      (transfer_offer dep la c r b q p.1 he kn i hi).2
    have hsrc : (unifiedWorld dep p).source = (unifiedWorld dep z).source :=
      (unifiedWorld_eq_off_pktGe dep p.1 dep.sender (dep.host r) q he).2.1
    have ht : packetTimely dep la c hk r b q z ↔
        ¬(x.sample u v).isSome ∧ retryOnTime dep la c hk r b q p s u := by
      unfold packetTimely retryOnTime
      dsimp only
      rw [← hs,← hsrc,← hprice,refreshed_delivery]
      unfold x
      split <;> rename_i hcase <;> simp [hcase]
    simp only [hpv,hpiv.mp hpv,ht]
  simp [hpv,mt hpiv.mpr hpv]

private theorem refreshed_recovery [population : WorldPrior ℝ] [TimingSupport population] (hj : j < q) (u v : ℝ) :
    let s := sendInstant dep la c r q kn p
    let x := lossInputsAt dep p dep.sender (dep.host r) s
    recoveryEvent dep la c hk r b T j q (redrawPacket p dep.sender (dep.host r) q u v) =
      if slotLoss dep la c hk r b j T p = 1 ∧ pivotal dep la c hk r b q p then
        if (x.sample u v).isSome then 0
        else if retryOnTime dep la c hk r b q p s u then 1 else 0
      else 0 := by
  intro s x
  obtain ⟨hl,hp⟩ := earlier_loss dep la c hk r b T j q p hj u v
  rw [recoveryEvent,hl]
  rcases slotLoss_cases dep la c hk r b T j p with h | h
  · simp [h]
  have he := refreshed_first dep la c hk r b q p u v (hp h)
  dsimp only at he
  rw [if_congr he rfl rfl, h]
  change (if pivotal dep la c hk r b q p ∧ ¬(x.sample u v).isSome ∧
    retryOnTime dep la c hk r b q p s u then 1 else 0) = _
  by_cases hpv : pivotal dep la c hk r b q p <;> cases (x.sample u v).isSome <;> simp [hpv]

/-- The per-packet probability used in the evaluator. Keep time and
the whole network path fixed, then test each retry band against the
actual receiver pause and sender price. -/
def timelyMass [population : WorldPrior ℝ] [TimingSupport population] : ℝ :=
  let s := sendInstant dep la c r q kn p
  let x := lossInputsAt dep p dep.sender (dep.host r) s
  if x.outage || x.storm then 0 else
    retryMass (macRateAt dep p dep.sender (dep.host r) s) x.drop
      (retryOnTime dep la c hk r b q p s)

theorem timelyMass_eq [population : WorldPrior ℝ] [TimingSupport population] :
    let s := sendInstant dep la c r q kn p
    let x := lossInputsAt dep p dep.sender (dep.host r) s
    (∫⁻ u, ∫⁻ v, if (x.sample u v).isSome then (0 : ℝ≥0∞)
      else if retryOnTime dep la c hk r b q p s u then 1 else 0 ∂unitUniform ∂unitUniform) =
      ENNReal.ofReal (timelyMass dep la c hk r b q p) := by
  intro s x
  let m := macRateAt dep p dep.sender (dep.host r) s
  let f := retryOnTime dep la c hk r b q p s
  have hm : m ∈ Set.Ioo (0 : ℝ) 1 := macRateAt_valid ..
  have hd : x.drop ∈ Set.Icc (0 : ℝ) 1 := (inputs_valid dep p dep.sender (dep.host r) s).2
  change _ = ENNReal.ofReal (if x.outage || x.storm then 0 else retryMass m x.drop f)
  by_cases h : x.outage || x.storm
  · rw [ite_eq_left h]
    rcases Bool.or_eq_true_iff.mp h with ho | hs
    · simp [LossInputs.sample,packetLoss,ho]
    cases ho : x.outage <;> simp [LossInputs.sample,packetLoss,ho,hs]
  obtain ⟨ho,hs⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h)
  have hf (u v : ℝ) (he : macRetryBackoff m u = macRetryBackoff m v) : f u = f v := by
    unfold f retryOnTime
    dsimp only
    rw [retryObservation_eq dep p dep.sender (dep.host r) q s u 1 v 1 he]
  rw [ite_eq_right h,← retryMass_integral ⟨hm.1.le,hm.2.le⟩ hd f hf]
  refine lintegral_congr fun u => lintegral_congr fun v => ?_
  change (if (packetLoss x.outage x.storm (decide (u < m^(WorldPrior.retryLimit (K := ℝ) + 1))) (decide (v < x.drop))).isSome
    then (0 : ℝ≥0∞) else if f u then 1 else 0) = _
  by_cases hu : u < m^(WorldPrior.retryLimit (K := ℝ) + 1) <;> by_cases hv : v < x.drop <;> simp [packetLoss,ho,hs,hu,hv]

/-- A later packet earns its timely mass exactly when it would be the
first repair of a lost original. No further simulation of a changed
controller is needed. Earlier group rank is retained as realized. -/
theorem recoveryMass_eq [population : WorldPrior ℝ] [TimingSupport population] :
    recoveryMass dep la c hk r b T j q p =
      if j < q then
        if slotLoss dep la c hk r b j T p = 1 ∧ pivotal dep la c hk r b q p then
          ENNReal.ofReal (timelyMass dep la c hk r b q p)
        else 0
      else recoveryEvent dep la c hk r b T j q p := by
  by_cases hj : j < q
  · simp only [recoveryMass,hj,↓reduceIte]
    change (∫⁻ u, ∫⁻ v, recoveryEvent dep la c hk r b T j q
      (redrawPacket p dep.sender (dep.host r) q u v) ∂unitUniform ∂unitUniform) = _
    have he := refreshed_recovery dep la c hk r b T j q p hj
    dsimp only at he
    simp_rw [he]
    split
    · exact timelyMass_eq dep la c hk r b q p
    simp
  simp [recoveryMass,hj]

/-- Single-run credit at one issued original. Once a block can be
decoded, all later attempts cease earning credit. -/
def repairAtOriginal [population : WorldPrior ℝ] [TimingSupport population] : ℝ≥0∞ :=
  ∑' q, if j < q then
    if pivotal dep la c hk r b q p then ENNReal.ofReal (timelyMass dep la c hk r b q p) else 0
  else if firstRepair dep la c hk r b p q then 1 else 0

private theorem recovery_of_slot [population : WorldPrior ℝ] [TimingSupport population] :
    (∑' q, recoveryMass dep la c hk r b T j q p) =
      if slotLoss dep la c hk r b j T p = 1 then repairAtOriginal dep la c hk r b j p else 0 := by
  rcases slotLoss_cases dep la c hk r b T j p with h | h
  · simp [recoveryMass_eq, recoveryEvent,h]
  simp [recoveryMass_eq, recoveryEvent,repairAtOriginal,h]

/-- Reduce the prior integrand to the handovers and lost originals
on this realization. The only repeated tests are the retry intervals
of the authorized attempts which could complete the repair. -/
theorem averagedRepairFrames_eq [population : WorldPrior ℝ] [TimingSupport population] :
    averagedRepairFrames dep la c hk r T p =
      (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
        if originalLost dep la c hk r b p then
          (originalIndex dep la c hk p r b).elim 0 (fun j => repairAtOriginal dep la c hk r b j p)
        else 0 := by
  unfold averagedRepairFrames
  rw [sum_handed dep T (fun b p => if originalLost dep la c hk r b p then
    (originalIndex dep la c hk p r b).elim 0 (fun j => repairAtOriginal dep la c hk r b j p)
    else 0)]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  simp only [recovery_of_slot,mem_handoversBefore]
  by_cases hr : dep.host r = dep.sender
  · simp [slotLoss,offsetLoss,originalSelected,originalLost,offsetLost,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [slotLoss,offsetLoss,originalSelected,originalLost,offsetLost,hr,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [slotLoss,offsetLoss,originalSelected,h,Ne.symm hl])]
    simp only [slotLoss,offsetLoss,Nat.add_zero,originalSelected,originalLost,offsetLost,hr,h,Option.any_some,Option.elim_some]
    cases (lossAtSend dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b) j).isSome <;>
      simp [hr]
    split_ifs <;> first | rfl | contradiction

end LocalCredit

end Unisono.Solutions.Tight
