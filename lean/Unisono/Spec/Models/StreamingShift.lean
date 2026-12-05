/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDrawLaw
public import Unisono.Spec.Models.GenerativeShift
public import Unisono.Spec.Models.ErgodicCells

/-!
# Stationarity under per-host and global time shifts in `StreamingWorld`

Every time-indexed random process in `StreamingWorld` — clock wander, device
clock wander, report errors, jitter redraw counts, link pauses, outages, and
host pauses — has stationary increments or stationary covariance, and the
jitter levels are i.i.d. across `ℤ`.

Therefore, shifting every host `h` (along with the audio devices hosted on `h`
and the links leaving `h`) in time by an arbitrary per-host offset `τ h`, while
re-indexing `jitterLevel i j` by `⌊d.jitterCount i j (τ i)⌋`, preserves the
exact joint law of `Draw H R` (`Prior.map_shiftBy`).

Two direct consequences are used throughout the lower bounds:
* **Uniform time shifts (`τ = fun _ => ℓ`):** `Draw.shiftTime m ℓ` is measure-
  preserving, giving the maximal ergodic inequality `Prior.lintegral_limsup_shift`.
* **Per-host gauge shifts (`τ = fun h => -Δ h`):** shifting all non-`(split, offset)`
  disturbance fields in `StreamingGauge` preserves their exact joint law.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf
  map_shift_of_isGaussianProcess map_shift_of_hasIncrementLaws
  measurable_path_shift measurable_path_shift_sub)

variable {H : Type} {R : ℕ}

/-! ## Host of an audio device -/

/-- The host that drives audio device `x` (`none` is capture on the sender;
`some r` is the host of speaker `r`). -/
def Told.deviceHost (m : Told H R) : Option (Fin R) → H
  | none => m.sender
  | some r => m.host r

theorem Told.deviceHost_some_device (m : Told H R) (r : Fin R) :
    m.deviceHost (some (m.device r)) = m.host r :=
  m.device_host r

/-! ## Integer values of a unit-jump Poisson process -/

theorem sumLaw_dirac_one (n : ℕ) :
    GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [GenerativeWorld.sumLaw]
  | succ n ih =>
    simp only [GenerativeWorld.sumLaw, ih]
    rw [Measure.dirac_conv_dirac]
    congr 1
    push_cast
    ring

theorem pauseLaw_dirac_one_compl_intRange (c : ℝ≥0) :
    GenerativeWorld.pauseLaw c (Measure.dirac (1 : ℝ))
      (Set.range (Int.cast : ℤ → ℝ))ᶜ = 0 := by
  have hm : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  rw [GenerativeWorld.pauseLaw, Measure.sum_apply _ hm]
  refine (tsum_eq_zero_iff).mpr fun n => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, sumLaw_dirac_one,
    Measure.dirac_apply' _ hm, Set.indicator_of_notMem]
  · simp
  · intro hmem
    exact hmem ⟨(n : ℤ), by simp⟩

/-- At any fixed true time `t`, a unit-jump episode path takes an integer value
almost surely. -/
theorem IsEpisodePath.ae_int_at_dirac_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {X : Time → Ω → ℝ}
    (hX : IsEpisodePath r (Measure.dirac 1) X P) (t : Time) :
    ∀ᵐ ω ∂P, ∃ k : ℤ, X t ω = (k : ℝ) := by
  have hS : MeasurableSet (Set.range (Int.cast : ℤ → ℝ)) :=
    (Set.countable_range _).measurableSet
  by_cases ht : 0 ≤ t
  · have hlaw := hX.law 0 t ht
    have hfun : (fun ω => X t ω - X 0 ω) = X t := funext fun ω => by rw [hX.zero ω, sub_zero]
    rw [hfun] at hlaw
    rw [ae_iff]
    have hset : {a | ¬∃ k : ℤ, X t a = (k : ℝ)} = X t ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
      ext a; simp [eq_comm]
    rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS.compl, hlaw.map_eq]
    exact pauseLaw_dirac_one_compl_intRange _
  · have ht0 : t ≤ 0 := le_of_not_ge ht
    have hlaw := hX.law t 0 ht0
    have hfun : (fun ω => X 0 ω - X t ω) = fun ω => -X t ω :=
      funext fun ω => by rw [hX.zero ω, zero_sub]
    rw [hfun] at hlaw
    have hae : ∀ᵐ ω ∂P, ∃ k : ℤ, -X t ω = (k : ℝ) := by
      rw [ae_iff]
      have hset : {a | ¬∃ k : ℤ, -X t a = (k : ℝ)}
          = (fun ω => -X t ω) ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext a; simp [eq_comm]
      rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS.compl, hlaw.map_eq]
      exact pauseLaw_dirac_one_compl_intRange _
    filter_upwards [hae] with ω ⟨k, hk⟩
    exact ⟨-k, by push_cast; linarith⟩

/-! ## Step 1: shifting `jitterLevel` by `⌊d.jitterCount i j (τ i)⌋` -/

/-- Re-index each link's own jitter-level sequence and each host's shared TX/RX
jitter-level sequences by their respective counts at `τ`. -/
def Draw.shiftJitterLevels (τ : H → ℝ) (d : Draw H R) : Draw H R :=
  { d with
    jitterLevel := fun i j n => d.jitterLevel i j (n + ⌊d.jitterCount i j (τ i)⌋)
    txJitterLevel := fun h n => d.txJitterLevel h (n + ⌊d.txJitterCount h (τ h)⌋)
    rxJitterLevel := fun h n => d.rxJitterLevel h (n + ⌊d.rxJitterCount h (τ h)⌋) }

theorem measurable_shiftJitterLevels (τ : H → ℝ) :
    Measurable (Draw.shiftJitterLevels (H := H) (R := R) τ) := by
  refine measurable_draw measurable_draw_split measurable_draw_offset measurable_draw_logRate
    measurable_draw_wander measurable_draw_deviceLogRate measurable_draw_deviceWander
    measurable_draw_reportError measurable_draw_deviceJitter measurable_draw_jitterCount ?_
    measurable_draw_linkPaused measurable_draw_outage measurable_draw_dropped
    measurable_draw_hostPaused measurable_draw_reportQuant measurable_draw_reportOutlier
    measurable_draw_txJitterCount ?_ measurable_draw_rxJitterCount ?_
    measurable_draw_pktJitter measurable_draw_mediumStorm measurable_draw_stormLoss
    measurable_draw_channelStorm
  · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun n => ?_
    have heval : Measurable fun p : (ℤ → ℝ) × ℤ => p.1 (n + p.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
    have hL : Measurable fun d : Draw H R => d.jitterLevel i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterLevel)
    have hK : Measurable fun d : Draw H R => ⌊d.jitterCount i j (τ i)⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply (τ i)).comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterCount)))
    exact heval.comp (hL.prodMk hK)
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun n => ?_
    have heval : Measurable fun p : (ℤ → ℝ) × ℤ => p.1 (n + p.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
    have hL : Measurable fun d : Draw H R => d.txJitterLevel h :=
      (measurable_pi_apply h).comp measurable_draw_txJitterLevel
    have hK : Measurable fun d : Draw H R => ⌊d.txJitterCount h (τ h)⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply (τ h)).comp
        ((measurable_pi_apply h).comp measurable_draw_txJitterCount))
    exact heval.comp (hL.prodMk hK)
  · refine measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun n => ?_
    have heval : Measurable fun p : (ℤ → ℝ) × ℤ => p.1 (n + p.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
    have hL : Measurable fun d : Draw H R => d.rxJitterLevel h :=
      (measurable_pi_apply h).comp measurable_draw_rxJitterLevel
    have hK : Measurable fun d : Draw H R => ⌊d.rxJitterCount h (τ h)⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply (τ h)).comp
        ((measurable_pi_apply h).comp measurable_draw_rxJitterCount))
    exact heval.comp (hL.prodMk hK)

/-- Whether a part is a link or host jitter-level sequence. -/
def Part.isJitterLevel : Part H R → Bool
  | .jitterLevel _ _ => true
  | .txJitterLevel _ => true
  | .rxJitterLevel _ => true
  | _ => false

/-- Step 1 preserves the joint law of all parts on any random world of `f`. -/
theorem Prior.map_shiftJitterLevels [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (τ : H → ℝ) :
    P.map (fun ω => (D ω).shiftJitterLevels τ) = P.map D := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  let S₁ : Set (Part H R) := {p | p.isJitterLevel = true}
  let S₂ : Set (Part H R) := {p | p.isJitterLevel = false}
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun p (h1 : p.isJitterLevel = true) (h2 : p.isJitterLevel = false) => by
      rw [h1] at h2; exact Bool.false_ne_true h2.symm
  have hpart_m : ∀ p : Part H R, AEMeasurable (fun ω => (D ω).part o p) P :=
    fun p => (measurable_part o p).comp_aemeasurable hm
  have hind := iIndepFun.indepFun_set₀ hdisj (hD.independent o) hpart_m
  let X₁ : Ω → (p : S₁) → p.1.Val := fun ω p => (D ω).part o p.1
  let X₂ : Ω → (p : S₂) → p.1.Val := fun ω p => (D ω).part o p.1
  have hX₁m : AEMeasurable X₁ P :=
    (measurable_pi_iff.mpr fun p : S₁ => measurable_part o p.1).comp_aemeasurable hm
  have hX₂m : AEMeasurable X₂ P :=
    (measurable_pi_iff.mpr fun p : S₂ => measurable_part o p.1).comp_aemeasurable hm
  let μ₁ := P.map X₁
  let μ₂ := P.map X₂
  have _ : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hX₁m).mpr hprob
  have _ : IsProbabilityMeasure μ₂ := (Measure.isProbabilityMeasure_map_iff hX₂m).mpr hprob
  have hind₁ : iIndepFun (fun (p : S₁) ω => (D ω).part o p.1) P :=
    (hD.independent o).precomp Subtype.val_injective
  have hμ₁_pi : μ₁ = Measure.infinitePi fun p : S₁ => P.map (fun ω => (D ω).part o p.1) :=
    hind₁.map_fun_eq_infinitePi_map₀ hX₁m
  let shiftFor (y : (p : S₂) → p.1.Val) : (p : S₁) → p.1.Val → p.1.Val
    | ⟨.jitterLevel i j, _⟩ => fun (L : ℤ → ℝ) (n : ℤ) =>
        let N : Time → ℝ := y ⟨.jitterCount i j, rfl⟩
        L (n + ⌊N (τ i)⌋)
    | ⟨.txJitterLevel h, _⟩ => fun (L : ℤ → ℝ) (n : ℤ) =>
        let N : Time → ℝ := y ⟨.txJitterCount h, rfl⟩
        L (n + ⌊N (τ h)⌋)
    | ⟨.rxJitterLevel h, _⟩ => fun (L : ℤ → ℝ) (n : ℤ) =>
        let N : Time → ℝ := y ⟨.rxJitterCount h, rfl⟩
        L (n + ⌊N (τ h)⌋)
    | ⟨.split _, hp⟩ | ⟨.offset _, hp⟩ | ⟨.logRate _, hp⟩ | ⟨.wander _ _, hp⟩
    | ⟨.deviceLogRate _, hp⟩ | ⟨.deviceWander _ _, hp⟩ | ⟨.reportError _, hp⟩
    | ⟨.deviceJitter _, hp⟩ | ⟨.jitterCount _ _, hp⟩ | ⟨.linkPaused _ _, hp⟩
    | ⟨.outage _ _, hp⟩ | ⟨.dropped _ _ _, hp⟩ | ⟨.hostPaused _, hp⟩
    | ⟨.reportQuant _, hp⟩ | ⟨.reportOutlier _, hp⟩ | ⟨.txJitterCount _, hp⟩
    | ⟨.rxJitterCount _, hp⟩ | ⟨.pktJitter _ _, hp⟩ | ⟨.mediumStorm _, hp⟩
    | ⟨.stormLoss _ _, hp⟩ | ⟨.channelStorm, hp⟩ =>
      absurd hp Bool.false_ne_true
  let Φ : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val)
      → ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) :=
    fun q => (fun p => shiftFor q.2 p (q.1 p), q.2)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun p => ?_) measurable_snd
    rcases p with ⟨p, hp⟩
    cases p with
    | jitterLevel i j =>
      refine measurable_pi_iff.mpr fun n => ?_
      have heval : Measurable fun z : (ℤ → ℝ) × ℤ => z.1 (n + z.2) :=
        measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
      have hL : Measurable fun q : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) =>
          (q.1 ⟨.jitterLevel i j, hp⟩ : ℤ → ℝ) :=
        (measurable_pi_apply (⟨.jitterLevel i j, hp⟩ : S₁)).comp measurable_fst
      have hK : Measurable fun q : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) =>
          ⌊(q.2 ⟨.jitterCount i j, rfl⟩ : Time → ℝ) (τ i)⌋ :=
        Int.measurable_floor.comp ((measurable_pi_apply (τ i)).comp
          ((measurable_pi_apply (⟨.jitterCount i j, rfl⟩ : S₂)).comp measurable_snd))
      exact heval.comp (hL.prodMk hK)
    | txJitterLevel h =>
      refine measurable_pi_iff.mpr fun n => ?_
      have heval : Measurable fun z : (ℤ → ℝ) × ℤ => z.1 (n + z.2) :=
        measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
      have hL : Measurable fun q : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) =>
          (q.1 ⟨.txJitterLevel h, hp⟩ : ℤ → ℝ) :=
        (measurable_pi_apply (⟨.txJitterLevel h, hp⟩ : S₁)).comp measurable_fst
      have hK : Measurable fun q : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) =>
          ⌊(q.2 ⟨.txJitterCount h, rfl⟩ : Time → ℝ) (τ h)⌋ :=
        Int.measurable_floor.comp ((measurable_pi_apply (τ h)).comp
          ((measurable_pi_apply (⟨.txJitterCount h, rfl⟩ : S₂)).comp measurable_snd))
      exact heval.comp (hL.prodMk hK)
    | rxJitterLevel h =>
      refine measurable_pi_iff.mpr fun n => ?_
      have heval : Measurable fun z : (ℤ → ℝ) × ℤ => z.1 (n + z.2) :=
        measurable_from_prod_countable_left fun k => measurable_pi_apply (n + k)
      have hL : Measurable fun q : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) =>
          (q.1 ⟨.rxJitterLevel h, hp⟩ : ℤ → ℝ) :=
        (measurable_pi_apply (⟨.rxJitterLevel h, hp⟩ : S₁)).comp measurable_fst
      have hK : Measurable fun q : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) =>
          ⌊(q.2 ⟨.rxJitterCount h, rfl⟩ : Time → ℝ) (τ h)⌋ :=
        Int.measurable_floor.comp ((measurable_pi_apply (τ h)).comp
          ((measurable_pi_apply (⟨.rxJitterCount h, rfl⟩ : S₂)).comp measurable_snd))
      exact heval.comp (hL.prodMk hK)
    | split _ | offset _ | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _
    | reportError _ | deviceJitter _ | jitterCount _ _ | linkPaused _ _ | outage _ _
    | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _ | txJitterCount _
    | rxJitterCount _ | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm =>
      exact absurd hp Bool.false_ne_true
  have hslice_mp : ∀ y : (p : S₂) → p.1.Val,
      MeasurePreserving (fun (x : (p : S₁) → p.1.Val) (p : S₁) => shiftFor y p (x p)) μ₁ μ₁ := by
    intro y
    have hfm : ∀ p : S₁, Measurable (shiftFor y p) := by
      rintro ⟨p, hp⟩
      cases p with
      | jitterLevel i j => exact measurable_pi_iff.mpr fun n => measurable_pi_apply _
      | txJitterLevel h => exact measurable_pi_iff.mpr fun n => measurable_pi_apply _
      | rxJitterLevel h => exact measurable_pi_iff.mpr fun n => measurable_pi_apply _
      | split _ | offset _ | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _
      | reportError _ | deviceJitter _ | jitterCount _ _ | linkPaused _ _ | outage _ _
      | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _ | txJitterCount _
      | rxJitterCount _ | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm =>
        exact absurd hp Bool.false_ne_true
    refine ⟨measurable_pi_iff.mpr fun p => (hfm p).comp (measurable_pi_apply p), ?_⟩
    rw [hμ₁_pi]
    have _ : ∀ p : S₁, IsProbabilityMeasure (P.map fun ω => (D ω).part o p.1) :=
      fun p => (Measure.isProbabilityMeasure_map_iff (hpart_m p.1)).mpr hprob
    rw [Measure.infinitePi_map_pi _ hfm]
    congr 1
    funext ⟨p, hp⟩
    cases p with
    | jitterLevel i j =>
      have _ := f.jitterLaw_prob i j
      have hlj := (hD.jitterLevel_law i j).map_eq
      change (P.map fun ω => (D ω).jitterLevel i j).map _ = P.map fun ω => (D ω).jitterLevel i j
      rw [hlj]
      exact (measurePreserving_shiftCells (f.jitterLaw i j) _).map_eq
    | txJitterLevel h =>
      have _ := f.txJitterLaw_prob h
      have hlj := (hD.txJitterLevel_law h).map_eq
      change (P.map fun ω => (D ω).txJitterLevel h).map _ = P.map fun ω => (D ω).txJitterLevel h
      rw [hlj]
      exact (measurePreserving_shiftCells (f.txJitterLaw h) _).map_eq
    | rxJitterLevel h =>
      have _ := f.rxJitterLaw_prob h
      have hlj := (hD.rxJitterLevel_law h).map_eq
      change (P.map fun ω => (D ω).rxJitterLevel h).map _ = P.map fun ω => (D ω).rxJitterLevel h
      rw [hlj]
      exact (measurePreserving_shiftCells (f.rxJitterLaw h) _).map_eq
    | split _ | offset _ | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _
    | reportError _ | deviceJitter _ | jitterCount _ _ | linkPaused _ _ | outage _ _
    | dropped _ _ _ | hostPaused _ | reportQuant _ | reportOutlier _ | txJitterCount _
    | rxJitterCount _ | pktJitter _ _ | mediumStorm _ | stormLoss _ _ | channelStorm =>
      exact absurd hp Bool.false_ne_true
  have hΦ_mp : (μ₁.prod μ₂).map Φ = μ₁.prod μ₂ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hΦ_meas hA, Measure.prod_apply_symm (hΦ_meas hA),
      Measure.prod_apply_symm hA]
    refine lintegral_congr fun y => ?_
    have hsec : MeasurableSet ((fun x : (p : S₁) → p.1.Val => (x, y)) ⁻¹' A) :=
      measurable_prodMk_right hA
    have hpre : (fun x : (p : S₁) → p.1.Val => (x, y)) ⁻¹' (Φ ⁻¹' A)
        = (fun x p => shiftFor y p (x p)) ⁻¹' ((fun x => (x, y)) ⁻¹' A) := rfl
    rw [hpre, (hslice_mp y).measure_preimage hsec.nullMeasurableSet]
  let merge : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) → (p : Part H R) → p.Val :=
    fun q p => if h : p.isJitterLevel = true then q.1 ⟨p, h⟩
      else q.2 ⟨p, Bool.eq_false_iff.mpr h⟩
  have hmerge_meas : Measurable merge := by
    refine measurable_pi_iff.mpr fun p => ?_
    by_cases h : p.isJitterLevel = true
    · simp only [merge, h, dite_true]
      exact (measurable_pi_apply (⟨p, h⟩ : S₁)).comp measurable_fst
    · simp only [merge, h]
      exact (measurable_pi_apply (⟨p, Bool.eq_false_iff.mpr h⟩ : S₂)).comp measurable_snd
  let rebuild : ((p : S₁) → p.1.Val) × ((p : S₂) → p.1.Val) → Draw H R :=
    fun q => Draw.ofParts (merge q)
  have hrebuild_meas : Measurable rebuild := measurable_ofParts.comp hmerge_meas
  have hrec : ∀ ω, rebuild (X₁ ω, X₂ ω) = D ω := fun ω => by
    have hm_eq : merge (X₁ ω, X₂ ω) = (D ω).part o := by
      funext p
      by_cases h : p.isJitterLevel = true
      · simp [merge, X₁, h]
      · simp [merge, X₂, h]
    change Draw.ofParts (merge (X₁ ω, X₂ ω)) = D ω
    rw [hm_eq]
    exact Draw.ofParts_eq (D ω) (hD.split_swap ω)
  have hrec_shift : ∀ ω, rebuild (Φ (X₁ ω, X₂ ω)) = (D ω).shiftJitterLevels τ := fun ω => by
    have hm_eq : merge (Φ (X₁ ω, X₂ ω)) = ((D ω).shiftJitterLevels τ).part o := by
      funext p
      cases p <;> rfl
    change Draw.ofParts (merge (Φ (X₁ ω, X₂ ω))) = (D ω).shiftJitterLevels τ
    rw [hm_eq]
    exact Draw.ofParts_eq _ (hD.split_swap ω)
  have hprod : P.map (fun ω => (X₁ ω, X₂ ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁m hX₂m).mp hind
  have hX12m : AEMeasurable (fun ω => (X₁ ω, X₂ ω)) P := hX₁m.prodMk hX₂m
  have h1 : (fun ω => (D ω).shiftJitterLevels τ) = (rebuild ∘ Φ) ∘ (fun ω => (X₁ ω, X₂ ω)) :=
    funext fun ω => (hrec_shift ω).symm
  have h2 : D = rebuild ∘ (fun ω => (X₁ ω, X₂ ω)) :=
    funext fun ω => (hrec ω).symm
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable (hrebuild_meas.comp hΦ_meas).aemeasurable hX12m,
    hprod, ← Measure.map_map hrebuild_meas hΦ_meas, hΦ_mp,
    ← hprod, AEMeasurable.map_map_of_aemeasurable hrebuild_meas.aemeasurable hX12m, ← h2]

/-! ## Step 2: shifting each time-indexed part independently -/

/-- Shift a single part `p` of a draw according to per-host shifts `τ`. -/
def Part.shiftIndep (m : Told H R) (τ : H → ℝ) : (p : Part H R) → p.Val → p.Val
  | .split _ => id
  | .offset _ => id
  | .logRate _ => id
  | .wander h _ => fun x t => x (t + τ h)
  | .deviceLogRate _ => id
  | .deviceWander x _ => fun g t => g (t + τ (m.deviceHost x))
  | .reportError x => fun g t => g (t + τ (m.deviceHost x))
  | .deviceJitter _ => id
  | .jitterCount i _ => fun x t => x (t + τ i) - x (τ i)
  | .jitterLevel _ _ => id
  | .linkPaused i _ => fun x t => x (t + τ i) - x (τ i)
  | .outage i _ => fun x t => x (t + τ i) - x (τ i)
  | .dropped _ _ _ => id
  | .hostPaused h => fun x t => x (t + τ h) - x (τ h)
  | .reportQuant _ => id
  | .reportOutlier _ => id
  | .txJitterCount h => fun x t => x (t + τ h) - x (τ h)
  | .txJitterLevel _ => id
  | .rxJitterCount h => fun x t => x (t + τ h) - x (τ h)
  | .rxJitterLevel _ => id
  | .pktJitter _ _ => id
  | .mediumStorm h => fun x t => x (t + τ h) - x (τ h)
  | .stormLoss i _ => fun x t => x (t + τ i) - x (τ i)
  | .channelStorm => fun x t => x (t + τ m.sender) - x (τ m.sender)

theorem measurable_part_shiftIndep (m : Told H R) (τ : H → ℝ) (p : Part H R) :
    Measurable (Part.shiftIndep m τ p) := by
  cases p with
  | split _ | offset _ | logRate _ | deviceLogRate _ | deviceJitter _
  | jitterLevel _ _ | dropped _ _ _ | reportQuant _ | reportOutlier _
  | txJitterLevel _ | rxJitterLevel _ | pktJitter _ _ => exact measurable_id
  | wander h _ => exact measurable_path_shift (τ h)
  | deviceWander x _ => exact measurable_path_shift (τ (m.deviceHost x))
  | reportError x => exact measurable_path_shift (τ (m.deviceHost x))
  | jitterCount i _ => exact measurable_path_shift_sub (τ i)
  | linkPaused i _ => exact measurable_path_shift_sub (τ i)
  | outage i _ => exact measurable_path_shift_sub (τ i)
  | hostPaused h => exact measurable_path_shift_sub (τ h)
  | txJitterCount h => exact measurable_path_shift_sub (τ h)
  | rxJitterCount h => exact measurable_path_shift_sub (τ h)
  | mediumStorm h => exact measurable_path_shift_sub (τ h)
  | stormLoss i _ => exact measurable_path_shift_sub (τ i)
  | channelStorm => exact measurable_path_shift_sub (τ m.sender)

/-- Apply `Part.shiftIndep` to every field of a draw (without touching jitter levels). -/
def Draw.shiftIndep (m : Told H R) (τ : H → ℝ) (d : Draw H R) : Draw H R where
  split := d.split
  offset := d.offset
  logRate := d.logRate
  wander := fun h k t => d.wander h k (t + τ h)
  deviceLogRate := d.deviceLogRate
  deviceWander := fun x k t => d.deviceWander x k (t + τ (m.deviceHost x))
  reportError := fun x t => d.reportError x (t + τ (m.deviceHost x))
  deviceJitter := d.deviceJitter
  jitterCount := fun i j t => d.jitterCount i j (t + τ i) - d.jitterCount i j (τ i)
  jitterLevel := d.jitterLevel
  linkPaused := fun i j t => d.linkPaused i j (t + τ i) - d.linkPaused i j (τ i)
  outage := fun i j t => d.outage i j (t + τ i) - d.outage i j (τ i)
  dropped := d.dropped
  hostPaused := fun h t => d.hostPaused h (t + τ h) - d.hostPaused h (τ h)
  reportQuant := d.reportQuant
  reportOutlier := d.reportOutlier
  txJitterCount := fun h t => d.txJitterCount h (t + τ h) - d.txJitterCount h (τ h)
  txJitterLevel := d.txJitterLevel
  rxJitterCount := fun h t => d.rxJitterCount h (t + τ h) - d.rxJitterCount h (τ h)
  rxJitterLevel := d.rxJitterLevel
  pktJitter := d.pktJitter
  mediumStorm := fun h t => d.mediumStorm h (t + τ h) - d.mediumStorm h (τ h)
  stormLoss := fun i j t => d.stormLoss i j (t + τ i) - d.stormLoss i j (τ i)
  channelStorm := fun t => d.channelStorm (t + τ m.sender) - d.channelStorm (τ m.sender)

theorem measurable_shiftIndep (m : Told H R) (τ : H → ℝ) :
    Measurable (Draw.shiftIndep m τ) :=
  measurable_draw measurable_draw_split measurable_draw_offset measurable_draw_logRate
    (measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun k =>
      (measurable_path_shift (τ h)).comp ((measurable_pi_apply k).comp
        ((measurable_pi_apply h).comp measurable_draw_wander)))
    measurable_draw_deviceLogRate
    (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun k =>
      (measurable_path_shift (τ (m.deviceHost x))).comp ((measurable_pi_apply k).comp
        ((measurable_pi_apply x).comp measurable_draw_deviceWander)))
    (measurable_pi_iff.mpr fun x =>
      (measurable_path_shift (τ (m.deviceHost x))).comp
        ((measurable_pi_apply x).comp measurable_draw_reportError))
    measurable_draw_deviceJitter
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_path_shift_sub (τ i)).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp measurable_draw_jitterCount)))
    measurable_draw_jitterLevel
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_path_shift_sub (τ i)).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp measurable_draw_linkPaused)))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_path_shift_sub (τ i)).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp measurable_draw_outage)))
    measurable_draw_dropped
    (measurable_pi_iff.mpr fun h =>
      (measurable_path_shift_sub (τ h)).comp
        ((measurable_pi_apply h).comp measurable_draw_hostPaused))
    measurable_draw_reportQuant
    measurable_draw_reportOutlier
    (measurable_pi_iff.mpr fun h =>
      (measurable_path_shift_sub (τ h)).comp
        ((measurable_pi_apply h).comp measurable_draw_txJitterCount))
    measurable_draw_txJitterLevel
    (measurable_pi_iff.mpr fun h =>
      (measurable_path_shift_sub (τ h)).comp
        ((measurable_pi_apply h).comp measurable_draw_rxJitterCount))
    measurable_draw_rxJitterLevel
    measurable_draw_pktJitter
    (measurable_pi_iff.mpr fun h =>
      (measurable_path_shift_sub (τ h)).comp
        ((measurable_pi_apply h).comp measurable_draw_mediumStorm))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (measurable_path_shift_sub (τ i)).comp ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp measurable_draw_stormLoss)))
    ((measurable_path_shift_sub (τ m.sender)).comp measurable_draw_channelStorm)

theorem Prior.map_part_shiftIndep {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (o : Orientation H)
    (τ : H → ℝ) (p : Part H R) :
    P.map (fun ω => Part.shiftIndep m τ p ((D ω).part o p))
      = P.map (fun ω => (D ω).part o p) := by
  have hprob := hD.prob
  cases p with
  | split _ | offset _ | logRate _ | deviceLogRate _ | deviceJitter _
  | jitterLevel _ _ | dropped _ _ _ | reportQuant _ | reportOutlier _
  | txJitterLevel _ | rxJitterLevel _ | pktJitter _ _ => rfl
  | wander h k =>
    exact map_shift_of_isGaussianProcess (hD.wander_gaussian h k)
      (fun ω => hD.wander_continuous ω h k) (hD.wander_mean h k)
      (c := fun y => Real.exp (-|y| / f.wanderTime h k)) (hD.wander_covariance h k) (τ h)
  | deviceWander x k =>
    exact map_shift_of_isGaussianProcess (hD.deviceWander_gaussian x k)
      (fun ω => hD.deviceWander_continuous ω x k) (hD.deviceWander_mean x k)
      (c := fun y => Real.exp (-|y| / f.deviceWanderTime x k))
      (hD.deviceWander_covariance x k) (τ (m.deviceHost x))
  | reportError x =>
    exact map_shift_of_isGaussianProcess (hD.reportError_gaussian x)
      (fun ω => hD.reportError_continuous ω x) (hD.reportError_mean x)
      (c := fun y => f.reportSize x ^ 2 * Real.exp (-|y| / f.reportTime x))
      (hD.reportError_covariance x) (τ (m.deviceHost x))
  | jitterCount i j =>
    refine map_shift_of_hasIncrementLaws (hD.jitterCount_law i j).hasIncrementLaws
      (hD.jitterCount_law i j).rightContinuous (τ i) fun s t => ?_
    congr 2; ring
  | linkPaused i j =>
    refine map_shift_of_hasIncrementLaws (hD.linkPaused_law i j).hasIncrementLaws
      (hD.linkPaused_law i j).rightContinuous (τ i) fun s t => ?_
    congr 2; ring
  | outage i j =>
    refine map_shift_of_hasIncrementLaws (hD.outage_law i j).hasIncrementLaws
      (hD.outage_law i j).rightContinuous (τ i) fun s t => ?_
    congr 2; ring
  | hostPaused h =>
    refine map_shift_of_hasIncrementLaws (hD.hostPaused_law h).hasIncrementLaws
      (hD.hostPaused_law h).rightContinuous (τ h) fun s t => ?_
    congr 2; ring
  | txJitterCount h =>
    refine map_shift_of_hasIncrementLaws (hD.txJitterCount_law h).hasIncrementLaws
      (hD.txJitterCount_law h).rightContinuous (τ h) fun s t => ?_
    congr 2; ring
  | rxJitterCount h =>
    refine map_shift_of_hasIncrementLaws (hD.rxJitterCount_law h).hasIncrementLaws
      (hD.rxJitterCount_law h).rightContinuous (τ h) fun s t => ?_
    congr 2; ring
  | mediumStorm h =>
    refine map_shift_of_hasIncrementLaws (hD.mediumStorm_law h).hasIncrementLaws
      (hD.mediumStorm_law h).rightContinuous (τ h) fun s t => ?_
    congr 2; ring
  | stormLoss i j =>
    refine map_shift_of_hasIncrementLaws (hD.stormLoss_law i j).hasIncrementLaws
      (hD.stormLoss_law i j).rightContinuous (τ i) fun s t => ?_
    congr 2; ring
  | channelStorm =>
    refine map_shift_of_hasIncrementLaws hD.channelStorm_law.hasIncrementLaws
      hD.channelStorm_law.rightContinuous (τ m.sender) fun s t => ?_
    congr 2; ring

theorem Prior.map_shiftIndep [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (τ : H → ℝ) :
    P.map (fun ω => (D ω).shiftIndep m τ) = P.map D := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let o := refOrientation H
  have hpm : AEMeasurable (fun ω (p : Part H R) => (D ω).part o p) P :=
    (measurable_pi_iff.mpr fun p => measurable_part o p).comp_aemeasurable hm
  have hshift : Measurable fun (x : (p : Part H R) → p.Val) (p : Part H R) =>
      Part.shiftIndep m τ p (x p) :=
    measurable_pi_iff.mpr fun p => (measurable_part_shiftIndep m τ p).comp (measurable_pi_apply p)
  have _ : ∀ p : Part H R, IsProbabilityMeasure (P.map fun ω => (D ω).part o p) :=
    fun p => (Measure.isProbabilityMeasure_map_iff (hpm.eval p)).mpr hprob
  have hparts_eq :
      P.map (fun ω (p : Part H R) => Part.shiftIndep m τ p ((D ω).part o p))
        = P.map (fun ω (p : Part H R) => (D ω).part o p) := by
    have hlaw := (hD.independent o).map_fun_eq_infinitePi_map₀ hpm
    change P.map ((fun (x : (p : Part H R) → p.Val) (p : Part H R) =>
        Part.shiftIndep m τ p (x p)) ∘ fun ω p => (D ω).part o p) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hshift.aemeasurable hpm, hlaw,
      Measure.infinitePi_map_pi _ (fun p => measurable_part_shiftIndep m τ p)]
    congr 1
    funext p
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_part_shiftIndep m τ p).aemeasurable
      (hpm.eval p)]
    exact hD.map_part_shiftIndep o τ p
  have h1 : (fun ω => (D ω).shiftIndep m τ)
      = Draw.ofParts ∘ fun ω p => Part.shiftIndep m τ p ((D ω).part o p) := by
    funext ω
    have hsp : ∀ i j, ((D ω).shiftIndep m τ).split i j + ((D ω).shiftIndep m τ).split j i = 1 :=
      hD.split_swap ω
    have hpe : (fun p => Part.shiftIndep m τ p ((D ω).part o p))
        = ((D ω).shiftIndep m τ).part o := by
      funext p
      cases p <;> rfl
    change _ = Draw.ofParts (fun p => Part.shiftIndep m τ p ((D ω).part o p))
    rw [hpe, Draw.ofParts_eq _ hsp]
  have h2 : D = Draw.ofParts ∘ fun ω p => (D ω).part o p :=
    funext fun ω => (Draw.ofParts_eq (D ω) (hD.split_swap ω)).symm
  have hpm_shift : AEMeasurable (fun ω p => Part.shiftIndep m τ p ((D ω).part o p)) P :=
    hshift.comp_aemeasurable hpm
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable measurable_ofParts.aemeasurable hpm_shift,
    hparts_eq, AEMeasurable.map_map_of_aemeasurable measurable_ofParts.aemeasurable hpm, ← h2]

/-! ## Combined per-host and uniform time shifts -/

/-- Shift every time-indexed process of `d` according to per-host offsets `τ`,
including re-indexing each link's `jitterLevel` by `⌊d.jitterCount i j (τ i)⌋`. -/
def Draw.shiftBy (m : Told H R) (τ : H → ℝ) (d : Draw H R) : Draw H R :=
  (d.shiftJitterLevels τ).shiftIndep m τ

theorem measurable_shiftBy (m : Told H R) (τ : H → ℝ) :
    Measurable (Draw.shiftBy m τ) :=
  (measurable_shiftIndep m τ).comp (measurable_shiftJitterLevels τ)

/-- **Any per-host shift `τ : H → ℝ` preserves the joint law of `Draw H R`.** -/
theorem Prior.map_shiftBy [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (τ : H → ℝ) :
    P.map (fun ω => (D ω).shiftBy m τ) = P.map D := by
  have hm := hD.aemeasurable
  have h1 : (fun ω => (D ω).shiftBy m τ)
      = (Draw.shiftIndep m τ) ∘ (fun ω => (D ω).shiftJitterLevels τ) := rfl
  have hjm : AEMeasurable (fun ω => (D ω).shiftJitterLevels τ) P :=
    (measurable_shiftJitterLevels τ).comp_aemeasurable hm
  rw [h1,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_shiftIndep m τ).aemeasurable hjm,
    hD.map_shiftJitterLevels τ,
    AEMeasurable.map_map_of_aemeasurable (measurable_shiftIndep m τ).aemeasurable hm]
  exact hD.map_shiftIndep τ

/-- Shift every time-indexed process of `d` uniformly by `ℓ`. -/
def Draw.shiftTime (m : Told H R) (ℓ : ℝ) (d : Draw H R) : Draw H R :=
  d.shiftBy m (fun _ => ℓ)

theorem measurable_shiftTime (m : Told H R) (ℓ : ℝ) :
    Measurable (Draw.shiftTime m ℓ) :=
  measurable_shiftBy m (fun _ => ℓ)

theorem Prior.map_shiftTime [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (ℓ : ℝ) :
    P.map (fun ω => (D ω).shiftTime m ℓ) = P.map D :=
  hD.map_shiftBy (fun _ => ℓ)

/-- **Maximal ergodic inequality for uniform time shifts in `StreamingWorld`.** -/
theorem Prior.lintegral_limsup_shift [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (ℓ : ℝ)
    {Γ : Draw H R → ℝ≥0∞} (hΓ : Measurable Γ) :
    ∫⁻ ω, limsup (fun n : ℕ =>
        (∑ i ∈ Finset.range n, Γ ((Draw.shiftTime m ℓ)^[i] (D ω))) / n) atTop ∂P
      ≤ ∫⁻ ω, Γ (D ω) ∂P := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have _ : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hm).mpr hprob
  have hT : MeasurePreserving (Draw.shiftTime m ℓ) (P.map D) (P.map D) := by
    refine ⟨measurable_shiftTime m ℓ, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_shiftTime m ℓ).aemeasurable hm]
    exact hD.map_shiftTime ℓ
  have hmain := Unisono.Spec.lintegral_limsup_average_le hT hΓ
  have hF : Measurable fun d : Draw H R =>
      limsup (fun n : ℕ => (∑ i ∈ Finset.range n, Γ ((Draw.shiftTime m ℓ)^[i] d)) / n) atTop :=
    Measurable.limsup fun n => (Finset.measurable_sum _ fun i _ =>
      hΓ.comp ((measurable_shiftTime m ℓ).iterate i)).div_const _
  rw [lintegral_map' hF.aemeasurable hm, lintegral_map' hΓ.aemeasurable hm] at hmain
  exact hmain

end Unisono.Spec.StreamingWorld
