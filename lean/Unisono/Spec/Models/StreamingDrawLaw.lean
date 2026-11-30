/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingExists
public import Unisono.Spec.Models.GaussianLaw
public import Unisono.Spec.Models.IncrementLaw
public import Unisono.Spec.Models.GenerativeDrawLaw

/-!
# Uniqueness of the law of the draw in the streaming model

Every random world belonging to a member `f : Member m` of the streaming
model (`Prior m f P D`) has the **exact same** distribution on draws `Draw H R`
as the canonical product probability space `Measure.infinitePi (partLaw m f)`,
with all wandering clocks, report errors, device callback jitter, and network
disturbances active simultaneously:

* `measurable_draw`, `measurable_part`, `Prior.aemeasurable`.
* `Draw.ofParts`, `Draw.ofParts_eq`, `measurable_ofParts`: rebuilding a draw
  measurably from its fourteen independent parts.
* `Prior.map_draw_eq`: any two random worlds of the same member `f` induce
  the same pushforward law `P.map D = P'.map D'`.
* `expectedCost_eq_canonical`: any solution with `measurableCost` has the
  exact same expected cost in every random world of `f`, equal to its
  expected cost on the canonical product space.
* `Prior.of_map_eq`: any shaped draw with the same law is a `Prior`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Measurability of the fourteen parts of a draw -/

theorem measurable_draw_tuple : Measurable fun d : Draw H R =>
    (d.split, d.offset, d.logRate, d.wander, d.deviceLogRate, d.deviceWander, d.reportError,
      d.deviceJitter, d.jitterCount, d.jitterLevel, d.linkPaused, d.outage, d.dropped,
      d.hostPaused) :=
  comap_measurable _

theorem measurable_draw_split : Measurable fun d : Draw H R => d.split :=
  measurable_draw_tuple.fst
theorem measurable_draw_offset : Measurable fun d : Draw H R => d.offset :=
  measurable_draw_tuple.snd.fst
theorem measurable_draw_logRate : Measurable fun d : Draw H R => d.logRate :=
  measurable_draw_tuple.snd.snd.fst
theorem measurable_draw_wander : Measurable fun d : Draw H R => d.wander :=
  measurable_draw_tuple.snd.snd.snd.fst
theorem measurable_draw_deviceLogRate : Measurable fun d : Draw H R => d.deviceLogRate :=
  measurable_draw_tuple.snd.snd.snd.snd.fst
theorem measurable_draw_deviceWander : Measurable fun d : Draw H R => d.deviceWander :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.fst
theorem measurable_draw_reportError : Measurable fun d : Draw H R => d.reportError :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_deviceJitter : Measurable fun d : Draw H R => d.deviceJitter :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_jitterCount : Measurable fun d : Draw H R => d.jitterCount :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_jitterLevel : Measurable fun d : Draw H R => d.jitterLevel :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_linkPaused : Measurable fun d : Draw H R => d.linkPaused :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_outage : Measurable fun d : Draw H R => d.outage :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_dropped : Measurable fun d : Draw H R => d.dropped :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
theorem measurable_draw_hostPaused : Measurable fun d : Draw H R => d.hostPaused :=
  measurable_draw_tuple.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd

theorem measurable_draw {α : Type*} [MeasurableSpace α] {g : α → Draw H R}
    (h1 : Measurable fun a => (g a).split) (h2 : Measurable fun a => (g a).offset)
    (h3 : Measurable fun a => (g a).logRate) (h4 : Measurable fun a => (g a).wander)
    (h5 : Measurable fun a => (g a).deviceLogRate)
    (h6 : Measurable fun a => (g a).deviceWander)
    (h7 : Measurable fun a => (g a).reportError)
    (h8 : Measurable fun a => (g a).deviceJitter)
    (h9 : Measurable fun a => (g a).jitterCount)
    (h10 : Measurable fun a => (g a).jitterLevel)
    (h11 : Measurable fun a => (g a).linkPaused) (h12 : Measurable fun a => (g a).outage)
    (h13 : Measurable fun a => (g a).dropped) (h14 : Measurable fun a => (g a).hostPaused) :
    Measurable g :=
  measurable_comap_iff.mpr (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk
    (h6.prodMk (h7.prodMk (h8.prodMk (h9.prodMk (h10.prodMk (h11.prodMk
      (h12.prodMk (h13.prodMk h14)))))))))))))

theorem measurable_part (o : Orientation H) (p : Part H R) :
    Measurable fun d : Draw H R => d.part o p := by
  cases p with
  | split z =>
    exact (measurable_pi_apply (o z).1.2).comp
      ((measurable_pi_apply (o z).1.1).comp measurable_draw_split)
  | offset h => exact (measurable_pi_apply h).comp measurable_draw_offset
  | logRate h => exact (measurable_pi_apply h).comp measurable_draw_logRate
  | wander h k =>
    exact (measurable_pi_apply k).comp ((measurable_pi_apply h).comp measurable_draw_wander)
  | deviceLogRate x => exact (measurable_pi_apply x).comp measurable_draw_deviceLogRate
  | deviceWander x k =>
    exact (measurable_pi_apply k).comp
      ((measurable_pi_apply x).comp measurable_draw_deviceWander)
  | reportError x => exact (measurable_pi_apply x).comp measurable_draw_reportError
  | deviceJitter x => exact (measurable_pi_apply x).comp measurable_draw_deviceJitter
  | jitterCount i j =>
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterCount)
  | jitterLevel i j =>
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_jitterLevel)
  | linkPaused i j =>
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_linkPaused)
  | outage i j =>
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_outage)
  | dropped i j q =>
    exact (measurable_pi_apply q).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp measurable_draw_dropped))
  | hostPaused h => exact (measurable_pi_apply h).comp measurable_draw_hostPaused

/-! ## Rebuilding a draw from its fourteen parts -/

/-- Rebuild a draw from a dependent assignment to all fourteen parts (with
unordered host pairs oriented by `refOrientation H`). -/
def Draw.ofParts [DecidableEq H] (x : (p : Part H R) → p.Val) : Draw H R where
  split := fun i j =>
    if h : i = j then 1 / 2
    else
      let v : ℝ := x (Part.split (pairOf i j h))
      if (refOrientation H (pairOf i j h)).1 = (i, j) then v else 1 - v
  offset := fun h => x (.offset h)
  logRate := fun h => x (.logRate h)
  wander := fun h k => x (.wander h k)
  deviceLogRate := fun d => x (.deviceLogRate d)
  deviceWander := fun d k => x (.deviceWander d k)
  reportError := fun d => x (.reportError d)
  deviceJitter := fun d => x (.deviceJitter d)
  jitterCount := fun i j => x (.jitterCount i j)
  jitterLevel := fun i j => x (.jitterLevel i j)
  linkPaused := fun i j => x (.linkPaused i j)
  outage := fun i j => x (.outage i j)
  dropped := fun i j q => x (.dropped i j q)
  hostPaused := fun h => x (.hostPaused h)

theorem Draw.ofParts_eq [DecidableEq H] (d : Draw H R)
    (hswap : ∀ i j, d.split i j + d.split j i = 1) :
    Draw.ofParts (d.part (refOrientation H)) = d := by
  have hsplit : (Draw.ofParts (d.part (refOrientation H))).split = d.split := by
    funext i j
    by_cases h : i = j
    · subst h
      have h1 : (Draw.ofParts (d.part (refOrientation H))).split i i = 1 / 2 := by
        simp [Draw.ofParts]
      rw [h1]
      linarith [hswap i i]
    · simp only [Draw.ofParts, dite_eq_right h]
      rcases refOrientation_pairOf i j h with hp | hp
      · rw [ite_eq_left hp]
        change d.split (refOrientation H (pairOf i j h)).1.1
          (refOrientation H (pairOf i j h)).1.2 = d.split i j
        rw [hp]
      · have hne : (refOrientation H (pairOf i j h)).1 ≠ (i, j) := by
          rw [hp]; intro he; exact h (Prod.ext_iff.mp he).2
        rw [ite_eq_right hne]
        change 1 - d.split (refOrientation H (pairOf i j h)).1.1
          (refOrientation H (pairOf i j h)).1.2 = d.split i j
        rw [hp]
        linarith [hswap i j]
  cases d
  dsimp only at hsplit
  simp only [Draw.ofParts, Draw.part] at hsplit ⊢
  rw [hsplit]

theorem measurable_ofParts [DecidableEq H] :
    Measurable (Draw.ofParts (H := H) (R := R)) := by
  refine measurable_draw ?_
    (measurable_pi_iff.mpr fun h => measurable_pi_apply (Part.offset h))
    (measurable_pi_iff.mpr fun h => measurable_pi_apply (Part.logRate h))
    (measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun k =>
      measurable_pi_apply (Part.wander h k))
    (measurable_pi_iff.mpr fun d => measurable_pi_apply (Part.deviceLogRate d))
    (measurable_pi_iff.mpr fun d => measurable_pi_iff.mpr fun k =>
      measurable_pi_apply (Part.deviceWander d k))
    (measurable_pi_iff.mpr fun d => measurable_pi_apply (Part.reportError d))
    (measurable_pi_iff.mpr fun d => measurable_pi_apply (Part.deviceJitter d))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (Part.jitterCount i j))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (Part.jitterLevel i j))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (Part.linkPaused i j))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (Part.outage i j))
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_iff.mpr fun q => measurable_pi_apply (Part.dropped i j q))
    (measurable_pi_iff.mpr fun h => measurable_pi_apply (Part.hostPaused h))
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  by_cases h : i = j
  · have hc : (fun x : (p : Part H R) → p.Val => (Draw.ofParts x).split i j) = fun _ => 1 / 2 :=
      funext fun _ => by simp [Draw.ofParts, h]
    rw [hc]; exact measurable_const
  · by_cases hp : (refOrientation H (pairOf i j h)).1 = (i, j)
    · have hc : (fun x : (p : Part H R) → p.Val => (Draw.ofParts x).split i j)
          = fun x => (x (Part.split (pairOf i j h)) : ℝ) :=
        funext fun x => by dsimp only [Draw.ofParts]; rw [dite_eq_right h, ite_eq_left hp]
      rw [hc]
      exact (measurable_pi_apply (Part.split (pairOf i j h)) :
        Measurable fun x : (p : Part H R) → p.Val => (x (Part.split (pairOf i j h)) : ℝ))
    · have hc : (fun x : (p : Part H R) → p.Val => (Draw.ofParts x).split i j)
          = fun x => 1 - (let v : ℝ := x (Part.split (pairOf i j h)); v) :=
        funext fun x => by dsimp only [Draw.ofParts]; rw [dite_eq_right h, ite_eq_right hp]
      rw [hc]
      exact measurable_const.sub (measurable_pi_apply (Part.split (pairOf i j h)) :
        Measurable fun x : (p : Part H R) → p.Val => (x (Part.split (pairOf i j h)) : ℝ))

/-! ## Shaped draws and AEMeasurability -/

structure Draw.Shaped {m : Told H R} (f : Member m) (d : Draw H R) : Prop where
  split_swap : ∀ i j, d.split i j + d.split j i = 1
  split_mem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1
  logRate_mem : ∀ h, d.logRate h ∈ Set.Icc (-f.rateSpread) f.rateSpread
  wander_continuous : ∀ h k, Continuous (d.wander h k)
  deviceLogRate_mem : ∀ x, d.deviceLogRate x ∈ Set.Icc (-f.rateSpread) f.rateSpread
  deviceWander_continuous : ∀ x k, Continuous (d.deviceWander x k)
  reportError_continuous : ∀ x, Continuous (d.reportError x)
  deviceJitter_nonneg : ∀ x b, 0 ≤ d.deviceJitter x b
  jitterLevel_nonneg : ∀ i j n, 0 ≤ d.jitterLevel i j n
  jitterCount_zero : ∀ i j, d.jitterCount i j 0 = 0
  jitterCount_monotone : ∀ i j, Monotone (d.jitterCount i j)
  jitterCount_right : ∀ i j t, ContinuousWithinAt (d.jitterCount i j) (Set.Ici t) t
  linkPaused_zero : ∀ i j, d.linkPaused i j 0 = 0
  linkPaused_monotone : ∀ i j, Monotone (d.linkPaused i j)
  linkPaused_right : ∀ i j t, ContinuousWithinAt (d.linkPaused i j) (Set.Ici t) t
  outage_zero : ∀ i j, d.outage i j 0 = 0
  outage_monotone : ∀ i j, Monotone (d.outage i j)
  outage_right : ∀ i j t, ContinuousWithinAt (d.outage i j) (Set.Ici t) t
  hostPaused_zero : ∀ h, d.hostPaused h 0 = 0
  hostPaused_monotone : ∀ h, Monotone (d.hostPaused h)
  hostPaused_right : ∀ h t, ContinuousWithinAt (d.hostPaused h) (Set.Ici t) t

section PriorProps

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {m : Told H R} {f : Member m}
  {P : Measure Ω} {P' : Measure Ω'} {D : Ω → Draw H R} {D' : Ω' → Draw H R}

theorem Prior.shaped (hD : Prior m f P D) (ω : Ω) : (D ω).Shaped f where
  split_swap := hD.split_swap ω
  split_mem := hD.split_mem ω
  logRate_mem := hD.logRate_mem ω
  wander_continuous := hD.wander_continuous ω
  deviceLogRate_mem := hD.deviceLogRate_mem ω
  deviceWander_continuous := hD.deviceWander_continuous ω
  reportError_continuous := hD.reportError_continuous ω
  deviceJitter_nonneg := hD.deviceJitter_nonneg ω
  jitterLevel_nonneg := hD.jitterLevel_nonneg ω
  jitterCount_zero := fun i j => (hD.jitterCount_law i j).zero ω
  jitterCount_monotone := fun i j => (hD.jitterCount_law i j).monotone ω
  jitterCount_right := fun i j t => (hD.jitterCount_law i j).rightContinuous ω t
  linkPaused_zero := fun i j => (hD.linkPaused_law i j).zero ω
  linkPaused_monotone := fun i j => (hD.linkPaused_law i j).monotone ω
  linkPaused_right := fun i j t => (hD.linkPaused_law i j).rightContinuous ω t
  outage_zero := fun i j => (hD.outage_law i j).zero ω
  outage_monotone := fun i j => (hD.outage_law i j).monotone ω
  outage_right := fun i j t => (hD.outage_law i j).rightContinuous ω t
  hostPaused_zero := fun h => (hD.hostPaused_law h).zero ω
  hostPaused_monotone := fun h => (hD.hostPaused_law h).monotone ω
  hostPaused_right := fun h t => (hD.hostPaused_law h).rightContinuous ω t

theorem IsEpisodePath.hasIncrementLaws {rate : ℝ} {F : Measure ℝ} {X : Time → Ω → ℝ}
    (hX : IsEpisodePath rate F X P) :
    HasIncrementLaws (fun s t => GenerativeWorld.pauseLaw (Real.toNNReal (rate * (t - s))) F)
      X P :=
  ⟨hX.zero, hX.increments, hX.law⟩

theorem IsEpisodePath.aemeasurable_path {rate : ℝ} {F : Measure ℝ} {X : Time → Ω → ℝ}
    (hX : IsEpisodePath rate F X P) : AEMeasurable (fun ω t => X t ω) P :=
  Unisono.Spec.aemeasurable_path hX.hasIncrementLaws.aemeasurable hX.rightContinuous

theorem Prior.aemeasurable [Countable H] (hD : Prior m f P D) : AEMeasurable D P := by
  have hsplit : AEMeasurable (fun ω => (D ω).split) P := by
    refine aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => ?_
    by_cases hij : i = j
    · have hc : (fun ω => (D ω).split i j) = fun _ => 1 / 2 := funext fun ω => by
        have h := hD.split_swap ω i j; rw [← hij] at h ⊢; linarith
      rw [hc]; exact aemeasurable_const
    · exact (hD.split_law i j hij).aemeasurable
  have hoffset : AEMeasurable (fun ω => (D ω).offset) P :=
    aemeasurable_pi_iff.mpr fun h => HasLaw.aemeasurable (hD.offset_law h)
  have hlogRate : AEMeasurable (fun ω => (D ω).logRate) P :=
    aemeasurable_pi_iff.mpr fun h => (hD.logRate_law h).aemeasurable
  have hwander : AEMeasurable (fun ω => (D ω).wander) P :=
    aemeasurable_pi_iff.mpr fun h => aemeasurable_pi_iff.mpr fun k =>
      Unisono.Spec.aemeasurable_path (fun t => (hD.wander_gaussian h k).aemeasurable t)
        fun ω t => (hD.wander_continuous ω h k).continuousWithinAt
  have hdevlog : AEMeasurable (fun ω => (D ω).deviceLogRate) P :=
    aemeasurable_pi_iff.mpr fun x => (hD.deviceLogRate_law x).aemeasurable
  have hdevwander : AEMeasurable (fun ω => (D ω).deviceWander) P :=
    aemeasurable_pi_iff.mpr fun x => aemeasurable_pi_iff.mpr fun k =>
      Unisono.Spec.aemeasurable_path (fun t => (hD.deviceWander_gaussian x k).aemeasurable t)
        fun ω t => (hD.deviceWander_continuous ω x k).continuousWithinAt
  have herr : AEMeasurable (fun ω => (D ω).reportError) P :=
    aemeasurable_pi_iff.mpr fun x =>
      Unisono.Spec.aemeasurable_path (fun t => (hD.reportError_gaussian x).aemeasurable t)
        fun ω t => (hD.reportError_continuous ω x).continuousWithinAt
  have hdevj : AEMeasurable (fun ω => (D ω).deviceJitter) P :=
    aemeasurable_pi_iff.mpr fun x => (hD.deviceJitter_law x).aemeasurable
  have hcount : AEMeasurable (fun ω => (D ω).jitterCount) P :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hD.jitterCount_law i j).aemeasurable_path
  have hlevel : AEMeasurable (fun ω => (D ω).jitterLevel) P :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hD.jitterLevel_law i j).aemeasurable
  have hlink : AEMeasurable (fun ω => (D ω).linkPaused) P :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hD.linkPaused_law i j).aemeasurable_path
  have hout : AEMeasurable (fun ω => (D ω).outage) P :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hD.outage_law i j).aemeasurable_path
  have hdrop : AEMeasurable (fun ω => (D ω).dropped) P :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      aemeasurable_pi_iff.mpr fun q => (hD.dropped_law i j q).aemeasurable
  have hhost : AEMeasurable (fun ω => (D ω).hostPaused) P :=
    aemeasurable_pi_iff.mpr fun h => (hD.hostPaused_law h).aemeasurable_path
  have htuple := hsplit.prodMk (hoffset.prodMk (hlogRate.prodMk (hwander.prodMk
    (hdevlog.prodMk (hdevwander.prodMk (herr.prodMk (hdevj.prodMk (hcount.prodMk (hlevel.prodMk
      (hlink.prodMk (hout.prodMk (hdrop.prodMk hhost))))))))))))
  have hmk := htuple.measurable_mk
  refine ⟨fun ω =>
    { split := (htuple.mk _ ω).1
      offset := (htuple.mk _ ω).2.1
      logRate := (htuple.mk _ ω).2.2.1
      wander := (htuple.mk _ ω).2.2.2.1
      deviceLogRate := (htuple.mk _ ω).2.2.2.2.1
      deviceWander := (htuple.mk _ ω).2.2.2.2.2.1
      reportError := (htuple.mk _ ω).2.2.2.2.2.2.1
      deviceJitter := (htuple.mk _ ω).2.2.2.2.2.2.2.1
      jitterCount := (htuple.mk _ ω).2.2.2.2.2.2.2.2.1
      jitterLevel := (htuple.mk _ ω).2.2.2.2.2.2.2.2.2.1
      linkPaused := (htuple.mk _ ω).2.2.2.2.2.2.2.2.2.2.1
      outage := (htuple.mk _ ω).2.2.2.2.2.2.2.2.2.2.2.1
      dropped := (htuple.mk _ ω).2.2.2.2.2.2.2.2.2.2.2.2.1
      hostPaused := (htuple.mk _ ω).2.2.2.2.2.2.2.2.2.2.2.2.2 }, ?_, ?_⟩
  · exact measurable_draw hmk.fst hmk.snd.fst hmk.snd.snd.fst hmk.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.fst hmk.snd.snd.snd.snd.snd.fst hmk.snd.snd.snd.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.snd.snd.snd.fst hmk.snd.snd.snd.snd.snd.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      hmk.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
  · filter_upwards [htuple.ae_eq_mk] with ω hω
    rw [← hω]

/-! ## Uniqueness of Gaussian process laws across probability spaces -/

private theorem map_gaussian_eq_across {X : Time → Ω → ℝ} {Y : Time → Ω' → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hXm : AEMeasurable (fun ω t => X t ω) P) (hYm : AEMeasurable (fun ω t => Y t ω) P')
    (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P')
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) :
    P.map (fun ω t => X t ω) = P'.map (fun ω t => Y t ω) := by
  have hfst : MeasurePreserving Prod.fst (P.prod P') P := MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (P.prod P') P' := MeasureTheory.measurePreserving_snd
  have hXg : IsGaussianProcess (fun t (p : Ω × Ω') => X t p.1) (P.prod P') := by
    refine ⟨fun I => ?_⟩
    have h1 := hX.hasGaussianLaw I
    have hmap : (P.prod P').map ((fun ω => I.restrict (X · ω)) ∘ Prod.fst)
        = P.map (fun ω => I.restrict (X · ω)) := by
      rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hfst.map_eq]; exact h1.aemeasurable)
        hfst.measurable.aemeasurable, hfst.map_eq]
    refine ⟨h1.aemeasurable.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving, ?_⟩
    change IsGaussian ((P.prod P').map ((fun ω => I.restrict (X · ω)) ∘ Prod.fst))
    rw [hmap]
    exact h1.isGaussian_map
  have hYg : IsGaussianProcess (fun t (p : Ω × Ω') => Y t p.2) (P.prod P') := by
    refine ⟨fun I => ?_⟩
    have h1 := hY.hasGaussianLaw I
    have hmap : (P.prod P').map ((fun ω => I.restrict (Y · ω)) ∘ Prod.snd)
        = P'.map (fun ω => I.restrict (Y · ω)) := by
      rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hsnd.map_eq]; exact h1.aemeasurable)
        hsnd.measurable.aemeasurable, hsnd.map_eq]
    refine ⟨h1.aemeasurable.comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving, ?_⟩
    change IsGaussian ((P.prod P').map ((fun ω => I.restrict (Y · ω)) ∘ Prod.snd))
    rw [hmap]
    exact h1.isGaussian_map
  have hXmp : (P.prod P').map ((fun ω t => X t ω) ∘ Prod.fst) = P.map (fun ω t => X t ω) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hfst.map_eq]; exact hXm)
      hfst.measurable.aemeasurable, hfst.map_eq]
  have hYmp : (P.prod P').map ((fun ω t => Y t ω) ∘ Prod.snd) = P'.map (fun ω t => Y t ω) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by rw [hsnd.map_eq]; exact hYm)
      hsnd.measurable.aemeasurable, hsnd.map_eq]
  rw [← hXmp, ← hYmp]
  refine map_eq_of_isGaussianProcess hXg hYg
    (hXm.comp_quasiMeasurePreserving hfst.quasiMeasurePreserving)
    (hYm.comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving) (fun t => ?_) (fun s t => ?_)
  · dsimp only [Function.comp_apply]
    rw [← MeasureTheory.integral_map hfst.measurable.aemeasurable
        (by rw [hfst.map_eq]; exact (hX.aemeasurable t).aestronglyMeasurable), hfst.map_eq,
      ← MeasureTheory.integral_map hsnd.measurable.aemeasurable
        (by rw [hsnd.map_eq]; exact (hY.aemeasurable t).aestronglyMeasurable), hsnd.map_eq, hmean t]
  · dsimp only [Function.comp_apply]
    rw [← covariance_map_fun (by rw [hfst.map_eq]; exact (hX.aemeasurable s).aestronglyMeasurable)
        (by rw [hfst.map_eq]; exact (hX.aemeasurable t).aestronglyMeasurable)
        hfst.measurable.aemeasurable, hfst.map_eq,
      ← covariance_map_fun (by rw [hsnd.map_eq]; exact (hY.aemeasurable s).aestronglyMeasurable)
        (by rw [hsnd.map_eq]; exact (hY.aemeasurable t).aestronglyMeasurable)
        hsnd.measurable.aemeasurable, hsnd.map_eq]
    exact hcov s t

/-! ## Every random world of a member has the exact same law on `Draw H R` -/

/-- Every individual part has the same law across any two random worlds of `f`. -/
theorem Prior.map_part_eq (hD : Prior m f P D) (hD' : Prior m f P' D') (o : Orientation H)
    (p : Part H R) :
    P.map (fun ω => (D ω).part o p) = P'.map (fun ω => (D' ω).part o p) := by
  have := hD.prob
  have := hD'.prob
  cases p with
  | split z =>
    have hz : s((o z).1.1, (o z).1.2) = z.1 := (o z).2
    have hne : (o z).1.1 ≠ (o z).1.2 := fun h =>
      z.2 (by rw [← hz]; exact Sym2.mk_isDiag_iff.mpr h)
    exact (hD.split_law _ _ hne).map_eq.trans (hD'.split_law _ _ hne).map_eq.symm
  | offset h => exact (hD.offset_law h).map_eq.trans (hD'.offset_law h).map_eq.symm
  | logRate h => exact (hD.logRate_law h).map_eq.trans (hD'.logRate_law h).map_eq.symm
  | wander h k =>
    exact map_gaussian_eq_across (hD.wander_gaussian h k) (hD'.wander_gaussian h k)
      (Unisono.Spec.aemeasurable_path (fun t => (hD.wander_gaussian h k).aemeasurable t)
        fun ω t => (hD.wander_continuous ω h k).continuousWithinAt)
      (Unisono.Spec.aemeasurable_path (fun t => (hD'.wander_gaussian h k).aemeasurable t)
        fun ω t => (hD'.wander_continuous ω h k).continuousWithinAt)
      (fun t => (hD.wander_mean h k t).trans (hD'.wander_mean h k t).symm)
      (fun s t => (hD.wander_covariance h k s t).trans (hD'.wander_covariance h k s t).symm)
  | deviceLogRate x =>
    exact (hD.deviceLogRate_law x).map_eq.trans (hD'.deviceLogRate_law x).map_eq.symm
  | deviceWander x k =>
    exact map_gaussian_eq_across (hD.deviceWander_gaussian x k) (hD'.deviceWander_gaussian x k)
      (Unisono.Spec.aemeasurable_path (fun t => (hD.deviceWander_gaussian x k).aemeasurable t)
        fun ω t => (hD.deviceWander_continuous ω x k).continuousWithinAt)
      (Unisono.Spec.aemeasurable_path (fun t => (hD'.deviceWander_gaussian x k).aemeasurable t)
        fun ω t => (hD'.deviceWander_continuous ω x k).continuousWithinAt)
      (fun t => (hD.deviceWander_mean x k t).trans (hD'.deviceWander_mean x k t).symm)
      (fun s t => (hD.deviceWander_covariance x k s t).trans
        (hD'.deviceWander_covariance x k s t).symm)
  | reportError x =>
    exact map_gaussian_eq_across (hD.reportError_gaussian x) (hD'.reportError_gaussian x)
      (Unisono.Spec.aemeasurable_path (fun t => (hD.reportError_gaussian x).aemeasurable t)
        fun ω t => (hD.reportError_continuous ω x).continuousWithinAt)
      (Unisono.Spec.aemeasurable_path (fun t => (hD'.reportError_gaussian x).aemeasurable t)
        fun ω t => (hD'.reportError_continuous ω x).continuousWithinAt)
      (fun t => (hD.reportError_mean x t).trans (hD'.reportError_mean x t).symm)
      (fun s t => (hD.reportError_covariance x s t).trans (hD'.reportError_covariance x s t).symm)
  | deviceJitter x =>
    exact (hD.deviceJitter_law x).map_eq.trans (hD'.deviceJitter_law x).map_eq.symm
  | jitterCount i j =>
    exact (hD.jitterCount_law i j).hasIncrementLaws.map_path_eq
      (hD'.jitterCount_law i j).hasIncrementLaws
      (hD.jitterCount_law i j).aemeasurable_path (hD'.jitterCount_law i j).aemeasurable_path
  | jitterLevel i j =>
    exact (hD.jitterLevel_law i j).map_eq.trans (hD'.jitterLevel_law i j).map_eq.symm
  | linkPaused i j =>
    exact (hD.linkPaused_law i j).hasIncrementLaws.map_path_eq
      (hD'.linkPaused_law i j).hasIncrementLaws
      (hD.linkPaused_law i j).aemeasurable_path (hD'.linkPaused_law i j).aemeasurable_path
  | outage i j =>
    exact (hD.outage_law i j).hasIncrementLaws.map_path_eq
      (hD'.outage_law i j).hasIncrementLaws
      (hD.outage_law i j).aemeasurable_path (hD'.outage_law i j).aemeasurable_path
  | dropped i j q =>
    exact (hD.dropped_law i j q).map_eq.trans (hD'.dropped_law i j q).map_eq.symm
  | hostPaused h =>
    exact (hD.hostPaused_law h).hasIncrementLaws.map_path_eq
      (hD'.hostPaused_law h).hasIncrementLaws
      (hD.hostPaused_law h).aemeasurable_path (hD'.hostPaused_law h).aemeasurable_path

/-- **All random worlds of a member have the exact same law on `Draw H R`**,
with all disturbances, multi-scale clock wander, device callback jitter and
report errors active. -/
theorem Prior.map_draw_eq [DecidableEq H] [Countable H]
    (hD : Prior m f P D) (hD' : Prior m f P' D') :
    P.map D = P'.map D' := by
  have hprob := hD.prob
  have hprob' := hD'.prob
  have hm := hD.aemeasurable
  have hm' := hD'.aemeasurable
  have hmp : AEMeasurable (fun ω (p : Part H R) => (D ω).part (refOrientation H) p) P :=
    (measurable_pi_iff.mpr fun p => measurable_part (refOrientation H) p).comp_aemeasurable hm
  have hmp' : AEMeasurable (fun ω (p : Part H R) => (D' ω).part (refOrientation H) p) P' :=
    (measurable_pi_iff.mpr fun p => measurable_part (refOrientation H) p).comp_aemeasurable hm'
  have hparts : P.map (fun ω (p : Part H R) => (D ω).part (refOrientation H) p)
      = P'.map (fun ω (p : Part H R) => (D' ω).part (refOrientation H) p) := by
    rw [(hD.independent (refOrientation H)).map_fun_eq_infinitePi_map₀ hmp,
      (hD'.independent (refOrientation H)).map_fun_eq_infinitePi_map₀ hmp']
    congr 1
    funext p
    exact hD.map_part_eq hD' (refOrientation H) p
  have h1 : D = Draw.ofParts ∘ fun ω => (D ω).part (refOrientation H) :=
    funext fun ω => (Draw.ofParts_eq (D ω) (hD.split_swap ω)).symm
  have h2 : D' = Draw.ofParts ∘ fun ω => (D' ω).part (refOrientation H) :=
    funext fun ω => (Draw.ofParts_eq (D' ω) (hD'.split_swap ω)).symm
  rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable measurable_ofParts.aemeasurable hmp,
    ← AEMeasurable.map_map_of_aemeasurable measurable_ofParts.aemeasurable hmp', hparts]

/-- **Every measurable function of the draw has the same expectation across all
random worlds of member `f`.** -/
theorem Prior.lintegral_draw_eq [DecidableEq H] [Countable H]
    (hD : Prior m f P D) (hD' : Prior m f P' D') {F : Draw H R → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (D ω) ∂P = ∫⁻ ω, F (D' ω) ∂P' := by
  rw [← lintegral_map' hF.aemeasurable hD.aemeasurable,
    ← lintegral_map' hF.aemeasurable hD'.aemeasurable, hD.map_draw_eq hD']

/-- **A solution with measurable cost has the exact same expected cost in every
random world of member `f`**, equal to its expected cost on the canonical
product space. -/
theorem expectedCost_eq_canonical [DecidableEq H] [Countable H] {Msg : Type}
    {lookahead : ℕ+} {c : Weights} {τ : Solution H R Msg}
    (hτ : measurableCost m f lookahead c Msg τ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {world : Ω → World H R} (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) :
    τ.expectedCost P world lookahead c
      = τ.expectedCost (Measure.infinitePi (partLaw m f))
          (fun y => drawWorld m f hex (canonicalDraw f y) (canonicalDraw_regular f y))
          lookahead c := by
  obtain ⟨F, hF, hFeq⟩ := hτ
  have h1 : τ.expectedCost P world lookahead c = ∫⁻ ω, F (D ω) ∂P :=
    lintegral_congr_ae (hFeq Ω P D world hD hB)
  have h2 : τ.expectedCost (Measure.infinitePi (partLaw m f))
        (fun y => drawWorld m f hex (canonicalDraw f y) (canonicalDraw_regular f y)) lookahead c
      = ∫⁻ y, F (canonicalDraw f y) ∂Measure.infinitePi (partLaw m f) :=
    lintegral_congr_ae (hFeq _ (Measure.infinitePi (partLaw m f)) (canonicalDraw f)
      (fun y => drawWorld m f hex (canonicalDraw f y) (canonicalDraw_regular f y))
      (canonicalDraw_prior m f) fun y => drawWorld_builds m f hex _ (canonicalDraw_regular f y))
  rw [h1, h2]
  exact hD.lintegral_draw_eq (canonicalDraw_prior m f) hF

end PriorProps

end Unisono.Spec.StreamingWorld
