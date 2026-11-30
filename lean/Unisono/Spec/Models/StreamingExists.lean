/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingBuild
public import Unisono.Spec.Models.StationaryGaussian

/-!
# Every member of the streaming model has a random world

`exists_holds`: for every `m : Told H R` and every member `f : Member m`
with countably many hosts, there exist a probability space and a random world
on it belonging to `f` (`Holds m f P world`) with all disturbances, smooth
multi-scale clock wander, device callback jitter, and report errors active
simultaneously.

Because `m.clockTolerance` bounds every oscillator's log-rate
deterministically, every canonical draw is regular (`canonicalDraw_regular`),
so no null-set patching is needed.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Cells cellsLaw pausedPath tamePath Orientation pairOf)

variable {H : Type} {R : ℕ}

/-! ## The canonical product probability space -/

/-- The coordinate type of each of the fourteen independent parts of a draw. -/
def Part.Coordinate : Part H R → Type
  | .split _ => ℝ
  | .offset _ => ℝ
  | .logRate _ => ℝ
  | .wander _ _ => ℝ≥0 → ℝ
  | .deviceLogRate _ => ℝ
  | .deviceWander _ _ => ℝ≥0 → ℝ
  | .reportError _ => ℝ≥0 → ℝ
  | .deviceJitter _ => ℕ → ℝ
  | .jitterCount _ _ => Cells
  | .jitterLevel _ _ => ℤ → ℝ
  | .linkPaused _ _ => Cells
  | .outage _ _ => Cells
  | .dropped _ _ _ => Bool
  | .hostPaused _ => Cells

instance (p : Part H R) : MeasurableSpace p.Coordinate := by
  cases p
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℝ≥0 → ℝ))
  · exact inferInstanceAs (MeasurableSpace (ℕ → ℝ))
  · exact inferInstanceAs (MeasurableSpace Cells)
  · exact inferInstanceAs (MeasurableSpace (ℤ → ℝ))
  · exact inferInstanceAs (MeasurableSpace Cells)
  · exact inferInstanceAs (MeasurableSpace Cells)
  · exact inferInstanceAs (MeasurableSpace Bool)
  · exact inferInstanceAs (MeasurableSpace Cells)

/-- The law of each coordinate on the canonical product space. -/
def partLaw (m : Told H R) (f : Member m) : (p : Part H R) → Measure p.Coordinate
  | .split _ => (betaMeasure m.shape m.shape : Measure ℝ)
  | .offset _ =>
    (ProbabilityTheory.cond volume (Set.Icc (-f.offsetRange) f.offsetRange) : Measure ℝ)
  | .logRate _ => rateLaw f.rateSpread
  | .wander h k => stationaryLaw 1 (f.wanderTime h k)
  | .deviceLogRate _ => rateLaw f.rateSpread
  | .deviceWander x k => stationaryLaw 1 (f.deviceWanderTime x k)
  | .reportError x => stationaryLaw (f.reportSize x) (f.reportTime x)
  | .deviceJitter x => Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x
  | .jitterCount i j => cellsLaw (Real.toNNReal (f.jitterRate i j)) (Measure.dirac 1)
  | .jitterLevel i j => Measure.infinitePi fun _ : ℤ => f.jitterLaw i j
  | .linkPaused i j => cellsLaw (Real.toNNReal (f.linkPauseRate i j)) (f.linkPauseLength i j)
  | .outage i j => cellsLaw (Real.toNNReal (f.outageRate i j)) (f.outageLength i j)
  | .dropped i j _ => dropLaw (f.lossProbability i j)
  | .hostPaused h => cellsLaw (Real.toNNReal (f.hostPauseRate h)) (f.hostPauseLength h)

instance (m : Told H R) (f : Member m) (p : Part H R) :
    IsProbabilityMeasure (partLaw m f p) := by
  cases p with
  | split z => exact isProbabilityMeasureBeta m.shape_pos m.shape_pos
  | offset h =>
    have hpos : 0 < f.offsetRange - -f.offsetRange := by linarith [f.offsetRange_pos]
    have hprob : IsProbabilityMeasure
        (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-f.offsetRange) f.offsetRange)) :=
      cond_isProbabilityMeasure_of_finite
        (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    exact hprob
  | logRate h => exact isProbabilityMeasure_rateLaw f.rateSpread
  | wander h k => exact inferInstanceAs (IsProbabilityMeasure (stationaryLaw _ _))
  | deviceLogRate x => exact isProbabilityMeasure_rateLaw f.rateSpread
  | deviceWander x k => exact inferInstanceAs (IsProbabilityMeasure (stationaryLaw _ _))
  | reportError x => exact inferInstanceAs (IsProbabilityMeasure (stationaryLaw _ _))
  | deviceJitter x =>
    exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x))
  | jitterCount i j =>
    exact inferInstanceAs (IsProbabilityMeasure (cellsLaw _ (Measure.dirac (1 : ℝ))))
  | jitterLevel i j =>
    exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ => f.jitterLaw i j))
  | linkPaused i j =>
    have := f.linkPauseLength_prob i j
    exact inferInstanceAs (IsProbabilityMeasure (cellsLaw _ (f.linkPauseLength i j)))
  | outage i j =>
    have := f.outageLength_prob i j
    exact inferInstanceAs (IsProbabilityMeasure (cellsLaw _ (f.outageLength i j)))
  | dropped i j q =>
    exact dropLaw_prob (f.lossProbability_nonneg i j) (f.lossProbability_lt_one i j).le
  | hostPaused h =>
    have := f.hostPauseLength_prob h
    exact inferInstanceAs (IsProbabilityMeasure (cellsLaw _ (f.hostPauseLength h)))

section Canonical

variable [DecidableEq H]

/-- Clamp a real number into `[-s, s]`. -/
def clampSym (s x : ℝ) : ℝ := max (-s) (min s x)

theorem clampSym_mem {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : clampSym s x ∈ Set.Icc (-s) s :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampSym_eq_of_mem {s x : ℝ} (hx : x ∈ Set.Icc (-s) s) : clampSym s x = x := by
  unfold clampSym
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem measurable_clampSym (s : ℝ) : Measurable (clampSym s) :=
  measurable_const.max (measurable_const.min measurable_id)

def splitCoordinates (y : ∀ p : Part H R, p.Coordinate) : GenerativeWorld.Component H R → ℝ
  | .split z => y (.split z)
  | _ => 0

/-- **The canonical draw of an outcome.** -/
def canonicalDraw {m : Told H R} (f : Member m) (y : ∀ p : Part H R, p.Coordinate) : Draw H R where
  split := (GenerativeWorld.canonicalDraw (splitCoordinates y)).split
  offset := fun h => y (.offset h)
  logRate := fun h => clampSym f.rateSpread (y (.logRate h))
  wander := fun h k => stationaryPath 1 (f.wanderTime h k) (y (.wander h k))
  deviceLogRate := fun x => clampSym f.rateSpread (y (.deviceLogRate x))
  deviceWander := fun x k => stationaryPath 1 (f.deviceWanderTime x k) (y (.deviceWander x k))
  reportError := fun x => stationaryPath (f.reportSize x) (f.reportTime x) (y (.reportError x))
  deviceJitter := fun x b => max (y (.deviceJitter x) b) 0
  jitterCount := fun i j => pausedPath (y (.jitterCount i j))
  jitterLevel := fun i j n => max (y (.jitterLevel i j) n) 0
  linkPaused := fun i j => tamePath (y (.linkPaused i j))
  outage := fun i j => tamePath (y (.outage i j))
  dropped := fun i j q => y (.dropped i j q)
  hostPaused := fun h => tamePath (y (.hostPaused h))

def partMap {m : Told H R} (f : Member m) (o : Orientation H) : (p : Part H R) → p.Coordinate → p.Val
  | .split z => GenerativeWorld.canonicalMap (R := R) o (.split z)
  | .offset _ => fun u => u
  | .logRate _ => clampSym f.rateSpread
  | .wander h k => stationaryPath 1 (f.wanderTime h k)
  | .deviceLogRate _ => clampSym f.rateSpread
  | .deviceWander x k => stationaryPath 1 (f.deviceWanderTime x k)
  | .reportError x => stationaryPath (f.reportSize x) (f.reportTime x)
  | .deviceJitter _ => fun u b => max (u b) 0
  | .jitterCount _ _ => pausedPath
  | .jitterLevel _ _ => fun u n => max (u n) 0
  | .linkPaused _ _ => tamePath
  | .outage _ _ => tamePath
  | .dropped _ _ _ => fun b => b
  | .hostPaused _ => tamePath

theorem measurable_partMap {m : Told H R} (f : Member m) (o : Orientation H) (p : Part H R) :
    Measurable (partMap f o p) := by
  cases p with
  | split z => exact GenerativeWorld.measurable_canonicalMap o (.split z)
  | offset h => exact measurable_id
  | logRate h => exact measurable_clampSym _
  | wander h k => exact measurable_stationaryPath _ _
  | deviceLogRate x => exact measurable_clampSym _
  | deviceWander x k => exact measurable_stationaryPath _ _
  | reportError x => exact measurable_stationaryPath _ _
  | deviceJitter x =>
    exact measurable_pi_iff.mpr fun b => (measurable_pi_apply b).max measurable_const
  | jitterCount i j => exact measurable_pi_iff.mpr fun t => GenerativeWorld.measurable_pausedPath t
  | jitterLevel i j =>
    exact measurable_pi_iff.mpr fun n => (measurable_pi_apply n).max measurable_const
  | linkPaused i j => exact GenerativeWorld.measurable_tamePath
  | outage i j => exact GenerativeWorld.measurable_tamePath
  | dropped i j q => exact measurable_id
  | hostPaused h => exact GenerativeWorld.measurable_tamePath

theorem canonicalDraw_part {m : Told H R} (f : Member m) (o : Orientation H) (p : Part H R)
    (y : ∀ p : Part H R, p.Coordinate) :
    (canonicalDraw f y).part o p = partMap f o p (y p) := by
  cases p with
  | split z => exact GenerativeWorld.canonicalDraw_component o (.split z) (splitCoordinates y)
  | offset h => rfl
  | logRate h => rfl
  | wander h k => rfl
  | deviceLogRate x => rfl
  | deviceWander x k => rfl
  | reportError x => rfl
  | deviceJitter x => rfl
  | jitterCount i j => rfl
  | jitterLevel i j => rfl
  | linkPaused i j => rfl
  | outage i j => rfl
  | dropped i j q => rfl
  | hostPaused h => rfl

/-- **Every canonical draw is deterministically regular.** -/
theorem canonicalDraw_regular {m : Told H R} (f : Member m) (y : ∀ p : Part H R, p.Coordinate) :
    (canonicalDraw f y).Regular f where
  split_mem := GenerativeWorld.canonicalDraw_split_mem (splitCoordinates y)
  logRate_mem := fun _ => clampSym_mem f.rateSpread_nonneg _
  wander_continuous := fun _ _ => continuous_stationaryPath _ _ _
  deviceLogRate_mem := fun _ => clampSym_mem f.rateSpread_nonneg _
  deviceWander_continuous := fun _ _ => continuous_stationaryPath _ _ _
  deviceJitter_nonneg := fun _ _ => le_max_right _ _
  jitter_nonneg := fun _ _ _ => le_max_right _ _
  linkPaused_monotone := fun _ _ => GenerativeWorld.tamePath_monotone _
  linkPaused_tame := fun _ _ => GenerativeWorld.tamePath_tame _
  hostPaused_monotone := fun _ => GenerativeWorld.tamePath_monotone _
  hostPaused_tame := fun _ => GenerativeWorld.tamePath_tame _

end Canonical

/-! ## Episodes and the canonical prior -/

section Prior

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Cells} {r : ℝ}
  {F : Measure ℝ} [IsProbabilityMeasure F]

theorem isEpisodePath_tamePath (hr : 0 ≤ r) (hF : F (Set.Iic 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) F) (hload : r * ∫ x, x ∂F < 1)
    (hZ : MeasurePreserving Z P (cellsLaw (Real.toNNReal r) F)) :
    IsEpisodePath r F (fun t ω => tamePath (Z ω) t) P where
  zero := fun _ => GenerativeWorld.tamePath_zero _
  monotone := fun _ => GenerativeWorld.tamePath_monotone _
  rightContinuous := fun _ t => GenerativeWorld.tamePath_rightContinuous _ t
  increments := GenerativeWorld.hasIndepIncrements_tamePath hr hF hmean hload hZ
  law := fun _ _ hst => GenerativeWorld.hasLaw_tamePath_sub hr hF hmean hload hZ hst

theorem isEpisodePath_pausedPath (hr : 0 ≤ r) (hF : F (Set.Iic 0) = 0)
    (hZ : MeasurePreserving Z P (cellsLaw (Real.toNNReal r) F)) :
    IsEpisodePath r F (fun t ω => pausedPath (Z ω) t) P where
  zero := fun _ => GenerativeWorld.pausedPath_zero _
  monotone := fun _ => GenerativeWorld.pausedPath_monotone _
  rightContinuous := fun _ t => GenerativeWorld.pausedPath_rightContinuous _ t
  increments := fun n t ht =>
    GenerativeWorld.iIndepFun_of_measurePreserving hZ
      (fun i => (GenerativeWorld.measurable_pausedPath _).sub
        (GenerativeWorld.measurable_pausedPath _))
      (GenerativeWorld.hasIndepIncrements_pausedPath (Real.toNNReal r) F hF n t ht)
  law := fun s t hst => by
    have h := GenerativeWorld.hasLaw_pausedPath_sub (Real.toNNReal r) F hF hst
    rw [Real.coe_toNNReal r hr] at h
    exact h.fun_comp hZ.hasLaw

variable [DecidableEq H]

/-- **The canonical draw has the law of the member.** -/
theorem canonicalDraw_prior (m : Told H R) (f : Member m) :
    Prior m f (Measure.infinitePi (partLaw m f)) (canonicalDraw (H := H) (R := R) f) where
  prob := inferInstance
  split_swap := fun y => GenerativeWorld.canonicalDraw_split_swap (splitCoordinates y)
  split_mem := fun y => GenerativeWorld.canonicalDraw_split_mem (splitCoordinates y)
  split_law := fun i j hij =>
    GenerativeWorld.hasLaw_canonicalDraw_split m.shape hij
      (Y := fun y : ∀ p : Part H R, p.Coordinate => splitCoordinates y)
      (measurePreserving_eval_infinitePi (partLaw m f) (.split (pairOf i j hij))).hasLaw
  offset_law := fun h => (measurePreserving_eval_infinitePi (partLaw m f) (.offset h)).hasLaw
  logRate_law := fun h => by
    have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.logRate h)
    refine hmp.hasLaw.congr ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_mem_rateLaw f.rateSpread_nonneg)] with y hy
    exact clampSym_eq_of_mem hy
  logRate_mem := fun _ _ => clampSym_mem f.rateSpread_nonneg _
  wander_gaussian := fun h k =>
    isGaussianProcess_stationaryPath_comp _ (f.wanderTime_pos h k)
      (measurePreserving_eval_infinitePi (partLaw m f) (.wander h k)).hasLaw
  wander_mean := fun h k t =>
    integral_stationaryPath_comp _ (f.wanderTime_pos h k)
      (measurePreserving_eval_infinitePi (partLaw m f) (.wander h k)).hasLaw t
  wander_covariance := fun h k s t => by
    have hc := covariance_stationaryPath_comp 1 (f.wanderTime_pos h k)
      (measurePreserving_eval_infinitePi (partLaw m f) (.wander h k)).hasLaw s t
    rw [one_pow, one_mul] at hc
    exact hc
  wander_continuous := fun _ _ _ => continuous_stationaryPath _ _ _
  deviceLogRate_law := fun x => by
    have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.deviceLogRate x)
    refine hmp.hasLaw.congr ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_mem_rateLaw f.rateSpread_nonneg)] with y hy
    exact clampSym_eq_of_mem hy
  deviceLogRate_mem := fun _ _ => clampSym_mem f.rateSpread_nonneg _
  deviceWander_gaussian := fun x k =>
    isGaussianProcess_stationaryPath_comp _ (f.deviceWanderTime_pos x k)
      (measurePreserving_eval_infinitePi (partLaw m f) (.deviceWander x k)).hasLaw
  deviceWander_mean := fun x k t =>
    integral_stationaryPath_comp _ (f.deviceWanderTime_pos x k)
      (measurePreserving_eval_infinitePi (partLaw m f) (.deviceWander x k)).hasLaw t
  deviceWander_covariance := fun x k s t => by
    have hc := covariance_stationaryPath_comp 1 (f.deviceWanderTime_pos x k)
      (measurePreserving_eval_infinitePi (partLaw m f) (.deviceWander x k)).hasLaw s t
    rw [one_pow, one_mul] at hc
    exact hc
  deviceWander_continuous := fun _ _ _ => continuous_stationaryPath _ _ _
  reportError_gaussian := fun x =>
    isGaussianProcess_stationaryPath_comp _ (f.reportTime_pos x)
      (measurePreserving_eval_infinitePi (partLaw m f) (.reportError x)).hasLaw
  reportError_mean := fun x t =>
    integral_stationaryPath_comp _ (f.reportTime_pos x)
      (measurePreserving_eval_infinitePi (partLaw m f) (.reportError x)).hasLaw t
  reportError_covariance := fun x s t =>
    covariance_stationaryPath_comp _ (f.reportTime_pos x)
      (measurePreserving_eval_infinitePi (partLaw m f) (.reportError x)).hasLaw s t
  reportError_continuous := fun _ _ => continuous_stationaryPath _ _ _
  deviceJitter_law := fun x => by
    have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.deviceJitter x)
    refine hmp.hasLaw.congr ?_
    have hnn : ∀ᵐ y ∂Measure.infinitePi (partLaw m f), ∀ b : ℕ,
        0 ≤ (y (.deviceJitter x) : ℕ → ℝ) b := by
      rw [ae_all_iff]
      intro b
      have hb : ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw x), 0 ≤ u b := by
        have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw x) b
        have h1 : ∀ᵐ v ∂f.deviceJitterLaw x, 0 ≤ v := by
          rw [ae_iff]
          have : {v : ℝ | ¬ 0 ≤ v} = Set.Iio 0 := by ext v; simp
          rw [this]
          exact f.deviceJitterLaw_nonneg x
        exact h0.quasiMeasurePreserving.ae h1
      exact hmp.quasiMeasurePreserving.ae hb
    filter_upwards [hnn] with y hy
    funext b
    exact max_eq_left (hy b)
  deviceJitter_nonneg := fun _ _ _ => le_max_right _ _
  jitterCount_law := fun i j =>
    isEpisodePath_pausedPath (f.jitterRate_pos i j).le (by simp)
      (measurePreserving_eval_infinitePi (partLaw m f) (.jitterCount i j))
  jitterLevel_law := fun i j => by
    have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.jitterLevel i j)
    refine hmp.hasLaw.congr ?_
    have hnn : ∀ᵐ y ∂Measure.infinitePi (partLaw m f), ∀ n : ℤ,
        0 ≤ (y (.jitterLevel i j) : ℤ → ℝ) n := by
      rw [ae_all_iff]
      intro n
      have hn : ∀ᵐ u ∂(Measure.infinitePi fun _ : ℤ => f.jitterLaw i j), 0 ≤ u n := by
        have h0 := measurePreserving_eval_infinitePi (fun _ : ℤ => f.jitterLaw i j) n
        have h1 : ∀ᵐ v ∂f.jitterLaw i j, 0 ≤ v := by
          rw [ae_iff]
          have : {v : ℝ | ¬ 0 ≤ v} = Set.Iio 0 := by ext v; simp
          rw [this]
          exact f.jitterLaw_nonneg i j
        exact h0.quasiMeasurePreserving.ae h1
      exact hmp.quasiMeasurePreserving.ae hn
    filter_upwards [hnn] with y hy
    funext n
    exact max_eq_left (hy n)
  jitterLevel_nonneg := fun _ _ _ _ => le_max_right _ _
  linkPaused_law := fun i j =>
    have := f.linkPauseLength_prob i j
    isEpisodePath_tamePath (f.linkPauseRate_nonneg i j) (f.linkPauseLength_pos i j)
      (f.linkPauseLength_mean i j) (f.linkLoad_lt_one i j)
      (measurePreserving_eval_infinitePi (partLaw m f) (.linkPaused i j))
  outage_law := fun i j =>
    have := f.outageLength_prob i j
    isEpisodePath_tamePath (f.outageRate_nonneg i j) (f.outageLength_pos i j)
      (f.outageLength_mean i j) (f.outageLoad_lt_one i j)
      (measurePreserving_eval_infinitePi (partLaw m f) (.outage i j))
  dropped_law := fun i j q =>
    (measurePreserving_eval_infinitePi (partLaw m f) (.dropped i j q)).hasLaw
  hostPaused_law := fun h =>
    have := f.hostPauseLength_prob h
    isEpisodePath_tamePath (f.hostPauseRate_nonneg h) (f.hostPauseLength_pos h)
      (f.hostPauseLength_mean h) (f.hostLoad_lt_one h)
      (measurePreserving_eval_infinitePi (partLaw m f) (.hostPaused h))
  independent := fun o => by
    have h : (fun p (y : ∀ p : Part H R, p.Coordinate) => (canonicalDraw f y).part o p)
        = fun p (y : ∀ p : Part H R, p.Coordinate) => partMap f o p (y p) := by
      funext p y
      exact canonicalDraw_part f o p y
    rw [h]
    exact iIndepFun_infinitePi fun p => measurable_partMap f o p

/-- **Every member of the streaming model has a random world.** -/
theorem exists_holds (m : Told H R) (f : Member m)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World H R),
      Holds m f P world :=
  ⟨_, inferInstance, Measure.infinitePi (partLaw m f),
    fun y => drawWorld m f hex (canonicalDraw f y) (canonicalDraw_regular f y),
    canonicalDraw f, canonicalDraw_prior m f,
    fun y => drawWorld_builds m f hex _ (canonicalDraw_regular f y)⟩

end Prior

end Unisono.Spec.StreamingWorld
