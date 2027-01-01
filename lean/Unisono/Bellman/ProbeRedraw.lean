-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeWindow
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Spec.Models.UnifiedWorldLaws

/-!
# Large jitter marks in a probe history

Cover every possible lookup in the time window, including the mark
already in force on entry. The index endpoints depend on the arrival
process, but do not read any of the marks being tested.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.Processes
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Spec.UnifiedWorldKernel

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ}
local notation "U" => UnifiedSpace H R
local notation "Θ" => HyperSpace H R

structure Redraw (H : Type) (R : ℕ) where
  cells : DynSpace H R → Cells
  cells_meas : Measurable cells
  law : dynMeasure.map cells = cellsLaw 1 (Measure.dirac 1)
  key : ℤ → DynCoord H R
  read : ∀ k, (key k).Val → ℝ
  read_meas : ∀ k, Measurable (read k)
  read_inhabited : ∀ k, Nonempty (key k).Val
  read_law : ∀ k, (dynCoordLaw (key k)).map (read k) = unitExp
  separate : ∀ k (u v : DynSpace H R), (∀ c ≠ key k, u c = v c) → cells u = cells v
  clock : HyperSpace H R → Time → ℝ
  clock_mono : ∀ q, Monotone (clock q)
  index_meas : Measurable fun q : UnifiedSpace H R × Time =>
    ⌊pausedPath (cells q.1.2) (clock q.1.1 q.2)⌋

namespace Redraw

variable (r : Redraw H R)

def index (p : U) (t : Time) : ℤ := ⌊pausedPath (r.cells p.2) (r.clock p.1 t)⌋

def mark (p : U) (t : Time) : ℝ :=
  r.read (r.index p t) (p.2 (r.key (r.index p t)))

def above (x : ℝ) : ℝ → ℝ≥0∞ := (Set.Ioi x).indicator (fun _ => 1)

def price (a b : Time) (x : ℝ) (p : U) : ℝ≥0∞ :=
  ∑ k ∈ range ((r.index p b - r.index p a).toNat + 1),
    above x (r.read (r.index p a + k) (p.2 (r.key (r.index p a + k))))

theorem price_meas {Ω : Type} [MeasurableSpace Ω] {q : Ω → U} {a b : Ω → Time}
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) (x : ℝ) :
    Measurable fun u => r.price (a u) (b u) x (q u) := by
  refine measurable_interval_sum (f := fun u m => above x (r.read m ((q u).2 (r.key m))))
    (r.index_meas.comp (hq.prodMk ha)) (r.index_meas.comp (hq.prodMk hb)) (fun m => ?_)
  exact (measurable_const.indicator measurableSet_Ioi).comp ((r.read_meas m).comp
    ((measurable_pi_apply _).comp (measurable_snd.comp hq)))

theorem one_le_price (p : U) {a b t x : ℝ} (ht : t ∈ Set.Icc a b) (hx : x < r.mark p t) :
    1 ≤ r.price a b x p := by
  have hm : Monotone (r.index p) := fun _ _ h =>
    Int.floor_mono (pausedPath_monotone _ (r.clock_mono p.1 h))
  have hlo := hm ht.1
  have hhi := hm ht.2
  have hk : (r.index p t - r.index p a).toNat ∈ range ((r.index p b - r.index p a).toNat + 1) :=
    mem_range.mpr (by omega)
  have he : r.index p a + ((r.index p t - r.index p a).toNat : ℤ) = r.index p t := by omega
  unfold price
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) hk)
  rw [he]
  exact le_of_eq (Set.indicator_of_mem (show r.mark p t ∈ Set.Ioi x from hx)
    (fun _ => (1 : ℝ≥0∞))).symm

/-- The Poisson process counts the changes. There is also one mark
already in force at the lower endpoint, even at width zero. -/
private theorem count (v : Θ) {a b : Time} (hab : a ≤ b) :
    ∫⁻ w : DynSpace H R,
        (((r.index (v,w) b - r.index (v,w) a).toNat + 1 : ℕ) : ℝ≥0∞) ∂dynMeasure =
      1 + ENNReal.ofReal (r.clock v b - r.clock v a) := by
  let g := fun (c : Cells) (t : Time) => regimeIdx (pausedPath c) 1 (r.clock v t)
  have hg : ∀ t, Measurable fun c => g c t :=
    fun _ => Int.measurable_floor.comp (measurable_pausedPath _)
  let f := fun c : Cells => ENNReal.ofReal ((g c b - g c a : ℤ) : ℝ)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp ((hg b).sub (hg a)))
  have hclk := r.clock_mono v hab
  have e : ∀ w : DynSpace H R,
      (((r.index (v,w) b - r.index (v,w) a).toNat + 1 : ℕ) : ℝ≥0∞) = 1 + f (r.cells w) := by
    intro w
    have hle : r.index (v,w) a ≤ r.index (v,w) b :=
      Int.floor_mono (pausedPath_monotone _ hclk)
    have eq : r.index (v,w) b - r.index (v,w) a =
        (((r.index (v,w) b - r.index (v,w) a).toNat : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (sub_nonneg.mpr hle)).symm
    simp only [f, g, regimeIdx, one_mul, Nat.cast_add, Nat.cast_one]
    change _ = 1 + ENNReal.ofReal ((r.index (v,w) b - r.index (v,w) a : ℤ) : ℝ)
    conv_rhs => rw [eq, Int.cast_natCast, ENNReal.ofReal_natCast]
    rw [add_comm]
  simp_rw [e]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ← lintegral_map hf r.cells_meas, r.law]
  exact congrArg (1 + ·) (by
    simpa only [one_mul] using lintegral_regimeIdx_sub_eq' (zero_le_one : (0 : ℝ) ≤ 1) hclk)

theorem price_mean {a b x m : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hc : ∫⁻ v : Θ, ENNReal.ofReal (r.clock v b - r.clock v a) ∂hyperMeasure ≤
      ENNReal.ofReal ((b-a)*m)) :
    ∫⁻ p : U, r.price a b x p ∂unifiedMeasure ≤
      ENNReal.ofReal ((1 + (b-a)*m) * Real.exp (-x)) := by
  let N := fun p : U => (r.index p b - r.index p a).toNat + 1
  have hi : ∀ t, Measurable fun p : U => r.index p t := fun _ =>
    r.index_meas.comp (measurable_id.prodMk measurable_const)
  have hn : Measurable N := (Measurable.of_discrete (f := fun v : ℤ => v.toNat+1)).comp
    ((hi b).sub (hi a))
  have ha : Measurable (above x) := measurable_const.indicator measurableSet_Ioi
  have tail : ∀ k, ∫⁻ y, above x (r.read k y) ∂dynCoordLaw (r.key k) ≤
      ENNReal.ofReal (Real.exp (-x)) := by
    intro k
    rw [← lintegral_map ha (r.read_meas k), r.read_law, above,
      lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul, unitExp_Ioi hx]
  have h := lintegral_unified_dynRegime_sum_apply_le (c := r.key) r.read r.read_meas
    r.read_inhabited (W := fun _ => 1) measurable_const (hi a) hn (by
      intro k v w w' hw
      simp only [index, N, r.separate k _ _ hw, and_self]) ha tail
  simp only [one_mul] at h
  refine h.trans ?_
  rw [mul_comm (1 + _), ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have hn' : Measurable fun p : U => (N p : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp hn
  rw [unifiedMeasure, lintegral_prod (f := fun p : U => (N p : ℝ≥0∞)) hn'.aemeasurable]
  simp_rw [show ∀ v, ∫⁻ w, (N (v,w) : ℝ≥0∞) ∂dynMeasure =
    1 + ENNReal.ofReal (r.clock v b - r.clock v a) from fun v => r.count v hab]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one (mul_nonneg (sub_nonneg.mpr hab) hm), ENNReal.ofReal_one]
  exact add_le_add_right hc _

end Redraw

/-- Integrate a switching intensity at deterministic times, with no
assumption that the switches are independent of the packet history. -/
private theorem redraw_clock {sw : Θ → Cells} {lam : Θ → ℝ} {rate : Θ → ℤ → ℝ}
    {a b m : ℝ} (hab : a ≤ b)
    (hl : ∀ v, 0 ≤ lam v) (hr : ∀ v k, 0 ≤ rate v k)
    (hmeas : Measurable fun q : Θ × Time =>
      rate q.1 (regimeIdx (pausedPath (sw q.1)) (lam q.1) q.2))
    (hmean : ∀ t, ∫⁻ v : Θ, ENNReal.ofReal
        (rate v (regimeIdx (pausedPath (sw v)) (lam v) t)) ∂hyperMeasure ≤ ENNReal.ofReal m) :
    ∫⁻ v : Θ, ENNReal.ofReal (cumIntensity (pausedPath (sw v)) (lam v) (rate v) b -
      cumIntensity (pausedPath (sw v)) (lam v) (rate v) a) ∂hyperMeasure ≤
        ENNReal.ofReal ((b-a)*m) := by
  let f := fun v : Θ => fun t : Time => rate v (regimeIdx (pausedPath (sw v)) (lam v) t)
  have e : ∀ v : Θ, ENNReal.ofReal (cumIntensity (pausedPath (sw v)) (lam v) (rate v) b -
      cumIntensity (pausedPath (sw v)) (lam v) (rate v) a) =
        ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (f v t) := by
    intro v
    rw [cumIntensity_sub (pausedPath_monotone _) (hl v) (rate v) a b,
      intervalIntegral.integral_of_le hab]
    have hi := intervalIntegrable_regimeConst (pausedPath_monotone (sw v)) (hl v) (rate v) a b
    exact ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi)
      (Eventually.of_forall fun _ => hr v _)
  simp_rw [e]
  rw [lintegral_lintegral_swap (f := fun v t => ENNReal.ofReal (f v t)) (ENNReal.measurable_ofReal.comp hmeas).aemeasurable]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal m) hmean).trans ?_
  rw [setLIntegral_const,Real.volume_Ioc, mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

variable [pop : WorldPrior ℝ]

private theorem exposure_eq (d : Unisono.Spec.Exposure ℝ) :
    exposureMean d =
      d.median * (Real.exp (d.slope ^ 2 * scoreVariance / 2) * Real.exp (d.logSd ^ 2 / 2)) := by
  rw [← Real.exp_add]
  change d.median * Real.exp ((d.logSd*d.logSd + d.slope*d.slope *
    (pop.sharedNetwork*pop.sharedNetwork + pop.privateNetwork*pop.privateNetwork)) / (1+1)) = _
  unfold scoreVariance
  congr 2
  ring

/-- Integrate the Gaussian selected by the regime. The environment
score and the index can be dependent on each other. -/
private theorem selected_rate (d : Unisono.Spec.Exposure ℝ) (hd : 0 < d.median)
    {c : ℤ → HyperCoord H R} (ev : ∀ k, (c k).Val → ℝ) (hm : ∀ k, Measurable (ev k))
    (hv : ∀ k, Nonempty (c k).Val)
    (hl : ∀ k, Measure.map (ev k) (hyperCoordLaw (c k)) = gaussianReal 0 1)
    {score : Θ → ℝ} {idx : Θ → ℤ} (hs : Measurable score) (hi : Measurable idx)
    (ho : ∀ k (u v : Θ), (∀ l ≠ c k, u l = v l) → score u = score v ∧ idx u = idx v)
    {n : ℝ} (hn : 0 ≤ n)
    (hscore : ∫⁻ v, ENNReal.ofReal (Real.exp (d.slope * score v)) ∂hyperMeasure ≤
      ENNReal.ofReal (n * Real.exp (d.slope ^ 2 * scoreVariance / 2))) :
    ∫⁻ v : Θ, ENNReal.ofReal (logNorm (Real.log d.median + d.slope * score v)
        d.logSd (ev (idx v) (v (c (idx v))))) ∂hyperMeasure ≤ ENNReal.ofReal (n * exposureMean d) := by
  let m := fun v : Θ => ev (idx v) (v (c (idx v)))
  have hm' : Measurable m := measurable_int_lookup (f := fun (v : Θ) k => ev k (v (c k)))
    (fun k => (hm k).comp (measurable_pi_apply (c k))) hi
  let s := fun v : Θ => ENNReal.ofReal (Real.exp (d.slope * score v))
  have hs' : Measurable s := (hs.const_mul _).exp.ennreal_ofReal
  have h := lintegral_unified_regimeExp_eq ev hm hv hl
    (A := fun p : U => s p.1) (M := fun p => idx p.1)
    (hs'.comp measurable_fst) (hi.comp measurable_fst) (by
      intro k u v _ he
      obtain ⟨h₁,h₂⟩ := ho k u v he
      simp only [s,h₁,h₂]) d.logSd
  have hprod : Measurable fun v => s v * ENNReal.ofReal (Real.exp (d.logSd * m v)) :=
    hs'.mul (hm'.const_mul _).exp.ennreal_ofReal
  change (∫⁻ p : U, s p.1 * ENNReal.ofReal (Real.exp (d.logSd * m p.1)) ∂unifiedMeasure) = _ at h
  rw [lintegral_unified_fst hprod, lintegral_unified_fst hs'] at h
  have e : ∀ v, ENNReal.ofReal (logNorm (Real.log d.median + d.slope * score v)
        d.logSd (ev (idx v) (v (c (idx v))))) =
      ENNReal.ofReal d.median * (s v * ENNReal.ofReal (Real.exp (d.logSd * m v))) := by
    intro v
    rw [logNorm, add_assoc, Real.exp_add,Real.exp_add,Real.exp_log hd,
      ENNReal.ofReal_mul hd.le,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [e]
  rw [lintegral_const_mul _ hprod,h]
  refine (mul_le_mul_right (mul_le_mul_left hscore _) _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hn (Real.exp_pos _).le), ← ENNReal.ofReal_mul hd.le,
    exposure_eq]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

variable [support : TimingSupport pop]

private theorem host_rate (i : H) (k : HostDraw) {a b : Time} (hab : a ≤ b) :
    let f := fun v : Θ => fun m : ℤ => logNorm
      (Real.log pop.hostRedraw.median + pop.hostRedraw.slope * xiNet (extractHyper v) i)
      pop.hostRedraw.logSd (v (.hostRegimeParam i k m))
    let clock := fun v => cumIntensity (pausedPath (v (.swHostCells i)))
      (hostSwRate (extractHyper v) i) (f v)
    ∫⁻ v : Θ, ENNReal.ofReal (clock v b - clock v a) ∂hyperMeasure ≤
      ENNReal.ofReal ((b-a) * exposureMean pop.hostRedraw) := by
  intro f clock
  refine redraw_clock (sw := fun v => v (.swHostCells i))
    (lam := fun v => hostSwRate (extractHyper v) i) (rate := f) hab
    (fun _ => (logNorm_pos ..).le) (fun _ _ => (logNorm_pos ..).le) ?_ ?_
  · refine measurable_int_lookup (f := fun q : Θ × Time => f q.1) (fun m => ?_)
      (hostIndex_meas i measurable_fst measurable_snd)
    have hn := net_meas (R := R) i
    exact ((measurable_const.add ((hn.comp measurable_fst).const_mul _)).add
      (((measurable_pi_apply (.hostRegimeParam i k m : HyperCoord H R)).comp measurable_fst).const_mul _)).exp
  intro t
  have hd := support.positive pop.hostRedraw.median (by simp [WorldPrior.positiveInputs])
  have h := selected_rate pop.hostRedraw hd
    (c := fun m => .hostRegimeParam i k m) (fun _ => id) (fun _ => measurable_id)
    (fun _ => inferInstanceAs (Nonempty ℝ)) (fun _ => Measure.map_id)
    (net_meas (R := R) i) (hostIndex_meas i measurable_id (measurable_const (a := t)))
    (by
      intro m u v he
      simp only [xiNet,hostRegime,hostSwRate,extractHyper,extractHyperCoord,id_eq,
        he .xiGlobalNet (by simp), he (.xiHostNet i) (by simp),
        he (.swHostCells i) (by simp), he (.swHostRateG i) (by simp), and_self])
    zero_le_one (by rw [one_mul, lintegral_exp_network])
  rw [one_mul] at h
  exact h

private theorem link_rate (i j : H) {a b : Time} (hab : a ≤ b) :
    let f := fun v : Θ => fun m : ℤ => logNorm
      (Real.log pop.linkRedraw.median + pop.linkRedraw.slope * xiPairNet (extractHyper v) i j)
      pop.linkRedraw.logSd (v (.linkRegimeParam i j .jitterRate m))
    let clock := fun v => cumIntensity (pausedPath (v (.swLinkCells i j)))
      (linkSwRate (extractHyper v) i j) (f v)
    ∫⁻ v : Θ, ENNReal.ofReal (clock v b - clock v a) ∂hyperMeasure ≤
      ENNReal.ofReal ((b-a) * (2 * exposureMean pop.linkRedraw)) := by
  intro f clock
  refine redraw_clock (sw := fun v => v (.swLinkCells i j))
    (lam := fun v => linkSwRate (extractHyper v) i j) (rate := f) hab
    (fun _ => (logNorm_pos ..).le) (fun _ _ => (logNorm_pos ..).le) ?_ ?_
  · refine measurable_int_lookup (f := fun q : Θ × Time => f q.1) (fun m => ?_)
      (linkIndex_meas i j measurable_fst measurable_snd)
    have hn := (net_meas (R := R) i).max (net_meas j)
    exact ((measurable_const.add ((hn.comp measurable_fst).const_mul _)).add
      (((measurable_pi_apply (.linkRegimeParam i j .jitterRate m : HyperCoord H R)).comp measurable_fst).const_mul _)).exp
  intro t
  have hd := support.positive pop.linkRedraw.median (by simp [WorldPrior.positiveInputs])
  have h := selected_rate pop.linkRedraw hd
    (c := fun m => .linkRegimeParam i j .jitterRate m) (fun _ => id) (fun _ => measurable_id)
    (fun _ => inferInstanceAs (Nonempty ℝ)) (fun _ => Measure.map_id)
    ((net_meas (R := R) i).max (net_meas j)) (linkIndex_meas i j measurable_id (measurable_const (a := t)))
    (by
      intro m u v he
      simp only [xiNet,linkRegime,linkSwRate,extractHyper,extractHyperCoord,id_eq,
        he .xiGlobalNet (by simp), he (.xiHostNet i) (by simp),
        he (.swLinkCells i j) (by simp), he (.xiHostNet j) (by simp), he (.swLinkRateG i j) (by simp), and_self])
    zero_le_two (lintegral_exp_network_max_le i j _)
  exact h

namespace Redraw

def tx (i : H) : Redraw H R where
  cells := fun w => w (.txJitCount i)
  cells_meas := measurable_pi_apply (.txJitCount i : DynCoord H R)
  law := (hasLaw_dynCoord_fp (.txJitCount i : DynCoord H R)).map_eq
  key := fun m => .txJitExp i m
  read := fun _ => id
  read_meas := fun _ => measurable_id
  read_inhabited := fun _ => inferInstanceAs (Nonempty ℝ)
  read_law := fun _ => Measure.map_id
  separate := fun _ _ _ he => he (.txJitCount i) (by simp)
  clock := fun v => cumIntensity (pausedPath (v (.swHostCells i)))
    (hostSwRate (extractHyper v) i) (txJitRate (extractHyper v) i)
  clock_mono := fun _ _ _ h => cumIntensity_mono (pausedPath_monotone _)
    (logNorm_pos ..).le (fun _ => (logNorm_pos ..).le) h
  index_meas := measurable_txJitIndex i measurable_fst measurable_snd

def rx (i : H) : Redraw H R where
  cells := fun w => w (.rxJitCount i)
  cells_meas := measurable_pi_apply (.rxJitCount i : DynCoord H R)
  law := (hasLaw_dynCoord_fp (.rxJitCount i : DynCoord H R)).map_eq
  key := fun m => .rxJitExp i m
  read := fun _ => id
  read_meas := fun _ => measurable_id
  read_inhabited := fun _ => inferInstanceAs (Nonempty ℝ)
  read_law := fun _ => Measure.map_id
  separate := fun _ _ _ he => he (.rxJitCount i) (by simp)
  clock := fun v => cumIntensity (pausedPath (v (.swHostCells i)))
    (hostSwRate (extractHyper v) i) (rxJitRate (extractHyper v) i)
  clock_mono := fun _ _ _ h => cumIntensity_mono (pausedPath_monotone _)
    (logNorm_pos ..).le (fun _ => (logNorm_pos ..).le) h
  index_meas := measurable_rxJitIndex i measurable_fst measurable_snd

def own (i j : H) : Redraw H R where
  cells := fun w => w (.ownJitCount i j)
  cells_meas := measurable_pi_apply (.ownJitCount i j : DynCoord H R)
  law := (hasLaw_dynCoord_fp (.ownJitCount i j : DynCoord H R)).map_eq
  key := fun m => .ownJitExp i j m
  read := fun _ => id
  read_meas := fun _ => measurable_id
  read_inhabited := fun _ => inferInstanceAs (Nonempty ℝ)
  read_law := fun _ => Measure.map_id
  separate := fun _ _ _ he => he (.ownJitCount i j) (by simp)
  clock := fun v => cumIntensity (pausedPath (v (.swLinkCells i j)))
    (linkSwRate (extractHyper v) i j) (ownJitRate (extractHyper v) i j)
  clock_mono := fun _ _ _ h => cumIntensity_mono (pausedPath_monotone _)
    (logNorm_pos ..).le (fun _ => (logNorm_pos ..).le) h
  index_meas := measurable_ownJitIndex i j measurable_fst measurable_snd

def priceLeg (i j : H) (a b x : ℝ) (p : U) : ℝ≥0∞ :=
  (tx i).price a b x p + (rx j).price a b x p + (own i j).price a b x p

omit support in
theorem leg_meas (i j : H) {Ω : Type} [MeasurableSpace Ω] {q : Ω → U} {a b : Ω → Time}
    (hq : Measurable q) (ha : Measurable a) (hb : Measurable b) (x : ℝ) :
    Measurable fun u => priceLeg i j (a u) (b u) x (q u) :=
  (((tx i).price_meas hq ha hb x).add ((rx j).price_meas hq ha hb x)).add
    ((own i j).price_meas hq ha hb x)

omit support in
theorem quiet (i j : H) (a b x : ℝ) (p : U) (h : priceLeg i j a b x p < 1) :
    quietMarks i j a b x p := by
  intro t ht
  have h' := (le_add_of_nonneg_right zero_le).trans_lt h
  exact ⟨le_of_not_gt fun e =>
    ((le_add_of_nonneg_right zero_le).trans_lt h').not_ge ((tx i).one_le_price p ht e),
    le_of_not_gt fun e =>
    ((le_add_of_nonneg_left zero_le).trans_lt h').not_ge ((rx j).one_le_price p ht e),
    le_of_not_gt fun e =>
    ((le_add_of_nonneg_left zero_le).trans_lt h).not_ge ((own i j).one_le_price p ht e)⟩

private theorem host_nn : 0 ≤ exposureMean pop.hostRedraw := by
  rw [exposure_eq]
  exact mul_nonneg (support.positive _ (by simp [WorldPrior.positiveInputs])).le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem link_nn : 0 ≤ 2 * exposureMean pop.linkRedraw := by
  rw [exposure_eq]
  exact mul_nonneg zero_le_two (mul_nonneg (support.positive _
      (by simp [WorldPrior.positiveInputs])).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

def legCount (w : ℝ) :=
  (1 + w * exposureMean pop.hostRedraw) + (1 + w * exposureMean pop.hostRedraw) +
    (1 + w * (2 * exposureMean pop.linkRedraw))

private theorem legCount_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ legCount w :=
  let h := add_nonneg zero_le_one (mul_nonneg hw host_nn)
  add_nonneg (add_nonneg h h) (add_nonneg zero_le_one (mul_nonneg hw link_nn))

private theorem leg_mean (i j : H) {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) :
    ∫⁻ p : U, priceLeg i j a b x p ∂unifiedMeasure ≤ ENNReal.ofReal (legCount (b-a) * Real.exp (-x)) := by
  have ht := (tx (R := R) i).price_mean hab hx host_nn (host_rate i .txRate hab)
  have hr := (rx (R := R) j).price_mean hab hx host_nn (host_rate j .rxRate hab)
  have hl := (own (R := R) i j).price_mean hab hx link_nn (link_rate i j hab)
  have h := mul_nonneg (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hab) host_nn))
    (Real.exp_pos (-x)).le
  have h' := mul_nonneg (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hab) link_nn))
    (Real.exp_pos (-x)).le
  unfold priceLeg legCount
  have ho : Measurable ((own (R := R) i j).price a b x) :=
    (own i j).price_meas measurable_id measurable_const measurable_const x
  have htx : Measurable ((tx (R := R) i).price a b x) :=
    (tx i).price_meas measurable_id measurable_const measurable_const x
  rw [lintegral_add_right _ ho, lintegral_add_left htx,
    add_mul, add_mul, ENNReal.ofReal_add (add_nonneg h h) h', ENNReal.ofReal_add h h]
  exact add_le_add (add_le_add ht hr) hl

omit support in
theorem mark_risk_eq (B w x : ℝ) (pairs : ℕ) :
    (delayWindow Real.pi B w pairs).markRisk x = legCount w * Real.exp (-x) + legCount w * Real.exp (-x) := by
  unfold DelayWindow.markRisk delayWindow
  simp only [show (sAdd s1 s1 : ℝ) = 2 from one_add_one_eq_two]
  change 2 * legCount w * Real.exp (-x) = _
  ring

theorem mark_risk_nn (B x : ℝ) (pairs : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ (delayWindow Real.pi B w pairs).markRisk x := by
  rw [mark_risk_eq]
  have h := mul_nonneg (legCount_nonneg hw) (Real.exp_pos (-x)).le
  exact add_nonneg h h

/-- Six initial marks and all redraws up to and including the right
endpoint. Neither independence across paths nor a fixed lookup is used. -/
theorem mark_mean (i j : H) {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x) (B : ℝ) (pairs : ℕ) :
    ∫⁻ p : U, priceLeg i j a b x p + priceLeg j i a b x p ∂unifiedMeasure ≤
      ENNReal.ofReal ((delayWindow Real.pi B (b-a) pairs).markRisk x) := by
  have h := mul_nonneg (legCount_nonneg (sub_nonneg.mpr hab)) (Real.exp_pos (-x)).le
  have h₁ : Measurable (priceLeg (R := R) i j a b x) :=
    leg_meas i j measurable_id measurable_const measurable_const x
  rw [lintegral_add_left h₁,
    mark_risk_eq, ENNReal.ofReal_add h h]
  exact add_le_add (leg_mean i j hab hx) (leg_mean j i hab hx)

end Redraw

end Unisono.Solutions.Tight.Bellman.ProbeGrid
