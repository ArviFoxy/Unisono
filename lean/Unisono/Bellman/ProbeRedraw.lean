-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeWindow
import Unisono.Solutions.Adaptive.UnifiedMeasurable
import Unisono.Spec.Models.UnifiedWorldLaws

/-!
# Large jitter marks in a probe history

Cover every possible lookup in the time window, including the mark
already in force on entry. The index endpoints depend on the arrival
process, but do not read any of the marks being tested. Both the
initial mark and each redraw count only on routes inside the RTT gate.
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
open Transit (gate gate_ms Bound)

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

theorem price_mean {a b x m g : ℝ} {S : Set Θ} (hS : MeasurableSet S)
    (hab : a ≤ b) (hx : 0 ≤ x) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (hprob : hyperMeasure S ≤ ENNReal.ofReal g)
    (hc : ∫⁻ v in S, ENNReal.ofReal (r.clock v b - r.clock v a) ∂hyperMeasure ≤
      ENNReal.ofReal ((b-a)*m)) :
    ∫⁻ p in (Prod.fst ⁻¹' S : Set U), r.price a b x p ∂unifiedMeasure ≤
      ENNReal.ofReal ((g + (b-a)*m) * Real.exp (-x)) := by
  let W := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hW : Measurable W := measurable_const.indicator hS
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
    r.read_inhabited (W := fun p => W p.1) (hW.comp measurable_fst) (hi a) hn (by
      intro k v w w' hw
      simp only [index, N, r.separate k _ _ hw, and_self]) ha tail
  rw [← lintegral_indicator (hS.preimage measurable_fst)]
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (h.trans ?_)
  · change (Prod.fst ⁻¹' S).indicator (r.price a b x) p = W p.1 * r.price a b x p
    by_cases hp : p.1 ∈ S <;> simp [W, Set.indicator, hp]
  rw [mul_comm (g + _), ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul_right ?_ _
  have hn' : Measurable fun p : U => (N p : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp hn
  rw [unifiedMeasure, lintegral_prod (f := fun p : U => W p.1 * (N p : ℝ≥0∞))
    ((hW.comp measurable_fst).mul hn').aemeasurable]
  have he (v : Θ) : (∫⁻ w, W v * (N (v,w) : ℝ≥0∞) ∂dynMeasure) =
      S.indicator (fun u => 1 + ENNReal.ofReal (r.clock u b - r.clock u a)) v := by
    by_cases hv : v ∈ S
    · simp only [W,Set.indicator_of_mem hv,one_mul]
      exact r.count v hab
    simp [W,hv]
  simp_rw [he]
  rw [lintegral_indicator hS, lintegral_add_left measurable_const, setLIntegral_const, one_mul,
    ENNReal.ofReal_add hg (mul_nonneg (sub_nonneg.mpr hab) hm)]
  exact add_le_add hprob hc

end Redraw

/-- Integrate a switching intensity at deterministic times, with no
assumption that the switches are independent of the packet history. -/
private theorem redraw_clock {sw : Θ → Cells} {lam : Θ → ℝ} {rate : Θ → ℤ → ℝ}
    {S : Set Θ} {a b m : ℝ} (hab : a ≤ b)
    (hl : ∀ v, 0 ≤ lam v) (hr : ∀ v k, 0 ≤ rate v k)
    (hmeas : Measurable fun q : Θ × Time =>
      rate q.1 (regimeIdx (pausedPath (sw q.1)) (lam q.1) q.2))
    (hmean : ∀ t, ∫⁻ v in S, ENNReal.ofReal
        (rate v (regimeIdx (pausedPath (sw v)) (lam v) t)) ∂hyperMeasure ≤ ENNReal.ofReal m) :
    ∫⁻ v in S, ENNReal.ofReal (cumIntensity (pausedPath (sw v)) (lam v) (rate v) b -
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

section Routes
variable [DecidableEq H] {i j : H}

private def routes (i j : H) (B : ℝ) : Set Θ :=
  {v | baseRtt (extractHyper v) i j ≤ B}

private theorem routes_ms (i j : H) (B : ℝ) : MeasurableSet (routes (R := R) i j B) :=
  measurableSet_le (measurable_baseRtt_hyper i j) measurable_const

/-- Restrict the hyperparameters to the same event used in the packet delay proof. -/
private theorem hyper_avg {f : Θ → ℝ} {B m : ℝ}
    (h : Bound (gate i j B) (fun p => f p.1) m) :
    ∫⁻ v in routes i j B, ENNReal.ofReal (f v) ∂hyperMeasure ≤ ENNReal.ofReal m := by
  have a := h.avg
  rw [unifiedMeasure,lintegral_prod
    (f := (gate i j B).indicator (fun p : U => ENNReal.ofReal (f p.1)))
    (h.meas.ennreal_ofReal.indicator h.ms).aemeasurable] at a
  rw [← lintegral_indicator (routes_ms i j B)]
  let F := (routes i j B).indicator (fun v : Θ => ENNReal.ofReal (f v))
  change (∫⁻ v, ∫⁻ _ : DynSpace H R, F v ∂dynMeasure ∂hyperMeasure) ≤ ENNReal.ofReal m at a
  simp only [lintegral_const, measure_univ, mul_one] at a
  exact a

variable [support : TimingSupport pop]

private theorem gate_mass (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    hyperMeasure (routes (R := R) i j B) ≤
      ENNReal.ofReal (Transit.gatedMoment Real.pi 0 B pairs false) := by
  have h := hyper_avg (f := fun v => Real.exp (0 * xiNet (extractHyper v) i))
    (Transit.host_score (R := R) hij (.inl rfl) 0 B pairs)
  simpa only [zero_mul,Real.exp_zero,ENNReal.ofReal_one,setLIntegral_const,one_mul] using h

private theorem host_rate (hij : i ≠ j) {l : H} (hl : l = i ∨ l = j) (B : ℝ) (pairs : ℕ)
    (k : HostDraw) {a b : Time} (hab : a ≤ b) :
    let f := fun v : Θ => fun m : ℤ => logNorm
      (Real.log pop.hostRedraw.median + pop.hostRedraw.slope * xiNet (extractHyper v) l)
      pop.hostRedraw.logSd (v (.hostRegimeParam l k m))
    let clock := fun v => cumIntensity (pausedPath (v (.swHostCells l)))
      (hostSwRate (extractHyper v) l) (f v)
    ∫⁻ v in routes (R := R) i j B, ENNReal.ofReal (clock v b - clock v a) ∂hyperMeasure ≤
      ENNReal.ofReal ((b-a) * Transit.amplitude Real.pi B pairs false pop.hostRedraw) := by
  intro f clock
  refine redraw_clock (sw := fun v => v (.swHostCells l))
    (lam := fun v => hostSwRate (extractHyper v) l) (rate := f) hab
    (fun _ => (logNorm_pos ..).le) (fun _ _ => (logNorm_pos ..).le) ?_ ?_
  · refine measurable_int_lookup (f := fun q : Θ × Time => f q.1) (fun m => ?_)
      (hostIndex_meas l measurable_fst measurable_snd)
    have hn := net_meas (R := R) l
    exact ((measurable_const.add ((hn.comp measurable_fst).const_mul _)).add
      (((measurable_pi_apply (.hostRegimeParam l k m : HyperCoord H R)).comp measurable_fst).const_mul _)).exp
  intro t
  have hd := support.positive pop.hostRedraw.median (by simp [WorldPrior.positiveInputs])
  have h := ((Transit.host_score (R := R) hij hl pop.hostRedraw.slope B pairs).scale hd.le).gauss
    (c := fun n => .hostRegimeParam l k n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_hostRegime l (measurable_const (a := t))) (by
      intro n θ θ' ω he
      obtain ⟨hs,_,hx⟩ := Transit.stable_gate (i := i) (j := j) (by trivial) θ θ' ω he B
      refine ⟨hs, by rw [hx l], ?_⟩
      simp only [hostRegime,hostSwRate,extractHyper,extractHyperCoord,
        he (.swHostCells l) (by simp), he (.swHostRateG l) (by simp)])
    pop.hostRedraw.logSd
  apply hyper_avg
  rw [Transit.real_amplitude]
  simp only [f, logNorm, Real.exp_add, Real.exp_log hd]
  exact h

private theorem link_rate (hij : i ≠ j) (B : ℝ) (pairs : ℕ) {a b : Time} (hab : a ≤ b) :
    let f := fun v : Θ => fun m : ℤ => logNorm
      (Real.log pop.linkRedraw.median + pop.linkRedraw.slope * xiPairNet (extractHyper v) i j)
      pop.linkRedraw.logSd (v (.linkRegimeParam i j .jitterRate m))
    let clock := fun v => cumIntensity (pausedPath (v (.swLinkCells i j)))
      (linkSwRate (extractHyper v) i j) (f v)
    ∫⁻ v in routes (R := R) i j B, ENNReal.ofReal (clock v b - clock v a) ∂hyperMeasure ≤
      ENNReal.ofReal ((b-a) * Transit.amplitude Real.pi B pairs true pop.linkRedraw) := by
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
  have h := ((Transit.pair_score (R := R) hij pop.linkRedraw.slope B pairs).scale hd.le).gauss
    (c := fun n => .linkRegimeParam i j .jitterRate n)
    (fun _ x => x) (fun _ => measurable_id) (fun _ => ⟨0⟩) (fun _ => Measure.map_id)
    (fp_measurable_linkRegime i j (measurable_const (a := t))) (by
      intro n θ θ' ω he
      obtain ⟨hs,hx,_⟩ := Transit.stable_gate (i := i) (j := j) (by trivial) θ θ' ω he B
      refine ⟨hs, by rw [hx], ?_⟩
      simp only [linkRegime,linkSwRate,extractHyper,extractHyperCoord,
        he (.swLinkCells i j) (by simp), he (.swLinkRateG i j) (by simp)])
    pop.linkRedraw.logSd
  apply hyper_avg
  rw [Transit.real_amplitude]
  simp only [f, logNorm, Real.exp_add, Real.exp_log hd]
  exact h

end Routes

variable [support : TimingSupport pop]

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

variable [DecidableEq H] {i j : H}

private theorem rate_nn (R : ℕ) (hij : i ≠ j) (B : ℝ) (pairs : ℕ) :
    0 ≤ Transit.gatedMoment Real.pi 0 B pairs false ∧
    0 ≤ Transit.amplitude Real.pi B pairs false pop.hostRedraw ∧
    0 ≤ Transit.amplitude Real.pi B pairs true pop.linkRedraw := by
  rw [Transit.real_amplitude, Transit.real_amplitude]
  have hh := (Transit.host_score (R := R) hij (.inl rfl) pop.hostRedraw.slope B pairs).pos
  have hl := (Transit.pair_score (R := R) hij pop.linkRedraw.slope B pairs).pos
  exact ⟨(Transit.host_score (R := R) hij (.inl rfl) 0 B pairs).pos,
    mul_nonneg (mul_nonneg (support.positive _ (by simp [WorldPrior.positiveInputs])).le hh)
      (Real.exp_pos _).le,
    mul_nonneg (mul_nonneg (support.positive _ (by simp [WorldPrior.positiveInputs])).le hl)
      (Real.exp_pos _).le⟩

private theorem leg_mean (hij : i ≠ j) {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x)
    (B : ℝ) (pairs : ℕ) :
    ∫⁻ p in gate (R := R) i j B, priceLeg i j a b x p ∂unifiedMeasure ≤
      ENNReal.ofReal (redrawsPerLeg Real.pi B (b-a) pairs * Real.exp (-x)) := by
  obtain ⟨hg,hh,hl⟩ := rate_nn R hij B pairs
  have hS := routes_ms (R := R) i j B
  have hp := gate_mass (R := R) hij B pairs
  have ht := (tx i).price_mean hS hab hx hg hh hp (host_rate hij (.inl rfl) B pairs .txRate hab)
  have hr := (rx j).price_mean hS hab hx hg hh hp (host_rate hij (.inr rfl) B pairs .rxRate hab)
  have ho' := (own i j).price_mean hS hab hx hg hl hp (link_rate hij B pairs hab)
  have h := mul_nonneg (add_nonneg hg (mul_nonneg (sub_nonneg.mpr hab) hh)) (Real.exp_pos (-x)).le
  have h' := mul_nonneg (add_nonneg hg (mul_nonneg (sub_nonneg.mpr hab) hl)) (Real.exp_pos (-x)).le
  let g := Transit.gatedMoment Real.pi 0 B pairs false
  let host := g + (b-a) * Transit.amplitude Real.pi B pairs false pop.hostRedraw
  let link := g + (b-a) * Transit.amplitude Real.pi B pairs true pop.linkRedraw
  unfold priceLeg
  change _ ≤ ENNReal.ofReal ((host + host + link) * Real.exp (-x))
  have ho : Measurable ((own (R := R) i j).price a b x) :=
    (own i j).price_meas measurable_id measurable_const measurable_const x
  have htx : Measurable ((tx (R := R) i).price a b x) :=
    (tx i).price_meas measurable_id measurable_const measurable_const x
  rw [lintegral_add_right _ ho, lintegral_add_left htx,
    add_mul, add_mul, ENNReal.ofReal_add (add_nonneg h h) h', ENNReal.ofReal_add h h]
  exact add_le_add (add_le_add ht hr) ho'

omit support in
private theorem mark_risk_eq (B w x : ℝ) (pairs : ℕ) :
    (delayWindow Real.pi B w pairs).markRisk x =
      redrawsPerLeg Real.pi B w pairs * Real.exp (-x) +
      redrawsPerLeg Real.pi B w pairs * Real.exp (-x) :=
  add_mul _ _ _

private theorem leg_nn (R : ℕ) (hij : i ≠ j) (B x : ℝ) (pairs : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ redrawsPerLeg Real.pi B w pairs * Real.exp (-x) := by
  obtain ⟨hg,hh,hl⟩ := rate_nn R hij B pairs
  have h := add_nonneg hg (mul_nonneg hw hh)
  have h' := add_nonneg hg (mul_nonneg hw hl)
  exact mul_nonneg (add_nonneg (add_nonneg h h) h') (Real.exp_pos (-x)).le

theorem mark_risk_nn (R : ℕ) (hij : i ≠ j) (B x : ℝ) (pairs : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ (delayWindow Real.pi B w pairs).markRisk x := by
  have h := leg_nn R hij B x pairs hw
  rw [mark_risk_eq]
  exact add_nonneg h h

/-- Six initial marks and all redraws up to and including the right
endpoint, on the same routes as the delay envelope. Neither independence
across paths nor a fixed lookup is used. -/
theorem mark_mean (i j : H) (hij : i ≠ j) {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x)
    (B : ℝ) (pairs : ℕ) :
    ∫⁻ p : U, (gate i j B).indicator
        (fun q => priceLeg i j a b x q + priceLeg j i a b x q) p ∂unifiedMeasure ≤
      ENNReal.ofReal ((delayWindow Real.pi B (b-a) pairs).markRisk x) := by
  have h₁ : Measurable (priceLeg (R := R) i j a b x) :=
    leg_meas i j measurable_id measurable_const measurable_const x
  have h₂ := leg_mean (R := R) hij.symm hab hx B pairs
  rw [show gate (R := R) j i B = gate i j B by
    ext p
    exact congrArg (· ≤ B) (baseRtt_symm (extractHyper p.1) j i) |>.to_iff] at h₂
  have hp := leg_nn R hij B x pairs (sub_nonneg.mpr hab)
  rw [lintegral_indicator (gate_ms ..), lintegral_add_left h₁, mark_risk_eq, ENNReal.ofReal_add hp hp]
  exact add_le_add (leg_mean hij hab hx B pairs) h₂

end Redraw

end Unisono.Solutions.Tight.Bellman.ProbeGrid
