/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmDeviceCalm
public import Unisono.Solutions.Adaptive.ClampedRegulator

/-!
# Mean squares of the estimates of the adaptive algorithm

`Unisono.Solutions.Adaptive.AlgorithmDeviceCalm` bounds the estimates of the algorithm by their
largest errors on good outcomes. The costs of their errors are squares, so this file bounds mean
squares.

* **Section 1: the device origins.** The origin of a device is the median of the reports of up to
  `win` blocks. The report of a block is rounded; the model draws the rounding errors afresh for
  every block, uniformly in the quantum `q` (`Prior.reportQuant_law`), so their median is far
  smaller than `q / 2`. `measure_reports_exceed_index_le` bounds the probability that `h` of the
  blocks have errors of one sign beyond `t`, by `medianTail`, through the moment of order `log y` of
  their number. The rounding errors and the outliers are independent; the Gaussian errors of a
  device may depend on each other in any way, by Hölder's inequality.
  `deviceOrigin?_error_le_of_exceed` turns the counts into the error of the median,
  `exists_random_tolerance` and `lintegral_sq_le_of_expTail_add` the tail into a random error bound
  of a given mean square: `exists_captureOrigin_tolerance` and `exists_speakerOrigin_tolerance`, on
  calm windows. A window without pauses and late callbacks is calm without pause backlog
  (`DeviceCallbacks.calm_of_quiet`), and only rarely a window is not
  (`streaming_captureCalm_fail_le`, `streaming_speakerCalm_fail_le`, with the host's own rate of
  pauses). In the deployments of `Unisono.Solutions.Regimes` the mean square is at most `(252 µs)²`
  (`regime_medianMeanSq_le`), to which `originDrift`, without pause backlog, adds about 56 µs for
  the capture device and 7 µs for a playback device. The worst-case bound `deviceErr` has 500 µs for
  the quantum alone.

* **Section 2: the cost.** `lintegral_clamped_sum_sq_le` is the mean roughness of the clamped
  regulator from the mean squares of the target errors, and not from their largest size;
  `clamped_lqr_sum_sq_le_of_slow` leaves out any part of the errors that moves slowly, which costs
  no roughness. `integral_sync_le_of_uncorrelated`: uncorrelated errors of two speakers cost half as
  much synchronization as errors of any dependence can, and common ones cost none.

The model is kind to the median in one way: the rounding errors of real devices are not drawn afresh
for every block where the grid of the blocks is periodic against the quantum.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ## Section 1: the mean square of the device origins -/

section ReportTail

/-- The product of functions of different coordinates under an infinite product of one law. -/
private theorem lintegral_prod_coord {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {e : Fin n → ℕ} (he : Function.Injective e) {u : Fin n → ℝ → ℝ≥0∞}
    (hu : ∀ i, Measurable (u i)) :
    ∫⁻ y, ∏ i, u i (y (e i)) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∏ i, ∫⁻ z, u i z ∂μ := by
  have hind : iIndepFun (fun (i : Fin n) (y : ℕ → ℝ) => u i (y (e i)))
      (Measure.infinitePi fun _ : ℕ => μ) :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ z => z)
      (fun _ => measurable_id)).precomp he).comp u hu
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    fun i => (hu i).comp (measurable_pi_apply _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (e i)).lintegral_comp (hu i)

/-- The tail of a rounding error: uniform in an interval of length `q` around zero. -/
theorem rateLaw_gt_le {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : c = 1 ∨ c = -1) (s : ℝ) :
    rateLaw (q / 2) {y | s < c * y} ≤ ENNReal.ofReal (1 / 2 - s / q) := by
  have hq2 : 0 < q / 2 := by linarith
  have hvol : volume (Set.Icc (-(q / 2)) (q / 2)) = ENNReal.ofReal q := by
    rw [Real.volume_Icc]; congr 1; ring
  have hsub : volume (Set.Icc (-(q / 2)) (q / 2) ∩ {y | s < c * y})
      ≤ ENNReal.ofReal (q / 2 - s) := by
    rcases hc with rfl | rfl
    · refine (measure_mono (t := Set.Ioc s (q / 2)) ?_).trans_eq Real.volume_Ioc
      rintro y ⟨⟨-, h2⟩, h3⟩
      exact ⟨by simpa using h3, h2⟩
    · refine (measure_mono (t := Set.Ico (-(q / 2)) (-s)) ?_).trans_eq ?_
      · rintro y ⟨⟨h1, -⟩, h3⟩
        have : s < -1 * y := h3
        exact ⟨h1, by linarith⟩
      · rw [Real.volume_Ico]; congr 1; ring
  unfold rateLaw
  rw [ite_eq_left hq2, ProbabilityTheory.cond_apply measurableSet_Icc, hvol, mul_comm,
    ← div_eq_mul_inv]
  refine (ENNReal.div_le_div_right hsub _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hq]
  congr 1
  field_simp

end ReportTail

section GaussTail

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The factor of one block: `1 + (x - 1) max 0 (1/2 + z)` is at most
`(1 + x) / 2 · exp (2 (x - 1) / (x + 1) · max (-1/2) z)`. -/
private theorem one_add_mul_max_le {x : ℝ} (hx : 1 ≤ x) (z : ℝ) :
    1 + (x - 1) * max 0 (1 / 2 + z)
      ≤ (1 + x) / 2 * Real.exp (2 * (x - 1) / (x + 1) * max (-(1 / 2)) z) := by
  have hm : max 0 (1 / 2 + z) = 1 / 2 + max (-(1 / 2)) z := by
    rw [← max_add_add_left]
    norm_num
  rw [hm]
  set u := max (-(1 / 2)) z
  have h1 := Real.add_one_le_exp (2 * (x - 1) / (x + 1) * u)
  have hx0 : 0 < x + 1 := by linarith
  have h2 : 1 + (x - 1) * (1 / 2 + u) = (1 + x) / 2 * (2 * (x - 1) / (x + 1) * u + 1) := by
    field_simp
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- The exponential moment of a Gaussian error. -/
private theorem lintegral_exp_gauss {G : Ω → ℝ} {σ : ℝ}
    (hG : HasLaw G (gaussianReal 0 (σ ^ 2).toNNReal) P) (a : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * G ω)) ∂P = ENNReal.ofReal (Real.exp ((a * σ) ^ 2 / 2)) := by
  have hint : Integrable (fun ω => Real.exp (a * G ω)) P := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (σ ^ 2).toNNReal) a
    rw [← hG.map_eq] at h
    exact h.comp_aemeasurable hG.aemeasurable
  have h2 := mgf_gaussianReal hG a
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
    (Real.exp_pos _).le), show (∫ ω, Real.exp (a * G ω) ∂P) = mgf G P a from rfl, h2,
    Real.coe_toNNReal _ (sq_nonneg σ)]
  congr 2
  ring

/-- **Gaussian errors of any dependence in a product** (`lintegral_gauss_prod_le`): the mean of the
product of the factors of `n` blocks with Gaussian errors of standard deviation `σ`, each bounded by
Hölder's inequality. -/
private theorem lintegral_gauss_prod_le {n : ℕ} (hn : 0 < n) {σ : ℝ} {G : Fin n → Ω → ℝ}
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 (σ ^ 2).toNNReal) P) {c : ℝ} (hc : c ^ 2 = 1)
    (β q t : ℝ) [IsProbabilityMeasure P] :
    ∫⁻ ω, ∏ i, ENNReal.ofReal (Real.exp (β * max (-(1 / 2)) ((c * G i ω - t) / q))) ∂P
      ≤ ENNReal.ofReal (Real.exp (-(n * β / 2))
        + Real.exp ((n * β / q * σ) ^ 2 / 2 - n * β / q * t)) := by
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(n * β / 2))
    + Real.exp ((n * β / q * σ) ^ 2 / 2 - n * β / q * t)) with hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set F : Fin n → Ω → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (Real.exp (n * β * max (-(1 / 2)) ((c * G i ω - t) / q))) with hF
  have hroot : ∀ i ω, ENNReal.ofReal (Real.exp (β * max (-(1 / 2)) ((c * G i ω - t) / q)))
      = F i ω ^ (1 / (n : ℝ)) := fun i ω => by
    rw [hF]
    dsimp only
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    field_simp
  have hmeas : ∀ i, AEMeasurable (F i) P := fun i => by
    have hm : Measurable fun y : ℝ =>
        ENNReal.ofReal (Real.exp (n * β * max (-(1 / 2)) ((c * y - t) / q))) := by fun_prop
    exact hm.comp_aemeasurable (hG i).aemeasurable
  have hone : ∀ i, ∫⁻ ω, F i ω ∂P ≤ K := fun i => by
    have hpt : ∀ ω, F i ω ≤ ENNReal.ofReal (Real.exp (-(n * β / 2)))
        + ENNReal.ofReal (Real.exp (-(n * β / q * t)))
          * ENNReal.ofReal (Real.exp (n * β / q * c * G i ω)) := fun ω => by
      rw [hF]
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (-(1 / 2) : ℝ) ((c * G i ω - t) / q) with h | h
      · rw [max_eq_right h]
        refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (le_of_eq ?_))
        ring
      · rw [max_eq_left h]
        refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (le_of_eq ?_)) (Real.exp_pos _).le
        ring
    have hmG : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (n * β / q * c * G i ω))) P := by
      have hm : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (n * β / q * c * y)) := by fun_prop
      exact hm.comp_aemeasurable (hG i).aemeasurable
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul'' _ hmG, lintegral_exp_gauss (hG i), hK,
      ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    have : (n * β / q * c * σ) ^ 2 = (n * β / q * σ) ^ 2 * c ^ 2 := by ring
    rw [this, hc]
    ring
  simp only [hroot]
  refine (ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun i _ => hmeas i) (p := fun _ =>
    1 / (n : ℝ)) ?_ (fun _ _ => by positivity)).trans ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · refine (Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow (hone i)
      (by positivity)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hnR.ne', ENNReal.rpow_one]

end GaussTail

section CountTail

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The mean of a function of two independent random elements. -/
private theorem lintegral_indep_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hind : IndepFun X Y P) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ y, F (X ω, y) ∂(P.map Y) ∂P := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hm : Measurable fun a => ∫⁻ y, F (a, y) ∂(P.map Y) := hF.lintegral_prod_right'
  rw [← lintegral_map' hF.aemeasurable (hX.prodMk hY),
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hind, lintegral_prod _ hF.aemeasurable,
    lintegral_map' hm.aemeasurable hX]

/-- Markov's inequality for a number of events, from factors of at least `y` on each of them. -/
private theorem measure_card_ge_le_of_factors {n : ℕ} {A : Fin n → Ω → Prop}
    [∀ i ω, Decidable (A i ω)] {X : Fin n → Ω → ℝ≥0∞} (hX : ∀ i, AEMeasurable (X i) P) {y : ℝ≥0∞}
    (hy1 : 1 ≤ y) (hyt : y ≠ ⊤) (h1 : ∀ i ω, 1 ≤ X i ω) (hA : ∀ i ω, A i ω → y ≤ X i ω) (h : ℕ) :
    P {ω | h ≤ (Finset.univ.filter fun i => A i ω).card} ≤ (∫⁻ ω, ∏ i, X i ω ∂P) / y ^ h := by
  refine le_trans (measure_mono fun ω hω => ?_) (meas_ge_le_lintegral_div
    (Finset.aemeasurable_fun_prod _ fun i _ => hX i)
    (pow_ne_zero _ (zero_lt_one.trans_le hy1).ne') (ENNReal.pow_ne_top hyt))
  show y ^ h ≤ ∏ i, X i ω
  calc y ^ h ≤ y ^ (Finset.univ.filter fun i => A i ω).card := pow_le_pow_right₀ hy1 hω
    _ = ∏ _i ∈ Finset.univ.filter fun i => A i ω, y := by rw [Finset.prod_const]
    _ ≤ ∏ i ∈ Finset.univ.filter fun i => A i ω, X i ω :=
        Finset.prod_le_prod fun i hi => hA i ω (Finset.mem_filter.1 hi).2
    _ ≤ ∏ i, X i ω := Finset.prod_le_univ_prod_of_one_le fun i => h1 i ω

/-- The factor of an event: `1`, and `y` on the event. -/
private def eventFactor {α : Type*} (y : ℝ) (A : Set α) (z : α) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (y - 1) * A.indicator (fun _ => 1) z

private theorem eventFactor_of_mem {α : Type*} {y : ℝ} (hy : 1 ≤ y) {A : Set α} {z : α}
    (hz : z ∈ A) : ENNReal.ofReal y = eventFactor y A z := by
  unfold eventFactor
  rw [Set.indicator_of_mem hz, mul_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by linarith)]
  congr 1
  ring

private theorem one_le_eventFactor {α : Type*} {y : ℝ} {A : Set α} {z : α} :
    1 ≤ eventFactor y A z := le_self_add

private theorem measurable_eventFactor {α : Type*} [MeasurableSpace α] {y : ℝ} {A : Set α}
    (hA : MeasurableSet A) : Measurable (eventFactor y A) :=
  ((measurable_const.indicator hA).const_mul _).const_add 1

/-- The mean of the factor of an event. -/
private theorem lintegral_eventFactor_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {y p : ℝ} (hy : 1 ≤ y) (hp : 0 ≤ p) {A : Set α} (hA : MeasurableSet A)
    (h : μ A ≤ ENNReal.ofReal p) :
    ∫⁻ z, eventFactor y A z ∂μ ≤ ENNReal.ofReal (1 + (y - 1) * p) := by
  unfold eventFactor
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_const.indicator hA), lintegral_indicator_const hA, one_mul,
    ENNReal.ofReal_add zero_le_one (mul_nonneg (by linarith) hp), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by linarith)]
  gcongr

/-- **The tail of the median of a window of reports** (`medianTail`): the bound of the probability
that `h` of `n` blocks have an outlier or an error of one sign beyond `t`, for outliers of
probability `p`, rounding errors uniform in an interval of length `q` and Gaussian errors of
standard deviation `σ` and any dependence. It comes from the moment of order `log y` of their
number. -/
def medianTail (y : ℝ) (h n : ℕ) (p q σ t : ℝ) : ℝ :=
  ((1 + (y - 1) * p) * ((1 + y) / 2)) ^ n / y ^ h
    * (Real.exp (-(n * (2 * (y - 1) / (y + 1)) / 2))
      + Real.exp ((n * (2 * (y - 1) / (y + 1)) / q * σ) ^ 2 / 2
        - n * (2 * (y - 1) / (y + 1)) / q * t))

/-- A power as a product over the blocks. -/
private theorem pow_eq_prod_fin (a : ℝ≥0∞) (n : ℕ) : a ^ n = ∏ _i : Fin n, a := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The factors of the outliers. -/
private theorem lintegral_outlier_factors_le (hD : Prior m f P D) (x : Option (Fin R)) {n : ℕ}
    {e : Fin n → ℕ} (he : Function.Injective e) {y : ℝ} (hy : 1 ≤ y) :
    ∫⁻ ω, ∏ i, eventFactor y {0}ᶜ ((D ω).reportOutlier x (e i)) ∂P
      ≤ ENNReal.ofReal ((1 + (y - 1) * f.reportOutlierRate x) ^ n) := by
  have hp0 := f.reportOutlierRate_nonneg x
  have hlaw : ∀ _ : ℕ,
      IsProbabilityMeasure (outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x)) :=
    fun _ => outlierLaw_prob hp0 (f.reportOutlierRate_le_one x)
  have _ := hlaw 0
  have hA : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have hm : Measurable fun a : ℕ → ℝ => ∏ i, eventFactor y {0}ᶜ (a (e i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (measurable_eventFactor hA).comp (measurable_pi_apply _)
  rw [← lintegral_map' (f := fun a : ℕ → ℝ => ∏ i, eventFactor y {0}ᶜ (a (e i))) hm.aemeasurable
    (hD.reportOutlier_law x).aemeasurable, (hD.reportOutlier_law x).map_eq]
  refine (lintegral_prod_coord he fun _ => measurable_eventFactor hA).trans_le ?_
  rw [ENNReal.ofReal_pow (by nlinarith), pow_eq_prod_fin]
  exact Finset.prod_le_prod fun i _ => lintegral_eventFactor_le
    (μ := outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x)) hy hp0 hA
      outlierLaw_compl_zero_le

/-- The factors of the rounding errors, for given Gaussian errors. -/
private theorem lintegral_quant_factors_le {q : ℝ} (hq : 0 < q) {n : ℕ} {e : Fin n → ℕ}
    (he : Function.Injective e) {c : ℝ} (hc : c = 1 ∨ c = -1) {y : ℝ} (hy : 1 ≤ y) (t : ℝ)
    (g : Fin n → ℝ) :
    ∫⁻ z, ∏ i, eventFactor y {z | t < c * (g i + z)} (z (e i))
        ∂(Measure.infinitePi fun _ : ℕ => rateLaw (q / 2))
      ≤ ENNReal.ofReal (((1 + y) / 2) ^ n) * ∏ i : Fin n, ENNReal.ofReal
        (Real.exp (2 * (y - 1) / (y + 1) * max (-(1 / 2)) ((c * g i - t) / q))) := by
  have hlawQ : IsProbabilityMeasure (rateLaw (q / 2)) := isProbabilityMeasure_rateLaw _
  have hS : ∀ i, MeasurableSet {z | t < c * (g i + z)} := fun i =>
    measurableSet_lt measurable_const (by fun_prop)
  refine (lintegral_prod_coord he (u := fun i => eventFactor y {z | t < c * (g i + z)})
    fun i => measurable_eventFactor (hS i)).trans_le ?_
  rw [ENNReal.ofReal_pow (by linarith), pow_eq_prod_fin, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  have hset : {z | t < c * (g i + z)} = {z | t - c * g i < c * z} := by
    ext z
    simp only [Set.mem_ofPred_eq, mul_add]
    constructor <;> intro h <;> linarith
  have h1 : rateLaw (q / 2) {z | t < c * (g i + z)}
      ≤ ENNReal.ofReal (max 0 (1 / 2 + (c * g i - t) / q)) := by
    rw [hset]
    refine (rateLaw_gt_le hq hc _).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_right ?_))
    exact le_of_eq (by ring)
  refine (lintegral_eventFactor_le hy (le_max_left _ _) (hS i) h1).trans ?_
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (one_add_mul_max_le hy _)

/-- **Many large report errors of one sign are rare** (`measure_reports_exceed_le`), at given times
`s` of the blocks `b`, `b - 1`, …: `medianTail` bounds the probability of `h` of `n` blocks. -/
theorem measure_reports_exceed_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    (x : Option (Fin R)) {n b : ℕ} (hn : 0 < n) (hnb : n ≤ b + 1) (s : Fin n → Time)
    (hq : 0 < m.reportQuantum x) {c : ℝ} (hc : c = 1 ∨ c = -1) {y : ℝ} (hy : 1 < y) (h : ℕ)
    (t : ℝ) :
    P {ω | h ≤ (Finset.univ.filter fun i : Fin n => (D ω).reportOutlier x (b - i) ≠ 0
        ∨ t < c * ((D ω).reportError x (s i) + (D ω).reportQuant x (b - i))).card}
      ≤ ENNReal.ofReal (medianTail y h n (f.reportOutlierRate x) (m.reportQuantum x)
        (f.reportSize x) t) := by
  classical
  have hprob := hD.prob
  set o := GenerativeWorld.refOrientation H with ho
  have hinj : Function.Injective fun i : Fin n => b - (i : ℕ) := fun i j hij => by
    have h1 := i.isLt
    have h2 := j.isLt
    simp only at hij
    exact Fin.ext (by omega)
  have hy0 : 0 < y := by linarith
  have hp0 := f.reportOutlierRate_nonneg x
  -- the parts of the reports
  set G : Ω → Fin n → ℝ := fun ω i => (D ω).reportError x (s i) with hG
  have hGm : AEMeasurable G P := aemeasurable_pi_iff.2 fun i =>
    (hasLaw_reportError hD x (s i)).aemeasurable
  have hQm : AEMeasurable (fun ω => (D ω).reportQuant x) P := (hD.reportQuant_law x).aemeasurable
  have hOm : AEMeasurable (fun ω => (D ω).reportOutlier x) P :=
    (hD.reportOutlier_law x).aemeasurable
  have hpm : ∀ p, AEMeasurable (fun ω => (D ω).part o p) P := fun p =>
    (measurable_part o p).comp_aemeasurable hD.aemeasurable
  have hev : Measurable fun g : ℝ → ℝ => fun i : Fin n => g (s i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (s i)
  have hGQO : IndepFun (fun ω => (G ω, (D ω).reportQuant x)) (fun ω => (D ω).reportOutlier x) P :=
    ((hD.independent o).indepFun_prodMk₀ hpm (.reportError x) (.reportQuant x) (.reportOutlier x)
      (by simp) (by simp)).comp ((hev.comp measurable_fst).prodMk measurable_snd) measurable_id
  have hGQ : IndepFun G (fun ω => (D ω).reportQuant x) P :=
    ((hD.independent o).indepFun (i := .reportError x) (j := .reportQuant x) (by simp)).comp hev
      measurable_id
  -- the factors of the blocks
  let V : (Fin n → ℝ) × (ℕ → ℝ) → ℝ≥0∞ := fun a =>
    ∏ i : Fin n, eventFactor y {z : ℝ × ℝ | t < c * (z.1 + z.2)} (a.1 i, a.2 (b - i))
  let U : (ℕ → ℝ) → ℝ≥0∞ := fun a => ∏ i : Fin n, eventFactor y {0}ᶜ (a (b - i))
  have hS : MeasurableSet {z : ℝ × ℝ | t < c * (z.1 + z.2)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hA : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  have hVm : Measurable V := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_eventFactor hS).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd))
  have hUm : Measurable U := Finset.measurable_fun_prod _ fun i _ =>
    (measurable_eventFactor hA).comp (measurable_pi_apply _)
  have hmark := measure_card_ge_le_of_factors (P := P) (A := fun (i : Fin n) ω =>
      (D ω).reportOutlier x (b - i) ≠ 0
        ∨ t < c * ((D ω).reportError x (s i) + (D ω).reportQuant x (b - i)))
    (X := fun i ω => eventFactor y {z : ℝ × ℝ | t < c * (z.1 + z.2)}
        (G ω i, (D ω).reportQuant x (b - i)) * eventFactor y {0}ᶜ ((D ω).reportOutlier x (b - i)))
    (fun i => ((measurable_eventFactor hS).comp_aemeasurable
        (((measurable_pi_apply i).comp_aemeasurable hGm).prodMk
          ((measurable_pi_apply _).comp_aemeasurable hQm))).mul
      ((measurable_eventFactor hA).comp_aemeasurable
        ((measurable_pi_apply _).comp_aemeasurable hOm)))
    (y := ENNReal.ofReal y) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hy.le)
    ENNReal.ofReal_ne_top
    (fun i ω => by
      calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
        _ ≤ _ := mul_le_mul' one_le_eventFactor one_le_eventFactor)
    (fun i ω hω => by
      rcases hω with h1 | h1
      · rw [eventFactor_of_mem hy.le (show (D ω).reportOutlier x (b - i) ∈ ({0}ᶜ : Set ℝ) from h1)]
        exact le_mul_of_one_le_left zero_le one_le_eventFactor
      · rw [eventFactor_of_mem hy.le (show (G ω i, (D ω).reportQuant x (b - i))
          ∈ {z : ℝ × ℝ | t < c * (z.1 + z.2)} from h1)]
        exact le_mul_of_one_le_right zero_le one_le_eventFactor) h
  simp only [Finset.prod_mul_distrib] at hmark
  have hsplit : ∫⁻ ω, V (G ω, (D ω).reportQuant x) * U ((D ω).reportOutlier x) ∂P
      = (∫⁻ ω, V (G ω, (D ω).reportQuant x) ∂P) * ∫⁻ ω, U ((D ω).reportOutlier x) ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hVm.comp_aemeasurable (hGm.prodMk hQm)) (hUm.comp_aemeasurable hOm) (hGQO.comp hVm hUm)
  have hU := lintegral_outlier_factors_le hD x hinj hy.le
  have hV : ∫⁻ ω, V (G ω, (D ω).reportQuant x) ∂P ≤ ENNReal.ofReal (((1 + y) / 2) ^ n)
      * ENNReal.ofReal (Real.exp (-(n * (2 * (y - 1) / (y + 1)) / 2))
        + Real.exp ((n * (2 * (y - 1) / (y + 1)) / m.reportQuantum x * f.reportSize x) ^ 2 / 2
          - n * (2 * (y - 1) / (y + 1)) / m.reportQuantum x * t)) := by
    rw [lintegral_indep_eq hGm hQm hGQ hVm, (hD.reportQuant_law x).map_eq]
    refine (lintegral_mono fun ω => lintegral_quant_factors_le hq hinj hc hy.le t (G ω)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine lintegral_gauss_prod_le hn (fun i => hasLaw_reportError hD x (s i)) ?_ _ _ t
    rcases hc with rfl | rfl <;> norm_num
  refine hmark.trans ?_
  refine (ENNReal.div_le_div_right (hsplit.trans_le (mul_le_mul' hV hU)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow hy0.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  unfold medianTail
  rw [mul_pow (1 + (y - 1) * _) ((1 + y) / 2) n]
  ring

end CountTail

section ClockTimes

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

private theorem measurable_valueAfter_pair :
    Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (Unisono.Solutions.Optimal.V2.ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

private theorem measurable_valueAfter_comp {α : Type*} [MeasurableSpace α] {X : α → ℝ → ℝ}
    {τ : α → ℝ} (hX : Measurable X) (hτ : Measurable τ) :
    Measurable fun a => valueAfter (X a) (τ a) :=
  Measurable.comp (g := fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2) (f := fun a => (X a, τ a))
    measurable_valueAfter_pair (hX.prodMk hτ)

/-- What the clocks fix is independent of the report errors of a device. -/
private theorem indepFun_clocks_reports (hD : Prior m f P D) {D' : Ω → Draw H R}
    (hD'm : Measurable D') (hDD' : D =ᵐ[P] D') (x : Option (Fin R)) {β : Type*} [MeasurableSpace β]
    {g : Draw H R → β} (hg : Measurable g) (hgc : ∀ d, g (clockDraw (drawClocks d)) = g d) :
    IndepFun (fun ω => g (D' ω)) (fun ω =>
      ((D' ω).reportError x, (D' ω).reportQuant x, (D' ω).reportOutlier x)) P := by
  set o := GenerativeWorld.refOrientation H with ho
  have hpm : ∀ p, Measurable fun ω => (D' ω).part o p := fun p =>
    (measurable_part o p).comp hD'm
  have hind : iIndepFun (fun p ω => (D' ω).part o p) P :=
    (hD.independent o).congr fun p => hDD'.fun_comp fun d => d.part o p
  set T : Set (Part H R) := {p | p = .reportError x ∨ p = .reportQuant x ∨ p = .reportOutlier x}
    with hT
  have hdisj : Disjoint {p : Part H R | isClockPart p} T :=
    Set.disjoint_left.2 fun q hq hqp => by
      rcases hqp with rfl | rfl | rfl <;> exact hq
  have hI := indep_iSup_of_disjoint (fun p => (hpm p).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · have hm : Measurable[clockSigma D'] fun ω => g (clockDraw (drawClocks (D' ω))) :=
      (hg.comp measurable_clockDraw).comp (measurable_drawClocks_clockSigma D')
    simp only [hgc] at hm
    exact hm.comap_le
  · have hm : ∀ q ∈ T, Measurable[⨆ q ∈ T, MeasurableSpace.comap (fun ω => (D' ω).part o q)
        inferInstance] fun ω => (D' ω).part o q := fun q hq =>
      measurable_iff_comap_le.2 (le_iSup₂ (f := fun q (_ : q ∈ T) =>
        MeasurableSpace.comap (fun ω => (D' ω).part o q) inferInstance) q hq)
    exact ((hm (.reportError x) (Or.inl rfl)).prodMk ((hm (.reportQuant x)
      (Or.inr (Or.inl rfl))).prodMk (hm (.reportOutlier x) (Or.inr (Or.inr rfl))))).comap_le

/-- The times, Gaussian error path, rounding errors and outliers for which `h` of `n` blocks up to
`b` have an outlier or an error of sign `c` beyond `t`. -/
private def exceedSet (n h : ℕ) (c t : ℝ) (b : ℕ) :
    Set ((Fin n → ℝ) × ((ℝ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)))) :=
  {_p | n ≤ b + 1} ∩ {p | h ≤ ∑ i : Fin n, if p.2.2.2 (b - i) ≠ 0
    ∨ t < c * (valueAfter p.2.1 (p.1 i) + p.2.2.1 (b - i)) then 1 else 0}

private theorem measurableSet_exceedSet (n h : ℕ) (c t : ℝ) (b : ℕ) :
    MeasurableSet (exceedSet n h c t b) := by
  have h1 : ∀ i : Fin n, Measurable fun p : (Fin n → ℝ) × ((ℝ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ))) =>
      p.2.2.2 (b - (i : ℕ)) := fun i =>
    (measurable_pi_apply (b - (i : ℕ))).comp measurable_snd.snd.snd
  have h2 : ∀ i : Fin n, Measurable fun p : (Fin n → ℝ) × ((ℝ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ))) =>
      p.2.2.1 (b - (i : ℕ)) := fun i =>
    (measurable_pi_apply (b - (i : ℕ))).comp measurable_snd.snd.fst
  unfold exceedSet
  refine MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const))
  rw [Set.ofPred_or]
  exact ((h1 i) (measurableSet_singleton (0 : ℝ)).compl).union
    (measurableSet_lt measurable_const
      (((measurable_valueAfter_comp measurable_snd.fst
        ((measurable_pi_apply i).comp measurable_fst)).add (h2 i)).const_mul c))

/-- **Many large report errors of one sign are rare, at blocks and times that the clocks fix**
(`measure_reports_exceed_index_le`). -/
theorem measure_reports_exceed_index_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    (x : Option (Fin R)) {n : ℕ} (hn : 0 < n) {startM : ℕ → Draw H R → ℝ}
    (hsm : ∀ j, Measurable (startM j))
    (hsc : ∀ j d, startM j (clockDraw (drawClocks d)) = startM j d) {idx : Draw H R → ℕ}
    (hidx : Measurable idx) (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d)
    (hq : 0 < m.reportQuantum x) {c : ℝ} (hc : c = 1 ∨ c = -1) {y : ℝ} (hy : 1 < y) (h : ℕ)
    (t : ℝ) :
    P {ω | n ≤ idx (D ω) + 1 ∧ h ≤ (Finset.univ.filter fun i : Fin n =>
        (D ω).reportOutlier x (idx (D ω) - i) ≠ 0
          ∨ t < c * ((D ω).reportError x (startM (idx (D ω) - i) (D ω))
            + (D ω).reportQuant x (idx (D ω) - i))).card}
      ≤ ENNReal.ofReal (medianTail y h n (f.reportOutlierRate x) (m.reportQuantum x)
        (f.reportSize x) t) := by
  classical
  have hprob := hD.prob
  have hDm := hD.aemeasurable
  set D' := hDm.mk D with hD'
  have hD'm : Measurable D' := hDm.measurable_mk
  have hDD' : D =ᵐ[P] D' := hDm.ae_eq_mk
  let Sb : ℕ → Set ((Fin n → ℝ) × ((ℝ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)))) := exceedSet n h c t
  let Sall : Set ((ℕ × (Fin n → ℝ)) × ((ℝ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)))) :=
    {p | (p.1.2, p.2) ∈ Sb p.1.1}
  have hSb : ∀ b, MeasurableSet (Sb b) := measurableSet_exceedSet n h c t
  have hSall : MeasurableSet Sall := by
    have he : Sall = ⋃ b : ℕ, (fun p : (ℕ × (Fin n → ℝ)) × ((ℝ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ))) =>
        p.1.1) ⁻¹' {b} ∩ (fun p => (p.1.2, p.2)) ⁻¹' Sb b := by
      ext p
      simp [Sall]
    rw [he]
    exact MeasurableSet.iUnion fun b => ((measurableSet_singleton b).preimage
      (measurable_fst.comp measurable_fst)).inter ((hSb b).preimage
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  -- fixed block and times
  have hval : ∀ ω z, valueAfter ((D ω).reportError x) z = (D ω).reportError x z := fun ω z =>
    valueAfter_eq (hD.reportError_continuous ω x).continuousWithinAt
  have hfix : ∀ a : ℕ × (Fin n → ℝ), P {ω | (a, ((D' ω).reportError x, (D' ω).reportQuant x,
      (D' ω).reportOutlier x)) ∈ Sall} ≤ ENNReal.ofReal (medianTail y h n (f.reportOutlierRate x)
        (m.reportQuantum x) (f.reportSize x) t) := by
    rintro ⟨b, s⟩
    by_cases hb : n ≤ b + 1
    · refine (measure_mono_ae ?_).trans (measure_reports_exceed_le hD x hn hb s hq hc hy h t)
      filter_upwards [hDD'] with ω hω hbad
      have h2 : h ≤ ∑ i : Fin n, if (D' ω).reportOutlier x (b - i) ≠ 0
        ∨ t < c * (valueAfter ((D' ω).reportError x) (s i) + (D' ω).reportQuant x (b - i))
          then 1 else 0 := hbad.2
      simp only [← hω, hval, ← Finset.card_filter] at h2
      exact h2
    · refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by rw [measure_empty]; exact zero_le)
      exact absurd hω.1 hb
  -- the block and the times of the clocks
  let τ : Draw H R → ℕ × (Fin n → ℝ) := fun d => (idx d, fun i => startM (idx d - i) d)
  have hτ : Measurable τ := by
    refine hidx.prodMk (measurable_pi_iff.2 fun i => ?_)
    have h1 : Measurable fun p : Draw H R × ℕ => startM p.2 p.1 :=
      measurable_from_prod_countable_left fun j => hsm j
    have h2 : Measurable fun n : ℕ => n - (i : ℕ) := Measurable.of_discrete
    exact h1.comp (measurable_id.prodMk (h2.comp hidx))
  have hτc : ∀ d, τ (clockDraw (drawClocks d)) = τ d := fun d => by
    simp only [τ, hidxc, hsc]
  have hYm : Measurable fun ω =>
      ((D' ω).reportError x, (D' ω).reportQuant x, (D' ω).reportOutlier x) :=
    ((measurable_part (GenerativeWorld.refOrientation H) (.reportError x)).comp hD'm).prodMk
      (((measurable_part (GenerativeWorld.refOrientation H) (.reportQuant x)).comp hD'm).prodMk
        ((measurable_part (GenerativeWorld.refOrientation H) (.reportOutlier x)).comp hD'm))
  refine (measure_mono_ae ?_).trans (measure_mem_le_of_indepFun (hτ.comp hD'm).aemeasurable
    hYm.aemeasurable (indepFun_clocks_reports hD hD'm hDD' x hτ hτc) hSall hfix)
  filter_upwards [hDD'] with ω hω hbad
  show (τ (D' ω), _) ∈ Sall
  rw [← hω]
  refine ⟨hbad.1, ?_⟩
  show h ≤ ∑ i : Fin n, if (D ω).reportOutlier x (idx (D ω) - i) ≠ 0
    ∨ t < c * (valueAfter ((D ω).reportError x) (startM (idx (D ω) - i) (D ω))
      + (D ω).reportQuant x (idx (D ω) - i)) then 1 else 0
  simp only [hval, ← Finset.card_filter]
  exact hbad.2

end ClockTimes

section MedianError

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **The fixed part of the error of a device origin** (`originDrift`): the drift of the clocks over
the window and the bias of a pause backlog of at most `B`. -/
def originDrift (m : Told H R) (f : Member m) (x : Option (Fin R)) (win : ℕ) (B : ℝ) : ℝ :=
  2 * (Real.exp m.clockTolerance - 1) * deviceSpan m x win + |f.pauseReportBias x| * B

/-- The blocks of a window with a property, counted back from the newest one. -/
private theorem countP_lastBlocks_le_card (win b : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (lastBlocks win b).countP (fun j => decide (q j))
      ≤ (Finset.univ.filter fun i : Fin win => q (b - i)).card := by
  classical
  have hcard : (Finset.univ.filter fun i : Fin win => q (b - i)).card
      = ((Finset.range win).filter fun i => q (b - i)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range]
  rw [hcard, List.countP_eq_length_filter]
  have hnd : ((lastBlocks win b).filter fun j => decide (q j)).Nodup :=
    (List.nodup_range' ..).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn (fun j => b - j) (fun j hj => ?_) fun j hj j' hj' he => ?_
  · have hj1 := List.mem_filter.1 (List.mem_toFinset.1 hj)
    have hj2 := mem_lastBlocks.1 hj1.1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (show b - j < win by omega), ?_⟩
    show q (b - (b - j))
    rw [show b - (b - j) = j by omega]
    exact of_decide_eq_true hj1.2
  · have hj2 := mem_lastBlocks.1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).1
    have hj3 := mem_lastBlocks.1 (List.mem_filter.1 (List.mem_toFinset.1 hj')).1
    simp only at he
    omega

/-- **The median is between the reports of few large errors** (`medianResidualEst_gt_count`): if it
is above `v`, at least `h` of at least `2 h - 1` entries are, and the same below. -/
private theorem le_countP_of_median {l : List ℝ} {h : ℕ} (hlen : 2 * (h - 1) < l.length) (v : ℝ) :
    (v < medianResidualEst l → h ≤ l.countP fun z => decide (v < z))
      ∧ (medianResidualEst l < v → h ≤ l.countP fun z => decide (z < v)) := by
  set s := l.insertionSort (· ≤ ·) with hs
  have hperm : s.Perm l := List.perm_insertionSort _ _
  have hlen' : s.length = l.length := hperm.length_eq
  have hsort : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hi : l.length / 2 < s.length := by omega
  have hmed : medianResidualEst l = s[l.length / 2] := by
    unfold medianResidualEst
    rw [← hs, List.getD_eq_getElem _ _ hi]
  rw [hmed]
  constructor
  · intro hv
    have h1 := length_sub_le_countP_of_lt_getElem hsort hi hv
    rw [hperm.countP_eq] at h1
    omega
  · intro hv
    have h1 := succ_le_countP_of_getElem_lt hsort hi hv
    rw [hperm.countP_eq] at h1
    omega

/-- **The error of a device origin from the numbers of large report errors**
(`deviceOrigin?_error_le_of_exceed`). On a calm window, if for both signs fewer than `h` of the
newest `win` blocks have an outlier or a report error of that sign beyond `t`, the pause-gated
median is within `t` plus `originDrift` of the true origin: no share of the quantum is added. -/
theorem deviceOrigin?_error_le_of_exceed {w : World H R} (hw : Devices m f d w) (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H} {start pre : ℕ → Time}
    {rep tcb : ℕ → ℝ} (hB : DeviceBlocks m f d w x h₀ start pre rep) {win h b : ℕ} {tol B t : ℝ}
    (hcalm : DeviceCalm win h tol (m.devBlockSize x / m.rate) B tcb
      (fun j => GenerativeWorld.backlog (d.hostPaused h₀) (pre j)) b)
    (hfew : ∀ c : ℝ, (c = 1 ∨ c = -1) → (Finset.univ.filter fun i : Fin win =>
      d.reportOutlier x (b - i) ≠ 0 ∨ t < c * (d.reportError x (start (b - i))
        + d.reportQuant x (b - i))).card < h) :
    ∃ o, deviceOrigin? win tol (m.devBlockSize x / m.rate) (deviceRing (2 * win) tcb rep b) = some o
      ∧ |o - ((w.clock h₀).read (start b) - (b : ℝ) * (m.devBlockSize x / m.rate))|
        ≤ t + originDrift m f x win B := by
  classical
  obtain ⟨hlen, hback⟩ := hcalm
  set Dd : ℝ := m.devBlockSize x / m.rate with hDd
  set c₀ := (w.clock h₀).read (start b) - (b : ℝ) * Dd with hc₀
  set acc := acceptedBlocks win tol Dd tcb b with hacc
  have hne : acc ≠ [] := by
    intro h'
    rw [h'] at hlen
    simp at hlen
  set l := acc.map fun j => rep j - (j : ℝ) * Dd with hl
  refine ⟨medianResidualEst l, by rw [deviceOrigin?_deviceRing, ite_eq_right hne], ?_⟩
  have hlen' : 2 * (h - 1) < l.length := by rw [hl, List.length_map]; exact hlen
  -- the residual of an accepted block without outlier
  have hres : ∀ j ∈ acc, d.reportOutlier x j = 0 →
      |rep j - (j : ℝ) * Dd - c₀ - (d.reportError x (start j) + d.reportQuant x j)|
        ≤ originDrift m f x win B := by
    intro j hj ho
    have hjb := mem_lastBlocks.1 (List.mem_of_mem_filter hj)
    have hclock := abs_read_sub_sub_read_le (Draw.hostRateBounds hw hd h₀)
      (Draw.deviceRateBounds hd x) (start b) (start j)
    have hκ0 : 0 ≤ Real.exp m.clockTolerance - 1 := by
      have := Real.add_one_le_exp m.clockTolerance
      linarith [m.clockTolerance_nonneg]
    have hT : |start j - start b| ≤ deviceSpan m x win := by
      rw [abs_sub_comm]
      exact abs_sub_le_of_rateBounds (Draw.deviceRateBounds hd x) hκ (M := win)
        (⟨b - j, by omega⟩ : Fin win) (N := m.devBlockSize x) (rate := m.rate) (t₀ := start j)
        (t := start b) (Nat.cast_nonneg _) m.rate_pos (by
          have h2 := hB.dev j b
          simp only [Draw.deviceClock]
          rw [h2, Nat.cast_sub hjb.2]
          ring)
    have hdev := hB.dev b j
    have hdecomp : rep j - (j : ℝ) * Dd - c₀ - (d.reportError x (start j) + d.reportQuant x j)
        = ((w.clock h₀).read (start j) - (w.clock h₀).read (start b)
          - ((Draw.deviceClock hd x).read (start j) - (Draw.deviceClock hd x).read (start b)))
        + f.pauseReportBias x * GenerativeWorld.backlog (d.hostPaused h₀) (pre j) := by
      rw [hB.rep_eq j, hc₀]
      simp only [Draw.totalReportError, ho, add_zero, Draw.deviceClock]
      rw [hdev]
      ring
    have hbias : |f.pauseReportBias x * GenerativeWorld.backlog (d.hostPaused h₀) (pre j)|
        ≤ |f.pauseReportBias x| * B := by
      rw [abs_mul, abs_of_nonneg (backlog_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hback j hj) (abs_nonneg _)
    rw [hdecomp]
    have h1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * (Real.exp m.clockTolerance - 1) by
      positivity)
    unfold originDrift
    exact (abs_add_le _ _).trans (add_le_add (hclock.trans h1) hbias)
  -- the blocks on one side of the median are among the blocks with large errors
  have hcount : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      acc.countP (fun j => decide (t + originDrift m f x win B < c * (rep j - (j : ℝ) * Dd - c₀)))
        < h := by
    intro c hc
    refine lt_of_le_of_lt ?_ (hfew c hc)
    refine le_trans ?_ (countP_lastBlocks_le_card win b fun j => d.reportOutlier x j ≠ 0
      ∨ t < c * (d.reportError x (start j) + d.reportQuant x j))
    refine le_trans (List.countP_mono_left fun j hj hfar => ?_)
      ((List.filter_sublist (l := lastBlocks win b)).countP_le)
    simp only [decide_eq_true_eq] at hfar ⊢
    by_cases ho : d.reportOutlier x j = 0
    · right
      have h1 := abs_le.1 (hres j hj ho)
      rcases hc with rfl | rfl <;> linarith [h1.1, h1.2]
    · exact Or.inl ho
  rw [abs_le]
  constructor
  · by_contra hlt
    have h1 := (le_countP_of_median hlen' (c₀ - (t + originDrift m f x win B))).2 (by linarith)
    rw [hl, List.countP_map] at h1
    refine absurd (h1.trans (List.countP_mono_left fun j _ hj => ?_)) (not_le.2 (hcount (-1)
      (Or.inr rfl)))
    simp only [Function.comp_apply, decide_eq_true_eq] at hj ⊢
    linarith
  · by_contra hlt
    have h1 := (le_countP_of_median hlen' (c₀ + (t + originDrift m f x win B))).1 (by linarith)
    rw [hl, List.countP_map] at h1
    refine absurd (h1.trans (List.countP_mono_left fun j _ hj => ?_)) (not_le.2 (hcount 1
      (Or.inl rfl)))
    simp only [Function.comp_apply, decide_eq_true_eq] at hj ⊢
    linarith

end MedianError

section Tolerance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A random tolerance for a decreasing family of rare events** (`exists_random_tolerance`). Let
the events `bad t` decrease in the tolerance `t` and have probability at most `a t`, nonincreasing.
Then some random variable `X` in `[0, cap]` has `P (s < X) ≤ a s` for all `s ≥ 0`, and no outcome is
in `bad t` for a tolerance `t < cap` above `X`. The events need not be measurable. -/
theorem exists_random_tolerance {bad : ℝ → Set Ω} (hanti : Antitone bad) {a : ℝ → ℝ≥0∞}
    (ha : ∀ t, 0 < t → P (bad t) ≤ a t) (haa : AntitoneOn a (Set.Ici 0)) {cap : ℝ}
    (hcap : 0 ≤ cap) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω ∧ X ω ≤ cap)
      ∧ (∀ ω t, X ω < t → t < cap → ω ∉ bad t) ∧ ∀ s, 0 ≤ s → P {ω | s < X ω} ≤ a s := by
  classical
  set C : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // 0 < r ∧ r ≤ q}, toMeasurable P (bad (r : ℚ)) with hC
  have hCm : ∀ q, MeasurableSet (C q) := fun q =>
    MeasurableSet.iInter fun _ => measurableSet_toMeasurable _ _
  have hCanti : ∀ q q' : ℚ, q ≤ q' → C q' ⊆ C q := fun q q' hqq ω hω =>
    Set.mem_iInter.2 fun r => Set.mem_iInter.1 hω ⟨r.1, r.2.1, r.2.2.trans hqq⟩
  have hbadC : ∀ q : ℚ, bad q ⊆ C q := fun q ω hω => Set.mem_iInter.2 fun r =>
    subset_toMeasurable P _ (hanti (by exact_mod_cast r.2.2) hω)
  have hPC : ∀ q : ℚ, 0 < q → P (C q) ≤ a q := fun q hq =>
    (measure_mono (Set.iInter_subset _ (⟨q, hq, le_rfl⟩ : {r : ℚ // 0 < r ∧ r ≤ q}))).trans
      ((measure_toMeasurable _).trans_le (ha q (by exact_mod_cast hq)))
  let I := {q : ℚ // 0 < q ∧ (q : ℝ) < cap}
  set Y : I → Ω → ℝ := fun q => (C q.1).indicator fun _ => (q.1 : ℝ) with hY
  have hY0 : ∀ q ω, 0 ≤ Y q ω := fun q ω => by
    by_cases hω : ω ∈ C q.1
    · simp only [hY, Set.indicator_of_mem hω]
      exact_mod_cast q.2.1.le
    · simp only [hY, Set.indicator_of_notMem hω, le_refl]
  have hYcap : ∀ q ω, Y q ω ≤ cap := fun q ω => by
    by_cases hω : ω ∈ C q.1
    · simp only [hY, Set.indicator_of_mem hω]
      exact q.2.2.le
    · simp only [hY, Set.indicator_of_notMem hω]
      exact hcap
  have hbdd : ∀ ω, BddAbove (Set.range fun q => Y q ω) := fun ω =>
    ⟨cap, by rintro _ ⟨q, rfl⟩; exact hYcap q ω⟩
  refine ⟨fun ω => ⨆ q, Y q ω, Measurable.iSup fun q => measurable_const.indicator (hCm _),
    fun ω => ⟨Real.iSup_nonneg fun q => hY0 q ω, Real.iSup_le (fun q => hYcap q ω) hcap⟩,
    fun ω t hXt htcap hbad => ?_, fun s hs => ?_⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hXt
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := (Real.iSup_nonneg fun q => hY0 q ω).trans_lt hq1
      exact_mod_cast this
    have hmem : ω ∈ C q := hbadC q (hanti hq2.le hbad)
    have h1 := le_ciSup (hbdd ω) (⟨q, hq0, hq2.trans htcap⟩ : I)
    simp only [hY, Set.indicator_of_mem hmem] at h1
    linarith
  · let J := {q : ℚ // s < (q : ℝ)}
    have hsub : {ω | s < ⨆ q, Y q ω} ⊆ ⋃ q : J, C q.1 := fun ω hω => by
      by_cases hI : Nonempty I
      · obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup (show s < ⨆ q, Y q ω from hω)
        by_cases hmem : ω ∈ C q.1
        · simp only [hY, Set.indicator_of_mem hmem] at hq
          exact Set.mem_iUnion.2 ⟨⟨q.1, hq⟩, hmem⟩
        · simp only [hY, Set.indicator_of_notMem hmem] at hq
          linarith
      · rw [not_nonempty_iff] at hI
        have h0 : s < ⨆ q, Y q ω := hω
        rw [Real.iSup_of_isEmpty] at h0
        linarith
    refine (measure_mono hsub).trans ?_
    have hdir : Directed (· ⊆ ·) fun q : J => C q.1 := fun q q' =>
      ⟨⟨min q.1 q'.1, by
        have := lt_min q.2 q'.2
        rw [Rat.cast_min]
        exact this⟩, hCanti _ _ (min_le_left _ _), hCanti _ _ (min_le_right _ _)⟩
    rw [hdir.measure_iUnion]
    refine iSup_le fun q => ?_
    have hq0 : (0 : ℝ) < (q.1 : ℝ) := hs.trans_lt q.2
    exact (hPC q.1 (by exact_mod_cast hq0)).trans
      (haa (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hq0.le) q.2.le)

end Tolerance

section ExpTail

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The integral of `2 C t e^(-θ t)` beyond `s₀`. -/
private theorem lintegral_mul_exp_Ioi {C θ s₀ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ) (hs₀ : 0 ≤ s₀) :
    ∫⁻ t in Set.Ioi s₀, ENNReal.ofReal (C * Real.exp (-θ * t)) * ENNReal.ofReal (2 * t)
      = ENNReal.ofReal (2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀)) := by
  set g : ℝ → ℝ := fun t => -(2 * C * (t / θ + 1 / θ ^ 2) * Real.exp (-θ * t)) with hg
  have hderiv : ∀ x ∈ Set.Ici s₀, HasDerivAt g (2 * C * (x * Real.exp (-θ * x))) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-θ * t)) (Real.exp (-θ * x) * (-θ * 1)) x :=
      ((hasDerivAt_id x).const_mul (-θ)).exp
    have h2 : HasDerivAt (fun t : ℝ => 2 * C * (t / θ + 1 / θ ^ 2)) (2 * C * (1 / θ)) x :=
      (((hasDerivAt_id x).div_const θ).add_const (1 / θ ^ 2)).const_mul (2 * C)
    refine ((h2.mul h1).neg).congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ x ∈ Set.Ioi s₀, 0 ≤ 2 * C * (x * Real.exp (-θ * x)) := fun x hx => by
    have : 0 ≤ x := hs₀.trans (le_of_lt hx)
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hθt : Tendsto (fun t : ℝ => θ * t) atTop atTop := tendsto_id.const_mul_atTop hθ
    have h := (((h1.comp hθt).add (h0.comp hθt)).const_mul (-(2 * C / θ ^ 2)))
    rw [add_zero, mul_zero] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, pow_one, pow_zero, one_mul, hg]
    rw [show -(θ * t) = -θ * t by ring]
    field_simp
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  have e : ∀ t ∈ Set.Ioi s₀, ENNReal.ofReal (C * Real.exp (-θ * t)) * ENNReal.ofReal (2 * t)
      = ENNReal.ofReal (2 * C * (t * Real.exp (-θ * t))) := fun t ht => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpos)), hval]
  congr 1
  simp only [hg]
  ring

/-- The integral of `2 t` up to `a`. -/
private theorem lintegral_two_mul_Ioc {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioc 0 a, ENNReal.ofReal (2 * t) = ENNReal.ofReal (a ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ => 2 * t) (Set.Ioc 0 a) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun t ht => by
      show (0 : ℝ) ≤ 2 * t
      linarith [ht.1])),
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul, integral_id]
  congr 1
  ring

/-- **The mean square of a bounded variable with an exponential tail and a floor**
(`lintegral_sq_le_of_expTail_add`): if `X` lies in `[0, cap]` and exceeds `s ≥ s₀` with probability
at most `C e^(-θ s) + φ`, its mean square is at most
`s₀² + 2 C (s₀ / θ + 1 / θ²) e^(-θ s₀) + φ cap²`. -/
theorem lintegral_sq_le_of_expTail_add [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {cap s₀ C θ φ : ℝ} (hXc : ∀ ω, 0 ≤ X ω ∧ X ω ≤ cap) (hs₀ : 0 ≤ s₀) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hφ : 0 ≤ φ) (hcap : 0 ≤ cap)
    (htail : ∀ s, s₀ ≤ s → P {ω | s < X ω} ≤ ENNReal.ofReal (C * Real.exp (-θ * s) + φ)) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P
      ≤ ENNReal.ofReal (s₀ ^ 2 + 2 * C * (s₀ / θ + 1 / θ ^ 2) * Real.exp (-θ * s₀)
        + φ * cap ^ 2) := by
  have hsq : ∀ ω, X ω ^ 2 = ∫ t in (0 : ℝ)..X ω, 2 * t := fun ω => by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp only [hsq]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => 2 * t) P
    (Filter.Eventually.of_forall fun ω => (hXc ω).1) hX.aemeasurable
    (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => by
      have : 0 < t := ht
      linarith))]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), P {ω | t < X ω} * ENNReal.ofReal (2 * t)
      ≤ (Set.Ioc 0 s₀).indicator (fun t => ENNReal.ofReal (2 * t)) t
        + ((Set.Ioi s₀).indicator (fun t => ENNReal.ofReal (C * Real.exp (-θ * t))
            * ENNReal.ofReal (2 * t)) t
          + (Set.Ioc 0 cap).indicator (fun t => ENNReal.ofReal φ * ENNReal.ofReal (2 * t)) t) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases hts : t ≤ s₀
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 s₀ from ⟨ht0, hts⟩)]
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_left zero_le prob_le_one) zero_le
    · rw [not_le] at hts
      rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 s₀ from fun h => absurd h.2 (not_le.2 hts)),
        zero_add, Set.indicator_of_mem (show t ∈ Set.Ioi s₀ from hts)]
      by_cases htc : t ≤ cap
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 cap from ⟨ht0, htc⟩), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) hφ]
        gcongr
        exact htail t hts.le
      · have h0 : P {ω | t < X ω} = 0 := by
          rw [show {ω | t < X ω} = ∅ from Set.eq_empty_of_forall_notMem fun ω hω =>
            absurd ((hXc ω).2) (not_le.2 ((not_le.1 htc).trans hω)), measure_empty]
        rw [h0, zero_mul]
        exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
  have hm1 : Measurable fun t : ℝ => (Set.Ioc 0 s₀).indicator (fun t => ENNReal.ofReal (2 * t)) t :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (2 * t)).indicator measurableSet_Ioc
  have hm2 : Measurable fun t : ℝ => (Set.Ioi s₀).indicator (fun t =>
      ENNReal.ofReal (C * Real.exp (-θ * t)) * ENNReal.ofReal (2 * t)) t :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (C * Real.exp (-θ * t))
      * ENNReal.ofReal (2 * t)).indicator measurableSet_Ioi
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  rw [lintegral_add_left hm1, lintegral_add_left hm2, lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_two_mul_Ioc hs₀,
    lintegral_two_mul_Ioc hcap, lintegral_mul_exp_Ioi hC hθ hs₀, ← ENNReal.ofReal_mul hφ,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]

end ExpTail

section OriginTolerance

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The factor of both exponentials of `medianTail`. -/
def medianFactor (y : ℝ) (h n : ℕ) (p : ℝ) : ℝ :=
  ((1 + (y - 1) * p) * ((1 + y) / 2)) ^ n / y ^ h

/-- The rate of the exponential of `medianTail`. -/
def medianRate (y : ℝ) (n : ℕ) (q : ℝ) : ℝ := n * (2 * (y - 1) / (y + 1)) / q

/-- **The mean square of the error of a device origin** (`medianMeanSq`), cut at `cap`, from its
tail `2 medianTail` beyond `s₀`: for the rate `θ = medianRate` and
`C = 2 medianFactor exp ((θ σ)² / 2)` it is `s₀² + 2 C (s₀ / θ + 1 / θ²) exp (-θ s₀)`, plus `cap²`
times the floor `2 medianFactor exp (-n (y - 1) / (y + 1))` of the tail. -/
def medianMeanSq (y : ℝ) (h n : ℕ) (p q σ s₀ cap : ℝ) : ℝ :=
  s₀ ^ 2 + 2 * (2 * medianFactor y h n p * Real.exp ((medianRate y n q * σ) ^ 2 / 2))
      * (s₀ / medianRate y n q + 1 / medianRate y n q ^ 2) * Real.exp (-medianRate y n q * s₀)
    + 2 * medianFactor y h n p * Real.exp (-(n * (2 * (y - 1) / (y + 1)) / 2)) * cap ^ 2

private theorem two_mul_medianTail (y : ℝ) (h n : ℕ) (p q σ t : ℝ) :
    2 * medianTail y h n p q σ t
      = 2 * medianFactor y h n p * Real.exp ((medianRate y n q * σ) ^ 2 / 2)
          * Real.exp (-medianRate y n q * t)
        + 2 * medianFactor y h n p * Real.exp (-(n * (2 * (y - 1) / (y + 1)) / 2)) := by
  unfold medianTail medianFactor medianRate
  rw [mul_assoc (2 * _) (Real.exp _) (Real.exp _), ← Real.exp_add,
    show (n * (2 * (y - 1) / (y + 1)) / q * σ) ^ 2 / 2 + -(n * (2 * (y - 1) / (y + 1)) / q) * t
      = (n * (2 * (y - 1) / (y + 1)) / q * σ) ^ 2 / 2 - n * (2 * (y - 1) / (y + 1)) / q * t by ring]
  ring

private theorem medianFactor_nonneg {y p : ℝ} (hy : 1 < y) (hp : 0 ≤ p) (h n : ℕ) :
    0 ≤ medianFactor y h n p := by
  have : 0 ≤ (y - 1) * p := mul_nonneg (by linarith) hp
  unfold medianFactor
  positivity

private theorem medianRate_pos {y q : ℝ} (hy : 1 < y) (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    0 < medianRate y n q := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < 2 * (y - 1) / (y + 1) := div_pos (by linarith) (by linarith)
  unfold medianRate
  positivity

/-- **The error of a device origin is small in mean square** (`exists_deviceOrigin_tolerance`), at a
block index `idx` that the clocks fix. On a calm window (`DeviceCalm`) the pause gate accepts at
least `2 h - 1` of the newest `win` blocks, so `h` of them are a majority. Some random variable `X`
in `[0, cap]`, of mean square at most `medianMeanSq`, bounds the error of the pause-gated median on
every calm window on which it is below `cap`, up to `originDrift`. The rounding errors are drawn
afresh for every block, so their median is small; the Gaussian errors of different blocks may depend
on each other. -/
theorem exists_deviceOrigin_tolerance [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H}
    {start pre : Ω → ℕ → Time} {rep tcb : Ω → ℕ → ℝ}
    (hB : ∀ ω, DeviceBlocks m f (D ω) (Wd ω) x h₀ (start ω) (pre ω) (rep ω))
    {startM : ℕ → Draw H R → ℝ} (hsm : ∀ j, Measurable (startM j))
    (hsc : ∀ j d, startM j (clockDraw (drawClocks d)) = startM j d)
    (hstart : ∀ᵐ ω ∂P, ∀ j, start ω j = startM j (D ω)) {win h : ℕ} (hwin : 0 < win)
    {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) (hq : 0 < m.reportQuantum x)
    {tol B y s₀ cap : ℝ} (hy : 1 < y) (hs₀ : 0 ≤ s₀) (hcap : 0 ≤ cap) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω ∧ X ω ≤ cap)
      ∧ (∀ ω, X ω < cap → win ≤ idx (D ω) + 1 →
        DeviceCalm win h tol (m.devBlockSize x / m.rate) B (tcb ω)
          (fun j => GenerativeWorld.backlog ((D ω).hostPaused h₀) (pre ω j)) (idx (D ω)) →
        ∃ o, deviceOrigin? win tol (m.devBlockSize x / m.rate)
            (deviceRing (2 * win) (tcb ω) (rep ω) (idx (D ω))) = some o
          ∧ |o - (((Wd ω).clock h₀).read (start ω (idx (D ω)))
              - (idx (D ω) : ℝ) * (m.devBlockSize x / m.rate))|
            ≤ X ω + originDrift m f x win B)
      ∧ ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal (medianMeanSq y h win
          (f.reportOutlierRate x) (m.reportQuantum x) (f.reportSize x) s₀ cap) := by
  classical
  have hprob := hD.prob
  set p := f.reportOutlierRate x with hp
  have hp0 : 0 ≤ p := f.reportOutlierRate_nonneg x
  set good : ℝ → Ω → Prop := fun t ω => ∃ o, deviceOrigin? win tol (m.devBlockSize x / m.rate)
      (deviceRing (2 * win) (tcb ω) (rep ω) (idx (D ω))) = some o
    ∧ |o - (((Wd ω).clock h₀).read (start ω (idx (D ω)))
        - (idx (D ω) : ℝ) * (m.devBlockSize x / m.rate))| ≤ t + originDrift m f x win B with hgood
  set bad : ℝ → Set Ω := fun t => {ω | win ≤ idx (D ω) + 1
    ∧ DeviceCalm win h tol (m.devBlockSize x / m.rate) B (tcb ω)
      (fun j => GenerativeWorld.backlog ((D ω).hostPaused h₀) (pre ω j)) (idx (D ω))
    ∧ ¬ good t ω} with hbad
  set a : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (2 * medianTail y h win p (m.reportQuantum x)
    (f.reportSize x) t) with ha
  have hθ := medianRate_pos hy hq hwin
  have hK := medianFactor_nonneg hy hp0 h win
  have hPbad : ∀ t, P (bad t) ≤ a t := fun t => by
    have hone := fun c hc => measure_reports_exceed_index_le hD x hwin hsm hsc hidx hidxc hq
      (c := c) hc hy h t
    have hsum : P ({ω | win ≤ idx (D ω) + 1 ∧ h ≤ (Finset.univ.filter fun i : Fin win =>
          (D ω).reportOutlier x (idx (D ω) - i) ≠ 0
            ∨ t < (1 : ℝ) * ((D ω).reportError x (startM (idx (D ω) - i) (D ω))
              + (D ω).reportQuant x (idx (D ω) - i))).card}
        ∪ {ω | win ≤ idx (D ω) + 1 ∧ h ≤ (Finset.univ.filter fun i : Fin win =>
          (D ω).reportOutlier x (idx (D ω) - i) ≠ 0
            ∨ t < (-1 : ℝ) * ((D ω).reportError x (startM (idx (D ω) - i) (D ω))
              + (D ω).reportQuant x (idx (D ω) - i))).card}) ≤ a t := by
      refine (measure_union_le _ _).trans ((add_le_add (hone 1 (Or.inl rfl))
        (hone (-1) (Or.inr rfl))).trans_eq ?_)
      have hT0 : 0 ≤ medianTail y h win p (m.reportQuantum x) (f.reportSize x) t :=
        mul_nonneg hK (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
      rw [ha, ← two_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine (measure_mono_ae ?_).trans hsum
    filter_upwards [hstart] with ω hω hbadω
    obtain ⟨h1, h2, h3⟩ := hbadω
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hno
    refine h3 (deviceOrigin?_error_le_of_exceed (hW ω) (hD.shaped ω) hκ (hB ω) h2
      fun c hc => ?_)
    simp only [hω]
    rcases hc with rfl | rfl
    exacts [hno.1 h1, hno.2 h1]
  have hanti : Antitone bad := fun t t' htt ω hω => ⟨hω.1, hω.2.1, fun ⟨o, ho, he⟩ =>
    hω.2.2 ⟨o, ho, he.trans (by linarith)⟩⟩
  have haa : AntitoneOn a (Set.Ici 0) := fun t _ t' _ htt => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [two_mul_medianTail, two_mul_medianTail]
    have : Real.exp (-medianRate y win (m.reportQuantum x) * t')
        ≤ Real.exp (-medianRate y win (m.reportQuantum x) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : 0 ≤ 2 * medianFactor y h win p
        * Real.exp ((medianRate y win (m.reportQuantum x) * f.reportSize x) ^ 2 / 2) := by
      positivity
    linarith [mul_le_mul_of_nonneg_left this h2]
  obtain ⟨X, hXm, hXc, hXbad, hXt⟩ := exists_random_tolerance (P := P) hanti (fun t _ => hPbad t)
    haa hcap
  refine ⟨X, hXm, hXc, fun ω hω h1 h2 => ?_, ?_⟩
  · -- the error is at most every tolerance above `X`
    have hall : ∀ t, X ω < t → t < cap → good t ω := fun t ht htc => by
      by_contra hg
      exact hXbad ω t ht htc ⟨h1, h2, hg⟩
    obtain ⟨t, ht1, ht2⟩ := exists_between hω
    obtain ⟨o, ho, -⟩ := hall t ht1 ht2
    refine ⟨o, ho, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨t', ht1', ht2'⟩ := exists_between (lt_min hω (lt_sub_iff_add_lt.2 hlt))
    obtain ⟨o', ho', he⟩ := hall t' ht1' (ht2'.trans_le (min_le_left _ _))
    rw [ho] at ho'
    obtain rfl := Option.some.inj ho'
    have := ht2'.trans_le (min_le_right _ _)
    linarith
  · refine lintegral_sq_le_of_expTail_add hXm hXc hs₀ (by positivity) hθ (by positivity) hcap
      fun s hs => (hXt s (hs₀.trans hs)).trans_eq ?_
    rw [ha]
    dsimp only
    rw [two_mul_medianTail]

end OriginTolerance

section CaptureSpeaker

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- **The window of capture block `b` is calm** (`CaptureCalm`), for the algorithm's pause gate. -/
def CaptureCalm (m : Told H R) (w : World H R) (d : Draw H R) (win h : ℕ) (B : ℝ) (b : ℕ) : Prop :=
  DeviceCalm win h (gateTol (ToldConfig.ofTold m).rateBound win (ToldConfig.ofTold m).blockDur)
    (ToldConfig.ofTold m).blockDur B (fun b => (w.clock m.sender).read (w.source.handed b))
    (fun j => GenerativeWorld.backlog (d.hostPaused m.sender) (capturePrePauseTime w d j)) b

/-- **The window of playback block `b` of speaker `r` is calm** (`SpeakerCalm`). -/
def SpeakerCalm {d : Draw H R} {w : World H R} (hw : Devices m f d w) (r : Fin R) (win h : ℕ)
    (B : ℝ) (b : ℕ) : Prop :=
  DeviceCalm win h
    (gateTol (ToldConfig.ofTold m).rateBound win ((ToldConfig.ofTold m).outBlockDur r))
    ((ToldConfig.ofTold m).outBlockDur r) B
    (fun b => (w.clock (m.host r)).read ((w.speaker r).asked b))
    (fun j => GenerativeWorld.backlog (d.hostPaused (m.host r)) (speakerPrePauseTime hw r j)) b

/-- **The capture origin is accurate in mean square** (`exists_captureOrigin_tolerance`): at a block
index that the clocks fix, on a calm window, its error is at most `originDrift` plus a random
variable of mean square at most `medianMeanSq`, on the outcomes where this is below its cap. -/
theorem exists_captureOrigin_tolerance [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {win h : ℕ} (hwin : 0 < win) {idx : Draw H R → ℕ}
    (hidx : Measurable idx) (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d)
    (hq : 0 < m.reportQuantum none) {B y s₀ cap : ℝ} (hy : 1 < y) (hs₀ : 0 ≤ s₀) (hcap : 0 ≤ cap) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω ∧ X ω ≤ cap)
      ∧ (∀ ω, X ω < cap → win ≤ idx (D ω) + 1 → CaptureCalm m (Wd ω) (D ω) win h B (idx (D ω)) →
        CaptureOrigin m (Wd ω) win (X ω + originDrift m f none win B) (idx (D ω)))
      ∧ ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal (medianMeanSq y h win
          (f.reportOutlierRate none) (m.reportQuantum none) (f.reportSize none) s₀ cap) := by
  unfold CaptureCalm CaptureOrigin
  rw [blockDur_ofTold]
  refine exists_deviceOrigin_tolerance hD hW hκ (h₀ := m.sender)
    (start := fun ω b => (Wd ω).source.capture ((Wd ω).source.first b))
    (tcb := fun ω b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
    (fun ω => (hW ω).sender_eq ▸ deviceBlocks_capture (hW ω))
    (startM := fun j d => d.captureAtM f (j * m.devBlockSize none))
    (fun j => measurable_captureAtM f _) (fun j d => captureAtM_clockDraw d _) ?_ hwin hidx hidxc
    hq hy hs₀ hcap
  filter_upwards [hD.ae_regular] with ω hω j
  rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hω]

/-- **The playback origin of a speaker is accurate in mean square**
(`exists_speakerOrigin_tolerance`), as `exists_captureOrigin_tolerance`. -/
theorem exists_speakerOrigin_tolerance [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {win h : ℕ} (hwin : 0 < win) (r : Fin R)
    {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d)
    (hq : 0 < m.reportQuantum (some (m.device r))) {B y s₀ cap : ℝ} (hy : 1 < y) (hs₀ : 0 ≤ s₀)
    (hcap : 0 ≤ cap) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω ∧ X ω ≤ cap)
      ∧ (∀ ω, X ω < cap → win ≤ idx (D ω) + 1 → SpeakerCalm (hW ω) r win h B (idx (D ω)) →
        SpeakerOrigin m (Wd ω) win r (X ω + originDrift m f (some (m.device r)) win B)
          (idx (D ω)))
      ∧ ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal (medianMeanSq y h win
          (f.reportOutlierRate (some (m.device r))) (m.reportQuantum (some (m.device r)))
          (f.reportSize (some (m.device r))) s₀ cap) := by
  unfold SpeakerCalm SpeakerOrigin
  rw [outBlockDur_ofTold]
  refine exists_deviceOrigin_tolerance hD hW hκ (h₀ := m.host r)
    (start := fun ω b => ((Wd ω).speaker r).out (((Wd ω).speaker r).first b))
    (pre := fun ω => speakerPrePauseTime (hW ω) r)
    (tcb := fun ω b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
    (fun ω => congrFun (hW ω).host_eq r ▸ deviceBlocks_speaker (hW ω) r)
    (startM := fun j d => d.outAtM f r (j * m.devBlockSize (some (m.device r))))
    (fun j => measurable_outAtM f r _) (fun j d => outAtM_clockDraw d r _) ?_ hwin hidx hidxc
    hq hy hs₀ hcap
  filter_upwards [hD.ae_regular] with ω hω j
  rw [(hW ω).speaker_first, out_eq_outAtM_of_devices (hW ω) hω]

end CaptureSpeaker

section QuietWindows

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **No pause and no late callback make a window calm, without backlog** (`calm_of_quiet`). Let the
callback jitter of every block `b'` up to `b` be at most `δf`, plus the gaps `blockGapLo` between
`b'` and the window, for an admissible `δf`; let the host's pauses not grow between the due times of
blocks `b - 2 win` and `b + 1`, and let there be no pause backlog at the first. Then the window is
calm with backlog bound zero, for all its blocks but `h`. -/
theorem DeviceCallbacks.calm_of_quiet (hw : Devices m f d w) (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H} {fin pre : ℕ → Time}
    {tcb : ℕ → ℝ} (hC : DeviceCallbacks m f d w x h₀ fin pre tcb) {win h b : ℕ} {δf : ℝ}
    (hδ : (1 + (Real.exp m.clockTolerance - 1)) * δf ≤ (m.devBlockSize x / m.rate : ℝ) / 2)
    (hh : 2 * (h - 1) < win) (hb : 2 * win ≤ b)
    (hjit : ∀ b' ≤ b, d.deviceJitter x b' ≤ δf + ((b - 2 * win + 1 - b' : ℕ) : ℝ) * blockGapLo m x)
    (hflat : d.hostPaused h₀ (fin (b + 1)) = d.hostPaused h₀ (fin (b - 2 * win)))
    (hzero : GenerativeWorld.backlog (d.hostPaused h₀) (fin (b - 2 * win)) ≤ 0) :
    DeviceCalm win h (gateTol (ToldConfig.ofTold m).rateBound win (m.devBlockSize x / m.rate))
      (m.devBlockSize x / m.rate) 0 tcb
      (fun j => GenerativeWorld.backlog (d.hostPaused h₀) (pre j)) b := by
  classical
  have hs := blockGapLo_pos m x
  have hκ0 : 0 ≤ Real.exp m.clockTolerance - 1 := by
    linarith [Real.add_one_le_exp m.clockTolerance, m.clockTolerance_nonneg]
  have hmono : Monotone (d.hostPaused h₀) := hd.hostPaused_monotone h₀
  have hfin : ∀ {i j : ℕ}, i ≤ j → ((j : ℝ) - i) * blockGapLo m x ≤ fin j - fin i := fun hij =>
    (hC.fin_sub_bounds hd hκ hij).1
  have hfinm : ∀ {i j : ℕ}, i ≤ j → fin i ≤ fin j := fun {i j} hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have := hfin hij
    nlinarith
  have hδgap : δf ≤ blockGapLo m x := by
    have hD : (0 : ℝ) ≤ m.devBlockSize x / m.rate :=
      div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
    unfold blockGapLo
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hnot : ∀ i ≤ 2 * win, ¬ 0 < d.hostPaused h₀ (fin (b - 2 * win + (i + 1)))
      - d.hostPaused h₀ (fin (b - 2 * win + i)) := fun i hi h0 => by
    have h1 := hmono (hfinm (show b - 2 * win ≤ b - 2 * win + i by omega))
    have h2 := hmono (hfinm (show b - 2 * win + (i + 1) ≤ b + 1 by omega))
    linarith
  have hcalm := hC.calm_of_counts hw hd hκ (win := win) (h := h) (spill := 0) (nLate := 1)
    (nPause := 1) (work := 0) (le_gateTol_ofTold m hδ) (by omega) hδgap
    (fun b' hb' => by simpa using hjit b' hb')
    (by
      rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hlt
      have hi' := Finset.mem_range.1 hi
      have h1 := hjit (b - i) (by omega)
      rw [show b - 2 * win + 1 - (b - i) = 0 by omega, Nat.cast_zero, zero_mul, add_zero] at h1
      linarith)
    (by
      rw [Nat.lt_one_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i hi => hnot i (by have := Finset.mem_range.1 hi; omega))
    (by
      rw [show b - 2 * win + (2 * win + 1) = b + 1 by omega, hflat, sub_self, add_zero]
      exact hzero)
    (by
      have : ((2 * (h - 1) : ℕ) : ℝ) < win := by exact_mod_cast hh
      push_cast at this
      norm_num
      linarith)
  refine ⟨hcalm.1, fun j hj => ?_⟩
  have hj' := mem_lastBlocks.1 (List.mem_of_mem_filter hj)
  -- the callback of `j` is due and handled within the stretch without pauses
  have hpre1 : fin j ≤ pre j := by
    rw [hC.pre_eq j]
    refine le_trans ?_ (le_fifoMax _ j)
    linarith [hd.deviceJitter_nonneg x j]
  have hpre2 : pre j ≤ fin (b + 1) := by
    rw [hC.pre_eq j]
    refine Finset.sup'_le _ _ fun b' hb' => ?_
    have hb'j : b' ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb')
    have h1 := hjit b' (by omega)
    have h3 := hfin (show j ≤ b + 1 by omega)
    have h4 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) - j := by
      have : ((j + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ b + 1)
      push_cast at this ⊢
      linarith
    rcases le_total b' (b - 2 * win) with hle | hle
    · have h2 := hfin (show b' ≤ b - 2 * win + 1 by omega)
      rw [Nat.cast_sub (show b' ≤ b - 2 * win + 1 by omega)] at h1
      have h5 := hfinm (show b - 2 * win + 1 ≤ j by omega)
      nlinarith
    · have h2 := hfinm hb'j
      have : b - 2 * win + 1 - b' ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul, add_zero] at h1
        nlinarith
      · rw [h0, Nat.cast_one, one_mul] at h1
        have h6 := hfin (show b' ≤ j by omega)
        have h7 : b' + 1 ≤ j := by omega
        have h8 : (1 : ℝ) ≤ (j : ℝ) - b' := by
          have : ((b' + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h7
          push_cast at this
          linarith
        nlinarith
  have hbl := backlog_eq_zero_of_quiet hmono (t := fin (b - 2 * win))
    (Δ := pre j - fin (b - 2 * win))
    (by linarith [hfinm (show b - 2 * win ≤ j by omega)])
    (hzero.trans (by linarith [hfinm (show b - 2 * win ≤ j by omega)]))
    (by
      rw [add_sub_cancel]
      refine le_antisymm ?_ (hmono ((hfinm (show b - 2 * win ≤ j by omega)).trans hpre1))
      exact (hmono hpre2).trans hflat.le)
  rw [add_sub_cancel] at hbl
  exact hbl.le

end QuietWindows

section QuietFail

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- **The probability that a window of a device is not quiet, bounded** (`quietWindowFail`), for
clean callback jitters of at most `δf`: the probability of a larger jitter in one of the newest
`2 win` blocks, the mean excess of a jitter over `δf` in gaps between callbacks for the older ones,
the probability of a pause in the `2 win + 1` gaps of the window, and the pause load of the host. -/
def quietWindowFail (f : Member m) (x : Option (Fin R)) (h₀ : H) (win : ℕ) (δf : ℝ) : ℝ≥0∞ :=
  ((2 * win : ℕ) * f.deviceJitterLaw x (Set.Ioi δf)
      + ∫⁻ y, ENNReal.ofReal ((y - δf) / blockGapLo m x) ∂(f.deviceJitterLaw x))
    + (ENNReal.ofReal (1 - Real.exp (-(f.hostPauseRate h₀ * ((2 * win + 1 : ℕ) * blockGapHi m x))))
      + ENNReal.ofReal (f.hostPauseRate h₀) * ∫⁻ y, ENNReal.ofReal y ∂(f.hostPauseLength h₀))

/-- The jitters that make a window unquiet, at block `b`. -/
private def jitterLate (m : Told H R) (x : Option (Fin R)) (win : ℕ) (δf : ℝ) (b : ℕ) :
    Set (ℕ → ℝ) :=
  {_g | 2 * win ≤ b} ∩ {g | ¬ ∀ b' ≤ b, g b'
    ≤ δf + ((b - 2 * win + 1 - b' : ℕ) : ℝ) * blockGapLo m x}

private theorem measurableSet_jitterLate (x : Option (Fin R)) (win : ℕ) (δf : ℝ) (b : ℕ) :
    MeasurableSet (jitterLate m x win δf b) := by
  refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.compl (s := {g : ℕ → ℝ |
    ∀ b' ≤ b, g b' ≤ δf + ((b - 2 * win + 1 - b' : ℕ) : ℝ) * blockGapLo m x}) ?_)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun b' => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply b') measurable_const

private theorem measure_jitterLate_le (hD : Prior m f P D) (x : Option (Fin R)) (win : ℕ) (δf : ℝ)
    (b : ℕ) :
    P {ω | (D ω).deviceJitter x ∈ jitterLate m x win δf b}
      ≤ (2 * win : ℕ) * f.deviceJitterLaw x (Set.Ioi δf)
        + ∫⁻ y, ENNReal.ofReal ((y - δf) / blockGapLo m x) ∂(f.deviceJitterLaw x) := by
  have _ := f.deviceJitterLaw_prob x
  have hY := hD.deviceJitter_law x
  have hone : ∀ (b' : ℕ) (c : ℝ), P {ω | c < (D ω).deviceJitter x b'}
      = f.deviceJitterLaw x (Set.Ioi c) := fun b' c => by
    show P ((fun ω => (D ω).deviceJitter x) ⁻¹' ((fun g : ℕ → ℝ => g b') ⁻¹' Set.Ioi c)) = _
    rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable
      (measurable_pi_apply b' measurableSet_Ioi), hY.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw x) b').measure_preimage
        measurableSet_Ioi.nullMeasurableSet]
  set F : ℕ → ℝ≥0∞ := fun i => f.deviceJitterLaw x
    (Set.Ioi (δf + ((i + 1 - 2 * win : ℕ) : ℝ) * blockGapLo m x)) with hF
  have hsub : {ω | (D ω).deviceJitter x ∈ jitterLate m x win δf b} ⊆ ⋃ i ∈ Finset.range (b + 1),
      {ω | δf + ((i + 1 - 2 * win : ℕ) : ℝ) * blockGapLo m x < (D ω).deviceJitter x (b - i)} := by
    rintro ω ⟨hb, hω⟩
    have hb' : 2 * win ≤ b := hb
    have hω' : ¬ ∀ b' ≤ b, (D ω).deviceJitter x b'
      ≤ δf + ((b - 2 * win + 1 - b' : ℕ) : ℝ) * blockGapLo m x := hω
    simp only [not_forall, not_le] at hω'
    obtain ⟨b', hle, hlt⟩ := hω'
    refine Set.mem_iUnion₂.2 ⟨b - b', Finset.mem_range.2 (by omega), ?_⟩
    show _ < (D ω).deviceJitter x (b - (b - b'))
    rwa [show b - (b - b') = b' by omega,
      show b - b' + 1 - 2 * win = b - 2 * win + 1 - b' by omega]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [hone]
  refine (sum_le_tsum (f := F) (Finset.range (b + 1))).trans ?_
  rw [← (CompleteLattice.summable (f := fun n => F (n + 2 * win))).sum_add_tsum_nat_add']
  refine add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_)
    (tsum_measure_Ioi_le (f.deviceJitterLaw x) δf (blockGapLo_pos m x)))
  · rw [Finset.sum_congr rfl fun i hi => (by
      simp only [hF]
      rw [show i + 1 - 2 * win = 0 by have := Finset.mem_range.1 hi; omega, Nat.cast_zero,
        zero_mul, add_zero] : F i = f.deviceJitterLaw x (Set.Ioi δf)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  · refine tsum_congr fun k => ?_
    simp only [hF]
    rw [show k + 2 * win + 1 - 2 * win = k + 1 by omega]

/-- The backlog of a nondecreasing right-continuous path is its measurable version. -/
private theorem backlog_eq_backlogM_path {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : Time) :
    GenerativeWorld.backlog X t = backlogM X t := by
  by_cases hbdd : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · exact (backlogM_eq hmono hright (isLUB_csSup ⟨0, t, le_rfl, by simp⟩ hbdd)).symm
  · have hnbdd : ¬ BddAbove
        (Set.range fun q : {q : ℚ // 0 ≤ q} => X t - X (t - (q : ℚ)) - (q : ℚ)) := by
      rintro ⟨M, hM⟩; apply hbdd; refine ⟨M + 1, ?_⟩
      rintro x ⟨s, hst, rfl⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + 1 by linarith)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (sub_nonneg.mpr hst).trans hq1.le
      have hle : X t - X (t - (q : ℚ)) - (q : ℚ) ≤ M := hM ⟨⟨q, hq0⟩, rfl⟩
      have hXm : X (t - (q : ℚ)) ≤ X s := hmono (by linarith)
      linarith
    unfold GenerativeWorld.backlog
    rw [Real.sSup_of_not_bddAbove hbdd, backlogM_eq_iSup hright, Real.iSup_of_not_bddAbove hnbdd]

/-- The times at most `L` apart, and the pause paths that grow between them or have a backlog at the
first. -/
private def pausedStretches (L : ℝ) : Set ((ℝ × ℝ) × (ℝ → ℝ)) :=
  {p | p.1.1 ≤ p.1.2 ∧ p.1.2 - p.1.1 ≤ L}
    ∩ ({p | 0 < valueAfter p.2 p.1.2 - valueAfter p.2 p.1.1} ∪ {p | 0 < backlogM p.2 p.1.1})

private theorem measurableSet_pausedStretches (L : ℝ) : MeasurableSet (pausedStretches L) := by
  have h11 : Measurable fun p : (ℝ × ℝ) × (ℝ → ℝ) => p.1.1 := measurable_fst.fst
  have h12 : Measurable fun p : (ℝ × ℝ) × (ℝ → ℝ) => p.1.2 := measurable_fst.snd
  have v1 := measurable_valueAfter_comp (measurable_snd (α := ℝ × ℝ) (β := ℝ → ℝ)) h11
  have v2 := measurable_valueAfter_comp (measurable_snd (α := ℝ × ℝ) (β := ℝ → ℝ)) h12
  exact ((measurableSet_le h11 h12).inter (measurableSet_le (h12.sub h11) measurable_const)).inter
    ((measurableSet_lt measurable_const (v2.sub v1)).union
      (measurableSet_lt measurable_const (Measurable.comp (g := fun p : (ℝ → ℝ) × ℝ =>
        backlogM p.1 p.2) (f := fun p : (ℝ × ℝ) × (ℝ → ℝ) => (p.2, p.1.1)) measurable_backlogM
          (measurable_snd.prodMk h11))))

/-- **A host is rarely paused in a stretch that the clocks fix** (`pause_stretch_fail_le`): between
the times `t₁` and `t₂`, at most `L` apart, the host's pauses grow, or a backlog is left at `t₁`,
with probability at most that of a new pause in a time `L` plus the pause load of the host. -/
theorem pause_stretch_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D) (h₀ : H)
    {t₁ t₂ : Draw H R → ℝ} (h1m : Measurable t₁) (h2m : Measurable t₂)
    (h1c : ∀ d, t₁ (clockDraw (drawClocks d)) = t₁ d)
    (h2c : ∀ d, t₂ (clockDraw (drawClocks d)) = t₂ d) {L : ℝ}
    (hL : ∀ᵐ ω ∂P, t₁ (D ω) ≤ t₂ (D ω) ∧ t₂ (D ω) - t₁ (D ω) ≤ L) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength h₀) θ M) (hstab : f.hostPauseRate h₀ * (M - 1) ≤ θ) :
    P {ω | ¬ ((D ω).hostPaused h₀ (t₂ (D ω)) = (D ω).hostPaused h₀ (t₁ (D ω))
        ∧ GenerativeWorld.backlog ((D ω).hostPaused h₀) (t₁ (D ω)) ≤ 0)}
      ≤ ENNReal.ofReal (1 - Real.exp (-(f.hostPauseRate h₀ * L)))
        + ENNReal.ofReal (f.hostPauseRate h₀) * ∫⁻ y, ENNReal.ofReal y ∂(f.hostPauseLength h₀) := by
  have hprob := hD.prob
  have hDm := hD.aemeasurable
  have hX := streaming_hostPaused_episode hD h₀
  set Sp : Set ((ℝ × ℝ) × (ℝ → ℝ)) := pausedStretches L with hSp
  have hSpm : MeasurableSet Sp := measurableSet_pausedStretches L
  have hval : ∀ ω t, valueAfter ((D ω).hostPaused h₀) t = (D ω).hostPaused h₀ t :=
    fun ω t => valueAfter_eq (hX.rightContinuous ω t)
  have hrate := hX.rate_nonneg
  have hfix : ∀ t : ℝ × ℝ, P {ω | (t, (hDm.mk D ω).hostPaused h₀) ∈ Sp}
      ≤ ENNReal.ofReal (1 - Real.exp (-(f.hostPauseRate h₀ * L)))
        + ENNReal.ofReal (f.hostPauseRate h₀) * ∫⁻ y, ENNReal.ofReal y ∂(f.hostPauseLength h₀) := by
    rintro ⟨s₁, s₂⟩
    by_cases ht : s₁ ≤ s₂ ∧ s₂ - s₁ ≤ L
    swap
    · rw [Set.eq_empty_of_forall_notMem (s := {ω | ((s₁, s₂), (hDm.mk D ω).hostPaused h₀) ∈ Sp})
        fun ω hω => ht hω.1, measure_empty]
      exact zero_le
    refine (measure_mono_ae (t := {ω | 0 < (D ω).hostPaused h₀ (s₁ + (s₂ - s₁))
        - (D ω).hostPaused h₀ s₁} ∪ {ω | 0 < backlogM ((D ω).hostPaused h₀) s₁}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · filter_upwards [hDm.ae_eq_mk] with ω hω hb
      rcases hb.2 with h1 | h1
      · left
        have h2 : 0 < valueAfter ((hDm.mk D ω).hostPaused h₀) s₂
          - valueAfter ((hDm.mk D ω).hostPaused h₀) s₁ := h1
        rw [← hω, hval, hval] at h2
        show 0 < _
        rwa [add_sub_cancel]
      · right
        have h2 : 0 < backlogM ((hDm.mk D ω).hostPaused h₀) s₁ := h1
        rwa [← hω] at h2
    · refine (measure_increment_pos_le hX s₁ (sub_nonneg.2 ht.1)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have := mul_le_mul_of_nonneg_left ht.2 hrate
      have := Real.exp_le_exp.2 (neg_le_neg this)
      linarith
    · exact measure_backlogM_pos_le_load hX hsub hstab s₁
  have hτ : Measurable fun d : Draw H R => (t₁ d, t₂ d) := h1m.prodMk h2m
  refine (measure_mono_ae ?_).trans (measure_mem_le_of_indepFun
    (hτ.comp hDm.measurable_mk).aemeasurable
    (((measurable_pi_apply h₀).comp measurable_draw_hostPaused).comp
      hDm.measurable_mk).aemeasurable
    (indepFun_clocks_part hD hDm.measurable_mk hDm.ae_eq_mk (p := .hostPaused h₀) (fun h => h) hτ
      fun d => by rw [h1c, h2c]) hSpm hfix)
  filter_upwards [hL, hDm.ae_eq_mk] with ω hω hmk hbad
  show ((t₁ (hDm.mk D ω), t₂ (hDm.mk D ω)), (hDm.mk D ω).hostPaused h₀) ∈ Sp
  rw [← hmk]
  refine ⟨hω, ?_⟩
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have h1' : ¬ 0 < valueAfter ((D ω).hostPaused h₀) (t₂ (D ω))
    - valueAfter ((D ω).hostPaused h₀) (t₁ (D ω)) := h1
  have h2' : ¬ 0 < backlogM ((D ω).hostPaused h₀) (t₁ (D ω)) := h2
  rw [hval, hval, not_lt] at h1'
  refine hbad ⟨le_antisymm (sub_nonpos.1 h1') (hX.monotone ω hω.1), ?_⟩
  rw [backlog_eq_backlogM_path (hX.monotone ω) (hX.rightContinuous ω)]
  exact not_lt.1 h2'

/-- **A window of a device is rarely not calm** (`quiet_window_fail_le`), at a block index `idx`
that the clocks fix, for a device whose callbacks are due at measurable functions of the clocks:
with backlog bound zero and for every `h` with `2 (h - 1) < win`, with probability at most
`quietWindowFail`. -/
theorem quiet_window_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H}
    {fin pre : Ω → ℕ → Time} {tcb : Ω → ℕ → ℝ}
    (hC : ∀ ω, DeviceCallbacks m f (D ω) (Wd ω) x h₀ (fin ω) (pre ω) (tcb ω))
    {finM : ℕ → Draw H R → ℝ} (hfm : ∀ j, Measurable (finM j))
    (hfc : ∀ j d, finM j (clockDraw (drawClocks d)) = finM j d)
    (hfin : ∀ᵐ ω ∂P, ∀ j, fin ω j = finM j (D ω)) {win h : ℕ} {δf : ℝ}
    (hδ : (1 + (Real.exp m.clockTolerance - 1)) * δf ≤ (m.devBlockSize x / m.rate : ℝ) / 2)
    (hh : 2 * (h - 1) < win) {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength h₀) θ M) (hstab : f.hostPauseRate h₀ * (M - 1) ≤ θ) :
    P {ω | 2 * win ≤ idx (D ω) ∧ ¬ DeviceCalm win h
        (gateTol (ToldConfig.ofTold m).rateBound win (m.devBlockSize x / m.rate))
        (m.devBlockSize x / m.rate) 0 (tcb ω)
        (fun j => GenerativeWorld.backlog ((D ω).hostPaused h₀) (pre ω j)) (idx (D ω))}
      ≤ quietWindowFail f x h₀ win δf := by
  have hprob := hD.prob
  have hDm := hD.aemeasurable
  -- the jitters
  have hj : P {ω | (hDm.mk D ω).deviceJitter x ∈ jitterLate m x win δf (idx (hDm.mk D ω))} ≤ _ :=
    measure_mem_le_of_indepFun (S := {p : ℕ × (ℕ → ℝ) | p.2 ∈ jitterLate m x win δf p.1})
      (hidx.comp hDm.measurable_mk).aemeasurable
      (((measurable_pi_apply x).comp measurable_draw_deviceJitter).comp
        hDm.measurable_mk).aemeasurable
      (indepFun_clocks_part hD hDm.measurable_mk hDm.ae_eq_mk (p := .deviceJitter x) (fun h => h)
        hidx hidxc)
      (by
        have he : {p : ℕ × (ℕ → ℝ) | p.2 ∈ jitterLate m x win δf p.1}
            = ⋃ b, {b} ×ˢ jitterLate m x win δf b := by
          ext ⟨b, y⟩
          simp
        rw [he]
        exact MeasurableSet.iUnion fun b =>
          (measurableSet_singleton b).prod (measurableSet_jitterLate x win δf b))
      fun b => (measure_mono_ae (by
        filter_upwards [hDm.ae_eq_mk] with ω hω hb
        show (D ω).deviceJitter x ∈ jitterLate m x win δf b
        rw [hω]
        exact hb)).trans (measure_jitterLate_le hD x win δf b)
  -- the pauses, between two blocks, or at one time when the index is small
  have hat : ∀ {g : ℕ → ℕ}, Measurable fun d => finM (g (idx d)) d := fun {g} => by
    have h1 : Measurable fun p : Draw H R × ℕ => finM p.2 p.1 :=
      measurable_from_prod_countable_left fun j => hfm j
    exact h1.comp (measurable_id.prodMk ((Measurable.of_discrete (f := g)).comp hidx))
  have hgap := blockGapLo_pos m x
  have hgapH : 0 ≤ blockGapHi m x := div_nonneg
    (div_nonneg (Nat.cast_nonneg _) m.rate_pos.le) (by linarith)
  have hp := pause_stretch_fail_le hD h₀ (t₁ := fun d => finM (idx d - 2 * win) d)
    (t₂ := fun d => finM ((idx d - 2 * win) + (2 * win + 1)) d)
    (hat (g := fun n => n - 2 * win)) (hat (g := fun n => n - 2 * win + (2 * win + 1)))
    (fun d => by rw [hidxc, hfc]) (fun d => by rw [hidxc, hfc])
    (L := (2 * win + 1 : ℕ) * blockGapHi m x) (by
      filter_upwards [hfin] with ω hω
      have hs := (hC ω).fin_sub_bounds (hD.shaped ω) hκ
        (show idx (D ω) - 2 * win ≤ idx (D ω) - 2 * win + (2 * win + 1) by omega)
      rw [hω, hω, show (((idx (D ω) - 2 * win + (2 * win + 1) : ℕ) : ℝ)
        - ((idx (D ω) - 2 * win : ℕ) : ℝ)) = ((2 * win + 1 : ℕ) : ℝ) by push_cast; ring] at hs
      have : 0 ≤ ((2 * win + 1 : ℕ) : ℝ) * blockGapLo m x := by positivity
      exact ⟨by linarith [hs.1], hs.2⟩) hsub hstab
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add hj hp))
  filter_upwards [hfin, hDm.ae_eq_mk] with ω hω hmk hbad
  by_contra hno
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, ← hmk] at hno
  obtain ⟨h1, h2, h3⟩ := hno
  obtain ⟨hb, hcalm⟩ := hbad
  have hjit : ∀ b' ≤ idx (D ω), (D ω).deviceJitter x b'
      ≤ δf + ((idx (D ω) - 2 * win + 1 - b' : ℕ) : ℝ) * blockGapLo m x := by
    by_contra hc
    exact h1 ⟨hb, hc⟩
  rw [show idx (D ω) - 2 * win + (2 * win + 1) = idx (D ω) + 1 by omega] at h2
  rw [← hω, ← hω] at h2
  rw [← hω] at h3
  exact hcalm ((hC ω).calm_of_quiet (hW ω) (hD.shaped ω) hκ hδ hh hb hjit h2 h3)

end QuietFail

section CalmRarely

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- **The capture window is rarely not calm** (`streaming_captureCalm_fail_le`), without pause
backlog, at a block index that the clocks fix: with probability at most `quietWindowFail`. -/
theorem streaming_captureCalm_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {win h : ℕ} {δf : ℝ}
    (hδ : (1 + (Real.exp m.clockTolerance - 1)) * δf ≤ (m.devBlockSize none / m.rate : ℝ) / 2)
    (hh : 2 * (h - 1) < win) {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength m.sender) θ M)
    (hstab : f.hostPauseRate m.sender * (M - 1) ≤ θ) :
    P {ω | 2 * win ≤ idx (D ω) ∧ ¬ CaptureCalm m (Wd ω) (D ω) win h 0 (idx (D ω))}
      ≤ quietWindowFail f none m.sender win δf := by
  unfold CaptureCalm
  rw [blockDur_ofTold]
  refine quiet_window_fail_le hD hW hκ
    (fin := fun ω b => (Wd ω).source.capture ((Wd ω).source.first (b + 1) - 1))
    (fun ω => (hW ω).sender_eq ▸ deviceCallbacks_capture (hW ω))
    (finM := fun j d => d.captureAtM f ((j + 1) * m.devBlockSize none - 1))
    (fun j => measurable_captureAtM f _) (fun j d => captureAtM_clockDraw d _) ?_ hδ hh hidx hidxc
    hsub hstab
  filter_upwards [hD.ae_regular] with ω hω j
  rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hω]

/-- The time at which the device asks for block `b` of speaker `r`, as a measurable function of the
draw. -/
private def requestAtM (f : Member m) (r : Fin R) (b : ℕ) (d : Draw H R) : Time :=
  invMonoM (d.deviceReadingM f (some (m.device r)))
    (d.deviceReadingAtM f (some (m.device r))
      (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
      + (((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r))

private theorem measurable_requestAtM (f : Member m) (r : Fin R) (b : ℕ) :
    Measurable (requestAtM f r b) :=
  measurable_invMonoM (fun q => measurable_deviceReadingM f (some (m.device r)) q)
    ((measurable_deviceReadingAtM f (some (m.device r))
      (measurable_timeOfM f (m.host r) measurable_const)).add measurable_const)

/-- On a regular draw the callbacks of a speaker are due at the request times of the draw. -/
private theorem speaker_due_eq {d : Draw H R} {w : World H R} (hw : Devices m f d w)
    (hd : d.Regular f) (r : Fin R) (b : ℕ) :
    (hw.speaker_asked r b).choose b = requestAtM f r b d := by
  have hreq : requestAtM f r b d = d.requestAt f r b := by
    unfold requestAtM Draw.requestAt Draw.deviceTime
    have hF : d.deviceReadingM f (some (m.device r))
        = clockAdvance (d.deviceLogRateAt f (some (m.device r))) :=
      funext fun t => Draw.deviceReadingM_eq hd (some (m.device r)) t
    rw [hF, Draw.timeOfM_eq hd (m.host r) (f.speakerStart (m.device r)),
      Draw.deviceReadingAtM_eq hd (some (m.device r))]
    exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous (some (m.device r))))
      (clockAdvance_clockAdvanceTime (clockAdvance_surjective
        (hd.device_continuous (some (m.device r))) (hd.device_top (some (m.device r)))
        (hd.device_bot (some (m.device r)))) _)
  rw [hreq]
  apply (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
  have h1 := (hw.speaker_asked r b).choose_spec.1 b le_rfl
  rw [hw.speaker_first r b, devices_out_eq_outAt hw hd r] at h1
  have h2 : d.deviceReading f (some (m.device r))
        (d.outAt f r (b * m.devBlockSize (some (m.device r))))
      - d.deviceReading f (some (m.device r)) (d.requestAt f r b) = m.speakerLead r := by
    unfold Draw.outAt Draw.requestAt
    rw [hd.reading_deviceTime, hd.reading_deviceTime]
    ring
  rw [Draw.deviceReading_eq, Draw.deviceReading_eq] at h1 h2
  linarith

/-- **The playback window of a speaker is rarely not calm** (`streaming_speakerCalm_fail_le`), as
`streaming_captureCalm_fail_le`. -/
theorem streaming_speakerCalm_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R) {win h : ℕ} {δf : ℝ}
    (hδ : (1 + (Real.exp m.clockTolerance - 1)) * δf
      ≤ (m.devBlockSize (some (m.device r)) / m.rate : ℝ) / 2)
    (hh : 2 * (h - 1) < win) {idx : Draw H R → ℕ} (hidx : Measurable idx)
    (hidxc : ∀ d, idx (clockDraw (drawClocks d)) = idx d) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength (m.host r)) θ M)
    (hstab : f.hostPauseRate (m.host r) * (M - 1) ≤ θ) :
    P {ω | 2 * win ≤ idx (D ω) ∧ ¬ SpeakerCalm (hW ω) r win h 0 (idx (D ω))}
      ≤ quietWindowFail f (some (m.device r)) (m.host r) win δf := by
  unfold SpeakerCalm
  rw [outBlockDur_ofTold]
  refine quiet_window_fail_le hD hW hκ (x := some (m.device r)) (h₀ := m.host r)
    (fin := fun ω b => ((hW ω).speaker_asked r b).choose b)
    (pre := fun ω => speakerPrePauseTime (hW ω) r)
    (tcb := fun ω b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
    (fun ω => congrFun (hW ω).host_eq r ▸ deviceCallbacks_speaker (hW ω) (hD.shaped ω) r)
    (finM := fun j => requestAtM f r j) (fun j => measurable_requestAtM f r j) (fun j d => rfl) ?_
    hδ hh hidx hidxc hsub hstab
  filter_upwards [hD.ae_regular] with ω hω j
  exact speaker_due_eq (hW ω) hω r j

end CalmRarely

section DeviceNumbers

private theorem exp_pow_rat (n k : ℕ) (hn : n ≠ 0) : Real.exp (k / n) ^ n = Real.exp 1 ^ k := by
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  congr 1
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- Four exponentials. -/
private theorem exp_bounds : Real.exp (23 / 20) ≤ 3.16 ∧ 13.46 ≤ Real.exp (13 / 5)
    ∧ 24.5 ≤ Real.exp (16 / 5) ∧ 1808 ≤ Real.exp (15 / 2) := by
  have hl := Real.exp_one_gt_d9
  have hu := Real.exp_one_lt_d9
  have low : ∀ (a : ℝ) (n k : ℕ), n ≠ 0 → a ^ n ≤ (2.7182818283 : ℝ) ^ k →
      a ≤ Real.exp (k / n) := fun a n k hn h => by
    by_contra hlt
    have h3 := pow_lt_pow_left₀ (not_le.1 hlt) (Real.exp_pos _).le hn
    rw [exp_pow_rat n k hn] at h3
    linarith [pow_le_pow_left₀ (by norm_num) hl.le k]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hlt
    have h3 := pow_lt_pow_left₀ (not_le.1 hlt) (by norm_num) (show 20 ≠ 0 by norm_num)
    have e : Real.exp (23 / 20) ^ 20 = Real.exp 1 ^ 23 := by
      exact_mod_cast exp_pow_rat 20 23 (by norm_num)
    rw [e] at h3
    have := pow_le_pow_left₀ (Real.exp_pos 1).le hu.le 23
    norm_num at h3 this
    linarith
  · exact_mod_cast low 13.46 5 13 (by norm_num) (by norm_num)
  · exact_mod_cast low 24.5 5 16 (by norm_num) (by norm_num)
  · exact_mod_cast low 1808 2 15 (by norm_num) (by norm_num)

/-- **The device origins of the six deployments, in mean square** (`regime_medianMeanSq_le`): with
the window of 53 blocks, reports rounded to 1 ms, Gaussian errors of 100 µs and outliers in one of
50 blocks, the mean square of the error that `exists_captureOrigin_tolerance` and
`exists_speakerOrigin_tolerance` bound, cut at 1 ms, is at most `(252 µs)²` when the gate accepts
all 53 blocks (`h = 27`), and at most `(291 µs)²` when it accepts 49 of them (`h = 25`). The bound
of the worst error adds 500 µs for the quantum alone. -/
theorem regime_medianMeanSq_le :
    medianMeanSq (4 / 3) 27 53 (1 / 50) (1 / 1000) (1 / 10000) (91 / 530000) (1 / 1000)
        ≤ (252 / 1000000) ^ 2
      ∧ medianMeanSq (4 / 3) 25 53 (1 / 50) (1 / 1000) (1 / 10000) (112 / 530000) (1 / 1000)
        ≤ (291 / 1000000) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := exp_bounds
  have hθ : medianRate (4 / 3) 53 (1 / 1000) = 106000 / 7 := by norm_num [medianRate]
  have e1 : Real.exp ((106000 / 7 * (1 / 10000)) ^ 2 / 2) ≤ 3.16 :=
    (Real.exp_le_exp.2 (by norm_num)).trans h1
  have e2 : Real.exp (-(106000 / 7) * (91 / 530000)) ≤ 1 / 13.46 := by
    rw [show (-(106000 / 7) * (91 / 530000) : ℝ) = -(13 / 5) by norm_num, Real.exp_neg,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have e3 : Real.exp (-(106000 / 7) * (112 / 530000)) ≤ 1 / 24.5 := by
    rw [show (-(106000 / 7) * (112 / 530000) : ℝ) = -(16 / 5) by norm_num, Real.exp_neg,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have e4 : Real.exp (-(((53 : ℕ) : ℝ) * (2 * (4 / 3 - 1) / (4 / 3 + 1)) / 2)) ≤ 1 / 1808 := by
    refine (Real.exp_le_exp.2 (show _ ≤ (-(15 / 2) : ℝ) by norm_num)).trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hcase : ∀ {K s E r : ℝ}, 0 ≤ K → 0 ≤ s → Real.exp (-(106000 / 7) * s) ≤ E →
      s ^ 2 + 2 * (2 * K * 3.16) * (s / (106000 / 7) + 1 / (106000 / 7) ^ 2) * E
        + 2 * K * (1 / 1808) * (1 / 1000) ^ 2 ≤ r →
      s ^ 2 + 2 * (2 * K * Real.exp ((106000 / 7 * (1 / 10000)) ^ 2 / 2))
          * (s / (106000 / 7) + 1 / (106000 / 7) ^ 2) * Real.exp (-(106000 / 7) * s)
        + 2 * K * Real.exp (-(((53 : ℕ) : ℝ) * (2 * (4 / 3 - 1) / (4 / 3 + 1)) / 2))
          * (1 / 1000) ^ 2 ≤ r := by
    intro K s E r hK hs hE hr
    refine le_trans ?_ hr
    gcongr
  constructor
  · unfold medianMeanSq
    rw [hθ]
    refine hcase (by norm_num [medianFactor]) (by norm_num) e2 ?_
    norm_num [medianFactor]
  · unfold medianMeanSq
    rw [hθ]
    refine hcase (by norm_num [medianFactor]) (by norm_num) e3 ?_
    norm_num [medianFactor]

end DeviceNumbers

/-! ## Section 2: the cost of target errors in mean square -/

section MeanSquareCost

/-- The run of the regulator reads its targets and their errors only as sums. -/
private theorem lqrRun_shift (c : Weights) (rate u : ℝ) (x ξ s : ℕ → ℝ) (s₀ : ℝ × ℝ) (k : ℕ) :
    lqrRun c rate u (fun k => x k + s k) (fun k => ξ k - s k) s₀ k = lqrRun c rate u x ξ s₀ k := by
  unfold lqrRun
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [playRun, ih]
    congr 1
    ring

/-- **Slow target errors cost no roughness** (`clamped_lqr_sum_sq_le_of_slow`):
`clamped_lqr_sum_sq_le` with any part `s` of the target errors that moves by at most `δ'` per sample
taken as a movement of the target. Only the squares of the rest of the errors add up; the slow part
costs `2 h u δ'` per sample, however large it is. -/
theorem clamped_lqr_sum_sq_le_of_slow (c : Weights) (rate : ℝ) {u δ δ' B : ℝ} (hu : 0 ≤ u)
    {x ξ s : ℕ → ℝ} {s₀ : ℝ × ℝ} (hx : ∀ k, |x (k + 1) - x k - 1| ≤ δ)
    (hs : ∀ k, |s (k + 1) - s k| ≤ δ') (hs₀ : |s₀.2| ≤ u)
    (hB : ∀ k, |x k + s k - (lqrRun c rate u x ξ s₀ k).1| ≤ B) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((lqrRun c rate u x ξ s₀ (k + 1)).2 - (lqrRun c rate u x ξ s₀ k).2) ^ 2
      ≤ (optGainE c rate ^ 2 * ∑ k ∈ Finset.range N, (ξ k - s k) ^ 2
          + 2 * optGainE c rate * u * (u + (δ + δ')) * N
          + (4 * optGainE c rate * u * B + optGain c rate * u ^ 2)) / (1 - optGain c rate) := by
  have h := clamped_lqr_sum_sq_le c rate (x := fun k => x k + s k) (ξ := fun k => ξ k - s k)
    (s₀ := s₀) (δ := δ + δ') (B := B) hu (fun k => ?_) hs₀
    (fun k => by rw [lqrRun_shift]; exact hB k) N
  · simpa only [lqrRun_shift] using h
  · have e : x (k + 1) + s (k + 1) - (x k + s k) - 1
        = (x (k + 1) - x k - 1) + (s (k + 1) - s k) := by ring
    show |x (k + 1) + s (k + 1) - (x k + s k) - 1| ≤ δ + δ'
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hx k) (hs k))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The mean roughness of the clamped regulator from mean-square target errors**
(`lintegral_clamped_sum_sq_le`): over `N` samples in which the position error stays within `B`, the
mean of the squares of the pace changes is at most `h² / (1 - g)` times the sum of the mean squares
of the target errors `ξ`, less any part `s` that moves by at most `δ'` per sample, plus terms
without the errors. Only mean squares enter, not the largest error. -/
theorem lintegral_clamped_sum_sq_le [IsProbabilityMeasure P] (c : Weights) (rate : ℝ)
    {u δ δ' B : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hB0 : 0 ≤ B) {x ξ s : Ω → ℕ → ℝ}
    {s₀ : Ω → ℝ × ℝ} (hx : ∀ ω k, |x ω (k + 1) - x ω k - 1| ≤ δ)
    (hs : ∀ ω k, |s ω (k + 1) - s ω k| ≤ δ') (hs₀ : ∀ ω, |(s₀ ω).2| ≤ u)
    (hB : ∀ ω k, |x ω k + s ω k - (lqrRun c rate u (x ω) (ξ ω) (s₀ ω) k).1| ≤ B) {N : ℕ}
    (hξm : ∀ k, AEMeasurable (fun ω => ξ ω k - s ω k) P) :
    ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range N,
        ((lqrRun c rate u (x ω) (ξ ω) (s₀ ω) (k + 1)).2
          - (lqrRun c rate u (x ω) (ξ ω) (s₀ ω) k).2) ^ 2) ∂P
      ≤ ENNReal.ofReal (optGainE c rate ^ 2 / (1 - optGain c rate))
          * ∑ k ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal ((ξ ω k - s ω k) ^ 2) ∂P
        + ENNReal.ofReal ((2 * optGainE c rate * u * (u + (δ + δ')) * N
          + (4 * optGainE c rate * u * B + optGain c rate * u ^ 2)) / (1 - optGain c rate)) := by
  have hg1 : 0 < 1 - optGain c rate := by linarith [optGain_lt_one c rate]
  have hg0 := optGain_pos c rate
  have hh0 := optGainE_pos c rate
  have hpt : ∀ ω, ENNReal.ofReal (∑ k ∈ Finset.range N,
      ((lqrRun c rate u (x ω) (ξ ω) (s₀ ω) (k + 1)).2
        - (lqrRun c rate u (x ω) (ξ ω) (s₀ ω) k).2) ^ 2)
      ≤ ENNReal.ofReal (optGainE c rate ^ 2 / (1 - optGain c rate))
          * ∑ k ∈ Finset.range N, ENNReal.ofReal ((ξ ω k - s ω k) ^ 2)
        + ENNReal.ofReal ((2 * optGainE c rate * u * (u + (δ + δ')) * N
          + (4 * optGainE c rate * u * B + optGain c rate * u ^ 2)) / (1 - optGain c rate)) := by
    intro ω
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _))
        (div_nonneg (by positivity) hg1.le)]
    refine ENNReal.ofReal_le_ofReal ((clamped_lqr_sum_sq_le_of_slow c rate hu (hx ω) (hs ω) (hs₀ ω)
      (hB ω) N).trans (le_of_eq ?_))
    rw [div_mul_eq_mul_div, ← add_div]
    congr 1
    ring
  have hm : ∀ k ∈ Finset.range N, AEMeasurable (fun ω => ENNReal.ofReal ((ξ ω k - s ω k) ^ 2)) P :=
    fun k _ => ((hξm k).pow_const 2).ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hm]

/-- **The synchronization error of two speakers with uncorrelated errors**
(`integral_sync_le_of_uncorrelated`). Let the errors of two speakers be a common part `c` plus own
parts `s₁` and `s₂` whose product has a mean of at least zero, such as independent parts of mean
zero. The variance between the two, the square of half of their difference, then has a mean of at
most a quarter of the sum of the mean squares of the own parts: half of what errors of any
dependence can give, and the common part, such as the error of the capture origin, drops out. -/
theorem integral_sync_le_of_uncorrelated {c s₁ s₂ : Ω → ℝ} (h1 : MemLp s₁ 2 P) (h2 : MemLp s₂ 2 P)
    (h12 : 0 ≤ ∫ ω, s₁ ω * s₂ ω ∂P) :
    ∫ ω, (((c ω + s₁ ω) - (c ω + s₂ ω)) / 2) ^ 2 ∂P
      ≤ (∫ ω, s₁ ω ^ 2 ∂P + ∫ ω, s₂ ω ^ 2 ∂P) / 4 := by
  have hint : Integrable (fun ω => s₁ ω * s₂ ω) P := h1.integrable_mul h2
  have hsum : Integrable (fun ω => s₁ ω ^ 2 + s₂ ω ^ 2) P := h1.integrable_sq.add h2.integrable_sq
  have e : ∀ ω, (((c ω + s₁ ω) - (c ω + s₂ ω)) / 2) ^ 2
      = (s₁ ω ^ 2 + s₂ ω ^ 2) / 4 - s₁ ω * s₂ ω / 2 := fun ω => by ring
  simp only [e]
  rw [integral_sub (hsum.div_const 4) (hint.div_const 2), integral_div, integral_div,
    integral_add h1.integrable_sq h2.integrable_sq]
  linarith

end MeanSquareCost

end Unisono.Solutions.Adaptive
