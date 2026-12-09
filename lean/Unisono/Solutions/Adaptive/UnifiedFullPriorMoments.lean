/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopControl
public import Unisono.Solutions.Adaptive.UnifiedSliceCox
public import Unisono.Solutions.Adaptive.UnifiedSliceDisturbances

/-!
# Unconditional Full-Prior Moments & Cox Busy-Time Bounds on `UnifiedWorld`

Integrates every physical disturbance family of `UnifiedWorld` directly over the **full,
untruncated** prior `unifiedMeasure` (zero static boxing, zero prior-slice conditioning, zero
past-cutoff `T₁` for grid busy-time):

1. **Elementary inequalities, Gaussian MGFs, & master regime-coord integration (`Section 1`):**
   - `softmaxLoad_le_sigmoid`, `sigmoid_le_exp`, `sigmoid_le_young_exp`.
   - `lintegral_hyperCoord_exp`, `lintegral_exp_xiNet`, `lintegral_exp_xiPairNet_le`,
     `lintegral_hyper_indep_mul`, and the master regime-coordinate integration lemma
     `hyperMeasure_lintegral_regimeCoord`.
2. **Generic `switchedCox` increment, jump, `longRun` grid busy-time, and dyadic-Chebyshev bounds
   (`Section 2`):**
   - `switchedCox_sub_lintegral_le`, `switchedCox_jump_prob_le`,
     `longRun_grid_backlog_pos_le` (combining `pathwise_grid_backlog_pos_card_le` with dominated
     convergence on `min 2 (1/N + backlog(t 0)/(N*Δt))` — no `E[backlog(t 0)] < ∞` needed!),
     and `switchedCox_backlog_tail_dyadic_le` (for random arrival times `reaches` independent of
     the receiver's `hostPaused` process).
3. **Full-prior Cox episode bounds & packet loss (`Section 3`):**
   - Exact full-prior load and jump-rate expectations for all 7 Cox processes (`hostPaused` TX &
     RX, `mediumStorm`, `linkPaused`, `outage`, `channelStorm`, `macHolPaused`) plus `devBiasEp`,
     RX `hostPaused` dyadic Chebyshev tail, and full-prior non-Cox packet-loss expectation
     (`dropProbAt` + `macFailProb ^ 5`).
4. **Full-prior non-Cox forward delay, device, clock-wander, and target-switch moments
   (`Section 4`):**
   - Untruncated expectation of all 10 non-Cox forward delay terms (`baseSplit * baseRtt`,
     `txNicBase`, `rxNicBase`, `beaconWait`, `dynBaseDelay`, `txJitter`, `rxJitter`, `ownJitter`,
     `pktJitter`, `macRetryDelay`) and Markov tail, plus `devCbJitter`, `devOutProb`,
     `devReportGP`/`qStep`, `hostWanderLip`, `targetSwRate`, and `targetLatencyAt`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  Tame backlog isBacklog_backlog pairOf)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Elementary inequalities, Gaussian MGFs, & regime-coordinate integration -/

section ElementaryAndMGF

/-- Every component of `softmaxLoad` is dominated by `sigmoid` of its own logit. -/
theorem softmaxLoad_le_sigmoid {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    softmaxLoad a i ≤ sigmoid (a i) := by
  unfold softmaxLoad sigmoid
  have he : 0 < Real.exp (a i) := Real.exp_pos (a i)
  have hsum : Real.exp (a i) ≤ ∑ j : ι, Real.exp (a j) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos (a j)).le) (Finset.mem_univ i)
  have hden : 1 + Real.exp (a i) ≤ 1 + ∑ j : ι, Real.exp (a j) := by linarith
  have hsig : (1 + Real.exp (-a i))⁻¹ = Real.exp (a i) / (1 + Real.exp (a i)) := by
    rw [Real.exp_neg, ← one_div]
    field_simp [he.ne', (show 0 < 1 + Real.exp (a i) by linarith).ne']
    ring
  rw [hsig]
  exact div_le_div_of_nonneg_left he.le (by linarith) hden

/-- Weighted Young-inequality exponential bound for `sigmoid`: for any `p ∈ (0, 1)` and `x : ℝ`,
`sigmoid x ≤ p ^ p * (1 - p) ^ (1 - p) * Real.exp (p * x)`. -/
theorem sigmoid_le_young_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    sigmoid x ≤ p ^ p * (1 - p) ^ (1 - p) * Real.exp (p * x) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hgm := Real.geom_mean_le_arith_mean2_weighted h1p.le hp0.le
    (inv_nonneg.mpr h1p.le) (mul_nonneg (inv_nonneg.mpr hp0.le) (Real.exp_pos (-x)).le)
    (by ring : (1 - p) + p = 1)
  have hmul : (1 - p) * (1 - p)⁻¹ + p * (p⁻¹ * Real.exp (-x)) = 1 + Real.exp (-x) := by
    rw [mul_inv_cancel₀ h1p.ne', ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  rw [hmul, Real.mul_rpow (inv_nonneg.mpr hp0.le) (Real.exp_pos (-x)).le,
    ← Real.exp_mul, Real.inv_rpow h1p.le, Real.inv_rpow hp0.le] at hgm
  have hpos : 0 < (1 - p) ^ (1 - p)⁻¹ * (p ^ p⁻¹ * Real.exp (-x * p)) := by
    -- avoid typo: use direct rpow positivity
    positivity
  have hlhs_pos : 0 < ((1 - p) ^ (1 - p))⁻¹ * ((p ^ p)⁻¹ * Real.exp (-x * p)) := by positivity
  have hinv := inv_anti₀ hlhs_pos hgm
  unfold sigmoid
  refine hinv.trans_eq ?_
  rw [mul_inv, mul_inv, inv_inv, inv_inv, ← Real.exp_neg]
  ring_nf

/-- Standard `hyperCoord` law. -/
theorem hasLaw_hyperCoord_fp (c : HyperCoord H R) :
    HasLaw (fun θ : HyperSpace H R => θ c) (hyperCoordLaw c) hyperMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval hyperCoordLaw c⟩

/-- Standard `dynCoord` law. -/
theorem hasLaw_dynCoord_fp (c : DynCoord H R) :
    HasLaw (fun ω : DynSpace H R => ω c) (dynCoordLaw c) dynMeasure :=
  ⟨(measurable_pi_apply c).aemeasurable, Measure.infinitePi_map_eval dynCoordLaw c⟩

/-- Independence of all `HyperCoord` coordinates under `hyperMeasure`. -/
theorem iIndepFun_hyperCoords_fp :
    iIndepFun (fun (c : HyperCoord H R) (θ : HyperSpace H R) => θ c) hyperMeasure :=
  iIndepFun_infinitePi (P := hyperCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- Independence of all `DynCoord` coordinates under `dynMeasure`. -/
theorem iIndepFun_dynCoords_fp :
    iIndepFun (fun (c : DynCoord H R) (ω : DynSpace H R) => ω c) dynMeasure :=
  iIndepFun_infinitePi (P := dynCoordLaw (H := H) (R := R))
    (X := fun _ x => x) (fun _ => measurable_id)

/-- `IndepFun` between two measurable maps on `HyperSpace H R` factoring through disjoint sets of
coordinates. -/
theorem indepFun_hyper_of_disjoint {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S T : Set (HyperCoord H R)} (hdisj : Disjoint S T)
    {f : HyperSpace H R → α} {g : HyperSpace H R → β}
    {f' : ((c : S) → c.1.Val) → α} {g' : ((c : T) → c.1.Val) → β}
    (hf_eq : ∀ θ, f θ = f' fun c => θ c.1) (hg_eq : ∀ θ, g θ = g' fun c => θ c.1)
    (hf' : Measurable f') (hg' : Measurable g') :
    IndepFun f g (hyperMeasure (H := H) (R := R)) := by
  have hind := (iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun_set S T hdisj
    (fun c => measurable_pi_apply c)
  have hcomp := hind.comp hf' hg'
  have hfe : f' ∘ (fun θ (c : S) => θ c.1) = f := funext fun θ => (hf_eq θ).symm
  have hge : g' ∘ (fun θ (c : T) => θ c.1) = g := funext fun θ => (hg_eq θ).symm
  rwa [hfe, hge] at hcomp

/-- `IndepFun` between two measurable maps on `DynSpace H R` factoring through disjoint sets of
coordinates. -/
theorem indepFun_dyn_of_disjoint_fp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S T : Set (DynCoord H R)} (hdisj : Disjoint S T)
    {f : DynSpace H R → α} {g : DynSpace H R → β}
    {f' : ((c : S) → c.1.Val) → α} {g' : ((c : T) → c.1.Val) → β}
    (hf_eq : ∀ ω, f ω = f' fun c => ω c.1) (hg_eq : ∀ ω, g ω = g' fun c => ω c.1)
    (hf' : Measurable f') (hg' : Measurable g') :
    IndepFun f g (dynMeasure (H := H) (R := R)) := by
  have hind := (iIndepFun_dynCoords_fp (H := H) (R := R)).indepFun_set S T hdisj
    (fun c => measurable_pi_apply c)
  have hcomp := hind.comp hf' hg'
  have hfe : f' ∘ (fun ω (c : S) => ω c.1) = f := funext fun ω => (hf_eq ω).symm
  have hge : g' ∘ (fun ω (c : T) => ω c.1) = g := funext fun ω => (hg_eq ω).symm
  rwa [hfe, hge] at hcomp

/-- Product of `lintegral`s for two independent measurable `ℝ≥0∞`-valued random variables. -/
theorem lintegral_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun f g P) :
    ∫⁻ ω, f ω * g ω ∂P = (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) := by
  have hmap : P.map (fun ω => (f ω, g ω)) = (P.map f).prod (P.map g) :=
    hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have h1 : ∫⁻ ω, f ω * g ω ∂P = ∫⁻ q : ℝ≥0∞ × ℝ≥0∞, q.1 * q.2 ∂(P.map (fun ω => (f ω, g ω))) :=
    (lintegral_map (measurable_fst.mul measurable_snd) (hf.prodMk hg)).symm
  rw [h1, hmap, lintegral_prod (fun q : ℝ≥0∞ × ℝ≥0∞ => q.1 * q.2)
    (measurable_fst.mul measurable_snd).aemeasurable]
  dsimp only
  simp_rw [show ∀ x : ℝ≥0∞, ∫⁻ y, x * y ∂(P.map g) = x * ∫⁻ y, y ∂(P.map g) from
    fun x => lintegral_const_mul x measurable_id]
  rw [lintegral_mul_const (∫⁻ y, y ∂Measure.map g P) (f := fun x : ℝ≥0∞ => x) measurable_id,
    lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hf,
    lintegral_map (f := fun y : ℝ≥0∞ => y) measurable_id hg]

/-- Exact Gaussian MGF for any `N(0, 1)` random variable `Z : Ω → ℝ`. -/
theorem lintegral_exp_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * Z ω)) ∂P = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) := by fun_prop
  rw [← lintegral_map' hm.aemeasurable hZ.aemeasurable, hZ.map_eq]
  simpa using lintegral_const_mul_exp_gaussianReal (c := 1) (σ := a) zero_le_one

/-- Exact Gaussian MGF of `PathSample.xiNet (extractHyper θ) h` (`N(0, 1)` marginal). -/
theorem lintegral_exp_xiNet (h : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h))
        ∂hyperMeasure
      = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  have hrew : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) h))
        = ENNReal.ofReal (Real.exp ((4 / 5 * a) * θ .xiGlobalNet))
          * ENNReal.ofReal (Real.exp ((3 / 5 * a) * θ (.xiHostNet h))) := fun θ => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; unfold PathSample.xiNet extractHyper extractHyperCoord; simp only [id_eq]; ring
  simp_rw [hrew]
  have hind : IndepFun
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((4 / 5 * a) * θ .xiGlobalNet)))
      (fun θ : HyperSpace H R => ENNReal.ofReal (Real.exp ((3 / 5 * a) * θ (.xiHostNet h))))
      hyperMeasure :=
    indepFun_hyper_of_disjoint
      (S := {.xiGlobalNet}) (T := {.xiHostNet h})
      (by simp)
      (f' := fun u => ENNReal.ofReal (Real.exp ((4 / 5 * a) * u ⟨.xiGlobalNet, rfl⟩)))
      (g' := fun v => ENNReal.ofReal (Real.exp ((3 / 5 * a) * v ⟨.xiHostNet h, rfl⟩)))
      (fun _ => rfl) (fun _ => rfl)
      (by fun_prop) (by fun_prop)
  rw [lintegral_mul_of_indepFun (by fun_prop) (by fun_prop) hind,
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp .xiGlobalNet) (4 / 5 * a),
    lintegral_exp_of_hasLaw_gaussian (hasLaw_hyperCoord_fp (.xiHostNet h)) (3 / 5 * a),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- Upper bound `2 * exp (a ^ 2 / 2)` on `E[exp (a * xiPairNet i j)]` for ALL `a : ℝ`. -/
theorem lintegral_exp_xiPairNet_le (i j : H) (a : ℝ) :
    ∫⁻ θ : HyperSpace H R,
        ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
        ∂hyperMeasure
      ≤ ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2)) := by
  have hpt : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (Real.exp (a * PathSample.xiPairNet (extractHyper θ) i j))
        ≤ ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i))
          + ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j)) := fun θ => by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PathSample.xiPairNet
    rcases le_total (PathSample.xiNet (extractHyper θ) i)
      (PathSample.xiNet (extractHyper θ) j) with hle | hle
    · rw [max_eq_right hle]; linarith [Real.exp_pos (a * PathSample.xiNet (extractHyper θ) i)]
    · rw [max_eq_left hle]; linarith [Real.exp_pos (a * PathSample.xiNet (extractHyper θ) j)]
  calc _ ≤ ∫⁻ θ, (ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i))
              + ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j)))
            ∂hyperMeasure := lintegral_mono hpt
    _ = (∫⁻ θ, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) i)) ∂hyperMeasure)
          + (∫⁻ θ, ENNReal.ofReal (Real.exp (a * PathSample.xiNet (extractHyper θ) j))
              ∂hyperMeasure) := by
        refine lintegral_add_left ?_ _
        unfold PathSample.xiNet extractHyper extractHyperCoord; dsimp only; fun_prop
    _ = ENNReal.ofReal (Real.exp (a ^ 2 / 2)) + ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
        rw [lintegral_exp_xiNet, lintegral_exp_xiNet]
    _ = ENNReal.ofReal (2 * Real.exp (a ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

/-- **Master regime-coordinate integration lemma (`lintegral_regimeCoord`):**
on any probability space `(Ω, P)`, if `A : Ω → ℝ≥0∞` and `M : Ω → ℤ` are measurable and for
every `m : ℤ`, `Z m : Ω → ℝ` is measurable with law `μZ` and independent of `(A, M)`, then
`∫⁻ ω, A ω * F (Z (M ω) ω) ∂P = (∫⁻ ω, A ω ∂P) * (∫⁻ z, F z ∂μZ)`. -/
theorem lintegral_regimeCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μZ : Measure ℝ}
    {A : Ω → ℝ≥0∞} {M : Ω → ℤ} {Z : ℤ → Ω → ℝ}
    (hA : Measurable A) (hM : Measurable M)
    (hZ_m : ∀ m : ℤ, Measurable (Z m))
    (hZ_law : ∀ m : ℤ, HasLaw (Z m) μZ P)
    (hZ_ind : ∀ m : ℤ, IndepFun (fun ω => (A ω, M ω)) (Z m) P)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, A ω * F (Z (M ω) ω) ∂P = (∫⁻ ω, A ω ∂P) * (∫⁻ z : ℝ, F z ∂μZ) := by
  have hpart : ∀ ω, A ω * F (Z (M ω) ω)
      = ∑' m : ℤ, (if M ω = m then A ω else 0) * F (Z m ω) := fun ω => by
    rw [tsum_eq_single (M ω)]
    · simp
    · intro m hm; simp [Ne.symm hm]
  have hmeq : ∀ m : ℤ, MeasurableSet {ω | M ω = m} := fun m => hM (measurableSet_singleton m)
  have hterm_m : ∀ m : ℤ, Measurable fun ω => (if M ω = m then A ω else 0) * F (Z m ω) := fun m =>
    (Measurable.ite (hmeq m) hA measurable_const).mul (hF.comp (hZ_m m))
  have hterm_eq : ∀ m : ℤ,
      ∫⁻ ω, (if M ω = m then A ω else 0) * F (Z m ω) ∂P
        = (∫⁻ ω, (if M ω = m then A ω else 0) ∂P) * (∫⁻ z : ℝ, F z ∂μZ) := fun m => by
    have h1_m : Measurable fun q : ℝ≥0∞ × ℤ => if q.2 = m then q.1 else 0 :=
      Measurable.ite (measurable_snd (measurableSet_singleton m)) measurable_fst measurable_const
    have hind_m : IndepFun (fun ω => if M ω = m then A ω else 0) (fun ω => F (Z m ω)) P :=
      (hZ_ind m).comp h1_m hF
    rw [lintegral_mul_of_indepFun (f := fun ω => if M ω = m then A ω else 0)
      (g := fun ω => F (Z m ω)) (Measurable.ite (hmeq m) hA measurable_const)
      (hF.comp (hZ_m m)) hind_m]
    congr 1
    rw [← lintegral_map hF (hZ_m m), (hZ_law m).map_eq]
  simp_rw [hpart]
  rw [lintegral_tsum (fun m => (hterm_m m).aemeasurable)]
  simp_rw [hterm_eq, ENNReal.tsum_mul_right]
  congr 1
  rw [← lintegral_tsum (fun m => (Measurable.ite (hmeq m) hA measurable_const).aemeasurable)]
  refine lintegral_congr fun ω => ?_
  rw [tsum_eq_single (M ω)]
  · simp
  · intro m hm; simp [Ne.symm hm]

end ElementaryAndMGF

/-! ## Section 2: Generic `switchedCox` increment, jump, `longRun` grid, & Chebyshev bounds -/

section GenericSwitchedCoxFullPrior

private theorem switchedCoxRaw_sub_eq_sum_fp {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    {path₁ path₂ : ℤ → Time → ℝ} (hp₁0 : ∀ m, path₁ m 0 = 0) (hp₂0 : ∀ m, path₂ m 0 = 0)
    {s t : Time} (hst : s ≤ t) {S : Finset ℤ}
    (hS : Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t) ⊆ S) :
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ t
      - switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ path₁ path₂ s
      = ∑ m ∈ S,
          (mean₁ m * (path₁ m (regimeCumIntensity sw lamSw rate₁ m t)
              - path₁ m (regimeCumIntensity sw lamSw rate₁ m s))
            + mean₂ m * (path₂ m (regimeCumIntensity sw lamSw rate₂ m t)
              - path₂ m (regimeCumIntensity sw lamSw rate₂ m s))) := by
  let Is := Finset.Icc (min 0 (regimeIdx sw lamSw s)) (max 0 (regimeIdx sw lamSw s))
  let It := Finset.Icc (min 0 (regimeIdx sw lamSw t)) (max 0 (regimeIdx sw lamSw t))
  let Sbig := S ∪ Is ∪ It
  rw [switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) Finset.subset_union_right,
    switchedCoxRaw_eq_sum hsw0 hswm hlam rate₁ rate₂ mean₁ mean₂ hp₁0 hp₂0
      (S := Sbig) (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      fun m _ hmS => ?_).trans (Finset.sum_congr rfl fun _ _ => by ring)
  have hzero : ∀ (r : ℤ → Time → ℝ), Continuous (r m) → (∀ u, 0 ≤ r m u) →
      (∃ M, ∀ u, r m u ≤ M) →
      regimeCumIntensity sw lamSw r m t - regimeCumIntensity sw lamSw r m s = 0 := by
    intro r hcr hnn ⟨M, hMb⟩
    rw [regimeCumIntensity_sub hswm hlam m hcr hnn hMb s t,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hst] at hu
    rw [ite_eq_right]
    intro heq
    exact hmS (hS (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono hswm hlam hu.1,
      regimeIdx_mono hswm hlam hu.2⟩)))
  rw [sub_eq_zero.mp (hzero rate₁ (hcont₁ m) (hnn₁ m) ⟨M₁ m, hbdd₁ m⟩),
    sub_eq_zero.mp (hzero rate₂ (hcont₂ m) (hnn₂ m) ⟨M₂ m, hbdd₂ m⟩)]
  ring

/-- Exact 1st-moment upper bound on a `switchedCox` increment for fixed `θ`:
`∫⁻ ω, ofReal (X t - X s) ≤ ofReal (∫_s^t instLoad(m(u), u) du)`. -/
theorem switchedCox_sub_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t : Time} (hst : s ≤ t) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    ∫⁻ ω, ENNReal.ofReal (X ω t - X ω s) ∂μΩ
      ≤ ENNReal.ofReal (∑ m ∈ S,
          (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t
              - regimeCumIntensity sw lamSw rate₁ m s)
            + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s))) := by
  intro X S
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω, X ω t - X ω s ≤ raw ω t - raw ω s := fun ω => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by
        unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hst)
  have hraw_eq : ∀ ω, raw ω t - raw ω s
      = ∑ m ∈ S, (mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s))
          + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
            - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s))) := fun ω =>
    switchedCoxRaw_sub_eq_sum_fp hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
  have hcell_int : ∀ (cell : Ω → Cells) (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
      {a b μ : ℝ}, a ≤ b → 0 ≤ μ →
      ∫⁻ ω, ENNReal.ofReal (μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)) ∂μΩ
        = ENNReal.ofReal (μ * (b - a)) := fun cell hl a b μ hab hμ => by
    have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2 μΩ := by
      have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
      rw [← hlaw_sub.map_eq] at h
      exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
    have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = b - a := by
      have h := hlaw_sub.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      dsimp only [Function.comp_apply] at h
      rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    have hint1 : Integrable (fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)) μΩ :=
      (hmem0.integrable one_le_two).const_mul μ
    rw [← ofReal_integral_eq_lintegral_ofReal hint1
      (Eventually.of_forall fun ω => mul_nonneg hμ (sub_nonneg.mpr (pausedPath_monotone _ hab))),
      integral_const_mul, hint0]
  have hterm_nn : ∀ m ω,
      0 ≤ mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
          - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s))
      ∧ 0 ≤ mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
          - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s)) := fun m ω =>
    ⟨mul_nonneg (hm₁ m) (sub_nonneg.mpr (pausedPath_monotone _
        (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst))),
     mul_nonneg (hm₂ m) (sub_nonneg.mpr (pausedPath_monotone _
        (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)))⟩
  have hofReal_sum : ∀ ω, ENNReal.ofReal (raw ω t - raw ω s)
      = ∑ m ∈ S, (ENNReal.ofReal (mean₁ m * (pausedPath (cell₁ ω m)
            (regimeCumIntensity sw lamSw rate₁ m t)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s)))
          + ENNReal.ofReal (mean₂ m * (pausedPath (cell₂ ω m)
            (regimeCumIntensity sw lamSw rate₂ m t)
            - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s)))) := fun ω => by
    rw [hraw_eq ω, ENNReal.ofReal_sum_of_nonneg fun m _ =>
      add_nonneg (hterm_nn m ω).1 (hterm_nn m ω).2]
    refine Finset.sum_congr rfl fun m _ =>
      ENNReal.ofReal_add (hterm_nn m ω).1 (hterm_nn m ω).2
  have hterm_aem : ∀ (cell : Ω → Cells), HasLaw cell (cellsLaw 1 unitExp) μΩ →
      ∀ (a b μ : ℝ),
        AEMeasurable (fun ω => ENNReal.ofReal (μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)))
          μΩ := fun _ hl a b μ =>
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_pausedPath b).sub (measurable_pausedPath a)))
      ).comp_aemeasurable hl.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (X ω t - X ω s) ∂μΩ
      ≤ ∫⁻ ω, ENNReal.ofReal (raw ω t - raw ω s) ∂μΩ :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hX_le ω)
    _ = ∑ m ∈ S, ((∫⁻ ω, ENNReal.ofReal (mean₁ m * (pausedPath (cell₁ ω m)
            (regimeCumIntensity sw lamSw rate₁ m t)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s))) ∂μΩ)
          + (∫⁻ ω, ENNReal.ofReal (mean₂ m * (pausedPath (cell₂ ω m)
            (regimeCumIntensity sw lamSw rate₂ m t)
            - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s))) ∂μΩ)) := by
        simp_rw [hofReal_sum]
        rw [lintegral_finsetSum' S (f := fun m ω =>
          ENNReal.ofReal (mean₁ m * (pausedPath (cell₁ ω m)
            (regimeCumIntensity sw lamSw rate₁ m t)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s)))
          + ENNReal.ofReal (mean₂ m * (pausedPath (cell₂ ω m)
            (regimeCumIntensity sw lamSw rate₂ m t)
            - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s))))
          fun m _ => (hterm_aem _ (hlaw₁ m) _ _ _).add (hterm_aem _ (hlaw₂ m) _ _ _)]
        refine Finset.sum_congr rfl fun m _ =>
          lintegral_add_left' (hterm_aem _ (hlaw₁ m) _ _ _) _
    _ = ∑ m ∈ S, (ENNReal.ofReal (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t
            - regimeCumIntensity sw lamSw rate₁ m s))
          + ENNReal.ofReal (mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
            - regimeCumIntensity sw lamSw rate₂ m s))) := by
        refine Finset.sum_congr rfl fun m _ => by
          rw [hcell_int _ (hlaw₁ m)
                (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst) (hm₁ m),
              hcell_int _ (hlaw₂ m)
                (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst) (hm₂ m)]
    _ = ENNReal.ofReal (∑ m ∈ S,
          (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t
              - regimeCumIntensity sw lamSw rate₁ m s)
            + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
          (mul_nonneg (hm₁ m) (sub_nonneg.mpr
            (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst)))
          (mul_nonneg (hm₂ m) (sub_nonneg.mpr
            (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)))]
        refine Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_add
          (mul_nonneg (hm₁ m) (sub_nonneg.mpr
            (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst)))
          (mul_nonneg (hm₂ m) (sub_nonneg.mpr
            (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst)))).symm

/-- Jump probability upper bound for a `switchedCox` increment `[s, t]` at fixed `θ`:
`P_ω(X s < X t) ≤ ofReal (∑_{m ∈ S} (I₁ m + I₂ m))`. -/
theorem switchedCox_jump_prob_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    {s t : Time} (hst : s ≤ t) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    μΩ {ω | X ω s < X ω t}
      ≤ ENNReal.ofReal (∑ m ∈ S,
          ((regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s)
            + (regimeCumIntensity sw lamSw rate₂ m t
                - regimeCumIntensity sw lamSw rate₂ m s))) := by
  intro X S
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hsub : {ω | X ω s < X ω t}
      ⊆ ⋃ m ∈ S,
          ({ω | 0 < pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
              - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s)}
           ∪ {ω | 0 < pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
              - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s)}) := by
    intro ω hlt
    have hraw_pos : 0 < raw ω t - raw ω s := by
      by_cases ht : Tame (raw ω)
      · have h0 : X ω = raw ω := switchedCox_eq_raw ht (hraw_mono ω)
        change X ω s < X ω t at hlt; rw [h0] at hlt; linarith
      · have h0 : X ω = fun _ => 0 := by
          unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        change X ω s < X ω t at hlt; rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
    have hraw_eq := switchedCoxRaw_sub_eq_sum_fp hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
      (mean₁ := mean₁) (mean₂ := mean₂) (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      hst Finset.Subset.rfl
      (path₁ := fun m => pausedPath (cell₁ ω m)) (path₂ := fun m => pausedPath (cell₂ ω m))
    change raw ω t - raw ω s = _ at hraw_eq
    rw [hraw_eq] at hraw_pos
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hno
    have hsum0 : ∑ m ∈ S,
        (mean₁ m * (pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
            - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s))
          + mean₂ m * (pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
            - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s))) ≤ 0 :=
      Finset.sum_nonpos fun m hm => add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (hm₁ m) (hno m hm).1)
        (mul_nonpos_of_nonneg_of_nonpos (hm₂ m) (hno m hm).2)
    linarith
  have hcell_pos : ∀ (cell : Ω → Cells) (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
      {a b : ℝ}, a ≤ b →
      μΩ {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a}
        ≤ ENNReal.ofReal (b - a) := fun cell hl a b hab => by
    have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hmeas_set : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    have hmap : μΩ {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a}
        = (pauseLaw (Real.toNNReal (b - a)) unitExp) (Set.Ioi 0) := by
      change μΩ ((fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) ⁻¹' Set.Ioi 0) = _
      rw [← hlaw_sub.map_eq, Measure.map_apply_of_aemeasurable hlaw_sub.aemeasurable hmeas_set]
    rw [hmap]
    simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using
      pauseLaw_unitExp_pos_le (Real.toNNReal (b - a))
  calc μΩ {ω | X ω s < X ω t}
      ≤ ∑ m ∈ S,
          (μΩ {ω | 0 < pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m t)
              - pausedPath (cell₁ ω m) (regimeCumIntensity sw lamSw rate₁ m s)}
           + μΩ {ω | 0 < pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m t)
              - pausedPath (cell₂ ω m) (regimeCumIntensity sw lamSw rate₂ m s)}) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le S _).trans
          (Finset.sum_le_sum fun m _ => measure_union_le _ _))
    _ ≤ ∑ m ∈ S,
          (ENNReal.ofReal (regimeCumIntensity sw lamSw rate₁ m t
              - regimeCumIntensity sw lamSw rate₁ m s)
           + ENNReal.ofReal (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s)) :=
        Finset.sum_le_sum fun m _ => add_le_add
          (hcell_pos _ (hlaw₁ m)
            (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst))
          (hcell_pos _ (hlaw₂ m)
            (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst))
    _ = ENNReal.ofReal (∑ m ∈ S,
          ((regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s)
            + (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
          (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst))
          (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst))]
        refine Finset.sum_congr rfl fun m _ => (ENNReal.ofReal_add
          (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst))
          (sub_nonneg.mpr (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst))
          ).symm

/-- **Master `longRun` grid busy-time Cox bound (`longRun_grid_backlog_pos_le`):**
combines `pathwise_grid_backlog_pos_card_le` with dominated convergence on
`min 2 (1 / N + backlog (X ω) (t ω 0) / (N * Δt_lo))` to bound the asymptotic fraction of
grid points `j < N` with `0 < backlog (X ω) (t ω j)` — requiring **zero** `E[backlog(t 0)] < ∞`
hypothesis and supporting random clock grids `t ω j` with bounded step `[Δt_lo, Δt_hi]`! -/
theorem longRun_grid_backlog_pos_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → Time → ℝ} (hmono : ∀ ω, Monotone (X ω))
    (htame : ∀ ω, Tame (X ω))
    {t : Ω → ℕ → Time} {Δt_lo Δt_hi E_load E_rate : ℝ}
    (hΔlo : 0 < Δt_lo) (hΔhi : 0 ≤ Δt_hi) (hE_load : 0 ≤ E_load) (hE_rate : 0 ≤ E_rate)
    (ht_lo : ∀ ω j, t ω j + Δt_lo ≤ t ω (j + 1))
    (hbl_meas : Measurable fun ω => backlog (X ω) (t ω 0))
    (hinc_meas : ∀ N, Measurable fun ω => X ω (t ω N) - X ω (t ω 0))
    (hjump_meas : ∀ j, MeasurableSet {ω | X ω (t ω j) < X ω (t ω (j + 1))})
    (hinc_int : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (X ω (t ω N) - X ω (t ω 0)) ∂P
      ≤ ENNReal.ofReal (E_load * (N : ℝ) * Δt_hi))
    (hjump_prob : ∀ j : ℕ, P {ω | X ω (t ω j) < X ω (t ω (j + 1))}
      ≤ ENNReal.ofReal (E_rate * Δt_hi)) :
    limsup (fun N : ℕ =>
      (N : ℝ≥0∞)⁻¹ * ∫⁻ ω,
        (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞) ∂P) atTop
      ≤ ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate) := by
  classical
  set g : ℕ → Ω → ℝ≥0∞ := fun N ω =>
    ENNReal.ofReal (min (2 : ℝ) ((1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ)))
  have hg_meas : ∀ N, Measurable (g N) := fun N => by
    dsimp only [g]; exact ENNReal.measurable_ofReal.comp
      (measurable_const.min (((measurable_const.add (hbl_meas.div_const Δt_lo)).div_const _)))
  have hg_le2 : ∀ N ω, g N ω ≤ (2 : ℝ≥0∞) := fun N ω => by
    dsimp only [g]
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
  have hg_tendsto : ∀ ω, Tendsto (fun N : ℕ => g N ω) atTop (nhds 0) := fun ω => by
    have h0 : Tendsto (fun N : ℕ => (1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hmin : Tendsto (fun N : ℕ => min (2 : ℝ)
        ((1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ))) atTop (nhds (min 2 0)) :=
      tendsto_const_nhds.min h0
    rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] at hmin
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmin
    simpa only [Function.comp_def, g, ENNReal.ofReal_zero] using hof
  have hg_int_tendsto : Tendsto (fun N : ℕ => ∫⁻ ω, g N ω ∂P) atTop (nhds 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (fun _ => (2 : ℝ≥0∞))
      hg_meas (fun N => Eventually.of_forall (hg_le2 N))
      (by rw [lintegral_const, measure_univ (μ := P), mul_one]; exact ENNReal.ofNat_ne_top)
      (Eventually.of_forall hg_tendsto)
    simpa only [lintegral_zero] using hdom
  have hstep : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ≥0∞)⁻¹ * ∫⁻ ω,
          (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞) ∂P
        ≤ (∫⁻ ω, g N ω ∂P) + ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt : ∀ ω, (N : ℝ≥0∞)⁻¹ *
          (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞)
        ≤ g N ω
          + ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo))
          + ENNReal.ofReal ((((Finset.range N).filter fun j =>
              X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ)) := fun ω => by
      have hcard_le : (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ)
          ≤ (((Finset.range (N + 1)).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ N)))
      have hpath := pathwise_grid_backlog_pos_card_le (hmono ω) hΔlo (ht_lo ω)
        (fun j => isBacklog_backlog (htame ω) (hmono ω) (t ω j)) N
      have hcard_le_N : (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ)
          ≤ (N : ℝ) := by
        have h1 : ((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card ≤ N :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast h1
      have hinc_nn : 0 ≤ (X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo) :=
        div_nonneg (sub_nonneg.mpr (hmono ω (by
          have : ∀ k, t ω 0 ≤ t ω k := fun k => by
            induction k with
            | zero => exact le_rfl
            | succ k ih => exact ih.trans (by linarith [ht_lo ω k])
          exact this N))) (mul_nonneg hN_pos.le hΔlo.le)
      have hjmp_nn : 0 ≤ (((Finset.range N).filter fun j =>
          X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ) := by positivity
      have hbl0_nn : 0 ≤ backlog (X ω) (t ω 0) := backlog_nonneg _ _
      have hmin_nn : 0 ≤ min (2 : ℝ) ((1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ)) :=
        le_min (by norm_num) (by positivity)
      have hdiv_le :
          (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ) / (N : ℝ)
          ≤ min (2 : ℝ) ((1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ))
            + (X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo)
            + (((Finset.range N).filter fun j =>
                X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ) := by
        rcases le_total 2 ((1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ)) with h2 | h2
        · rw [min_eq_left h2]
          have hle1 : (((Finset.range N).filter fun j =>
              0 < backlog (X ω) (t ω j)).card : ℝ) / (N : ℝ) ≤ 1 :=
            (div_le_one hN_pos).mpr hcard_le_N
          linarith
        · rw [min_eq_right h2, div_le_iff₀ hN_pos]
          have h1 : (1 + backlog (X ω) (t ω 0) / Δt_lo) / (N : ℝ) * (N : ℝ)
              = 1 + backlog (X ω) (t ω 0) / Δt_lo := div_mul_cancel₀ _ hN_pos.ne'
          have h2' : (X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo) * (N : ℝ)
              = (X ω (t ω N) - X ω (t ω 0)) / Δt_lo := by field_simp [hN_pos.ne', hΔlo.ne']
          have h3 : (((Finset.range N).filter fun j =>
              X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ) * (N : ℝ)
              = (((Finset.range N).filter fun j =>
                X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) := div_mul_cancel₀ _ hN_pos.ne'
          have hadd_div : (backlog (X ω) (t ω 0) + (X ω (t ω N) - X ω (t ω 0))) / Δt_lo
              = backlog (X ω) (t ω 0) / Δt_lo + (X ω (t ω N) - X ω (t ω 0)) / Δt_lo :=
            add_div _ _ _
          linarith
      have hlhs : (N : ℝ≥0∞)⁻¹ *
            (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞)
          = ENNReal.ofReal ((((Finset.range N).filter fun j =>
              0 < backlog (X ω) (t ω j)).card : ℝ) / (N : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          div_eq_mul_inv, mul_comm]
      rw [hlhs]
      refine (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq ?_
      rw [ENNReal.ofReal_add (add_nonneg hmin_nn hinc_nn) hjmp_nn,
        ENNReal.ofReal_add hmin_nn hinc_nn]
    have hinc_bd : ∫⁻ ω, ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo)) ∂P
        ≤ ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load) := by
      have hrew : ∀ ω, ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo))
          = ENNReal.ofReal (((N : ℝ) * Δt_lo)⁻¹) * ENNReal.ofReal (X ω (t ω N) - X ω (t ω 0)) :=
        fun ω => by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hN_pos.le hΔlo.le))]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ENNReal.ofReal (((N : ℝ) * Δt_lo)⁻¹)
                * ENNReal.ofReal (E_load * (N : ℝ) * Δt_hi) := by gcongr; exact hinc_int N
        _ = ENNReal.ofReal (((N : ℝ) * Δt_lo)⁻¹ * (E_load * (N : ℝ) * Δt_hi)) :=
            (ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hN_pos.le hΔlo.le))).symm
        _ = ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load) := by
            congr 1; field_simp [hN_pos.ne', hΔlo.ne']
    have hjmp_bd : ∫⁻ ω, ENNReal.ofReal ((((Finset.range N).filter fun j =>
          X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ)) ∂P
        ≤ ENNReal.ofReal (Δt_hi * E_rate) := by
      have hrew : ∀ ω, ENNReal.ofReal ((((Finset.range N).filter fun j =>
            X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ))
          = (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range N,
              Set.indicator {ω' | X ω' (t ω' j) < X ω' (t ω' (j + 1))} (fun _ => (1 : ℝ≥0∞)) ω :=
        fun ω => by
          rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            div_eq_mul_inv, mul_comm, Finset.card_filter, Nat.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : X ω (t ω j) < X ω (t ω (j + 1)) <;> simp [Set.indicator, h]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hN_ne),
          lintegral_finsetSum' _ fun j _ =>
            (measurable_const.indicator (hjump_meas j)).aemeasurable]
      have hsum_le : ∑ j ∈ Finset.range N,
            ∫⁻ ω, Set.indicator {ω' | X ω' (t ω' j) < X ω' (t ω' (j + 1))} (fun _ => (1 : ℝ≥0∞)) ω
              ∂P
          ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (E_rate * Δt_hi) :=
        Finset.sum_le_sum fun j _ => by
          rw [lintegral_indicator_const (hjump_meas j), one_mul]; exact hjump_prob j
      calc (N : ℝ≥0∞)⁻¹ * _
          ≤ (N : ℝ≥0∞)⁻¹ * ∑ _j ∈ Finset.range N, ENNReal.ofReal (E_rate * Δt_hi) := by
            gcongr
        _ = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal (E_rate * Δt_hi)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal (Δt_hi * E_rate) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hN_ne (ENNReal.natCast_ne_top N), one_mul,
              mul_comm]
    have hinc_m : Measurable fun ω =>
        ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo)) :=
      ENNReal.measurable_ofReal.comp ((hinc_meas N).div_const _)
    calc (N : ℝ≥0∞)⁻¹ * ∫⁻ ω,
            (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞) ∂P
        = ∫⁻ ω, (N : ℝ≥0∞)⁻¹ *
            (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞) ∂P :=
          (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hN_ne)).symm
      _ ≤ ∫⁻ ω, (g N ω
            + ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo))
            + ENNReal.ofReal ((((Finset.range N).filter fun j =>
                X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ))) ∂P :=
          lintegral_mono hpt
      _ = (∫⁻ ω, g N ω ∂P)
            + (∫⁻ ω, ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo)) ∂P)
            + (∫⁻ ω, ENNReal.ofReal ((((Finset.range N).filter fun j =>
                X ω (t ω j) < X ω (t ω (j + 1))).card : ℝ) / (N : ℝ)) ∂P) := by
          rw [lintegral_add_left (f := fun ω => g N ω
                + ENNReal.ofReal ((X ω (t ω N) - X ω (t ω 0)) / ((N : ℝ) * Δt_lo)))
                ((hg_meas N).add hinc_m),
              lintegral_add_left (hg_meas N)]
      _ ≤ (∫⁻ ω, g N ω ∂P) + ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load)
            + ENNReal.ofReal (Δt_hi * E_rate) := by gcongr
      _ = (∫⁻ ω, g N ω ∂P) + ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (∫⁻ ω, g N ω ∂P) + ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate))
      atTop (nhds (0 + ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate))) :=
    hg_int_tendsto.add tendsto_const_nhds
  rw [zero_add] at hlim_rhs
  calc limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * ∫⁻ ω,
          (((Finset.range N).filter fun j => 0 < backlog (X ω) (t ω j)).card : ℝ≥0∞) ∂P) atTop
      ≤ limsup (fun N : ℕ => (∫⁻ ω, g N ω ∂P)
          + ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate)) atTop := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        exact hstep N hN1
    _ = ENNReal.ofReal ((Δt_hi / Δt_lo) * E_load + Δt_hi * E_rate) := hlim_rhs.limsup_eq

/-- Exact dyadic Chebyshev tail of `backlog X t > x` for a `switchedCox` process at ANY fixed
time `t` and threshold `x > 0` (with load `≤ 1 / 4` everywhere), requiring **zero** past cutoff
or stationarity:
`P_ω(backlog X t > x) ≤ (1/x) E[X t - X (t - x)] + ∑' k, 32 * V_k / ((2^k + 2)^2 * x^2)`. -/
theorem switchedCox_backlog_gt_dyadic_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ : ℤ → ℝ} {M₁ M₂ : ℤ → ℝ}
    (hcont₁ : ∀ m, Continuous (rate₁ m)) (hcont₂ : ∀ m, Continuous (rate₂ m))
    (hnn₁ : ∀ m u, 0 ≤ rate₁ m u) (hnn₂ : ∀ m u, 0 ≤ rate₂ m u)
    (hbdd₁ : ∀ m u, rate₁ m u ≤ M₁ m) (hbdd₂ : ∀ m u, rate₂ m u ≤ M₂ m)
    (hm₁ : ∀ m, 0 ≤ mean₁ m) (hm₂ : ∀ m, 0 ≤ mean₂ m)
    {cell₁ cell₂ : Ω → ℤ → Cells}
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω =>
      if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μΩ)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) μΩ)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) μΩ)
    (hload4 : ∀ m u, mean₁ m * rate₁ m u + mean₂ m * rate₂ m u ≤ 1 / 4)
    {t x : ℝ} (hx : 0 < x) :
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Iload : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (mean₁ m * (regimeCumIntensity sw lamSw rate₁ m b - regimeCumIntensity sw lamSw rate₁ m a)
         + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m b
              - regimeCumIntensity sw lamSw rate₂ m a))
    let Ivar : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
         + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    μΩ {ω | x < backlog (X ω) t}
      ≤ ENNReal.ofReal (Iload (t - x) t / x)
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - 2 ^ (k + 1) * x) t
            / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) := by
  intro X Iload Ivar
  let raw : Ω → Time → ℝ := fun ω =>
    switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂
      (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
  have hraw_mono : ∀ ω, Monotone (raw ω) := fun ω =>
    switchedCoxRaw_monotone hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂ hm₁ hm₂
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hX_le : ∀ ω a b, a ≤ b → X ω b - X ω a ≤ raw ω b - raw ω a := fun ω a b hab => by
    by_cases ht : Tame (raw ω)
    · rw [show X ω = raw ω from switchedCox_eq_raw ht (hraw_mono ω)]
    · have h0 : X ω = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
      rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono ω hab)
  -- Decompose `{x < backlog X t}` into `[t - x, t]` and dyadic shells `[t - 2^{k+1} x, t - 2^k x]`
  have hcov : {ω | x < backlog (X ω) t}
      ⊆ {ω | x < raw ω t - raw ω (t - x)}
        ∪ ⋃ k : ℕ, {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)} := by
    intro ω hgt
    have hX_tame : Tame (X ω) := switchedCox_tame ..
    have hX_mono : Monotone (X ω) := switchedCox_monotone ..
    have hbl := isBacklog_backlog hX_tame hX_mono t
    have hgt' : x < backlog (X ω) t := hgt
    have hex : ∃ s ≤ t, x < X ω t - X ω s - (t - s) := by
      by_contra hall; push Not at hall
      have hle : backlog (X ω) t ≤ x := hbl.2 fun y hy => by
        rcases hy with ⟨s, hst, rfl⟩; exact hall s hst
      linarith
    obtain ⟨s, hst, hsgt⟩ := hex
    by_cases hrec : t - x ≤ s
    · left
      show x < raw ω t - raw ω (t - x)
      have h1 : X ω t - X ω s ≤ raw ω t - raw ω s := hX_le ω s t hst
      have h2 : raw ω (t - x) ≤ raw ω s := hraw_mono ω hrec
      linarith
    · right
      have hdx : x < t - s := by linarith
      have hexk : ∃ k : ℕ, (2 : ℝ) ^ k * x ≤ t - s ∧ t - s < (2 : ℝ) ^ (k + 1) * x := by
        have hq : 1 ≤ (t - s) / x := (one_le_div hx).mpr hdx.le
        obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / x)
        have hmem : ∃ m : ℕ, (t - s) / x < (2 : ℝ) ^ m := by
          refine ⟨k, hk.trans ?_⟩
          exact_mod_cast Nat.lt_two_pow_self (n := k)
        let m := Nat.find hmem
        have hm_gt : (t - s) / x < (2 : ℝ) ^ m := Nat.find_spec hmem
        have hm_pos : 0 < m := by
          by_contra hm0; push Not at hm0
          have hm_eq : m = 0 := by omega
          rw [hm_eq, pow_zero] at hm_gt; linarith
        refine ⟨m - 1, ?_, ?_⟩
        · have hle : (2 : ℝ) ^ (m - 1) ≤ (t - s) / x := by
            by_contra hlt; push Not at hlt
            exact Nat.find_min hmem (by omega) hlt
          exact (le_div_iff₀ hx).mp hle
        · have heq : m - 1 + 1 = m := by omega
          rw [heq]; exact (div_lt_iff₀ hx).mp hm_gt
      obtain ⟨k, hklo, hkhi⟩ := hexk
      rw [Set.mem_iUnion]; refine ⟨k, ?_⟩
      show ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)
      have h1 : t - 2 ^ (k + 1) * x ≤ s := by linarith
      have h2 : raw ω (t - 2 ^ (k + 1) * x) ≤ raw ω s := hraw_mono ω h1
      have h3 : X ω t - X ω s ≤ raw ω t - raw ω s := hX_le ω s t hst
      linarith
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hcell_mom : ∀ (cell : Ω → Cells) (hl : HasLaw cell (cellsLaw 1 unitExp) μΩ)
      {a b μ : ℝ}, a ≤ b →
      MemLp (fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a)) 2 μΩ
        ∧ (∫ ω, μ * (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = μ * (b - a))
        ∧ Var[fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a); μΩ]
            = 2 * μ ^ 2 * (b - a) := fun cell hl a b μ hab => by
    have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
        (pauseLaw (Real.toNNReal (b - a)) unitExp) μΩ := by
      have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
      rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
    have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2 μΩ := by
      have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
      rw [← hlaw_sub.map_eq] at h
      exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
    have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = b - a := by
      have h := hlaw_sub.integral_comp (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      dsimp only [Function.comp_apply] at h
      rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    have hvar0 : Var[fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a; μΩ]
        = 2 * (b - a) := by
      rw [← variance_id_map hlaw_sub.aemeasurable, hlaw_sub.map_eq]
      show Var[fun x : ℝ => x; pauseLaw (Real.toNNReal (b - a)) unitExp] = 2 * (b - a)
      rw [variance_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    refine ⟨hmem0.const_mul μ, ?_, ?_⟩
    · show ∫ ω, μ * (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂μΩ = μ * (b - a)
      rw [integral_const_mul, hint0]
    · show Var[fun ω => μ * (pausedPath (cell ω) b - pausedPath (cell ω) a); μΩ] = _
      rw [variance_const_mul, hvar0]; ring
  -- Helper: exact mean and variance of `raw ω t - raw ω s` for any `s ≤ t`
  have hraw_stats : ∀ {s : Time}, s ≤ t →
      MemLp (fun ω => raw ω t - raw ω s) 2 μΩ
        ∧ (∫ ω, (raw ω t - raw ω s) ∂μΩ = Iload s t)
        ∧ Var[fun ω => raw ω t - raw ω s; μΩ] = Ivar s t := fun {s} hst => by
    let S : Finset ℤ := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
    let K : Finset (Fin 2 × ℤ) := Finset.univ ×ˢ S
    let g : (k : Fin 2 × ℤ) → Cells → ℝ := fun k c =>
      if k.1 = 0 then mean₁ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 t)
        - pausedPath c (regimeCumIntensity sw lamSw rate₁ k.2 s))
      else mean₂ k.2 * (pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 t)
        - pausedPath c (regimeCumIntensity sw lamSw rate₂ k.2 s))
    let Z : Fin 2 × ℤ → Ω → ℝ := fun k ω => g k (if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
    have hZ_ind : iIndepFun Z μΩ := hind.comp g fun ⟨ph, _⟩ => by
      fin_cases ph <;>
        exact measurable_const.mul ((measurable_pausedPath _).sub (measurable_pausedPath _))
    have hZ_mom : ∀ k : Fin 2 × ℤ, MemLp (Z k) 2 μΩ
        ∧ (∫ ω, Z k ω ∂μΩ = if k.1 = 0
            then mean₁ k.2 * (regimeCumIntensity sw lamSw rate₁ k.2 t
              - regimeCumIntensity sw lamSw rate₁ k.2 s)
            else mean₂ k.2 * (regimeCumIntensity sw lamSw rate₂ k.2 t
              - regimeCumIntensity sw lamSw rate₂ k.2 s))
        ∧ Var[Z k; μΩ] = if k.1 = 0
            then 2 * mean₁ k.2 ^ 2 * (regimeCumIntensity sw lamSw rate₁ k.2 t
              - regimeCumIntensity sw lamSw rate₁ k.2 s)
            else 2 * mean₂ k.2 ^ 2 * (regimeCumIntensity sw lamSw rate₂ k.2 t
              - regimeCumIntensity sw lamSw rate₂ k.2 s) := fun ⟨ph, m⟩ => by
      fin_cases ph
      · simpa [Z, g] using hcell_mom (fun ω => cell₁ ω m) (hlaw₁ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) hst) (μ := mean₁ m)
      · simpa [Z, g] using hcell_mom (fun ω => cell₂ ω m) (hlaw₂ m)
          (regimeCumIntensity_mono hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) hst) (μ := mean₂ m)
    have hraw_eq : (fun ω => raw ω t - raw ω s) = ∑ k ∈ K, Z k := by
      funext ω; rw [Finset.sum_apply]
      dsimp only [raw]
      rw [switchedCoxRaw_sub_eq_sum_fp hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl,
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by simp only [Z, g, ↓reduceIte, h10]
    rw [hraw_eq]
    refine ⟨memLp_finsetSum' K fun k _ => (hZ_mom k).1, ?_, ?_⟩
    · rw [show ∫ ω, (∑ k ∈ K, Z k) ω ∂μΩ = ∫ ω, ∑ k ∈ K, Z k ω ∂μΩ from by
        congr 1; funext ω; exact Finset.sum_apply ω K Z]
      rw [integral_finsetSum K fun k _ => ((hZ_mom k).1).integrable one_le_two,
        Finset.sum_product, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.1; have h1' := (hZ_mom (1, m)).2.1
      simp only [↓reduceIte, h10] at h0 h1'; rw [h0, h1']
    · rw [IndepFun.variance_sum (s := K) (fun k _ => (hZ_mom k).1)
        (fun a _ b _ hne => hZ_ind.indepFun hne), Finset.sum_product, Fin.sum_univ_two,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h0 := (hZ_mom (0, m)).2.2; have h1' := (hZ_mom (1, m)).2.2
      simp only [↓reduceIte, h10] at h0 h1'; rw [h0, h1']
  -- Recent window Markov bound
  have hrec_bd : μΩ {ω | x < raw ω t - raw ω (t - x)} ≤ ENNReal.ofReal (Iload (t - x) t / x) := by
    have hst := hraw_stats (s := t - x) (by linarith)
    have hint : Integrable (fun ω => raw ω t - raw ω (t - x)) μΩ := hst.1.integrable one_le_two
    have hnn : ∀ ω, 0 ≤ raw ω t - raw ω (t - x) := fun ω =>
      sub_nonneg.mpr (hraw_mono ω (by linarith))
    have hmk := mul_meas_ge_le_lintegral₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable) (ENNReal.ofReal x)
    have hsub : {ω | x < raw ω t - raw ω (t - x)}
        ⊆ {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (raw ω t - raw ω (t - x))} := fun ω h =>
      ENNReal.ofReal_le_ofReal (le_of_lt h)
    have hmul : ENNReal.ofReal x * μΩ {ω | x < raw ω t - raw ω (t - x)}
        ≤ ENNReal.ofReal (Iload (t - x) t) := by
      calc _ ≤ ENNReal.ofReal x *
                μΩ {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (raw ω t - raw ω (t - x))} := by
              gcongr
        _ ≤ ∫⁻ ω, ENNReal.ofReal (raw ω t - raw ω (t - x)) ∂μΩ := hmk
        _ = ENNReal.ofReal (∫ ω, (raw ω t - raw ω (t - x)) ∂μΩ) :=
            (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
        _ = ENNReal.ofReal (Iload (t - x) t) := by rw [hst.2.1]
    have hx_ne0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hx).ne'
    rw [ENNReal.ofReal_div_of_pos hx, ENNReal.le_div_iff_mul_le (Or.inl hx_ne0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmul
  -- Dyadic shell Chebyshev bound for each `k : ℕ`
  have hshell_bd : ∀ k : ℕ,
      μΩ {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)}
        ≤ ENNReal.ofReal (Ivar (t - 2 ^ (k + 1) * x) t
            / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) := fun k => by
    set s := t - (2 : ℝ) ^ (k + 1) * x
    have hst_le : s ≤ t := by
      have : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * x := by positivity
      linarith
    have hst := hraw_stats hst_le
    -- Mean is at most `(1/4) * (t - s) = (2^k / 2) * x`
    have hmean_le : Iload s t ≤ (1 / 4 : ℝ) * (t - s) := by
      set S := Finset.Icc (regimeIdx sw lamSw s) (regimeIdx sw lamSw t)
      have hterm : ∀ m ∈ S,
          mean₁ m * (regimeCumIntensity sw lamSw rate₁ m t - regimeCumIntensity sw lamSw rate₁ m s)
          + mean₂ m * (regimeCumIntensity sw lamSw rate₂ m t
              - regimeCumIntensity sw lamSw rate₂ m s)
          = ∫ u in s..t, if regimeIdx sw lamSw u = m
              then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0 := fun m _ => by
        have hi1 := (intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
          s t).const_mul (mean₁ m)
        have hi2 := (intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
          s t).const_mul (mean₂ m)
        rw [regimeCumIntensity_sub hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m) s t,
          regimeCumIntensity_sub hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m) s t,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr fun u _ => by split_ifs <;> ring
      have hint_m : ∀ m ∈ S, IntervalIntegrable
          (fun u => if regimeIdx sw lamSw u = m
            then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume s t := fun m _ =>
        (((intervalIntegrable_regimeRate hswm hlam m (hcont₁ m) (hnn₁ m) (hbdd₁ m)
          s t).const_mul (mean₁ m)).add
         ((intervalIntegrable_regimeRate hswm hlam m (hcont₂ m) (hnn₂ m) (hbdd₂ m)
          s t).const_mul (mean₂ m))).congr fun _ _ => by split_ifs <;> ring
      change ∑ m ∈ S, _ ≤ _
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_m]
      have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ S, if regimeIdx sw lamSw u = m
          then mean₁ m * rate₁ m u + mean₂ m * rate₂ m u else 0) volume s t := by
        convert IntervalIntegrable.sum S hint_m using 1; funext u; rw [Finset.sum_apply]
      refine (intervalIntegral.integral_mono_on hst_le hsum_int intervalIntegrable_const
        fun u hu => ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      have hmem : regimeIdx sw lamSw u ∈ S :=
        Finset.mem_Icc.mpr ⟨regimeIdx_mono hswm hlam hu.1, regimeIdx_mono hswm hlam hu.2⟩
      rw [Finset.sum_ite_eq S (regimeIdx sw lamSw u), ite_eq_left hmem]
      exact hload4 _ u
    have hmean_bd : ∫ ω, (raw ω t - raw ω s) ∂μΩ ≤ ((2 : ℝ) ^ k / 2) * x := by
      rw [hst.2.1]; refine hmean_le.trans_eq ?_
      dsimp only [s]; rw [pow_succ]; ring
    have hdev_pos : 0 < ((2 : ℝ) ^ k / 2 + 1) * x := by positivity
    have hsub : {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω s}
        ⊆ {ω | ((2 : ℝ) ^ k / 2 + 1) * x
            ≤ |(raw ω t - raw ω s) - ∫ ω', (raw ω' t - raw ω' s) ∂μΩ|} := fun ω hω => by
      have hlt : ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω s := hω
      have h1 : ((2 : ℝ) ^ k / 2 + 1) * x
          ≤ (raw ω t - raw ω s) - ∫ ω', (raw ω' t - raw ω' s) ∂μΩ := by linarith
      exact h1.trans (le_abs_self _)
    have hcheb := meas_ge_le_variance_div_sq hst.1 hdev_pos
    rw [hst.2.2] at hcheb
    exact (measure_mono hsub).trans hcheb
  calc μΩ {ω | x < backlog (X ω) t}
      ≤ μΩ {ω | x < raw ω t - raw ω (t - x)}
        + μΩ (⋃ k : ℕ, {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)}) :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Iload (t - x) t / x)
        + ∑' k : ℕ, μΩ {ω | ((2 : ℝ) ^ k + 1) * x < raw ω t - raw ω (t - 2 ^ (k + 1) * x)} :=
        add_le_add hrec_bd (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal (Iload (t - x) t / x)
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - 2 ^ (k + 1) * x) t
            / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) :=
        add_le_add le_rfl (tsum_le_tsum hshell_bd)

end GenericSwitchedCoxFullPrior

/-! ## Section 3: Full-prior Cox episode loads, jump rates, RX backlog tail, & non-Cox loss -/

section FullPriorCoxAndLoss

/-- Elementary AM-GM bound `sigmoid x ≤ (1 / 2) * exp (x / 2)` for all `x : ℝ`. -/
theorem sigmoid_le_half_exp_half (x : ℝ) : sigmoid x ≤ (1 / 2) * Real.exp (x / 2) := by
  unfold sigmoid
  have he : 0 < Real.exp (-x / 2) := Real.exp_pos _
  have hsq : 0 ≤ (1 - Real.exp (-x / 2)) ^ 2 := sq_nonneg _
  have hexp : Real.exp (-x / 2) * Real.exp (-x / 2) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hge : 2 * Real.exp (-x / 2) ≤ 1 + Real.exp (-x) := by nlinarith
  have hinv := inv_anti₀ (by positivity : 0 < 2 * Real.exp (-x / 2)) hge
  refine hinv.trans_eq ?_
  rw [mul_inv, ← Real.exp_neg, show -(-x / 2) = x / 2 by ring, one_div]

/-- Elementary Young bound `sigmoid x ^ 5 ≤ (256 / 3125) * exp x` for all `x : ℝ` (no `rpow`!). -/
theorem sigmoid_pow_five_le_exp (x : ℝ) : sigmoid x ^ 5 ≤ (256 / 3125) * Real.exp x := by
  have h1 := sigmoid_le_young_exp (p := 1 / 5) (by norm_num) (by norm_num) x
  have h5 := pow_le_pow_left₀ (sigmoid_pos x).le h1 5
  refine h5.trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 5),
    ← Real.exp_natCast_mul]
  have he1 : (1 / 5 : ℝ) ^ ((1 / 5 : ℝ) * (5 : ℕ)) = 1 / 5 := by
    rw [show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, Real.rpow_one]
  have he4 : (1 - 1 / 5 : ℝ) ^ ((1 - 1 / 5 : ℝ) * (5 : ℕ)) = 256 / 625 := by
    rw [show (1 - 1 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hex : (5 : ℕ) * (1 / 5 * x) = x := by push_cast; ring
  rw [he1, he4, hex]; ring

/-- Convex-combination reciprocal bound `(w * m₁ + (1 - w) * m₂)⁻¹ ≤ m₁⁻¹ + m₂⁻¹` for
`w ∈ (0, 1)` and `m₁, m₂ > 0`. -/
theorem inv_convex_comb_le {w m₁ m₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (w * m₁ + (1 - w) * m₂)⁻¹ ≤ m₁⁻¹ + m₂⁻¹ := by
  have hden : 0 < w * m₁ + (1 - w) * m₂ := by nlinarith
  rw [inv_le_iff_one_le_mul₀' hden]
  have hmul : (w * m₁ + (1 - w) * m₂) * (m₁⁻¹ + m₂⁻¹)
      = w + (1 - w) + w * (m₁ / m₂) + (1 - w) * (m₂ / m₁) := by
    field_simp [hm₁.ne', hm₂.ne']; ring
  rw [hmul]
  have h1 : 0 ≤ w * (m₁ / m₂) := by positivity
  have h2 : 0 ≤ (1 - w) * (m₂ / m₁) := by nlinarith [div_pos hm₂ hm₁]
  linarith

/-- Master regime-weighted sum integration over `hyperMeasure`: if `C θ m` (`≥ 0`) is independent
of the switching coordinates `Ssw` for each `m : ℤ` and satisfies `∫⁻ θ, ofReal (C θ m) ≤ C_bar`,
then `∫⁻ θ, ofReal (∑ m ∈ Icc (reg s) (reg t), C θ m * len θ m) ≤ ofReal (C_bar * (t - s))`. -/
theorem hyperMeasure_regime_weighted_sum_le
    {Ssw : Set (HyperCoord H R)}
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : ((k : Ssw) → k.1.Val) → Time → ℝ} {lamSw' : ((k : Ssw) → k.1.Val) → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun k => θ k.1)
    (hlam_eq : ∀ θ, lamSw θ = lamSw' fun k => θ k.1)
    (hsw_m : ∀ u, Measurable fun v => sw' v u)
    (hsw_rc : ∀ v u, ContinuousWithinAt (sw' v) (Set.Ici u) u)
    (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_m : Measurable lamSw') (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    {C : HyperSpace H R → ℤ → ℝ} {C_bar : ℝ}
    (hC_nn : ∀ θ m, 0 ≤ C θ m) (hC_bar : 0 ≤ C_bar)
    (hC_meas : ∀ m, Measurable fun θ => C θ m)
    (hC_ind : ∀ m, IndepFun (fun θ => ENNReal.ofReal (C θ m))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hC_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (C θ m) ∂hyperMeasure ≤ ENNReal.ofReal C_bar)
    {s t : Time} (hst : s ≤ t) :
    ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
        (regimeIdx (sw θ) (lamSw θ) t),
        C θ m * (∫ u in s..t, if regimeIdx (sw θ) (lamSw θ) u = m then (1 : ℝ) else 0))
        ∂hyperMeasure
      ≤ ENNReal.ofReal (C_bar * (t - s)) := by
  let len' : ((k : Ssw) → k.1.Val) → ℤ → ℝ := fun v m =>
    ∫ u in s..t, if regimeIdx (sw' v) (lamSw' v) u = m then (1 : ℝ) else 0
  let len : HyperSpace H R → ℤ → ℝ := fun θ m =>
    ∫ u in s..t, if regimeIdx (sw θ) (lamSw θ) u = m then (1 : ℝ) else 0
  have hlen_eq : ∀ θ m, len θ m = len' (fun k => θ k.1) m := fun θ m => by
    dsimp only [len, len']; rw [hsw_eq θ, hlam_eq θ]
  have hlen'_m : ∀ m, Measurable fun v => len' v m := fun m => by
    have hreg := measurable_regimeIdx_uncurry hsw_m hsw_rc hlam_m
    have hms : MeasurableSet {p : ((k : Ssw) → k.1.Val) × Time |
        regimeIdx (sw' p.1) (lamSw' p.1) p.2 = m} :=
      (measurableSet_singleton m).preimage hreg
    have hint_m : Measurable fun p : ((k : Ssw) → k.1.Val) × Time =>
        if regimeIdx (sw' p.1) (lamSw' p.1) p.2 = m then (1 : ℝ) else 0 :=
      measurable_const.ite hms measurable_const
    have heq : (fun v => len' v m) = fun v =>
        ∫ u, (if regimeIdx (sw' v) (lamSw' v) u = m then (1 : ℝ) else 0)
          ∂(volume.restrict (Set.Ioc s t)) := by
      funext v; dsimp only [len']; rw [intervalIntegral.integral_of_le hst]
    rw [heq]
    exact (hint_m.stronglyMeasurable.integral_prod_right').measurable
  have hlen_m : ∀ m, Measurable fun θ : HyperSpace H R => len θ m := fun m => by
    have heq : (fun θ : HyperSpace H R => len θ m)
        = (fun v => len' v m) ∘ fun θ (k : Ssw) => θ k.1 := funext fun θ => hlen_eq θ m
    rw [heq]
    exact (hlen'_m m).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1)
  have hlen_zero_of_not_mem : ∀ θ m,
      m ∉ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t) →
      len θ m = 0 := fun θ m hm => by
    dsimp only [len]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
    · exact intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hst] at hu
    rw [ite_eq_right]
    intro heq
    exact hm (Finset.mem_Icc.mpr (heq ▸ ⟨regimeIdx_mono (hsw_mono θ) (hlam_nn θ) hu.1,
      regimeIdx_mono (hsw_mono θ) (hlam_nn θ) hu.2⟩))
  have hpt_eq : ∀ θ : HyperSpace H R,
      ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
          (regimeIdx (sw θ) (lamSw θ) t), C θ m * len θ m)
        = ∑' m : ℤ, ENNReal.ofReal (C θ m) * ENNReal.ofReal (len θ m) := fun θ => by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
        mul_nonneg (hC_nn θ m) (regime_len_nonneg hst m)]
    rw [tsum_eq_sum (s := Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
        (regimeIdx (sw θ) (lamSw θ) t))]
    · exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_mul (hC_nn θ m)
    · intro m hm; rw [hlen_zero_of_not_mem θ m hm, ENNReal.ofReal_zero, mul_zero]
  have hlen_tsum : ∀ θ : HyperSpace H R,
      (∑' m : ℤ, ENNReal.ofReal (len θ m)) = ENNReal.ofReal (t - s) := fun θ => by
    rw [tsum_eq_sum (s := Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
        (regimeIdx (sw θ) (lamSw θ) t))]
    · rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => regime_len_nonneg hst m,
        regime_len_sum_eq (hsw_mono θ) (hlam_nn θ) hst]
    · intro m hm; rw [hlen_zero_of_not_mem θ m hm, ENNReal.ofReal_zero]
  change ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
      (regimeIdx (sw θ) (lamSw θ) t), C θ m * len θ m) ∂hyperMeasure ≤ _
  simp_rw [hpt_eq]
  rw [lintegral_tsum (f := fun m θ => ENNReal.ofReal (C θ m) * ENNReal.ofReal (len θ m)) fun m =>
    ((ENNReal.measurable_ofReal.comp (hC_meas m)).mul
      (ENNReal.measurable_ofReal.comp (hlen_m m))).aemeasurable]
  have hterm_le : ∀ m : ℤ,
      ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (C θ m) * ENNReal.ofReal (len θ m) ∂hyperMeasure
        ≤ ENNReal.ofReal C_bar * ∫⁻ θ : HyperSpace H R, ENNReal.ofReal (len θ m) ∂hyperMeasure :=
    fun m => by
      have hind_m : IndepFun (fun θ : HyperSpace H R => ENNReal.ofReal (C θ m))
          (fun θ : HyperSpace H R => ENNReal.ofReal (len θ m)) hyperMeasure := by
        have hcomp := (hC_ind m).comp measurable_id (ENNReal.measurable_ofReal.comp (hlen'_m m))
        have heq : ((ENNReal.ofReal ∘ fun v => len' v m) ∘ fun θ (k : Ssw) => θ k.1)
            = fun θ => ENNReal.ofReal (len θ m) := funext fun θ => by
          dsimp only [Function.comp_apply]; rw [hlen_eq θ m]
        rwa [Function.id_comp, heq] at hcomp
      rw [lintegral_mul_of_indepFun (f := fun θ => ENNReal.ofReal (C θ m))
        (g := fun θ => ENNReal.ofReal (len θ m))
        (ENNReal.measurable_ofReal.comp (hC_meas m))
        (ENNReal.measurable_ofReal.comp (hlen_m m)) hind_m]
      gcongr; exact hC_int m
  calc ∑' m : ℤ, ∫⁻ θ, ENNReal.ofReal (C θ m) * ENNReal.ofReal (len θ m) ∂hyperMeasure
      ≤ ∑' m : ℤ, ENNReal.ofReal C_bar * ∫⁻ θ, ENNReal.ofReal (len θ m) ∂hyperMeasure :=
        tsum_le_tsum hterm_le
    _ = ENNReal.ofReal C_bar * ∑' m : ℤ, ∫⁻ θ, ENNReal.ofReal (len θ m) ∂hyperMeasure :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal C_bar * ∫⁻ θ, (∑' m : ℤ, ENNReal.ofReal (len θ m)) ∂hyperMeasure := by
        rw [lintegral_tsum (f := fun m θ => ENNReal.ofReal (len θ m))
          fun m => (ENNReal.measurable_ofReal.comp (hlen_m m)).aemeasurable]
    _ = ENNReal.ofReal C_bar * ENNReal.ofReal (t - s) := by
        simp_rw [hlen_tsum]; rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (C_bar * (t - s)) := (ENNReal.ofReal_mul hC_bar).symm

/-- **Master full-prior `switchedCox` increment & jump-rate theorem:**
for any `switchedCox` process on `UnifiedSpace H R`, if its instantaneous load is bounded by
`L_cap θ m` (independent of `Ssw`, mean `≤ E_load`) and its instantaneous total rate is bounded
by `R_cap θ m` (independent of `Ssw`, mean `≤ E_rate`), then for ALL `s ≤ t`:
1. `∫⁻ p, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure ≤ ENNReal.ofReal (E_load * (t - s))`,
2. `unifiedMeasure {p | X p s < X p t} ≤ ENNReal.ofReal (E_rate * (t - s))`. -/
theorem switchedCox_unified_inc_and_jump_le
    {Ssw : Set (HyperCoord H R)}
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    {sw' : ((k : Ssw) → k.1.Val) → Time → ℝ} {lamSw' : ((k : Ssw) → k.1.Val) → ℝ}
    (hsw_eq : ∀ θ, sw θ = sw' fun k => θ k.1)
    (hlam_eq : ∀ θ, lamSw θ = lamSw' fun k => θ k.1)
    (hsw_0 : ∀ θ, sw θ 0 = 0)
    (hsw_m : ∀ u, Measurable fun v => sw' v u)
    (hsw_rc : ∀ v u, ContinuousWithinAt (sw' v) (Set.Ici u) u)
    (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_m : Measurable lamSw') (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    (hrate₁_m : ∀ m, Measurable fun p : HyperSpace H R × Time => rate₁ p.1 m p.2)
    (hrate₂_m : ∀ m, Measurable fun p : HyperSpace H R × Time => rate₂ p.1 m p.2)
    (hmean₁_m : ∀ m, Measurable fun θ => mean₁ θ m)
    (hmean₂_m : ∀ m, Measurable fun θ => mean₂ θ m)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hlaw₁ : ∀ m, HasLaw (fun ω => cell₁ ω m) (cellsLaw 1 unitExp) dynMeasure)
    (hlaw₂ : ∀ m, HasLaw (fun ω => cell₂ ω m) (cellsLaw 1 unitExp) dynMeasure)
    {L_cap R_cap : HyperSpace H R → ℤ → ℝ} {E_load E_rate : ℝ}
    (hL_nn : ∀ θ m, 0 ≤ L_cap θ m) (hR_nn : ∀ θ m, 0 ≤ R_cap θ m)
    (hEl : 0 ≤ E_load) (hEr : 0 ≤ E_rate)
    (hL_le : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ L_cap θ m)
    (hR_le : ∀ θ m u, rate₁ θ m u + rate₂ θ m u ≤ R_cap θ m)
    (hL_m : ∀ m, Measurable fun θ => L_cap θ m) (hR_m : ∀ m, Measurable fun θ => R_cap θ m)
    (hL_ind : ∀ m, IndepFun (fun θ => ENNReal.ofReal (L_cap θ m))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hR_ind : ∀ m, IndepFun (fun θ => ENNReal.ofReal (R_cap θ m))
        (fun θ (k : Ssw) => θ k.1) hyperMeasure)
    (hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    (hR_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (R_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_rate)
    {s t : Time} (hst : s ≤ t) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    (∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure
        ≤ ENNReal.ofReal (E_load * (t - s)))
      ∧ (unifiedMeasure {p : UnifiedSpace H R | X p s < X p t}
          ≤ ENNReal.ofReal (E_rate * (t - s))) := by
  intro X
  let raw : UnifiedSpace H R → Time → ℝ := fun p =>
    switchedCoxRaw (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
      (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
  have hsw_m' : ∀ u, Measurable fun θ : HyperSpace H R => sw θ u := fun u => by
    have heq : (fun θ : HyperSpace H R => sw θ u)
        = (fun v => sw' v u) ∘ fun θ (k : Ssw) => θ k.1 := funext fun θ => by rw [hsw_eq θ]; rfl
    rw [heq]; exact (hsw_m u).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1)
  have hsw_rc' : ∀ θ u, ContinuousWithinAt (sw θ) (Set.Ici u) u := fun θ u => by
    rw [hsw_eq θ]; exact hsw_rc _ u
  have hlam_m' : Measurable lamSw := by
    have heq : lamSw = lamSw' ∘ fun θ (k : Ssw) => θ k.1 := funext hlam_eq
    rw [heq]; exact hlam_m.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1)
  have hraw_t : Measurable fun p : UnifiedSpace H R => raw p t :=
    measurable_switchedCoxRaw_all hsw_m' hsw_rc' hlam_m' hrate₁_m hrate₂_m hmean₁_m hmean₂_m
      hcell₁_m hcell₂_m t
  have hraw_s : Measurable fun p : UnifiedSpace H R => raw p s :=
    measurable_switchedCoxRaw_all hsw_m' hsw_rc' hlam_m' hrate₁_m hrate₂_m hmean₁_m hmean₂_m
      hcell₁_m hcell₂_m s
  have hraw_mono : ∀ p, Monotone (raw p) := fun p =>
    switchedCoxRaw_monotone (hsw_0 p.1) (hsw_mono p.1) (hlam_nn p.1) (hcont₁ p.1) (hcont₂ p.1)
      (hnn₁ p.1) (hnn₂ p.1) (hbdd₁ p.1) (hbdd₂ p.1) (hm₁ p.1) (hm₂ p.1)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hlen_int : ∀ θ m, IntervalIntegrable
      (fun u => if regimeIdx (sw θ) (lamSw θ) u = m then (1 : ℝ) else 0) volume s t := fun θ m =>
    intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) (phaseRate := fun _ _ => (1 : ℝ)) m
      continuous_const (fun _ => zero_le_one) (M := 1) (fun _ => le_rfl) s t
  constructor
  · -- Part 1: expected increment
    have hX_le : ∀ p : UnifiedSpace H R, X p t - X p s ≤ raw p t - raw p s := fun p => by
      by_cases ht : Tame (raw p)
      · rw [show X p = raw p from switchedCox_eq_raw ht (hraw_mono p)]
      · have h0 : X p = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        rw [h0, sub_self]; exact sub_nonneg.mpr (hraw_mono p hst)
    calc ∫⁻ p, ENNReal.ofReal (X p t - X p s) ∂unifiedMeasure
        ≤ ∫⁻ p, ENNReal.ofReal (raw p t - raw p s) ∂unifiedMeasure :=
          lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hX_le p)
      _ = ∫⁻ θ, ∫⁻ ω, ENNReal.ofReal (raw (θ, ω) t - raw (θ, ω) s) ∂dynMeasure ∂hyperMeasure :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp (hraw_t.sub hraw_s)).aemeasurable
      _ ≤ ∫⁻ θ, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
            (regimeIdx (sw θ) (lamSw θ) t),
            L_cap θ m * (∫ u in s..t, if regimeIdx (sw θ) (lamSw θ) u = m then (1 : ℝ) else 0))
            ∂hyperMeasure := by
          refine lintegral_mono fun θ => ?_
          have hraw_eq : ∀ ω, raw (θ, ω) t - raw (θ, ω) s
              = ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t),
                  (mean₁ θ m * (pausedPath (cell₁ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                    - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s))
                  + mean₂ θ m * (pausedPath (cell₂ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                    - pausedPath (cell₂ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))) :=
            fun ω => switchedCoxRaw_sub_eq_sum_fp (hsw_0 θ) (hsw_mono θ) (hlam_nn θ)
              (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
              (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
          have hcell_int : ∀ (cell : DynSpace H R → Cells)
              (hl : HasLaw cell (cellsLaw 1 unitExp) dynMeasure) {a b μ : ℝ}, a ≤ b → 0 ≤ μ →
              ∫⁻ ω, ENNReal.ofReal (μ * (pausedPath (cell ω) b - pausedPath (cell ω) a))
                ∂dynMeasure = ENNReal.ofReal (μ * (b - a)) := fun cell hl a b μ hab hμ => by
            have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
                (pauseLaw (Real.toNNReal (b - a)) unitExp) dynMeasure := by
              have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
              rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
            have hmem0 : MemLp (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a) 2
                dynMeasure := by
              have h := memLp_two_id_pauseLaw_unitExp (Real.toNNReal (b - a))
              rw [← hlaw_sub.map_eq] at h
              exact (memLp_map_measure_iff h.aestronglyMeasurable hlaw_sub.aemeasurable).mp h
            have hint0 : ∫ ω, (pausedPath (cell ω) b - pausedPath (cell ω) a) ∂dynMeasure
                = b - a := by
              have h := hlaw_sub.integral_comp (f := fun x : ℝ => x)
                measurable_id.aestronglyMeasurable
              dsimp only [Function.comp_apply] at h
              rw [h, integral_id_pauseLaw_unitExp, Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
            rw [← ofReal_integral_eq_lintegral_ofReal ((hmem0.integrable one_le_two).const_mul μ)
              (Eventually.of_forall fun ω =>
                mul_nonneg hμ (sub_nonneg.mpr (pausedPath_monotone _ hab))),
              integral_const_mul, hint0]
          have hI1_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) hst
          have hI2_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) hst
          have hsum_eq : ∫⁻ ω, ENNReal.ofReal (raw (θ, ω) t - raw (θ, ω) s) ∂dynMeasure
              = ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                  (regimeIdx (sw θ) (lamSw θ) t),
                  (mean₁ θ m * (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)
                    + mean₂ θ m * (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))) := by
            have hof : ∀ ω, ENNReal.ofReal (raw (θ, ω) t - raw (θ, ω) s)
                = ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t),
                    (ENNReal.ofReal (mean₁ θ m * (pausedPath (cell₁ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                      - pausedPath (cell₁ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)))
                    + ENNReal.ofReal (mean₂ θ m * (pausedPath (cell₂ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                      - pausedPath (cell₂ ω m)
                        (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)))) := fun ω => by
              rw [hraw_eq ω, ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
                (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI1_nn m))))
                (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI2_nn m))))]
              exact Finset.sum_congr rfl fun m _ => ENNReal.ofReal_add
                (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI1_nn m))))
                (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (pausedPath_monotone _ (hI2_nn m))))
            simp_rw [hof]
            have ha1 : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (mean₁ θ m *
                (pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                  - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s))))
                dynMeasure := fun m =>
              (ENNReal.measurable_ofReal.comp (measurable_const.mul
                ((measurable_pausedPath _).sub (measurable_pausedPath _)))
                ).comp_aemeasurable (hlaw₁ m).aemeasurable
            have ha2 : ∀ m, AEMeasurable (fun ω => ENNReal.ofReal (mean₂ θ m *
                (pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                  - pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))))
                dynMeasure := fun m =>
              (ENNReal.measurable_ofReal.comp (measurable_const.mul
                ((measurable_pausedPath _).sub (measurable_pausedPath _)))
                ).comp_aemeasurable (hlaw₂ m).aemeasurable
            rw [lintegral_finsetSum' _ (f := fun m ω =>
              ENNReal.ofReal (mean₁ θ m * (pausedPath (cell₁ ω m)
                  (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)))
              + ENNReal.ofReal (mean₂ θ m * (pausedPath (cell₂ ω m)
                  (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                - pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))))
              fun m _ => (ha1 m).add (ha2 m),
              ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
                (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (hI1_nn m)))
                (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (hI2_nn m)))]
            refine Finset.sum_congr rfl fun m _ => by
              rw [lintegral_add_left' (ha1 m), hcell_int _ (hlaw₁ m) (hI1_nn m) (hm₁ θ m),
                hcell_int _ (hlaw₂ m) (hI2_nn m) (hm₂ θ m),
                ENNReal.ofReal_add (mul_nonneg (hm₁ θ m) (sub_nonneg.mpr (hI1_nn m)))
                  (mul_nonneg (hm₂ θ m) (sub_nonneg.mpr (hI2_nn m)))]
          rw [hsum_eq]
          refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m _ => ?_)
          rw [regimeCumIntensity_sub (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) s t,
            regimeCumIntensity_sub (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) s t,
            ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add
              ((intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
                (hbdd₁ θ m) s t).const_mul _)
              ((intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
                (hbdd₂ θ m) s t).const_mul _),
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hst
            (((intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
                (hbdd₁ θ m) s t).const_mul _).add
             ((intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
                (hbdd₂ θ m) s t).const_mul _))
            ((hlen_int θ m).const_mul _) fun u _ => ?_
          split_ifs
          · linarith [hL_le θ m u]
          · simp
      _ ≤ ENNReal.ofReal (E_load * (t - s)) :=
          hyperMeasure_regime_weighted_sum_le hsw_eq hlam_eq hsw_m hsw_rc hsw_mono hlam_m hlam_nn
            hL_nn hEl hL_m hL_ind hL_int hst
  · -- Part 2: jump probability
    have hsub : {p : UnifiedSpace H R | X p s < X p t}
        ⊆ {p : UnifiedSpace H R | raw p s < raw p t} := fun p hlt => by
      by_cases ht : Tame (raw p)
      · have h0 : X p = raw p := switchedCox_eq_raw ht (hraw_mono p)
        change X p s < X p t at hlt; rw [h0] at hlt; exact hlt
      · have h0 : X p = fun _ => 0 := by unfold X switchedCox; exact ite_eq_right fun h => ht h.1
        change X p s < X p t at hlt; rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
    have hmeas_raw : MeasurableSet {p : UnifiedSpace H R | raw p s < raw p t} :=
      measurableSet_lt hraw_s hraw_t
    calc unifiedMeasure {p : UnifiedSpace H R | X p s < X p t}
        ≤ unifiedMeasure {p : UnifiedSpace H R | raw p s < raw p t} := measure_mono hsub
      _ = ∫⁻ θ, dynMeasure {ω | raw (θ, ω) s < raw (θ, ω) t} ∂hyperMeasure := by
          unfold unifiedMeasure; rw [Measure.prod_apply hmeas_raw]; rfl
      _ ≤ ∫⁻ θ, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
            (regimeIdx (sw θ) (lamSw θ) t),
            R_cap θ m * (∫ u in s..t, if regimeIdx (sw θ) (lamSw θ) u = m then (1 : ℝ) else 0))
            ∂hyperMeasure := by
          refine lintegral_mono fun θ => ?_
          have hsub_ω : {ω | raw (θ, ω) s < raw (θ, ω) t}
              ⊆ ⋃ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s) (regimeIdx (sw θ) (lamSw θ) t),
                  ({ω | 0 < pausedPath (cell₁ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                    - pausedPath (cell₁ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)}
                   ∪ {ω | 0 < pausedPath (cell₂ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                    - pausedPath (cell₂ ω m)
                      (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)}) := by
            intro ω hlt
            have hpos : 0 < raw (θ, ω) t - raw (θ, ω) s := sub_pos.mpr hlt
            have hraw_eq := switchedCoxRaw_sub_eq_sum_fp (hsw_0 θ) (hsw_mono θ) (hlam_nn θ)
              (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ)
              (mean₁ := mean₁ θ) (mean₂ := mean₂ θ)
              (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _) hst Finset.Subset.rfl
              (path₁ := fun m => pausedPath (cell₁ ω m))
              (path₂ := fun m => pausedPath (cell₂ ω m))
            change raw (θ, ω) t - raw (θ, ω) s = _ at hraw_eq
            rw [hraw_eq] at hpos
            by_contra hno
            simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or,
              not_lt] at hno
            have hsum0 : ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                (regimeIdx (sw θ) (lamSw θ) t),
                (mean₁ θ m * (pausedPath (cell₁ ω m)
                    (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                  - pausedPath (cell₁ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s))
                + mean₂ θ m * (pausedPath (cell₂ ω m)
                    (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                  - pausedPath (cell₂ ω m) (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)))
                ≤ 0 :=
              Finset.sum_nonpos fun m hm => add_nonpos
                (mul_nonpos_of_nonneg_of_nonpos (hm₁ θ m) (hno m hm).1)
                (mul_nonpos_of_nonneg_of_nonpos (hm₂ θ m) (hno m hm).2)
            linarith
          have hcell_pos : ∀ (cell : DynSpace H R → Cells)
              (hl : HasLaw cell (cellsLaw 1 unitExp) dynMeasure) {a b : ℝ}, a ≤ b →
              dynMeasure {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a}
                ≤ ENNReal.ofReal (b - a) := fun cell hl a b hab => by
            have hlaw_sub : HasLaw (fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
                (pauseLaw (Real.toNNReal (b - a)) unitExp) dynMeasure := by
              have h := hasLaw_pausedPath_sub 1 unitExp unitExp_Iic_zero hab
              rw [NNReal.coe_one, one_mul] at h; exact h.comp hl
            have hmap : dynMeasure {ω | 0 < pausedPath (cell ω) b - pausedPath (cell ω) a}
                = (pauseLaw (Real.toNNReal (b - a)) unitExp) (Set.Ioi 0) := by
              change dynMeasure ((fun ω => pausedPath (cell ω) b - pausedPath (cell ω) a)
                ⁻¹' Set.Ioi 0) = _
              rw [← hlaw_sub.map_eq,
                Measure.map_apply_of_aemeasurable hlaw_sub.aemeasurable measurableSet_Ioi]
            rw [hmap]
            simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] using
              pauseLaw_unitExp_pos_le (Real.toNNReal (b - a))
          have hI1_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) hst
          have hI2_nn : ∀ m, regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s
              ≤ regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t := fun m =>
            regimeCumIntensity_mono (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) hst
          have hstep1 : dynMeasure {ω | raw (θ, ω) s < raw (θ, ω) t}
              ≤ ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                  (regimeIdx (sw θ) (lamSw θ) t),
                  ((regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)
                    + (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t
                      - regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s))) := by
            calc _ ≤ ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                        (regimeIdx (sw θ) (lamSw θ) t),
                      (dynMeasure {ω | 0 < pausedPath (cell₁ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t)
                        - pausedPath (cell₁ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)}
                       + dynMeasure {ω | 0 < pausedPath (cell₂ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t)
                        - pausedPath (cell₂ ω m)
                          (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)}) :=
                  (measure_mono hsub_ω).trans ((measure_biUnion_finset_le _ _).trans
                    (Finset.sum_le_sum fun m _ => measure_union_le _ _))
              _ ≤ ∑ m ∈ Finset.Icc (regimeIdx (sw θ) (lamSw θ) s)
                        (regimeIdx (sw θ) (lamSw θ) t),
                      (ENNReal.ofReal (regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m t
                          - regimeCumIntensity (sw θ) (lamSw θ) (rate₁ θ) m s)
                       + ENNReal.ofReal (regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m t
                          - regimeCumIntensity (sw θ) (lamSw θ) (rate₂ θ) m s)) :=
                  Finset.sum_le_sum fun m _ =>
                    add_le_add (hcell_pos _ (hlaw₁ m) (hI1_nn m))
                      (hcell_pos _ (hlaw₂ m) (hI2_nn m))
              _ = _ := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg
                    (sub_nonneg.mpr (hI1_nn m)) (sub_nonneg.mpr (hI2_nn m))]
                  exact Finset.sum_congr rfl fun m _ =>
                    (ENNReal.ofReal_add (sub_nonneg.mpr (hI1_nn m))
                      (sub_nonneg.mpr (hI2_nn m))).symm
          refine hstep1.trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun m _ => ?_))
          rw [regimeCumIntensity_sub (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) s t,
            regimeCumIntensity_sub (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) s t,
            ← intervalIntegral.integral_add
              (intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
                (hbdd₁ θ m) s t)
              (intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
                (hbdd₂ θ m) s t),
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hst
            ((intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₁ θ m) (hnn₁ θ m)
                (hbdd₁ θ m) s t).add
             (intervalIntegrable_regimeRate (hsw_mono θ) (hlam_nn θ) m (hcont₂ θ m) (hnn₂ θ m)
                (hbdd₂ θ m) s t))
            ((hlen_int θ m).const_mul _) fun u _ => ?_
          split_ifs
          · linarith [hR_le θ m u]
          · simp
      _ ≤ ENNReal.ofReal (E_rate * (t - s)) :=
          hyperMeasure_regime_weighted_sum_le hsw_eq hlam_eq hsw_m hsw_rc hsw_mono hlam_m hlam_nn
            hR_nn hEr hR_m hR_ind hR_int hst

/-- Elementary dyadic series bound `∑' k : ℕ, 2 ^ (k + 1) / (2 ^ k / 2 + 1) ^ 2 ≤ 43 / 9`. -/
theorem tsum_dyadic_chebyshev_le :
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2)
      ≤ ENNReal.ofReal (43 / 9) := by
  let a : ℕ → ℝ := fun k => (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by dsimp only [a]; positivity
  have hterm : ∀ k : ℕ, 3 ≤ k → a k ≤ 8 * (1 / 2 : ℝ) ^ k := fun k _ => by
    dsimp only [a]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hden_ge : ((2 : ℝ) ^ k / 2) ^ 2 ≤ ((2 : ℝ) ^ k / 2 + 1) ^ 2 := by nlinarith
    have hdiv : (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2
        ≤ (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    refine hdiv.trans_eq ?_
    rw [pow_succ, one_div, inv_pow]
    field_simp [h2pos.ne']; ring
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := fun m => by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) m]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    rw [show ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m by ring]
    linarith
  have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ≤ 43 / 9 := fun N => by
    rcases le_total N 3 with hle | hge
    · have hsub : Finset.range N ⊆ Finset.range 3 := Finset.range_mono hle
      have h3 : ∑ k ∈ Finset.range 3, a k = 25 / 9 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]; dsimp only [a]; norm_num
      have hle' : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range 3, a k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ha_nn k
      exact hle'.trans (h3.le.trans (by norm_num))
    · have hsp : Finset.range N = Finset.range 3 ∪ Finset.Ico 3 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 N) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range] at hk1; simp only [Finset.mem_Ico] at hk2; omega
      rw [hsp, Finset.sum_union hdisj]
      have h3 : ∑ k ∈ Finset.range 3, a k = 25 / 9 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero]; dsimp only [a]; norm_num
      have htail : ∑ k ∈ Finset.Ico 3 N, a k ≤ 2 := by
        have hbij : ∑ k ∈ Finset.Ico 3 N, a k = ∑ j ∈ Finset.range (N - 3), a (j + 3) := by
          refine Finset.sum_nbij' (fun k => k - 3) (fun j => j + 3) ?_ ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
          · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk; omega
          · intro j _; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
        rw [hbij]
        calc ∑ j ∈ Finset.range (N - 3), a (j + 3)
            ≤ ∑ j ∈ Finset.range (N - 3), (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ =>
                (hterm (j + 3) (by omega)).trans_eq (by rw [pow_add]; ring)
          _ ≤ 2 := hgeom (N - 3)
      linarith
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => ha_nn k]
  exact ENNReal.ofReal_le_ofReal (hfin N)

/-- **Master full-prior random-time dyadic Chebyshev backlog tail
(`switchedCox_unified_backlog_gt_randomTime_le`):**
for ANY `switchedCox` process `X` on `UnifiedSpace H R` with load `≤ 1 / 4` everywhere, and ANY
measurable random time `τ : UnifiedSpace H R → Time` (e.g., `reaches` at a remote receiver) that
depends only on coordinates outside `(P_h, P_d)` — where `sw, lamSw` also lie outside `P_h`, the
regime caps `L_cap, V_cap` lie inside `P_h` (with per-regime expectations `≤ E_load` and
`≤ 2 * C_var`), and the Cox cells `cell₁, cell₂` lie inside `P_d`:
`unifiedMeasure {p | x < backlog (X p) (τ p)} ≤ ENNReal.ofReal (E_load + (86 / 9) * C_var / x)`!
Notice `τ` need NOT be independent of the regime-switching skeleton `(sw, lamSw)`! -/
theorem switchedCox_unified_backlog_gt_randomTime_le
    (P_h : HyperCoord H R → Prop) [DecidablePred P_h]
    (P_d : DynCoord H R → Prop) [DecidablePred P_d]
    {sw : HyperSpace H R → Time → ℝ} {lamSw : HyperSpace H R → ℝ}
    (hsw_0 : ∀ θ, sw θ 0 = 0) (hsw_mono : ∀ θ, Monotone (sw θ))
    (hlam_nn : ∀ θ, 0 ≤ lamSw θ)
    (hsw_indep : ∀ u₁ u₂ v,
      sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = sw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    (hlam_indep : ∀ u₁ u₂ v,
      lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₁, v))
        = lamSw ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u₂, v)))
    {rate₁ rate₂ : HyperSpace H R → ℤ → Time → ℝ}
    {mean₁ mean₂ M₁ M₂ : HyperSpace H R → ℤ → ℝ}
    (hcont₁ : ∀ θ m, Continuous (rate₁ θ m)) (hcont₂ : ∀ θ m, Continuous (rate₂ θ m))
    (hnn₁ : ∀ θ m u, 0 ≤ rate₁ θ m u) (hnn₂ : ∀ θ m u, 0 ≤ rate₂ θ m u)
    (hbdd₁ : ∀ θ m u, rate₁ θ m u ≤ M₁ θ m) (hbdd₂ : ∀ θ m u, rate₂ θ m u ≤ M₂ θ m)
    (hm₁ : ∀ θ m, 0 ≤ mean₁ θ m) (hm₂ : ∀ θ m, 0 ≤ mean₂ θ m)
    (hload4 : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ 1 / 4)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell_ind : ∀ v_d,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      iIndepFun (fun (k : Fin 2 × ℤ) u_d =>
        let ω := (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d, v_d)
        if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2) μ_d)
    (hcell_law₁ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₁ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    (hcell_law₂ : ∀ v_d m,
      let μ_d := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
      HasLaw (fun u_d => cell₂ ((splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm
        (u_d, v_d)) m) (cellsLaw 1 unitExp) μ_d)
    {L_cap V_cap : HyperSpace H R → ℤ → ℝ} {E_load C_var : ℝ}
    (hL_nn : ∀ θ m, 0 ≤ L_cap θ m) (hV_nn : ∀ θ m, 0 ≤ V_cap θ m)
    (hEl : 0 ≤ E_load) (hCv : 0 ≤ C_var)
    (hL_le : ∀ θ m u, mean₁ θ m * rate₁ θ m u + mean₂ θ m * rate₂ θ m u ≤ L_cap θ m)
    (hV_le : ∀ θ m u,
      2 * (mean₁ θ m ^ 2 * rate₁ θ m u + mean₂ θ m ^ 2 * rate₂ θ m u) ≤ V_cap θ m)
    (hL_only : ∀ m u v₁ v₂,
      L_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m
        = L_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m)
    (hV_only : ∀ m u v₁ v₂,
      V_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₁)) m
        = V_cap ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u, v₂)) m)
    (hL_m : ∀ m, Measurable fun θ => L_cap θ m)
    (hV_m : ∀ m, Measurable fun θ => V_cap θ m)
    (hL_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal E_load)
    (hV_int : ∀ m, ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure ≤ ENNReal.ofReal (2 * C_var))
    {τ : UnifiedSpace H R → Time}
    (hτ_indep : ∀ u_h₁ u_h₂ v_h u_d₁ u_d₂ v_d,
      τ ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₁, v_h),
         (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₁, v_d))
        = τ ((splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)).symm (u_h₂, v_h),
             (splitPiEquiv P_d (fun c : DynCoord H R => c.Val)).symm (u_d₂, v_d)))
    {x : ℝ} (hx : 0 < x)
    (hmeas_ev : MeasurableSet {p : UnifiedSpace H R |
      x < backlog (switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1)
        (mean₂ p.1) (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m)))
        (τ p)}) :
    let X : UnifiedSpace H R → Time → ℝ := fun p =>
      switchedCox (sw p.1) (lamSw p.1) (rate₁ p.1) (rate₂ p.1) (mean₁ p.1) (mean₂ p.1)
        (fun m => pausedPath (cell₁ p.2 m)) (fun m => pausedPath (cell₂ p.2 m))
    unifiedMeasure {p : UnifiedSpace H R | x < backlog (X p) (τ p)}
      ≤ ENNReal.ofReal (E_load + (86 / 9) * C_var / x) := by
  intro X
  let eh := splitPiEquiv P_h (fun c : HyperCoord H R => c.Val)
  let ed := splitPiEquiv P_d (fun c : DynCoord H R => c.Val)
  let μh₁ := Measure.infinitePi fun c : {c : HyperCoord H R // P_h c} => hyperCoordLaw c.1
  let μh₂ := Measure.infinitePi fun c : {c : HyperCoord H R // ¬ P_h c} => hyperCoordLaw c.1
  let μd₁ := Measure.infinitePi fun c : {c : DynCoord H R // P_d c} => dynCoordLaw c.1
  let μd₂ := Measure.infinitePi fun c : {c : DynCoord H R // ¬ P_d c} => dynCoordLaw c.1
  have : IsProbabilityMeasure μh₁ := inferInstance
  have : IsProbabilityMeasure μh₂ := inferInstance
  have : IsProbabilityMeasure μd₁ := inferInstance
  have : IsProbabilityMeasure μd₂ := inferInstance
  have hmph : MeasurePreserving eh.symm (μh₁.prod μh₂) hyperMeasure :=
    (measurePreserving_splitPiEquiv P_h (hyperCoordLaw (H := H) (R := R))).symm
  have hmpd : MeasurePreserving ed.symm (μd₁.prod μd₂) dynMeasure :=
    (measurePreserving_splitPiEquiv P_d (dynCoordLaw (H := H) (R := R))).symm
  have hmp_prod : MeasurePreserving (Prod.map eh.symm ed.symm)
      ((μh₁.prod μh₂).prod (μd₁.prod μd₂)) unifiedMeasure := hmph.prod hmpd
  -- Pick canonical witnesses `u0_h, u0_d` (nonempty by probability measure) to fix `v_h, v_d`
  have hne_h₁ : Nonempty ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) :=
    ⟨fun c => (eh (fun k => Classical.choice (by
      have : IsProbabilityMeasure (hyperCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (hyperCoordLaw k)))).1 c⟩
  have hne_d₁ : Nonempty ((c : {c : DynCoord H R // P_d c}) → c.1.Val) :=
    ⟨fun c => (ed (fun k => Classical.choice (by
      have : IsProbabilityMeasure (dynCoordLaw k) := inferInstance
      exact Measure.nonempty_of_neZero (dynCoordLaw k)))).1 c⟩
  obtain ⟨u0_h⟩ := hne_h₁
  obtain ⟨u0_d⟩ := hne_d₁
  -- Per-slice bound over `μh₁` for `L_cap` and `V_cap` (independent of `v_h`!)
  have hL_slice : ∀ v_h m,
      ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁ ≤ ENNReal.ofReal E_load :=
    fun v_h m => by
      have hm_comp : Measurable fun q => ENNReal.ofReal (L_cap (eh.symm q) m) :=
        (ENNReal.measurable_ofReal.comp (hL_m m)).comp hmph.measurable
      have hprod := hmph.lintegral_comp_emb eh.symm.measurableEmbedding
        (fun θ => ENNReal.ofReal (L_cap θ m))
      have hconst : ∀ v_h', (∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h')) m) ∂μh₁)
          = ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁ := fun v_h' =>
        lintegral_congr fun u_h => by rw [hL_only m u_h v_h' v_h]
      have hswap : ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁
          = ∫⁻ θ, ENNReal.ofReal (L_cap θ m) ∂hyperMeasure := by
        rw [← hprod, lintegral_prod_symm _ hm_comp.aemeasurable]
        simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
      rw [hswap]; exact hL_int m
  have hV_slice : ∀ v_h m,
      ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁ ≤ ENNReal.ofReal (2 * C_var) :=
    fun v_h m => by
      have hm_comp : Measurable fun q => ENNReal.ofReal (V_cap (eh.symm q) m) :=
        (ENNReal.measurable_ofReal.comp (hV_m m)).comp hmph.measurable
      have hprod := hmph.lintegral_comp_emb eh.symm.measurableEmbedding
        (fun θ => ENNReal.ofReal (V_cap θ m))
      have hconst : ∀ v_h', (∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h')) m) ∂μh₁)
          = ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁ := fun v_h' =>
        lintegral_congr fun u_h => by rw [hV_only m u_h v_h' v_h]
      have hswap : ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁
          = ∫⁻ θ, ENNReal.ofReal (V_cap θ m) ∂hyperMeasure := by
        rw [← hprod, lintegral_prod_symm _ hm_comp.aemeasurable]
        simp_rw [hconst]; rw [lintegral_const, measure_univ, mul_one]
      rw [hswap]; exact hV_int m
  -- Re-index `unifiedMeasure` onto `(μh₁ × μh₂) × (μd₁ × μd₂)` and disintegrate on `(v_h, v_d)`
  set E := {p : UnifiedSpace H R | x < backlog (X p) (τ p)}
  have hpre_m : MeasurableSet ((Prod.map eh.symm ed.symm) ⁻¹' E) := hmp_prod.measurable hmeas_ev
  rw [← hmp_prod.measure_preimage hmeas_ev.nullMeasurableSet]
  rw [Measure.prod_apply hpre_m]
  have hinner_m : Measurable fun qh => (μd₁.prod μd₂)
      (Prod.mk qh ⁻¹' ((Prod.map eh.symm ed.symm) ⁻¹' E)) :=
    measurable_measure_prodMk_left hpre_m
  rw [lintegral_prod_symm _ hinner_m.aemeasurable]
  -- Swap `μd₁.prod μd₂` into `∫⁻ v_d, ∫⁻ u_d`
  have hrew_d : ∀ u_h v_h,
      (μd₁.prod μd₂) (Prod.mk (u_h, v_h) ⁻¹' ((Prod.map eh.symm ed.symm) ⁻¹' E))
      = ∫⁻ v_d, μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} ∂μd₂ := fun u_h v_h => by
    have hms : MeasurableSet (Prod.mk (u_h, v_h) ⁻¹' ((Prod.map eh.symm ed.symm) ⁻¹' E)) :=
      measurable_prodMk_left hpre_m
    rw [Measure.prod_apply_symm hms]; rfl
  simp_rw [hrew_d]
  -- For each fixed `v_h`, swap `∫⁻ u_h` and `∫⁻ v_d`, then bound pointwise in `(v_h, v_d)`!
  have hslice_v : ∀ v_h,
      ∫⁻ u_h, (∫⁻ v_d, μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} ∂μd₂) ∂μh₁
        ≤ ENNReal.ofReal (E_load + (86 / 9) * C_var / x) := fun v_h => by
    have hm_uv : Measurable fun q : ((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
          ((c : {c : DynCoord H R // ¬ P_d c}) → c.1.Val) =>
        μd₁ {u_d | (eh.symm (q.1, v_h), ed.symm (u_d, q.2)) ∈ E} := by
      let f : (((c : {c : HyperCoord H R // P_h c}) → c.1.Val) ×
          ((c : {c : DynCoord H R // ¬ P_d c}) → c.1.Val)) ×
          ((c : {c : DynCoord H R // P_d c}) → c.1.Val) → UnifiedSpace H R :=
        fun r => (eh.symm (r.1.1, v_h), ed.symm (r.2, r.1.2))
      have hf : Measurable f :=
        (hmph.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk
          (hmpd.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact measurable_measure_prodMk_left (hf hmeas_ev)
    rw [lintegral_lintegral_swap hm_uv.aemeasurable]
    refine (lintegral_mono fun v_d => ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    -- Now `(v_h, v_d)` are FIXED! So `sw₀, lam₀, t₀` are FIXED constants!
    set θ₀ := eh.symm (u0_h, v_h)
    set sw₀ := sw θ₀
    set lam₀ := lamSw θ₀
    set t₀ := τ (eh.symm (u0_h, v_h), ed.symm (u0_d, v_d))
    have hsw_eq : ∀ u_h, sw (eh.symm (u_h, v_h)) = sw₀ := fun u_h => hsw_indep u_h u0_h v_h
    have hlam_eq : ∀ u_h, lamSw (eh.symm (u_h, v_h)) = lam₀ := fun u_h => hlam_indep u_h u0_h v_h
    have ht_eq : ∀ u_h u_d, τ (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) = t₀ := fun u_h u_d =>
      hτ_indep u_h u0_h v_h u_d u0_d v_d
    have hdyad_u : ∀ u_h,
        μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E}
          ≤ ENNReal.ofReal ((∑ m ∈ Finset.Icc (regimeIdx sw₀ lam₀ (t₀ - x))
                (regimeIdx sw₀ lam₀ t₀),
              L_cap (eh.symm (u_h, v_h)) m *
                (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x)
            + ∑' k : ℕ, ENNReal.ofReal ((∑ m ∈ Finset.Icc
                  (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
                V_cap (eh.symm (u_h, v_h)) m *
                  (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀,
                    if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
              / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) := fun u_h => by
      set θ := eh.symm (u_h, v_h)
      have hset : {u_d | (θ, ed.symm (u_d, v_d)) ∈ E}
          = {u_d | x < backlog (switchedCox sw₀ lam₀ (rate₁ θ) (rate₂ θ) (mean₁ θ) (mean₂ θ)
              (fun m => pausedPath (cell₁ (ed.symm (u_d, v_d)) m))
              (fun m => pausedPath (cell₂ (ed.symm (u_d, v_d)) m))) t₀} := by
        ext u_d; simp only [E, Set.mem_ofPred_eq, X]
        dsimp only [θ]; rw [hsw_eq u_h, hlam_eq u_h, ht_eq u_h u_d]
      rw [hset]
      have hdb := switchedCox_backlog_gt_dyadic_le (hsw_0 θ₀) (hsw_mono θ₀) (hlam_nn θ₀)
        (hcont₁ θ) (hcont₂ θ) (hnn₁ θ) (hnn₂ θ) (hbdd₁ θ) (hbdd₂ θ) (hm₁ θ) (hm₂ θ)
        (hcell_ind v_d) (hcell_law₁ v_d) (hcell_law₂ v_d) (hload4 θ) (t := t₀) hx
      refine hdb.trans (add_le_add ?_ (tsum_le_tsum fun k => ?_))
      · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun m _ => ?_) hx.le)
        have hlen_i := intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀)
          (phaseRate := fun _ _ => (1 : ℝ)) m continuous_const (fun _ => zero_le_one)
          (M := 1) (fun _ => le_rfl) (t₀ - x) t₀
        rw [regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
            (hbdd₁ θ m) (t₀ - x) t₀,
          regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
            (hbdd₂ θ m) (t₀ - x) t₀,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add
            ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) (t₀ - x) t₀).const_mul _)
            ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) (t₀ - x) t₀).const_mul _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          (((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) (t₀ - x) t₀).const_mul _).add
           ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) (t₀ - x) t₀).const_mul _))
          (hlen_i.const_mul _) fun u _ => ?_
        split_ifs
        · linarith [hL_le θ m u]
        · simp
      · refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun m _ => ?_) (sq_nonneg _))
        set s_k := t₀ - (2 : ℝ) ^ (k + 1) * x
        have hsk_le : s_k ≤ t₀ := by
          have : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * x := by positivity
          linarith
        have hlen_i := intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀)
          (phaseRate := fun _ _ => (1 : ℝ)) m continuous_const (fun _ => zero_le_one)
          (M := 1) (fun _ => le_rfl) s_k t₀
        rw [regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
            (hbdd₁ θ m) s_k t₀,
          regimeCumIntensity_sub (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
            (hbdd₂ θ m) s_k t₀,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add
            ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) s_k t₀).const_mul _)
            ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) s_k t₀).const_mul _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hsk_le
          (((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₁ θ m) (hnn₁ θ m)
              (hbdd₁ θ m) s_k t₀).const_mul _).add
           ((intervalIntegrable_regimeRate (hsw_mono θ₀) (hlam_nn θ₀) m (hcont₂ θ m) (hnn₂ θ m)
              (hbdd₂ θ m) s_k t₀).const_mul _))
          (hlen_i.const_mul _) fun u _ => ?_
        split_ifs
        · linarith [hV_le θ m u]
        · simp
    -- Now integrate the fixed-`sw₀` finite sums over `u_h` with respect to `μh₁`!
    have hL_sum_int : ∀ a b : Time, a ≤ b →
        ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b),
            L_cap (eh.symm (u_h, v_h)) m *
              (∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) ∂μh₁
          ≤ ENNReal.ofReal (E_load * (b - a)) := fun a b hab => by
      let S := Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b)
      let c_len : ℤ → ℝ := fun m => ∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0
      have hof : ∀ u_h, ENNReal.ofReal (∑ m ∈ S, L_cap (eh.symm (u_h, v_h)) m * c_len m)
          = ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) :=
        fun u_h => by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
            mul_nonneg (hL_nn _ m) (regime_len_nonneg hab m)]
          exact Finset.sum_congr rfl fun m _ => by
            rw [mul_comm, ENNReal.ofReal_mul (regime_len_nonneg hab m)]
      change ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ S, L_cap (eh.symm (u_h, v_h)) m * c_len m) ∂μh₁ ≤ _
      simp_rw [hof]
      have hterm_m : ∀ m, Measurable fun u_h =>
          ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) := fun m =>
        measurable_const.mul ((ENNReal.measurable_ofReal.comp (hL_m m)).comp
          (hmph.measurable.comp (measurable_id.prodMk measurable_const)))
      rw [lintegral_finsetSum' S (f := fun m u_h =>
        ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m))
        fun m _ => (hterm_m m).aemeasurable]
      calc ∑ m ∈ S, ∫⁻ u_h, ENNReal.ofReal (c_len m) * ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m)
              ∂μh₁
          = ∑ m ∈ S, ENNReal.ofReal (c_len m)
              * ∫⁻ u_h, ENNReal.ofReal (L_cap (eh.symm (u_h, v_h)) m) ∂μh₁ :=
            Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal E_load :=
            Finset.sum_le_sum fun m _ => by gcongr; exact hL_slice v_h m
        _ = (∑ m ∈ S, ENNReal.ofReal (c_len m)) * ENNReal.ofReal E_load :=
            (Finset.sum_mul ..).symm
        _ = ENNReal.ofReal (b - a) * ENNReal.ofReal E_load := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => regime_len_nonneg hab m,
              regime_len_sum_eq (hsw_mono θ₀) (hlam_nn θ₀) hab]
        _ = ENNReal.ofReal (E_load * (b - a)) := by
            rw [mul_comm, ← ENNReal.ofReal_mul hEl]
    have hV_sum_int : ∀ a b : Time, a ≤ b →
        ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b),
            V_cap (eh.symm (u_h, v_h)) m *
              (∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) ∂μh₁
          ≤ ENNReal.ofReal (2 * C_var * (b - a)) := fun a b hab => by
      let S := Finset.Icc (regimeIdx sw₀ lam₀ a) (regimeIdx sw₀ lam₀ b)
      let c_len : ℤ → ℝ := fun m => ∫ u in a..b, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0
      have hof : ∀ u_h, ENNReal.ofReal (∑ m ∈ S, V_cap (eh.symm (u_h, v_h)) m * c_len m)
          = ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) :=
        fun u_h => by
          rw [ENNReal.ofReal_sum_of_nonneg fun m _ =>
            mul_nonneg (hV_nn _ m) (regime_len_nonneg hab m)]
          exact Finset.sum_congr rfl fun m _ => by
            rw [mul_comm, ENNReal.ofReal_mul (regime_len_nonneg hab m)]
      change ∫⁻ u_h, ENNReal.ofReal (∑ m ∈ S, V_cap (eh.symm (u_h, v_h)) m * c_len m) ∂μh₁ ≤ _
      simp_rw [hof]
      have hterm_m : ∀ m, Measurable fun u_h =>
          ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) := fun m =>
        measurable_const.mul ((ENNReal.measurable_ofReal.comp (hV_m m)).comp
          (hmph.measurable.comp (measurable_id.prodMk measurable_const)))
      rw [lintegral_finsetSum' S (f := fun m u_h =>
        ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m))
        fun m _ => (hterm_m m).aemeasurable]
      calc ∑ m ∈ S, ∫⁻ u_h, ENNReal.ofReal (c_len m) * ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m)
              ∂μh₁
          = ∑ m ∈ S, ENNReal.ofReal (c_len m)
              * ∫⁻ u_h, ENNReal.ofReal (V_cap (eh.symm (u_h, v_h)) m) ∂μh₁ :=
            Finset.sum_congr rfl fun m _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∑ m ∈ S, ENNReal.ofReal (c_len m) * ENNReal.ofReal (2 * C_var) :=
            Finset.sum_le_sum fun m _ => by gcongr; exact hV_slice v_h m
        _ = (∑ m ∈ S, ENNReal.ofReal (c_len m)) * ENNReal.ofReal (2 * C_var) :=
            (Finset.sum_mul ..).symm
        _ = ENNReal.ofReal (b - a) * ENNReal.ofReal (2 * C_var) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => regime_len_nonneg hab m,
              regime_len_sum_eq (hsw_mono θ₀) (hlam_nn θ₀) hab]
        _ = ENNReal.ofReal (2 * C_var * (b - a)) := by
            rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hrec_m : Measurable fun u_h => ENNReal.ofReal ((∑ m ∈ Finset.Icc
          (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
        L_cap (eh.symm (u_h, v_h)) m *
          (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x) :=
      ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
        ((hL_m m).comp (hmph.measurable.comp (measurable_id.prodMk measurable_const))).mul_const _)
        |>.div_const _)
    have hsh_m : ∀ k : ℕ, Measurable fun u_h => ENNReal.ofReal ((∑ m ∈ Finset.Icc
          (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
        V_cap (eh.symm (u_h, v_h)) m *
          (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
        / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) := fun k =>
      ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun m _ =>
        ((hV_m m).comp (hmph.measurable.comp (measurable_id.prodMk measurable_const))).mul_const _)
        |>.div_const _)
    have hrec_int : ∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
          (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
        L_cap (eh.symm (u_h, v_h)) m *
          (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x) ∂μh₁
        ≤ ENNReal.ofReal E_load := by
      have hrew : ∀ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
          L_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x)
          = ENNReal.ofReal x⁻¹ * ENNReal.ofReal (∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
          L_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) := fun u_h => by
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ENNReal.ofReal x⁻¹ * ENNReal.ofReal (E_load * (t₀ - (t₀ - x))) := by
              gcongr; exact hL_sum_int (t₀ - x) t₀ (by linarith)
        _ = ENNReal.ofReal (x⁻¹ * (E_load * x)) := by
              rw [show t₀ - (t₀ - x) = x by ring, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
        _ = ENNReal.ofReal E_load := by congr 1; field_simp [hx.ne']
    have hsh_int : ∀ k : ℕ,
        ∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
          V_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
          / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) ∂μh₁
        ≤ ENNReal.ofReal (2 * C_var / x)
          * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := fun k => by
      set d_k := (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2
      have hdk_pos : 0 < d_k := by dsimp only [d_k]; positivity
      have hrew : ∀ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
          V_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
          / d_k)
          = ENNReal.ofReal d_k⁻¹ * ENNReal.ofReal (∑ m ∈ Finset.Icc
            (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
          V_cap (eh.symm (u_h, v_h)) m *
            (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) :=
        fun u_h => by rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hdk_pos.le)]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hsk_le : t₀ - (2 : ℝ) ^ (k + 1) * x ≤ t₀ := by
        have : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * x := by positivity
        linarith
      calc _ ≤ ENNReal.ofReal d_k⁻¹
                * ENNReal.ofReal (2 * C_var * (t₀ - (t₀ - 2 ^ (k + 1) * x))) := by
              gcongr; exact hV_sum_int (t₀ - 2 ^ (k + 1) * x) t₀ hsk_le
        _ = ENNReal.ofReal (d_k⁻¹ * (2 * C_var * ((2 : ℝ) ^ (k + 1) * x))) := by
              rw [show t₀ - (t₀ - (2 : ℝ) ^ (k + 1) * x) = (2 : ℝ) ^ (k + 1) * x by ring,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hdk_pos.le)]
        _ = ENNReal.ofReal ((2 * C_var / x) * ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2)) := by
              congr 1; dsimp only [d_k]
              have hden0 : ((2 : ℝ) ^ k / 2 + 1) ≠ 0 := by positivity
              field_simp [hx.ne', hden0]
        _ = ENNReal.ofReal (2 * C_var / x)
              * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) :=
            ENNReal.ofReal_mul (by positivity)
    calc ∫⁻ u_h, μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} ∂μh₁
        ≤ ∫⁻ u_h, (ENNReal.ofReal ((∑ m ∈ Finset.Icc
              (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
            L_cap (eh.symm (u_h, v_h)) m *
              (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x)
          + ∑' k : ℕ, ENNReal.ofReal ((∑ m ∈ Finset.Icc
              (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
            V_cap (eh.symm (u_h, v_h)) m *
              (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
            / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2)) ∂μh₁ := lintegral_mono hdyad_u
      _ = (∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
              (regimeIdx sw₀ lam₀ (t₀ - x)) (regimeIdx sw₀ lam₀ t₀),
            L_cap (eh.symm (u_h, v_h)) m *
              (∫ u in (t₀ - x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0)) / x) ∂μh₁)
          + ∑' k : ℕ, ∫⁻ u_h, ENNReal.ofReal ((∑ m ∈ Finset.Icc
              (regimeIdx sw₀ lam₀ (t₀ - 2 ^ (k + 1) * x)) (regimeIdx sw₀ lam₀ t₀),
            V_cap (eh.symm (u_h, v_h)) m *
              (∫ u in (t₀ - 2 ^ (k + 1) * x)..t₀, if regimeIdx sw₀ lam₀ u = m then (1 : ℝ) else 0))
            / (((2 : ℝ) ^ k / 2 + 1) * x) ^ 2) ∂μh₁ := by
          rw [lintegral_add_left hrec_m, lintegral_tsum fun k => (hsh_m k).aemeasurable]
      _ ≤ ENNReal.ofReal E_load
          + ∑' k : ℕ, (ENNReal.ofReal (2 * C_var / x)
              * ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2)) :=
          add_le_add hrec_int (tsum_le_tsum hsh_int)
      _ = ENNReal.ofReal E_load
          + ENNReal.ofReal (2 * C_var / x)
            * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k / 2 + 1) ^ 2) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal E_load + ENNReal.ofReal (2 * C_var / x) * ENNReal.ofReal (43 / 9) := by
          gcongr; exact tsum_dyadic_chebyshev_le
      _ = ENNReal.ofReal (E_load + (86 / 9) * C_var / x) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hEl (by positivity)]
          congr 1; ring
  calc ∫⁻ v_h, ∫⁻ u_h,
          (∫⁻ v_d, μd₁ {u_d | (eh.symm (u_h, v_h), ed.symm (u_d, v_d)) ∈ E} ∂μd₂) ∂μh₁ ∂μh₂
      ≤ ∫⁻ _v_h, ENNReal.ofReal (E_load + (86 / 9) * C_var / x) ∂μh₂ := lintegral_mono hslice_v
    _ = ENNReal.ofReal (E_load + (86 / 9) * C_var / x) := by
        rw [lintegral_const, measure_univ, mul_one]

end FullPriorCoxAndLoss

end Unisono.Solutions.Adaptive.Unified
