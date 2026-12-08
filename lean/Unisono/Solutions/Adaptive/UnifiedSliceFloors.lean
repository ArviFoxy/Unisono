/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceBound
public import Unisono.Solutions.Adaptive.UnifiedStarBound

/-!
# Quantitative Static-Slice Floors and Linear-Tail Window Bounds on `UnifiedWorld`

Provides three sharp, self-contained quantitative building blocks used to establish unconditional
end-to-end strict `<` separations for `unifiedSolution` against all four baselines (`Silence`,
`TargetBlind`, `NoArq`, and `Star`) on `UnifiedWorld`:

1. **Generic positive-mass static-hyperparameter boxes (`Section 1`):**
   - `staticHyperBox S lo hi`, `measurableSet_staticHyperBox`, and
     `staticHyperMeasure_staticHyperBox_pos`: any finite box of non-degenerate closed intervals
     on `StaticHyperCoord H R` is measurable and has strictly positive `staticHyperMeasure` mass.
2. **Sharp `TargetBaseIndependent` linear-in-`P(BadEnv)` & exponential large-target tail bounds
   (`Section 2`):**
   - `unifiedWorld_accruedFrames_target_sq_badEnv_prod_le`: for ANY `TargetBaseIndependent`
     measure `μ_h.prod dynMeasure` and ANY non-target-base bad-frame event `B_nt n` of uniform
     probability `≤ p_bad`, the expected squared target integral over `BadEnv` scales **linearly**
     in `p_bad` (`M_2 * exp (2κ) * p_bad`), eliminating the `√p_bad` Cauchy–Schwarz loss.
   - `unifiedWorld_accruedFrames_target_sq_tail_prod_le`: exact exponential-Markov large-target
     tail bound `∫_{L_cap < target n} (target n)²`
     `≤ targetSqTailMoment L_cap lam * (T + exp κ / rate)` (`< 10⁻¹⁰` for `L_cap = 3/2, lam = 7`).
3. **Closed-form `Star` Graph-Laplacian lower bound on positive-mass 3-host hybrid peer slices
   (`Section 3`):**
   - `hybridPeerStaticBox R_slow R_peer`: measurable positive-mass box on
     `StaticHyperSpace (Fin 3) 2` where sender links `(0, 1), (0, 2)` have `baseRtt ≥ R_slow`
     and `splitSpread ≥ 9 / 20`, while peer link `(1, 2)` has wired-LAN `baseRtt ≤ R_peer`.
   - `hybridPeer_star_leastExpectedCost_ge`: explicit closed-form numeric lower bound on
     `τ.leastExpectedCost` for EVERY `Star` coded solution `τ` on
     `sliceMeasure (staticHyperSlice (hybridPeerStaticBox R_slow R_peer))`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (pairOf refOrientation refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Positive-mass static-hyperparameter coordinate boxes -/

section StaticBoxes

/-- Every static hyperparameter coordinate `c : StaticHyperCoord H R` has `Val = ℝ`. -/
theorem staticHyperCoord_val (c : StaticHyperCoord H R) : c.1.Val = ℝ := by
  rcases c with ⟨c, hc⟩
  cases c <;> simp [isDynHyper] at hc <;> rfl

/-- Finite box of closed intervals on a finite set `S` of static hyperparameter coordinates. -/
def staticHyperBox (S : Finset (StaticHyperCoord H R))
    (lo hi : StaticHyperCoord H R → ℝ) : Set (StaticHyperSpace H R) :=
  {θ_s | ∀ c ∈ S,
    (cast (staticHyperCoord_val c) (θ_s c) : ℝ) ∈ Set.Icc (lo c) (hi c)}

theorem measurableSet_staticHyperBox (S : Finset (StaticHyperCoord H R))
    (lo hi : StaticHyperCoord H R → ℝ) :
    MeasurableSet (staticHyperBox S lo hi) := by
  have heq : staticHyperBox S lo hi
      = ⋂ c ∈ S, {θ_s : StaticHyperSpace H R |
          (cast (staticHyperCoord_val c) (θ_s c) : ℝ) ∈ Set.Icc (lo c) (hi c)} := by
    ext θ_s; simp [staticHyperBox]
  rw [heq]
  refine Finset.measurableSet_biInter S fun c _ => ?_
  have hm_ev : Measurable fun θ_s : StaticHyperSpace H R =>
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ) := by
    have h1 : Measurable fun θ_s : StaticHyperSpace H R => θ_s c := measurable_pi_apply c
    rcases c with ⟨c, hc⟩
    cases c <;> simp [isDynHyper] at hc <;> exact h1
  exact measurableSet_Icc.preimage hm_ev

/-- Every non-degenerate finite box on `StaticHyperSpace H R` carries **strictly positive**
`staticHyperMeasure` mass! -/
theorem staticHyperMeasure_staticHyperBox_pos [DecidableEq (StaticHyperCoord H R)]
    (S : Finset (StaticHyperCoord H R)) (lo hi : StaticHyperCoord H R → ℝ)
    (hlo : ∀ c ∈ S, lo c < hi c) :
    0 < staticHyperMeasure (staticHyperBox S lo hi) := by
  let A : (c : StaticHyperCoord H R) → Set c.1.Val := fun c =>
    (fun x : c.1.Val => (cast (staticHyperCoord_val c) x : ℝ)) ⁻¹' Set.Icc (lo c) (hi c)
  have hpi : staticHyperBox S lo hi = Set.pi (S : Set (StaticHyperCoord H R)) A := by
    ext θ_s; simp [staticHyperBox, Set.mem_pi, A]
  have hA_meas : ∀ c ∈ S, MeasurableSet (A c) := fun c _ => by
    rcases c with ⟨c, hc⟩
    cases c <;> simp [isDynHyper] at hc <;> exact measurableSet_Icc
  have hA_pos : ∀ c ∈ S, 0 < hyperCoordLaw c.1 (A c) := fun c hcS => by
    have hlt := hlo c hcS
    rcases c with ⟨c, hc⟩
    cases c <;> simp [isDynHyper] at hc <;> exact gaussianReal_Icc_pos hlt
  rw [hpi]
  unfold staticHyperMeasure
  rw [Measure.infinitePi_pi (fun c : StaticHyperCoord H R => hyperCoordLaw c.1) hA_meas]
  rw [pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun c hc => (hA_pos c hc).ne'

end StaticBoxes

/-! ## Section 2: Linear-in-`P(BadEnv)` & exponential large-target squared-target tail bounds -/

section LinearTargetTails

/-- Closed-form exponential-Markov upper bound on `E[L*(t)² · 1_{L_cap < L*(t)}]` via real tilting
parameter `lam ≥ 0`, using `L*(t)² · 1_{L_cap < L*(t)} ≤ L*(t)^(2 + lam) / L_cap^lam`. -/
def targetSqTailMoment (L_cap lam : ℝ) : ℝ :=
  Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
    + ((2 + lam) * (7 / 20)) ^ 2 / 2) / L_cap ^ lam

theorem targetSqTailMoment_pos {L_cap lam : ℝ} (hL : 0 < L_cap) :
    0 < targetSqTailMoment L_cap lam := by
  unfold targetSqTailMoment
  exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hL lam)

/-- **Sharp linear-in-`P(BadEnv)` squared-target bound under ANY `HasIndepTargetBase μ_h`:**
if `B_nt : ℕ → Set (NonTargetSpace H R)` is measurable and has uniform probability
`≤ p_bad` under `μ_nt = μ_nth.prod dynMeasure`, then integrating `(target n)²` over the
non-target-base bad-frame event `splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)` scales **linearly**
in `p_bad` (`unifiedTargetPowMoment 2 * exp (2κ) * p_bad * (T + exp κ / dep.rate)`), with zero
`√p_bad` Cauchy–Schwarz penalty! -/
theorem unifiedWorld_accruedFrames_target_sq_badEnv_prod_le [DecidableEq H]
    (dep : Deployment H R) {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    {μ_nth : Measure (NonTargetHyperSpace H R)} [IsProbabilityMeasure μ_nth]
    (hmap : Measure.map (splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
        (HyperCoord.Val (H := H) (R := R))) μ_h
      = targetBaseMeasure.prod μ_nth)
    (B_nt : ℕ → Set (NonTargetSpace H R)) (hBm : ∀ n, MeasurableSet (B_nt n))
    {p_bad : ℝ} (hp0 : 0 ≤ p_bad)
    (hBp : ∀ n, (μ_nth.prod dynMeasure) (B_nt n) ≤ ENNReal.ofReal p_bad)
    (T : Time) (hT : 0 ≤ T) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator
            (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
        ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal (unifiedTargetPowMoment 2 * Real.exp (2 * maxClockLogRate) * p_bad
          * (T + Real.exp maxClockLogRate / dep.rate)) := by
  set μ_nt : Measure (NonTargetSpace H R) := μ_nth.prod dynMeasure
  have : IsProbabilityMeasure μ_nt := inferInstance
  have hmp := measurePreserving_splitTargetEquiv_prod hmap
  have hdt_ub : ∀ p : UnifiedSpace H R, ∀ n : ℕ,
      (unifiedWorld dep p).source.capture (n + 1) - (unifiedWorld dep p).source.capture n
        ≤ Real.exp maxClockLogRate / dep.rate := fun p n => by
    have h1 := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
    have hcast : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / dep.rate = 1 / dep.rate := by
      push_cast; ring
    rw [hcast] at h1
    simpa [div_eq_mul_inv] using h1
  have hN_cap : ∀ p : UnifiedSpace H R, ∀ n : ℕ,
      (unifiedWorld dep p).source.capture n < T →
      (n : ℝ) < Real.exp maxClockLogRate * dep.rate * T := fun p n hlt => by
    have h1 := (unifiedWorld_capture_sub_bounds dep p (Nat.zero_le n)).1
    have h0 : (unifiedWorld dep p).source.capture 0 = 0 := unifiedWorld_capture_zero dep p
    rw [h0, sub_zero, Nat.cast_zero, sub_zero] at h1
    have hmul : Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate) < T := lt_of_le_of_lt h1 hlt
    have hpos := mul_pos (Real.exp_pos maxClockLogRate) dep.rate_pos
    have h2 := mul_lt_mul_of_pos_left hmul hpos
    have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hlhs : Real.exp maxClockLogRate * dep.rate
          * (Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate)) = (n : ℝ) := by
      field_simp [dep.rate_pos.ne']
      linear_combination (n : ℝ) * hexp
    linarith
  set N : ℕ := Nat.floor (Real.exp maxClockLogRate * dep.rate * T) + 1
  have hN_le : (N : ℝ) ≤ Real.exp maxClockLogRate * dep.rate * T + 1 := by
    dsimp only [N]; push_cast
    linarith [Nat.floor_le (by have := dep.rate_pos; positivity :
      0 ≤ Real.exp maxClockLogRate * dep.rate * T)]
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator
          (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
      ≤ ∑ n ∈ Finset.range N,
          (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1)
                    ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) := fun p => by
    unfold World.accruedFrames
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_le_sum fun n _ => ?_
      split_ifs with hlt
      · dsimp only
        by_cases hmem : p ∈ splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, one_mul]
          refine mul_le_mul ?_ (ENNReal.ofReal_le_ofReal (hdt_ub p n)) zero_le zero_le
          refine ENNReal.ofReal_le_ofReal ?_
          set t := (unifiedWorld dep p).source.capture n
          have hpos := PathSample.targetLatencyAt_pos (extractHyper p.1) t
          have hbase : PathSample.targetLatencyAt (extractHyper p.1) t
              ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
                + (7 / 20) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1) t))) := by
            unfold PathSample.targetLatencyAt PathSample.logNorm
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hgp : |PathSample.targetGP (extractHyper p.1) t| ≤ 1 := by
              unfold PathSample.targetGP
              exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
            have hs0 := sigmoid_pos (extractHyper p.1 (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper p.1) t)))
            have hs1 := sigmoid_lt_one (extractHyper p.1 (.targetRegimeParam 1
              (PathSample.targetRegime (extractHyper p.1) t)))
            have h1 := (abs_le.mp hgp).2
            have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper p.1 (.targetRegimeParam 1
                  (PathSample.targetRegime (extractHyper p.1) t)))
                * PathSample.targetGP (extractHyper p.1) t ≤ 1 / 2 := by nlinarith
            change Real.log (1 / 20) + 7 / 20 * p.1 (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper p.1) t)) + _ ≤ _
            linarith
          have hpow := pow_le_pow_left₀ hpos.le hbase 2
          have hexp2 : Real.exp ((Real.log (1 / 20) + 1 / 2)
                + (7 / 20) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1) t))) ^ 2
              = Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1) t))) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          exact hpow.trans_eq hexp2
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp
      · exact zero_le
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      rw [ite_eq_right]
      intro hlt
      have h1 := hN_cap p n hlt
      have h2 : Real.exp maxClockLogRate * dep.rate * T < (N : ℝ) := by
        dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
      have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
  have hm_term : ∀ n : ℕ, Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
      (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) q
        * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
            + (7 / 10) * (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
                ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)))))
        * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) := fun n => by
    have hmeas_ind : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) q :=
      measurable_const.indicator (MeasurableSet.univ.prod (hBm n))
    have hmeas_cap : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n :=
      ((unifiedWorld_measurableWorld dep).capture n).comp splitTargetEquiv.symm.measurable
    have hsw : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
          ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n) := by
      unfold PathSample.targetRegime PathSample.targetSwRate regimeIdx
      refine Int.measurable_floor.comp ?_
      have h1 : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
          ((splitTargetEquiv.symm q).1 .swTargetCells,
            PathSample.logNorm (Real.log (1 / 600)) 1 ((splitTargetEquiv.symm q).1 .swTargetRateG)
              * (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n) :=
        ((measurable_pi_apply (HyperCoord.swTargetCells (H := H) (R := R))).comp
            (measurable_fst.comp splitTargetEquiv.symm.measurable)).prodMk
          (((Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.swTargetRateG (H := H) (R := R))).comp
              (measurable_fst.comp splitTargetEquiv.symm.measurable))))).mul hmeas_cap))
      exact measurable_pausedPath_uncurry.comp h1
    have hpar : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
            ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n))) :=
      (measurable_from_prod_countable_right
        (f := fun z : ℤ × (TargetBaseSpace H R × NonTargetSpace H R) =>
          (splitTargetEquiv.symm z.2).1 (.targetRegimeParam 0 z.1)) fun m =>
        (measurable_pi_apply (HyperCoord.targetRegimeParam (H := H) (R := R) 0 m)).comp
          (measurable_fst.comp splitTargetEquiv.symm.measurable)).comp (hsw.prodMk measurable_id)
    have hexp_m : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
          + (7 / 10) * (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
              ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n))))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.add (measurable_const.mul hpar))).ennreal_ofReal
    exact (hmeas_ind.mul hexp_m).mul measurable_const
  have hsingle : ∀ n : ℕ,
      ∫⁻ p : UnifiedSpace H R,
        (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p
          * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
              + (7 / 10) * p.1 (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper p.1)
                  ((unifiedWorld dep p).source.capture n)))))
          * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal (unifiedTargetPowMoment 2) * ENNReal.ofReal p_bad
          * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) := fun n => by
    have hcomp := hmp.lintegral_comp (f := fun q =>
      (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) q
        * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
            + (7 / 10) * (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
                ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)))))
        * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)) (hm_term n)
    have hpre_eq : ∀ p : UnifiedSpace H R,
        (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) (splitTargetEquiv p)
        = (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      intro p
      by_cases h : p ∈ splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa using h)]
    have hcomp_eq : ∫⁻ p : UnifiedSpace H R,
          (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1)
                    ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) ∂(μ_h.prod dynMeasure)
        = ∫⁻ q : TargetBaseSpace H R × NonTargetSpace H R,
          (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) q
            * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
                    ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)))))
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)
            ∂(targetBaseMeasure.prod μ_nt) := by
      rw [← hcomp]
      refine lintegral_congr fun p => ?_
      rw [hpre_eq p, MeasurableEquiv.symm_apply_apply]
    rw [hcomp_eq, lintegral_prod_symm _ (hm_term n).aemeasurable]
    have hinner : ∀ rem : NonTargetSpace H R,
        ∫⁻ tb : TargetBaseSpace H R,
          (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) (tb, rem)
            * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * (splitTargetEquiv.symm (tb, rem)).1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                    ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture n)))))
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) ∂targetBaseMeasure
        = (B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) rem
            * ENNReal.ofReal (unifiedTargetPowMoment 2)
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) := fun rem => by
      by_cases hrem : rem ∈ B_nt n
      · have hind : ∀ tb : TargetBaseSpace H R,
            (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) (tb, rem) = 1 :=
          fun tb => Set.indicator_of_mem (show (tb, rem) ∈ Set.univ ×ˢ B_nt n from
            ⟨Set.mem_univ tb, hrem⟩) _
        simp_rw [hind, one_mul]
        rw [Set.indicator_of_mem hrem, one_mul]
        set p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
        set m0 : ℤ := PathSample.targetRegime (extractHyper p0.1)
          ((unifiedWorld dep p0).source.capture n)
        have hconst_m : ∀ tb : TargetBaseSpace H R,
            (splitTargetEquiv.symm (tb, rem)).1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture n)))
            = tb ⟨.targetRegimeParam 0 m0, trivial⟩ := fun tb => by
          have hsim := unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem
          have hcap : (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture n
              = (unifiedWorld dep p0).source.capture n := by rw [hsim.source]
          have hreg : PathSample.targetRegime (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                ((unifiedWorld dep p0).source.capture n) = m0 := rfl
          rw [hcap, hreg]; rfl
        simp_rw [hconst_m]
        let c0 : {c : HyperCoord H R // isTargetBaseCoord c} := ⟨.targetRegimeParam 0 m0, trivial⟩
        have hm_exp : Measurable fun tb : TargetBaseSpace H R =>
            ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
              + (7 / 10) * tb c0)) :=
          (Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul
              (measurable_pi_apply c0)))).ennreal_ofReal
        rw [lintegral_mul_const _ hm_exp]
        congr 1
        have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0) targetBaseMeasure
            = gaussianReal 0 1 := by
          unfold targetBaseMeasure
          exact (measurePreserving_eval_infinitePi
            (fun c : {c : HyperCoord H R // isTargetBaseCoord c} => hyperCoordLaw c.1) c0).map_eq
        have hm1 : Measurable fun x : ℝ =>
            ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) * x)) := by
          fun_prop
        have hcomp1 : ∫⁻ tb : TargetBaseSpace H R,
              ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) * tb c0))
              ∂targetBaseMeasure
            = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) * x))
                ∂(gaussianReal 0 1) := by
          rw [← hlaw, lintegral_map hm1 (measurable_pi_apply c0)]
        rw [hcomp1]
        have hspl : ∀ x : ℝ,
            ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2) + (7 / 10) * x))
            = ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)))
              * ENNReal.ofReal (Real.exp ((7 / 10) * x)) := fun x => by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp_rw [hspl]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) * x)) ∂(gaussianReal 0 1)
            = ENNReal.ofReal (Real.exp ((7 / 10 : ℝ) ^ 2 / 2)) := by
          have hint : Integrable (fun x : ℝ => Real.exp ((7 / 10 : ℝ) * x)) (gaussianReal 0 1) :=
            integrable_exp_mul_gaussianReal _
          rw [← ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun _ => (Real.exp_pos _).le),
            integral_exp_mul_gaussianReal]
        rw [hmgf, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        unfold unifiedTargetPowMoment; congr 2; push_cast; ring
      · have hind : ∀ tb : TargetBaseSpace H R,
            (Set.univ ×ˢ B_nt n).indicator (fun _ => (1 : ℝ≥0∞)) (tb, rem) = 0 :=
          fun tb => Set.indicator_of_notMem (fun h : (tb, rem) ∈ Set.univ ×ˢ B_nt n => hrem h.2) _
        simp_rw [hind, zero_mul, lintegral_zero]
        rw [Set.indicator_of_notMem hrem]; simp
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((measurable_const.indicator (hBm n)).mul_const _),
      lintegral_mul_const _ (measurable_const.indicator (hBm n)),
      lintegral_indicator (hBm n), setLIntegral_one, mul_comm (μ_nt (B_nt n))]
    exact mul_le_mul_left (mul_le_mul_right (hBp n) _) _
  have hm_lhs : ∀ n : ℕ, Measurable fun p : UnifiedSpace H R =>
      (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p
        * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
            + (7 / 10) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1)
                ((unifiedWorld dep p).source.capture n)))))
        * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) := fun n => by
    have hcomp := (hm_term n).comp splitTargetEquiv.measurable
    convert hcomp using 1
    ext p
    simp only [Function.comp_apply]
    rw [MeasurableEquiv.symm_apply_apply]
    by_cases h : p ∈ splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa using h)]
  calc ∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator
            (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
          ∂(μ_h.prod dynMeasure)
      ≤ ∫⁻ p, ∑ n ∈ Finset.range N,
          (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1)
                    ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) ∂(μ_h.prod dynMeasure) :=
          lintegral_mono hpt
    _ = ∑ n ∈ Finset.range N, ∫⁻ p,
          (splitTargetEquiv ⁻¹' (Set.univ ×ˢ B_nt n)).indicator (fun _ => (1 : ℝ≥0∞)) p
            * ENNReal.ofReal (Real.exp (2 * (Real.log (1 / 20) + 1 / 2)
                + (7 / 10) * p.1 (.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p.1)
                    ((unifiedWorld dep p).source.capture n)))))
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) ∂(μ_h.prod dynMeasure) :=
          lintegral_finsetSum _ fun n _ => hm_lhs n
    _ ≤ ∑ _n ∈ Finset.range N,
          ENNReal.ofReal (unifiedTargetPowMoment 2) * ENNReal.ofReal p_bad
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate) :=
          Finset.sum_le_sum fun n _ => hsingle n
    _ = (N : ℝ≥0∞) * (ENNReal.ofReal (unifiedTargetPowMoment 2) * ENNReal.ofReal p_bad
            * ENNReal.ofReal (Real.exp maxClockLogRate / dep.rate)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (unifiedTargetPowMoment 2 * Real.exp (2 * maxClockLogRate) * p_bad
            * (T + Real.exp maxClockLogRate / dep.rate)) := by
          have hm2_pos : 0 < unifiedTargetPowMoment 2 := by
            unfold unifiedTargetPowMoment; exact Real.exp_pos _
          have hrp := dep.rate_pos
          have hek_ge1 : 1 ≤ Real.exp maxClockLogRate := Real.one_le_exp maxClockLogRate_pos.le
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hm2_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg hm2_pos.le hp0),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (N : ℝ) * (Real.exp maxClockLogRate / dep.rate)
              ≤ Real.exp (2 * maxClockLogRate) * (T + Real.exp maxClockLogRate / dep.rate) := by
            have hmul := mul_le_mul_of_nonneg_right hN_le
              (div_nonneg (Real.exp_pos maxClockLogRate).le hrp.le)
            have hex2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
                = Real.exp (2 * maxClockLogRate) := by
              rw [← Real.exp_add]; congr 1; ring
            have he2_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
              Real.one_le_exp (by linarith [maxClockLogRate_pos])
            have hlhs : (Real.exp maxClockLogRate * dep.rate * T + 1)
                  * (Real.exp maxClockLogRate / dep.rate)
                = Real.exp (2 * maxClockLogRate) * T + Real.exp maxClockLogRate / dep.rate := by
              field_simp [hrp.ne']
              linear_combination T * dep.rate * hex2
            nlinarith [div_nonneg (Real.exp_pos maxClockLogRate).le hrp.le]
          calc (N : ℝ) * (unifiedTargetPowMoment 2 * p_bad * (Real.exp maxClockLogRate / dep.rate))
              = unifiedTargetPowMoment 2 * p_bad
                  * ((N : ℝ) * (Real.exp maxClockLogRate / dep.rate)) := by ring
            _ ≤ unifiedTargetPowMoment 2 * p_bad
                  * (Real.exp (2 * maxClockLogRate)
                    * (T + Real.exp maxClockLogRate / dep.rate)) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg hm2_pos.le hp0)
            _ = _ := by ring

/-- **Exact exponential-Markov large-target squared-target tail bound under ANY
`HasIndepTargetBase μ_h`:** for any threshold `L_cap > 0` and tilting exponent `lam ≥ 0`,
`∫⁻ accruedFrames (fun n => indicator {L_cap < target n} ((target n)^2)) T`
`≤ ofReal (targetSqTailMoment L_cap lam * (T + exp κ / dep.rate))`. -/
theorem unifiedWorld_accruedFrames_target_sq_tail_prod_le [DecidableEq H]
    (dep : Deployment H R) {μ_h : Measure (HyperSpace H R)} [IsProbabilityMeasure μ_h]
    (hind : HasIndepTargetBase μ_h) {L_cap lam : ℝ} (hL : 0 < L_cap) (hlam : 0 ≤ lam)
    (T : Time) :
    ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedFrames
          (fun n => ({q : UnifiedSpace H R | L_cap < (unifiedWorld dep q).target n}).indicator
            (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
        ∂(μ_h.prod dynMeasure)
      ≤ ENNReal.ofReal (targetSqTailMoment L_cap lam
          * (T + Real.exp maxClockLogRate / dep.rate)) := by
  obtain ⟨μ_nth, _, hmap⟩ := hind
  set μ_nt : Measure (NonTargetSpace H R) := μ_nth.prod dynMeasure
  have : IsProbabilityMeasure μ_nt := inferInstance
  have hmp := measurePreserving_splitTargetEquiv_prod hmap
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames
        (fun n => ({q : UnifiedSpace H R | L_cap < (unifiedWorld dep q).target n}).indicator
          (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
      ≤ ∑' n : ℕ, if (unifiedWorld dep p).source.capture n < T then
          ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
              + ((2 + lam) * (7 / 20)) * p.1 (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper p.1)
                  ((unifiedWorld dep p).source.capture n)))) / L_cap ^ lam)
            * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
              - (unifiedWorld dep p).source.capture n)
        else 0 := fun p => by
    unfold World.accruedFrames
    refine tsum_le_tsum fun n => ?_
    split_ifs with hlt
    · gcongr
      dsimp only
      by_cases hgt : p ∈ {q : UnifiedSpace H R | L_cap < (unifiedWorld dep q).target n}
      · rw [Set.indicator_of_mem hgt]
        have hgt' : L_cap < (unifiedWorld dep p).target n := hgt
        refine ENNReal.ofReal_le_ofReal ?_
        set t := (unifiedWorld dep p).source.capture n
        set L := (unifiedWorld dep p).target n
        have hpos : 0 < L := PathSample.targetLatencyAt_pos (extractHyper p.1) t
        have hratio : 1 ≤ (L / L_cap) ^ lam :=
          Real.one_le_rpow ((one_le_div hL).mpr hgt'.le) hlam
        have hmarkov : L ^ 2 ≤ L ^ (2 + lam) / L_cap ^ lam := by
          have hrw : L ^ (2 + lam) / L_cap ^ lam = L ^ 2 * (L / L_cap) ^ lam := by
            rw [Real.rpow_add hpos, Real.rpow_two, Real.div_rpow hpos.le hL.le]
            ring
          rw [hrw]
          exact le_mul_of_one_le_right (sq_nonneg L) hratio
        have hbase : L ≤ Real.exp ((Real.log (1 / 20) + 1 / 2)
            + (7 / 20) * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t))) := by
          unfold L
          change PathSample.targetLatencyAt (extractHyper p.1) t ≤ _
          unfold PathSample.targetLatencyAt PathSample.logNorm
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hgp : |PathSample.targetGP (extractHyper p.1) t| ≤ 1 := by
            unfold PathSample.targetGP
            exact abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ t
          have hs0 := sigmoid_pos (extractHyper p.1 (.targetRegimeParam 1
            (PathSample.targetRegime (extractHyper p.1) t)))
          have hs1 := sigmoid_lt_one (extractHyper p.1 (.targetRegimeParam 1
            (PathSample.targetRegime (extractHyper p.1) t)))
          have h1 := (abs_le.mp hgp).2
          have hmul : (1 / 2 : ℝ) * sigmoid (extractHyper p.1 (.targetRegimeParam 1
                (PathSample.targetRegime (extractHyper p.1) t)))
              * PathSample.targetGP (extractHyper p.1) t ≤ 1 / 2 := by nlinarith
          change Real.log (1 / 20) + 7 / 20 * p.1 (.targetRegimeParam 0
              (PathSample.targetRegime (extractHyper p.1) t)) + _ ≤ _
          linarith
        have hrpow : L ^ (2 + lam)
            ≤ Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
              + ((2 + lam) * (7 / 20)) * p.1 (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper p.1) t))) := by
          calc L ^ (2 + lam)
              ≤ (Real.exp ((Real.log (1 / 20) + 1 / 2)
                  + (7 / 20) * p.1 (.targetRegimeParam 0
                    (PathSample.targetRegime (extractHyper p.1) t)))) ^ (2 + lam) :=
                Real.rpow_le_rpow hpos.le hbase (by linarith)
            _ = Real.exp (((Real.log (1 / 20) + 1 / 2)
                  + (7 / 20) * p.1 (.targetRegimeParam 0
                    (PathSample.targetRegime (extractHyper p.1) t))) * (2 + lam)) :=
                (Real.exp_mul _ _).symm
            _ = _ := by congr 1; ring
        exact hmarkov.trans (div_le_div_of_nonneg_right hrpow (Real.rpow_pos_of_pos hL lam).le)
      · rw [Set.indicator_of_notMem hgt]; exact zero_le
    · exact le_rfl
  let G : TargetBaseSpace H R × NonTargetSpace H R → ℝ≥0∞ := fun q =>
    ∑' n : ℕ, if (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n < T then
      ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
          + ((2 + lam) * (7 / 20)) * (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
            (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
              ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)))) / L_cap ^ lam)
        * ENNReal.ofReal ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture (n + 1)
          - (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)
    else 0
  have hG_meas : Measurable G := by
    have hts : G = fun q => ⨆ s : Finset ℕ, ∑ n ∈ s,
        if (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n < T then
          ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
              + ((2 + lam) * (7 / 20)) * (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
                  ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)))) / L_cap ^ lam)
            * ENNReal.ofReal ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture (n + 1)
              - (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n)
        else 0 := funext fun _ => tsum_eq_iSup_sum
    rw [hts]
    refine Measurable.iSup fun s => Finset.measurable_sum s fun n _ => ?_
    have hc0 := ((unifiedWorld_measurableWorld dep).capture n).comp splitTargetEquiv.symm.measurable
    have hc1 :=
      ((unifiedWorld_measurableWorld dep).capture (n + 1)).comp splitTargetEquiv.symm.measurable
    have hsw : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
          ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n) := by
      unfold PathSample.targetRegime PathSample.targetSwRate regimeIdx
      refine Int.measurable_floor.comp ?_
      have h1 : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
          ((splitTargetEquiv.symm q).1 .swTargetCells,
            PathSample.logNorm (Real.log (1 / 600)) 1 ((splitTargetEquiv.symm q).1 .swTargetRateG)
              * (unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n) :=
        ((measurable_pi_apply (HyperCoord.swTargetCells (H := H) (R := R))).comp
            (measurable_fst.comp splitTargetEquiv.symm.measurable)).prodMk
          (((Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
            ((measurable_pi_apply (HyperCoord.swTargetRateG (H := H) (R := R))).comp
              (measurable_fst.comp splitTargetEquiv.symm.measurable))))).mul hc0))
      exact measurable_pausedPath_uncurry.comp h1
    have hpar : Measurable fun q : TargetBaseSpace H R × NonTargetSpace H R =>
        (splitTargetEquiv.symm q).1 (.targetRegimeParam 0
          (PathSample.targetRegime (extractHyper (splitTargetEquiv.symm q).1)
            ((unifiedWorld dep (splitTargetEquiv.symm q)).source.capture n))) :=
      (measurable_from_prod_countable_right
        (f := fun z : ℤ × (TargetBaseSpace H R × NonTargetSpace H R) =>
          (splitTargetEquiv.symm z.2).1 (.targetRegimeParam 0 z.1)) fun m =>
        (measurable_pi_apply (HyperCoord.targetRegimeParam (H := H) (R := R) 0 m)).comp
          (measurable_fst.comp splitTargetEquiv.symm.measurable)).comp (hsw.prodMk measurable_id)
    exact Measurable.ite (measurableSet_lt hc0 measurable_const)
      ((((Real.continuous_exp.measurable.comp
        (measurable_const.add (measurable_const.mul hpar))).div_const _).ennreal_ofReal).mul
        (hc1.sub hc0).ennreal_ofReal) measurable_const
  have hfiber : ∀ rem : NonTargetSpace H R,
      ∫⁻ tb : TargetBaseSpace H R, G (tb, rem) ∂targetBaseMeasure
        ≤ ENNReal.ofReal (targetSqTailMoment L_cap lam)
            * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) := fun rem => by
    set p0 := splitTargetEquiv.symm (zeroTargetBase, rem)
    set w0 := unifiedWorld dep p0
    have hG_eq : ∀ tb : TargetBaseSpace H R,
        G (tb, rem) = ∑' n : ℕ, if w0.source.capture n < T then
          ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
              + ((2 + lam) * (7 / 20)) * tb ⟨.targetRegimeParam 0
                (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩)
              / L_cap ^ lam)
            * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
        else 0 := fun tb => by
      dsimp only [G]
      have hsim := unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem
      refine tsum_congr fun n => ?_
      have hcap0 : (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture n
          = w0.source.capture n := by rw [hsim.source]
      have hcap1 : (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture (n + 1)
          = w0.source.capture (n + 1) := by rw [hsim.source]
      have hreg : PathSample.targetRegime (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
            (w0.source.capture n) = PathSample.targetRegime (extractHyper p0.1)
              (w0.source.capture n) := by
        unfold PathSample.targetRegime PathSample.targetSwRate regimeIdx
        have hsw : (splitTargetEquiv.symm (tb, rem)).1 .swTargetCells = p0.1 .swTargetCells := rfl
        have hr : (splitTargetEquiv.symm (tb, rem)).1 .swTargetRateG = p0.1 .swTargetRateG := rfl
        dsimp only [extractHyper, extractHyperCoord]; rw [hsw, hr]
      rw [hcap0, hcap1, hreg]
      split_ifs
      · rfl
      · rfl
    simp_rw [hG_eq]
    rw [lintegral_tsum (fun n => by
      by_cases hlt : w0.source.capture n < T
      · simp only [hlt, ↓reduceIte]
        let c0 : {c : HyperCoord H R // isTargetBaseCoord c} :=
          ⟨.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p0.1)
            (w0.source.capture n)), trivial⟩
        exact (((Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
          (measurable_pi_apply c0)))).div_const _).ennreal_ofReal.mul measurable_const).aemeasurable
      · simp only [hlt, ↓reduceIte]; exact measurable_const.aemeasurable)]
    have hterm : ∀ n : ℕ,
        ∫⁻ tb : TargetBaseSpace H R,
          (if w0.source.capture n < T then
            ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
                + ((2 + lam) * (7 / 20)) * tb ⟨.targetRegimeParam 0
                  (PathSample.targetRegime (extractHyper p0.1) (w0.source.capture n)), trivial⟩)
                / L_cap ^ lam)
              * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
          else 0) ∂targetBaseMeasure
        = if w0.source.capture n < T then
            ENNReal.ofReal (targetSqTailMoment L_cap lam)
              * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n)
          else 0 := fun n => by
      by_cases hlt : w0.source.capture n < T
      · simp only [hlt, ↓reduceIte]
        let c0 : {c : HyperCoord H R // isTargetBaseCoord c} :=
          ⟨.targetRegimeParam 0 (PathSample.targetRegime (extractHyper p0.1)
            (w0.source.capture n)), trivial⟩
        have hm0 : Measurable fun tb : TargetBaseSpace H R =>
            ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
              + ((2 + lam) * (7 / 20)) * tb c0) / L_cap ^ lam) :=
          ((Real.continuous_exp.measurable.comp (measurable_const.add
            (measurable_const.mul (measurable_pi_apply c0)))).div_const _).ennreal_ofReal
        rw [lintegral_mul_const _ hm0]
        congr 1
        have hlaw : Measure.map (fun tb : TargetBaseSpace H R => tb c0) targetBaseMeasure
            = gaussianReal 0 1 := by
          unfold targetBaseMeasure
          exact (measurePreserving_eval_infinitePi
            (fun c : {c : HyperCoord H R // isTargetBaseCoord c} => hyperCoordLaw c.1) c0).map_eq
        have hm1 : Measurable fun x : ℝ =>
            ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
              + ((2 + lam) * (7 / 20)) * x) / L_cap ^ lam) := by fun_prop
        have hcomp1 : ∫⁻ tb : TargetBaseSpace H R,
              ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
                + ((2 + lam) * (7 / 20)) * tb c0) / L_cap ^ lam) ∂targetBaseMeasure
            = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
                + ((2 + lam) * (7 / 20)) * x) / L_cap ^ lam) ∂(gaussianReal 0 1) := by
          rw [← hlaw, lintegral_map hm1 (measurable_pi_apply c0)]
        rw [hcomp1]
        have hspl : ∀ x : ℝ,
            ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)
                + ((2 + lam) * (7 / 20)) * x) / L_cap ^ lam)
            = ENNReal.ofReal (Real.exp ((2 + lam) * (Real.log (1 / 20) + 1 / 2)) / L_cap ^ lam)
              * ENNReal.ofReal (Real.exp (((2 + lam) * (7 / 20)) * x)) := fun x => by
          rw [Real.exp_add, mul_div_right_comm,
            ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hL lam).le)]
        simp_rw [hspl]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (((2 + lam) * (7 / 20)) * x))
              ∂(gaussianReal 0 1)
            = ENNReal.ofReal (Real.exp (((2 + lam) * (7 / 20)) ^ 2 / 2)) := by
          have hint : Integrable (fun x : ℝ => Real.exp (((2 + lam) * (7 / 20)) * x))
              (gaussianReal 0 1) := integrable_exp_mul_gaussianReal _
          rw [← ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun _ => (Real.exp_pos _).le),
            integral_exp_mul_gaussianReal]
        rw [hmgf, ← ENNReal.ofReal_mul
            (div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hL lam).le)]
        unfold targetSqTailMoment
        congr 1
        rw [div_mul_eq_mul_div, ← Real.exp_add]
      · simp only [hlt, ↓reduceIte, lintegral_zero]
    simp_rw [hterm]
    have hfactor : ∑' n : ℕ, (if w0.source.capture n < T then
          ENNReal.ofReal (targetSqTailMoment L_cap lam)
            * ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0)
        = ENNReal.ofReal (targetSqTailMoment L_cap lam)
            * ∑' n : ℕ, (if w0.source.capture n < T then
                ENNReal.ofReal (w0.source.capture (n + 1) - w0.source.capture n) else 0) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun n => ?_
      split_ifs <;> simp
    rw [hfactor]
    exact mul_le_mul_right (unifiedWorld_frameSpan_le dep p0 T) _
  calc ∫⁻ p, (unifiedWorld dep p).accruedFrames
          (fun n => ({q : UnifiedSpace H R | L_cap < (unifiedWorld dep q).target n}).indicator
            (fun q => ENNReal.ofReal (((unifiedWorld dep q).target n) ^ 2)) p) T
          ∂(μ_h.prod dynMeasure)
      ≤ ∫⁻ p, G (splitTargetEquiv p) ∂(μ_h.prod dynMeasure) := by
          refine lintegral_mono fun p => (hpt p).trans_eq ?_
          dsimp only [G]
          rw [MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ q, G q ∂(targetBaseMeasure.prod μ_nt) := by
          rw [← hmp.map_eq, lintegral_map hG_meas splitTargetEquiv.measurable]
    _ = ∫⁻ rem, ∫⁻ tb, G (tb, rem) ∂targetBaseMeasure ∂μ_nt :=
          lintegral_prod_symm _ hG_meas.aemeasurable
    _ ≤ ∫⁻ _rem, ENNReal.ofReal (targetSqTailMoment L_cap lam)
          * ENNReal.ofReal (T + Real.exp maxClockLogRate / dep.rate) ∂μ_nt :=
          lintegral_mono hfiber
    _ = ENNReal.ofReal (targetSqTailMoment L_cap lam
          * (T + Real.exp maxClockLogRate / dep.rate)) := by
          rw [lintegral_const, measure_univ, mul_one,
            ← ENNReal.ofReal_mul (targetSqTailMoment_pos hL).le]

end LinearTargetTails

/-! ## Section 3: Closed-form `Star` lower bound on positive-mass 3-host hybrid peer slices -/

section HybridPeerStarFloor

open Classical in
/-- Finite set of static coordinates constrained by `hybridPeerStaticBox`. -/
def hybridPeerCoords : Finset (StaticHyperCoord (Fin 3) 2) :=
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  let z12 : HostPair (Fin 3) := pairOf (1 : Fin 3) 2 (by decide)
  { ⟨.xiGlobalNet, rfl⟩,
    ⟨.xiHostNet 0, rfl⟩, ⟨.xiHostNet 1, rfl⟩, ⟨.xiHostNet 2, rfl⟩,
    ⟨.xiPairRoute z01, rfl⟩, ⟨.xiPairRoute z02, rfl⟩, ⟨.xiPairRoute z12, rfl⟩,
    ⟨.pairBaseRttG z01, rfl⟩, ⟨.pairBaseRttG z02, rfl⟩, ⟨.pairBaseRttG z12, rfl⟩,
    ⟨.pairSplitSpreadG z01, rfl⟩, ⟨.pairSplitSpreadG z02, rfl⟩,
    ⟨.hostOffsetScaleG 0, rfl⟩, ⟨.hostOffsetScaleG 1, rfl⟩, ⟨.hostOffsetScaleG 2, rfl⟩ }

/-- Static hyperparameter box on 3 hosts (`Fin 3`, 2 speakers: sender `0`, wired peer speakers
`1, 2`) where:
- sender `0` is on Wi-Fi (`xiNet 0 ∈ [3/5, 2]`), speakers `1, 2` are on a shared wired LAN
  (`xiNet 1, xiNet 2 ∈ [-9/5, -2/5]`),
- both sender links `(0, 1)` and `(0, 2)` have `baseRtt ≥ R_slow` and `splitSpread ≥ 9 / 20`,
- the peer link `(1, 2)` has wired-LAN `baseRtt ≤ R_peer`,
- all host offset scales satisfy `hostOffsetScale ≥ 1000`. -/
def hybridPeerStaticBox (R_slow R_peer : ℝ) : Set (StaticHyperSpace (Fin 3) 2) :=
  let z12 : HostPair (Fin 3) := pairOf (1 : Fin 3) 2 (by decide)
  let gSlow : ℝ := max 0 ((Real.log R_slow - Real.log (1 / 1000)) / (7 / 20))
  let gPeer : ℝ := min 0 ((Real.log R_peer - Real.log (1 / 1000)) / (7 / 20))
  let lo : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 0
    | .xiHostNet 0 => 1
    | .xiHostNet 1 => -3
    | .xiHostNet 2 => -3
    | .xiPairRoute z => if z = z12 then -1 else 0
    | .pairBaseRttG z => if z = z12 then gPeer - 1 else gSlow
    | .pairSplitSpreadG _ => 2
    | .hostOffsetScaleG _ => 0
    | _ => 0
  let hi : StaticHyperCoord (Fin 3) 2 → ℝ := fun c =>
    match c.1 with
    | .xiGlobalNet => 1
    | .xiHostNet 0 => 2
    | .xiHostNet 1 => -2
    | .xiHostNet 2 => -2
    | .xiPairRoute z => if z = z12 then 0 else 1
    | .pairBaseRttG z => if z = z12 then gPeer else gSlow + 1
    | .pairSplitSpreadG _ => 3
    | .hostOffsetScaleG _ => 1
    | _ => 1
  staticHyperBox hybridPeerCoords lo hi

theorem measurableSet_hybridPeerStaticBox (R_slow R_peer : ℝ) :
    MeasurableSet (hybridPeerStaticBox R_slow R_peer) :=
  measurableSet_staticHyperBox _ _ _

theorem staticHyperMeasure_hybridPeerStaticBox_pos (R_slow R_peer : ℝ) :
    0 < staticHyperMeasure (hybridPeerStaticBox R_slow R_peer) := by
  classical
  unfold hybridPeerStaticBox
  refine staticHyperMeasure_staticHyperBox_pos _ _ _ fun c _ => ?_
  rcases c with ⟨c, _⟩
  cases c with
  | xiHostNet h => fin_cases h <;> dsimp only <;> norm_num
  | xiPairRoute z => dsimp only; split_ifs <;> norm_num
  | pairBaseRttG z => dsimp only; split_ifs <;> linarith
  | _ => dsimp only; norm_num

/-- Antisymmetric speaker-sync host shift `u 0 = 0, u 1 = 1, u 2 = -1` on `Fin 3`. -/
def hybridPeerSyncShift : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1

/-- Closed-form numerical lower bound on `starGaugeAsymLongRunFloor` over
`hybridPeerStaticBox R_slow R_peer` for a 3-host deployment (`sender = 0, host 0 = 1, host 1 = 2`).
-/
def hybridPeerStarFloorLB (rate R_slow : ℝ) (c : Weights) (uMax : ℝ) : ℝ :=
  if (c.missed : ℝ) = 0 then 0
  else
    (1 / 9 : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
      * Real.exp (-4 * maxClockLogRate)
      / (16 * max (8 * (84000 / R_slow ^ 2 + 1 / 200))
        (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
          / ((c.missed : ℝ) * (rate * Real.exp (-maxClockLogRate)))))

theorem hybridPeerStarFloorLB_pos {rate R_slow : ℝ} {c : Weights} {uMax : ℝ}
    (_hr : 0 < rate) (hRs : 0 < R_slow) (hm : 0 < (c.missed : ℝ))
    (hs : 0 < (c.sync : ℝ) + (c.tracking : ℝ)) (hu : uMax < 1) :
    0 < hybridPeerStarFloorLB rate R_slow c uMax := by
  unfold hybridPeerStarFloorLB
  rw [ite_eq_right hm.ne']
  have h1 : 0 < 8 * (84000 / R_slow ^ 2 + 1 / 200) := by positivity
  have hden : 0 < 16 * max (8 * (84000 / R_slow ^ 2 + 1 / 200))
      (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
        / ((c.missed : ℝ) * (rate * Real.exp (-maxClockLogRate)))) :=
    mul_pos (by norm_num) (lt_of_lt_of_le h1 (le_max_left _ _))
  have hnum : 0 < (1 / 9 : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
      * Real.exp (-4 * maxClockLogRate) := by
    have : 0 < 1 - uMax := sub_pos.mpr hu
    positivity
  exact div_pos hnum hden

/-- Envelope properties of `hybridPeerStaticBox R_slow R_peer`:
sender links have `baseRtt ≥ R_slow` and `splitSpread ≥ 9 / 20`; peer link `(1, 2)` has
`baseRtt ≤ R_peer`; all host offset scales satisfy `hostOffsetScale ≥ 1000`. -/
theorem hybridPeerStaticBox_envelopes {R_slow R_peer : ℝ} (hRs : 0 < R_slow) (hRp : 0 < R_peer)
    {θ_s : StaticHyperSpace (Fin 3) 2} (hθ : θ_s ∈ hybridPeerStaticBox R_slow R_peer) :
    let θ := staticToHyper (extractStaticHyper θ_s)
    R_slow ≤ PathSample.baseRtt θ 0 1
      ∧ R_slow ≤ PathSample.baseRtt θ 0 2
      ∧ PathSample.baseRtt θ 1 2 ≤ R_peer
      ∧ 9 / 20 ≤ PathSample.splitSpread θ 0 1
      ∧ 9 / 20 ≤ PathSample.splitSpread θ 0 2
      ∧ ∀ h : Fin 3, 1000 ≤ PathSample.hostOffsetScale θ h := by
  intro θ
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  let z12 : HostPair (Fin 3) := pairOf (1 : Fin 3) 2 (by decide)
  have hz01_ne : z01 ≠ z12 := by decide
  have hz02_ne : z02 ≠ z12 := by decide
  have hmem : ∀ (c : StaticHyperCoord (Fin 3) 2) (hP : c.1.PathVal = ℝ),
      (cast (staticHyperCoord_val c) (θ_s c) : ℝ) = cast hP (θ c.1) := fun c hP => by
    dsimp only [θ, staticToHyper, assembleHyper, mergePi, extractStaticHyper, extractHyperCoord]
    rw [dite_eq_right (by simp [c.2])]
    rcases c with ⟨c, hc⟩
    cases c <;> simp [isDynHyper] at hc <;> rfl
  let gSlow : ℝ := max 0 ((Real.log R_slow - Real.log (1 / 1000)) / (7 / 20))
  let gPeer : ℝ := min 0 ((Real.log R_peer - Real.log (1 / 1000)) / (7 / 20))
  have hget : ∀ (c : StaticHyperCoord (Fin 3) 2) (hP : c.1.PathVal = ℝ),
      c ∈ hybridPeerCoords →
      (cast hP (θ c.1) : ℝ) ∈ Set.Icc
        (match c.1 with
          | .xiGlobalNet => (0 : ℝ) | .xiHostNet 0 => 1 | .xiHostNet 1 => -3 | .xiHostNet 2 => -3
          | .xiPairRoute z => if z = z12 then -1 else 0
          | .pairBaseRttG z => if z = z12 then gPeer - 1 else gSlow
          | .pairSplitSpreadG _ => 2 | .hostOffsetScaleG _ => 0 | _ => 0)
        (match c.1 with
          | .xiGlobalNet => (1 : ℝ) | .xiHostNet 0 => 2 | .xiHostNet 1 => -2 | .xiHostNet 2 => -2
          | .xiPairRoute z => if z = z12 then 0 else 1
          | .pairBaseRttG z => if z = z12 then gPeer else gSlow + 1
          | .pairSplitSpreadG _ => 3 | .hostOffsetScaleG _ => 1 | _ => 1) := fun c hP hc => by
    rw [← hmem c hP]; exact hθ c hc
  have hg : θ .xiGlobalNet ∈ Set.Icc (0 : ℝ) 1 :=
    hget ⟨.xiGlobalNet, rfl⟩ rfl (by simp [hybridPeerCoords])
  have hn0 : θ (.xiHostNet 0) ∈ Set.Icc (1 : ℝ) 2 :=
    hget ⟨.xiHostNet 0, rfl⟩ rfl (by simp [hybridPeerCoords])
  have hn1 : θ (.xiHostNet 1) ∈ Set.Icc (-3 : ℝ) (-2) :=
    hget ⟨.xiHostNet 1, rfl⟩ rfl (by simp [hybridPeerCoords])
  have hn2 : θ (.xiHostNet 2) ∈ Set.Icc (-3 : ℝ) (-2) :=
    hget ⟨.xiHostNet 2, rfl⟩ rfl (by simp [hybridPeerCoords])
  have hr01 : θ (.xiPairRoute z01) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hget ⟨.xiPairRoute z01, rfl⟩ rfl (by simp [hybridPeerCoords, z01])
    simpa [hz01_ne] using h
  have hr02 : θ (.xiPairRoute z02) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hget ⟨.xiPairRoute z02, rfl⟩ rfl (by simp [hybridPeerCoords, z02])
    simpa [hz02_ne] using h
  have hr12 : θ (.xiPairRoute z12) ∈ Set.Icc (-1 : ℝ) 0 := by
    have h := hget ⟨.xiPairRoute z12, rfl⟩ rfl (by simp [hybridPeerCoords, z12])
    simpa using h
  have hb01 : gSlow ≤ θ (.pairBaseRttG z01) := by
    have h := hget ⟨.pairBaseRttG z01, rfl⟩ rfl (by simp [hybridPeerCoords, z01])
    simpa [hz01_ne] using h.1
  have hb02 : gSlow ≤ θ (.pairBaseRttG z02) := by
    have h := hget ⟨.pairBaseRttG z02, rfl⟩ rfl (by simp [hybridPeerCoords, z02])
    simpa [hz02_ne] using h.1
  have hb12 : θ (.pairBaseRttG z12) ≤ gPeer := by
    have h := hget ⟨.pairBaseRttG z12, rfl⟩ rfl (by simp [hybridPeerCoords, z12])
    simpa using h.2
  have hs01 : (2 : ℝ) ≤ θ (.pairSplitSpreadG z01) :=
    (hget ⟨.pairSplitSpreadG z01, rfl⟩ rfl (by simp [hybridPeerCoords, z01])).1
  have hs02 : (2 : ℝ) ≤ θ (.pairSplitSpreadG z02) :=
    (hget ⟨.pairSplitSpreadG z02, rfl⟩ rfl (by simp [hybridPeerCoords, z02])).1
  have hxi0 : 3 / 5 ≤ PathSample.xiNet θ 0 := by
    unfold PathSample.xiNet; linarith [hg.1, hn0.1]
  have hxi1 : PathSample.xiNet θ 1 ≤ -(2 / 5 : ℝ) := by
    unfold PathSample.xiNet; linarith [hg.2, hn1.2]
  have hxi2 : PathSample.xiNet θ 2 ≤ -(2 / 5 : ℝ) := by
    unfold PathSample.xiNet; linarith [hg.2, hn2.2]
  have hxp01 : 3 / 5 ≤ PathSample.xiPairNet θ 0 1 := le_trans hxi0 (le_max_left _ _)
  have hxp02 : 3 / 5 ≤ PathSample.xiPairNet θ 0 2 := le_trans hxi0 (le_max_left _ _)
  have hxp12 : PathSample.xiPairNet θ 1 2 ≤ -(2 / 5 : ℝ) := max_le hxi1 hxi2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    rw [← Real.exp_log hRs]
    refine Real.exp_le_exp.mpr ?_
    have hb := le_trans (le_max_right _ _) hb01
    have hmul : Real.log R_slow - Real.log (1 / 1000) ≤ (7 / 20) * θ (.pairBaseRttG z01) := by
      linarith
    have hdrv : 0 ≤ PathSample.xiPairNet θ 0 1 + (7 / 20) * θ (.xiPairRoute z01) := by
      linarith [hxp01, hr01.1]
    change Real.log R_slow ≤ Real.log (1 / 1000) + (7 / 5) * (PathSample.xiPairNet θ 0 1
      + (7 / 20) * θ (.xiPairRoute z01)) + (7 / 20) * θ (.pairBaseRttG z01)
    linarith
  · unfold PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 2)]
    rw [← Real.exp_log hRs]
    refine Real.exp_le_exp.mpr ?_
    have hb := le_trans (le_max_right _ _) hb02
    have hmul : Real.log R_slow - Real.log (1 / 1000) ≤ (7 / 20) * θ (.pairBaseRttG z02) := by
      linarith
    have hdrv : 0 ≤ PathSample.xiPairNet θ 0 2 + (7 / 20) * θ (.xiPairRoute z02) := by
      linarith [hxp02, hr02.1]
    change Real.log R_slow ≤ Real.log (1 / 1000) + (7 / 5) * (PathSample.xiPairNet θ 0 2
      + (7 / 20) * θ (.xiPairRoute z02)) + (7 / 20) * θ (.pairBaseRttG z02)
    linarith
  · unfold PathSample.baseRtt PathSample.logNorm
    rw [dite_eq_right (by decide : (1 : Fin 3) ≠ 2)]
    rw [← Real.exp_log hRp]
    refine Real.exp_le_exp.mpr ?_
    have hb := le_trans hb12 (min_le_right _ _)
    have hmul : (7 / 20) * θ (.pairBaseRttG z12) ≤ Real.log R_peer - Real.log (1 / 1000) := by
      linarith
    have hdrv : PathSample.xiPairNet θ 1 2 + (7 / 20) * θ (.xiPairRoute z12) ≤ 0 := by
      linarith [hxp12, hr12.2]
    change Real.log (1 / 1000) + (7 / 5) * (PathSample.xiPairNet θ 1 2
      + (7 / 20) * θ (.xiPairRoute z12)) + (7 / 20) * θ (.pairBaseRttG z12) ≤ Real.log R_peer
    linarith
  · unfold PathSample.splitSpread
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
    have harg : (0 : ℝ) ≤ -6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 1
        + (2 / 5) * θ (.xiPairRoute z01)) + (3 / 10) * θ (.pairSplitSpreadG z01) := by
      linarith [hxp01, hr01.1, hs01]
    have hsig : (1 / 2 : ℝ) ≤ sigmoid (-6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 1
        + (2 / 5) * θ (.xiPairRoute z01)) + (3 / 10) * θ (.pairSplitSpreadG z01)) := by
      have hs0 : sigmoid 0 = 1 / 2 := by unfold sigmoid; norm_num
      rw [← hs0]; exact sigmoid_strictMono.monotone harg
    change 9 / 20 ≤ (9 / 10) * sigmoid _
    linarith
  · unfold PathSample.splitSpread
    rw [dite_eq_right (by decide : (0 : Fin 3) ≠ 2)]
    have harg : (0 : ℝ) ≤ -6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 2
        + (2 / 5) * θ (.xiPairRoute z02)) + (3 / 10) * θ (.pairSplitSpreadG z02) := by
      linarith [hxp02, hr02.1, hs02]
    have hsig : (1 / 2 : ℝ) ≤ sigmoid (-6 / 5 + (7 / 5) * (PathSample.xiPairNet θ 0 2
        + (2 / 5) * θ (.xiPairRoute z02)) + (3 / 10) * θ (.pairSplitSpreadG z02)) := by
      have hs0 : sigmoid 0 = 1 / 2 := by unfold sigmoid; norm_num
      rw [← hs0]; exact sigmoid_strictMono.monotone harg
    change 9 / 20 ≤ (9 / 10) * sigmoid _
    linarith
  · intro h
    unfold PathSample.hostOffsetScale PathSample.logNorm
    have hge0 : (0 : ℝ) ≤ θ (.hostOffsetScaleG h) := by
      fin_cases h
      · exact (hget ⟨.hostOffsetScaleG 0, rfl⟩ rfl (by simp [hybridPeerCoords])).1
      · exact (hget ⟨.hostOffsetScaleG 1, rfl⟩ rfl (by simp [hybridPeerCoords])).1
      · exact (hget ⟨.hostOffsetScaleG 2, rfl⟩ rfl (by simp [hybridPeerCoords])).1
    calc (1000 : ℝ) = Real.exp (Real.log 1000) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log 1000 + (1 / 2) * θ (.hostOffsetScaleG h)) :=
          Real.exp_le_exp.mpr (by linarith)

/-- **Closed-form `Star` lower bound on the positive-mass 3-host hybrid peer static slice:**
for ANY 3-host deployment `dep : Deployment (Fin 3) 2` (`sender = 0, host 0 = 1, host 1 = 2`),
ANY `R_slow, R_peer > 0`, ANY weights `c`, and ANY path-measurable `WithinStep uMax` `Star` coded
solution `τ`, `ENNReal.ofReal (hybridPeerStarFloorLB dep.rate R_slow c uMax)` is a proved lower
bound on `τ.leastExpectedCost` over
`sliceMeasure (staticHyperSlice (hybridPeerStaticBox R_slow R_peer))`! -/
theorem hybridPeer_star_leastExpectedCost_ge {Msg : Type} (dep : Deployment (Fin 3) 2)
    (hsend : dep.sender = 0) (hh0 : dep.host 0 = 1) (hh1 : dep.host 1 = 2)
    {R_slow R_peer : ℝ} (hRs : 0 < R_slow) (hRp : 0 < R_peer)
    (lookahead : ℕ+) (c : Weights) {uMax : ℝ} (hu0 : 0 ≤ uMax) (hu1 : uMax < 1)
    (τ : CodedSolution (Fin 3) 2 Msg) (hstar : τ.IsStar dep.sender)
    (hacc : ∀ n : ℕ, ∃ F : PathSpace (Fin 3) 2 → ℝ≥0∞, Measurable F ∧
      ∀ (θ : HyperPaths (Fin 3) 2) (ω : DynPaths (Fin 3) 2) (hreg : PathsRegular θ ω),
        (PathSample.buildWorld θ ω hreg dep).accruedCost
          (τ.plays (PathSample.buildWorld θ ω hreg dep) lookahead) c ((n : ℝ) + 1) = F (θ, ω))
    (hstep : ∀ᵐ p ∂sliceMeasure (staticHyperSlice (hybridPeerStaticBox R_slow R_peer)),
      τ.WithinStep (unifiedWorld dep p) lookahead uMax) :
    ENNReal.ofReal (hybridPeerStarFloorLB dep.rate R_slow c uMax)
      ≤ τ.leastExpectedCost (sliceMeasure (staticHyperSlice (hybridPeerStaticBox R_slow R_peer)))
          (unifiedWorld dep) lookahead c := by
  refine staticSlice_star_leastExpectedCost_ge_of_forall dep (by omega) lookahead c hu0 hu1
    hybridPeerSyncShift (by rw [hsend]; rfl)
    (measurableSet_hybridPeerStaticBox R_slow R_peer)
    (staticHyperMeasure_hybridPeerStaticBox_pos R_slow R_peer)
    ?_ τ hstar hacc hstep
  intro θ_s hθ
  set θ := staticToHyper (extractStaticHyper θ_s)
  obtain ⟨hr01, hr02, _, hs01, hs02, hsc⟩ := hybridPeerStaticBox_envelopes hRs hRp hθ
  by_cases hm0 : (c.missed : ℝ) = 0
  · simp [hybridPeerStarFloorLB, hm0, starGaugeAsymLongRunFloor]
  have hm_pos : 0 < (c.missed : ℝ) := lt_of_le_of_ne c.missed.coe_nonneg (Ne.symm hm0)
  have hu_ne : hybridPeerSyncShift 1 ≠ 0 := by simp [hybridPeerSyncShift]
  have hI_pos : 0 < starLaplacianInfo dep θ hybridPeerSyncShift :=
    starLaplacianInfo_pos_of_ne_zero dep θ hu_ne
  unfold hybridPeerStarFloorLB starGaugeAsymLongRunFloor
  rw [ite_eq_right hm0, ite_eq_right (not_or.mpr ⟨hm0, hI_pos.ne'⟩)]
  -- 1. Evaluate `shiftCost` and `∑ speakerShiftCost`.
  have hx : (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = ![1, -1] := by
    ext r; fin_cases r <;> simp [hh0, hh1, hybridPeerSyncShift]
  have hmean : meanFin (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = 0 := by
    rw [hx]; unfold meanFin; simp [Fin.sum_univ_two]
  have hvar : varFin (fun r : Fin 2 => hybridPeerSyncShift (dep.host r)) = 1 := by
    rw [hx]; unfold varFin meanFin; simp [Fin.sum_univ_two]
  have hsc_eq : shiftCost c (fun r => hybridPeerSyncShift (dep.host r))
      = (c.sync : ℝ) + (c.tracking : ℝ) := by
    unfold shiftCost; rw [hvar, hx]; simp [Fin.sum_univ_two]
  have hsum_ssc : ∑ r : Fin 2, speakerShiftCost c (fun r' => hybridPeerSyncShift (dep.host r')) r
      ≤ 4 * ((c.sync : ℝ) + (c.tracking : ℝ)) := by
    simp only [Fin.sum_univ_two, speakerShiftCost, hh0, hh1, hybridPeerSyncShift]
    have ht : 0 ≤ (c.tracking : ℝ) := c.tracking.coe_nonneg
    have hs : 0 ≤ (c.sync : ℝ) := c.sync.coe_nonneg
    linarith
  -- 2. Identify `starPairs dep = {z01, z02}` and lower-bound `starSplitCutoffMean dep θ ≥ 1 / 9`.
  let z01 : HostPair (Fin 3) := pairOf (0 : Fin 3) 1 (by decide)
  let z02 : HostPair (Fin 3) := pairOf (0 : Fin 3) 2 (by decide)
  have hstarPairs : starPairs dep = {z01, z02} := by
    ext z
    simp only [starPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hsend]
    rcases z with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by intro h; subst h; exact hs (Sym2.mk_isDiag_iff.mpr rfl)
      fin_cases a <;> fin_cases b <;> simp_all [z01, z02, pairOf, Sym2.eq_swap]
  have hz01_ne_z02 : z01 ≠ z02 := by decide
  have hcut_ge : (1 / 9 : ℝ) ≤ starSplitCutoffMean dep θ := by
    unfold starSplitCutoffMean
    rw [hstarPairs, Finset.prod_pair hz01_ne_z02]
    have h1 := one_third_le_splitCutoffMean1D (edgeSpread_pos θ z01) (edgeSpread_lt_one θ z01)
    have h2 := one_third_le_splitCutoffMean1D (edgeSpread_pos θ z02) (edgeSpread_lt_one θ z02)
    nlinarith
  -- 3. Upper-bound `starLaplacianInfo dep θ hybridPeerSyncShift ≤ 84000 / R_slow^2 + 1 / 200`.
  have hedge_ub : ∀ (h : Fin 3) (hne : (0 : Fin 3) ≠ h) (h1 : h = 1 ∨ h = 2),
      R_slow ≤ edgeRtt θ (pairOf 0 h hne)
      ∧ 9 / 20 ≤ edgeSpread θ (pairOf 0 h hne)
      ∧ (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2 ≤ 1 / R_slow ^ 2 := by
    intro h hne h1
    have hor := refOrientation_pairOf (0 : Fin 3) h hne
    have hrtt_sym : ∀ i j : Fin 3, PathSample.baseRtt θ i j = PathSample.baseRtt θ j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · unfold PathSample.baseRtt
        rw [dite_eq_right hij, dite_eq_right (Ne.symm hij)]
        have hp : pairOf i j hij = pairOf j i (Ne.symm hij) := by
          ext; simp [pairOf, Sym2.eq_swap]
        have hxp : PathSample.xiPairNet θ i j = PathSample.xiPairNet θ j i := max_comm _ _
        rw [hp, hxp]
    have hsp_sym : ∀ i j : Fin 3, PathSample.splitSpread θ i j = PathSample.splitSpread θ j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · unfold PathSample.splitSpread
        rw [dite_eq_right hij, dite_eq_right (Ne.symm hij)]
        have hp : pairOf i j hij = pairOf j i (Ne.symm hij) := by
          ext; simp [pairOf, Sym2.eq_swap]
        have hxp : PathSample.xiPairNet θ i j = PathSample.xiPairNet θ j i := max_comm _ _
        rw [hp, hxp]
    have hr_le : R_slow ≤ edgeRtt θ (pairOf 0 h hne) := by
      unfold edgeRtt
      rcases hor with heq | heq <;> rw [heq]
      · rcases h1 with rfl | rfl <;> assumption
      · rw [hrtt_sym]; rcases h1 with rfl | rfl <;> assumption
    have hs_le : 9 / 20 ≤ edgeSpread θ (pairOf 0 h hne) := by
      unfold edgeSpread
      rcases hor with heq | heq <;> rw [heq]
      · rcases h1 with rfl | rfl <;> assumption
      · rw [hsp_sym]; rcases h1 with rfl | rfl <;> assumption
    have hsh_sq : (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2 ≤ 1 / R_slow ^ 2 := by
      unfold edgeShift
      have hnum : (hybridPeerSyncShift (refOrientation (Fin 3) (pairOf 0 h hne)).1.2
          - hybridPeerSyncShift (refOrientation (Fin 3) (pairOf 0 h hne)).1.1) ^ 2 = 1 := by
        rcases hor with heq | heq <;> rw [heq] <;>
          (rcases h1 with rfl | rfl <;> simp [hybridPeerSyncShift])
      rw [div_pow, hnum]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hRs)
        (pow_le_pow_left₀ hRs.le hr_le 2)
    exact ⟨hr_le, hs_le, hsh_sq⟩
  have he_term_ub : ∀ (h : Fin 3) (hne : (0 : Fin 3) ≠ h) (h1 : h = 1 ∨ h = 2),
      (8454 / (edgeSpread θ (pairOf 0 h hne)) ^ 2)
        * (edgeShift θ hybridPeerSyncShift (pairOf 0 h hne)) ^ 2
      ≤ 42000 / R_slow ^ 2 := fun h hne h1 => by
    obtain ⟨_, hs_le, hsh_sq⟩ := hedge_ub h hne h1
    have hsp_sq : (9 / 20 : ℝ) ^ 2 ≤ (edgeSpread θ (pairOf 0 h hne)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hs_le 2
    have hfac : 8454 / (edgeSpread θ (pairOf 0 h hne)) ^ 2 ≤ 42000 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsp_sq).trans (by norm_num)
    calc _ ≤ 42000 * (1 / R_slow ^ 2) :=
            mul_le_mul hfac hsh_sq (sq_nonneg _) (by norm_num)
      _ = 42000 / R_slow ^ 2 := by ring
  have hI_le : starLaplacianInfo dep θ hybridPeerSyncShift ≤ 84000 / R_slow ^ 2 + 1 / 200 := by
    unfold starLaplacianInfo
    rw [hstarPairs, Finset.sum_pair hz01_ne_z02]
    have ht1 := he_term_ub 1 (by decide) (Or.inl rfl)
    have ht2 := he_term_ub 2 (by decide) (Or.inr rfl)
    have hex2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have h1 : 2 * maxClockLogRate = 1 / 1000 := by unfold maxClockLogRate; norm_num
      rw [h1]
      have hneg : 1 - (1 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
      have hmul : Real.exp (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ≤ 1 := by
        calc _ ≤ Real.exp (1 / 1000 : ℝ) * Real.exp (-(1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hhost : ∑ h : Fin 3, (Real.exp (2 * maxClockLogRate)
          / (8 * (PathSample.hostOffsetScale θ h) ^ 2)) * (hybridPeerSyncShift h) ^ 2
        ≤ 1 / 1000 := by
      simp only [Fin.sum_univ_three, hybridPeerSyncShift]
      have h1 : Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ 1) ^ 2)
          ≤ 2 / (8 * 1000 ^ 2) :=
        div_le_div₀ (by norm_num) hex2 (by norm_num)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hsc 1) 2) (by norm_num))
      have h2 : Real.exp (2 * maxClockLogRate) / (8 * (PathSample.hostOffsetScale θ 2) ^ 2)
          ≤ 2 / (8 * 1000 ^ 2) :=
        div_le_div₀ (by norm_num) hex2 (by norm_num)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hsc 2) 2) (by norm_num))
      norm_num at h1 h2 ⊢; linarith
    have hdev : ∑ d : Fin 2, (1 / 800 : ℝ) * (hybridPeerSyncShift (dep.host d)) ^ 2 = 1 / 400 := by
      simp only [Fin.sum_univ_two, hh0, hh1, hybridPeerSyncShift]; norm_num
    have hsum2 : 42000 / R_slow ^ 2 + 42000 / R_slow ^ 2 = 84000 / R_slow ^ 2 := by ring
    dsimp only [z01, z02]
    linarith
  -- 4. Combine numerator & denominator inequalities.
  have hden_le : starGaugeLongRunDenom dep θ c hybridPeerSyncShift
      ≤ max (8 * (84000 / R_slow ^ 2 + 1 / 200))
          (6 * ((c.sync : ℝ) + (c.tracking : ℝ))
            / ((c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)))) := by
    unfold starGaugeLongRunDenom
    refine max_le_max (by linarith) ?_
    have hden_pos : 0 < (c.missed : ℝ) * (dep.rate * Real.exp (-maxClockLogRate)) := by
      have := dep.rate_pos; positivity
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hnum_le : (1 / 9 : ℝ) * ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
        * Real.exp (-4 * maxClockLogRate)
      ≤ starSplitCutoffMean dep θ * shiftCost c (fun r => hybridPeerSyncShift (dep.host r))
        * (1 - uMax) * Real.exp (-4 * maxClockLogRate) := by
    rw [hsc_eq]
    have hnn : 0 ≤ ((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
        * Real.exp (-4 * maxClockLogRate) := by
      have : 0 ≤ (c.sync : ℝ) + (c.tracking : ℝ) :=
        add_nonneg c.sync.coe_nonneg c.tracking.coe_nonneg
      have : 0 < 1 - uMax := sub_pos.mpr hu1
      positivity
    calc _ = (1 / 9 : ℝ) * (((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
              * Real.exp (-4 * maxClockLogRate)) := by ring
      _ ≤ starSplitCutoffMean dep θ * (((c.sync : ℝ) + (c.tracking : ℝ)) * (1 - uMax)
              * Real.exp (-4 * maxClockLogRate)) := mul_le_mul_of_nonneg_right hcut_ge hnn
      _ = _ := by ring
  exact div_le_div₀
    (by
      rw [hsc_eq]
      have := starSplitCutoffMean_pos dep θ
      have : 0 ≤ (c.sync : ℝ) + (c.tracking : ℝ) :=
        add_nonneg c.sync.coe_nonneg c.tracking.coe_nonneg
      have : 0 < 1 - uMax := sub_pos.mpr hu1
      positivity)
    hnum_le
    (mul_pos (by norm_num) (starGaugeLongRunDenom_pos dep θ c hybridPeerSyncShift hI_pos))
    (mul_le_mul_of_nonneg_left hden_le (by norm_num))

end HybridPeerStarFloor

end Unisono.Solutions.Adaptive.Unified
