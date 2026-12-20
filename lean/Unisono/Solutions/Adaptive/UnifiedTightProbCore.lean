/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDelivery
public import Unisono.Solutions.Adaptive.UnifiedTightSyncInv
public import Unisono.Solutions.Adaptive.UnifiedRenewalCox
public import Unisono.Solutions.Adaptive.UnifiedFullPriorCoxTail
public import Unisono.Solutions.Adaptive.UnifiedFullPriorDelays
public import Unisono.Solutions.Adaptive.UnifiedCondLaw

/-!
# Core Probabilistic Infrastructure, LQR Lyapunov, Roughness & Renewal-Cox Bridge (`UnifiedTightProbCore`)

Foundational probability layer for the unconditional full-prior optimality proof of
`unifiedTightSolution` on `UnifiedWorld` (100% symbolic parametric in `dep`, `lookahead`, all 6
weights `c : Weights`, and all `knobs : TightKnobs ℝ`; zero hardcoded magic constants):

1. **Section 1 (`LqrLyapunov`):**
   - `playSampleStep_track_ball`: contracting-ball Lyapunov invariant for the speed-bounded
     playout regulator (`|x₁ - f₁| ≤ max |x₀ - f₀| (|t₁ - f₁| + |δ| / g)` whenever `|δ| ≤ u / 2`),
     eliminating `1/g` noise amplification on the good event.
   - `tight_sync_tracking_bad_cap`: combines `unifiedTightSolution_played_lat_sub_lvl_le` with
     `tightParams_syncErrGate_sq_mul_le` to bound `(c.sync + c.tracking) * (2 * syncErrGate)² ≤
     c.missed * dep.rate` unconditionally on bad events.
2. **Section 2 (`LongRunFubiniMaster`):**
   - `longRun_unifiedMeasure_le_of_cond_nat_bound`: Fubini + `limsup` startup elimination.
   - `longRun_accruedFrames_le_of_tail_uniform`: converts any tail-uniform (`n ≥ N₀`) per-frame
     expectation bound into an unconditional `longRun` `accruedFrames` bound (killing all `n < N₀`
     startup transients cleanly).
   - `longRun_accruedOutputs_le_of_tail_uniform`: converts any tail-uniform (`k ≥ K₀`) bounded
     per-sample expectation bound into an unconditional `longRun` `accruedOutputs` bound (handling
     Gaussian `devStartTime` via `M → ∞` with zero extra constant!).
3. **Section 3 (`UnifiedTightRoughness`):**
   - `tightSmoothRoughRate`: 100% symbolic parametric smooth roughness rate using the `120×`
     sharper interior vs. block-boundary `paceChangeSq` split from `UnifiedTightDelivery`.
   - `unifiedTightSolution_longRun_roughness_le`: unconditional full-prior `longRun` roughness
     bound over `unifiedMeasure`.
4. **Section 4 (`SwitchedCoxRenewalChebyshev`):**
   - `switchedCox_backlog_gt_renewal_noLoad_le`: combines `switchedCox_backlog_gt_renewal_le`
     (`cTilt = 2`) with `switchedCox_backlog_gt_dyadic_noLoad_le` on the carryover term
     `W / 2 < backlog (t - W)` and on the regime-switch branch `regimeIdx(t - W) ≠ regimeIdx(t)`,
     yielding an exponential-in-`h` renewal-reward tail with zero `E_load` floor and zero cell
     saturation across the full untruncated prior.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pausedPath pausedPath_zero
  pausedPath_monotone Tame backlog)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le
  longRun_le_of_nat_bound unifiedWorld_outCount_le lintegral_neg_devStartTime_le
  unifiedWorld_capture_sub_bounds unifiedWorld_capture_lt_bound unifiedWorld_out_lt_bound
  unifiedJumpRoughCap unifiedJumpRoughCap_nonneg maxDevWanderLipSq maxDevWanderLipSq_nonneg
  lintegral_maxDevWanderLipSq_le switchedCox_backlog_gt_dyadic_noLoad_le
  tsum_dyadic_chebyshev_le)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Contracting-Ball LQR Lyapunov Lemma & Bad-Event `syncErrGate` Cap -/

section LqrLyapunov

/-- **Contracting-ball Lyapunov step for `playSampleStep` (`playSampleStep_track_ball`):**
when tracking a true linear reference trajectory `f₁ = f₀ + 1 + δ` with `|δ| ≤ u / 2` and gain
`0 < g ≤ 1`, one clamped LQR step `x₁ = x₀ + 1 + max (-u) (min u (g * (t₁ - (x₀ + 1))))`
satisfies `|x₁ - f₁| ≤ max |x₀ - f₀| (|t₁ - f₁| + |δ| / g)` (zero `1 / g` blowup on target
noise `η₁ = t₁ - f₁`, and strict `u / 2` contraction whenever clamped!). -/
theorem playSampleStep_track_ball {u g x₀ f₀ t₁ δ : ℝ}
    (hu : 0 < u) (hg0 : 0 < g) (hg1 : g ≤ 1) (hδ : |δ| ≤ u / 2) :
    let x₁ := x₀ + 1 + max (-u) (min u (g * (t₁ - (x₀ + 1))))
    let f₁ := f₀ + 1 + δ
    |x₁ - f₁| ≤ max |x₀ - f₀| (|t₁ - f₁| + |δ| / g) := by
  intro x₁ f₁
  set z₀ := x₀ - f₀
  set η := t₁ - f₁
  set A := |η| + |δ| / g
  have hA_nn : 0 ≤ A := add_nonneg (abs_nonneg η) (div_nonneg (abs_nonneg δ) hg0.le)
  have hδ_abs := abs_le.mp hδ
  have hdiff : t₁ - (x₀ + 1) = δ + η - z₀ := by dsimp only [z₀, η, f₁]; ring
  set corr := g * (δ + η - z₀)
  have hcorr_eq : g * (t₁ - (x₀ + 1)) = corr := by rw [hdiff]
  have hx1_sub : x₁ - f₁ = z₀ - δ + max (-u) (min u corr) := by
    dsimp only [x₁, f₁, z₀]; rw [hcorr_eq]; ring
  rw [hx1_sub]
  rcases le_total corr u with hcu | huc
  · rcases le_total (-u) corr with hnu | hun
    · -- Case 1: unclamped (`-u ≤ corr ≤ u`)
      rw [min_eq_right hcu, max_eq_right hnu]
      have hlin : z₀ - δ + corr = (1 - g) * z₀ + g * η - (1 - g) * δ := by
        dsimp only [corr]; ring
      rw [hlin]
      have h1g : 0 ≤ 1 - g := sub_nonneg.mpr hg1
      have hδ_g : (1 - g) * |δ| ≤ g * (|δ| / g) := by
        rw [mul_div_cancel₀ _ hg0.ne']
        exact mul_le_of_le_one_left (abs_nonneg δ) (by linarith)
      have habs : |(1 - g) * z₀ + g * η - (1 - g) * δ|
          ≤ (1 - g) * |z₀| + g * |η| + (1 - g) * |δ| := by
        have h1 := abs_sub ((1 - g) * z₀ + g * η) ((1 - g) * δ)
        have h2 := abs_add_le ((1 - g) * z₀) (g * η)
        rw [abs_mul, abs_of_nonneg h1g] at h1
        rw [abs_mul, abs_of_nonneg h1g, abs_mul, abs_of_nonneg hg0.le] at h2
        linarith
      have hconv : (1 - g) * |z₀| + g * A ≤ max |z₀| A := by
        have h1 : (1 - g) * |z₀| ≤ (1 - g) * max |z₀| A :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) h1g
        have h2 : g * A ≤ g * max |z₀| A :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hg0.le
        linarith
      dsimp only [A] at hconv ⊢
      linarith
    · -- Case 2: lower clamped (`corr ≤ -u`)
      rw [min_eq_right (hun.trans (by linarith)), max_eq_left hun]
      have hlt_corr : δ + η - z₀ ≤ -u := by
        have h1 : g * (δ + η - z₀) ≤ -u := hun
        have h2 : δ + η - z₀ ≤ (-u) / g := (le_div_iff₀' hg0).mpr h1
        have h3 : (-u) / g ≤ -u := by
          rw [div_le_iff₀ hg0]; nlinarith
        linarith
      have hlo : -A ≤ z₀ - δ - u := by
        have : -|η| ≤ η := neg_abs_le η
        have : 0 ≤ |δ| / g := div_nonneg (abs_nonneg δ) hg0.le
        dsimp only [A]; linarith
      have hhi : z₀ - δ - u ≤ |z₀| := by
        have : z₀ ≤ |z₀| := le_abs_self z₀
        linarith
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_right _ _)).trans hlo, hhi.trans (le_max_left _ _)⟩
  · -- Case 3: upper clamped (`u ≤ corr`)
    rw [min_eq_left huc, max_eq_right (by linarith : -u ≤ u)]
    have hgt_corr : u ≤ δ + η - z₀ := by
      have h1 : u ≤ g * (δ + η - z₀) := huc
      have h2 : u / g ≤ δ + η - z₀ := (div_le_iff₀' hg0).mpr h1
      have h3 : u ≤ u / g := by
        rw [le_div_iff₀ hg0]; nlinarith
      linarith
    have hhi : z₀ - δ + u ≤ A := by
      have : η ≤ |η| := le_abs_self η
      have : 0 ≤ |δ| / g := div_nonneg (abs_nonneg δ) hg0.le
      dsimp only [A]; linarith
    have hlo : -|z₀| ≤ z₀ - δ + u := by
      have : -|z₀| ≤ z₀ := neg_abs_le z₀
      linarith
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hhi.trans (le_max_right _ _)⟩

/-- Lifts `playSampleStep_track_ball` directly to a played continuous step of `playSampleStep`. -/
theorem playSampleStep_track_ball_of_eq {u : ℝ} {ctrl : Playout ℝ}
    {guard : ℝ → Bool} {t₁ x₀ x₁ f₀ δ : ℝ} {k : ℕ}
    (hu : 0 < u) (hg0 : 0 < ctrl.gain) (hg1 : ctrl.gain ≤ 1) (hδ : |δ| ≤ u / 2)
    (hstep : (playSampleStep u ctrl guard t₁ (some (k, x₀)) (k + 1)).2 = some x₁) :
    |x₁ - (f₀ + 1 + δ)| ≤ max |x₀ - f₀| (|t₁ - (f₀ + 1 + δ)| + |δ| / ctrl.gain) := by
  unfold playSampleStep at hstep
  simp only [beq_self_eq_true, ↓reduceIte] at hstep
  split_ifs at hstep with hgd
  · injection hstep with hx1; subst hx1
    exact playSampleStep_track_ball hu hg0 hg1 hδ

/-- **Bad-event `syncErrGate` quadratic cost cap (`tight_sync_tracking_bad_cap`):**
for ANY deployment, positive `c.sync + c.tracking` and `c.missed`, and valid `knobs`,
the deterministic playout guard `|latX - lvl| ≤ 2 * tp.syncErrGate` caps the combined
sync + tracking penalty of `(2 * tp.syncErrGate)²` at `≤ c.missed * dep.rate`. -/
theorem tight_sync_tracking_bad_cap [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (hpos : 0 < (c.sync : ℝ) + (c.tracking : ℝ)) (hcm : 0 < c.missed) :
    ((c.sync : ℝ) + (c.tracking : ℝ))
        * (2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2
      ≤ (c.missed : ℝ) * dep.rate := by
  have h1 := tightParams_syncErrGate_sq_mul_le dep lookahead c hk hpos hcm
  have heq : ((c.sync : ℝ) + (c.tracking : ℝ))
        * (2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2
      = 4 * (((c.sync : ℝ) + (c.tracking : ℝ))
        * ((tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2) := by ring
  rw [heq]; linarith

/-- **Sharp deterministic LQR-guard quadratic cost cap (`tight_sync_tracking_lqrGuard_cap`):**
for ANY deployment, positive `c.sync + c.tracking` and `c.missed`, and valid `knobs`,
the deterministic playout guard `|latX - lvlX| ≤ knobs.lqrGateFrac * tp.syncErrGate` caps the
combined sync + tracking penalty of `(knobs.lqrGateFrac * tp.syncErrGate)²` at
`≤ (knobs.lqrGateFrac² / 4) * c.missed * dep.rate`. -/
theorem tight_sync_tracking_lqrGuard_cap [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (hpos : 0 < (c.sync : ℝ) + (c.tracking : ℝ)) (hcm : 0 < c.missed) :
    ((c.sync : ℝ) + (c.tracking : ℝ))
        * (knobs.lqrGateFrac * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2
      ≤ (knobs.lqrGateFrac ^ 2 / 4) * ((c.missed : ℝ) * dep.rate) := by
  have h1 := tightParams_syncErrGate_sq_mul_le dep lookahead c hk hpos hcm
  have hsq : 0 ≤ knobs.lqrGateFrac ^ 2 := sq_nonneg _
  calc ((c.sync : ℝ) + (c.tracking : ℝ))
          * (knobs.lqrGateFrac * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2
      = knobs.lqrGateFrac ^ 2 * (((c.sync : ℝ) + (c.tracking : ℝ))
          * ((tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2) := by ring
    _ ≤ knobs.lqrGateFrac ^ 2 * ((c.missed : ℝ) * dep.rate / 4) :=
          mul_le_mul_of_nonneg_left h1 hsq
    _ = (knobs.lqrGateFrac ^ 2 / 4) * ((c.missed : ℝ) * dep.rate) := by ring

end LqrLyapunov

/-! ## Section 2: Master Fubini-to-`longRun` & Tail-Uniform Accrued Cost Lemmas -/

section LongRunFubiniMaster

/-- **Master Fubini + `limsup` startup-elimination lemma:**
if `F : UnifiedSpace H R → Time → ℝ≥0∞` is monotone in `T`, measurable at each integer horizon
`N + 1`, and satisfies `∫⁻ ω, F (θ, ω) (N + 1) ∂dynMeasure ≤ A θ * N + B θ` with
`∫⁻ θ, B θ ∂hyperMeasure ≠ ⊤`, then `longRun (fun T => ∫⁻ p, F p T ∂unifiedMeasure)
≤ ∫⁻ θ, A θ ∂hyperMeasure` (killing all `O(1)` startup, warm-up, and boundary transients!). -/
theorem longRun_unifiedMeasure_le_of_cond_nat_bound
    {F : UnifiedSpace H R → Time → ℝ≥0∞} {A B : HyperSpace H R → ℝ≥0∞}
    (hmono : ∀ p, Monotone (F p))
    (hmeas : ∀ N : ℕ, Measurable fun p => F p ((N : ℝ) + 1))
    (hA_m : Measurable A)
    (hcond : ∀ θ (N : ℕ), ∫⁻ ω, F (θ, ω) ((N : ℝ) + 1) ∂dynMeasure ≤ A θ * (N : ℝ≥0∞) + B θ)
    (hB_fin : ∫⁻ θ, B θ ∂hyperMeasure ≠ ⊤) :
    longRun (fun T => ∫⁻ p, F p T ∂unifiedMeasure) ≤ ∫⁻ θ, A θ ∂hyperMeasure := by
  refine longRun_le_of_nat_bound
    (fun T₁ T₂ h12 => lintegral_mono fun p => hmono p h12) hB_fin fun N => ?_
  show ∫⁻ p, F p ((N : ℝ) + 1) ∂(hyperMeasure.prod dynMeasure) ≤ _
  rw [lintegral_prod _ (hmeas N).aemeasurable]
  calc ∫⁻ θ, (∫⁻ ω, F (θ, ω) ((N : ℝ) + 1) ∂dynMeasure) ∂hyperMeasure
      ≤ ∫⁻ θ, (A θ * (N : ℝ≥0∞) + B θ) ∂hyperMeasure := lintegral_mono fun θ => hcond θ N
    _ = (∫⁻ θ, A θ * (N : ℝ≥0∞) ∂hyperMeasure) + ∫⁻ θ, B θ ∂hyperMeasure :=
          lintegral_add_left (hA_m.mul_const _) _
    _ = (∫⁻ θ, A θ ∂hyperMeasure) * (N : ℝ≥0∞) + ∫⁻ θ, B θ ∂hyperMeasure := by
          rw [lintegral_mul_const _ hA_m]

/-- **Tail-uniform `longRun` `accruedFrames` lemma (`longRun_accruedFrames_le_of_tail_uniform`):**
any per-frame cost `f p n ≤ C_cap < ⊤` with uniform expectation `∫⁻ p, f p n ≤ q` for all `n ≥ N₀`
has unconditional `longRun` accrued expectation `≤ q * ofReal (exp (2 * maxClockLogRate))`,
eliminating all startup frames `n < N₀` automatically! -/
theorem longRun_accruedFrames_le_of_tail_uniform [DecidableEq H] (dep : Deployment H R)
    {f : UnifiedSpace H R → ℕ → ℝ≥0∞} (hf_m : ∀ n, Measurable fun p => f p n)
    {C_cap q : ℝ≥0∞} (hC : C_cap ≠ ⊤) (hcap : ∀ p n, f p n ≤ C_cap)
    (N₀ : ℕ) (htail : ∀ n, N₀ ≤ n → ∫⁻ p, f p n ∂unifiedMeasure ≤ q) :
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames (f p) T ∂unifiedMeasure)
      ≤ q * ENNReal.ofReal (Real.exp (2 * maxClockLogRate)) := by
  by_cases hq_top : q = ⊤
  · subst hq_top
    have hexp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (2 * maxClockLogRate)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    rw [ENNReal.top_mul hexp_pos.ne']; exact le_top
  set rOut : ℝ := dep.rate * Real.exp maxClockLogRate
  set dtHi : ℝ := Real.exp maxClockLogRate / dep.rate
  have hrOut_pos : 0 < rOut := mul_pos dep.rate_pos (Real.exp_pos _)
  have hdtHi_pos : 0 < dtHi := div_pos (Real.exp_pos _) dep.rate_pos
  have hprod : rOut * dtHi = Real.exp (2 * maxClockLogRate) := by
    dsimp only [rOut, dtHi]
    have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
    have hexp : Real.exp maxClockLogRate * Real.exp maxClockLogRate
        = Real.exp (2 * maxClockLogRate) := by
      rw [← Real.exp_add]; congr 1; ring
    calc dep.rate * Real.exp maxClockLogRate * (Real.exp maxClockLogRate / dep.rate)
        = (dep.rate / dep.rate) * (Real.exp maxClockLogRate * Real.exp maxClockLogRate) := by ring
      _ = 1 * Real.exp (2 * maxClockLogRate) := by rw [div_self hne, hexp]
      _ = Real.exp (2 * maxClockLogRate) := one_mul _
  have hmono : Monotone fun T : Time =>
      ∫⁻ p, (unifiedWorld dep p).accruedFrames (f p) T ∂unifiedMeasure := fun T₁ T₂ h12 =>
    lintegral_mono fun p => tsum_le_tsum fun n => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
      · exact zero_le
      · exact le_rfl
  set Cconst : ℝ≥0∞ :=
    ENNReal.ofReal dtHi * ((N₀ : ℝ≥0∞) * C_cap + ENNReal.ofReal (rOut + 2) * q)
  have hCconst_ne_top : Cconst ≠ ⊤ := by
    dsimp only [Cconst]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_top⟩)
  refine longRun_le_of_nat_bound hmono hCconst_ne_top fun N => ?_
  set K : ℕ := ⌈rOut * ((N : ℝ) + 1)⌉₊ + 1
  have hpt : ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedFrames (f p) ((N : ℝ) + 1)
        ≤ ENNReal.ofReal dtHi
            * (∑ n ∈ Finset.range K, if n < N₀ then C_cap else f p n) := fun p => by
    unfold World.accruedFrames
    have hsupp : ∀ n : ℕ, n ∉ Finset.range K →
        (if (unifiedWorld dep p).source.capture n < (N : ℝ) + 1 then
          f p n * ENNReal.ofReal ((unifiedWorld dep p).source.capture (n + 1)
            - (unifiedWorld dep p).source.capture n) else 0) = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hge : ¬ (unifiedWorld dep p).source.capture n < (N : ℝ) + 1 := fun hlt => by
        have hbd := unifiedWorld_capture_lt_bound dep p hlt
        have hK1 : rOut * ((N : ℝ) + 1) ≤ (K : ℝ) := by
          have := Nat.le_ceil (rOut * ((N : ℝ) + 1))
          have h2 : (⌈rOut * ((N : ℝ) + 1)⌉₊ : ℝ) ≤ (K : ℝ) := by
            dsimp only [K]; exact_mod_cast Nat.le_succ ⌈rOut * ((N : ℝ) + 1)⌉₊
          exact this.trans h2
        have hKn : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [hge]
    rw [tsum_eq_sum hsupp, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hstep : (unifiedWorld dep p).source.capture (n + 1)
        - (unifiedWorld dep p).source.capture n ≤ dtHi := by
      have h := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
      have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hdiff] at h
      have heq : Real.exp maxClockLogRate * (1 / dep.rate) = dtHi := by
        dsimp only [dtHi]; ring
      change (unifiedWorld dep p).source.capture (n + 1)
        - (unifiedWorld dep p).source.capture n ≤ dtHi
      linarith
    split_ifs with hlt hsmall
    · rw [mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hstep) (hcap p n)
    · rw [mul_comm]
      gcongr
    · exact zero_le
    · exact zero_le
  have hsum_m : ∀ n : ℕ, Measurable fun p : UnifiedSpace H R =>
      if n < N₀ then C_cap else f p n := fun n => by
    by_cases h : n < N₀
    · simp only [h, ↓reduceIte]; exact measurable_const
    · simp only [h, ↓reduceIte]; exact hf_m n
  have hK_le : (K : ℝ≥0∞) ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2) := by
    have hK_real : (K : ℝ) ≤ rOut * (N : ℝ) + (rOut + 2) := by
      have hc := Nat.ceil_lt_add_one (mul_nonneg hrOut_pos.le (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1))
      dsimp only [K]; push_cast; linarith
    calc (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
      _ ≤ ENNReal.ofReal (rOut * (N : ℝ) + (rOut + 2)) := ENNReal.ofReal_le_ofReal hK_real
      _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul hrOut_pos.le, ENNReal.ofReal_natCast]
  calc ∫⁻ p, (unifiedWorld dep p).accruedFrames (f p) ((N : ℝ) + 1) ∂unifiedMeasure
      ≤ ∫⁻ p, ENNReal.ofReal dtHi
            * (∑ n ∈ Finset.range K, if n < N₀ then C_cap else f p n) ∂unifiedMeasure :=
          lintegral_mono hpt
    _ = ENNReal.ofReal dtHi
          * ∑ n ∈ Finset.range K, ∫⁻ p, (if n < N₀ then C_cap else f p n) ∂unifiedMeasure := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum _ fun n _ => hsum_m n]
    _ ≤ ENNReal.ofReal dtHi
          * ∑ n ∈ Finset.range K, ((if n < N₀ then C_cap else 0) + q) := by
          gcongr with n _
          by_cases h : n < N₀
          · simp only [h, ↓reduceIte, lintegral_const, measure_univ, mul_one]
            exact le_self_add
          · simp only [h, ↓reduceIte, zero_add]
            exact htail n (not_lt.mp h)
    _ = ENNReal.ofReal dtHi
          * ((∑ n ∈ Finset.range K, if n < N₀ then C_cap else 0) + (K : ℝ≥0∞) * q) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal dtHi * ((N₀ : ℝ≥0∞) * C_cap + (K : ℝ≥0∞) * q) := by
          gcongr
          calc ∑ n ∈ Finset.range K, (if n < N₀ then C_cap else 0)
              = ∑ n ∈ (Finset.range K).filter (· < N₀), C_cap := by
                  rw [Finset.sum_filter]
            _ = (((Finset.range K).filter (· < N₀)).card : ℝ≥0∞) * C_cap := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N₀ : ℝ≥0∞) * C_cap := by
                  gcongr
                  have hsub : (Finset.range K).filter (· < N₀) ⊆ Finset.range N₀ := fun n hn => by
                    rw [Finset.mem_filter] at hn; exact Finset.mem_range.mpr hn.2
                  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range N₀)
    _ ≤ ENNReal.ofReal dtHi
          * ((N₀ : ℝ≥0∞) * C_cap
            + (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2)) * q) := by
          gcongr
    _ = q * ENNReal.ofReal (Real.exp (2 * maxClockLogRate)) * (N : ℝ≥0∞) + Cconst := by
          dsimp only [Cconst]
          have hmul_dt : ENNReal.ofReal dtHi * ENNReal.ofReal rOut
              = ENNReal.ofReal (Real.exp (2 * maxClockLogRate)) := by
            rw [← ENNReal.ofReal_mul hdtHi_pos.le, mul_comm, hprod]
          calc ENNReal.ofReal dtHi
                * ((N₀ : ℝ≥0∞) * C_cap
                  + (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2)) * q)
              = (ENNReal.ofReal dtHi * ENNReal.ofReal rOut) * q * (N : ℝ≥0∞)
                + ENNReal.ofReal dtHi
                  * ((N₀ : ℝ≥0∞) * C_cap + ENNReal.ofReal (rOut + 2) * q) := by ring
            _ = q * ENNReal.ofReal (Real.exp (2 * maxClockLogRate)) * (N : ℝ≥0∞)
                + ENNReal.ofReal dtHi
                  * ((N₀ : ℝ≥0∞) * C_cap + ENNReal.ofReal (rOut + 2) * q) := by
                  rw [hmul_dt]; ring

/-- **Tail-uniform `longRun` `accruedOutputs` lemma (`longRun_accruedOutputs_le_of_tail_uniform`):**
any bounded per-sample cost `f p r k ≤ C_cap < ⊤` with uniform expectation `∫⁻ p, f p r k ≤ q`
for all `r` and all `k ≥ K₀` has unconditional `longRun` accrued expectation
`≤ q * ofReal (dep.rate * exp maxClockLogRate)`. Handles Gaussian `devStartTime` via a cutoff
`M → ∞` with zero extra constant and zero correlation assumptions! -/
theorem longRun_accruedOutputs_le_of_tail_uniform [DecidableEq H] (dep : Deployment H R)
    {f : UnifiedSpace H R → Fin R → ℕ → ℝ≥0∞} (hf_m : ∀ r k, Measurable fun p => f p r k)
    {C_cap q : ℝ≥0∞} (hC : C_cap ≠ ⊤) (hcap : ∀ p r k, f p r k ≤ C_cap)
    (K₀ : ℕ) (htail : ∀ r k, K₀ ≤ k → ∫⁻ p, f p r k ∂unifiedMeasure ≤ q) :
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs (f p) T ∂unifiedMeasure)
      ≤ q * ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  by_cases hR : R = 0
  · subst hR
    have h0 : (fun T : Time => ∫⁻ p : UnifiedSpace H 0,
        (unifiedWorld dep p).accruedOutputs (f p) T ∂unifiedMeasure) = fun _ => 0 :=
      funext fun T => by simp [World.accruedOutputs]
    rw [h0]; simp [longRun]
  by_cases hq_top : q = ⊤
  · subst hq_top
    have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) :=
      ENNReal.ofReal_pos.mpr (mul_pos dep.rate_pos (Real.exp_pos _))
    rw [ENNReal.top_mul hr_pos.ne']; exact le_top
  set rOut : ℝ := dep.rate * Real.exp maxClockLogRate
  have hrOut_pos : 0 < rOut := mul_pos dep.rate_pos (Real.exp_pos _)
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hmono : Monotone fun T : Time =>
      ∫⁻ p, (unifiedWorld dep p).accruedOutputs (f p) T ∂unifiedMeasure := fun T₁ T₂ h12 =>
    lintegral_mono fun p => by
      unfold World.accruedOutputs
      gcongr with r _ k
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (lt_of_lt_of_le h1 h12))
      · exact zero_le
      · exact le_rfl
  -- Step 1: For EVERY `M > 0`, prove `longRun ≤ q * rOut + C_cap * rOut * ofReal (10 / M)`.
  have hbound_M : ∀ M : ℝ, 0 < M →
      longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs (f p) T ∂unifiedMeasure)
        ≤ q * ENNReal.ofReal rOut + C_cap * ENNReal.ofReal rOut * ENNReal.ofReal (10 / M) := by
    intro M hM
    set tailM : ℝ≥0∞ := C_cap * ENNReal.ofReal rOut * ENNReal.ofReal (10 / M)
    set Cconst : ℝ≥0∞ :=
      (K₀ : ℝ≥0∞) * C_cap + ENNReal.ofReal (rOut * (M + 1) + 2) * q
        + C_cap * ENNReal.ofReal (11 * rOut + 1)
    have hCconst_top : Cconst ≠ ⊤ := by
      dsimp only [Cconst]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_top⟩,
        ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top⟩
    refine longRun_le_of_nat_bound hmono hCconst_top fun N => ?_
    set K : ℕ := ⌈rOut * ((N : ℝ) + 1 + M)⌉₊ + 1
    have hK_le : (K : ℝ≥0∞)
        ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut * (M + 1) + 2) := by
      have hK_real : (K : ℝ) ≤ rOut * (N : ℝ) + (rOut * (M + 1) + 2) := by
        have hc := Nat.ceil_lt_add_one
          (mul_nonneg hrOut_pos.le (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1 + M))
        dsimp only [K]; push_cast; linarith
      calc (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
        _ ≤ ENNReal.ofReal (rOut * (N : ℝ) + (rOut * (M + 1) + 2)) :=
              ENNReal.ofReal_le_ofReal hK_real
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut * (M + 1) + 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul hrOut_pos.le, ENNReal.ofReal_natCast]
    have hper : ∀ r : Fin R,
        ∃ U : UnifiedSpace H R → ℝ≥0∞,
          Measurable U
          ∧ (∀ p, (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1
                then f p r k else 0) ≤ U p)
          ∧ ∫⁻ p, U p ∂unifiedMeasure
              ≤ (q * ENNReal.ofReal rOut + tailM) * (N : ℝ≥0∞) + Cconst := fun r => by
      set S_big : Set (UnifiedSpace H R) :=
        {p | M < -PathSample.devStartTime (extractDyn p.2) (dep.device r)}
      have hS_meas : MeasurableSet S_big := by
        have hm : Measurable fun p : UnifiedSpace H R =>
            -PathSample.devStartTime (extractDyn p.2) (dep.device r) := by
          change Measurable fun p : UnifiedSpace H R => -((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r)))
          fun_prop
        exact measurableSet_lt measurable_const hm
      set U : UnifiedSpace H R → ℝ≥0∞ := fun p =>
        (∑ k ∈ Finset.range K, if k < K₀ then C_cap else f p r k)
          + S_big.indicator (fun p => C_cap * ENNReal.ofReal (rOut * ((N : ℝ) + 1
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) p
      have hterm1_m : Measurable fun p : UnifiedSpace H R =>
          ∑ k ∈ Finset.range K, if k < K₀ then C_cap else f p r k :=
        Finset.measurable_sum _ fun k _ => by
          by_cases h : k < K₀
          · simp only [h, ↓reduceIte]; exact measurable_const
          · simp only [h, ↓reduceIte]; exact hf_m r k
      have hU_m : Measurable U := by
        refine hterm1_m.add (Measurable.indicator ?_ hS_meas)
        change Measurable fun p : UnifiedSpace H R =>
          C_cap * ENNReal.ofReal (rOut * ((N : ℝ) + 1
            + max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r))))) + 1)
        fun_prop
      have hpt : ∀ p : UnifiedSpace H R,
          (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1
            then f p r k else 0) ≤ U p := by
        intro p
        dsimp only [U]
        by_cases hbig : p ∈ S_big
        · refine le_trans ?_ (le_add_left le_rfl)
          rw [Set.indicator_of_mem hbig]
          calc ∑' k : ℕ, (if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1
                  then f p r k else 0)
              ≤ ∑' k : ℕ, C_cap * (if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1
                  then (1 : ℝ≥0∞) else 0) :=
                  tsum_le_tsum fun k => by split_ifs <;> simp [hcap p r k]
            _ = C_cap * ∑' k : ℕ, (if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1
                  then (1 : ℝ≥0∞) else 0) := ENNReal.tsum_mul_left
            _ ≤ C_cap * ENNReal.ofReal (rOut * ((N : ℝ) + 1
                  + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1) := by
                  gcongr; exact unifiedWorld_outCount_le dep p r (by positivity)
        · refine le_trans ?_ le_self_add
          have hleM : -PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ M :=
            not_lt.mp hbig
          have hsupp : ∀ k : ℕ, k ∉ Finset.range K →
              (if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1 then f p r k else 0) = 0 := by
            intro k hk
            rw [Finset.mem_range, not_lt] at hk
            have hge : ¬ ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1 := fun hlt => by
              have hbd := unifiedWorld_out_lt_bound dep p r hlt
              have hK1 : rOut * ((N : ℝ) + 1 + M) ≤ (K : ℝ) := by
                have := Nat.le_ceil (rOut * ((N : ℝ) + 1 + M))
                have h2 : (⌈rOut * ((N : ℝ) + 1 + M)⌉₊ : ℝ) ≤ (K : ℝ) := by
                  dsimp only [K]; exact_mod_cast Nat.le_succ ⌈rOut * ((N : ℝ) + 1 + M)⌉₊
                exact this.trans h2
              have hKn : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              have hsub : (N : ℝ) + 1 - PathSample.devStartTime (extractDyn p.2) (dep.device r)
                  ≤ (N : ℝ) + 1 + M := by linarith
              have hmul := mul_le_mul_of_nonneg_left hsub hrOut_pos.le
              linarith
            simp [hge]
          rw [tsum_eq_sum hsupp]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact hcap p r k
          · exact le_rfl
          · exact zero_le
          · exact zero_le
      have hbig_prob : unifiedMeasure S_big ≤ ENNReal.ofReal (10 / M) := by
        have hsub : S_big ⊆ {p : UnifiedSpace H R |
            ENNReal.ofReal M ≤ ENNReal.ofReal
              (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))} := fun p hp =>
          ENNReal.ofReal_le_ofReal (le_trans (le_of_lt hp) (le_max_right _ _))
        have hm_pos : Measurable fun p : UnifiedSpace H R =>
            ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) := by
          change Measurable fun p : UnifiedSpace H R =>
            ENNReal.ofReal (max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r)))))
          fun_prop
        have hmk := mul_meas_ge_le_lintegral₀ (μ := unifiedMeasure) hm_pos.aemeasurable
          (ENNReal.ofReal M)
        have hint_neg : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
            (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) ∂unifiedMeasure
            ≤ ENNReal.ofReal 10 := by
          show ∫⁻ p, _ ∂(hyperMeasure.prod dynMeasure) ≤ _
          rw [lintegral_prod _ hm_pos.aemeasurable]
          calc ∫⁻ _θ, (∫⁻ ω, ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure)
                  ∂hyperMeasure
              ≤ ∫⁻ _θ, ENNReal.ofReal 10 ∂hyperMeasure :=
                  lintegral_mono fun _ => lintegral_neg_devStartTime_le (dep.device r)
            _ = ENNReal.ofReal 10 := by rw [lintegral_const, measure_univ, mul_one]
        have hmul : ENNReal.ofReal M * unifiedMeasure S_big ≤ ENNReal.ofReal 10 :=
          calc ENNReal.ofReal M * unifiedMeasure S_big
              ≤ ENNReal.ofReal M * unifiedMeasure {p : UnifiedSpace H R |
                  ENNReal.ofReal M ≤ ENNReal.ofReal
                    (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))} := by
                  gcongr
            _ ≤ ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
                  ∂unifiedMeasure := hmk
            _ ≤ ENNReal.ofReal 10 := hint_neg
        have hM_ne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
        rw [ENNReal.ofReal_div_of_pos hM,
          ENNReal.le_div_iff_mul_le (Or.inl hM_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmul
      have hterm2_int :
          ∫⁻ p, S_big.indicator (fun p => C_cap * ENNReal.ofReal (rOut * ((N : ℝ) + 1
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) p
            ∂unifiedMeasure
          ≤ tailM * (N : ℝ≥0∞) + C_cap * ENNReal.ofReal (11 * rOut + 1) := by
        have hsplit : ∀ p : UnifiedSpace H R,
            S_big.indicator (fun p => C_cap * ENNReal.ofReal (rOut * ((N : ℝ) + 1
                + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)) p
            ≤ S_big.indicator (fun _ => C_cap * ENNReal.ofReal rOut * (N : ℝ≥0∞)) p
              + C_cap * ENNReal.ofReal (rOut + 1)
              + C_cap * ENNReal.ofReal rOut * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) := fun p => by
          by_cases h : p ∈ S_big
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
            have h1 : rOut * ((N : ℝ) + 1
                  + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1
                = rOut * (N : ℝ) + (rOut + 1)
                  + rOut * max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
              ring
            rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_pos.le (le_max_left _ _)),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul hrOut_pos.le, ENNReal.ofReal_mul hrOut_pos.le,
              ENNReal.ofReal_natCast, mul_add, mul_add, mul_assoc, mul_assoc]
          · rw [Set.indicator_of_notMem h]; exact zero_le
        have hm_ind : Measurable fun p : UnifiedSpace H R =>
            S_big.indicator (fun _ => C_cap * ENNReal.ofReal rOut * (N : ℝ≥0∞)) p :=
          measurable_const.indicator hS_meas
        have hm_neg : Measurable fun p : UnifiedSpace H R =>
            ENNReal.ofReal (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) := by
          change Measurable fun p : UnifiedSpace H R =>
            ENNReal.ofReal (max 0 (-((1 / 4 : ℝ) * p.2 (.devStartG (dep.device r)))))
          fun_prop
        calc ∫⁻ p, S_big.indicator _ p ∂unifiedMeasure
            ≤ ∫⁻ p, (S_big.indicator (fun _ => C_cap * ENNReal.ofReal rOut * (N : ℝ≥0∞)) p
                + C_cap * ENNReal.ofReal (rOut + 1)
                + C_cap * ENNReal.ofReal rOut * ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))))
                ∂unifiedMeasure := lintegral_mono hsplit
          _ = (C_cap * ENNReal.ofReal rOut * (N : ℝ≥0∞)) * unifiedMeasure S_big
              + C_cap * ENNReal.ofReal (rOut + 1)
              + (C_cap * ENNReal.ofReal rOut) * ∫⁻ p, ENNReal.ofReal
                  (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
                  ∂unifiedMeasure := by
                have hm3 : Measurable fun p : UnifiedSpace H R =>
                    C_cap * ENNReal.ofReal rOut * ENNReal.ofReal
                      (max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) :=
                  measurable_const.mul hm_neg
                rw [lintegral_add_right _ hm3, lintegral_add_left hm_ind, lintegral_indicator hS_meas,
                  setLIntegral_const, lintegral_const, measure_univ, mul_one,
                  lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)]
          _ ≤ (C_cap * ENNReal.ofReal rOut * (N : ℝ≥0∞)) * ENNReal.ofReal (10 / M)
              + C_cap * ENNReal.ofReal (rOut + 1)
              + (C_cap * ENNReal.ofReal rOut) * ENNReal.ofReal 10 := by
                gcongr
                show ∫⁻ p, _ ∂(hyperMeasure.prod dynMeasure) ≤ _
                rw [lintegral_prod _ hm_neg.aemeasurable]
                calc ∫⁻ _θ, (∫⁻ ω, ENNReal.ofReal
                        (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)))
                        ∂dynMeasure) ∂hyperMeasure
                    ≤ ∫⁻ _θ, ENNReal.ofReal 10 ∂hyperMeasure :=
                        lintegral_mono fun _ => lintegral_neg_devStartTime_le (dep.device r)
                  _ = ENNReal.ofReal 10 := by rw [lintegral_const, measure_univ, mul_one]
          _ = tailM * (N : ℝ≥0∞) + C_cap * ENNReal.ofReal (11 * rOut + 1) := by
                dsimp only [tailM]
                have hr10 : ENNReal.ofReal (rOut + 1) + ENNReal.ofReal rOut * ENNReal.ofReal 10
                    = ENNReal.ofReal (11 * rOut + 1) := by
                  rw [← ENNReal.ofReal_mul hrOut_pos.le,
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  congr 1; ring
                calc (C_cap * ENNReal.ofReal rOut * (N : ℝ≥0∞)) * ENNReal.ofReal (10 / M)
                      + C_cap * ENNReal.ofReal (rOut + 1)
                      + C_cap * ENNReal.ofReal rOut * ENNReal.ofReal 10
                    = (C_cap * ENNReal.ofReal rOut * ENNReal.ofReal (10 / M)) * (N : ℝ≥0∞)
                      + C_cap * (ENNReal.ofReal (rOut + 1)
                        + ENNReal.ofReal rOut * ENNReal.ofReal 10) := by ring
                  _ = _ := by rw [hr10]
      have hterm1_int :
          ∫⁻ p, (∑ k ∈ Finset.range K, if k < K₀ then C_cap else f p r k) ∂unifiedMeasure
          ≤ (K₀ : ℝ≥0∞) * C_cap
            + (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2)) * q
            + ENNReal.ofReal (rOut * M) * q := by
        rw [lintegral_finsetSum _ fun k _ => by
          by_cases h : k < K₀
          · simp only [h, ↓reduceIte]; exact measurable_const
          · simp only [h, ↓reduceIte]; exact hf_m r k]
        calc ∑ k ∈ Finset.range K, ∫⁻ p, (if k < K₀ then C_cap else f p r k) ∂unifiedMeasure
            ≤ ∑ k ∈ Finset.range K, ((if k < K₀ then C_cap else 0) + q) := by
                gcongr with k _
                by_cases h : k < K₀
                · simp only [h, ↓reduceIte, lintegral_const, measure_univ, mul_one]; exact le_self_add
                · simp only [h, ↓reduceIte, zero_add]; exact htail r k (not_lt.mp h)
          _ = (∑ k ∈ Finset.range K, if k < K₀ then C_cap else 0) + (K : ℝ≥0∞) * q := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (K₀ : ℝ≥0∞) * C_cap + (K : ℝ≥0∞) * q := by
                gcongr
                calc ∑ k ∈ Finset.range K, (if k < K₀ then C_cap else 0)
                    = ∑ _k ∈ (Finset.range K).filter (· < K₀), C_cap := by rw [Finset.sum_filter]
                  _ = (((Finset.range K).filter (· < K₀)).card : ℝ≥0∞) * C_cap := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (K₀ : ℝ≥0∞) * C_cap := by
                        gcongr
                        have hsub : (Finset.range K).filter (· < K₀) ⊆ Finset.range K₀ :=
                          fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
                        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range K₀)
          _ ≤ (K₀ : ℝ≥0∞) * C_cap
              + (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut * (M + 1) + 2)) * q := by
                gcongr
          _ = (K₀ : ℝ≥0∞) * C_cap
              + (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2)) * q
              + ENNReal.ofReal (rOut * M) * q := by
                have hsp : ENNReal.ofReal (rOut * (M + 1) + 2)
                    = ENNReal.ofReal (rOut + 2) + ENNReal.ofReal (rOut * M) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
                rw [hsp]; ring
      refine ⟨U, hU_m, hpt, ?_⟩
      calc ∫⁻ p, U p ∂unifiedMeasure
          = (∫⁻ p, (∑ k ∈ Finset.range K, if k < K₀ then C_cap else f p r k) ∂unifiedMeasure)
            + ∫⁻ p, S_big.indicator _ p ∂unifiedMeasure := lintegral_add_left hterm1_m _
        _ ≤ ((K₀ : ℝ≥0∞) * C_cap
              + (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 2)) * q
              + ENNReal.ofReal (rOut * M) * q)
            + (tailM * (N : ℝ≥0∞) + C_cap * ENNReal.ofReal (11 * rOut + 1)) :=
              add_le_add hterm1_int hterm2_int
        _ = (q * ENNReal.ofReal rOut + tailM) * (N : ℝ≥0∞) + Cconst := by
              dsimp only [Cconst]
              have hsp : ENNReal.ofReal (rOut * (M + 1) + 2)
                  = ENNReal.ofReal (rOut + 2) + ENNReal.ofReal (rOut * M) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
              rw [hsp]; ring
    choose U hU_m hU_pt hU_int using hper
    -- Average over speakers `r : Fin R`
    calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs (f p) ((N : ℝ) + 1) ∂unifiedMeasure
        = (R : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ r : Fin R, ∑' k : ℕ,
            if ((unifiedWorld dep p).speaker r).out k < (N : ℝ) + 1
            then f p r k else 0) ∂unifiedMeasure := by
            unfold World.accruedOutputs
            exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0)
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ r : Fin R, U r p) ∂unifiedMeasure := by
            gcongr with p r _; exact hU_pt r p
      _ = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ p, U r p ∂unifiedMeasure := by
            rw [lintegral_finsetSum _ fun r _ => hU_m r]
      _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ((q * ENNReal.ofReal rOut + tailM) * (N : ℝ≥0∞) + Cconst) := by
            gcongr with r _; exact hU_int r
      _ = (q * ENNReal.ofReal rOut + tailM) * (N : ℝ≥0∞) + Cconst := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
  -- Step 2: Let `M → ∞` via `ENNReal.le_of_forall_pos_le_add`.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  set A : ℝ := C_cap.toReal * rOut * 10
  set M : ℝ := max 1 (A / (ε : ℝ))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail_le : C_cap * ENNReal.ofReal rOut * ENNReal.ofReal (10 / M) ≤ (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hrOut_pos.le),
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hAM : A / (ε : ℝ) ≤ M := le_max_right _ _
    have h1 : A ≤ (ε : ℝ) * M := (div_le_iff₀' hε_pos).mp hAM
    have h2 : A / M ≤ (ε : ℝ) := (div_le_iff₀ hM_pos).mpr h1
    calc C_cap.toReal * rOut * (10 / M) = A / M := by dsimp only [A]; ring
      _ ≤ (ε : ℝ) := h2
  exact (hbound_M M hM_pos).trans (add_le_add le_rfl htail_le)

end LongRunFubiniMaster

/-! ## Section 3: Unconditional Full-Prior `longRun` Roughness Bound (`120×` Sharper) -/

section UnifiedTightRoughness

/-- **100% symbolic parametric smooth roughness rate** of `unifiedTightSolution` on `UnifiedWorld`:
uses the interior vs. block-boundary `paceChangeSq` split from `UnifiedTightDelivery` (`~107 s⁻²`
at 48 kHz / 5 ms blocks / `u = 1/1200`, `120×` sharper than charging `(2u)²` on every sample). -/
def tightSmoothRoughRate [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) : ℝ :=
  let rOut := dep.rate * Real.exp maxClockLogRate
  let u := knobs.speedBound
  let capInt := tightInteriorPaceCap dep lookahead c knobs
  let bMin := (tightMinOutBlock dep : ℝ)
  (2 * dep.rate * Real.exp (5 * maxClockLogRate) * (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
    + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
      * ((R : ℝ) / 10 ^ 10) / dep.rate) * rOut

theorem tightSmoothRoughRate_nonneg [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 ≤ tightSmoothRoughRate dep lookahead c knobs := by
  unfold tightSmoothRoughRate
  have hrp : 0 < dep.rate := dep.rate_pos
  have hbMin : 0 < (tightMinOutBlock dep : ℝ) := Nat.cast_pos.mpr (tightMinOutBlock_pos dep)
  have hu : 0 ≤ knobs.speedBound := hk.speedBound_nonneg
  positivity

/-- **Unconditional full-prior `longRun` roughness bound for `unifiedTightSolution`:**
for arbitrary finite `dep : Deployment H R`, `lookahead`, ALL 6 weights `c : Weights`, and ALL
valid `knobs : TightKnobs ℝ`, given any discontinuity-rate bound `discRate`:
`longRun (E[accruedOutputs roughnessCost]) ≤ ofReal (tightSmoothRoughRate ...) +
 ofReal (unifiedJumpRoughCap dep u) * discRate`. -/
theorem unifiedTightSolution_longRun_roughness_le [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    {discRate : ℝ≥0∞}
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt ((unifiedTightSolution dep lookahead c knobs).plays
            (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ discRate) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost
            ((unifiedTightSolution dep lookahead c knobs).plays
              (unifiedWorld dep p) lookahead)) T ∂unifiedMeasure)
      ≤ ENNReal.ofReal (tightSmoothRoughRate dep lookahead c knobs)
        + ENNReal.ofReal (unifiedJumpRoughCap dep knobs.speedBound) * discRate := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set rOut : ℝ := dep.rate * Real.exp maxClockLogRate
  set u : ℝ := knobs.speedBound
  set capInt : ℝ := tightInteriorPaceCap dep lookahead c knobs
  set bMin : ℝ := (tightMinOutBlock dep : ℝ)
  set c1 : ℝ := 2 * dep.rate * Real.exp (5 * maxClockLogRate)
    * (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
  set c2 : ℝ := 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate) / dep.rate
  set cConst : ℝ := 6 * dep.rate * Real.exp (5 * maxClockLogRate) * (2 * u) ^ 2
  set cJ : ℝ := unifiedJumpRoughCap dep u
  have hrp : 0 < dep.rate := dep.rate_pos
  have hbMin_pos : 0 < bMin := Nat.cast_pos.mpr (tightMinOutBlock_pos dep)
  have hu0 : 0 ≤ u := hk.speedBound_nonneg
  have hrOut_nn : 0 ≤ rOut := by dsimp only [rOut]; positivity
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hcConst_nn : 0 ≤ cConst := by dsimp only [cConst]; positivity
  have hcJ_nn : 0 ≤ cJ := unifiedJumpRoughCap_nonneg dep u
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have hgOut_m : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  have hgOut_ge : ∀ T, 0 ≤ T → ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ gOut T p.2 := fun T hT p => by
    by_cases hR : R = 0
    · subst hR; simp [World.accruedOutputs, gOut]
    · unfold World.accruedOutputs; dsimp only [gOut]; gcongr with r _
      simpa [max_eq_right hT] using unifiedWorld_outCount_le dep p r hT
  have hgOut_int : ∀ N : ℕ,
      ∫⁻ ω : DynSpace H R, gOut ((N : ℝ) + 1) ω ∂dynMeasure
        ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun N => by
    by_cases hR : R = 0
    · subst hR; simp [gOut]
    · have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
      have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      dsimp only [gOut]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
        lintegral_finsetSum _ fun r _ => by
          change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
          fun_prop]
      have hper : ∀ r : Fin R,
          ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
          ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
        rw [max_eq_right hT_nn]
        have hrew : ∀ ω : DynSpace H R,
            ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
            = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
          have h1 : rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
              = rOut * (N : ℝ) + (rOut + 1)
                + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
          rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
            ENNReal.ofReal_add (by positivity) (by linarith),
            ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
        simp_rw [hrew]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
            ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
          _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                  ← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 2; ring
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, _ ∂dynMeasure
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr with r _; exact hper r
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
  have hlip_m : Measurable fun θ : HyperSpace H R =>
      ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) := by
    unfold maxDevWanderLipSq Unisono.Solutions.Adaptive.Unified.devWanderLip
      Unisono.Solutions.Adaptive.Unified.hostWanderLip
      Unisono.Solutions.Adaptive.Unified.ownDevWanderLip
      PathSample.hostWanderAmp PathSample.hostWanderTime
      PathSample.devWanderAmp PathSample.devWanderTime PathSample.logNorm
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun r _ => ?_)
    have hmh : ∀ h : H, Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.hostWanderAmpG h k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.hostWanderTimeG h k)) := fun h =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    have hmd : ∀ x : Option (Fin R), Measurable fun θ : HyperSpace H R =>
        ∑ k : Fin 2, 2 * Real.exp (Real.log (1 / 200000) + (2 / 5) * θ (.devWanderAmpG x k))
          / Real.exp ((if k = 0 then Real.log 300 else Real.log 1200)
            + (2 / 5) * θ (.devWanderTimeG x k)) := fun x =>
      Finset.measurable_sum Finset.univ fun k _ => by fun_prop
    exact (((hmh _).add (hmd _)).add ((hmh _).add (hmd _))).pow_const 2
  set fCont : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (ENNReal.ofReal c1 + ENNReal.ofReal c2
        * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1)))
      * gOut T p.2 ∂unifiedMeasure
  set fDisc : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R,
    (unifiedWorld dep p).accruedOutputs
      (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
    ∂unifiedMeasure
  have hT_le : ∀ T : Time, 0 ≤ T →
      ∫⁻ p : UnifiedSpace H R, (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ∂unifiedMeasure
        ≤ fCont T + ENNReal.ofReal cJ * fDisc T + ENNReal.ofReal (cConst + cJ) := fun T hT => by
    have hpt : ∀ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
            ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cJ * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + ENNReal.ofReal (cConst + cJ) := fun p => by
      have hdet := unifiedTightSolution_accruedOutputs_roughness_le dep lookahead c hk p T
      dsimp only at hdet
      have hlip_nn : 0 ≤ maxDevWanderLipSq dep (extractHyper p.1) := maxDevWanderLipSq_nonneg dep _
      have hc12 : ENNReal.ofReal (c1 + c2 * maxDevWanderLipSq dep (extractHyper p.1))
          = ENNReal.ofReal c1
            + ENNReal.ofReal c2 * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1)) := by
        rw [ENNReal.ofReal_add hc1_nn (mul_nonneg hc2_nn hlip_nn), ENNReal.ofReal_mul hc2_nn]
      have heq_coef : 2 * dep.rate * Real.exp (5 * maxClockLogRate)
              * (capInt ^ 2 + (3 / bMin) * (2 * u) ^ 2)
            + 200 * (1 + u) ^ 2 * Real.exp (11 * maxClockLogRate)
              * maxDevWanderLipSq dep (extractHyper p.1) / dep.rate
          = c1 + c2 * maxDevWanderLipSq dep (extractHyper p.1) := by
        dsimp only [c1, c2]; ring
      rw [heq_coef, hc12] at hdet
      calc (unifiedWorld dep p).accruedOutputs
              ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1)))
              * (unifiedWorld dep p).accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T
            + ENNReal.ofReal cConst
            + ENNReal.ofReal cJ
              * ((unifiedWorld dep p).accruedOutputs
                  (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
                + 1) := hdet
        _ ≤ (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cConst
            + (ENNReal.ofReal cJ * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
              + ENNReal.ofReal cJ) := by
              rw [mul_add, mul_one]; gcongr; exact hgOut_ge T hT p
        _ = (ENNReal.ofReal c1 + ENNReal.ofReal c2
                * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cJ * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + ENNReal.ofReal (cConst + cJ) := by
              rw [ENNReal.ofReal_add hcConst_nn hcJ_nn]; ring
    have hf1_m : Measurable fun p : UnifiedSpace H R =>
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2 :=
      ((measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst)))).mul
        ((hgOut_m T).comp measurable_snd)
    calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
            ∂unifiedMeasure
        ≤ ∫⁻ p, ((ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1))) * gOut T p.2
            + ENNReal.ofReal cJ * (unifiedWorld dep p).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + ENNReal.ofReal (cConst + cJ)) ∂unifiedMeasure := lintegral_mono hpt
      _ = fCont T + ENNReal.ofReal cJ * fDisc T + ENNReal.ofReal (cConst + cJ) := by
            rw [lintegral_add_right _ measurable_const, lintegral_add_left hf1_m,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
  have hfCont_lr : longRun fCont ≤ ENNReal.ofReal (tightSmoothRoughRate dep lookahead c knobs) := by
    have hfCont_mono : Monotone fCont := fun T₁ T₂ h12 => lintegral_mono fun p => by
      dsimp only [gOut]; gcongr
    set coeff : ℝ := c1 + c2 * ((R : ℝ) / 10 ^ 10)
    have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
    have hrate_eq : coeff * rOut = tightSmoothRoughRate dep lookahead c knobs := by
      dsimp only [coeff, c1, c2, rOut, u, capInt, bMin, tightSmoothRoughRate]; ring
    have hhyper_bd : ∫⁻ θ : HyperSpace H R,
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure
        ≤ ENNReal.ofReal coeff := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal c1 + ENNReal.ofReal c2
              * ∫⁻ θ, ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) ∂hyperMeasure
          ≤ ENNReal.ofReal c1 + ENNReal.ofReal c2 * ENNReal.ofReal ((R : ℝ) / 10 ^ 10) := by
              gcongr; exact lintegral_maxDevWanderLipSq_le dep
        _ = ENNReal.ofReal coeff := by
              rw [← ENNReal.ofReal_mul hc2_nn, ← ENNReal.ofReal_add hc1_nn (by positivity)]
    refine longRun_le_of_nat_bound hfCont_mono
      (C := ENNReal.ofReal coeff * ENNReal.ofReal (11 * rOut + 1))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun N => ?_
    have hf1_m : Measurable fun p : UnifiedSpace H R =>
        (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper p.1)))
        * gOut ((N : ℝ) + 1) p.2 :=
      (measurable_const.add (measurable_const.mul (hlip_m.comp measurable_fst))).mul
        ((hgOut_m _).comp measurable_snd)
    show ∫⁻ p, _ ∂(hyperMeasure.prod dynMeasure) ≤ _
    rw [lintegral_prod _ hf1_m.aemeasurable]
    have hprod_eq : ∫⁻ θ, (∫⁻ ω, (ENNReal.ofReal c1 + ENNReal.ofReal c2
          * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)))
          * gOut ((N : ℝ) + 1) ω ∂dynMeasure) ∂hyperMeasure
        = (∫⁻ θ, (ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ))) ∂hyperMeasure)
          * ∫⁻ ω, gOut ((N : ℝ) + 1) ω ∂dynMeasure := by
      have hfl_m : Measurable fun θ : HyperSpace H R =>
          ENNReal.ofReal c1 + ENNReal.ofReal c2
            * ENNReal.ofReal (maxDevWanderLipSq dep (extractHyper θ)) :=
        measurable_const.add (measurable_const.mul hlip_m)
      simp_rw [lintegral_const_mul _ (hgOut_m _)]
      exact lintegral_mul_const _ hfl_m
    rw [hprod_eq]
    calc _ ≤ ENNReal.ofReal coeff
            * (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) :=
            mul_le_mul' hhyper_bd (hgOut_int N)
      _ = ENNReal.ofReal (tightSmoothRoughRate dep lookahead c knobs) * (N : ℝ≥0∞)
          + ENNReal.ofReal coeff * ENNReal.ofReal (11 * rOut + 1) := by
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hcoeff_nn, hrate_eq]
  have hconst_lr : longRun (fun _ : Time => ENNReal.ofReal (cConst + cJ)) ≤ 0 :=
    longRun_le_of_nat_bound monotone_const (C := ENNReal.ofReal (cConst + cJ))
      ENNReal.ofReal_ne_top fun _ => by simp
  calc longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          ((unifiedWorld dep p).roughnessCost (σ.plays (unifiedWorld dep p) lookahead)) T
          ∂unifiedMeasure)
      ≤ longRun (fun T => fCont T + ENNReal.ofReal cJ * fDisc T + ENNReal.ofReal (cConst + cJ)) := by
          unfold longRun
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
          exact ENNReal.div_le_div_right (hT_le T hT) _
    _ ≤ longRun (fun T => fCont T + ENNReal.ofReal cJ * fDisc T)
          + longRun (fun _ => ENNReal.ofReal (cConst + cJ)) := longRun_add_le _ _
    _ ≤ (longRun fCont + longRun (fun T => ENNReal.ofReal cJ * fDisc T)) + 0 :=
          add_le_add (longRun_add_le _ _) hconst_lr
    _ = longRun fCont + longRun (fun T => ENNReal.ofReal cJ * fDisc T) := add_zero _
    _ ≤ ENNReal.ofReal (tightSmoothRoughRate dep lookahead c knobs)
          + ENNReal.ofReal cJ * longRun fDisc :=
          add_le_add hfCont_lr (longRun_const_mul_le ENNReal.ofReal_ne_top fDisc)
    _ ≤ ENNReal.ofReal (tightSmoothRoughRate dep lookahead c knobs)
          + ENNReal.ofReal cJ * discRate := by gcongr

end UnifiedTightRoughness

/-! ## Section 4: Switched-Cox Renewal + No-Load Chebyshev Bridge -/

section SwitchedCoxRenewalChebyshev

/-- Elementary bound `(1 - √(1/2))² ≥ 1 / 12` used to simplify the Chernoff exponent in
`switchedCox_backlog_gt_renewal_noLoad_le`. -/
theorem one_sub_sqrt_half_sq_ge : (1 / 12 : ℝ) ≤ (1 - Real.sqrt (1 / 2)) ^ 2 := by
  have hsq : Real.sqrt (1 / 2 : ℝ) ≤ 71 / 100 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]

/-- **Combined Renewal + No-Load Chebyshev Cox Tail (`switchedCox_backlog_gt_renewal_noLoad_le`):**
combines `UnifiedRenewalCox.switchedCox_backlog_gt_renewal_le` (`cTilt = 2`, valid whenever global
load `≤ 1 / 4 < 1 / 2`) with `UnifiedFullPriorCoxTail.switchedCox_backlog_gt_dyadic_noLoad_le` on
the carryover event `{W / 2 < backlog (X ω) (t - W)}`. On any single-regime lookback window
`[t - W, t]`, yields exponential decay `2 * ρ * exp(-(1 - 2ρ) * h / mMax)` in `h`, exponential
Chernoff decay `exp(-(W / 2 + h) / (12 * mMax))` in `W`, plus a pure `O(Ivar / W)` carryover
tail with zero additive `E_load` floor! -/
theorem switchedCox_backlog_gt_renewal_noLoad_le {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw)
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {rate₁ rate₂ : ℤ → Time → ℝ} {mean₁ mean₂ M₁ M₂ : ℤ → ℝ}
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
    {t W r₁_cap r₂_cap h : ℝ} (hW : 0 < W) (hr₁ : 0 ≤ r₁_cap) (hr₂ : 0 ≤ r₂_cap)
    (hreg : regimeIdx sw lamSw (t - W) = regimeIdx sw lamSw t)
    (hm₁_pos : 0 < mean₁ (regimeIdx sw lamSw (t - W)))
    (hm₂_pos : 0 < mean₂ (regimeIdx sw lamSw (t - W)))
    (hrate₁ : ∀ u ∈ Set.Icc (t - W) t, rate₁ (regimeIdx sw lamSw (t - W)) u ≤ r₁_cap)
    (hrate₂ : ∀ u ∈ Set.Icc (t - W) t, rate₂ (regimeIdx sw lamSw (t - W)) u ≤ r₂_cap)
    (hρ_quarter : mean₁ (regimeIdx sw lamSw (t - W)) * r₁_cap
      + mean₂ (regimeIdx sw lamSw (t - W)) * r₂_cap ≤ 1 / 4)
    (hh : 0 ≤ h) :
    let m₀ := regimeIdx sw lamSw (t - W)
    let ρ := mean₁ m₀ * r₁_cap + mean₂ m₀ * r₂_cap
    let mMax := max (mean₁ m₀) (mean₂ m₀)
    let X : Ω → Time → ℝ := fun ω =>
      switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂
        (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let Ivar : ℝ → ℝ → ℝ := fun a b =>
      ∑ m ∈ Finset.Icc (regimeIdx sw lamSw a) (regimeIdx sw lamSw b),
        (2 * mean₁ m ^ 2 * (regimeCumIntensity sw lamSw rate₁ m b
            - regimeCumIntensity sw lamSw rate₁ m a)
          + 2 * mean₂ m ^ 2 * (regimeCumIntensity sw lamSw rate₂ m b
            - regimeCumIntensity sw lamSw rate₂ m a))
    μΩ {ω | h < backlog (X ω) t}
      ≤ ENNReal.ofReal (2 * ρ * Real.exp (-(1 - 2 * ρ) * h / mMax))
        + ENNReal.ofReal (Real.exp (-((W / 2 + h) / (12 * mMax))))
        + ENNReal.ofReal ((16 / 9) * Ivar (t - W - W / 2) (t - W) / (W / 2) ^ 2)
        + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - W - 2 ^ (k + 1) * (W / 2)) (t - W)
            / (((2 : ℝ) ^ k / 2 + 1) * (W / 2)) ^ 2) := by
  intro m₀ ρ mMax X Ivar
  have hmMax_pos : 0 < mMax := lt_max_of_lt_left hm₁_pos
  have hρ_nn : 0 ≤ ρ := add_nonneg (mul_nonneg hm₁_pos.le hr₁) (mul_nonneg hm₂_pos.le hr₂)
  have hren := switchedCox_backlog_gt_renewal_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂ hbdd₁ hbdd₂
    hm₁ hm₂ hind hlaw₁ hlaw₂ hW hr₁ hr₂ hreg hm₁_pos hm₂_pos hrate₁ hrate₂
    (cTilt := 2) (by norm_num) (by linarith) (by linarith) hh
  have hpast := switchedCox_backlog_gt_dyadic_noLoad_le hsw0 hswm hlam hcont₁ hcont₂ hnn₁ hnn₂
    hbdd₁ hbdd₂ hm₁ hm₂ hind hlaw₁ hlaw₂ hload4 (t := t - W) (x := W / 2) (by positivity)
  have hch_le : Real.exp (-((W / 2 + h) / mMax) * (1 - Real.sqrt (ρ * W / (W / 2 + h))) ^ 2)
      ≤ Real.exp (-((W / 2 + h) / (12 * mMax))) := by
    refine Real.exp_le_exp.mpr ?_
    have hq_le : ρ * W / (W / 2 + h) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsqrt_le : Real.sqrt (ρ * W / (W / 2 + h)) ≤ Real.sqrt (1 / 2) :=
      Real.sqrt_le_sqrt hq_le
    have h1_sub : 1 - Real.sqrt (1 / 2) ≤ 1 - Real.sqrt (ρ * W / (W / 2 + h)) := by linarith
    have h1_nn : 0 ≤ 1 - Real.sqrt (1 / 2) := by
      have : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    have hsq_ge : (1 / 12 : ℝ) ≤ (1 - Real.sqrt (ρ * W / (W / 2 + h))) ^ 2 :=
      one_sub_sqrt_half_sq_ge.trans (pow_le_pow_left₀ h1_nn h1_sub 2)
    have hpos_coef : 0 ≤ (W / 2 + h) / mMax := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsq_ge hpos_coef
    have heq : (W / 2 + h) / mMax * (1 / 12) = (W / 2 + h) / (12 * mMax) := by ring
    linarith
  have hc2 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [hc2] at hren
  calc μΩ {ω | h < backlog (X ω) t}
      ≤ ENNReal.ofReal (2 * ρ * Real.exp (-(1 - 2 * ρ) * h / mMax))
          + ENNReal.ofReal (Real.exp (-((W / 2 + h) / mMax)
              * (1 - Real.sqrt (ρ * W / (W / 2 + h))) ^ 2))
          + μΩ {ω | W / 2 < backlog (X ω) (t - W)} := hren
    _ ≤ ENNReal.ofReal (2 * ρ * Real.exp (-(1 - 2 * ρ) * h / mMax))
          + ENNReal.ofReal (Real.exp (-((W / 2 + h) / (12 * mMax))))
          + (ENNReal.ofReal ((16 / 9) * Ivar (t - W - W / 2) (t - W) / (W / 2) ^ 2)
              + ∑' k : ℕ, ENNReal.ofReal (Ivar (t - W - 2 ^ (k + 1) * (W / 2)) (t - W)
                  / (((2 : ℝ) ^ k / 2 + 1) * (W / 2)) ^ 2)) :=
            add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hch_le)) hpast
    _ = _ := by rw [← add_assoc]

end SwitchedCoxRenewalChebyshev

end Unisono.Solutions.Tight

