/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Regimes
public import Unisono.Solutions.Adaptive.FloorEval
public import Unisono.Solutions.StarLowerBound
public import Unisono.Solutions.StarEndToEndLower
public import Unisono.Solutions.Adaptive.SilenceBaseline

/-!
# Certified lower bounds on the cost in six deployments

Lower bounds on the expected cost per second of every solution in the six deployments of `Regimes`,
under `lowLatencyWeights` and `lipSyncWeights`, for solutions that play within a tenth of a percent
of real time (`u = 1 / 1000`). `CertifiedFloors r c t` says that the row `t : FloorRow` consists of
positive lower bounds on the floors of the deployment `r` under the weights `c`, and that the
conditions of the end-to-end bounds hold. The theorems `wiredLan_lowLatency_floors`, ... prove it
for the rows of this table:

```text
deployment        weights        cap    joint  bayes   star  combined  universal  star e2e   no ARQ
wiredLan          low latency    240    217.5  0.253  0.762     217.1      217.5     217.5    127.8
wiredLan          lip sync       680    667.6  0.253  0.762     653.4        663     652.8    127.8
wifi              low latency   1500   1368.7  140.6  285.7    1533.9     1555.3    1632.6  47592.6
wifi              lip sync     28000  23505.7  140.6  285.9   27439.3    27541.2   23650.2  47592.6
hybridWiredWifi   low latency   1500   1368.7   0.38  285.7    1409.3     1430.6    1632.6  47592.6
hybridWiredWifi   lip sync     28000  23505.7   0.38  285.9   27439.3    27541.2   23650.2  47592.6
mixedSpeakerWifi  low latency   2700      800  95.53  143.2    1390.4     1411.7     921.3  23860.2
mixedSpeakerWifi  lip sync     59000  12133.6  95.53  143.3   19972.7    20064.2   12126.7  23860.2
asymmetricLan     low latency    240    210.8   0.38  361.5       195        222     544.9    127.8
asymmetricLan     lip sync       790    597.6   0.38  361.8     568.7      715.2     806.3    127.8
clusteredWifi     low latency   3500     3258  140.6  285.7    3514.5     3535.9    3521.7  43941.4
clusteredWifi     lip sync     68000  52111.8  140.6  285.9   67192.5    67281.9   52244.9  43941.4
```

* **cap** is the level cap `C_lvl`: the level penalty counts up to `C_lvl` per second. It lies above
  the cost at the best buffer level, so that the cap does not bind there.
* **joint** bounds `jointLevelAndRxFloor` at the missed-sample weights of the end-to-end floor:
  buffered room costs latency or tracking, and too little of it costs stalls when a pause of the
  link or an outage exceeds it. The sum of a convex penalty and of exponentials in the room is
  bounded by tangents, exactly at the best room (`rf_tiltedRemoteLevelFloor_ge`).
* **bayes** bounds `bayesAsymRisk`, the synchronization cost of not knowing how a round trip splits
  between its directions, when the hosts use all links. The bound is a Van Trees inequality with
  the weights `(x (1 - x))^g` on the splits (`rf_regime_bayesAsymRisk_ge`): `g = 1` makes it exact
  for a single link, `g = 0` is the usual one.
* **star** bounds `interiorProb * starAsymRisk`, the same cost for solutions that exchange messages
  only with the sender.
* **combined** bounds `coupledCodedE2ECombinedFloor` and `coupledE2ECombinedFloor`, and
  **universal** bounds `universalCodedFloor` and `universalUncodedFloor`, for all solutions. They
  use the second coupled branch (asymmetry and level floor together) on `wiredLan`, `wifi`,
  `mixedSpeakerWifi` and `clusteredWifi` under low-latency weights, and the third (level floor at
  nearly the full missed-sample weight) otherwise. On `mixedSpeakerWifi` a dual variable couples
  the levels of the two speakers, since synchronization forces the wired speaker to wait for the
  other.
* **star e2e** bounds `starEndToEndLowerFloor` less its discretization error. It exceeds the
  universal floor on `wifi` (by 77), `hybridWiredWifi` (202) and `asymmetricLan` (322.9) under
  low-latency weights and on `asymmetricLan` (91.1) under lip-sync weights; elsewhere it is equal or
  smaller, and the universal floor is the better bound for star solutions too. These are
  differences of lower bounds, not of costs.
* **no ARQ** bounds `noArqOutageFloor`, for solutions that send audio only when a capture block is
  handed over. Silence costs at least `38398080` in every deployment (`silence_expectedCost_ge`).

The last section lifts the rows to the expected cost: of every compared solution, of every compared
star solution (and of `FixedDelay`, `Controller`, `Controller.combined` and `Core` without peers),
and of the solutions without retransmission.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes Unisono.Solutions.NoArq Unisono.Solutions.Baseline

/-! ## The layouts and the backlogs of their pauses and outages -/

section Layouts

private theorem rf_rtt_le (r : RegimeLayout) {rtt_hi : ℝ}
    (h00 : (1 / 10000 : ℝ) ≤ rtt_hi) (h01 : r.link01.roundTrip ≤ rtt_hi)
    (h02 : r.link02.roundTrip ≤ rtt_hi) (h : Fin 3) :
    (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt_hi := by
  fin_cases h
  · simpa [mkRegimeMember, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect,
      loopbackLink] using h00
  · simpa [mkRegimeMember, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect] using h01
  · simpa [mkRegimeMember, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect] using h02

private theorem rf_host_ne_sender (r : RegimeLayout) (s : Fin 2) :
    r.told.host s ≠ r.told.sender := by
  fin_cases s <;> simp [RegimeLayout.told, mkRegimeTold]

private theorem rf_host0_ne_host1 (r : RegimeLayout) : r.told.host 0 ≠ r.told.host 1 := by
  simp [RegimeLayout.told, mkRegimeTold]

/-- The exponential law of rate `μ > 0` gives `(x, ∞)` the mass `e^(-μ x)`, for `x ≥ 0`. -/
private theorem rf_expMeasure_Ioi {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) :
    expMeasure μ (Set.Ioi x) = ENNReal.ofReal (Real.exp (-μ * x)) := by
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have hic : expMeasure μ (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-(μ * x))) := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic x, exponentialPDF μ y = _
    rw [lintegral_exponentialPDF_eq_antiDeriv hμ x, ite_eq_left hx]
  have hle : Real.exp (-(μ * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hic, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 hle), sub_sub_cancel, neg_mul]

private theorem rf_hyperExp2_Ioi_eq {p μ₁ μ₂ t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (ht : 0 ≤ t) :
    hyperExp2Law p μ₁ μ₂ (Set.Ioi t)
      = ENNReal.ofReal (p * Real.exp (-(μ₁ * t)) + (1 - p) * Real.exp (-(μ₂ * t))) := by
  unfold hyperExp2Law
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    rf_expMeasure_Ioi hμ₁ ht, rf_expMeasure_Ioi hμ₂ ht, neg_mul]
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_add (mul_nonneg hp0 (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le)]

/-- Disjoint-slice event lower bound for a compound-Poisson paused path on
`[-((i + 1) * ds), -(i * ds)]`. -/

private theorem rf_slice_measure_ge {rate z ds : ℝ} (hrate : 0 ≤ rate) (hds : 0 < ds)
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF : F (Set.Iic 0) = 0)
    {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s) (hg_le : ∀ s ≥ 0, ENNReal.ofReal (g s) ≤ F (Set.Ioi (z + s)))
    (i : ℕ) :
    let a : ℝ := -((i + 1 : ℕ) : ℝ) * ds
    let b : ℝ := -(i : ℝ) * ds
    let E : Set GenerativeWorld.Cells :=
      {c | GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c b = 0
        ∧ z + ((i + 1 : ℕ) : ℝ) * ds
            < GenerativeWorld.pausedPath c b - GenerativeWorld.pausedPath c a}
    ENNReal.ofReal (rate * Real.exp (-rate * (((i + 1 : ℕ) : ℝ) * ds))
        * g (((i + 1 : ℕ) : ℝ) * ds) * ds)
      ≤ GenerativeWorld.cellsLaw (Real.toNNReal rate) F E := by
  intro a b E
  set r : ℝ≥0 := Real.toNNReal rate
  have hr_eq : (r : ℝ) = rate := Real.coe_toNNReal _ hrate
  set μ := GenerativeWorld.cellsLaw r F
  have hai_le_bi : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith
  have hbi_le_0 : b ≤ 0 := by dsimp only [b]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hmono_t : Monotone (![a, b, (0 : ℝ)] : Fin 3 → ℝ) := by
    intro p q hpq
    fin_cases p <;> fin_cases q
    · exact le_rfl
    · exact hai_le_bi
    · exact hai_le_bi.trans hbi_le_0
    · exact absurd hpq (by decide)
    · exact le_rfl
    · exact hbi_le_0
    · exact absurd hpq (by decide)
    · exact absurd hpq (by decide)
    · exact le_rfl
  have hind : IndepFun
      (fun c => GenerativeWorld.pausedPath c b - GenerativeWorld.pausedPath c a)
      (fun c => GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c b) μ := by
    simpa [μ] using (GenerativeWorld.hasIndepIncrements_pausedPath r F hF 2
      ![a, b, 0] hmono_t).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hpre : E = (fun c => GenerativeWorld.pausedPath c b - GenerativeWorld.pausedPath c a)
        ⁻¹' Set.Ioi (z + ((i + 1 : ℕ) : ℝ) * ds)
      ∩ (fun c => GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c b) ⁻¹' {0} := by
    ext c; simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; exact and_comm
  rw [hpre, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi (measurableSet_singleton 0)]
  have hlaw1 := GenerativeWorld.hasLaw_pausedPath_sub r F hF hai_le_bi
  have hlaw2 := GenerativeWorld.hasLaw_pausedPath_sub r F hF hbi_le_0
  rw [← Measure.map_apply_of_aemeasurable hlaw1.aemeasurable measurableSet_Ioi, hlaw1.map_eq,
    ← Measure.map_apply_of_aemeasurable hlaw2.aemeasurable (measurableSet_singleton 0),
    hlaw2.map_eq, pauseLaw_singleton_zero hF]
  have hba : b - a = ds := by dsimp only [a, b]; push_cast; ring
  have h0b : 0 - b = (i : ℝ) * ds := by dsimp only [b]; ring
  rw [hba, h0b, hr_eq]
  set cnt1 : ℝ≥0 := Real.toNNReal (rate * ds)
  have hcnt1 : (cnt1 : ℝ) = rate * ds := Real.coe_toNNReal _ (mul_nonneg hrate hds.le)
  have hcnt2 : (Real.toNNReal (rate * ((i : ℝ) * ds)) : ℝ) = rate * ((i : ℝ) * ds) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hcnt2]
  have hterm1 : ENNReal.ofReal (Real.exp (-(rate * ds)) * (rate * ds))
        * F (Set.Ioi (z + ((i + 1 : ℕ) : ℝ) * ds))
      ≤ GenerativeWorld.pauseLaw cnt1 F (Set.Ioi (z + ((i + 1 : ℕ) : ℝ) * ds)) := by
    have hle := Measure.le_sum
      (fun n : ℕ => poissonMeasure cnt1 {n} • GenerativeWorld.sumLaw F n) 1
      (Set.Ioi (z + ((i + 1 : ℕ) : ℝ) * ds))
    refine le_trans ?_ hle
    simp only [smul_apply, smul_eq_mul, GenerativeWorld.sumLaw, Measure.dirac_zero_conv,
      poissonMeasure_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one, hcnt1]
    exact le_rfl
  have hg_i : ENNReal.ofReal (g (((i + 1 : ℕ) : ℝ) * ds))
      ≤ F (Set.Ioi (z + ((i + 1 : ℕ) : ℝ) * ds)) := hg_le _ (by positivity)
  calc ENNReal.ofReal (rate * Real.exp (-rate * (((i + 1 : ℕ) : ℝ) * ds))
          * g (((i + 1 : ℕ) : ℝ) * ds) * ds)
      = ENNReal.ofReal (Real.exp (-(rate * ds)) * (rate * ds))
          * ENNReal.ofReal (g (((i + 1 : ℕ) : ℝ) * ds))
          * ENNReal.ofReal (Real.exp (-(rate * ((i : ℝ) * ds)))) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (mul_nonneg hrate hds.le)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg hrate hds.le)) (hg_nn _))]
        congr 1
        have hexp : Real.exp (-(rate * ds)) * Real.exp (-(rate * ((i : ℝ) * ds)))
            = Real.exp (-rate * (((i + 1 : ℕ) : ℝ) * ds)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
    _ ≤ _ := mul_le_mul_left ((mul_le_mul_right hg_i _).trans hterm1) _

private theorem rf_riemann_tail_le {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hφ_cont : Continuous φ)
    (hφ_anti : Antitone φ) (hφT0 : 0 ≤ φ T) {N : ℕ} (hN : 0 < N) :
    let ds := T / (N : ℝ)
    (∫ s in (0 : ℝ)..T, φ s) - φ 0 * ds
      ≤ ∑ i ∈ Finset.range N, φ (((i + 1 : ℕ) : ℝ) * ds) * ds := by
  intro ds
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hds : 0 < ds := div_pos hT hNR
  have hNds : (N : ℝ) * ds = T := mul_div_cancel₀ T hNR.ne'
  have hleft : ∫ s in (0 : ℝ)..T, φ s ≤ ∑ i ∈ Finset.range N, φ ((i : ℝ) * ds) * ds := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun i : ℕ => (i : ℝ) * ds) (n := N) (fun i _ => hφ_cont.intervalIntegrable _ _)
    rw [Nat.cast_zero, zero_mul, hNds] at hsplit
    rw [← hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle_i : (i : ℝ) * ds ≤ ((i + 1 : ℕ) : ℝ) * ds := by push_cast; nlinarith
    have hbd : ∫ s in ((i : ℝ) * ds)..(((i + 1 : ℕ) : ℝ) * ds), φ s
        ≤ ∫ _ in ((i : ℝ) * ds)..(((i + 1 : ℕ) : ℝ) * ds), φ ((i : ℝ) * ds) :=
      intervalIntegral.integral_mono_on hle_i (hφ_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun s hs => hφ_anti hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((i + 1 : ℕ) : ℝ) * ds - (i : ℝ) * ds = ds by push_cast; ring] at hbd
    linarith
  have htele : (∑ i ∈ Finset.range N, φ ((i : ℝ) * ds))
        - (∑ i ∈ Finset.range N, φ (((i + 1 : ℕ) : ℝ) * ds)) = φ 0 - φ T := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i => φ ((i : ℝ) * ds)) N,
      Nat.cast_zero, zero_mul, hNds]
  have hdiff : (∑ i ∈ Finset.range N, φ ((i : ℝ) * ds) * ds)
        - (∑ i ∈ Finset.range N, φ (((i + 1 : ℕ) : ℝ) * ds) * ds) ≤ φ 0 * ds := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, htele]; nlinarith
  linarith

/-- Disjoint-interval finite-horizon integral lower bound for the stationary backlog tail
`P(z < backlogM (pausedPath c) 0)` of a compound-Poisson process with antitone tail `g`. -/
private theorem rf_integral_le_backlogTail_Ioi {rate z T : ℝ} (hrate : 0 ≤ rate) (hz : 0 ≤ z)
    (hT : 0 < T) {F : Measure ℝ} [IsProbabilityMeasure F] (hF : F (Set.Iic 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) F) (hload : rate * ∫ x, x ∂F < 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_anti : Antitone g) (hg_nn : ∀ s, 0 ≤ g s)
    (hg_le : ∀ s ≥ 0, ENNReal.ofReal (g s) ≤ F (Set.Ioi (z + s))) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..T, rate * Real.exp (-rate * s) * g s)
      ≤ GenerativeWorld.cellsLaw (Real.toNNReal rate) F
          {c | z < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} := by
  set r : ℝ≥0 := Real.toNNReal rate
  have hr_eq : (r : ℝ) = rate := Real.coe_toNNReal _ hrate
  set μ := GenerativeWorld.cellsLaw r F
  have htame_ae := GenerativeWorld.ae_tame_pausedPath r F hF hmean (by rwa [hr_eq])
  let φ : ℝ → ℝ := fun s => rate * Real.exp (-rate * s) * g s
  have hφ_cont : Continuous φ :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      hg_cont
  have hφ_anti : Antitone φ := fun a b hab =>
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hrate)
      (hg_anti hab) (hg_nn b) (mul_nonneg hrate (Real.exp_pos _).le)
  have hstep : ∀ N : ℕ, 0 < N →
      ENNReal.ofReal ((∫ s in (0 : ℝ)..T, φ s) - φ 0 * (T / (N : ℝ)))
        ≤ μ {c | z < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} := fun N hN => by
    set ds : ℝ := T / (N : ℝ)
    have hds : 0 < ds := div_pos hT (Nat.cast_pos.mpr hN)
    let a : ℕ → ℝ := fun i => -((i + 1 : ℕ) : ℝ) * ds
    let b : ℕ → ℝ := fun i => -(i : ℝ) * ds
    let E : ℕ → Set GenerativeWorld.Cells := fun i =>
      {c | GenerativeWorld.pausedPath c 0 - GenerativeWorld.pausedPath c (b i) = 0
        ∧ z + ((i + 1 : ℕ) : ℝ) * ds
            < GenerativeWorld.pausedPath c (b i) - GenerativeWorld.pausedPath c (a i)}
    have hEm : ∀ i, MeasurableSet (E i) := fun i =>
      ((measurableSet_singleton 0).preimage ((GenerativeWorld.measurable_pausedPath 0).sub
          (GenerativeWorld.measurable_pausedPath (b i)))).inter
      (measurableSet_Ioi.preimage ((GenerativeWorld.measurable_pausedPath (b i)).sub
          (GenerativeWorld.measurable_pausedPath (a i))))
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) E := by
      intro i hi j hj hij
      wlog hlt : i < j generalizing i j
      · exact Disjoint.symm (this hj hi hij.symm (by omega))
      refine Set.disjoint_left.mpr fun c hci hcj => ?_
      have hij1 : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      have hbj_le_ai : b j ≤ a i := by dsimp only [a, b]; nlinarith
      have hbi_le_0 : b i ≤ 0 := by dsimp only [b]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
      have h1 := GenerativeWorld.pausedPath_monotone c hbj_le_ai
      have h2 := GenerativeWorld.pausedPath_monotone c hbi_le_0
      have hpos : (0 : ℝ) < z + ((i + 1 : ℕ) : ℝ) * ds := by positivity
      linarith [hci.2, hcj.1]
    have hsub_ae : (⋃ i ∈ Finset.range N, E i)
        ≤ᵐ[μ] {c | z < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} := by
      filter_upwards [htame_ae] with c hc hmem
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨i, -, hci⟩ := hmem
      rw [GenerativeWorld.backlogM_eq (GenerativeWorld.pausedPath_monotone c)
        (GenerativeWorld.pausedPath_rightContinuous c)
        (GenerativeWorld.isBacklog_backlog hc (GenerativeWorld.pausedPath_monotone c) 0)]
      have hai_le : a i ≤ 0 := by dsimp only [a]; nlinarith [Nat.cast_nonneg (α := ℝ) (i + 1)]
      have hge := (GenerativeWorld.isBacklog_backlog hc (GenerativeWorld.pausedPath_monotone c) 0).1
        ⟨a i, hai_le, rfl⟩
      have hdiff : 0 - a i = ((i + 1 : ℕ) : ℝ) * ds := by dsimp only [a]; ring
      linarith [hci.1, hci.2]
    have hφT0 : 0 ≤ φ T := mul_nonneg (mul_nonneg hrate (Real.exp_pos _).le) (hg_nn T)
    calc ENNReal.ofReal ((∫ s in (0 : ℝ)..T, φ s) - φ 0 * ds)
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, φ (((i + 1 : ℕ) : ℝ) * ds) * ds) :=
          ENNReal.ofReal_le_ofReal (rf_riemann_tail_le hT hφ_cont hφ_anti hφT0 hN)
      _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (φ (((i + 1 : ℕ) : ℝ) * ds) * ds) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (mul_nonneg hrate (Real.exp_pos _).le) (hg_nn _)) hds.le
      _ ≤ ∑ i ∈ Finset.range N, μ (E i) :=
          Finset.sum_le_sum fun i _ => rf_slice_measure_ge hrate hds hF hg_nn hg_le i
      _ = μ (⋃ i ∈ Finset.range N, E i) :=
          (measure_biUnion_finset hdisj fun i _ => hEm i).symm
      _ ≤ μ {c | z < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} :=
          measure_mono_ae hsub_ae
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal ((∫ s in (0 : ℝ)..T, φ s) - φ 0 * (T / (N : ℝ))))
      atTop (𝓝 (ENNReal.ofReal (∫ s in (0 : ℝ)..T, φ s))) := by
    have h1 : Tendsto (fun N : ℕ => (∫ s in (0 : ℝ)..T, φ s) - φ 0 * (T / (N : ℝ)))
        atTop (𝓝 ((∫ s in (0 : ℝ)..T, φ s) - φ 0 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_div_atTop_nhds_zero_nat T))
    rw [mul_zero, sub_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun N hN => hstep N hN⟩)

/-- Exact closed-form integral-tail lower bound for a two-phase hyper-exponential compound-Poisson
backlog tail: `p*(rate/(rate+μ₁))*exp(-μ₁*z) + (1-p)*(rate/(rate+μ₂))*exp(-μ₂*z)`. -/
private theorem rf_hyperExp2_backlogTail_Ioi_ge {rate p μ₁ μ₂ z : ℝ} (hrate : 0 ≤ rate)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hz : 0 ≤ z)
    (hload : rate * (p / μ₁ + (1 - p) / μ₂) < 1) :
    ENNReal.ofReal (p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z))
        + (1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z)))
      ≤ GenerativeWorld.cellsLaw (Real.toNNReal rate) (hyperExp2Law p μ₁ μ₂)
          {c | z < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} := by
  have _ : IsProbabilityMeasure (hyperExp2Law p μ₁ μ₂) := hyperExp2Law_prob hp0 hp1 hμ₁ hμ₂
  have hF : hyperExp2Law p μ₁ μ₂ (Set.Iic 0) = 0 := hyperExp2Law_pos hμ₁ hμ₂
  have hmean : Integrable (fun x : ℝ => x) (hyperExp2Law p μ₁ μ₂) := hyperExp2Law_integrable hμ₁ hμ₂
  have hload' : rate * ∫ x, x ∂(hyperExp2Law p μ₁ μ₂) < 1 := by
    rw [hyperExp2Law_mean hp0 hp1 hμ₁ hμ₂]; exact hload
  let g : ℝ → ℝ := fun s => p * Real.exp (-(μ₁ * (z + s))) + (1 - p) * Real.exp (-(μ₂ * (z + s)))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_anti : Antitone g := fun a b hab => add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hp0)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sub_nonneg.mpr hp1))
  have hg_nn : ∀ s, 0 ≤ g s := fun s => add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
    (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le)
  have hg_le : ∀ s ≥ 0, ENNReal.ofReal (g s) ≤ hyperExp2Law p μ₁ μ₂ (Set.Ioi (z + s)) :=
    fun s hs => by rw [rf_hyperExp2_Ioi_eq hp0 hp1 hμ₁ hμ₂ (add_nonneg hz hs)]
  have hrm1 : 0 < rate + μ₁ := by linarith
  have hrm2 : 0 < rate + μ₂ := by linarith
  have hint_eq : ∀ T : ℝ, 0 < T →
      ∫ s in (0 : ℝ)..T, rate * Real.exp (-rate * s) * g s
        = p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z)) * (1 - Real.exp (-((rate + μ₁) * T)))
          + (1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z))
            * (1 - Real.exp (-((rate + μ₂) * T))) := fun T _ => by
    let G : ℝ → ℝ := fun s =>
      -(p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z)) * Real.exp (-((rate + μ₁) * s))
        + (1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z)) * Real.exp (-((rate + μ₂) * s)))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt G (rate * Real.exp (-rate * s) * g s) s := fun s _ => by
      have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-((rate + μ₁) * t)))
          (Real.exp (-((rate + μ₁) * s)) * -(rate + μ₁)) s := by
        simpa using ((hasDerivAt_id s).const_mul (rate + μ₁)).neg.exp
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-((rate + μ₂) * t)))
          (Real.exp (-((rate + μ₂) * s)) * -(rate + μ₂)) s := by
        simpa using ((hasDerivAt_id s).const_mul (rate + μ₂)).neg.exp
      have hG := ((hd1.const_mul (p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z)))).add
        (hd2.const_mul ((1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z))))).neg
      convert hG using 1
      dsimp only [g]
      have he1 : Real.exp (-rate * s) * Real.exp (-(μ₁ * (z + s)))
          = Real.exp (-(μ₁ * z)) * Real.exp (-((rate + μ₁) * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-rate * s) * Real.exp (-(μ₂ * (z + s)))
          = Real.exp (-(μ₂ * z)) * Real.exp (-((rate + μ₂) * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc rate * Real.exp (-rate * s)
              * (p * Real.exp (-(μ₁ * (z + s))) + (1 - p) * Real.exp (-(μ₂ * (z + s))))
          = p * rate * (Real.exp (-rate * s) * Real.exp (-(μ₁ * (z + s))))
            + (1 - p) * rate * (Real.exp (-rate * s) * Real.exp (-(μ₂ * (z + s)))) := by ring
        _ = p * rate * (Real.exp (-(μ₁ * z)) * Real.exp (-((rate + μ₁) * s)))
            + (1 - p) * rate * (Real.exp (-(μ₂ * z)) * Real.exp (-((rate + μ₂) * s))) := by
            rw [he1, he2]
        _ = _ := by field_simp [hrm1.ne', hrm2.ne']; ring
    have hcont : Continuous fun s => rate * Real.exp (-rate * s) * g s := by
      dsimp only [g]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
    simp only [G, mul_zero, neg_zero, Real.exp_zero, mul_one]; ring
  have hT_le : ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z))
            * (1 - Real.exp (-((rate + μ₁) * (n : ℝ))))
          + (1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z))
            * (1 - Real.exp (-((rate + μ₂) * (n : ℝ)))))
        ≤ GenerativeWorld.cellsLaw (Real.toNNReal rate) (hyperExp2Law p μ₁ μ₂)
            {c | z < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c) 0} := fun n hn => by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [← hint_eq (n : ℝ) hnR]
    exact rf_integral_le_backlogTail_Ioi hrate hz hnR hF hmean hload' hg_cont hg_anti hg_nn hg_le
  have hexp_lim : ∀ a : ℝ, 0 < a →
      Tendsto (fun n : ℕ => 1 - Real.exp (-(a * (n : ℝ)))) atTop (𝓝 1) := fun a ha => by
    have h1 : Tendsto (fun n : ℕ => -(a * (n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h1)
  have hlim_real : Tendsto (fun n : ℕ =>
      p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z)) * (1 - Real.exp (-((rate + μ₁) * (n : ℝ))))
        + (1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z))
          * (1 - Real.exp (-((rate + μ₂) * (n : ℝ)))))
      atTop (𝓝 (p * (rate / (rate + μ₁)) * Real.exp (-(μ₁ * z))
        + (1 - p) * (rate / (rate + μ₂)) * Real.exp (-(μ₂ * z)))) := by
    simpa using ((tendsto_const_nhds.mul (hexp_lim _ hrm1)).add
      (tendsto_const_nhds.mul (hexp_lim _ hrm2)))
  exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim_real)
    (eventually_atTop.mpr ⟨1, fun n hn => hT_le n hn⟩)

private theorem rf_outageBusyProb_ge (r : RegimeLayout) (s : Fin 2) :
    let lk := r.link 0 (r.told.host s)
    let lam := lk.outageRate
    let d := lk.outage
    ENNReal.ofReal (d.weight * (lam / (lam + d.rate₁)) + (1 - d.weight) * (lam / (lam + d.rate₂)))
      ≤ outageBusyProb r.told (mkRegimeMember r) 0 (r.told.host s) := by
  dsimp only
  set lk := r.link 0 (r.told.host s)
  have h := rf_hyperExp2_backlogTail_Ioi_ge lk.outageRate_nonneg lk.outage.weight_nonneg
    lk.outage.weight_le_one lk.outage.rate₁_pos lk.outage.rate₂_pos le_rfl lk.outageLoad_lt_one
  simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one, outageBusyProb, mkRegimeMember,
    DurationLaw.law] using h

private theorem rf_rxXrunFloor_ge_of_rtSpeakers (r : RegimeLayout) (c : Weights)
    (h1 : (r.host 1).pauseRate = 1 / 300) (h1d : (r.host 1).pause = .exponential 400 (by norm_num))
    (h2 : (r.host 2).pauseRate = 1 / 300) (h2d : (r.host 2).pause = .exponential 400 (by norm_num))
    (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor r.told (mkRegimeMember r) c := by
  let thr : Fin 2 → ℝ := fun s =>
    (1 - r.told.clockTolerance)⁻¹
      * (r.told.speakerLead s + (r.told.devBlockSize (some (r.told.device s)) : ℝ) / r.told.rate)
  refine le_rxXrunFloor_of_bounds (by norm_num) c (by norm_num [RegimeLayout.told, mkRegimeTold])
    (fun s => ((1 / 300 : ℝ) / (1 / 300 + 400)) * expNegPadeFloor 100 (400 * thr s))
    (fun s => mul_nonneg (by norm_num) (expNegPadeFloor_nonneg 100 _))
    (fun s => ?_) ?_
  · refine le_trans ?_ (hostBacklogTail_le_rxSampleMissProb r.told (mkRegimeMember r) s (thr s))
    have hthr0 : 0 ≤ thr s := by
      fin_cases s <;> norm_num [thr, RegimeLayout.told, mkRegimeTold]
    have hsub : {c' | thr s < GenerativeWorld.backlogM (GenerativeWorld.pausedPath c') 0}
        ⊆ {c' | thr s ≤ GenerativeWorld.backlogM (GenerativeWorld.pausedPath c') 0} :=
      fun _ hc => le_of_lt (by simpa only [Set.mem_ofPred_eq] using hc)
    have htail : ENNReal.ofReal (((1 / 300 : ℝ) / (1 / 300 + 400)) * Real.exp (-(400 * thr s)))
        ≤ hostBacklogTail r.told (mkRegimeMember r) (r.told.host s) (thr s) := by
      have hpr : (mkRegimeMember r).hostPauseRate (r.told.host s) = 1 / 300 := by
        fin_cases s <;> simp [mkRegimeMember, RegimeLayout.told, mkRegimeTold, h1, h2]
      have hpl : (mkRegimeMember r).hostPauseLength (r.told.host s) = hyperExp2Law 1 400 400 := by
        fin_cases s <;> simp [mkRegimeMember, RegimeLayout.told, mkRegimeTold, DurationLaw.law,
          DurationLaw.exponential, h1d, h2d]
      unfold hostBacklogTail
      rw [hpr, hpl]
      have h0 := rf_hyperExp2_backlogTail_Ioi_ge (rate := (1 / 300 : ℝ)) (p := 1)
        (μ₁ := 400) (μ₂ := 400) (z := thr s) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hthr0 (by norm_num)
      refine (le_trans ?_ h0).trans (measure_mono hsub)
      apply le_of_eq; congr 1; ring
    refine le_trans ?_ htail
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (expNegPadeFloor_le_exp_neg 100 _) (by norm_num))
  · rw [Fin.sum_univ_two, hcm]
    norm_num [thr, RegimeLayout.told, mkRegimeTold, expNegPadeFloor]

private theorem rf_noArq_ge (r : RegimeLayout) (c : Weights) {L : ℝ}
    (hcm : (c.missed : ℝ) = 800)
    (hL : L ≤ 800 * ((1 - (1 / 1000 : ℝ)) * 48000 * (1 - 1 / 20000) / 6) * ((2 : ℝ)⁻¹
      * (((r.link01.outage.weight
            * (r.link01.outageRate / (r.link01.outageRate + r.link01.outage.rate₁))
          + (1 - r.link01.outage.weight)
            * (r.link01.outageRate / (r.link01.outageRate + r.link01.outage.rate₂))))
        + ((r.link02.outage.weight
            * (r.link02.outageRate / (r.link02.outageRate + r.link02.outage.rate₁))
          + (1 - r.link02.outage.weight)
            * (r.link02.outageRate / (r.link02.outageRate + r.link02.outage.rate₂))))))) :
    ENNReal.ofReal L ≤ noArqOutageFloor r.told (mkRegimeMember r) c (1 / 1000) := by
  let p0 := r.link01.outage.weight
      * (r.link01.outageRate / (r.link01.outageRate + r.link01.outage.rate₁))
    + (1 - r.link01.outage.weight)
      * (r.link01.outageRate / (r.link01.outageRate + r.link01.outage.rate₂))
  let p1 := r.link02.outage.weight
      * (r.link02.outageRate / (r.link02.outageRate + r.link02.outage.rate₁))
    + (1 - r.link02.outage.weight)
      * (r.link02.outageRate / (r.link02.outageRate + r.link02.outage.rate₂))
  have hp0_nn : 0 ≤ p0 := by
    have := r.link01.outageRate_nonneg; have := r.link01.outage.weight_nonneg
    have := sub_nonneg.mpr r.link01.outage.weight_le_one
    have := r.link01.outage.rate₁_pos; have := r.link01.outage.rate₂_pos
    positivity
  have hp1_nn : 0 ≤ p1 := by
    have := r.link02.outageRate_nonneg; have := r.link02.outage.weight_nonneg
    have := sub_nonneg.mpr r.link02.outage.weight_le_one
    have := r.link02.outage.rate₁_pos; have := r.link02.outage.rate₂_pos
    positivity
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  have hfac0 : 0 ≤ (1 - (1 / 1000 : ℝ)) * 48000 * (1 - 1 / 20000) / 6 := by norm_num
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hfac0),
    ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal (800 : ℝ) = (c.missed : ℝ≥0∞) by rw [← hcm, ENNReal.ofReal_coe_nnreal],
    ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add hp0_nn hp1_nn]
  unfold noArqOutageFloor
  rw [Fin.sum_univ_two, ite_eq_right (rf_host_ne_sender r 0), ite_eq_right (rf_host_ne_sender r 1)]
  refine mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    (mul_le_mul_right (add_le_add ?_ ?_) _)
  · change (1 - 1 / 1000) * 48000 * (1 - 1 / 20000) / 6
      ≤ (1 - 1 / 1000) * 48000 * Real.exp (-(1 / 20000)) / 6
    have hexp : 1 - (1 / 20000 : ℝ) ≤ Real.exp (-(1 / 20000)) := by
      linarith [Real.add_one_le_exp (-(1 / 20000 : ℝ))]
    linarith
  · simpa [p0, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect] using
      rf_outageBusyProb_ge r 0
  · simpa [p1, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect] using
      rf_outageBusyProb_ge r 1

end Layouts

/-! ## The cost of stalls as a function of the buffered room -/

variable {H : Type} {R : ℕ}

section StallCurves

/-- Integrals against an exponential law, as integrals over `(0, ∞)`. -/
private theorem rf_lintegral_expMeasure (ν : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, g t ∂(expMeasure ν)
      = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (ν * Real.exp (-ν * t)) * g t ∂volume := by
  have hm : Measurable (exponentialPDF ν) := (measurable_exponentialPDFReal ν).ennreal_ofReal
  change ∫⁻ t, g t ∂(volume.withDensity (exponentialPDF ν)) = _
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 0)))] with t ht
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Set.indicator_of_notMem (by simpa using h.le), Pi.mul_apply, exponentialPDF_of_neg h,
      zero_mul]
  · exact absurd h ht
  · rw [Set.indicator_of_mem (by simpa using h), Pi.mul_apply, exponentialPDF_of_nonneg h.le,
      neg_mul]

/-- The least of an exponential length and an independent exponential time is exponential: a
truncation of rate `lam` adds `lam` to the rate of the length. -/
private theorem rf_lintegral_expTruncate {lam μ : ℝ} (hlam : 0 ≤ lam) (hμ : 0 < μ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ L, expTruncate lam g L ∂(expMeasure μ) = ∫⁻ t, g t ∂(expMeasure (μ + lam)) := by
  have _ := isProbabilityMeasure_expMeasure hμ
  let q : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (lam * Real.exp (-lam * t)) * g t
  have hq : Measurable q := by fun_prop
  let F : ℝ → ℝ → ℝ≥0∞ := fun L t =>
    Set.indicator {p : ℝ × ℝ | p.2 < p.1}
      (fun p => ENNReal.ofReal (μ * Real.exp (-μ * p.1)) * q p.2) (L, t)
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (μ * Real.exp (-μ * p.1))).mul
      (hq.comp measurable_snd)
  have hin : ∀ L ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (μ * Real.exp (-μ * L)) * expTruncate lam g L
      = ENNReal.ofReal (μ * Real.exp (-(μ + lam) * L)) * g L
        + ∫⁻ t in Set.Ioi 0, F L t ∂volume := fun L hL => by
    have hL0 : 0 < L := hL
    have hF : ∫⁻ t in Set.Ioi 0, F L t ∂volume
        = ENNReal.ofReal (μ * Real.exp (-μ * L)) * ∫⁻ t in Set.Ioo 0 L, q t ∂volume := by
      rw [← lintegral_const_mul _ hq, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases h0 : 0 < t
      · by_cases h1 : t < L
        · rw [Set.indicator_of_mem (by exact h0), Set.indicator_of_mem (show t ∈ Set.Ioo 0 L from
            ⟨h0, h1⟩)]
          exact Set.indicator_of_mem (s := {p : ℝ × ℝ | p.2 < p.1}) (by exact h1) _
        · rw [Set.indicator_of_mem (by exact h0), Set.indicator_of_notMem
            (fun h : t ∈ Set.Ioo 0 L => h1 h.2)]
          exact Set.indicator_of_notMem (s := {p : ℝ × ℝ | p.2 < p.1}) (by exact h1) _
      · rw [Set.indicator_of_notMem (by exact h0), Set.indicator_of_notMem
          (fun h : t ∈ Set.Ioo 0 L => h0 h.1)]
    unfold expTruncate
    rw [ite_eq_right (not_le.2 hL0), mul_add, hF, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg hμ.le (Real.exp_pos _).le), mul_assoc μ, ← Real.exp_add,
      show -μ * L + -lam * L = -(μ + lam) * L by ring]
  have hout : ∀ t ∈ Set.Ioi (0 : ℝ), ∫⁻ L in Set.Ioi 0, F L t ∂volume
      = ENNReal.ofReal (lam * Real.exp (-(μ + lam) * t)) * g t := fun t ht => by
    have ht0 : 0 < t := ht
    have hF : ∀ L ∈ Set.Ioi (0 : ℝ), F L t
        = (ENNReal.ofReal (μ * Real.exp (-μ * L)) * (Set.Ioi t).indicator (fun _ => 1) L) * q t :=
      fun L _ => by
        by_cases h1 : t < L
        · rw [Set.indicator_of_mem (by exact h1), mul_one]
          exact Set.indicator_of_mem (s := {p : ℝ × ℝ | p.2 < p.1}) (by exact h1) _
        · rw [Set.indicator_of_notMem (by exact h1), mul_zero, zero_mul]
          exact Set.indicator_of_notMem (s := {p : ℝ × ℝ | p.2 < p.1}) (by exact h1) _
    rw [setLIntegral_congr_fun measurableSet_Ioi hF, lintegral_mul_const _ (by
        exact (by fun_prop : Measurable fun L : ℝ => ENNReal.ofReal (μ * Real.exp (-μ * L))).mul
          (measurable_one.indicator measurableSet_Ioi)),
      ← rf_lintegral_expMeasure μ ((Set.Ioi t).indicator fun _ => 1),
      lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul,
      rf_expMeasure_Ioi hμ ht0.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [show -(μ + lam) * t = -μ * t + -lam * t by ring, Real.exp_add]
    ring
  rw [rf_lintegral_expMeasure, rf_lintegral_expMeasure,
    setLIntegral_congr_fun measurableSet_Ioi hin, lintegral_add_left (by fun_prop),
    lintegral_lintegral_swap hFm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi hout, ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hμ.le (Real.exp_pos _).le)
    (mul_nonneg hlam (Real.exp_pos _).le), ← add_mul]

/-- The mean excess of an exponential length over `x ≥ 0`. -/
private theorem rf_lintegral_excess {ν x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    ∫⁻ t, ENNReal.ofReal (max (t - x) 0) ∂(expMeasure ν)
      = ENNReal.ofReal (Real.exp (-ν * x) / ν) := by
  have _ := isProbabilityMeasure_expMeasure hν
  rw [lintegral_eq_lintegral_meas_lt (f := fun t : ℝ => max (t - x) 0) _
    (Eventually.of_forall fun t => le_max_right _ _) (by fun_prop)]
  have hset : ∀ τ ∈ Set.Ioi (0 : ℝ), expMeasure ν {t | τ < max (t - x) 0}
      = ENNReal.ofReal (Real.exp (-ν * x) / ν) * (ENNReal.ofReal (ν * Real.exp (-ν * τ)) * 1) :=
    fun τ hτ => by
      have hτ0 : 0 < τ := hτ
      have hs : {t : ℝ | τ < max (t - x) 0} = Set.Ioi (x + τ) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
        constructor
        · rintro (h | h) <;> linarith
        · intro h; left; linarith
      rw [hs, rf_expMeasure_Ioi hν (by linarith), mul_one,
        ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hν.le)]
      congr 1
      rw [show -ν * (x + τ) = -ν * x + -ν * τ by ring, Real.exp_add]
      field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_const_mul _ (by fun_prop),
    ← rf_lintegral_expMeasure ν fun _ => 1]
  simp

/-- The cost of one stall event of length `t` in the room `B`: `wD` once the event exceeds the
room, and the weighted missed samples beyond it. -/
private theorem rf_eventStall_eq (m : Told H R) {wM wD u B : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hu : u < 1) (t : ℝ) :
    eventStall m wM wD u B 0 t
      = (Set.Ioi ((m.rate * (Real.exp m.clockTolerance * B)
            + (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)))
          / (m.rate * ((1 - u) * Real.exp (-m.clockTolerance))))).indicator
          (fun _ => ENNReal.ofReal wD) t
        + ENNReal.ofReal (min wM (wD / (1 - u)) * (m.rate * ((1 - u)
            * Real.exp (-m.clockTolerance))))
          * ENNReal.ofReal (max (t - (m.rate * (Real.exp m.clockTolerance * B)
            + (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) + 2 * (1 - u))
            / (m.rate * ((1 - u) * Real.exp (-m.clockTolerance)))) 0) := by
  have hs : 0 < 1 - u := sub_pos.2 hu
  set a := m.rate * ((1 - u) * Real.exp (-m.clockTolerance))
  set b := m.rate * (Real.exp m.clockTolerance * B)
    + (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance))
  have ha : 0 < a := mul_pos m.rate_pos (mul_pos hs (Real.exp_pos _))
  have hslope : 0 ≤ min wM (wD / (1 - u)) := le_min hwM (div_nonneg hwD hs.le)
  have hex : eventExcess m u B 0 t = a * t - b := by
    simp only [eventExcess, a, b]
    ring
  have hmax : min wM (wD / (1 - u)) * a * max (t - (b + 2 * (1 - u)) / a) 0
      = min wM (wD / (1 - u)) * max (a * t - b - 2 * (1 - u)) 0 := by
    rw [mul_assoc, mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, mul_div_cancel₀ _ ha.ne',
      sub_add_eq_sub_sub]
  have hmm : 0 ≤ min wM (wD / (1 - u)) * max (a * t - b - 2 * (1 - u)) 0 :=
    mul_nonneg hslope (le_max_right _ _)
  rw [eventStall, hex, stallSampleCost, ← ENNReal.ofReal_mul (mul_nonneg hslope ha.le), hmax]
  dsimp only
  by_cases ht : b / a < t
  · have hpos : 0 < a * t - b := by
      rw [div_lt_iff₀ ha] at ht
      linarith
    rw [Set.indicator_of_mem (by exact ht), ite_eq_left hpos, ENNReal.ofReal_add hwD hmm]
  · have hneg : a * t - b ≤ 0 := by
      rw [not_lt, le_div_iff₀ ha] at ht
      linarith
    rw [Set.indicator_of_notMem (by exact ht), ite_eq_right (not_lt.2 hneg),
      max_eq_right (by linarith), mul_zero, zero_add]

/-- The expected cost of one stall event whose length is exponential. -/
private theorem rf_lintegral_eventStall (m : Told H R) {wM wD u B ν : ℝ} (hwM : 0 ≤ wM)
    (hwD : 0 ≤ wD) (hu : u < 1) (hB : 0 ≤ B) (hν : 0 < ν) :
    ∫⁻ t, eventStall m wM wD u B 0 t ∂(expMeasure ν)
      = ENNReal.ofReal (wD * Real.exp (-ν * ((m.rate * (Real.exp m.clockTolerance * B)
            + (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)))
          / (m.rate * ((1 - u) * Real.exp (-m.clockTolerance)))))
        + min wM (wD / (1 - u)) * (m.rate * ((1 - u) * Real.exp (-m.clockTolerance)))
          * (Real.exp (-ν * ((m.rate * (Real.exp m.clockTolerance * B)
            + (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) + 2 * (1 - u))
            / (m.rate * ((1 - u) * Real.exp (-m.clockTolerance))))) / ν)) := by
  have hs : 0 < 1 - u := sub_pos.2 hu
  have ha : 0 < m.rate * ((1 - u) * Real.exp (-m.clockTolerance)) :=
    mul_pos m.rate_pos (mul_pos hs (Real.exp_pos _))
  have hb : 0 ≤ m.rate * (Real.exp m.clockTolerance * B)
      + (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) := by
    have := m.rate_pos
    positivity
  have hslope : 0 ≤ min wM (wD / (1 - u)) := le_min hwM (div_nonneg hwD hs.le)
  simp_rw [rf_eventStall_eq m hwM hwD hu]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi, setLIntegral_const, lintegral_const_mul _ (by fun_prop),
    rf_expMeasure_Ioi hν (div_nonneg hb ha.le),
    rf_lintegral_excess hν (div_nonneg (by linarith) ha.le), ← ENNReal.ofReal_mul hwD,
    ← ENNReal.ofReal_mul (mul_nonneg hslope ha.le),
    ← ENNReal.ofReal_add (mul_nonneg hwD (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg hslope ha.le) (div_nonneg (Real.exp_pos _).le hν.le))]

/-- Lower bound on the expected cost of one stall event with an exponential length of rate `ν` when
the buffer is empty, at 48 kHz, 50 ppm, `u = 1 / 1000` and a discontinuity weight of `4000`: one
discontinuity, and `wM` per missed sample. -/
private def rf_stallGain (wM ν : ℝ) : ℝ := 4000 * (1 - ν / 9590) + wM * (47949 / ν - 7)

/-- The expected cost of a stall event falls exponentially in the buffered room `B`, at a rate of at
most `1.00111 ν`. -/
private theorem rf_stallGain_le (r : RegimeLayout) {wM wM_lo B ν θ : ℝ} (hlo0 : 0 ≤ wM_lo)
    (hlo : wM_lo ≤ wM) (hlo1 : wM_lo ≤ 4000) (hB : 0 ≤ B) (hν0 : 0 < ν) (hν : ν ≤ 6849)
    (hθ : ν * (100111 / 100000) ≤ θ) :
    ENNReal.ofReal (rf_stallGain wM_lo ν * Real.exp (-θ * B))
      ≤ ∫⁻ t, eventStall r.told wM 4000 (1 / 1000) B 0 t ∂(expMeasure ν) := by
  rw [rf_lintegral_eventStall r.told (hlo0.trans hlo) (by norm_num) (by norm_num) hB hν0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr : r.told.rate = 48000 := rfl
  have hκ : r.told.clockTolerance = 1 / 20000 := rfl
  rw [hr, hκ]
  set e₁ := Real.exp (1 / 20000)
  set e₂ := Real.exp (2 * (1 / 20000))
  set e₃ := Real.exp (-(1 / 20000))
  have h1 : 1 ≤ e₂ := Real.one_le_exp (by norm_num)
  have h2 : e₂ ≤ 10001 / 10000 + 1 / 10000000 := by
    have h := Real.add_one_le_exp (-(2 * (1 / 20000 : ℝ)))
    rw [Real.exp_neg] at h
    have hpos : 0 < e₂ := Real.exp_pos _
    have h' := (le_inv_comm₀ (by norm_num) hpos).1 h
    exact h'.trans (by norm_num)
  have h3 : 19999 / 20000 ≤ e₃ := by
    have h := Real.add_one_le_exp (-(1 / 20000 : ℝ))
    norm_num at h ⊢
    exact h
  have h3' : e₃ ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have he : e₁ = e₂ * e₃ := by
    simp only [e₁, e₂, e₃, ← Real.exp_add]
    norm_num
  set a := 48000 * ((1 - 1 / 1000) * e₃)
  have ha : 47949 ≤ a := by
    simp only [a]
    linarith
  have ha0 : 0 < a := by linarith
  -- the exponent of an event that has to exceed the room `B` and `k` further samples
  have hexp : ∀ k : ℝ, 0 ≤ k → k ≤ 7 →
      (1 - ν * (k / a)) * Real.exp (-θ * B)
        ≤ Real.exp (-ν * ((48000 * (e₁ * B) + k) / a)) := fun k hk0 hk => by
    have hsplit : -ν * ((48000 * (e₁ * B) + k) / a)
        = -(ν * (e₂ / (1 - 1 / 1000))) * B + -(ν * (k / a)) := by
      rw [he]
      have : e₃ ≠ 0 := (Real.exp_pos _).ne'
      simp only [a]
      field_simp
      ring
    rw [hsplit, Real.exp_add, mul_comm]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ ?_ (Real.exp_pos _).le
    · refine mul_le_mul_of_nonneg_right (neg_le_neg (le_trans ?_ hθ)) hB
      refine mul_le_mul_of_nonneg_left ?_ hν0.le
      rw [div_le_iff₀ (by norm_num)]
      linarith
    · linarith [Real.add_one_le_exp (-(ν * (k / a)))]
    · rw [sub_nonneg, mul_div_assoc', div_le_one ha0]
      nlinarith
  have hD := hexp (3 * (1 - 1 / 1000) + 2 * e₂) (by linarith) (by linarith)
  have hM := hexp (3 * (1 - 1 / 1000) + 2 * e₂ + 2 * (1 - 1 / 1000)) (by linarith) (by linarith)
  rw [← add_assoc] at hM
  have hD' : 1 - ν / 9590 ≤ 1 - ν * ((3 * (1 - 1 / 1000) + 2 * e₂) / a) := by
    have : (3 * (1 - 1 / 1000) + 2 * e₂) / a ≤ 1 / 9590 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]
      linarith
    nlinarith
  have hM' : 47949 / ν - 7
      ≤ a / ν * (1 - ν * ((3 * (1 - 1 / 1000) + 2 * e₂ + 2 * (1 - 1 / 1000)) / a)) := by
    have h7 : 3 * (1 - 1 / 1000) + 2 * e₂ + 2 * (1 - 1 / 1000) ≤ 7 := by linarith
    have hid : a / ν * (1 - ν * ((3 * (1 - 1 / 1000) + 2 * e₂ + 2 * (1 - 1 / 1000)) / a))
        = a / ν - (3 * (1 - 1 / 1000) + 2 * e₂ + 2 * (1 - 1 / 1000)) := by
      field_simp
    rw [hid]
    have := div_le_div_of_nonneg_right ha hν0.le
    linarith
  have hmin : wM_lo ≤ min wM (4000 / (1 - 1 / 1000)) := le_min hlo (hlo1.trans (by norm_num))
  have hX : 0 < Real.exp (-θ * B) := Real.exp_pos _
  have hc : 0 ≤ 47949 / ν - 7 := by
    rw [sub_nonneg, le_div_iff₀ hν0]
    linarith
  calc rf_stallGain wM_lo ν * Real.exp (-θ * B)
      = 4000 * ((1 - ν / 9590) * Real.exp (-θ * B))
        + wM_lo * ((47949 / ν - 7) * Real.exp (-θ * B)) := by
        unfold rf_stallGain
        ring
    _ ≤ 4000 * Real.exp (-ν * ((48000 * (e₁ * B) + (3 * (1 - 1 / 1000) + 2 * e₂)) / a))
        + min wM (4000 / (1 - 1 / 1000)) * (a / ν * Real.exp (-ν * ((48000 * (e₁ * B)
          + (3 * (1 - 1 / 1000) + 2 * e₂) + 2 * (1 - 1 / 1000)) / a))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hD' hX.le).trans hD) (by norm_num)) ?_
        refine mul_le_mul hmin ?_ (mul_nonneg hc hX.le) (hlo0.trans hmin)
        refine (mul_le_mul_of_nonneg_right hM' hX.le).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hM (div_nonneg ha0.le hν0.le)
    _ = _ := by ring

/-- Onset rates of the phases of the pauses and outages of a link. -/
private def rf_phaseRate (lk : LinkClass) : Fin 4 → ℝ :=
  ![lk.pauseRate * lk.pause.weight, lk.pauseRate * (1 - lk.pause.weight),
    lk.outageRate * lk.outage.weight, lk.outageRate * (1 - lk.outage.weight)]

/-- Rates at which these phases end, when a further disturbance of rate `lam` cuts them short. -/
private def rf_phaseEnd (lk : LinkClass) (lam : ℝ) : Fin 4 → ℝ :=
  ![lk.pause.rate₁ + lam, lk.pause.rate₂ + lam, lk.outage.rate₁ + lam, lk.outage.rate₂ + lam]

/-- The expected cost of a truncated event is at least the sum over the two phases of its length. -/
private theorem rf_lintegral_law_ge {d : DurationLaw} {lam rate A₁ A₂ : ℝ} {g : ℝ → ℝ≥0∞}
    (hlam : 0 ≤ lam) (hrate : 0 ≤ rate) (hg : Measurable g)
    (h₁ : ENNReal.ofReal A₁ ≤ ∫⁻ t, g t ∂(expMeasure (d.rate₁ + lam)))
    (h₂ : ENNReal.ofReal A₂ ≤ ∫⁻ t, g t ∂(expMeasure (d.rate₂ + lam))) :
    ENNReal.ofReal (rate * d.weight * A₁) + ENNReal.ofReal (rate * (1 - d.weight) * A₂)
      ≤ ENNReal.ofReal rate * ∫⁻ L, expTruncate lam g L ∂d.law := by
  rw [DurationLaw.law, hyperExp2Law, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, rf_lintegral_expTruncate hlam d.rate₁_pos hg,
    rf_lintegral_expTruncate hlam d.rate₂_pos hg, mul_add, smul_eq_mul, smul_eq_mul, mul_assoc rate,
    mul_assoc rate, ENNReal.ofReal_mul hrate, ENNReal.ofReal_mul hrate,
    ENNReal.ofReal_mul d.weight_nonneg, ENNReal.ofReal_mul (sub_nonneg.2 d.weight_le_one)]
  exact add_le_add (mul_le_mul_right (mul_le_mul_right h₁ _) _)
    (mul_le_mul_right (mul_le_mul_right h₂ _) _)

/-- The link-pause and outage curve of speaker `s` is at least a sum of four exponentials in the
buffered room `B`, one per phase. -/
private theorem rf_linkSlow_ge (r : RegimeLayout) (s : Fin 2) {wM wM_lo B : ℝ}
    (hlo0 : 0 ≤ wM_lo) (hlo : wM_lo ≤ wM) (hlo1 : wM_lo ≤ 4000) (hB : 0 ≤ B)
    {K θ : Fin 4 → ℝ}
    (hK : ∀ j, K j ≤ rf_phaseRate (r.link 0 (r.told.host s)) j
      * rf_stallGain wM_lo (rf_phaseEnd (r.link 0 (r.told.host s))
        (slowRate r.told (mkRegimeMember r) s) j))
    (hν : ∀ j, rf_phaseEnd (r.link 0 (r.told.host s)) (slowRate r.told (mkRegimeMember r) s) j
      ≤ 6849)
    (hθ : ∀ j, rf_phaseEnd (r.link 0 (r.told.host s)) (slowRate r.told (mkRegimeMember r) s) j
      * (100111 / 100000) ≤ θ j) :
    ENNReal.ofReal (∑ j, K j * Real.exp (-θ j * B))
      ≤ linkSlowDisturbanceRaw r.told (mkRegimeMember r) wM 4000 (1 / 1000) s B := by
  set lk := r.link 0 (r.told.host s)
  set lam := slowRate r.told (mkRegimeMember r) s
  have hlam : 0 ≤ lam := slowRate_nonneg _ _ _
  have hph : ∀ j, ENNReal.ofReal (K j * Real.exp (-θ j * B))
      ≤ ENNReal.ofReal (rf_phaseRate lk j * (rf_stallGain wM_lo (rf_phaseEnd lk lam j)
        * Real.exp (-θ j * B))) := fun j => by
    rw [← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK j) (Real.exp_pos _).le)
  have hν0 : ∀ j, 0 < rf_phaseEnd lk lam j := fun j => by
    have h1 := lk.pause.rate₁_pos
    have h2 := lk.pause.rate₂_pos
    have h3 := lk.outage.rate₁_pos
    have h4 := lk.outage.rate₂_pos
    fin_cases j <;> simp only [rf_phaseEnd] <;> simp <;> linarith
  have hgain := fun j => rf_stallGain_le r (wM := wM) hlo0 hlo hlo1 hB (hν0 j) (hν j) (hθ j)
  have hg := measurable_eventStall r.told wM 4000 (1 / 1000) B 0
  have hp := rf_lintegral_law_ge (d := lk.pause) hlam lk.pauseRate_nonneg hg (hgain 0) (hgain 1)
  have ho := rf_lintegral_law_ge (d := lk.outage) hlam lk.outageRate_nonneg hg (hgain 2) (hgain 3)
  have hsum : ENNReal.ofReal (∑ j, K j * Real.exp (-θ j * B))
      ≤ ∑ j, ENNReal.ofReal (K j * Real.exp (-θ j * B)) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    exact (ENNReal.ofReal_add_le).trans (add_le_add_left ((ENNReal.ofReal_add_le).trans
      (add_le_add_left ENNReal.ofReal_add_le _)) _)
  refine hsum.trans ((Finset.sum_le_sum fun j _ => hph j).trans ?_)
  rw [Fin.sum_univ_four, add_assoc]
  unfold linkSlowDisturbanceRaw
  rw [ite_eq_right (rf_host_ne_sender r s)]
  exact add_le_add hp ho

end StallCurves

/-! ## The level floor of one speaker -/

section LevelFloor

/-- Tangent bound: a linear cost of slope `σ` and an exponential of size `K` and rate `θ` add up to
at least `σ / θ (1 + ℓ)`, when `σ ≤ K θ e^(-ℓ)`; this is their least sum when equality holds. -/
private theorem rf_slope_add_exp_ge {K θ σ ℓ B : ℝ} (k : ℕ) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ K * θ * expNegPadeFloor k ℓ) :
    σ / θ * (1 + ℓ) ≤ σ * B + K * Real.exp (-θ * B) := by
  have h1 : σ / θ ≤ K * Real.exp (-ℓ) := by
    rw [div_le_iff₀ hθ]
    calc σ ≤ K * θ * expNegPadeFloor k ℓ := hσ
      _ ≤ K * θ * Real.exp (-ℓ) :=
          mul_le_mul_of_nonneg_left (expNegPadeFloor_le_exp_neg k ℓ) (mul_nonneg hK hθ.le)
      _ = K * Real.exp (-ℓ) * θ := by ring
  have h2 : σ / θ * (1 + (ℓ - θ * B)) ≤ K * Real.exp (-θ * B) := by
    calc σ / θ * (1 + (ℓ - θ * B)) ≤ σ / θ * Real.exp (ℓ - θ * B) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ℓ - θ * B)])
            (div_nonneg hσ0 hθ.le)
      _ ≤ K * Real.exp (-ℓ) * Real.exp (ℓ - θ * B) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K * Real.exp (-θ * B) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have h3 : σ / θ * (1 + (ℓ - θ * B)) = σ / θ * (1 + ℓ) - σ * B := by
    field_simp
    ring
  linarith

/-- The level penalty lies above its tangent at the latency `y`. -/
private theorem rf_levelPenalty_ge (c : Weights) (target y δ B : ℝ) :
    ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target)) * (δ + B)
        - (c.tracking : ℝ) * (y ^ 2 - target ^ 2)
      ≤ levelPenalty c target δ B := by
  have h := mul_nonneg c.tracking.coe_nonneg (sq_nonneg (δ + B - y))
  unfold levelPenalty
  linarith

/-- **The level penalty and the stalls of a speaker at one propagation delay `δ`**, from a
certificate: `y` is the latency at which the level penalty is replaced by its tangent; for each
phase `j` of the pauses and outages of the speaker's link, `K j` bounds the size of its cost curve
from below and `θ j` its rate of decay from above, `σ j` is the share of the slope of the tangent
that this phase balances, and `ℓ j` the exponent of its tangent. -/
private theorem rf_penalty_add_linkSlow_ge (r : RegimeLayout) (s : Fin 2) (c : Weights)
    (target : ℝ) {wM wM_lo C : ℝ} (k : ℕ) (K θ σ ℓ : Fin 4 → ℝ) (y V : ℝ) (hlo0 : 0 ≤ wM_lo)
    (hlo : wM_lo ≤ wM) (hlo1 : wM_lo ≤ 4000) (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, K j ≤ rf_phaseRate (r.link 0 (r.told.host s)) j
      * rf_stallGain wM_lo (rf_phaseEnd (r.link 0 (r.told.host s))
        (slowRate r.told (mkRegimeMember r) s) j))
    (hν : ∀ j, rf_phaseEnd (r.link 0 (r.told.host s)) (slowRate r.told (mkRegimeMember r) s) j
      ≤ 6849)
    (hθ : ∀ j, rf_phaseEnd (r.link 0 (r.told.host s)) (slowRate r.told (mkRegimeMember r) s) j
      * (100111 / 100000) ≤ θ j) (hθ0 : ∀ j, 0 < θ j) (hσ0 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ K j * θ j * expNegPadeFloor k (ℓ j)) {c₀ rtt : ℝ}
    (hc₀ : c₀ = (c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target)) (hsum : ∑ j, σ j ≤ c₀)
    (hV : V ≤ ∑ j, σ j / θ j * (1 + ℓ j) - (c.tracking : ℝ) * (y ^ 2 - target ^ 2))
    (hC : c₀ * rtt + V ≤ C) (hC0 : 0 ≤ C) {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ rtt) (hB : 0 ≤ B) :
    ENNReal.ofReal (c₀ * δ + V) ≤ ENNReal.ofReal (min (levelPenalty c target δ B) C)
      + linkSlowDisturbanceRaw r.told (mkRegimeMember r) wM 4000 (1 / 1000) s B := by
  subst hc₀
  have hc₀ := (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hσ0 j).trans hsum
  have hS0 : 0 ≤ ∑ j, K j * Real.exp (-θ j * B) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hK0 j) (Real.exp_pos _).le
  have hS : ∑ j, σ j / θ j * (1 + ℓ j) ≤ ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target))
      * B + ∑ j, K j * Real.exp (-θ j * B) := by
    calc ∑ j, σ j / θ j * (1 + ℓ j) ≤ ∑ j, (σ j * B + K j * Real.exp (-θ j * B)) :=
          Finset.sum_le_sum fun j _ => rf_slope_add_exp_ge k (hK0 j) (hθ0 j) (hσ0 j) (hσ j)
      _ = (∑ j, σ j) * B + ∑ j, K j * Real.exp (-θ j * B) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsum hB) le_rfl
  have hpen := rf_levelPenalty_ge c target y δ B
  have hmain : ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target)) * δ + V
      ≤ min (levelPenalty c target δ B) C + ∑ j, K j * Real.exp (-θ j * B) := by
    rcases le_total (levelPenalty c target δ B) C with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [mul_le_mul_of_nonneg_left hδ hc₀]
  refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
  rw [ENNReal.ofReal_add (le_min (levelPenalty_nonneg c target hδ0 hB) hC0) hS0]
  exact add_le_add le_rfl (rf_linkSlow_ge r s hlo0 hlo hlo1 hB hK hν hθ)

/-- The mean of a linear function of the propagation delay: the delay is half the round trip. -/
private theorem rf_lintegral_splitPrior_linear (m : Told (Fin 3) 2) {h : Fin 3}
    (hne : h ≠ m.sender) {p c₀ rtt V : ℝ} (hp : 0 ≤ p) (hc₀ : 0 ≤ c₀) (hrtt : 0 ≤ rtt)
    (hV : 0 ≤ V) :
    ∫⁻ e, ENNReal.ofReal (p * (c₀ * (splitFromEdge e m.sender h * rtt) + V)) ∂(splitPrior m)
      = ENNReal.ofReal (p * (c₀ * (rtt / 2) + V)) := by
  have hmp : MeasurePreserving (fun e : Edge (Fin 3) → ℝ => splitFromEdge e m.sender h)
      (splitPrior m) (betaMeasure (m.pairShape m.sender h) (m.pairShape m.sender h)) :=
    ⟨measurable_splitFromEdge m.sender h, splitPrior_map_splitFromEdge m hne⟩
  have ha : 0 < m.pairShape m.sender h := m.pairShape_pos _ _
  have _ : IsProbabilityMeasure (betaMeasure (m.pairShape m.sender h) (m.pairShape m.sender h)) :=
    isProbabilityMeasureBeta ha ha
  have hae : ∀ᵐ x ∂(betaMeasure (m.pairShape m.sender h) (m.pairShape m.sender h)),
      x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    exact GenerativeWorld.betaMeasure_compl_Ioo _ _
  have hint : Integrable (fun x : ℝ => x)
      (betaMeasure (m.pairShape m.sender h) (m.pairShape m.sender h)) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  rw [hmp.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (p * (c₀ * (x * rtt) + V)))
    (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_const_mul, integral_add ((hint.mul_const _).const_mul _) (integrable_const _),
      integral_const_mul, integral_mul_const, integral_id_betaMeasure_symm ha, integral_const,
      probReal_univ, one_smul]
    ring
  · exact (((hint.mul_const _).const_mul _).add (integrable_const _)).const_mul _
  · filter_upwards [hae] with x hx
    exact mul_nonneg hp (add_nonneg (mul_nonneg hc₀ (mul_nonneg hx.1.le hrtt)) hV)

/-- **Level floor of one speaker from a certificate** (`rf_penalty_add_linkSlow_ge`): the bound is
`V`, for the buffered room and the stalls, plus the cost of the mean propagation delay, at times
when the sender's host is clear. -/
private theorem rf_tiltedRemoteLevelFloor_ge (r : RegimeLayout) (s : Fin 2) (c : Weights)
    (target : ℝ) {wM wM_lo C α : ℝ} {k₀ : ℕ} (k : ℕ) (K θ σ ℓ : Fin 4 → ℝ) (y V pH L : ℝ)
    (hlo0 : 0 ≤ wM_lo) (hlo : wM_lo ≤ wM) (hlo1 : wM_lo ≤ 4000) (hK0 : ∀ j, 0 ≤ K j)
    (hK : ∀ j, K j ≤ rf_phaseRate (r.link 0 (r.told.host s)) j
      * rf_stallGain wM_lo (rf_phaseEnd (r.link 0 (r.told.host s))
        (slowRate r.told (mkRegimeMember r) s) j))
    (hν : ∀ j, rf_phaseEnd (r.link 0 (r.told.host s)) (slowRate r.told (mkRegimeMember r) s) j
      ≤ 6849)
    (hθ : ∀ j, rf_phaseEnd (r.link 0 (r.told.host s)) (slowRate r.told (mkRegimeMember r) s) j
      * (100111 / 100000) ≤ θ j) (hθ0 : ∀ j, 0 < θ j) (hσ0 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ K j * θ j * expNegPadeFloor k (ℓ j))
    (hsum : ∑ j, σ j ≤ (c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target))
    (hV0 : 0 ≤ V)
    (hV : V ≤ ∑ j, σ j / θ j * (1 + ℓ j) - (c.tracking : ℝ) * (y ^ 2 - target ^ 2))
    (hC : ((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target))
      * (r.link 0 (r.told.host s)).roundTrip + V ≤ C)
    (hpH0 : 0 ≤ pH) (hpH : pH ≤ hostClearProb r.told (mkRegimeMember r) s)
    (hL : L ≤ pH * (((c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target))
      * ((r.link 0 (r.told.host s)).roundTrip / 2) + V)) :
    ENNReal.ofReal L ≤ tiltedRemoteLevelFloor r.told (mkRegimeMember r) c target wM 4000
      (1 / 1000) C α 0 k₀ s := by
  set lk := r.link 0 (r.told.host s)
  set m := r.told
  set f := mkRegimeMember r
  set c₀ := (c.latency : ℝ) + 2 * (c.tracking : ℝ) * (y - target) with hc
  have hne : m.host s ≠ m.sender := rf_host_ne_sender r s
  have hrtt : f.roundTrip m.sender (m.host s) = lk.roundTrip := rfl
  have hrtt0 : 0 < lk.roundTrip := lk.roundTrip_pos
  have hc₀ : 0 ≤ c₀ := (Finset.sum_nonneg fun j _ => hσ0 j).trans hsum
  have hC0 : 0 ≤ C := (add_nonneg (mul_nonneg hc₀ hrtt0.le) hV0).trans hC
  have hpL0 : 0 ≤ linkIdleProb m f s := (linkIdleProb_pos m f s).le
  have hpL1 : linkIdleProb m f s ≤ 1 := linkIdleProb_le_one m f s
  have hpH' : 0 ≤ hostClearProb m f s := (hostClearProb_pos m f s).le
  have hsplit : ENNReal.ofReal (hostClearProb m f s * (1 - linkIdleProb m f s))
      + ENNReal.ofReal (hostClearProb m f s * linkIdleProb m f s)
      = ENNReal.ofReal (hostClearProb m f s) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hpH' (sub_nonneg.2 hpL1)) (mul_nonneg hpH' hpL0)]
    congr 1
    ring
  have hae : ∀ᵐ e ∂(splitPrior m), ENNReal.ofReal (pH * (c₀ * (splitFromEdge e m.sender (m.host s)
        * lk.roundTrip) + V))
      ≤ ENNReal.ofReal (1 - hostClearProb m f s)
          * tiltedV1Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e
        + ENNReal.ofReal (hostClearProb m f s * (1 - linkIdleProb m f s))
            * tiltedV2Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e
        + ENNReal.ofReal (hostClearProb m f s * linkIdleProb m f s)
            * tiltedV3Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e := by
    filter_upwards [ae_fiberZ_pos_lt_top m f] with e he
    have hx := splitFromEdge_mem_Ioo he.1 m.sender (m.host s)
    set x := splitFromEdge e m.sender (m.host s)
    have h2 : ENNReal.ofReal (c₀ * (x * lk.roundTrip) + V)
        ≤ tiltedV2Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e := by
      unfold tiltedV2Cont
      refine le_iInf fun B => le_iInf fun hB => ?_
      refine (rf_penalty_add_linkSlow_ge r s c target k K θ σ ℓ y V hlo0 hlo hlo1 hK0 hK hν hθ hθ0
        hσ0 hσ hc hsum hV hC hC0 (mul_nonneg hx.1.le hrtt0.le)
        (mul_le_of_le_one_left hrtt0.le hx.2.le) hB).trans ?_
      rw [hrtt, add_assoc, add_assoc]
      exact add_le_add le_rfl (le_add_left (le_add_left le_rfl))
    have h3 := h2.trans (tiltedV2Cont_le_tiltedV3Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e)
    calc ENNReal.ofReal (pH * (c₀ * (x * lk.roundTrip) + V))
        ≤ ENNReal.ofReal (hostClearProb m f s) * ENNReal.ofReal (c₀ * (x * lk.roundTrip) + V) := by
          rw [ENNReal.ofReal_mul hpH0]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpH) _
      _ ≤ ENNReal.ofReal (hostClearProb m f s * (1 - linkIdleProb m f s))
            * tiltedV2Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e
          + ENNReal.ofReal (hostClearProb m f s * linkIdleProb m f s)
            * tiltedV3Cont m f c target wM 4000 (1 / 1000) C α 0 k₀ s e := by
          rw [← hsplit, add_mul]
          exact add_le_add (mul_le_mul_right h2 _) (mul_le_mul_right h3 _)
      _ ≤ _ := by
          rw [add_assoc]
          exact le_add_self
  unfold tiltedRemoteLevelFloor
  rw [ite_eq_right hne]
  exact (ENNReal.ofReal_le_ofReal hL).trans ((rf_lintegral_splitPrior_linear m hne hpH0 hc₀
    hrtt0.le hV0).symm.le.trans (lintegral_mono_ae hae))

end LevelFloor

/-! ## The coupled branches at a dual point -/

section CoupledBranches

/-- Half the sum of two nonnegative-part bounds, as the speaker average of the floors. -/
private theorem rf_ofReal_half_add_le {L₀ L₁ : ℝ} {A₀ A₁ : ℝ≥0∞} (h₀ : ENNReal.ofReal L₀ ≤ A₀)
    (h₁ : ENNReal.ofReal L₁ ≤ A₁) :
    ENNReal.ofReal ((L₀ + L₁) / 2) ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ * (A₀ + A₁) := by
  calc ENNReal.ofReal ((L₀ + L₁) / 2) = ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (L₀ + L₁) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    _ ≤ ((2 : ℕ) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal L₀ + ENNReal.ofReal L₁) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_ofNat]
        exact mul_le_mul_right ENNReal.ofReal_add_le _
    _ ≤ _ := mul_le_mul_right (add_le_add h₀ h₁) _

/-- The dual point of the coupled floors: `-x` on the first speaker and `x` on the second, all of
the missed-sample weight `wM` on disturbances and none on blind losses. -/
private def rf_dualPoint (x wM : ℝ) : CoupledParam 2 where
  lam := ![-x, x]
  wDist := fun _ => wM
  wBlind := 0
  αBlind := 0
  kBlind := 0

/-- The value of the coupled floor at a dual point, from lower bounds for the two speakers. -/
private theorem rf_stage23_ge (r : RegimeLayout) (c : Weights) {x wM wl C Q L₀ L₁ : ℝ}
    (hcd : (c.discontinuities : ℝ) = 4000) (hQ0 : 0 ≤ Q)
    (hQ : dualQuadPen c ![-x, x] + (∑ s : Fin 2, tiltQuadShift c (![-x, x] s)) / (2 : ℕ) ≤ Q)
    (h₀ : ENNReal.ofReal L₀ ≤ tiltedRemoteLevelFloor r.told (mkRegimeMember r)
      (tiltedWeights c (-x)) (tiltedTarget c r.told.targetLatency (-x)) wM 4000 (1 / 1000) C
      0 0 0 0)
    (h₁ : ENNReal.ofReal L₁ ≤ tiltedRemoteLevelFloor r.told (mkRegimeMember r)
      (tiltedWeights c x) (tiltedTarget c r.told.targetLatency x) wM 4000 (1 / 1000) C 0 0 0 1) :
    ENNReal.ofReal ((L₀ + L₁) / 2 - Q)
      ≤ coupledStage23ForParam r.told (mkRegimeMember r) c wl (1 / 1000) C (rf_dualPoint x wM) := by
  unfold coupledStage23ForParam
  dsimp only [rf_dualPoint]
  simp only [Pi.zero_apply, blindBudgetRate_zero_weight, Finset.sum_const_zero, mul_zero, add_zero]
  rw [ENNReal.ofReal_sub _ hQ0, hcd]
  refine tsub_le_tsub ?_ (ENNReal.ofReal_le_ofReal hQ)
  rw [Fin.sum_univ_two, ite_eq_right (rf_host_ne_sender r 0), ite_eq_right (rf_host_ne_sender r 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact rf_ofReal_half_add_le h₀ h₁

/-- The dual point is admissible when the missed-sample weight covers the deduction. -/
private theorem rf_dualPoint_admissible {c : Weights} {x wM wP wl : ℝ} {ded : (Fin 2 → ℝ) → ℝ}
    (hx0 : 0 ≤ x) (hs : 0 < (c.sync : ℝ)) (hx : (c.tracking : ℝ) = 0 → x < (c.latency : ℝ))
    (hwM : 0 ≤ wM) (hd : wM + ded ![-x, x] ≤ wP) (hwl : ded ![-x, x] ≤ wl) :
    (rf_dualPoint x wM).Admissible c wP wl ded := by
  refine ⟨⟨by simp [rf_dualPoint], fun h => absurd h hs.ne', fun h s => ?_⟩, zero_lt_one,
    fun _ => hwM, fun _ => le_rfl, fun _ => ?_, hwl⟩
  · have := hx h
    fin_cases s
    · simpa [rf_dualPoint] using this
    · simp only [rf_dualPoint]
      simp
      linarith [c.latency.coe_nonneg]
  · simpa [rf_dualPoint] using hd

/-- The variance cap at the dual point. -/
private theorem rf_coupledVarCapAt_le (r : RegimeLayout) (c : Weights) {x C Rb lvl shift : ℝ}
    (hx0 : 0 ≤ x) (hlvl : levelScaleCap r.told c (1 / 1000) C ≤ lvl)
    (hshift : tiltQuadShift c x ≤ shift) :
    coupledVarCapAt r.told c (1 / 1000) C Rb ![-x, x] ≤ x * (lvl + Rb) + shift := by
  have heven : tiltQuadShift c (-x) = tiltQuadShift c x := by
    unfold tiltQuadShift
    rw [neg_sq]
  unfold coupledVarCapAt
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg,
    abs_of_nonneg hx0, heven, Nat.cast_ofNat]
  have := mul_le_mul_of_nonneg_left (add_le_add hlvl (le_refl Rb)) hx0
  linarith

/-- The deduction of the third coupled branch at the dual point. -/
private theorem rf_coupledUnplMissWeight_le (r : RegimeLayout) (c : Weights)
    {x C lvl shift : ℝ} (hx0 : 0 ≤ x) (hlvl0 : 0 ≤ lvl)
    (hlvl : levelScaleCap r.told c (1 / 1000) C ≤ lvl) (hshift0 : 0 ≤ shift)
    (hshift : tiltQuadShift c x ≤ shift) :
    coupledUnplMissWeight r.told c (1 / 1000) C ![-x, x]
      ≤ syncMissCoeff (1 / 1000) * 2 * (x * lvl + shift) * (1 - 1 / 20000)⁻¹ / 48000 := by
  have hv := rf_coupledVarCapAt_le r c (Rb := 0) hx0 hlvl hshift
  rw [add_zero] at hv
  have he : Real.exp r.told.clockTolerance ≤ (1 - 1 / 20000)⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 20000 : ℝ))
    rw [Real.exp_neg] at h
    have h' : (1 - 1 / 20000 : ℝ) ≤ (Real.exp (1 / 20000))⁻¹ := by linarith
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h'
  have hs := (syncMissCoeff_pos (1 / 1000)).le
  unfold coupledUnplMissWeight
  change syncMissCoeff (1 / 1000) * ((2 : ℕ) : ℝ) * _ * _ / 48000 ≤ _
  rw [Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by linarith)) he (Real.exp_pos _).le
    (mul_nonneg (by linarith) (add_nonneg (mul_nonneg hx0 hlvl0) hshift0))

/-- The deduction of the second coupled branch at the dual point. -/
private theorem rf_coupledFiberMissWeight_le (r : RegimeLayout) (c : Weights)
    {x C lvl shift rtt : ℝ} (hx0 : 0 ≤ x) (hC0 : 0 ≤ C) (hlvl0 : 0 ≤ lvl)
    (hlvl : levelScaleCap r.told c (1 / 1000) C ≤ lvl) (hshift0 : 0 ≤ shift)
    (hshift : tiltQuadShift c x ≤ shift)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt) :
    coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C ![-x, x]
      ≤ 2 * syncMissCoeff (1 / 1000) * 2 * (4 * (c.sync : ℝ) * rtt ^ 2
          + (x * (lvl + 2 * rtt) + shift) + x * (2 * rtt) + C) * (1 - 1 / 20000)⁻¹ / 48000 := by
  have hM : maxHostRtt r.told (mkRegimeMember r) ≤ rtt := maxHostRtt_le_of_bounds hrtt
  have hM0 : 0 < maxHostRtt r.told (mkRegimeMember r) := maxHostRtt_pos _ _
  have hv0 := rf_coupledVarCapAt_le r c (Rb := 2 * maxHostRtt r.told (mkRegimeMember r)) hx0
    hlvl hshift
  have hv : coupledVarCapAt r.told c (1 / 1000) C (2 * maxHostRtt r.told (mkRegimeMember r))
      ![-x, x] ≤ x * (lvl + 2 * rtt) + shift := by
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl lvl) (mul_le_mul_of_nonneg_left hM
      (show (0 : ℝ) ≤ 2 by norm_num))) hx0
    linarith
  have hb : coupledShiftBudgetAt (R := 2) (2 * maxHostRtt r.told (mkRegimeMember r)) ![-x, x]
      ≤ x * (2 * rtt) := by
    unfold coupledShiftBudgetAt
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg,
      abs_of_nonneg hx0, Nat.cast_ofNat]
    rw [show (x + x) / 2 = x by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hx0
  have hsync := maxSyncFrameCost_le_of_bounds (f := mkRegimeMember r) c hrtt
  have he : Real.exp r.told.clockTolerance ≤ (1 - 1 / 20000)⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 20000 : ℝ))
    rw [Real.exp_neg] at h
    have h' : (1 - 1 / 20000 : ℝ) ≤ (Real.exp (1 / 20000))⁻¹ := by linarith
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h'
  have hs := (syncMissCoeff_pos (1 / 1000)).le
  have hrtt0 : 0 ≤ rtt := hM0.le.trans hM
  have hcs := c.sync.coe_nonneg
  unfold coupledFiberMissWeight
  change 2 * syncMissCoeff (1 / 1000) * ((2 : ℕ) : ℝ) * _ * _ / 48000 ≤ _
  rw [Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) he
    (Real.exp_pos _).le (mul_nonneg (by linarith) ?_)
  have h1 := mul_nonneg hx0 (add_nonneg hlvl0 (mul_nonneg zero_le_two hrtt0))
  have h2 := mul_nonneg hx0 (mul_nonneg zero_le_two hrtt0)
  positivity

end CoupledBranches

section Certificates

private theorem rf_link_zero (r : RegimeLayout) : r.link 0 (r.told.host 0) = r.link01 := by
  simp [RegimeLayout.link, pairSelect, RegimeLayout.told, mkRegimeTold]

private theorem rf_link_one (r : RegimeLayout) : r.link 0 (r.told.host 1) = r.link02 := by
  simp [RegimeLayout.link, pairSelect, RegimeLayout.told, mkRegimeTold]

/-- The probability that the sender's host is clear, from its pause load. -/
private theorem rf_hostClearProb_ge (r : RegimeLayout) (s : Fin 2) :
    (1 - (r.host 0).pauseRate * (r.host 0).pause.mean)
        * (1 - (r.host 0).pauseRate * (r.link 0 (r.told.host s)).roundTrip)
      ≤ hostClearProb r.told (mkRegimeMember r) s :=
  le_hostClearProb_of_bounds s (load_hi := (r.host 0).pauseRate * (r.host 0).pause.mean)
    (le_of_eq (congrArg _ (DurationLaw.integral_eq (r.host 0).pause)))
    (r.host 0).pauseLoad_lt_one.le le_rfl

/-- **The numbers that certify the level floor of one speaker.** The four entries of the vectors
belong to the two phases of the link's pauses and the two phases of its outages. -/
private structure LevelCert where
  /-- Lower bounds on the expected cost per second of the phases when the buffer is empty. -/
  gain : Fin 4 → ℝ
  /-- Upper bounds on the rates at which these costs fall in the buffered room. -/
  decay : Fin 4 → ℝ
  /-- Shares of the slope of the level penalty that the phases balance. -/
  slope : Fin 4 → ℝ
  /-- Exponents at which the costs are replaced by their tangents. -/
  gap : Fin 4 → ℝ
  /-- Latency at which the level penalty is replaced by its tangent. -/
  tangent : ℝ
  /-- Certified cost at no propagation delay. -/
  wait : ℝ
  /-- Lower bound on the probability that the sender's host is clear. -/
  clear : ℝ

/-- The inequalities that make a certificate valid, for a link, the rate and the mean length of the
pauses of the sending host, the latency and tracking weights, a target latency, a missed-sample
weight, a level cap and a value. -/
private structure LevelCert.Valid (z : LevelCert) (lk : LinkClass)
    (hostRate hostMean lat trk target wM C L : ℝ) : Prop where
  gain_nonneg : ∀ j, 0 ≤ z.gain j
  gain_le : ∀ j, z.gain j ≤ rf_phaseRate lk j * rf_stallGain wM
    (rf_phaseEnd lk (lk.pauseRate + lk.outageRate + hostRate) j)
  end_le : ∀ j, rf_phaseEnd lk (lk.pauseRate + lk.outageRate + hostRate) j ≤ 6849
  decay_ge : ∀ j, rf_phaseEnd lk (lk.pauseRate + lk.outageRate + hostRate) j
    * (100111 / 100000) ≤ z.decay j
  decay_pos : ∀ j, 0 < z.decay j
  slope_nonneg : ∀ j, 0 ≤ z.slope j
  slope_le : ∀ j, z.slope j ≤ z.gain j * z.decay j * expNegPadeFloor 100 (z.gap j)
  slope_sum : ∑ j, z.slope j ≤ lat + 2 * trk * (z.tangent - target)
  wait_nonneg : 0 ≤ z.wait
  wait_le : z.wait ≤ ∑ j, z.slope j / z.decay j * (1 + z.gap j)
    - trk * (z.tangent ^ 2 - target ^ 2)
  cap_ge : (lat + 2 * trk * (z.tangent - target)) * lk.roundTrip + z.wait ≤ C
  clear_nonneg : 0 ≤ z.clear
  clear_le : z.clear ≤ (1 - hostRate * hostMean) * (1 - hostRate * lk.roundTrip)
  value_le : L ≤ z.clear
    * ((lat + 2 * trk * (z.tangent - target)) * (lk.roundTrip / 2) + z.wait)

/-- A valid certificate bounds the level floor of a speaker from below. -/
private theorem LevelCert.Valid.le_tilted {z : LevelCert} {r : RegimeLayout} {s : Fin 2}
    {c : Weights} {lat trk target wM wM' C L : ℝ}
    (hz : z.Valid (r.link 0 (r.told.host s)) (r.host 0).pauseRate (r.host 0).pause.mean lat trk
      target wM C L)
    (hlat : (c.latency : ℝ) = lat) (htrk : (c.tracking : ℝ) = trk) (hw0 : 0 ≤ wM)
    (hw : wM ≤ wM') (hw1 : wM ≤ 4000) :
    ENNReal.ofReal L ≤ tiltedRemoteLevelFloor r.told (mkRegimeMember r) c target wM' 4000
      (1 / 1000) C 0 0 0 s := by
  subst hlat htrk
  exact rf_tiltedRemoteLevelFloor_ge r s c target 100 z.gain z.decay z.slope z.gap z.tangent z.wait
    z.clear L hw0 hw hw1 hz.gain_nonneg hz.gain_le hz.end_le hz.decay_ge hz.decay_pos
    hz.slope_nonneg hz.slope_le hz.slope_sum hz.wait_nonneg hz.wait_le hz.cap_ge hz.clear_nonneg
    (hz.clear_le.trans (rf_hostClearProb_ge r s)) hz.value_le

/-- The joint level floor of a deployment from certificates for its two speakers. -/
private theorem rf_jointLevelAndRxFloor_ge {r : RegimeLayout} {c : Weights} {z₀ z₁ : LevelCert}
    {hr hm wM wM' wl C L₀ L₁ J : ℝ} (hhr : (r.host 0).pauseRate = hr)
    (hhm : (r.host 0).pause.mean = hm)
    (hz₀ : z₀.Valid r.link01 hr hm c.latency c.tracking (1 / 20) wM C L₀)
    (hz₁ : z₁.Valid r.link02 hr hm c.latency c.tracking (1 / 20) wM C L₁)
    (hcd : (c.discontinuities : ℝ) = 4000) (hw0 : 0 ≤ wM) (hw : wM ≤ wM') (hw1 : wM ≤ 4000)
    (hJ : J ≤ (L₀ + L₁) / 2) :
    ENNReal.ofReal J
      ≤ jointLevelAndRxFloor r.told (mkRegimeMember r) c wM' wl (1 / 1000) C := by
  subst hhr hhm
  have h₀ : ENNReal.ofReal L₀
      ≤ remoteLevelFloor r.told (mkRegimeMember r) c wM' c.discontinuities (1 / 1000) C 0 := by
    rw [hcd, ← tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero r.told (mkRegimeMember r) c wM' 4000
      (1 / 1000) C 0 0 0]
    rw [← rf_link_zero] at hz₀
    exact hz₀.le_tilted rfl rfl hw0 hw hw1
  have h₁ : ENNReal.ofReal L₁
      ≤ remoteLevelFloor r.told (mkRegimeMember r) c wM' c.discontinuities (1 / 1000) C 1 := by
    rw [hcd, ← tiltedRemoteLevelFloor_eq_remoteLevelFloor_zero r.told (mkRegimeMember r) c wM' 4000
      (1 / 1000) C 0 0 1]
    rw [← rf_link_one] at hz₁
    exact hz₁.le_tilted rfl rfl hw0 hw hw1
  unfold jointLevelAndRxFloor
  rw [Fin.sum_univ_two, ite_eq_right (rf_host_ne_sender r 0), ite_eq_right (rf_host_ne_sender r 1)]
  exact (ENNReal.ofReal_le_ofReal hJ).trans (rf_ofReal_half_add_le h₀ h₁)

/-- The value of the coupled floor at a dual point from certificates for the two speakers: `x`
shifts weight of the level penalty from the first speaker to the second, under low-latency weights
(`trk = 0`) by tilting the latency weight and otherwise by shifting the target latency. -/
private theorem rf_stage23_ge_of_certs {r : RegimeLayout} {c : Weights} {y₀ y₁ : LevelCert}
    {hr hm lat₀ lat₁ trk target₀ target₁ x wM wl C Q M₀ M₁ : ℝ}
    (hhr : (r.host 0).pauseRate = hr) (hhm : (r.host 0).pause.mean = hm)
    (hl₀ : ((tiltedWeights c (-x)).latency : ℝ) = lat₀)
    (hl₁ : ((tiltedWeights c x).latency : ℝ) = lat₁)
    (ht₀ : ((tiltedWeights c (-x)).tracking : ℝ) = trk)
    (ht₁ : ((tiltedWeights c x).tracking : ℝ) = trk)
    (hg₀ : tiltedTarget c (1 / 20) (-x) = target₀) (hg₁ : tiltedTarget c (1 / 20) x = target₁)
    (hy₀ : y₀.Valid r.link01 hr hm lat₀ trk target₀ wM C M₀)
    (hy₁ : y₁.Valid r.link02 hr hm lat₁ trk target₁ wM C M₁)
    (hcd : (c.discontinuities : ℝ) = 4000) (hw0 : 0 ≤ wM) (hw1 : wM ≤ 4000) (hQ0 : 0 ≤ Q)
    (hQ : dualQuadPen c ![-x, x] + (∑ s : Fin 2, tiltQuadShift c (![-x, x] s)) / (2 : ℕ) ≤ Q) :
    ENNReal.ofReal ((M₀ + M₁) / 2 - Q)
      ≤ coupledStage23ForParam r.told (mkRegimeMember r) c wl (1 / 1000) C (rf_dualPoint x wM) := by
  subst hhr hhm hg₀ hg₁
  rw [← rf_link_zero] at hy₀
  rw [← rf_link_one] at hy₁
  exact rf_stage23_ge r c hcd hQ0 hQ (hy₀.le_tilted hl₀ ht₀ hw0 le_rfl hw1)
    (hy₁.le_tilted hl₁ ht₁ hw0 le_rfl hw1)

end Certificates

section Branches

variable {r : RegimeLayout} {c : Weights} {x wM C V : ℝ}

/-- A dual point bounds the second coupled branch for coded solutions. -/
private theorem rf_codedBranch2_ge {p Ls : ℝ}
    (hst : ENNReal.ofReal V ≤ coupledStage23ForParam r.told (mkRegimeMember r) c
      ((c.missed : ℝ) - coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C ![-x, x])
      (1 / 1000) C (rf_dualPoint x wM))
    (hadm : (rf_dualPoint x wM).Admissible c (effMissedWeight r.told c C (1 / 1000)) c.missed
      (coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C))
    (hp0 : 0 ≤ p) (hp : ENNReal.ofReal p ≤ interiorProb r.told (mkRegimeMember r))
    (hLs : ENNReal.ofReal Ls ≤ bayesAsymRisk r.told (mkRegimeMember r) (syncWeights c)) :
    ENNReal.ofReal (p * (Ls + V))
      ≤ coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) C := by
  rw [ENNReal.ofReal_mul hp0]
  refine mul_le_mul' hp (ENNReal.ofReal_add_le.trans (add_le_add hLs (hst.trans ?_)))
  exact le_iSup₂_of_le (rf_dualPoint x wM) ⟨rfl, hadm⟩ le_rfl

/-- A dual point bounds the third coupled branch for coded solutions. -/
private theorem rf_codedBranch3_ge
    (hst : ENNReal.ofReal V ≤ coupledStage23ForParam r.told (mkRegimeMember r) c
      ((c.missed : ℝ) - coupledUnplMissWeight r.told c (1 / 1000) C ![-x, x])
      (1 / 1000) C (rf_dualPoint x wM))
    (hadm : (rf_dualPoint x wM).Admissible c (effMissedWeight r.told c C (1 / 1000)) c.missed
      (coupledUnplMissWeight r.told c (1 / 1000) C)) :
    ENNReal.ofReal V ≤ coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) C :=
  hst.trans (le_iSup₂_of_le (rf_dualPoint x wM) ⟨rfl, hadm⟩ le_rfl)

/-- The coupled branches lie below the universal coded floor, up to the discretization error. -/
private theorem rf_branches_sub_le_universal (hC : 0 ≤ C)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hfib : coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C (fun _ => 0)
      ≤ effMissedWeight r.told c C (1 / 1000)) :
    max (coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) C)
        (coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) C)
      - ENNReal.ofReal (bridgeRateErr r.told c C (1 / 1000))
      ≤ universalCodedFloor r.told (mkRegimeMember r) c (1 / 1000) C := by
  classical
  refine le_trans ?_ (universalCodedFallback_le_universalCodedFloor _ _ _ _ _)
  unfold universalCodedFallback
  rw [ite_eq_left (show 0 < 2 ∧ (0 : ℝ) ≤ 1 / 1000 ∧ (1 / 1000 : ℝ) < 1 by norm_num),
    ite_eq_left (show 0 ≤ C ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
      ∧ coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C (fun _ => 0)
        ≤ effMissedWeight r.told c C (1 / 1000) from ⟨hC, hpos, hfib⟩),
    ite_eq_left (show 0 ≤ C ∧ (0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) from ⟨hC, hpos⟩)]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  rcases le_total (coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) C)
      (coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) C) with h | h
  · rw [max_eq_right h]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact le_max_left _ _

/-- The coupled branches lie below the combined coded floor, up to its discretization error. -/
private theorem rf_branches_sub_le_combined (u : ℝ) :
    max (coupledCodedBranch2Floor r.told (mkRegimeMember r) c u C)
        (coupledCodedBranch3Floor r.told (mkRegimeMember r) c u C)
      - ENNReal.ofReal (bridgeRateErr r.told c (e2eLevelCap r.told (mkRegimeMember r) c C) u)
      ≤ coupledCodedE2ECombinedFloor r.told (mkRegimeMember r) c u C :=
  tsub_le_tsub_right ((le_max_right _ _).trans (le_max_left _ _)) _

end Branches

/-! ## Van Trees bounds on the Bayes asymmetry risk -/

section BetaVanTrees

private theorem rf_betaPDFReal_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ betaPDFReal a a x := by
  unfold betaPDFReal
  split_ifs with h
  · have hb : 0 < beta a a := beta_pos ha ha
    have h1 := Real.rpow_nonneg h.1.le (a - 1)
    have h2 := Real.rpow_nonneg (by linarith [h.2] : (0 : ℝ) ≤ 1 - x) (a - 1)
    positivity
  · exact le_rfl

/-- The normalising constant of the `Beta(n + 1, n + 1)` density. -/
private def rf_betaConst (n : ℕ) : ℝ := (beta ((n : ℝ) + 1) ((n : ℝ) + 1))⁻¹

private theorem rf_betaConst_pos (n : ℕ) : 0 < rf_betaConst n :=
  inv_pos.2 (beta_pos (by positivity) (by positivity))

/-- `x (1 - x)` on `(0, 1)`, and `0` elsewhere. -/
private def rf_bump (x : ℝ) : ℝ := max 0 (x * (1 - x))

private theorem rf_bump_nonneg (x : ℝ) : 0 ≤ rf_bump x := le_max_left _ _

private theorem rf_bump_le_one (x : ℝ) : rf_bump x ≤ 1 :=
  max_le zero_le_one (by nlinarith [sq_nonneg (x - 1 / 2)])

private theorem rf_bump_of_mem {x : ℝ} (h : x ∈ Set.Ioo (0 : ℝ) 1) : rf_bump x = x * (1 - x) :=
  max_eq_right (mul_pos h.1 (sub_pos.2 h.2)).le

private theorem rf_bump_of_notMem {x : ℝ} (h : x ∉ Set.Ioo (0 : ℝ) 1) : rf_bump x = 0 := by
  refine max_eq_left ?_
  by_cases h0 : 0 < x
  · have h1 : 1 ≤ x := not_lt.1 fun h' => h ⟨h0, h'⟩
    nlinarith
  · nlinarith [not_lt.1 h0]

private theorem rf_continuous_bump : Continuous rf_bump := by
  unfold rf_bump
  fun_prop

private theorem rf_abs_one_sub_le {x : ℝ} (h : x ∈ Set.Ioo (0 : ℝ) 1) : |1 - 2 * x| ≤ 1 :=
  abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem rf_betaPDFReal_eq {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x = rf_betaConst n * rf_bump x ^ n := by
  unfold betaPDFReal rf_betaConst
  split_ifs with h
  · rw [rf_bump_of_mem h, add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast, mul_pow,
      one_div]
    ring
  · rw [rf_bump_of_notMem h, zero_pow hn, mul_zero]

/-- The factor of one edge in the test function of the Van Trees bound: the edge's weight
`(x (1 - x))^g`, or its logarithmic derivative against the `Beta(n + 1, n + 1)` density. -/
private def rf_edgeFun (n g : ℕ) (score : Prop) [Decidable score] (x : ℝ) : ℝ :=
  if score then ((n : ℝ) + g) * (1 - 2 * x) * (rf_bump x ^ g / rf_bump x) else rf_bump x ^ g

private theorem rf_measurable_edgeFun (n g : ℕ) (b : Prop) [Decidable b] :
    Measurable (rf_edgeFun n g b) := by
  have hm : Measurable rf_bump := rf_continuous_bump.measurable
  unfold rf_edgeFun
  split_ifs
  · exact (measurable_const.mul (by fun_prop)).mul ((hm.pow_const g).div hm)
  · exact hm.pow_const g

/-- The weighted density of one edge, and its derivative. -/
private theorem rf_pdf_mul_edgeFun {n : ℕ} (g : ℕ) (hn : 2 ≤ n) (b : Prop) [Decidable b] (x : ℝ) :
    betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x * rf_edgeFun n g b x
      = if b then rf_betaConst n * (((n + g : ℕ) : ℝ) * rf_bump x ^ (n + g - 1) * (1 - 2 * x))
        else rf_betaConst n * rf_bump x ^ (n + g) := by
  rw [rf_betaPDFReal_eq (by omega)]
  unfold rf_edgeFun
  split_ifs
  · by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · have hP : rf_bump x ≠ 0 := by
        rw [rf_bump_of_mem h]
        exact (mul_pos h.1 (sub_pos.2 h.2)).ne'
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [show k + 1 + g - 1 = k + g by omega, pow_succ, pow_add]
      push_cast
      field_simp
    · rw [rf_bump_of_notMem h, zero_pow (show n ≠ 0 by omega),
        zero_pow (show n + g - 1 ≠ 0 by omega)]
      ring
  · rw [pow_add, mul_assoc]

private theorem rf_abs_pdf_mul_edgeFun_le {n g : ℕ} (hn : 2 ≤ n) (b₁ b₂ : Prop) [Decidable b₁]
    [Decidable b₂] (x : ℝ) :
    |betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x * (rf_edgeFun n g b₁ x * rf_edgeFun n g b₂ x)|
      ≤ rf_betaConst n * ((n : ℝ) + g) ^ 2 := by
  have hc := (rf_betaConst_pos n).le
  have hng : (1 : ℝ) ≤ (n : ℝ) + g := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) g]
  have hng2 : (n : ℝ) + g ≤ ((n : ℝ) + g) ^ 2 := by nlinarith
  by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
  · have hP0 : 0 < rf_bump x := by
      rw [rf_bump_of_mem h]
      exact mul_pos h.1 (sub_pos.2 h.2)
    have hP1 := rf_bump_le_one x
    have hpow : ∀ k : ℕ, |rf_bump x ^ k| ≤ 1 := fun k => by
      rw [abs_of_nonneg (pow_nonneg hP0.le k)]
      exact pow_le_one₀ hP0.le hP1
    have hx := rf_abs_one_sub_le h
    have hfac : ∀ (b : Prop) [Decidable b], rf_bump x * |rf_edgeFun n g b x| ≤ (n : ℝ) + g :=
      fun b _ => by
        unfold rf_edgeFun
        split_ifs
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos hP0,
            abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) + g)]
          calc rf_bump x * (((n : ℝ) + g) * |1 - 2 * x| * (|rf_bump x ^ g| / rf_bump x))
              = ((n : ℝ) + g) * (|1 - 2 * x| * |rf_bump x ^ g|) := by field_simp
            _ ≤ ((n : ℝ) + g) * 1 := mul_le_mul_of_nonneg_left
                ((mul_le_of_le_one_left (abs_nonneg _) hx).trans (hpow g)) (by linarith)
            _ = (n : ℝ) + g := mul_one _
        · calc rf_bump x * |rf_bump x ^ g| ≤ 1 * 1 :=
                mul_le_mul hP1 (hpow g) (abs_nonneg _) zero_le_one
            _ ≤ (n : ℝ) + g := by rw [one_mul]; exact hng
    have hpdf : betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x
        = rf_betaConst n * rf_bump x ^ (n - 2) * (rf_bump x * rf_bump x) := by
      rw [rf_betaPDFReal_eq (by omega), mul_assoc, ← sq, ← pow_add, Nat.sub_add_cancel hn]
    rw [hpdf, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos hP0]
    calc rf_betaConst n * |rf_bump x ^ (n - 2)| * (rf_bump x * rf_bump x)
          * (|rf_edgeFun n g b₁ x| * |rf_edgeFun n g b₂ x|)
        = rf_betaConst n * |rf_bump x ^ (n - 2)| * ((rf_bump x * |rf_edgeFun n g b₁ x|)
          * (rf_bump x * |rf_edgeFun n g b₂ x|)) := by ring
      _ ≤ rf_betaConst n * 1 * (((n : ℝ) + g) * ((n : ℝ) + g)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow _) hc)
            (mul_le_mul (hfac b₁) (hfac b₂) (mul_nonneg hP0.le (abs_nonneg _)) (by linarith))
            (mul_nonneg (mul_nonneg hP0.le (abs_nonneg _)) (mul_nonneg hP0.le (abs_nonneg _)))
            (mul_nonneg hc zero_le_one)
      _ = rf_betaConst n * ((n : ℝ) + g) ^ 2 := by ring
  · rw [rf_betaPDFReal_eq (by omega), rf_bump_of_notMem h, zero_pow (by omega), mul_zero, zero_mul,
      abs_zero]
    exact mul_nonneg hc (sq_nonneg _)

private theorem rf_hasDerivAt_max_pow {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    HasDerivAt (fun t : ℝ => max 0 t ^ n) (n * max 0 y ^ (n - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_left hy.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with t ht
    rw [max_eq_left (le_of_lt ht), zero_pow (by omega)]
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ => |t|) ?_ ?_
    · have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
        exact abs_lt.2 ht
      filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
      have hpos : 0 < |t| := abs_pos.2 ht0
      have hmax : max 0 t ≤ |t| := max_le hpos.le (le_abs_self t)
      have hm0 : 0 ≤ max 0 t := le_max_left _ _
      rw [zero_add, max_self, zero_pow (by omega), sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_inv, abs_of_nonneg (pow_nonneg hm0 n), inv_mul_le_iff₀ hpos]
      calc max 0 t ^ n ≤ |t| ^ n := pow_le_pow_left₀ hm0 hmax n
        _ ≤ |t| ^ 2 := pow_le_pow_of_le_one hpos.le ht.le hn
        _ = |t| * |t| := sq _
    · have h : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 |0|) := continuous_abs.tendsto 0
      rw [abs_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  · rw [max_eq_right hy.le]
    refine (hasDerivAt_pow n y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [max_eq_right (le_of_lt ht)]

private theorem rf_hasDerivAt_bump_pow {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun t => rf_bump t ^ n) ((n : ℝ) * rf_bump x ^ (n - 1) * (1 - 2 * x)) x := by
  have hin : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
    have h := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (1 : ℝ))
    convert h using 1
    ring
  exact HasDerivAt.comp (h₂ := fun t : ℝ => max 0 t ^ n) (h := fun t : ℝ => t * (1 - t)) x
    (rf_hasDerivAt_max_pow hn (x * (1 - x))) hin

/-- The derivative of the weighted density of one edge is the density times its score factor. -/
private theorem rf_hasDerivAt_pdf_mul_edgeFun {n : ℕ} (g : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun t => betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) t * rf_edgeFun n g False t)
      (betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x * rf_edgeFun n g True x) x := by
  have hfun : (fun t => betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) t * rf_edgeFun n g False t)
      = fun t => rf_betaConst n * rf_bump t ^ (n + g) := funext fun t => by
    rw [rf_pdf_mul_edgeFun g hn False t, ite_eq_right not_false]
  rw [hfun, rf_pdf_mul_edgeFun g hn True x, ite_eq_left trivial]
  exact (rf_hasDerivAt_bump_pow (by omega) x).const_mul _

/-- `∫₀¹ (x (1 - x))^k` is the Beta function at `(k + 1, k + 1)`. -/
private theorem rf_integral_mul_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ k = beta ((k : ℝ) + 1) ((k : ℝ) + 1) := by
  have hb : 0 < beta ((k : ℝ) + 1) ((k : ℝ) + 1) := beta_pos (by positivity) (by positivity)
  have hcont : Continuous fun x : ℝ => (x * (1 - x)) ^ k := by fun_prop
  have hnn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (x * (1 - x)) ^ k := fun x hx =>
    pow_nonneg (mul_nonneg hx.1.le (sub_nonneg.2 hx.2.le)) k
  have hone := lintegral_betaPDF_eq_one (α := (k : ℝ) + 1) (β := (k : ℝ) + 1) (by positivity)
    (by positivity)
  have hpdf : ∀ x, betaPDF ((k : ℝ) + 1) ((k : ℝ) + 1) x
      = ENNReal.ofReal (beta ((k : ℝ) + 1) ((k : ℝ) + 1))⁻¹
        * (Set.Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((x * (1 - x)) ^ k)) x := by
    intro x
    unfold betaPDF betaPDFReal
    by_cases h : 0 < x ∧ x < 1
    · rw [ite_eq_left h, Set.indicator_of_mem (by exact h), ← ENNReal.ofReal_mul
        (inv_nonneg.2 hb.le), add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast, mul_pow,
        one_div, mul_assoc]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by exact h), ENNReal.ofReal_zero, mul_zero]
  simp_rw [hpdf] at hone
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hb.le), ENNReal.ofReal_eq_one, inv_mul_eq_div,
    div_eq_one_iff_eq hb.ne'] at hone
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hone]

/-- Integrals against a `Beta(n + 1, n + 1)` law as integrals over `(0, 1)`. -/
private theorem rf_integral_betaMeasure (n : ℕ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1))
      = ∫ x in (0 : ℝ)..1, betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x * φ x := by
  have hpdf_m : Measurable (betaPDF ((n : ℝ) + 1) ((n : ℝ) + 1)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hpdf_m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (betaPDF ((n : ℝ) + 1) ((n : ℝ) + 1) x).toReal • φ x)
      = fun x => betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x * φ x := funext fun x => by
    rw [betaPDF, ENNReal.toReal_ofReal (rf_betaPDFReal_nonneg (by positivity) x), smul_eq_mul]
  have hzero : ∀ x ∉ Set.Ioc (0 : ℝ) 1,
      betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x * φ x = 0 := fun x hx => by
    unfold betaPDFReal
    rw [ite_eq_right (fun h => hx ⟨h.1, h.2.le⟩), zero_mul]
  rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private theorem rf_integrable_edgeFun_mul {n g : ℕ} (hn : 2 ≤ n) (b₁ b₂ : Prop) [Decidable b₁]
    [Decidable b₂] :
    Integrable (fun x => rf_edgeFun n g b₁ x * rf_edgeFun n g b₂ x)
      (betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1)) := by
  have hm : Measurable fun x => rf_edgeFun n g b₁ x * rf_edgeFun n g b₂ x :=
    (rf_measurable_edgeFun n g b₁).mul (rf_measurable_edgeFun n g b₂)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hpdf_m : Measurable (betaPDF ((n : ℝ) + 1) ((n : ℝ) + 1)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [HasFiniteIntegral, betaMeasure, lintegral_withDensity_eq_lintegral_mul volume hpdf_m hm.eNorm]
  have hle : ∀ x : ℝ, betaPDF ((n : ℝ) + 1) ((n : ℝ) + 1) x
        * ‖rf_edgeFun n g b₁ x * rf_edgeFun n g b₂ x‖ₑ
      ≤ (Set.Ioo (0 : ℝ) 1).indicator
        (fun _ => ENNReal.ofReal (rf_betaConst n * ((n : ℝ) + g) ^ 2)) x := fun x => by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, betaPDF,
        ← ENNReal.ofReal_mul (rf_betaPDFReal_nonneg (by positivity) x)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
        (rf_abs_pdf_mul_edgeFun_le hn b₁ b₂ x))
      rw [abs_mul (betaPDFReal _ _ _), abs_of_nonneg (rf_betaPDFReal_nonneg (by positivity) x)]
    · rw [Set.indicator_of_notMem hx]
      have h0 : betaPDF ((n : ℝ) + 1) ((n : ℝ) + 1) x = 0 := by
        unfold betaPDF betaPDFReal
        rw [ite_eq_right (fun h => hx ⟨h.1, h.2⟩), ENNReal.ofReal_zero]
      rw [h0, zero_mul]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem rf_integral_cross {n : ℕ} (g : ℕ) (hn : 2 ≤ n) :
    ∫ x, rf_edgeFun n g True x * rf_edgeFun n g False x
      ∂(betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1)) = 0 := by
  rw [rf_integral_betaMeasure]
  have hfun : ∀ x : ℝ, betaPDFReal ((n : ℝ) + 1) ((n : ℝ) + 1) x
        * (rf_edgeFun n g True x * rf_edgeFun n g False x)
      = rf_betaConst n * ((n : ℝ) + g) / ((n + 2 * g : ℕ) : ℝ)
        * (((n + 2 * g : ℕ) : ℝ) * rf_bump x ^ (n + 2 * g - 1) * (1 - 2 * x)) := fun x => by
    have hne : ((n + 2 * g : ℕ) : ℝ) ≠ 0 := by
      have : n + 2 * g ≠ 0 := by omega
      exact_mod_cast this
    rw [← mul_assoc, rf_pdf_mul_edgeFun g hn True x, ite_eq_left trivial]
    unfold rf_edgeFun
    rw [ite_eq_right not_false, show n + 2 * g - 1 = n + g - 1 + g by omega, pow_add]
    push_cast
    push_cast at hne
    field_simp
  simp_rw [hfun]
  have hcont : Continuous fun x : ℝ => ((n + 2 * g : ℕ) : ℝ) * rf_bump x ^ (n + 2 * g - 1)
      * (1 - 2 * x) := by
    have := rf_continuous_bump
    fun_prop
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => rf_hasDerivAt_bump_pow (n := n + 2 * g) (by omega) x)
    (hcont.intervalIntegrable 0 1), rf_bump_of_notMem (by simp), rf_bump_of_notMem (by simp),
    sub_self, mul_zero]

/-- The moments of `x (1 - x)` under a `Beta(n + 1, n + 1)` law, as ratios of Beta functions. -/
private theorem rf_integral_bump_pow (n k : ℕ) (hn : n ≠ 0) :
    ∫ x, rf_bump x ^ k ∂(betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1))
      = rf_betaConst n * beta (((n + k : ℕ) : ℝ) + 1) (((n + k : ℕ) : ℝ) + 1) := by
  rw [rf_integral_betaMeasure, ← rf_integral_mul_pow, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hP : rf_bump x = x * (1 - x) :=
    max_eq_right (mul_nonneg hx.1 (sub_nonneg.2 hx.2))
  rw [rf_betaPDFReal_eq hn, hP, mul_assoc, ← pow_add]

/-- Successive Beta functions on the diagonal. -/
private theorem rf_beta_succ (k : ℕ) :
    beta ((k : ℝ) + 1) ((k : ℝ) + 1)
      = beta (((k + 1 : ℕ) : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1) * (2 * (2 * k + 3) / (k + 1)) := by
  have hG : ∀ j : ℕ, Real.Gamma ((j : ℝ) + 1) = j.factorial := Real.Gamma_nat_eq_factorial
  have hG2 : ∀ j : ℕ, Real.Gamma ((j : ℝ) + 1 + ((j : ℝ) + 1)) = (2 * j + 1).factorial :=
    fun j => by
      rw [← Real.Gamma_nat_eq_factorial]
      congr 1
      push_cast
      ring
  unfold beta
  rw [hG, hG, hG2, hG2, show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
    Nat.factorial_succ ((2 * k + 1) + 1), Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  push_cast
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem rf_betaConst_mul_beta_one (n : ℕ) :
    rf_betaConst n * beta (((n + 1 : ℕ) : ℝ) + 1) (((n + 1 : ℕ) : ℝ) + 1)
      = ((n : ℝ) + 1) / (2 * (2 * n + 3)) := by
  have h : beta (((n + 1 : ℕ) : ℝ) + 1) (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (beta_pos (by positivity) (by positivity)).ne'
  unfold rf_betaConst
  rw [rf_beta_succ n]
  field_simp

private theorem rf_betaConst_mul_beta_two (n : ℕ) :
    rf_betaConst n * beta (((n + 2 : ℕ) : ℝ) + 1) (((n + 2 : ℕ) : ℝ) + 1)
      = ((n : ℝ) + 1) * (n + 2) / (4 * (2 * n + 3) * (2 * n + 5)) := by
  have h : beta (((n + 1 + 1 : ℕ) : ℝ) + 1) (((n + 1 + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (beta_pos (by positivity) (by positivity)).ne'
  unfold rf_betaConst
  rw [rf_beta_succ n, rf_beta_succ (n + 1)]
  push_cast at h ⊢
  field_simp
  ring_nf

/-- Mean of the weight `(x (1 - x))^g` of an edge under its `Beta(n + 1, n + 1)` law, for
`g ≤ 1`. -/
private def rf_weightMean (n g : ℕ) : ℝ := if g = 0 then 1 else ((n : ℝ) + 1) / (2 * (2 * n + 3))

/-- Mean square of the weight of an edge, for `g ≤ 1`. -/
private def rf_weightSq (n g : ℕ) : ℝ :=
  if g = 0 then 1 else ((n : ℝ) + 1) * (n + 2) / (4 * (2 * n + 3) * (2 * n + 5))

/-- Mean square of the score factor of an edge, for `g ≤ 1`: the Fisher information of the location
of the Beta law for `g = 0`, and a bounded polynomial for `g = 1`. -/
private def rf_scoreSq (n g : ℕ) : ℝ :=
  if g = 0 then 4 * n * (2 * n + 1) / (n - 1) else ((n : ℝ) + 1) ^ 2 / (2 * n + 3)

private theorem rf_integral_weight {n g : ℕ} (hn : 2 ≤ n) (hg : g ≤ 1) :
    ∫ x, rf_edgeFun n g False x ∂(betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1)) = rf_weightMean n g := by
  have hfun : rf_edgeFun n g False = fun x => rf_bump x ^ g := funext fun x => by
    unfold rf_edgeFun
    rw [ite_eq_right not_false]
  rw [hfun, rf_integral_bump_pow n g (by omega)]
  unfold rf_weightMean
  interval_cases g
  · rw [ite_eq_left rfl, add_zero]
    exact inv_mul_cancel₀ (beta_pos (by positivity) (by positivity)).ne'
  · rw [ite_eq_right one_ne_zero, rf_betaConst_mul_beta_one]

private theorem rf_integral_weight_sq {n g : ℕ} (hn : 2 ≤ n) (hg : g ≤ 1) :
    ∫ x, rf_edgeFun n g False x * rf_edgeFun n g False x
      ∂(betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1)) = rf_weightSq n g := by
  have hfun : (fun x => rf_edgeFun n g False x * rf_edgeFun n g False x)
      = fun x => rf_bump x ^ (2 * g) := funext fun x => by
    unfold rf_edgeFun
    rw [ite_eq_right not_false, ← pow_add, two_mul]
  rw [hfun, rf_integral_bump_pow n (2 * g) (by omega)]
  unfold rf_weightSq
  interval_cases g
  · rw [ite_eq_left rfl, mul_zero, add_zero]
    exact inv_mul_cancel₀ (beta_pos (by positivity) (by positivity)).ne'
  · rw [ite_eq_right one_ne_zero, mul_one, rf_betaConst_mul_beta_two]

private theorem rf_integral_score_sq {n g : ℕ} (hn : 2 ≤ n) (hg : g ≤ 1) :
    ∫ x, rf_edgeFun n g True x * rf_edgeFun n g True x
      ∂(betaMeasure ((n : ℝ) + 1) ((n : ℝ) + 1)) = rf_scoreSq n g := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [rf_integral_betaMeasure]
  have hfun : ∀ x ∈ Set.Ioo (0 : ℝ) 1, betaPDFReal (((k + 2 : ℕ) : ℝ) + 1)
        (((k + 2 : ℕ) : ℝ) + 1) x * (rf_edgeFun (k + 2) g True x * rf_edgeFun (k + 2) g True x)
      = rf_betaConst (k + 2) * (((k + 2 : ℕ) : ℝ) + g) ^ 2
        * ((x * (1 - x)) ^ (k + 2 * g) - 4 * (x * (1 - x)) ^ (k + 2 * g + 1)) := fun x hx => by
    have hP := rf_bump_of_mem hx
    have hP0 : x * (1 - x) ≠ 0 := (mul_pos hx.1 (sub_pos.2 hx.2)).ne'
    rw [rf_betaPDFReal_eq (by omega)]
    unfold rf_edgeFun
    have hpow : (x * (1 - x)) ^ (k + 2 * g) - 4 * (x * (1 - x)) ^ (k + 2 * g + 1)
        = (x * (1 - x)) ^ k * ((x * (1 - x)) ^ g * (x * (1 - x)) ^ g) * (1 - 2 * x) ^ 2 := by
      rw [pow_succ, pow_add, two_mul, pow_add]
      ring
    rw [ite_eq_left trivial, hP, hpow]
    rw [show (x * (1 - x)) ^ (k + 2) = (x * (1 - x)) ^ k * (x * (1 - x)) ^ 2 from pow_add _ _ _]
    generalize hy : x * (1 - x) = y at *
    field_simp
  have hint : ∫ x in (0 : ℝ)..1, betaPDFReal (((k + 2 : ℕ) : ℝ) + 1) (((k + 2 : ℕ) : ℝ) + 1) x
        * (rf_edgeFun (k + 2) g True x * rf_edgeFun (k + 2) g True x)
      = ∫ x in (0 : ℝ)..1, rf_betaConst (k + 2) * (((k + 2 : ℕ) : ℝ) + g) ^ 2
        * ((x * (1 - x)) ^ (k + 2 * g) - 4 * (x * (1 - x)) ^ (k + 2 * g + 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hfun
  rw [hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => (x * (1 - x)) ^ (k + 2 * g)).intervalIntegrable 0 1)
      ((by fun_prop :
        Continuous fun x : ℝ => 4 * (x * (1 - x)) ^ (k + 2 * g + 1)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, rf_integral_mul_pow, rf_integral_mul_pow]
  unfold rf_scoreSq
  have hk1 : ((k + 2 : ℕ) : ℝ) - 1 ≠ 0 := by
    push_cast
    have := Nat.cast_nonneg (α := ℝ) k
    exact ne_of_gt (by linarith)
  have hb : beta (((k + 2 : ℕ) : ℝ) + 1) (((k + 2 : ℕ) : ℝ) + 1) ≠ 0 :=
    (beta_pos (by positivity) (by positivity)).ne'
  have hb1 : beta (((k + 2 + 1 : ℕ) : ℝ) + 1) (((k + 2 + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (beta_pos (by positivity) (by positivity)).ne'
  interval_cases g
  · rw [ite_eq_left rfl, mul_zero, add_zero, rf_beta_succ k, rf_beta_succ (k + 1)]
    unfold rf_betaConst
    push_cast at hb hk1 ⊢
    field_simp
    ring_nf
  · rw [ite_eq_right one_ne_zero, mul_one]
    unfold rf_betaConst
    rw [rf_beta_succ (k + 2)]
    push_cast at hb1 ⊢
    field_simp
    ring_nf

private theorem rf_edgeFun_congr (n g : ℕ) {b b' : Prop} [Decidable b] [Decidable b']
    (h : b ↔ b') : rf_edgeFun n g b = rf_edgeFun n g b' := by
  funext x
  unfold rf_edgeFun
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left (h.1 hb)]
  · rw [ite_eq_right hb, ite_eq_right fun h' => hb (h.2 h')]

/-- The weight of the splits of the three edges. -/
private def rf_graphWeight (n g : Edge (Fin 3) → ℕ) (s : Edge (Fin 3) → ℝ) : ℝ :=
  ∏ z, rf_edgeFun (n z) (g z) False (s z)

/-- The test function of the Van Trees bound: the logarithmic derivative of the weighted density of
the splits along the direction `α`. -/
private def rf_graphScore (n g : Edge (Fin 3) → ℕ) (α s : Edge (Fin 3) → ℝ) : ℝ :=
  ∑ z, α z * ∏ z', rf_edgeFun (n z') (g z') (z' = z) (s z')

private theorem rf_measurable_graphWeight (n g : Edge (Fin 3) → ℕ) :
    Measurable (rf_graphWeight n g) :=
  Finset.measurable_prod _ fun z _ =>
    (rf_measurable_edgeFun (n z) (g z) False).comp (measurable_pi_apply z)

private theorem rf_measurable_graphScore (n g : Edge (Fin 3) → ℕ) (α : Edge (Fin 3) → ℝ) :
    Measurable (rf_graphScore n g α) :=
  Finset.measurable_sum _ fun z _ => measurable_const.mul (Finset.measurable_prod _ fun z' _ =>
    (rf_measurable_edgeFun (n z') (g z') (z' = z)).comp (measurable_pi_apply z'))

private theorem rf_graphWeight_nonneg (n g : Edge (Fin 3) → ℕ) (s : Edge (Fin 3) → ℝ) :
    0 ≤ rf_graphWeight n g s :=
  Finset.prod_nonneg fun z _ => by
    unfold rf_edgeFun
    rw [ite_eq_right not_false]
    exact pow_nonneg (rf_bump_nonneg _) _

private theorem rf_graphScore_sq (n g : Edge (Fin 3) → ℕ) (α s : Edge (Fin 3) → ℝ) :
    rf_graphScore n g α s ^ 2 = ∑ z₁, ∑ z₂, α z₁ * α z₂
      * ∏ z', rf_edgeFun (n z') (g z') (z' = z₁) (s z')
        * rf_edgeFun (n z') (g z') (z' = z₂) (s z') := by
  unfold rf_graphScore
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

section Prior

variable {m : Told (Fin 3) 2} {n g : Edge (Fin 3) → ℕ} (hn : ∀ z, 2 ≤ n z) (hg : ∀ z, g z ≤ 1)
  (hshape : ∀ z, m.edgeShape z = (n z : ℝ) + 1)
include hn hg hshape

/-- The mean of the weight of the splits. -/
private theorem rf_lintegral_graphWeight :
    ∫⁻ s, ENNReal.ofReal (rf_graphWeight n g s) ∂(splitPrior m)
      = ENNReal.ofReal (∏ z, rf_weightMean (n z) (g z)) := by
  have _ : ∀ z : Edge (Fin 3), IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  have hint : ∀ z, Integrable (rf_edgeFun (n z) (g z) False)
      (betaMeasure (m.edgeShape z) (m.edgeShape z)) := fun z => by
    refine Integrable.of_bound (rf_measurable_edgeFun _ _ _).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    unfold rf_edgeFun
    rw [ite_eq_right not_false, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (rf_bump_nonneg x) _)]
    exact pow_le_one₀ (rf_bump_nonneg x) (rf_bump_le_one x)
  have hI : Integrable (rf_graphWeight n g) (splitPrior m) := Integrable.fintype_prod hint
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (rf_graphWeight_nonneg n g))]
  congr 1
  unfold rf_graphWeight splitPrior
  rw [integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [hshape z, rf_integral_weight (hn z) (hg z)]

/-- The mean square of the test function: the edges are independent, so the mixed terms vanish. -/
private theorem rf_lintegral_graphScore_sq (α : Edge (Fin 3) → ℝ) :
    ∫⁻ s, ENNReal.ofReal (rf_graphScore n g α s ^ 2) ∂(splitPrior m)
      = ENNReal.ofReal (∑ z, α z ^ 2 * ∏ z', if z' = z then rf_scoreSq (n z') (g z')
          else rf_weightSq (n z') (g z')) := by
  have _ : ∀ z : Edge (Fin 3), IsProbabilityMeasure (betaMeasure (m.edgeShape z) (m.edgeShape z)) :=
    fun z => isProbabilityMeasureBeta (m.edgeShape_pos z) (m.edgeShape_pos z)
  have hint : ∀ z₁ z₂ z' : Edge (Fin 3), Integrable (fun x => rf_edgeFun (n z') (g z') (z' = z₁) x
      * rf_edgeFun (n z') (g z') (z' = z₂) x) (betaMeasure (m.edgeShape z') (m.edgeShape z')) :=
    fun z₁ z₂ z' => by
      rw [hshape z']
      exact rf_integrable_edgeFun_mul (hn z') _ _
  have hterm : ∀ z₁ z₂ : Edge (Fin 3), Integrable (fun s : Edge (Fin 3) → ℝ => α z₁ * α z₂
      * ∏ z', rf_edgeFun (n z') (g z') (z' = z₁) (s z')
        * rf_edgeFun (n z') (g z') (z' = z₂) (s z')) (splitPrior m) := fun z₁ z₂ =>
    (Integrable.fintype_prod (hint z₁ z₂)).const_mul _
  have hsq : Integrable (fun s => rf_graphScore n g α s ^ 2) (splitPrior m) := by
    simp_rw [rf_graphScore_sq]
    exact integrable_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ => hterm z₁ z₂
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  simp_rw [rf_graphScore_sq]
  rw [integral_finsetSum _ fun z₁ _ => integrable_finsetSum _ fun z₂ _ => hterm z₁ z₂]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [integral_finsetSum _ fun z₂ _ => hterm z₁ z₂, Finset.sum_eq_single z₁]
  · rw [integral_const_mul, splitPrior, integral_fintype_prod_eq_prod (f := fun z' x =>
      rf_edgeFun (n z') (g z') (z' = z₁) x * rf_edgeFun (n z') (g z') (z' = z₁) x), ← sq]
    congr 1
    refine Finset.prod_congr rfl fun z' _ => ?_
    rw [hshape z']
    split_ifs with h
    · rw [rf_edgeFun_congr (n z') (g z') (iff_true_intro h)]
      exact rf_integral_score_sq (hn z') (hg z')
    · rw [rf_edgeFun_congr (n z') (g z') (iff_false_intro h)]
      exact rf_integral_weight_sq (hn z') (hg z')
  · intro z₂ _ hne
    rw [integral_const_mul, splitPrior, integral_fintype_prod_eq_prod (f := fun z' x =>
      rf_edgeFun (n z') (g z') (z' = z₁) x * rf_edgeFun (n z') (g z') (z' = z₂) x),
      Finset.prod_eq_zero (Finset.mem_univ z₁), mul_zero]
    rw [hshape z₁, rf_edgeFun_congr (n z₁) (g z₁) (iff_true_intro rfl),
      rf_edgeFun_congr (n z₁) (g z₁) (iff_false_intro hne.symm)]
    exact rf_integral_cross (g z₁) (hn z₁)
  · exact fun h => absurd (Finset.mem_univ z₁) h

end Prior

private def rf_edgeAlpha {m : Told (Fin 3) 2} (f : Member m) (hm0 : m.sender = 0)
    (v₁ v₂ : ℝ) (z : Edge (Fin 3)) : ℝ :=
  let h1 : NonSender m := ⟨1, by rw [hm0]; decide⟩
  let v : NonSender m → ℝ := fun h => if h = h1 then v₁ else v₂
  (extendDelta m v (GenerativeWorld.refOrientation (Fin 3) z).1.2
    - extendDelta m v (GenerativeWorld.refOrientation (Fin 3) z).1.1)
    / f.roundTrip (GenerativeWorld.refOrientation (Fin 3) z).1.1
      (GenerativeWorld.refOrientation (Fin 3) z).1.2

private theorem rf_nonSender_shear_lintegral {m : Told (Fin 3) 2} (hm0 : m.sender = 0)
    {v₁ v₂ : ℝ} (hv : v₁ - v₂ = 1) {F : (NonSender m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let h1 : NonSender m := ⟨1, by rw [hm0]; decide⟩
    let shear : ℝ → ℝ → NonSender m → ℝ := fun u t h => if h = h1 then u + v₁ * t else u + v₂ * t
    ∫⁻ u, ∫⁻ t, F (shear u t) ∂volume ∂volume = ∫⁻ δ, F δ ∂volume := by
  intro h1 shear
  let h2 : NonSender m := ⟨2, by rw [hm0]; decide⟩
  have h12 : h1 ≠ h2 := fun h =>
    absurd (show (1 : Fin 3) = 2 from congrArg Subtype.val h) (by decide)
  have hcases : ∀ h : NonSender m, h = h1 ∨ h = h2 := fun ⟨x, hx⟩ => by
    rw [hm0] at hx; fin_cases x
    · exact absurd rfl hx
    · exact Or.inl rfl
    · exact Or.inr rfl
  let mkD : ℝ × ℝ → NonSender m → ℝ := fun p h => if h = h1 then p.1 else p.2
  have hmkD_m : Measurable mkD := measurable_pi_iff.mpr fun h => by
    by_cases hh : h = h1 <;> simp [mkD, hh, measurable_fst, measurable_snd]
  have huniv : (Finset.univ : Finset (NonSender m)) = {h1, h2} := by
    ext h; simp [hcases h]
  have hmkD_mp : MeasurePreserving mkD (volume.prod volume) volume := by
    refine ⟨hmkD_m, (Measure.pi_eq fun t ht => ?_).symm⟩
    rw [Measure.map_apply hmkD_m (MeasurableSet.univ_pi ht)]
    have hpre : mkD ⁻¹' Set.univ.pi t = t h1 ×ˢ t h2 := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mkD]
      constructor
      · intro hp; exact ⟨by simpa using hp h1, by simpa [h12.symm] using hp h2⟩
      · rintro ⟨hx, hy⟩ h
        rcases hcases h with rfl | rfl
        · simpa using hx
        · simpa [h12.symm] using hy
    rw [hpre, Measure.prod_prod, huniv, Finset.prod_pair h12]
  have hmkD_emb : MeasurableEmbedding mkD :=
    (MeasurableEquiv.mk ⟨mkD, fun δ => (δ h1, δ h2),
      fun ⟨x, y⟩ => by simp [mkD, h12.symm],
      fun δ => funext fun h => by rcases hcases h with rfl | rfl <;> simp [mkD, h12.symm]⟩
      hmkD_m ((measurable_pi_apply h1).prodMk (measurable_pi_apply h2))).measurableEmbedding
  let G : ℝ × ℝ → ℝ≥0∞ := F ∘ mkD
  have hG_m : Measurable G := hF.comp hmkD_m
  have hsh_eq : ∀ u t, F (shear u t) = G (u + v₁ * t, u + v₁ * t - t) := fun u t => by
    change F (shear u t) = F (mkD (u + v₁ * t, u + v₁ * t - t))
    congr 1; funext h; dsimp only [shear, mkD]
    split_ifs
    · rfl
    · linear_combination -t * hv
  simp_rw [hsh_eq]
  have hmeas1 : Measurable fun p : ℝ × ℝ => G (p.1 + v₁ * p.2, p.1 + v₁ * p.2 - p.2) :=
    hG_m.comp ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk
      ((measurable_fst.add (measurable_const.mul measurable_snd)).sub measurable_snd))
  have hmeas2 : Measurable fun p : ℝ × ℝ => G (p.2, p.2 - p.1) :=
    hG_m.comp (measurable_snd.prodMk (measurable_snd.sub measurable_fst))
  calc ∫⁻ u, ∫⁻ t, G (u + v₁ * t, u + v₁ * t - t) ∂volume ∂volume
      = ∫⁻ t, ∫⁻ u, G (u + v₁ * t, u + v₁ * t - t) ∂volume ∂volume :=
        lintegral_lintegral_swap hmeas1.aemeasurable
    _ = ∫⁻ t, ∫⁻ x, G (x, x - t) ∂volume ∂volume := by
        refine lintegral_congr fun t => ?_
        exact (measurePreserving_add_right (volume : Measure ℝ) (v₁ * t)).lintegral_comp_emb
          (measurableEmbedding_addRight (v₁ * t)) (fun x => G (x, x - t))
    _ = ∫⁻ x, ∫⁻ t, G (x, x - t) ∂volume ∂volume :=
        lintegral_lintegral_swap hmeas2.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, G (x, y) ∂volume ∂volume := by
        refine lintegral_congr fun x => ?_
        exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).lintegral_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => G (x, y))
    _ = ∫⁻ p : ℝ × ℝ, G p ∂(volume.prod volume) := (lintegral_prod G hG_m.aemeasurable).symm
    _ = ∫⁻ δ, F δ ∂volume := hmkD_mp.lintegral_comp_emb hmkD_emb F

/-- The weighted density of the splits along a line times the test function is the sum, over the
edges, of the derivative of one factor times the others. -/
private theorem rf_prod_mul_graphScore (n g : Edge (Fin 3) → ℕ) (α s p : Edge (Fin 3) → ℝ) :
    (∏ z, p z) * rf_graphScore n g α s
      = ∑ z, (∏ z' ∈ Finset.univ.erase z, p z' * rf_edgeFun (n z') (g z') False (s z'))
        * (α z * (p z * rf_edgeFun (n z) (g z) True (s z))) := by
  unfold rf_graphScore
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h₁ : ∏ z', rf_edgeFun (n z') (g z') (z' = z) (s z')
      = (∏ z' ∈ Finset.univ.erase z, rf_edgeFun (n z') (g z') False (s z'))
        * rf_edgeFun (n z) (g z) True (s z) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ z),
      rf_edgeFun_congr (n z) (g z) (iff_true_intro (Eq.refl z))]
    congr 1
    refine Finset.prod_congr rfl fun z' hz' => ?_
    rw [rf_edgeFun_congr (n z') (g z') (iff_false_intro (Finset.ne_of_mem_erase hz'))]
  rw [h₁, ← Finset.prod_erase_mul _ _ (Finset.mem_univ z), Finset.prod_mul_distrib]
  ring

/-- The splits along a line: the density, the weighted density and the test function. -/
private theorem rf_line_regular {n : Edge (Fin 3) → ℕ} (g : Edge (Fin 3) → ℕ) (hn : ∀ z, 2 ≤ n z)
    (a α : Edge (Fin 3) → ℝ) :
    let x : ℝ → Edge (Fin 3) → ℝ := fun t z => a z + α z * t
    let w : ℝ → ℝ := fun t => ∏ z, betaPDFReal ((n z : ℝ) + 1) ((n z : ℝ) + 1) (x t z)
    Continuous w ∧ Continuous (fun t => w t * rf_graphWeight n g (x t))
      ∧ Continuous (fun t => w t * rf_graphScore n g α (x t))
      ∧ ∀ t, HasDerivAt (fun t => w t * rf_graphWeight n g (x t))
          (w t * rf_graphScore n g α (x t)) t := by
  intro x w
  let p : Edge (Fin 3) → ℝ → ℝ := fun z t => betaPDFReal ((n z : ℝ) + 1) ((n z : ℝ) + 1) (x t z)
  let k : Edge (Fin 3) → ℝ → ℝ := fun z t => p z t * rf_edgeFun (n z) (g z) False (x t z)
  have hx : ∀ z, Continuous fun t => x t z := fun z => by fun_prop
  have hW : (fun t => w t * rf_graphWeight n g (x t)) = fun t => ∏ z, k z t :=
    funext fun t => Finset.prod_mul_distrib.symm
  have hk : ∀ z, k z = fun t => rf_betaConst (n z) * rf_bump (x t z) ^ (n z + g z) := fun z =>
    funext fun t => by
      dsimp only [k, p]
      rw [rf_pdf_mul_edgeFun (g z) (hn z) False, ite_eq_right not_false]
  have hk_cont : ∀ z, Continuous (k z) := fun z => by
    rw [hk z]
    exact continuous_const.mul ((rf_continuous_bump.comp (hx z)).pow _)
  have hk_deriv : ∀ z t,
      HasDerivAt (k z) (α z * (p z t * rf_edgeFun (n z) (g z) True (x t z))) t := fun z t => by
    have hlin : HasDerivAt (fun t => a z + α z * t) (α z) t := by
      simpa using ((hasDerivAt_id' t).const_mul (α z)).const_add (a z)
    have hd := (rf_hasDerivAt_pdf_mul_edgeFun (g z) (hn z) (x t z)).comp t hlin
    rw [mul_comm]
    exact hd
  have hψ : ∀ t, w t * rf_graphScore n g α (x t) = ∑ z, (∏ z' ∈ Finset.univ.erase z, k z' t)
      * (α z * (p z t * rf_edgeFun (n z) (g z) True (x t z))) := fun t =>
    rf_prod_mul_graphScore n g α (x t) fun z => p z t
  have hscore : ∀ z, Continuous fun t => p z t * rf_edgeFun (n z) (g z) True (x t z) := fun z => by
    have heq : (fun t => p z t * rf_edgeFun (n z) (g z) True (x t z)) = fun t =>
        rf_betaConst (n z) * (((n z + g z : ℕ) : ℝ) * rf_bump (x t z) ^ (n z + g z - 1)
          * (1 - 2 * x t z)) := funext fun t => by
      dsimp only [p]
      rw [rf_pdf_mul_edgeFun (g z) (hn z) True, ite_eq_left trivial]
    rw [heq]
    exact continuous_const.mul ((continuous_const.mul ((rf_continuous_bump.comp (hx z)).pow _)).mul
      (continuous_const.sub (continuous_const.mul (hx z))))
  refine ⟨continuous_finsetProd _ fun z _ => ?_, ?_, ?_, fun t => ?_⟩
  · have heq : (fun t => betaPDFReal ((n z : ℝ) + 1) ((n z : ℝ) + 1) (x t z))
        = fun t => rf_betaConst (n z) * rf_bump (x t z) ^ n z := funext fun t =>
      rf_betaPDFReal_eq (by have := hn z; omega) _
    rw [heq]
    exact continuous_const.mul ((rf_continuous_bump.comp (hx z)).pow _)
  · rw [hW]
    exact continuous_finsetProd _ fun z _ => hk_cont z
  · simp_rw [hψ]
    exact continuous_finsetSum _ fun z _ => (continuous_finsetProd _ fun z' _ => hk_cont z').mul
      (continuous_const.mul (hscore z))
  · rw [hW, hψ t]
    exact HasDerivAt.fun_finsetProd (u := Finset.univ) fun z _ => hk_deriv z t

private theorem rf_abs_density_mul_score_sq_le {n : Edge (Fin 3) → ℕ} (g : Edge (Fin 3) → ℕ)
    (hn : ∀ z, 2 ≤ n z) (α s : Edge (Fin 3) → ℝ) :
    |(∏ z, betaPDFReal ((n z : ℝ) + 1) ((n z : ℝ) + 1) (s z)) * rf_graphScore n g α s ^ 2|
      ≤ ∑ z₁, ∑ z₂, |α z₁ * α z₂| * ∏ z', rf_betaConst (n z') * ((n z' : ℝ) + g z') ^ 2 := by
  rw [rf_graphScore_sq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z₁ _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z₂ _ => ?_)
  rw [mul_left_comm, ← Finset.prod_mul_distrib, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun z' _ => rf_abs_pdf_mul_edgeFun_le (hn z') _ _ _) (abs_nonneg _)

/-- The integral of a nonnegative function that vanishes outside `(-M, M)`. -/
private theorem rf_ofReal_intervalIntegral {φ : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hφ : ∀ t, 0 ≤ φ t)
    (hout : ∀ t, M ≤ |t| → φ t = 0) (hI : IntervalIntegrable φ volume (-M) M) :
    ENNReal.ofReal (∫ t in (-M)..M, φ t) = ∫⁻ t, ENNReal.ofReal (φ t) ∂volume := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hI)
      (Eventually.of_forall hφ)]
  refine setLIntegral_eq_of_support_subset fun t ht => ?_
  by_contra hnot
  refine ht ?_
  rw [ENNReal.ofReal_eq_zero]
  by_cases h1 : M ≤ |t|
  · exact (hout t h1).le
  · have hlt := abs_lt.mp (not_le.mp h1)
    exact absurd ⟨hlt.1, hlt.2.le⟩ hnot

/-- **The weighted Van Trees inequality along a line** on which the density of the splits vanishes
outside `(-M, M)`. -/
private theorem rf_line_vanTrees_real {n : Edge (Fin 3) → ℕ} (g : Edge (Fin 3) → ℕ)
    (hn : ∀ z, 2 ≤ n z) (a α : Edge (Fin 3) → ℝ) {M : ℝ} (hM : 0 < M) (b c₀ : ℝ) :
    let x : ℝ → Edge (Fin 3) → ℝ := fun t z => a z + α z * t
    let w : ℝ → ℝ := fun t => ∏ z, betaPDFReal ((n z : ℝ) + 1) ((n z : ℝ) + 1) (x t z)
    (∀ t, M ≤ |t| → w t = 0) →
    2 * c₀ * (∫ t in (-M)..M, w t * rf_graphWeight n g (x t))
        ≤ c₀ ^ 2 * (∫ t in (-M)..M, w t * (t - b) ^ 2)
          + ∫ t in (-M)..M, w t * rf_graphScore n g α (x t) ^ 2
      ∧ IntervalIntegrable (fun t => w t * rf_graphScore n g α (x t) ^ 2) volume (-M) M := by
  intro x w hout
  obtain ⟨hw, hW, hψ, hd⟩ := rf_line_regular g hn a α
  have hI_W : IntervalIntegrable (fun t => w t * rf_graphWeight n g (x t)) volume (-M) M :=
    hW.intervalIntegrable _ _
  have hI_sq : IntervalIntegrable (fun t => w t * (t - b) ^ 2) volume (-M) M :=
    (hw.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _
  have hI_cross : IntervalIntegrable (fun t => (t - b) * (w t * rf_graphScore n g α (x t))) volume
      (-M) M := ((continuous_id.sub continuous_const).mul hψ).intervalIntegrable _ _
  have hI_psi : IntervalIntegrable (fun t => w t * rf_graphScore n g α (x t) ^ 2) volume
      (-M) M := by
    have hm : Measurable fun t => rf_graphScore n g α (x t) :=
      (rf_measurable_graphScore n g α).comp (by fun_prop)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact Integrable.of_bound (hw.measurable.mul (hm.pow_const 2)).aestronglyMeasurable _
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact rf_abs_density_mul_score_sq_le g hn α (x t))
  refine ⟨?_, hI_psi⟩
  have hibp : ∫ t in (-M)..M, (w t * rf_graphWeight n g (x t)
      + (t - b) * (w t * rf_graphScore n g α (x t))) = 0 := by
    have hd' : ∀ t ∈ Set.uIcc (-M) M, HasDerivAt
        (fun y => (y - b) * (w y * rf_graphWeight n g (x y)))
        (w t * rf_graphWeight n g (x t) + (t - b) * (w t * rf_graphScore n g α (x t))) t :=
      fun t _ => by
        convert ((hasDerivAt_id' t).sub_const b).mul (hd t) using 1
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
      ((hW.add ((continuous_id.sub continuous_const).mul hψ)).intervalIntegrable _ _),
      hout M (by rw [abs_of_pos hM]), hout (-M) (by rw [abs_neg, abs_of_pos hM])]
    ring
  have hquad : 0 ≤ ∫ t in (-M)..M, (c₀ ^ 2 * (w t * (t - b) ^ 2)
      + 2 * c₀ * ((t - b) * (w t * rf_graphScore n g α (x t)))
      + w t * rf_graphScore n g α (x t) ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by
      have h0 : 0 ≤ w t := Finset.prod_nonneg fun z _ => rf_betaPDFReal_nonneg (by positivity) _
      have h1 := mul_nonneg h0 (sq_nonneg (c₀ * (t - b) + rf_graphScore n g α (x t)))
      linarith
  rw [intervalIntegral.integral_add ((hI_sq.const_mul _).add (hI_cross.const_mul _)) hI_psi,
    intervalIntegral.integral_add (hI_sq.const_mul _) (hI_cross.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hquad
  rw [intervalIntegral.integral_add hI_W hI_cross] at hibp
  linear_combination hquad + 2 * c₀ * hibp

private theorem rf_line_vanTrees {m : Told (Fin 3) 2} {f : Member m} (hm0 : m.sender = 0)
    {v₁ v₂ : ℝ} (hv : v₁ - v₂ = 1) {s : Edge (Fin 3) → ℝ} (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1)
    (u b c₀ : ℝ) (hc₀ : 0 < c₀) {n g : Edge (Fin 3) → ℕ} (hn : ∀ z, 2 ≤ n z)
    (hshape : ∀ z, m.edgeShape z = (n z : ℝ) + 1) :
    let h1 : NonSender m := ⟨1, by rw [hm0]; decide⟩
    let α := rf_edgeAlpha f hm0 v₁ v₂
    let shear : ℝ → NonSender m → ℝ := fun t h => if h = h1 then u + v₁ * t else u + v₂ * t
    ENNReal.ofReal (2 * c₀) * ∫⁻ t, fiberWeight m f s (shear t)
        * ENNReal.ofReal (rf_graphWeight n g (shiftEdgeSplits m f s (shear t))) ∂volume
      ≤ ENNReal.ofReal (c₀ ^ 2)
          * ∫⁻ t, fiberWeight m f s (shear t) * ENNReal.ofReal ((t - b) ^ 2) ∂volume
        + ∫⁻ t, fiberWeight m f s (shear t) * ENNReal.ofReal
            (rf_graphScore n g α (shiftEdgeSplits m f s (shear t)) ^ 2) ∂volume := by
  intro h1 α shear
  let h2 : NonSender m := ⟨2, by rw [hm0]; decide⟩
  have h12 : h1 ≠ h2 := fun h =>
    absurd (show (1 : Fin 3) = 2 from congrArg Subtype.val h) (by decide)
  let v : NonSender m → ℝ := fun h => if h = h1 then v₁ else v₂
  let x : ℝ → Edge (Fin 3) → ℝ := fun t z => shiftEdgeSplits m f s (shear 0) z + α z * t
  let w : ℝ → ℝ := fun t => ∏ z, betaPDFReal ((n z : ℝ) + 1) ((n z : ℝ) + 1) (x t z)
  have hx : ∀ t, shiftEdgeSplits m f s (shear t) = x t := fun t => funext fun z => by
    have hex : ∀ h : Fin 3,
        extendDelta m (shear t) h = extendDelta m (shear 0) h + extendDelta m v h * t := fun h => by
      by_cases hh : h = m.sender
      · simp [hh, extendDelta_sender]
      · rw [extendDelta_of_ne m _ hh, extendDelta_of_ne m _ hh, extendDelta_of_ne m _ hh]
        dsimp only [shear, v]; split_ifs <;> ring
    dsimp only [x, shiftEdgeSplits, α, rf_edgeAlpha]
    rw [hex, hex]; ring
  have hw_nn : ∀ t, 0 ≤ w t := fun t =>
    Finset.prod_nonneg fun z _ => rf_betaPDFReal_nonneg (by positivity) _
  have hfw : ∀ t, fiberWeight m f s (shear t) = ENNReal.ofReal (w t) := fun t => by
    unfold fiberWeight
    rw [ENNReal.ofReal_prod_of_nonneg fun z _ => rf_betaPDFReal_nonneg (by positivity) _, hx t]
    exact Finset.prod_congr rfl fun z _ => by rw [hshape z]; rfl
  set M : ℝ := f.roundTrip 0 1 + f.roundTrip 0 2 + 1
  have hM : 0 < M := by
    have := f.roundTrip_pos 0 1; have := f.roundTrip_pos 0 2; linarith
  have hout : ∀ t, M ≤ |t| → w t = 0 := fun t ht => by
    have hnot : shear t ∉ shiftBox m f := by
      intro hmem
      have hm1 : |shear t h1| < f.roundTrip 0 1 := by
        simpa [h1, hm0] using abs_lt.mpr (hmem h1 trivial)
      have hm2 : |shear t h2| < f.roundTrip 0 2 := by
        simpa [h2, hm0] using abs_lt.mpr (hmem h2 trivial)
      have hdiff : shear t h1 - shear t h2 = t := by
        simp only [shear, ite_true, h12.symm, ite_false]; linear_combination t * hv
      have habs : |t| ≤ |shear t h1| + |shear t h2| := by
        simpa only [hdiff] using abs_sub (shear t h1) (shear t h2)
      linarith
    have hfw0 := fiberWeight_eq_zero_of_notMem_shiftBox hs hnot
    rw [hfw t, ENNReal.ofReal_eq_zero] at hfw0
    exact le_antisymm hfw0 (hw_nn t)
  obtain ⟨hineq, hI_psi⟩ :=
    rf_line_vanTrees_real g hn (shiftEdgeSplits m f s (shear 0)) α hM b c₀ hout
  obtain ⟨hw, hW, -, -⟩ := rf_line_regular g hn (shiftEdgeSplits m f s (shear 0)) α
  have hsq_nn : 0 ≤ ∫ t in (-M)..M, w t * (t - b) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (hw_nn t) (sq_nonneg _)
  have hpsi_nn : 0 ≤ ∫ t in (-M)..M, w t * rf_graphScore n g α (x t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (hw_nn t) (sq_nonneg _)
  have henn := ENNReal.ofReal_le_ofReal hineq
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hsq_nn) hpsi_nn, ENNReal.ofReal_mul (sq_nonneg _),
    rf_ofReal_intervalIntegral hM (fun t => mul_nonneg (hw_nn t) (rf_graphWeight_nonneg n g _))
      (fun t ht => by rw [hout t ht, zero_mul]) (hW.intervalIntegrable _ _),
    rf_ofReal_intervalIntegral hM (φ := fun t => w t * (t - b) ^ 2)
      (fun t => mul_nonneg (hw_nn t) (sq_nonneg _)) (fun t ht => by rw [hout t ht, zero_mul])
      ((hw.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _),
    rf_ofReal_intervalIntegral hM (φ := fun t => w t * rf_graphScore n g α (x t) ^ 2)
      (fun t => mul_nonneg (hw_nn t) (sq_nonneg _)) (fun t ht => by rw [hout t ht, zero_mul])
      hI_psi] at henn
  simp_rw [hfw, hx, ← ENNReal.ofReal_mul (hw_nn _)]
  exact henn

private theorem rf_edge_cases (z : Edge (Fin 3)) :
    z = GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide)
      ∨ z = GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide)
      ∨ z = GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide) := by
  rcases z with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b => fin_cases a <;> fin_cases b <;> simp [GenerativeWorld.pairOf] at hz ⊢

private theorem rf_sum_edge_fin3 (φ : Edge (Fin 3) → ℝ) :
    ∑ z : Edge (Fin 3), φ z
      = φ (GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide))
        + φ (GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide))
        + φ (GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide)) := by
  have huniv : (Finset.univ : Finset (Edge (Fin 3)))
      = {GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide),
         GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide),
         GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide)} := by
    ext z
    simpa using rf_edge_cases z
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private theorem rf_fiber_vanTrees_at {m : Told (Fin 3) 2} {f : Member m} (hm0 : m.sender = 0)
    {v₁ v₂ : ℝ} (hv : v₁ - v₂ = 1) {n g : Edge (Fin 3) → ℕ} (hn : ∀ z, 2 ≤ n z)
    (hshape : ∀ z, m.edgeShape z = (n z : ℝ) + 1) {c₀ : ℝ} (hc₀ : 0 < c₀) {s : Edge (Fin 3) → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) :
    let h1 : NonSender m := ⟨1, by rw [hm0]; decide⟩
    let h2 : NonSender m := ⟨2, by rw [hm0]; decide⟩
    let b := bayesShift m f s 1 - bayesShift m f s 2
    ENNReal.ofReal (2 * c₀) * ∫⁻ δ, ENNReal.ofReal
        (rf_graphWeight n g (shiftEdgeSplits m f s δ)) ∂(fiberMeasure m f s)
      ≤ ENNReal.ofReal (c₀ ^ 2) * ∫⁻ δ, ENNReal.ofReal (((δ h1 - δ h2) - b) ^ 2)
            ∂(fiberMeasure m f s)
        + ∫⁻ δ, ENNReal.ofReal (rf_graphScore n g (rf_edgeAlpha f hm0 v₁ v₂)
            (shiftEdgeSplits m f s δ) ^ 2) ∂(fiberMeasure m f s) := by
  intro h1 h2 b
  have h12 : h1 ≠ h2 := fun h =>
    absurd (show (1 : Fin 3) = 2 from congrArg Subtype.val h) (by decide)
  let shear : ℝ → ℝ → NonSender m → ℝ := fun u t h => if h = h1 then u + v₁ * t else u + v₂ * t
  let α := rf_edgeAlpha f hm0 v₁ v₂
  have hfw_m : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
  have hsh_s : Measurable fun δ : NonSender m → ℝ => shiftEdgeSplits m f s δ :=
    (measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id)
  have hφ_m : Measurable fun δ : NonSender m → ℝ => ENNReal.ofReal (((δ h1 - δ h2) - b) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((((measurable_pi_apply h1).sub
      (measurable_pi_apply h2)).sub measurable_const).pow_const 2)
  have hω_m : Measurable fun δ => ENNReal.ofReal (rf_graphWeight n g (shiftEdgeSplits m f s δ)) :=
    ENNReal.measurable_ofReal.comp ((rf_measurable_graphWeight n g).comp hsh_s)
  have hψ_m : Measurable fun δ =>
      ENNReal.ofReal (rf_graphScore n g α (shiftEdgeSplits m f s δ) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((rf_measurable_graphScore n g α).comp hsh_s).pow_const 2)
  have hline : ∀ u, ENNReal.ofReal (2 * c₀) * ∫⁻ t, fiberWeight m f s (shear u t)
        * ENNReal.ofReal (rf_graphWeight n g (shiftEdgeSplits m f s (shear u t))) ∂volume
      ≤ ENNReal.ofReal (c₀ ^ 2) * ∫⁻ t, fiberWeight m f s (shear u t)
          * ENNReal.ofReal (((shear u t h1 - shear u t h2) - b) ^ 2) ∂volume
        + ∫⁻ t, fiberWeight m f s (shear u t) * ENNReal.ofReal
            (rf_graphScore n g α (shiftEdgeSplits m f s (shear u t)) ^ 2) ∂volume := fun u => by
    have hdiff : ∀ t, (shear u t h1 - shear u t h2) - b = t - b := fun t => by
      dsimp only [shear]; simp only [ite_true, h12.symm, ite_false]; linear_combination t * hv
    simp_rw [hdiff]
    exact rf_line_vanTrees hm0 hv hs u b c₀ hc₀ hn hshape
  have hsh_m : Measurable fun q : ℝ × ℝ => shear q.1 q.2 := measurable_pi_iff.mpr fun h => by
    dsimp only [shear]; split_ifs <;> fun_prop
  have hmt : ∀ {F : (NonSender m → ℝ) → ℝ≥0∞}, Measurable F →
      Measurable fun u => ∫⁻ t, F (shear u t) ∂volume := fun hF =>
    (hF.comp hsh_m).lintegral_prod_right'
  have hFω : Measurable fun δ => fiberWeight m f s δ
      * ENNReal.ofReal (rf_graphWeight n g (shiftEdgeSplits m f s δ)) := hfw_m.mul hω_m
  have hFφ : Measurable fun δ => fiberWeight m f s δ
      * ENNReal.ofReal (((δ h1 - δ h2) - b) ^ 2) := hfw_m.mul hφ_m
  have hFψ : Measurable fun δ => fiberWeight m f s δ
      * ENNReal.ofReal (rf_graphScore n g α (shiftEdgeSplits m f s δ) ^ 2) := hfw_m.mul hψ_m
  have hsum := lintegral_mono (μ := volume) hline
  rw [lintegral_const_mul _ (hmt hFω), lintegral_add_left ((hmt hFφ).const_mul _),
    lintegral_const_mul _ (hmt hFφ), rf_nonSender_shear_lintegral hm0 hv hFω,
    rf_nonSender_shear_lintegral hm0 hv hFφ, rf_nonSender_shear_lintegral hm0 hv hFψ] at hsum
  have hfib : ∀ {F : (NonSender m → ℝ) → ℝ≥0∞}, Measurable F →
      ∫⁻ δ, F δ ∂(fiberMeasure m f s)
        = (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * F δ ∂volume := fun hF => by
    unfold fiberMeasure
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul volume hfw_m hF]
    rfl
  rw [hfib hω_m, hfib hφ_m, hfib hψ_m]
  have hmul := mul_le_mul_right hsum (fiberZ m f s)⁻¹
  rw [mul_add, mul_left_comm, mul_left_comm _ (ENNReal.ofReal (c₀ ^ 2))] at hmul
  exact hmul

private theorem rf_fiber_diffSq_le_bayesAsymRiskAt {m : Told (Fin 3) 2} {f : Member m} (c : Weights)
    (hm0 : m.sender = 0) (hmh0 : m.host 0 = 1) (hmh1 : m.host 1 = 2) {s : Edge (Fin 3) → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤) :
    let h1 : NonSender m := ⟨1, by rw [hm0]; decide⟩
    let h2 : NonSender m := ⟨2, by rw [hm0]; decide⟩
    let b := bayesShift m f s 1 - bayesShift m f s 2
    ENNReal.ofReal ((c.sync : ℝ) / 4)
        * ∫⁻ δ, ENNReal.ofReal (((δ h1 - δ h2) - b) ^ 2) ∂(fiberMeasure m f s)
      ≤ ENNReal.ofReal (bayesAsymRiskAt m f c s) := by
  intro h1 h2 b
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have hη_int : ∀ h : Fin 3, Integrable (fun δ => extendDelta m δ h) (fiberMeasure m f s) :=
    fun h => integrable_extendDelta_fiber hs hpos hfin h
  have hη2_int : ∀ a₁ a₂ : Fin 3,
      Integrable (fun δ => extendDelta m δ a₁ * extendDelta m δ a₂) (fiberMeasure m f s) :=
    fun a₁ a₂ => integrable_extendDelta_sq_fiber hs hpos hfin a₁ a₂
  let φ : (NonSender m → ℝ) → ℝ := fun δ => (δ h1 - δ h2) - b
  have hφ_eq : ∀ δ, φ δ
      = (extendDelta m δ 1 - bayesShift m f s 1) - (extendDelta m δ 2 - bayesShift m f s 2) :=
    fun δ => by
      dsimp only [φ, b]
      rw [extendDelta_of_ne m δ h1.2, extendDelta_of_ne m δ h2.2]; ring
  have hφ_sq_int : Integrable (fun δ => φ δ ^ 2) (fiberMeasure m f s) := by
    have hexp : (fun δ => φ δ ^ 2) = fun δ =>
        extendDelta m δ 1 * extendDelta m δ 1 + extendDelta m δ 2 * extendDelta m δ 2
          - 2 * (extendDelta m δ 1 * extendDelta m δ 2)
          - 2 * b * extendDelta m δ 1 + 2 * b * extendDelta m δ 2 + b ^ 2 := funext fun δ => by
      dsimp only [φ]
      rw [← extendDelta_of_ne m δ h1.2, ← extendDelta_of_ne m δ h2.2]; ring
    rw [hexp]
    exact (((((hη2_int 1 1).add (hη2_int 2 2)).sub ((hη2_int 1 2).const_mul 2)).sub
      ((hη_int 1).const_mul _)).add ((hη_int 2).const_mul _)).add (integrable_const _)
  have hsc_eq : ∀ δ,
      shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r))
        = ((c.sync : ℝ) + (c.tracking : ℝ)) / 4 * φ δ ^ 2
          + (c.tracking : ℝ) / 4
            * ((extendDelta m δ 1 - bayesShift m f s 1)
              + (extendDelta m δ 2 - bayesShift m f s 2)) ^ 2 := fun δ => by
    unfold shiftCost varFin meanFin
    simp only [Fin.sum_univ_two, hmh0, hmh1, hφ_eq δ]
    push_cast; ring
  have hsc_int : Integrable (fun δ =>
      shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)))
      (fiberMeasure m f s) := by
    let bs := bayesShift m f s 1 + bayesShift m f s 2
    have hsum_sq_int : Integrable (fun δ =>
        ((extendDelta m δ 1 - bayesShift m f s 1)
          + (extendDelta m δ 2 - bayesShift m f s 2)) ^ 2) (fiberMeasure m f s) := by
      have hexp : (fun δ => ((extendDelta m δ 1 - bayesShift m f s 1)
            + (extendDelta m δ 2 - bayesShift m f s 2)) ^ 2)
          = fun δ => extendDelta m δ 1 * extendDelta m δ 1
            + extendDelta m δ 2 * extendDelta m δ 2
            + 2 * (extendDelta m δ 1 * extendDelta m δ 2)
            - 2 * bs * extendDelta m δ 1 - 2 * bs * extendDelta m δ 2 + bs ^ 2 :=
        funext fun δ => by dsimp only [bs]; ring
      rw [hexp]
      exact (((((hη2_int 1 1).add (hη2_int 2 2)).add ((hη2_int 1 2).const_mul 2)).sub
        ((hη_int 1).const_mul _)).sub ((hη_int 2).const_mul _)).add (integrable_const _)
    simp_rw [hsc_eq]
    exact (hφ_sq_int.const_mul _).add (hsum_sq_int.const_mul _)
  have hpt : ∀ δ, (c.sync : ℝ) / 4 * φ δ ^ 2
      ≤ shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)) :=
    fun δ => by
      rw [hsc_eq δ]
      have htr : 0 ≤ (c.tracking : ℝ) := c.tracking.coe_nonneg
      nlinarith [sq_nonneg (extendDelta m δ 1 - bayesShift m f s 1
        + (extendDelta m δ 2 - bayesShift m f s 2)), sq_nonneg (φ δ)]
  have hcs0 : 0 ≤ (c.sync : ℝ) / 4 := div_nonneg c.sync.coe_nonneg (by norm_num)
  rw [show (∫⁻ δ, ENNReal.ofReal (φ δ ^ 2) ∂(fiberMeasure m f s))
      = ENNReal.ofReal (∫ δ, φ δ ^ 2 ∂(fiberMeasure m f s)) from
    (ofReal_integral_eq_lintegral_ofReal hφ_sq_int
      (Eventually.of_forall fun _ => sq_nonneg _)).symm,
    ← ENNReal.ofReal_mul hcs0, ← integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (integral_mono (hφ_sq_int.const_mul _) hsc_int hpt)

/-- **Weighted Van Trees bound on the Bayes asymmetry risk of two speakers.** `n z + 1` is the Beta
shape of the split of edge `z` and `g z ≤ 1` the exponent of its weight in the test function. -/
private theorem rf_triangle_bayesAsymRisk_ge {m : Told (Fin 3) 2} {f : Member m}
    (c : Weights) (hm0 : m.sender = 0) (hmh0 : m.host 0 = 1) (hmh1 : m.host 1 = 2)
    (v₁ v₂ : ℝ) (hv : v₁ - v₂ = 1) {n g : Edge (Fin 3) → ℕ} (hn : ∀ z, 2 ≤ n z)
    (hg : ∀ z, g z ≤ 1) (hshape : ∀ z, m.edgeShape z = (n z : ℝ) + 1) {N D : ℝ} (hN : 0 < N)
    (hD : 0 < D) (hN_eq : N = ∏ z, rf_weightMean (n z) (g z))
    (hD_eq : D = ∑ z, rf_edgeAlpha f hm0 v₁ v₂ z ^ 2
      * ∏ z', if z' = z then rf_scoreSq (n z') (g z') else rf_weightSq (n z') (g z')) :
    ENNReal.ofReal ((c.sync : ℝ) / 4 * (N ^ 2 / D)) ≤ bayesAsymRisk m f c := by
  let h1 : NonSender m := ⟨1, by rw [hm0]; decide⟩
  let h2 : NonSender m := ⟨2, by rw [hm0]; decide⟩
  let α := rf_edgeAlpha f hm0 v₁ v₂
  let c₀ : ℝ := D / N
  have hc₀ : 0 < c₀ := div_pos hD hN
  let J : (Edge (Fin 3) → ℝ) → ℝ≥0∞ := fun s =>
    ∫⁻ δ, ENNReal.ofReal (((δ h1 - δ h2) - (bayesShift m f s 1 - bayesShift m f s 2)) ^ 2)
      ∂(fiberMeasure m f s)
  have hψ_m : Measurable fun s' => ENNReal.ofReal (rf_graphScore n g α s' ^ 2) :=
    ENNReal.measurable_ofReal.comp ((rf_measurable_graphScore n g α).pow_const 2)
  have hω_m : Measurable fun s' => ENNReal.ofReal (rf_graphWeight n g s') :=
    ENNReal.measurable_ofReal.comp (rf_measurable_graphWeight n g)
  have hfm : ∀ {F : (Edge (Fin 3) → ℝ) → ℝ≥0∞}, Measurable F → Measurable fun s =>
      ∫⁻ δ, F (shiftEdgeSplits m f s δ) ∂(fiberMeasure m f s) := fun {F} hF => by
    have heq : (fun s => ∫⁻ δ, F (shiftEdgeSplits m f s δ) ∂(fiberMeasure m f s))
        = fun s => (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * F (shiftEdgeSplits m f s δ)
            ∂volume := funext fun s => by
      unfold fiberMeasure
      have hfw_m : Measurable (fiberWeight m f s) :=
        (measurable_fiberWeight m f).comp (measurable_const.prodMk measurable_id)
      have hF_s : Measurable fun δ : NonSender m → ℝ => F (shiftEdgeSplits m f s δ) :=
        hF.comp ((measurable_shiftEdgeSplits m f).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_withDensity_eq_lintegral_mul volume hfw_m hF_s]; rfl
    rw [heq]
    exact (measurable_fiberZ m f).inv.mul
      (((measurable_fiberWeight m f).mul
        (hF.comp (measurable_shiftEdgeSplits m f))).lintegral_prod_right')
  have hω : ∫⁻ s, (∫⁻ δ, ENNReal.ofReal (rf_graphWeight n g (shiftEdgeSplits m f s δ))
      ∂(fiberMeasure m f s)) ∂(splitPrior m) = ENNReal.ofReal N := by
    rw [lintegral_splitPrior_fiberMeasure_eq m f hω_m, rf_lintegral_graphWeight hn hg hshape,
      ← hN_eq]
  have hψ : ∫⁻ s, (∫⁻ δ, ENNReal.ofReal (rf_graphScore n g α (shiftEdgeSplits m f s δ) ^ 2)
      ∂(fiberMeasure m f s)) ∂(splitPrior m) = ENNReal.ofReal D := by
    rw [lintegral_splitPrior_fiberMeasure_eq m f hψ_m, rf_lintegral_graphScore_sq hn hg hshape α,
      hD_eq]
  have h1' : ENNReal.ofReal (2 * c₀) * ENNReal.ofReal N
      ≤ ENNReal.ofReal (c₀ ^ 2) * ∫⁻ s, J s ∂(splitPrior m) + ENNReal.ofReal D := by
    calc ENNReal.ofReal (2 * c₀) * ENNReal.ofReal N
        = ∫⁻ s, ENNReal.ofReal (2 * c₀) * (∫⁻ δ, ENNReal.ofReal
            (rf_graphWeight n g (shiftEdgeSplits m f s δ)) ∂(fiberMeasure m f s))
              ∂(splitPrior m) := by rw [lintegral_const_mul _ (hfm hω_m), hω]
      _ ≤ ∫⁻ s, (ENNReal.ofReal (c₀ ^ 2) * J s + ∫⁻ δ, ENNReal.ofReal
            (rf_graphScore n g α (shiftEdgeSplits m f s δ) ^ 2) ∂(fiberMeasure m f s))
              ∂(splitPrior m) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, _, _⟩
          exact rf_fiber_vanTrees_at hm0 hv hn hshape hc₀ hs
      _ = ENNReal.ofReal (c₀ ^ 2) * ∫⁻ s, J s ∂(splitPrior m) + ENNReal.ofReal D := by
          rw [lintegral_add_right _ (hfm hψ_m), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hψ]
  have h2' : ENNReal.ofReal D ≤ ENNReal.ofReal (c₀ ^ 2) * ∫⁻ s, J s ∂(splitPrior m) := by
    have h : ENNReal.ofReal D + ENNReal.ofReal D
        ≤ ENNReal.ofReal (c₀ ^ 2) * ∫⁻ s, J s ∂(splitPrior m) + ENNReal.ofReal D := by
      refine le_trans (le_of_eq ?_) h1'
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hD.le hD.le]
      congr 1
      simp only [c₀]
      field_simp
      ring
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
  have hcs : 0 ≤ (c.sync : ℝ) / 4 := div_nonneg c.sync.coe_nonneg (by norm_num)
  have hscale := mul_le_mul_right h2' (ENNReal.ofReal ((c.sync : ℝ) / 4 / c₀ ^ 2))
  have hlhs : ENNReal.ofReal ((c.sync : ℝ) / 4 / c₀ ^ 2) * ENNReal.ofReal D
      = ENNReal.ofReal ((c.sync : ℝ) / 4 * (N ^ 2 / D)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [c₀]
    field_simp
  refine (hlhs.symm.trans_le hscale).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (c.sync : ℝ) / 4 / c₀ ^ 2 * c₀ ^ 2 = (c.sync : ℝ) / 4 by field_simp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold bayesAsymRisk
  refine lintegral_mono_ae ?_
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hpos, hfin⟩
  exact rf_fiber_diffSq_le_bayesAsymRiskAt c hm0 hmh0 hmh1 hs hpos hfin

private theorem rf_prod_edge_fin3 (φ : Edge (Fin 3) → ℝ) :
    ∏ z : Edge (Fin 3), φ z
      = φ (GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide))
        * φ (GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide))
        * φ (GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide)) := by
  have huniv : (Finset.univ : Finset (Edge (Fin 3)))
      = {GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide),
         GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide),
         GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide)} := by
    ext z
    simpa using rf_edge_cases z
  rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    mul_assoc]

/-- One value for each of the three edges. -/
private def rf_edgeValue {α : Type} (a b c : α) (z : Edge (Fin 3)) : α :=
  if z = GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide) then a
  else if z = GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide) then b else c

/-- **Weighted Van Trees bound for a deployment** whose links `01`, `02`, `12` have the split shapes
`n₁ + 1`, `n₂ + 1`, `n₃ + 1`: the direction of the shifts of the two speakers is `(v₁, v₂)`, and the
weights of the edges have the exponents `g₁, g₂, g₃`. -/
private theorem rf_regime_bayesAsymRisk_ge (r : RegimeLayout) (c : Weights)
    (n₁ n₂ n₃ g₁ g₂ g₃ : ℕ) (v₁ v₂ N D L : ℝ) (hv : v₁ - v₂ = 1) (hN : 0 < N) (hD : 0 < D)
    (hn : 2 ≤ n₁ ∧ 2 ≤ n₂ ∧ 2 ≤ n₃) (hg : g₁ ≤ 1 ∧ g₂ ≤ 1 ∧ g₃ ≤ 1)
    (h01 : r.link01.shape = (n₁ : ℝ) + 1) (h02 : r.link02.shape = (n₂ : ℝ) + 1)
    (h12 : r.link12.shape = (n₃ : ℝ) + 1)
    (hN_eq : N = rf_weightMean n₁ g₁ * rf_weightMean n₂ g₂ * rf_weightMean n₃ g₃)
    (hD_eq : D = (v₁ / r.link01.roundTrip) ^ 2
        * (rf_scoreSq n₁ g₁ * rf_weightSq n₂ g₂ * rf_weightSq n₃ g₃)
      + (v₂ / r.link02.roundTrip) ^ 2
        * (rf_weightSq n₁ g₁ * rf_scoreSq n₂ g₂ * rf_weightSq n₃ g₃)
      + (1 / r.link12.roundTrip) ^ 2
        * (rf_weightSq n₁ g₁ * rf_weightSq n₂ g₂ * rf_scoreSq n₃ g₃))
    (hL : L ≤ (c.sync : ℝ) / 4 * (N ^ 2 / D)) :
    ENNReal.ofReal L ≤ bayesAsymRisk r.told (mkRegimeMember r) c := by
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  have hm0 : r.told.sender = 0 := rfl
  let h1 : NonSender r.told := ⟨1, by rw [hm0]; decide⟩
  let v : NonSender r.told → ℝ := fun h => if h = h1 then v₁ else v₂
  have hv0 : extendDelta r.told v 0 = 0 := extendDelta_sender r.told v
  have hv1 : extendDelta r.told v 1 = v₁ := by
    rw [extendDelta_of_ne r.told v h1.2]; simp [v, h1]
  have hv2 : extendDelta r.told v 2 = v₂ := by
    have h2ne : (2 : Fin 3) ≠ r.told.sender := by rw [hm0]; decide
    rw [extendDelta_of_ne r.told v h2ne]
    have hne : (⟨2, h2ne⟩ : NonSender r.told) ≠ h1 := fun h =>
      absurd (show (2 : Fin 3) = 1 from congrArg Subtype.val h) (by decide)
    simp [v, hne]
  have hsq_pair : ∀ (i j : Fin 3) (hij : i ≠ j),
      rf_edgeAlpha (mkRegimeMember r) hm0 v₁ v₂ (GenerativeWorld.pairOf i j hij) ^ 2
      = ((extendDelta r.told v j - extendDelta r.told v i)
          / (mkRegimeMember r).roundTrip i j) ^ 2 := fun i j hij => by
    unfold rf_edgeAlpha
    rcases GenerativeWorld.refOrientation_pairOf i j hij with hp | hp
    · rw [hp]
    · rw [hp]; dsimp only
      rw [(mkRegimeMember r).roundTrip_symm j i]; ring
  have he : ∀ {α : Type} (a b d : α),
      rf_edgeValue a b d (GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide)) = a
        ∧ rf_edgeValue a b d (GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide)) = b
        ∧ rf_edgeValue a b d (GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide)) = d :=
    fun a b d => by
      unfold rf_edgeValue
      exact ⟨ite_eq_left rfl, by rw [ite_eq_right (by decide), ite_eq_left rfl],
        by rw [ite_eq_right (by decide), ite_eq_right (by decide)]⟩
  obtain ⟨hna, hnb, hnc⟩ := he n₁ n₂ n₃
  obtain ⟨hga, hgb, hgc⟩ := he g₁ g₂ g₃
  refine rf_triangle_bayesAsymRisk_ge c hm0 rfl rfl v₁ v₂ hv (n := rf_edgeValue n₁ n₂ n₃)
    (g := rf_edgeValue g₁ g₂ g₃) (fun z => ?_) (fun z => ?_) (fun z => ?_) hN hD ?_ ?_
  · rcases rf_edge_cases z with rfl | rfl | rfl
    exacts [by rw [hna]; exact hn.1, by rw [hnb]; exact hn.2.1, by rw [hnc]; exact hn.2.2]
  · rcases rf_edge_cases z with rfl | rfl | rfl
    exacts [by rw [hga]; exact hg.1, by rw [hgb]; exact hg.2.1, by rw [hgc]; exact hg.2.2]
  · have hsh := r.told.edgeShape_orient (GenerativeWorld.refOrientation (Fin 3)) z
    rw [hsh]
    rcases rf_edge_cases z with rfl | rfl | rfl
    · rw [hna]
      rcases GenerativeWorld.refOrientation_pairOf (0 : Fin 3) 1 (by decide) with hp | hp <;>
        rw [hp] <;> simp [RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect, h01]
    · rw [hnb]
      rcases GenerativeWorld.refOrientation_pairOf (0 : Fin 3) 2 (by decide) with hp | hp <;>
        rw [hp] <;> simp [RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect, h02]
    · rw [hnc]
      rcases GenerativeWorld.refOrientation_pairOf (1 : Fin 3) 2 (by decide) with hp | hp <;>
        rw [hp] <;> simp [RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect, h12]
  · rw [rf_prod_edge_fin3, hna, hnb, hnc, hga, hgb, hgc, hN_eq]
  · have hd₁ : GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide)
        ≠ GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide) := by decide
    have hd₂ : GenerativeWorld.pairOf (0 : Fin 3) 1 (by decide)
        ≠ GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide) := by decide
    have hd₃ : GenerativeWorld.pairOf (0 : Fin 3) 2 (by decide)
        ≠ GenerativeWorld.pairOf (1 : Fin 3) 2 (by decide) := by decide
    simp only [rf_sum_edge_fin3, rf_prod_edge_fin3, hna, hnb, hnc, hga, hgb, hgc, hd₁, hd₂, hd₃,
      hd₁.symm, hd₂.symm, hd₃.symm, ite_true, ite_false]
    rw [hsq_pair 0 1 (by decide), hsq_pair 0 2 (by decide), hsq_pair 1 2 (by decide), hv0, hv1, hv2,
      hD_eq]
    have hrt01 : (mkRegimeMember r).roundTrip 0 1 = r.link01.roundTrip := by
      simp [mkRegimeMember, RegimeLayout.link, pairSelect]
    have hrt02 : (mkRegimeMember r).roundTrip 0 2 = r.link02.roundTrip := by
      simp [mkRegimeMember, RegimeLayout.link, pairSelect]
    have hrt12 : (mkRegimeMember r).roundTrip 1 2 = r.link12.roundTrip := by
      simp [mkRegimeMember, RegimeLayout.link, pairSelect]
    rw [hrt01, hrt02, hrt12, sub_zero, sub_zero, show v₂ - v₁ = -1 by linarith]
    ring

end BetaVanTrees

/-! ## Certified floors -/

section CertifiedFloors

/-- **A row of the table of certified floors** (`FloorRow`): a level cap, and lower bounds on costs
per second at that cap. -/
structure FloorRow where
  /-- The level cap `C_lvl`. -/
  cap : ℝ
  /-- Bound on `jointLevelAndRxFloor` at the missed-sample weights of the end-to-end floor. -/
  joint : ℝ
  /-- Bound on `bayesAsymRisk`, the asymmetry floor of the peer graph. -/
  bayes : ℝ
  /-- Bound on `interiorProb * starAsymRisk`, the asymmetry floor of the star solutions. -/
  star : ℝ
  /-- Bound on `coupledCodedE2ECombinedFloor` and `coupledE2ECombinedFloor`. -/
  combined : ℝ
  /-- Bound on `universalCodedFloor` and `universalUncodedFloor`. -/
  universal : ℝ
  /-- Bound on `starEndToEndLowerFloor` less its discretization error. -/
  starEndToEnd : ℝ
  /-- Bound on `noArqOutageFloor`. -/
  noArq : ℝ

/-- **Certified floors of a deployment** (`CertifiedFloors r c t`): the row `t` consists of positive
lower bounds on the floors of the deployment `r` under the weights `c`, at a speed bound of
`u = 1 / 1000` and the level cap `t.cap`, and the conditions of the end-to-end bounds hold there. -/
structure CertifiedFloors (r : RegimeLayout) (c : Weights) (t : FloorRow) : Prop where
  /-- The numbers are positive. -/
  pos : 0 < t.cap ∧ 0 < t.joint ∧ 0 < t.bayes ∧ 0 < t.star ∧ 0 < t.combined ∧ 0 < t.universal
    ∧ 0 < t.starEndToEnd ∧ 0 < t.noArq
  /-- The conditions of the end-to-end bound for coded solutions hold. -/
  codedCond : CodedCoupledCond r.told (mkRegimeMember r) c (1 / 1000) t.cap
  /-- The conditions of the end-to-end bound for uncoded solutions hold. -/
  uncodedCond : UncodedCoupledCond r.told (mkRegimeMember r) c (1 / 1000) t.cap
  /-- The level, disturbance and receiver floor at the end-to-end missed-sample weights. -/
  joint : ENNReal.ofReal t.joint ≤ jointLevelAndRxFloor r.told (mkRegimeMember r) c
    (effMissedWeightE2E r.told (mkRegimeMember r) c t.cap (1 / 1000))
    (localMissedWeightE2E r.told (mkRegimeMember r) c (1 / 1000)) (1 / 1000) t.cap
  /-- The asymmetry floor of the peer graph. -/
  bayes : ENNReal.ofReal t.bayes ≤ bayesAsymRisk r.told (mkRegimeMember r) c
  /-- The asymmetry floor of the star solutions. -/
  star : ENNReal.ofReal t.star ≤ interiorProb r.told (mkRegimeMember r)
    * starAsymRisk r.told (mkRegimeMember r) c
  /-- The combined end-to-end floor for coded solutions. -/
  combined : ENNReal.ofReal t.combined
    ≤ coupledCodedE2ECombinedFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap
  /-- The combined end-to-end floor for uncoded solutions. -/
  combinedUncoded : ENNReal.ofReal t.combined
    ≤ coupledE2ECombinedFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap
  /-- The universal floor for coded solutions. -/
  universal : ENNReal.ofReal t.universal
    ≤ universalCodedFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap
  /-- The universal floor for uncoded solutions. -/
  universalUncoded : ENNReal.ofReal t.universal
    ≤ universalUncodedFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap
  /-- The end-to-end floor of the star solutions, less its discretization error. -/
  starEndToEnd : ENNReal.ofReal t.starEndToEnd
    ≤ starEndToEndLowerFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap
      - ENNReal.ofReal (bridgeRateErr r.told c
          (e2eLevelCap r.told (mkRegimeMember r) c t.cap) (1 / 1000))
  /-- The outage floor of solutions that send audio only when a capture block is handed over. -/
  noArq : ENNReal.ofReal t.noArq ≤ noArqOutageFloor r.told (mkRegimeMember r) c (1 / 1000)

/-- The floors of a deployment from its parts: `U` bounds a coupled branch, `Ls` the star asymmetry
floor on the synchronization weight, and `errE`, `errC` the two discretization errors. -/
private theorem rf_certifiedFloors {r : RegimeLayout} {c : Weights} {t : FloorRow}
    {U Ls errE errC : ℝ}
    (hpos : 0 < t.cap ∧ 0 < t.joint ∧ 0 < t.bayes ∧ 0 < t.star ∧ 0 < t.combined ∧ 0 < t.universal
      ∧ 0 < t.starEndToEnd ∧ 0 < t.noArq)
    (hcond : CodedCoupledCond r.told (mkRegimeMember r) c (1 / 1000) t.cap)
    (hJ : ENNReal.ofReal t.joint ≤ jointLevelAndRxFloor r.told (mkRegimeMember r) c
      (effMissedWeightE2E r.told (mkRegimeMember r) c t.cap (1 / 1000))
      (localMissedWeightE2E r.told (mkRegimeMember r) c (1 / 1000)) (1 / 1000) t.cap)
    (hbayes : ENNReal.ofReal t.bayes ≤ bayesAsymRisk r.told (mkRegimeMember r) c)
    (hstar : ENNReal.ofReal t.star ≤ interiorProb r.told (mkRegimeMember r)
      * starAsymRisk r.told (mkRegimeMember r) c)
    (hLs0 : 0 ≤ Ls) (hLs : ENNReal.ofReal Ls ≤ interiorProb r.told (mkRegimeMember r)
      * starAsymRisk r.told (mkRegimeMember r) (syncWeights c))
    (hU : ENNReal.ofReal U ≤ max
      (coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) t.cap)
      (coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) t.cap))
    (hfib : coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) t.cap (fun _ => 0)
      ≤ effMissedWeight r.told c t.cap (1 / 1000))
    (hnoArq : ENNReal.ofReal t.noArq ≤ noArqOutageFloor r.told (mkRegimeMember r) c (1 / 1000))
    (herrE0 : 0 ≤ errE) (herrE : bridgeRateErr r.told c
      (e2eLevelCap r.told (mkRegimeMember r) c t.cap) (1 / 1000) ≤ errE)
    (herrC0 : 0 ≤ errC) (herrC : bridgeRateErr r.told c t.cap (1 / 1000) ≤ errC)
    (h₁ : t.combined ≤ U - errE) (h₂ : t.universal ≤ U - errC)
    (h₃ : t.starEndToEnd ≤ Ls + t.joint - errE) :
    CertifiedFloors r c t := by
  have hcomb : ENNReal.ofReal t.combined
      ≤ coupledCodedE2ECombinedFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap := by
    refine le_trans ?_ (rf_branches_sub_le_combined (1 / 1000))
    refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
    rw [ENNReal.ofReal_sub _ herrE0]
    exact tsub_le_tsub hU (ENNReal.ofReal_le_ofReal herrE)
  have huniv : ENNReal.ofReal t.universal
      ≤ universalCodedFloor r.told (mkRegimeMember r) c (1 / 1000) t.cap := by
    refine le_trans ?_ (rf_branches_sub_le_universal hpos.1.le hcond.2.2.2.2.1 hfib)
    refine (ENNReal.ofReal_le_ofReal h₂).trans ?_
    rw [ENNReal.ofReal_sub _ herrC0]
    exact tsub_le_tsub hU (ENNReal.ofReal_le_ofReal herrC)
  refine ⟨hpos, hcond, hcond.toUncoded, hJ, hbayes, hstar, hcomb, hcomb.trans ?_, huniv,
    huniv.trans (universalCodedFloor_le_universalUncodedFloor _ _ _ _ _), ?_, hnoArq⟩
  · exact coupledCodedE2ECombinedFloor_le_coupledE2ECombinedFloor _ _ _ hcond.2.2.1
      hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2.1.le
  · refine (ENNReal.ofReal_le_ofReal h₃).trans ?_
    rw [ENNReal.ofReal_sub _ herrE0, ENNReal.ofReal_add hLs0 hpos.2.1.le]
    exact tsub_le_tsub (add_le_add hLs hJ) (ENNReal.ofReal_le_ofReal herrE)

end CertifiedFloors

/-! ## The floors as rational inequalities -/

section Numbers

/-- The weights that both profiles share, and the latency and tracking weights. -/
private structure ProfileWeights (c : Weights) (lat trk : ℝ) : Prop where
  sync : (c.sync : ℝ) = 250000000
  missed : (c.missed : ℝ) = 800
  discontinuities : (c.discontinuities : ℝ) = 4000
  latency : (c.latency : ℝ) = lat
  tracking : (c.tracking : ℝ) = trk
  pos : 0 < lat ∨ 0 < trk

private theorem rf_lowLatency_profile : ProfileWeights lowLatencyWeights 1200 0 :=
  ⟨by norm_num [lowLatencyWeights], by norm_num [lowLatencyWeights],
    by norm_num [lowLatencyWeights], by norm_num [lowLatencyWeights],
    by norm_num [lowLatencyWeights], Or.inl (by norm_num)⟩

private theorem rf_lipSync_profile : ProfileWeights lipSyncWeights 0 100000 :=
  ⟨by norm_num [lipSyncWeights], by norm_num [lipSyncWeights], by norm_num [lipSyncWeights],
    by norm_num [lipSyncWeights], by norm_num [lipSyncWeights], Or.inr (by norm_num)⟩

/-- Lower bound on the missed-sample weight of the end-to-end floor. -/
private def rf_weightE2E (C rtt : ℝ) : ℝ :=
  800 - (bridgeMissPlusExpHi (1 / 20000) (1 / 1000) * (C + 8 * 2 * 250000000 * rtt ^ 2)
    + 8 * syncMissCoeff (1 / 1000) * 2 * 250000000 * rtt ^ 2 * (1 - 1 / 20000)⁻¹) / 48000

/-- Lower bound on the missed-sample weight of the level floor. -/
private def rf_weightLevel (C : ℝ) : ℝ :=
  800 - bridgeMissPlusExpHi (1 / 20000) (1 / 1000) * C / 48000

/-- Upper bound on the deduction of the second coupled branch. -/
private def rf_deductFiber (C rtt x lvl shift : ℝ) : ℝ :=
  2 * syncMissCoeff (1 / 1000) * 2 * (4 * 250000000 * rtt ^ 2 + (x * (lvl + 2 * rtt) + shift)
    + x * (2 * rtt) + C) * (1 - 1 / 20000)⁻¹ / 48000

/-- Upper bound on the deduction of the third coupled branch. -/
private def rf_deductUnplayed (x lvl shift : ℝ) : ℝ :=
  syncMissCoeff (1 / 1000) * 2 * (x * lvl + shift) * (1 - 1 / 20000)⁻¹ / 48000

/-- Upper bound on the discretization error at the level cap `C`, where `sq` and `sf` bound the
square roots in it. -/
private def rf_errorBound (lat sq sf C : ℝ) : ℝ :=
  ((1 - 1 / 20000)⁻¹ / 48000) * (6 * (lat + 2 * sq) * (1 - 2 * (1 / 20000))⁻¹
    + 4 * (lat + 2 * sf + C) * (1 - 2 * (1 / 20000))⁻¹ + 3 * (lat + 2 * sq))

variable {r : RegimeLayout} {c : Weights} {lat trk C rtt : ℝ}

private theorem rf_codedCoupledCond (hw : ProfileWeights c lat trk) (hC : 0 ≤ C)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt)
    (hwE : 0 < rf_weightE2E C rtt)
    (hasym : 48 * 2 * (250000000 + trk) * rtt ^ 2
      ≤ 800 * (1 - 1 / 1000) * 48000 * (1 - 3 * (1 / 20000))) :
    CodedCoupledCond r.told (mkRegimeMember r) c (1 / 1000) C := by
  refine codedCoupledCond_of_bounds c (rtt_hi := rtt) (by norm_num) (by norm_num) (by norm_num) hC
    (by norm_num [RegimeLayout.told, mkRegimeTold]) ?_ hrtt ?_ ?_
  · rw [hw.latency, hw.tracking]
    exact hw.pos
  · rw [hw.missed, hw.sync]
    exact hwE
  · rw [hw.missed, hw.sync, hw.tracking]
    exact hasym

private theorem rf_weightE2E_le (hw : ProfileWeights c lat trk) (hC : 0 ≤ C)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt) :
    rf_weightE2E C rtt ≤ effMissedWeightE2E r.told (mkRegimeMember r) c C (1 / 1000) := by
  refine effMissedWeightE2E_ge_of_bounds c (by norm_num [RegimeLayout.told, mkRegimeTold])
    (by norm_num) hC hrtt ?_
  rw [hw.missed, hw.sync]
  exact le_rfl

private theorem rf_weightLevel_le (hw : ProfileWeights c lat trk) (hC : 0 ≤ C) :
    rf_weightLevel C ≤ effMissedWeight r.told c C (1 / 1000) := by
  refine effMissedWeight_ge_of_bounds c (by norm_num [RegimeLayout.told, mkRegimeTold])
    (by norm_num) hC ?_
  rw [hw.missed]
  exact le_rfl

private theorem rf_bridgeRateErr_le (hw : ProfileWeights c lat trk) {sq sf : ℝ} (hC : 0 ≤ C)
    (hsq0 : 0 ≤ sq)
    (hsq : trk * ((1 + (1 - 2 * (1 / 20000))⁻¹ / (1 - 1 / 1000)) * C) ≤ sq ^ 2)
    (hsf0 : 0 ≤ sf) (hsf : trk * C ≤ sf ^ 2) :
    bridgeRateErr r.told c C (1 / 1000) ≤ rf_errorBound lat sq sf C := by
  refine bridgeRateErr_le_of_bounds c (C_hi := C) (sq_q := sq) (sq_f := sf)
    (by norm_num [RegimeLayout.told, mkRegimeTold]) (by norm_num) hC le_rfl hsq0 ?_ hsf0 ?_ ?_
  · rw [hw.tracking]
    exact hsq
  · rw [hw.tracking]
    exact hsf
  · rw [hw.latency]
    exact le_rfl

private theorem rf_bridgeRateErr_e2e_le (hw : ProfileWeights c lat trk) {sq sf : ℝ} (hC : 0 ≤ C)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt) (hsq0 : 0 ≤ sq)
    (hsq : trk * ((1 + (1 - 2 * (1 / 20000))⁻¹ / (1 - 1 / 1000))
      * (C + 8 * 2 * 250000000 * rtt ^ 2)) ≤ sq ^ 2)
    (hsf0 : 0 ≤ sf) (hsf : trk * (C + 8 * 2 * 250000000 * rtt ^ 2) ≤ sf ^ 2) :
    bridgeRateErr r.told c (e2eLevelCap r.told (mkRegimeMember r) c C) (1 / 1000)
      ≤ rf_errorBound lat sq sf (C + 8 * 2 * 250000000 * rtt ^ 2) := by
  refine bridgeRateErr_e2e_le_of_bounds c (sq_q := sq) (sq_f := sf)
    (by norm_num [RegimeLayout.told, mkRegimeTold]) (by norm_num) hC hrtt hsq0 ?_ hsf0 ?_ ?_
  · rw [hw.tracking, hw.sync]
    exact hsq
  · rw [hw.tracking, hw.sync]
    exact hsf
  · rw [hw.latency, hw.sync]
    exact le_rfl

/-- **The tilted weights and targets of a dual point**, bounds for its deductions (`lvl`, `shift`)
and for its quadratic penalty (`Q`). -/
private structure Tilt (c : Weights) (C x lat₀ lat₁ trk target₀ target₁ lvl shift Q : ℝ) :
    Prop where
  nonneg : 0 ≤ x
  lat₀ : ((tiltedWeights c (-x)).latency : ℝ) = lat₀
  lat₁ : ((tiltedWeights c x).latency : ℝ) = lat₁
  trk₀ : ((tiltedWeights c (-x)).tracking : ℝ) = trk
  trk₁ : ((tiltedWeights c x).tracking : ℝ) = trk
  target₀ : tiltedTarget c (1 / 20) (-x) = target₀
  target₁ : tiltedTarget c (1 / 20) x = target₁
  admissible : (c.tracking : ℝ) = 0 → x < (c.latency : ℝ)
  lvl_nonneg : 0 ≤ lvl
  lvl_ge : ∀ r : RegimeLayout, levelScaleCap r.told c (1 / 1000) C ≤ lvl
  shift_nonneg : 0 ≤ shift
  shift_ge : tiltQuadShift c x ≤ shift
  quad_nonneg : 0 ≤ Q
  quad_ge : dualQuadPen c ![-x, x] + (∑ s : Fin 2, tiltQuadShift c (![-x, x] s)) / (2 : ℕ) ≤ Q

/-- No tilt. -/
private theorem rf_tilt_zero (hw : ProfileWeights c lat trk) (hC : 0 ≤ C) :
    Tilt c C 0 lat lat trk (1 / 20) (1 / 20) (levelScaleCap wiredLan.told c (1 / 1000) C) 0 0 where
  nonneg := le_rfl
  lat₀ := by rw [neg_zero, tiltedWeights_zero, hw.latency]
  lat₁ := by rw [tiltedWeights_zero, hw.latency]
  trk₀ := by rw [neg_zero, tiltedWeights_zero, hw.tracking]
  trk₁ := by rw [tiltedWeights_zero, hw.tracking]
  target₀ := by rw [neg_zero, tiltedTarget_zero]
  target₁ := tiltedTarget_zero _ _
  admissible := fun h => by
    rw [hw.tracking] at h
    rw [hw.latency]
    exact hw.pos.resolve_right (by rw [h]; exact lt_irrefl _)
  lvl_nonneg := levelScaleCap_nonneg _ _ (by norm_num) hC
  lvl_ge := fun _ => le_rfl
  shift_nonneg := le_rfl
  shift_ge := (tiltQuadShift_zero c).le
  quad_nonneg := le_rfl
  quad_ge := by simp [dualQuadPen, tiltQuadShift]

/-- The second coupled branch from certificates for the two speakers. -/
private theorem rf_branch2_value {y₀ y₁ : LevelCert}
    {hr hm x lat₀ lat₁ target₀ target₁ lvl shift Q wU M₀ M₁ p Ls : ℝ}
    (hw : ProfileWeights c lat trk) (hC : 0 ≤ C)
    (hT : Tilt c C x lat₀ lat₁ trk target₀ target₁ lvl shift Q)
    (hhr : (r.host 0).pauseRate = hr) (hhm : (r.host 0).pause.mean = hm)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt)
    (hy₀ : y₀.Valid r.link01 hr hm lat₀ trk target₀ wU C M₀)
    (hy₁ : y₁.Valid r.link02 hr hm lat₁ trk target₁ wU C M₁) (hwU0 : 0 ≤ wU)
    (hwU : wU + rf_deductFiber C rtt x lvl shift ≤ rf_weightLevel C)
    (hded : rf_deductFiber C rtt x lvl shift ≤ 800) (hwU1 : wU ≤ 4000) (hp0 : 0 ≤ p)
    (hp : ENNReal.ofReal p ≤ interiorProb r.told (mkRegimeMember r))
    (hLs : ENNReal.ofReal Ls ≤ bayesAsymRisk r.told (mkRegimeMember r) (syncWeights c)) :
    ENNReal.ofReal (p * (Ls + ((M₀ + M₁) / 2 - Q)))
      ≤ max (coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) C)
          (coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) C) := by
  have hd : coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C ![-x, x]
      ≤ rf_deductFiber C rtt x lvl shift := by
    have h := rf_coupledFiberMissWeight_le r c hT.nonneg hC hT.lvl_nonneg (hT.lvl_ge r)
      hT.shift_nonneg hT.shift_ge hrtt
    rwa [hw.sync] at h
  refine le_trans (rf_codedBranch2_ge (rf_stage23_ge_of_certs hhr hhm hT.lat₀ hT.lat₁ hT.trk₀
    hT.trk₁ hT.target₀ hT.target₁ hy₀ hy₁ hw.discontinuities hwU0 hwU1 hT.quad_nonneg hT.quad_ge)
    (rf_dualPoint_admissible hT.nonneg (by rw [hw.sync]; norm_num) hT.admissible hwU0 ?_ ?_) hp0 hp
    hLs) (le_max_left _ _)
  · exact (add_le_add le_rfl hd).trans (hwU.trans (rf_weightLevel_le hw hC))
  · rw [hw.missed]
    exact hd.trans hded

/-- The third coupled branch from certificates for the two speakers. -/
private theorem rf_branch3_value {y₀ y₁ : LevelCert}
    {hr hm x lat₀ lat₁ target₀ target₁ lvl shift Q wU M₀ M₁ : ℝ}
    (hw : ProfileWeights c lat trk) (hC : 0 ≤ C)
    (hT : Tilt c C x lat₀ lat₁ trk target₀ target₁ lvl shift Q)
    (hhr : (r.host 0).pauseRate = hr) (hhm : (r.host 0).pause.mean = hm)
    (hy₀ : y₀.Valid r.link01 hr hm lat₀ trk target₀ wU C M₀)
    (hy₁ : y₁.Valid r.link02 hr hm lat₁ trk target₁ wU C M₁) (hwU0 : 0 ≤ wU)
    (hwU : wU + rf_deductUnplayed x lvl shift ≤ rf_weightLevel C)
    (hded : rf_deductUnplayed x lvl shift ≤ 800) (hwU1 : wU ≤ 4000) :
    ENNReal.ofReal ((M₀ + M₁) / 2 - Q)
      ≤ max (coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) C)
          (coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) C) := by
  have hd : coupledUnplMissWeight r.told c (1 / 1000) C ![-x, x]
      ≤ rf_deductUnplayed x lvl shift :=
    rf_coupledUnplMissWeight_le r c hT.nonneg hT.lvl_nonneg (hT.lvl_ge r) hT.shift_nonneg
      hT.shift_ge
  refine le_trans (rf_codedBranch3_ge (rf_stage23_ge_of_certs hhr hhm hT.lat₀ hT.lat₁ hT.trk₀
    hT.trk₁ hT.target₀ hT.target₁ hy₀ hy₁ hw.discontinuities hwU0 hwU1 hT.quad_nonneg hT.quad_ge)
    (rf_dualPoint_admissible hT.nonneg (by rw [hw.sync]; norm_num) hT.admissible hwU0 ?_ ?_))
    (le_max_right _ _)
  · exact (add_le_add le_rfl hd).trans (hwU.trans (rf_weightLevel_le hw hC))
  · rw [hw.missed]
    exact hd.trans hded

/-- The condition of the second coupled branch at no tilt. -/
private theorem rf_fiber_zero_le (hw : ProfileWeights c lat trk) (hC : 0 ≤ C)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt)
    (h : rf_deductFiber C rtt 0 0 0 ≤ rf_weightLevel C) :
    coupledFiberMissWeight r.told (mkRegimeMember r) c (1 / 1000) C (fun _ => 0)
      ≤ effMissedWeight r.told c C (1 / 1000) := by
  have hT := rf_tilt_zero hw hC
  have hd := rf_coupledFiberMissWeight_le r c hT.nonneg hC hT.lvl_nonneg (hT.lvl_ge r)
    hT.shift_nonneg hT.shift_ge hrtt
  rw [hw.sync, show (![-(0 : ℝ), 0] : Fin 2 → ℝ) = fun _ => 0 by
    funext s; fin_cases s <;> simp] at hd
  refine (hd.trans ?_).trans (rf_weightLevel_le hw hC)
  simpa [rf_deductFiber] using h

end Numbers

section Tilts

private theorem rf_excessMult_le (r : RegimeLayout) :
    excessMult r.told.clockTolerance (1 / 1000) ≤ 20012 / 10000 := by
  have h := Real.add_one_le_exp (-(2 * (1 / 20000 : ℝ)))
  rw [Real.exp_neg] at h
  have h' := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h
  change 1 + Real.exp (2 * (1 / 20000)) / (1 - 1 / 1000) ≤ _
  have hd := div_le_div_of_nonneg_right h' (show (0 : ℝ) ≤ 1 - 1 / 1000 by norm_num)
  refine (add_le_add le_rfl hd).trans ?_
  norm_num

/-- The tilt of the low-latency weights: `x` is taken from the latency weight of the first speaker
and added to that of the second. -/
private theorem rf_tilt_lowLatency {C x lvl lat₀ lat₁ Q : ℝ} (hC : 0 ≤ C) (hx0 : 0 ≤ x)
    (hx : x < 1200) (hlvl : 20012 / 10000 * C / 1200 ≤ lvl) (h₀ : 1200 - x = lat₀)
    (h₁ : 1200 + x = lat₁) (hQ : x ^ 2 / 1000000000 = Q) :
    Tilt lowLatencyWeights C x lat₀ lat₁ 0 (1 / 20) (1 / 20) lvl 0 Q := by
  subst h₀ h₁ hQ
  have hl : (lowLatencyWeights.latency : ℝ) = 1200 := rf_lowLatency_profile.latency
  have ht : (lowLatencyWeights.tracking : ℝ) = 0 := rf_lowLatency_profile.tracking
  have hs : (lowLatencyWeights.sync : ℝ) = 250000000 := rf_lowLatency_profile.sync
  have hn : ¬ 0 < (lowLatencyWeights.tracking : ℝ) := by rw [ht]; exact lt_irrefl _
  have hlat : ∀ y, -1200 ≤ y → ((tiltedWeights lowLatencyWeights y).latency : ℝ) = 1200 + y :=
    fun y hy => by
      unfold tiltedWeights
      rw [ite_eq_right hn]
      change ((Real.toNNReal ((lowLatencyWeights.latency : ℝ) + y) : ℝ≥0) : ℝ) = _
      rw [hl, Real.coe_toNNReal _ (by linarith)]
  have htrk : ∀ y, ((tiltedWeights lowLatencyWeights y).tracking : ℝ) = 0 := fun y => by
    unfold tiltedWeights
    rw [ite_eq_right hn]
    exact ht
  have htgt : ∀ y, tiltedTarget lowLatencyWeights (1 / 20) y = 1 / 20 := fun y => by
    unfold tiltedTarget
    rw [ite_eq_right hn]
  have hsh : ∀ y, tiltQuadShift lowLatencyWeights y = 0 := fun y => by
    unfold tiltQuadShift
    rw [ite_eq_right hn]
  have hlvl0 : 0 ≤ 20012 / 10000 * C / 1200 := by positivity
  exact
    { nonneg := hx0
      lat₀ := by rw [hlat _ (by linarith), sub_eq_add_neg]
      lat₁ := hlat _ (by linarith)
      trk₀ := htrk _
      trk₁ := htrk _
      target₀ := htgt _
      target₁ := htgt _
      admissible := fun _ => by rwa [hl]
      lvl_nonneg := hlvl0.trans hlvl
      lvl_ge := fun r => by
        refine le_trans ?_ hlvl
        unfold levelScaleCap
        dsimp only
        rw [ite_eq_right hn, ite_eq_left (by rw [hl]; norm_num), hl]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (rf_excessMult_le r) hC)
          (by norm_num)
      shift_nonneg := le_rfl
      shift_ge := (hsh x).le
      quad_nonneg := by positivity
      quad_ge := by
        unfold dualQuadPen
        rw [ite_eq_left (by rw [hs]; norm_num), hs]
        simp only [hsh, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
        norm_num
        linarith }

/-- The tilt of the lip-sync weights: the target latency of the first speaker rises by
`x / 200000` and that of the second falls by it. -/
private theorem rf_tilt_lipSync {C x lvl target₀ target₁ shift Q : ℝ} (hC : 0 ≤ C) (hx0 : 0 ≤ x)
    (hlvl0 : 0 ≤ lvl) (hlvl : 20012 / 10000 * C / 100000 ≤ lvl ^ 2)
    (h₀ : 1 / 20 + x / 200000 = target₀) (h₁ : 1 / 20 - x / 200000 = target₁)
    (hs : x ^ 2 / 400000 = shift) (hQ : x ^ 2 / 1000000000 + x ^ 2 / 400000 = Q) :
    Tilt lipSyncWeights C x 0 0 100000 target₀ target₁ lvl shift Q := by
  subst h₀ h₁ hs hQ
  have hl : (lipSyncWeights.latency : ℝ) = 0 := rf_lipSync_profile.latency
  have ht : (lipSyncWeights.tracking : ℝ) = 100000 := rf_lipSync_profile.tracking
  have hs : (lipSyncWeights.sync : ℝ) = 250000000 := rf_lipSync_profile.sync
  have hp : 0 < (lipSyncWeights.tracking : ℝ) := by rw [ht]; norm_num
  have hw : ∀ y, tiltedWeights lipSyncWeights y = lipSyncWeights := fun y => by
    unfold tiltedWeights
    rw [ite_eq_left hp]
  have htgt : ∀ y, tiltedTarget lipSyncWeights (1 / 20) y = 1 / 20 - y / 200000 := fun y => by
    unfold tiltedTarget
    rw [ite_eq_left hp, ht]
    norm_num
  have hsh : ∀ y, tiltQuadShift lipSyncWeights y = y ^ 2 / 400000 := fun y => by
    unfold tiltQuadShift
    rw [ite_eq_left hp, ht]
    norm_num
  exact
    { nonneg := hx0
      lat₀ := by rw [hw, hl]
      lat₁ := by rw [hw, hl]
      trk₀ := by rw [hw, ht]
      trk₁ := by rw [hw, ht]
      target₀ := by rw [htgt]; ring
      target₁ := htgt x
      admissible := fun h => absurd h hp.ne'
      lvl_nonneg := hlvl0
      lvl_ge := fun r => by
        unfold levelScaleCap
        dsimp only
        rw [ite_eq_left hp, ht]
        refine Real.sqrt_le_iff.2 ⟨hlvl0, le_trans ?_ hlvl⟩
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (rf_excessMult_le r) hC)
          (by norm_num)
      shift_nonneg := by positivity
      shift_ge := (hsh x).le
      quad_nonneg := by positivity
      quad_ge := by
        unfold dualQuadPen
        rw [ite_eq_left (by rw [hs]; norm_num), hs]
        simp only [hsh, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
        norm_num
        linarith }

end Tilts

section StarAndOutage

/-- The probability that the offsets lie inside their range, when no round trip with the sender
exceeds 9 ms. -/
private theorem rf_interiorProb_ge {r : RegimeLayout}
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ 9 / 1000) :
    ENNReal.ofReal (49999 / 50000) ≤ interiorProb r.told (mkRegimeMember r) :=
  le_interiorProb_of_bounds (rtt_hi := 9 / 1000) (by norm_num [RegimeLayout.told, mkRegimeTold])
    hrtt (by norm_num [RegimeLayout.told, mkRegimeTold, mkRegimeMember])

/-- The asymmetry floor of the star solutions, in closed form. -/
private theorem rf_starFloor_ge {r : RegimeLayout} {c : Weights} {S L : ℝ}
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ 9 / 1000)
    (hS : (c.sync : ℝ) + 2 * (c.tracking : ℝ) = S)
    (hL : L ≤ (49999 / 50000 : ℝ) * (S / 16
      * (r.link01.roundTrip ^ 2 / (2 * r.link01.shape + 1)
        + r.link02.roundTrip ^ 2 / (2 * r.link02.shape + 1)))) :
    ENNReal.ofReal L ≤ interiorProb r.told (mkRegimeMember r)
      * starAsymRisk r.told (mkRegimeMember r) c := by
  subst hS
  have hstar := starAsymRisk_two_speakers (m := r.told) (f := mkRegimeMember r)
    (rf_host0_ne_host1 r) (rf_host_ne_sender r 0) (rf_host_ne_sender r 1) c
  have hlink0 :
      (mkRegimeMember r).roundTrip r.told.sender (r.told.host 0) = r.link01.roundTrip := by
    simp [mkRegimeMember, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect]
  have hlink1 :
      (mkRegimeMember r).roundTrip r.told.sender (r.told.host 1) = r.link02.roundTrip := by
    simp [mkRegimeMember, RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect]
  have hsh0 : r.told.pairShape r.told.sender (r.told.host 0) = r.link01.shape := by
    simp [RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect]
  have hsh1 : r.told.pairShape r.told.sender (r.told.host 1) = r.link02.shape := by
    simp [RegimeLayout.told, mkRegimeTold, RegimeLayout.link, pairSelect]
  rw [hstar, hlink0, hlink1, hsh0, hsh1]
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_left (rf_interiorProb_ge hrtt) _

end StarAndOutage

section Assembly

variable {r : RegimeLayout} {c : Weights} {t : FloorRow} {lat trk rtt : ℝ}

private theorem rf_errorBound_nonneg {lat sq sf C : ℝ} (hlat : 0 ≤ lat) (hsq : 0 ≤ sq)
    (hsf : 0 ≤ sf) (hC : 0 ≤ C) : 0 ≤ rf_errorBound lat sq sf C := by
  unfold rf_errorBound
  have h1 : (0 : ℝ) ≤ (1 - 1 / 20000)⁻¹ / 48000 := by norm_num
  have h2 : (0 : ℝ) ≤ (1 - 2 * (1 / 20000))⁻¹ := by norm_num
  positivity

/-- Every bound of a row follows from certificates for the two speakers and rational inequalities:
`U` bounds a coupled branch, `Ls` the star asymmetry floor on the synchronization weight, `wE` the
missed-sample weight of the end-to-end floor, and `sqE`, `sfE`, `sqC`, `sfC` the square roots in the
two discretization errors. -/
private theorem rf_certifiedFloors_of_numbers {hr hm wE sqE sfE sqC sfC L₀ L₁ U Ls : ℝ}
    {z₀ z₁ : LevelCert} (hw : ProfileWeights c lat trk)
    (hpos : 0 < t.cap ∧ 0 < t.joint ∧ 0 < t.bayes ∧ 0 < t.star ∧ 0 < t.combined ∧ 0 < t.universal
      ∧ 0 < t.starEndToEnd ∧ 0 < t.noArq)
    (hrtt : ∀ h : Fin 3, (mkRegimeMember r).roundTrip r.told.sender h ≤ rtt)
    (hrtt9 : rtt ≤ 9 / 1000)
    (hhr : (r.host 0).pauseRate = hr) (hhm : (r.host 0).pause.mean = hm)
    (hz₀ : z₀.Valid r.link01 hr hm lat trk (1 / 20) wE t.cap L₀)
    (hz₁ : z₁.Valid r.link02 hr hm lat trk (1 / 20) wE t.cap L₁)
    (hwE0 : 0 < wE) (hwE : wE ≤ rf_weightE2E t.cap rtt) (hwE1 : wE ≤ 4000)
    (hasym : 48 * 2 * (250000000 + trk) * rtt ^ 2
      ≤ 800 * (1 - 1 / 1000) * 48000 * (1 - 3 * (1 / 20000)))
    (hJ : t.joint ≤ (L₀ + L₁) / 2)
    (hbayes : ENNReal.ofReal t.bayes ≤ bayesAsymRisk r.told (mkRegimeMember r) c)
    (hstar : t.star ≤ (49999 / 50000 : ℝ) * ((250000000 + 2 * trk) / 16
      * (r.link01.roundTrip ^ 2 / (2 * r.link01.shape + 1)
        + r.link02.roundTrip ^ 2 / (2 * r.link02.shape + 1))))
    (hLs0 : 0 ≤ Ls) (hLs : Ls ≤ (49999 / 50000 : ℝ) * (250000000 / 16
      * (r.link01.roundTrip ^ 2 / (2 * r.link01.shape + 1)
        + r.link02.roundTrip ^ 2 / (2 * r.link02.shape + 1))))
    (hU : ENNReal.ofReal U ≤ max
      (coupledCodedBranch2Floor r.told (mkRegimeMember r) c (1 / 1000) t.cap)
      (coupledCodedBranch3Floor r.told (mkRegimeMember r) c (1 / 1000) t.cap))
    (hfib : rf_deductFiber t.cap rtt 0 0 0 ≤ rf_weightLevel t.cap)
    (hnoArq : ENNReal.ofReal t.noArq ≤ noArqOutageFloor r.told (mkRegimeMember r) c (1 / 1000))
    (hE0 : 0 ≤ sqE ∧ 0 ≤ sfE) (hC0 : 0 ≤ sqC ∧ 0 ≤ sfC)
    (hE : trk * ((1 + (1 - 2 * (1 / 20000))⁻¹ / (1 - 1 / 1000))
        * (t.cap + 8 * 2 * 250000000 * rtt ^ 2)) ≤ sqE ^ 2
      ∧ trk * (t.cap + 8 * 2 * 250000000 * rtt ^ 2) ≤ sfE ^ 2)
    (hC : trk * ((1 + (1 - 2 * (1 / 20000))⁻¹ / (1 - 1 / 1000)) * t.cap) ≤ sqC ^ 2
      ∧ trk * t.cap ≤ sfC ^ 2)
    (h₁ : t.combined ≤ U - rf_errorBound lat sqE sfE (t.cap + 8 * 2 * 250000000 * rtt ^ 2))
    (h₂ : t.universal ≤ U - rf_errorBound lat sqC sfC t.cap)
    (h₃ : t.starEndToEnd ≤ Ls + t.joint
      - rf_errorBound lat sqE sfE (t.cap + 8 * 2 * 250000000 * rtt ^ 2)) :
    CertifiedFloors r c t := by
  have hcap : 0 ≤ t.cap := hpos.1.le
  have hlat : 0 ≤ lat := hw.latency ▸ c.latency.coe_nonneg
  have h9 := fun h => (hrtt h).trans hrtt9
  have hwE2 := hwE.trans (rf_weightE2E_le hw hcap hrtt)
  refine rf_certifiedFloors hpos (rf_codedCoupledCond hw hcap hrtt (hwE0.trans_le hwE) hasym) ?_
    hbayes (rf_starFloor_ge h9 (by rw [hw.sync, hw.tracking]) hstar) hLs0
    (rf_starFloor_ge h9 (by simp [syncWeights, hw.sync]) hLs) hU
    (rf_fiber_zero_le hw hcap hrtt hfib) hnoArq
    (rf_errorBound_nonneg hlat hE0.1 hE0.2 (by positivity))
    (rf_bridgeRateErr_e2e_le hw hcap hrtt hE0.1 hE.1 hE0.2 hE.2)
    (rf_errorBound_nonneg hlat hC0.1 hC0.2 hcap) (rf_bridgeRateErr_le hw hcap hC0.1 hC.1 hC0.2 hC.2)
    h₁ h₂ h₃
  rw [← hw.latency, ← hw.tracking] at hz₀ hz₁
  exact rf_jointLevelAndRxFloor_ge hhr hhm hz₀ hz₁ hw.discontinuities hwE0.le hwE2 hwE1 hJ

end Assembly

/-! ## Floors that do not depend on the level cap -/

section Deployments

private theorem rf_wiredLan_rtt (h : Fin 3) :
    (mkRegimeMember wiredLan).roundTrip wiredLan.told.sender h ≤ 1 / 1000 :=
  rf_rtt_le wiredLan (by norm_num)
    (by norm_num [wiredLan, wiredLink]) (by norm_num [wiredLan, wiredLink]) h

private theorem rf_wiredLan_pause : (wiredLan.host 0).pauseRate = 1 / 300
    ∧ (wiredLan.host 0).pause.mean = 1 / 400 := by
  constructor <;> norm_num [wiredLan, rtWiredHost, DurationLaw.mean,
    DurationLaw.exponential]

private theorem rf_wifi_rtt (h : Fin 3) :
    (mkRegimeMember wifi).roundTrip wifi.told.sender h ≤ 1 / 125 :=
  rf_rtt_le wifi (by norm_num)
    (by norm_num [wifi, wifiLink]) (by norm_num [wifi, wifiLink]) h

private theorem rf_wifi_pause : (wifi.host 0).pauseRate = 1 / 10
    ∧ (wifi.host 0).pause.mean = 1 / 50 := by
  constructor <;> norm_num [wifi, laptopWifiHost, DurationLaw.mean,
    DurationLaw.exponential]

private theorem rf_hybridWiredWifi_rtt (h : Fin 3) :
    (mkRegimeMember hybridWiredWifi).roundTrip hybridWiredWifi.told.sender h ≤ 1 / 125 :=
  rf_rtt_le hybridWiredWifi (by norm_num)
    (by norm_num [hybridWiredWifi, wifiLink]) (by norm_num [hybridWiredWifi, wifiLink]) h

private theorem rf_hybridWiredWifi_pause : (hybridWiredWifi.host 0).pauseRate = 1 / 10
    ∧ (hybridWiredWifi.host 0).pause.mean = 1 / 50 := by
  constructor <;> norm_num [hybridWiredWifi, laptopWifiHost, DurationLaw.mean,
    DurationLaw.exponential]

private theorem rf_mixedSpeakerWifi_rtt (h : Fin 3) :
    (mkRegimeMember mixedSpeakerWifi).roundTrip mixedSpeakerWifi.told.sender h ≤ 1 / 125 :=
  rf_rtt_le mixedSpeakerWifi (by norm_num)
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink])
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink]) h

private theorem rf_mixedSpeakerWifi_pause : (mixedSpeakerWifi.host 0).pauseRate = 1 / 300
    ∧ (mixedSpeakerWifi.host 0).pause.mean = 1 / 400 := by
  constructor <;> norm_num [mixedSpeakerWifi, rtWiredHost, DurationLaw.mean,
    DurationLaw.exponential]

private theorem rf_asymmetricLan_rtt (h : Fin 3) :
    (mkRegimeMember asymmetricLan).roundTrip asymmetricLan.told.sender h ≤ 9 / 1000 :=
  rf_rtt_le asymmetricLan (by norm_num)
    (by norm_num [asymmetricLan, asymLink]) (by norm_num [asymmetricLan, asymLink]) h

private theorem rf_asymmetricLan_pause : (asymmetricLan.host 0).pauseRate = 1 / 300
    ∧ (asymmetricLan.host 0).pause.mean = 1 / 400 := by
  constructor <;> norm_num [asymmetricLan, rtWiredHost, DurationLaw.mean,
    DurationLaw.exponential]

private theorem rf_clusteredWifi_rtt (h : Fin 3) :
    (mkRegimeMember clusteredWifi).roundTrip clusteredWifi.told.sender h ≤ 1 / 125 :=
  rf_rtt_le clusteredWifi (by norm_num)
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink])
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink]) h

private theorem rf_clusteredWifi_pause : (clusteredWifi.host 0).pauseRate = 1 / 10
    ∧ (clusteredWifi.host 0).pause.mean = 1 / 50 := by
  constructor <;> norm_num [clusteredWifi, laptopWifiHost, DurationLaw.mean,
    DurationLaw.exponential]

/-- The receiver floor of `wiredLan` is at least `1.74`. -/
theorem wiredLan_rxXrunFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor wiredLan.told (mkRegimeMember wiredLan) c :=
  rf_rxXrunFloor_ge_of_rtSpeakers
    wiredLan c (by simp [wiredLan, rtWiredHost]) (by simp [wiredLan, rtWiredHost])
    (by simp [wiredLan, rtWiredHost]) (by simp [wiredLan, rtWiredHost]) hcm

/-- The receiver floor of `wifi` is at least `1.74`. -/
theorem wifi_rxXrunFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor wifi.told (mkRegimeMember wifi) c :=
  rf_rxXrunFloor_ge_of_rtSpeakers
    wifi c (by simp [wifi, rtWifiHost]) (by simp [wifi, rtWifiHost]) (by simp [wifi, rtWifiHost])
    (by simp [wifi, rtWifiHost]) hcm

/-- The receiver floor of `hybridWiredWifi` is at least `1.74`. -/
theorem hybridWiredWifi_rxXrunFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) c :=
  rf_rxXrunFloor_ge_of_rtSpeakers
    hybridWiredWifi c (by simp [hybridWiredWifi, rtWiredHost])
    (by simp [hybridWiredWifi, rtWiredHost]) (by simp [hybridWiredWifi, rtWiredHost])
    (by simp [hybridWiredWifi, rtWiredHost]) hcm

/-- The receiver floor of `mixedSpeakerWifi` is at least `1.74`. -/
theorem mixedSpeakerWifi_rxXrunFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) c :=
  rf_rxXrunFloor_ge_of_rtSpeakers
    mixedSpeakerWifi c (by simp [mixedSpeakerWifi, rtWiredHost])
    (by simp [mixedSpeakerWifi, rtWiredHost]) (by simp [mixedSpeakerWifi, rtWifiHost])
    (by simp [mixedSpeakerWifi, rtWifiHost]) hcm

/-- The receiver floor of `asymmetricLan` is at least `1.74`. -/
theorem asymmetricLan_rxXrunFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor asymmetricLan.told (mkRegimeMember asymmetricLan) c :=
  rf_rxXrunFloor_ge_of_rtSpeakers
    asymmetricLan c (by simp [asymmetricLan, rtWiredHost]) (by simp [asymmetricLan, rtWiredHost])
    (by simp [asymmetricLan, rtWiredHost]) (by simp [asymmetricLan, rtWiredHost]) hcm

/-- The receiver floor of `clusteredWifi` is at least `1.74`. -/
theorem clusteredWifi_rxXrunFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 1.74 ≤ rxXrunFloor clusteredWifi.told (mkRegimeMember clusteredWifi) c :=
  rf_rxXrunFloor_ge_of_rtSpeakers
    clusteredWifi c (by simp [clusteredWifi, rtWifiHost]) (by simp [clusteredWifi, rtWifiHost])
    (by simp [clusteredWifi, rtWifiHost]) (by simp [clusteredWifi, rtWifiHost]) hcm

/-- The asymmetry floor of the peer graph of `wiredLan` is at least `0.253`. -/
theorem wiredLan_bayesAsymRisk_ge {c : Weights} (hcs : (c.sync : ℝ) = 250000000) :
    ENNReal.ofReal 0.253
      ≤ bayesAsymRisk wiredLan.told (mkRegimeMember wiredLan) c :=
  rf_regime_bayesAsymRisk_ge
    wiredLan c 19 19 19 0 0 1 (1 / 2) (-1 / 2) _ _ _ (by norm_num) (by norm_num [rf_weightMean])
    (by norm_num [rf_weightSq, rf_scoreSq, wiredLan, wiredLink]) (by norm_num) (by norm_num)
    (by norm_num [wiredLan, wiredLink]) (by norm_num [wiredLan, wiredLink])
    (by norm_num [wiredLan, wiredLink]) rfl rfl (by rw [hcs]; norm_num [rf_weightMean,
    rf_weightSq, rf_scoreSq, wiredLan, wiredLink])

/-- The asymmetry floor of the peer graph of `wifi` is at least `140.6`. -/
theorem wifi_bayesAsymRisk_ge {c : Weights} (hcs : (c.sync : ℝ) = 250000000) :
    ENNReal.ofReal 140.6
      ≤ bayesAsymRisk wifi.told (mkRegimeMember wifi) c :=
  rf_regime_bayesAsymRisk_ge
    wifi c 2 2 2 1 1 1 (1 / 2) (-1 / 2) _ _ _ (by norm_num) (by norm_num [rf_weightMean])
    (by norm_num [rf_weightSq, rf_scoreSq, wifi, wifiLink, wifiPeerLink]) (by norm_num)
    (by norm_num) (by norm_num [wifi, wifiLink, wifiPeerLink]) (by norm_num [wifi, wifiLink,
    wifiPeerLink]) (by norm_num [wifi, wifiLink, wifiPeerLink]) rfl rfl
    (by rw [hcs]; norm_num [rf_weightMean, rf_weightSq, rf_scoreSq, wifi, wifiLink, wifiPeerLink])

/-- The asymmetry floor of the peer graph of `hybridWiredWifi` is at least `0.38`. -/
theorem hybridWiredWifi_bayesAsymRisk_ge {c : Weights} (hcs : (c.sync : ℝ) = 250000000) :
    ENNReal.ofReal 0.38
      ≤ bayesAsymRisk hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) c :=
  rf_regime_bayesAsymRisk_ge
    hybridWiredWifi c 2 2 19 0 0 1 (1 / 2) (-1 / 2) _ _ _ (by norm_num)
    (by norm_num [rf_weightMean]) (by norm_num [rf_weightSq, rf_scoreSq, hybridWiredWifi,
    wifiLink, wiredLink]) (by norm_num) (by norm_num) (by norm_num [hybridWiredWifi, wifiLink,
    wiredLink]) (by norm_num [hybridWiredWifi, wifiLink, wiredLink])
    (by norm_num [hybridWiredWifi, wifiLink, wiredLink]) rfl rfl
    (by rw [hcs]; norm_num [rf_weightMean, rf_weightSq, rf_scoreSq, hybridWiredWifi, wifiLink,
    wiredLink])

/-- The asymmetry floor of the peer graph of `mixedSpeakerWifi` is at least `95.53`. -/
theorem mixedSpeakerWifi_bayesAsymRisk_ge {c : Weights} (hcs : (c.sync : ℝ) = 250000000) :
    ENNReal.ofReal 95.53
      ≤ bayesAsymRisk mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) c :=
  rf_regime_bayesAsymRisk_ge
    mixedSpeakerWifi c 19 2 2 0 1 1 (1 / 400) (-399 / 400) _ _ _ (by norm_num)
    (by norm_num [rf_weightMean]) (by norm_num [rf_weightSq, rf_scoreSq, mixedSpeakerWifi,
    wiredLink, wifiLink, wifiPeerLink]) (by norm_num) (by norm_num)
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink, wifiPeerLink])
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink, wifiPeerLink])
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink, wifiPeerLink]) rfl rfl
    (by rw [hcs]; norm_num [rf_weightMean, rf_weightSq, rf_scoreSq, mixedSpeakerWifi, wiredLink,
    wifiLink, wifiPeerLink])

/-- The asymmetry floor of the peer graph of `asymmetricLan` is at least `0.38`. -/
theorem asymmetricLan_bayesAsymRisk_ge {c : Weights} (hcs : (c.sync : ℝ) = 250000000) :
    ENNReal.ofReal 0.38
      ≤ bayesAsymRisk asymmetricLan.told (mkRegimeMember asymmetricLan) c :=
  rf_regime_bayesAsymRisk_ge
    asymmetricLan c 2 2 19 0 0 1 (1 / 2) (-1 / 2) _ _ _ (by norm_num)
    (by norm_num [rf_weightMean]) (by norm_num [rf_weightSq, rf_scoreSq, asymmetricLan, asymLink,
    wiredLink]) (by norm_num) (by norm_num) (by norm_num [asymmetricLan, asymLink, wiredLink])
    (by norm_num [asymmetricLan, asymLink, wiredLink]) (by norm_num [asymmetricLan, asymLink,
    wiredLink]) rfl rfl (by rw [hcs]; norm_num [rf_weightMean, rf_weightSq, rf_scoreSq,
    asymmetricLan, asymLink, wiredLink])

/-- The asymmetry floor of the peer graph of `clusteredWifi` is at least `140.6`. -/
theorem clusteredWifi_bayesAsymRisk_ge {c : Weights} (hcs : (c.sync : ℝ) = 250000000) :
    ENNReal.ofReal 140.6
      ≤ bayesAsymRisk clusteredWifi.told (mkRegimeMember clusteredWifi) c :=
  rf_regime_bayesAsymRisk_ge
    clusteredWifi c 2 2 2 1 1 1 (1 / 2) (-1 / 2) _ _ _ (by norm_num) (by norm_num [rf_weightMean])
    (by norm_num [rf_weightSq, rf_scoreSq, clusteredWifi, clusteredWifiLink,
    clusteredWifiPeerLink, wifiLink, wifiPeerLink]) (by norm_num) (by norm_num)
    (by norm_num [clusteredWifi, clusteredWifiLink, clusteredWifiPeerLink, wifiLink,
    wifiPeerLink]) (by norm_num [clusteredWifi, clusteredWifiLink, clusteredWifiPeerLink,
    wifiLink, wifiPeerLink]) (by norm_num [clusteredWifi, clusteredWifiLink,
    clusteredWifiPeerLink, wifiLink, wifiPeerLink]) rfl rfl (by rw [hcs]; norm_num [rf_weightMean,
    rf_weightSq, rf_scoreSq, clusteredWifi, clusteredWifiLink, clusteredWifiPeerLink, wifiLink,
    wifiPeerLink])

/-- The outage floor of `wiredLan` is at least `127.8`. -/
theorem wiredLan_noArqOutageFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 127.8
      ≤ noArqOutageFloor wiredLan.told (mkRegimeMember wiredLan) c (1 / 1000) :=
  rf_noArq_ge
    wiredLan c hcm (by norm_num [wiredLan, wiredLink, DurationLaw.exponential])

/-- The outage floor of `wifi` is at least `47592.6`. -/
theorem wifi_noArqOutageFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 47592.6
      ≤ noArqOutageFloor wifi.told (mkRegimeMember wifi) c (1 / 1000) :=
  rf_noArq_ge
    wifi c hcm (by norm_num [wifi, wifiLink, DurationLaw.exponential])

/-- The outage floor of `hybridWiredWifi` is at least `47592.6`. -/
theorem hybridWiredWifi_noArqOutageFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 47592.6
      ≤ noArqOutageFloor hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) c (1 / 1000) :=
  rf_noArq_ge
    hybridWiredWifi c hcm (by norm_num [hybridWiredWifi, wifiLink, DurationLaw.exponential])

/-- The outage floor of `mixedSpeakerWifi` is at least `23860.2`. -/
theorem mixedSpeakerWifi_noArqOutageFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 23860.2
      ≤ noArqOutageFloor mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) c (1 / 1000) :=
  rf_noArq_ge
    mixedSpeakerWifi c hcm
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink, DurationLaw.exponential])

/-- The outage floor of `asymmetricLan` is at least `127.8`. -/
theorem asymmetricLan_noArqOutageFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 127.8
      ≤ noArqOutageFloor asymmetricLan.told (mkRegimeMember asymmetricLan) c (1 / 1000) :=
  rf_noArq_ge
    asymmetricLan c hcm
    (by norm_num [asymmetricLan, asymLink, wiredLink, DurationLaw.exponential])

/-- The outage floor of `clusteredWifi` is at least `43941.4`. -/
theorem clusteredWifi_noArqOutageFloor_ge {c : Weights} (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 43941.4
      ≤ noArqOutageFloor clusteredWifi.told (mkRegimeMember clusteredWifi) c (1 / 1000) :=
  rf_noArq_ge
    clusteredWifi c hcm
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink, clusteredOutage])

end Deployments

/-! ## The twelve rows -/

section Rows

/-- Checks a level certificate. -/
local macro "level_cert" : tactic => `(tactic| (constructor <;> norm_num [Fin.forall_fin_succ,
  Fin.sum_univ_succ, rf_phaseRate, rf_phaseEnd, rf_stallGain, wiredLink, wifiLink, asymLink,
  clusteredWifiLink, clusteredOutage, DurationLaw.exponential, expNegPadeFloor]))

/-- Checks a rational inequality between weights, deductions and discretization errors. -/
local macro "floor_norm" : tactic => `(tactic| norm_num [rf_weightE2E, rf_weightLevel,
  rf_deductFiber, rf_deductUnplayed, rf_errorBound, bridgeMissPlusExpHi, syncMissCoeff])

private theorem rf_level_wiredLan_lowLatency_e2e :
    LevelCert.Valid ⟨![76007, 0, 760, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![118817 / 100, 0, 1183 / 100, 0], ![20173 / 2500, 0, 8073 / 1000, 0], 0, 5424 / 25,
      249997 / 250000⟩ wiredLink (1 / 300) (1 / 400) 1200 0 (1 / 20) (7959 / 10) 240 (435 / 2)
      := by
  level_cert

private theorem rf_level_wiredLan_lowLatency_universal :
    LevelCert.Valid ⟨![152489 / 2, 0, 3812 / 5, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![118817 / 100, 0, 1183 / 100, 0], ![80723 / 10000, 0, 2019 / 250, 0], 0, 5426 / 25,
      249997 / 250000⟩ wiredLink (1 / 300) (1 / 400) 1200 0 (1 / 20) (3992 / 5) 240 (1088 / 5)
      := by
  level_cert

/-- **Certified floors of `wiredLan` under `lowLatencyWeights`.** -/
theorem wiredLan_lowLatency_floors : CertifiedFloors wiredLan lowLatencyWeights
    { cap := 240, joint := 217.5, bayes := 0.253, star := 0.762, combined := 217.1,
      universal := 217.5, starEndToEnd := 217.5, noArq := 127.8 } :=
  rf_certifiedFloors_of_numbers
    (wE := 7959 / 10) (sqE := 0) (sfE := 0) (sqC := 0) (sfC := 0) (Ls := 381 / 500)
    rf_lowLatency_profile (by norm_num) rf_wiredLan_rtt (by norm_num) rf_wiredLan_pause.1
    rf_wiredLan_pause.2 rf_level_wiredLan_lowLatency_e2e rf_level_wiredLan_lowLatency_e2e
    (by norm_num) (by floor_norm) (by norm_num) (by norm_num) (by norm_num)
    (wiredLan_bayesAsymRisk_ge (by norm_num [lowLatencyWeights]))
    (by norm_num [wiredLan, wiredLink]) (by norm_num) (by norm_num [wiredLan, wiredLink])
    (rf_branch2_value rf_lowLatency_profile (by norm_num) (rf_tilt_zero rf_lowLatency_profile
    (by norm_num)) rf_wiredLan_pause.1 rf_wiredLan_pause.2 rf_wiredLan_rtt
    rf_level_wiredLan_lowLatency_universal rf_level_wiredLan_lowLatency_universal (by norm_num)
    (by floor_norm) (by floor_norm) (by norm_num) (by norm_num)
    (rf_interiorProb_ge fun h => (rf_wiredLan_rtt h).trans (by norm_num))
    (wiredLan_bayesAsymRisk_ge (by simp [syncWeights, lowLatencyWeights]))) (by floor_norm)
    (wiredLan_noArqOutageFloor_ge (by norm_num [lowLatencyWeights])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_wiredLan_lipSync_e2e :
    LevelCert.Valid ⟨![151957 / 2, 0, 7597 / 10, 0],
      ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25], ![317327 / 25, 0, 3173 / 25, 0],
      ![5703 / 1000, 0, 5703 / 1000, 0], 1141 / 10000, 16532 / 25, 249997 / 250000⟩ wiredLink
      (1 / 300) (1 / 400) 0 100000 (1 / 20) (3978 / 5) 680 (3338 / 5) := by
  level_cert

private theorem rf_level_wiredLan_lipSync_universal :
    LevelCert.Valid ⟨![76349, 0, 3817 / 5, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![317821 / 25, 0, 3179 / 25, 0], ![57063 / 10000, 0, 2853 / 500, 0], 571 / 5000,
      66251 / 100, 249997 / 250000⟩ wiredLink (1 / 300) (1 / 400) 0 100000 (1 / 20) (1599 / 2) 680
      (6689 / 10) := by
  level_cert

/-- **Certified floors of `wiredLan` under `lipSyncWeights`.** -/
theorem wiredLan_lipSync_floors : CertifiedFloors wiredLan lipSyncWeights
    { cap := 680, joint := 667.6, bayes := 0.253, star := 0.762, combined := 653.4,
      universal := 663, starEndToEnd := 652.8, noArq := 127.8 } :=
  rf_certifiedFloors_of_numbers
    (wE := 3978 / 5) (sqE := 30603) (sfE := 21634) (sqC := 11666) (sfC := 8247) (Ls := 381 / 500)
    rf_lipSync_profile (by norm_num) rf_wiredLan_rtt (by norm_num) rf_wiredLan_pause.1
    rf_wiredLan_pause.2 rf_level_wiredLan_lipSync_e2e rf_level_wiredLan_lipSync_e2e (by norm_num)
    (by floor_norm) (by norm_num) (by norm_num) (by norm_num)
    (wiredLan_bayesAsymRisk_ge (by norm_num [lipSyncWeights])) (by norm_num [wiredLan, wiredLink])
    (by norm_num) (by norm_num [wiredLan, wiredLink]) (rf_branch3_value rf_lipSync_profile
    (by norm_num) (rf_tilt_zero rf_lipSync_profile (by norm_num)) rf_wiredLan_pause.1
    rf_wiredLan_pause.2 rf_level_wiredLan_lipSync_universal rf_level_wiredLan_lipSync_universal
    (by norm_num) (by floor_norm) (by floor_norm) (by norm_num)) (by floor_norm)
    (wiredLan_noArqOutageFloor_ge (by norm_num [lipSyncWeights])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_wifi_lowLatency_e2e :
    LevelCert.Valid ⟨![521713 / 2, 0, 945628 / 5, 0],
      ![101863 / 5000, 101863 / 5000, 14049 / 2000, 14049 / 2000], ![0, 0, 1200, 0],
      ![0, 0, 35033 / 5000, 0], 0, 136777 / 100, 997201 / 1000000⟩ wifiLink (1 / 10) (1 / 50) 1200
      0 (1 / 20) (1107 / 2) 1500 (13687 / 10) := by
  level_cert

private theorem rf_level_wifi_lowLatency_universal :
    LevelCert.Valid ⟨![3427971 / 10, 0, 1243267 / 5, 0],
      ![101863 / 5000, 101863 / 5000, 14049 / 2000, 14049 / 2000], ![0, 0, 1200, 0],
      ![0, 0, 72799 / 10000, 0], 0, 70723 / 50, 997201 / 1000000⟩ wifiLink (1 / 10) (1 / 50) 1200
      0 (1 / 20) (7279 / 10) 1500 (7076 / 5) := by
  level_cert

/-- **Certified floors of `wifi` under `lowLatencyWeights`.** -/
theorem wifi_lowLatency_floors : CertifiedFloors wifi lowLatencyWeights
    { cap := 1500, joint := 1368.7, bayes := 140.6, star := 285.7, combined := 1533.9,
      universal := 1555.3, starEndToEnd := 1632.6, noArq := 47592.6 } :=
  rf_certifiedFloors_of_numbers
    (wE := 1107 / 2) (sqE := 0) (sfE := 0) (sqC := 0) (sfC := 0) (Ls := 2857 / 10)
    rf_lowLatency_profile (by norm_num) rf_wifi_rtt (by norm_num) rf_wifi_pause.1 rf_wifi_pause.2
    rf_level_wifi_lowLatency_e2e rf_level_wifi_lowLatency_e2e (by norm_num) (by floor_norm)
    (by norm_num) (by norm_num) (by norm_num)
    (wifi_bayesAsymRisk_ge (by norm_num [lowLatencyWeights])) (by norm_num [wifi, wifiLink])
    (by norm_num) (by norm_num [wifi, wifiLink]) (rf_branch2_value rf_lowLatency_profile
    (by norm_num) (rf_tilt_zero rf_lowLatency_profile (by norm_num)) rf_wifi_pause.1
    rf_wifi_pause.2 rf_wifi_rtt rf_level_wifi_lowLatency_universal
    rf_level_wifi_lowLatency_universal (by norm_num) (by floor_norm) (by floor_norm) (by norm_num)
    (by norm_num) (rf_interiorProb_ge fun h => (rf_wifi_rtt h).trans (by norm_num))
    (wifi_bayesAsymRisk_ge (by simp [syncWeights, lowLatencyWeights]))) (by floor_norm)
    (wifi_noArqOutageFloor_ge (by norm_num [lowLatencyWeights])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_wifi_lipSync_e2e :
    LevelCert.Valid ⟨![1261292 / 5, 0, 1828793 / 10, 0],
      ![101863 / 5000, 101863 / 5000, 14049 / 2000, 14049 / 2000],
      ![118857 / 100, 0, 7175143 / 100, 0], ![8367 / 1000, 0, 1803 / 625, 0], 4147 / 10000,
      1163999 / 50, 997201 / 1000000⟩ wifiLink (1 / 10) (1 / 50) 0 100000 (1 / 20) (2676 / 5)
      28000 (235057 / 10) := by
  level_cert

private theorem rf_level_wifi_lipSync_universal :
    LevelCert.Valid ⟨![3676049 / 10, 0, 1333378 / 5, 0],
      ![101863 / 5000, 101863 / 5000, 14049 / 2000, 14049 / 2000],
      ![39481 / 50, 0, 3991519 / 50, 0], ![9151 / 1000, 0, 1972 / 625, 0], 4531 / 10000,
      2733551 / 100, 997201 / 1000000⟩ wifiLink (1 / 10) (1 / 50) 0 100000 (1 / 20) (7807 / 10)
      28000 (55161 / 2) := by
  level_cert

/-- **Certified floors of `wifi` under `lipSyncWeights`.** -/
theorem wifi_lipSync_floors : CertifiedFloors wifi lipSyncWeights
    { cap := 28000, joint := 23505.7, bayes := 140.6, star := 285.9, combined := 27439.3,
      universal := 27541.2, starEndToEnd := 23650.2, noArq := 47592.6 } :=
  rf_certifiedFloors_of_numbers
    (wE := 2676 / 5) (sqE := 238394) (sfE := 168523) (sqC := 74854) (sfC := 52916)
    (Ls := 2857 / 10) rf_lipSync_profile (by norm_num) rf_wifi_rtt (by norm_num) rf_wifi_pause.1
    rf_wifi_pause.2 rf_level_wifi_lipSync_e2e rf_level_wifi_lipSync_e2e (by norm_num)
    (by floor_norm) (by norm_num) (by norm_num) (by norm_num)
    (wifi_bayesAsymRisk_ge (by norm_num [lipSyncWeights])) (by norm_num [wifi, wifiLink])
    (by norm_num) (by norm_num [wifi, wifiLink]) (rf_branch3_value rf_lipSync_profile
    (by norm_num) (rf_tilt_zero rf_lipSync_profile (by norm_num)) rf_wifi_pause.1 rf_wifi_pause.2
    rf_level_wifi_lipSync_universal rf_level_wifi_lipSync_universal (by norm_num) (by floor_norm)
    (by floor_norm) (by norm_num)) (by floor_norm)
    (wifi_noArqOutageFloor_ge (by norm_num [lipSyncWeights])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_hybridWiredWifi_lowLatency_universal :
    LevelCert.Valid ⟨![376156, 0, 1364439 / 5, 0],
      ![101863 / 5000, 101863 / 5000, 14049 / 2000, 14049 / 2000], ![0, 0, 1200, 0],
      ![0, 0, 4608 / 625, 0], 0, 143033 / 100, 997201 / 1000000⟩ wifiLink (1 / 10) (1 / 50) 1200 0
      (1 / 20) (7989 / 10) 1500 (14311 / 10) := by
  level_cert

/-- **Certified floors of `hybridWiredWifi` under `lowLatencyWeights`.** -/
theorem hybridWiredWifi_lowLatency_floors : CertifiedFloors hybridWiredWifi lowLatencyWeights
    { cap := 1500, joint := 1368.7, bayes := 0.38, star := 285.7, combined := 1409.3,
      universal := 1430.6, starEndToEnd := 1632.6, noArq := 47592.6 } :=
  rf_certifiedFloors_of_numbers
    (wE := 1107 / 2) (sqE := 0) (sfE := 0) (sqC := 0) (sfC := 0) (Ls := 2857 / 10)
    rf_lowLatency_profile (by norm_num) rf_hybridWiredWifi_rtt (by norm_num)
    rf_hybridWiredWifi_pause.1 rf_hybridWiredWifi_pause.2 rf_level_wifi_lowLatency_e2e
    rf_level_wifi_lowLatency_e2e (by norm_num) (by floor_norm) (by norm_num) (by norm_num)
    (by norm_num) (hybridWiredWifi_bayesAsymRisk_ge (by norm_num [lowLatencyWeights]))
    (by norm_num [hybridWiredWifi, wifiLink]) (by norm_num)
    (by norm_num [hybridWiredWifi, wifiLink]) (rf_branch3_value rf_lowLatency_profile
    (by norm_num) (rf_tilt_zero rf_lowLatency_profile (by norm_num)) rf_hybridWiredWifi_pause.1
    rf_hybridWiredWifi_pause.2 rf_level_hybridWiredWifi_lowLatency_universal
    rf_level_hybridWiredWifi_lowLatency_universal (by norm_num) (by floor_norm) (by floor_norm)
    (by norm_num)) (by floor_norm)
    (hybridWiredWifi_noArqOutageFloor_ge (by norm_num [lowLatencyWeights])) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

/-- **Certified floors of `hybridWiredWifi` under `lipSyncWeights`.** -/
theorem hybridWiredWifi_lipSync_floors : CertifiedFloors hybridWiredWifi lipSyncWeights
    { cap := 28000, joint := 23505.7, bayes := 0.38, star := 285.9, combined := 27439.3,
      universal := 27541.2, starEndToEnd := 23650.2, noArq := 47592.6 } :=
  rf_certifiedFloors_of_numbers
    (wE := 2676 / 5) (sqE := 238394) (sfE := 168523) (sqC := 74854) (sfC := 52916)
    (Ls := 2857 / 10) rf_lipSync_profile (by norm_num) rf_hybridWiredWifi_rtt (by norm_num)
    rf_hybridWiredWifi_pause.1 rf_hybridWiredWifi_pause.2 rf_level_wifi_lipSync_e2e
    rf_level_wifi_lipSync_e2e (by norm_num) (by floor_norm) (by norm_num) (by norm_num)
    (by norm_num) (hybridWiredWifi_bayesAsymRisk_ge (by norm_num [lipSyncWeights]))
    (by norm_num [hybridWiredWifi, wifiLink]) (by norm_num)
    (by norm_num [hybridWiredWifi, wifiLink]) (rf_branch3_value rf_lipSync_profile (by norm_num)
    (rf_tilt_zero rf_lipSync_profile (by norm_num)) rf_hybridWiredWifi_pause.1
    rf_hybridWiredWifi_pause.2 rf_level_wifi_lipSync_universal rf_level_wifi_lipSync_universal
    (by norm_num) (by floor_norm) (by floor_norm) (by norm_num)) (by floor_norm)
    (hybridWiredWifi_noArqOutageFloor_ge (by norm_num [lipSyncWeights])) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_mixedSpeakerWifi_lowLatency_e2e₀ :
    LevelCert.Valid ⟨![528939 / 10, 0, 5289 / 10, 0],
      ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25], ![118817 / 100, 0, 1183 / 100, 0],
      ![4817 / 625, 0, 7711 / 1000, 0], 0, 2083 / 10, 249997 / 250000⟩ wiredLink (1 / 300)
      (1 / 400) 1200 0 (1 / 20) (2763 / 5) 2700 (1044 / 5) := by
  level_cert

private theorem rf_level_mixedSpeakerWifi_lowLatency_e2e₁ :
    LevelCert.Valid ⟨![523353 / 2, 0, 1914559 / 10, 0],
      ![202759 / 10000, 202759 / 10000, 69277 / 10000, 69277 / 10000], ![0, 0, 1200, 0],
      ![0, 0, 70049 / 10000, 0], 0, 138659 / 100, 199993 / 200000⟩ wifiLink (1 / 300) (1 / 400)
      1200 0 (1 / 20) (2763 / 5) 2700 (13913 / 10) := by
  level_cert

private theorem rf_level_mixedSpeakerWifi_lowLatency_universal₀ :
    LevelCert.Valid ⟨![687871 / 10, 0, 3439 / 5, 0],
      ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25], ![1, 0, 0, 0],
      ![9391 / 625, 0, 15063 / 1000, 0], 0, 31 / 100, 249997 / 250000⟩ wiredLink (1 / 300)
      (1 / 400) 1 0 (1 / 20) (7199 / 10) 2700 (3 / 10) := by
  level_cert

private theorem rf_level_mixedSpeakerWifi_lowLatency_universal₁ :
    LevelCert.Valid ⟨![1703288 / 5, 0, 2493589 / 10, 0],
      ![202759 / 10000, 202759 / 10000, 69277 / 10000, 69277 / 10000], ![0, 0, 2399, 0],
      ![0, 0, 65769 / 10000, 0], 0, 262381 / 100, 199993 / 200000⟩ wifiLink (1 / 300) (1 / 400)
      2399 0 (1 / 20) (7199 / 10) 2700 (26333 / 10) := by
  level_cert

/-- **Certified floors of `mixedSpeakerWifi` under `lowLatencyWeights`.** -/
theorem mixedSpeakerWifi_lowLatency_floors : CertifiedFloors mixedSpeakerWifi lowLatencyWeights
    { cap := 2700, joint := 800, bayes := 95.53, star := 143.2, combined := 1390.4,
      universal := 1411.7, starEndToEnd := 921.3, noArq := 23860.2 } :=
  rf_certifiedFloors_of_numbers
    (wE := 2763 / 5) (sqE := 0) (sfE := 0) (sqC := 0) (sfC := 0) (Ls := 716 / 5)
    rf_lowLatency_profile (by norm_num) rf_mixedSpeakerWifi_rtt (by norm_num)
    rf_mixedSpeakerWifi_pause.1 rf_mixedSpeakerWifi_pause.2
    rf_level_mixedSpeakerWifi_lowLatency_e2e₀ rf_level_mixedSpeakerWifi_lowLatency_e2e₁
    (by norm_num) (by floor_norm) (by norm_num) (by norm_num) (by norm_num)
    (mixedSpeakerWifi_bayesAsymRisk_ge (by norm_num [lowLatencyWeights]))
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink]) (by norm_num)
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink]) (rf_branch2_value rf_lowLatency_profile
    (by norm_num) (rf_tilt_lowLatency (x := 1199) (lvl := 45027 / 10000) (lat₀ := 1)
    (lat₁ := 2399) (Q := 1437601 / 1000000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) rf_mixedSpeakerWifi_pause.1
    rf_mixedSpeakerWifi_pause.2 rf_mixedSpeakerWifi_rtt
    rf_level_mixedSpeakerWifi_lowLatency_universal₀
    rf_level_mixedSpeakerWifi_lowLatency_universal₁ (by norm_num) (by floor_norm) (by floor_norm)
    (by norm_num) (by norm_num)
    (rf_interiorProb_ge fun h => (rf_mixedSpeakerWifi_rtt h).trans (by norm_num))
    (mixedSpeakerWifi_bayesAsymRisk_ge (by simp [syncWeights, lowLatencyWeights])))
    (by floor_norm) (mixedSpeakerWifi_noArqOutageFloor_ge (by norm_num [lowLatencyWeights]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by floor_norm) (by floor_norm)
    (by floor_norm)

private theorem rf_level_mixedSpeakerWifi_lipSync_e2e₀ :
    LevelCert.Valid ⟨![98435 / 2, 0, 4921 / 10, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![285146 / 25, 0, 2854 / 25, 0], ![672 / 125, 0, 43 / 8, 0], 269 / 2500, 13914 / 25,
      249997 / 250000⟩ wiredLink (1 / 300) (1 / 400) 0 100000 (1 / 20) (5139 / 10) 59000
      (5623 / 10) := by
  level_cert

private theorem rf_level_mixedSpeakerWifi_lipSync_e2e₁ :
    LevelCert.Valid ⟨![1217033 / 5, 0, 890309 / 5, 0],
      ![202759 / 10000, 202759 / 10000, 69277 / 10000, 69277 / 10000],
      ![119047 / 100, 0, 7172953 / 100, 0], ![333 / 40, 0, 5689 / 2000, 0], 2073 / 5000,
      117071 / 5, 199993 / 200000⟩ wifiLink (1 / 300) (1 / 400) 0 100000 (1 / 20) (5139 / 10)
      59000 23705 := by
  level_cert

private theorem rf_level_mixedSpeakerWifi_lipSync_universal₀ :
    LevelCert.Valid ⟨![343603 / 5, 0, 3436 / 5, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![0, 0, 0, 0], ![1 / 200, 0, 1753 / 100, 0], 7 / 20, 0, 249997 / 250000⟩ wiredLink (1 / 300)
      (1 / 400) 0 100000 (7 / 20) (3596 / 5) 59000 0 := by
  level_cert

private theorem rf_level_mixedSpeakerWifi_lipSync_universal₁ :
    LevelCert.Valid ⟨![3403271 / 10, 0, 1245583 / 5, 0],
      ![202759 / 10000, 202759 / 10000, 69277 / 10000, 69277 / 10000],
      ![76968 / 25, 0, 3094532 / 25, 0], ![7711 / 1000, 0, 26347 / 10000, 0], 3843 / 10000,
      1154947 / 20, 199993 / 200000⟩ wifiLink (1 / 300) (1 / 400) 0 100000 (-1 / 4) (3596 / 5)
      59000 (582527 / 10) := by
  level_cert

/-- **Certified floors of `mixedSpeakerWifi` under `lipSyncWeights`.** -/
theorem mixedSpeakerWifi_lipSync_floors : CertifiedFloors mixedSpeakerWifi lipSyncWeights
    { cap := 59000, joint := 12133.6, bayes := 95.53, star := 143.3, combined := 19972.7,
      universal := 20064.2, starEndToEnd := 12126.7, noArq := 23860.2 } :=
  rf_certifiedFloors_of_numbers
    (wE := 5139 / 10) (sqE := 251068) (sfE := 177483) (sqC := 108658) (sfC := 76812)
    (Ls := 716 / 5) rf_lipSync_profile (by norm_num) rf_mixedSpeakerWifi_rtt (by norm_num)
    rf_mixedSpeakerWifi_pause.1 rf_mixedSpeakerWifi_pause.2 rf_level_mixedSpeakerWifi_lipSync_e2e₀
    rf_level_mixedSpeakerWifi_lipSync_e2e₁ (by norm_num) (by floor_norm) (by norm_num)
    (by norm_num) (by norm_num) (mixedSpeakerWifi_bayesAsymRisk_ge (by norm_num [lipSyncWeights]))
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink]) (by norm_num)
    (by norm_num [mixedSpeakerWifi, wiredLink, wifiLink]) (rf_branch3_value rf_lipSync_profile
    (by norm_num) (rf_tilt_lipSync (x := 60000) (lvl := 10867 / 10000) (target₀ := 7 / 20)
    (target₁ := -1 / 4) (shift := 9000) (Q := 45018 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rf_mixedSpeakerWifi_pause.1 rf_mixedSpeakerWifi_pause.2
    rf_level_mixedSpeakerWifi_lipSync_universal₀ rf_level_mixedSpeakerWifi_lipSync_universal₁
    (by norm_num) (by floor_norm) (by floor_norm) (by norm_num)) (by floor_norm)
    (mixedSpeakerWifi_noArqOutageFloor_ge (by norm_num [lipSyncWeights])) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_asymmetricLan_lowLatency_e2e :
    LevelCert.Valid ⟨![93723 / 2, 0, 2343 / 5, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![118817 / 100, 0, 1183 / 100, 0], ![75863 / 10000, 0, 759 / 100, 0], 0, 20541 / 100,
      999961 / 1000000⟩ asymLink (1 / 300) (1 / 400) 1200 0 (1 / 20) (4891 / 10) 240 (1054 / 5)
      := by
  level_cert

private theorem rf_level_asymmetricLan_lowLatency_universal :
    LevelCert.Valid ⟨![152755 / 2, 0, 7637 / 10, 0],
      ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25], ![118817 / 100, 0, 1183 / 100, 0],
      ![80741 / 10000, 0, 4039 / 500, 0], 0, 5427 / 25, 999961 / 1000000⟩ asymLink (1 / 300)
      (1 / 400) 1200 0 (1 / 20) (3999 / 5) 240 (1112 / 5) := by
  level_cert

/-- **Certified floors of `asymmetricLan` under `lowLatencyWeights`.** -/
theorem asymmetricLan_lowLatency_floors : CertifiedFloors asymmetricLan lowLatencyWeights
    { cap := 240, joint := 210.8, bayes := 0.38, star := 361.5, combined := 195, universal := 222,
      starEndToEnd := 544.9, noArq := 127.8 } :=
  rf_certifiedFloors_of_numbers
    (wE := 4891 / 10) (sqE := 0) (sfE := 0) (sqC := 0) (sfC := 0) (Ls := 723 / 2)
    rf_lowLatency_profile (by norm_num) rf_asymmetricLan_rtt (by norm_num)
    rf_asymmetricLan_pause.1 rf_asymmetricLan_pause.2 rf_level_asymmetricLan_lowLatency_e2e
    rf_level_asymmetricLan_lowLatency_e2e (by norm_num) (by floor_norm) (by norm_num)
    (by norm_num) (by norm_num) (asymmetricLan_bayesAsymRisk_ge (by norm_num [lowLatencyWeights]))
    (by norm_num [asymmetricLan, asymLink]) (by norm_num) (by norm_num [asymmetricLan, asymLink])
    (rf_branch3_value rf_lowLatency_profile (by norm_num) (rf_tilt_zero rf_lowLatency_profile
    (by norm_num)) rf_asymmetricLan_pause.1 rf_asymmetricLan_pause.2
    rf_level_asymmetricLan_lowLatency_universal rf_level_asymmetricLan_lowLatency_universal
    (by norm_num) (by floor_norm) (by floor_norm) (by norm_num)) (by floor_norm)
    (asymmetricLan_noArqOutageFloor_ge (by norm_num [lowLatencyWeights])) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_asymmetricLan_lipSync_e2e :
    LevelCert.Valid ⟨![93647 / 2, 0, 2341 / 5, 0], ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25],
      ![1186139 / 100, 0, 11861 / 100, 0], ![5287 / 1000, 0, 5287 / 1000, 0], 1099 / 10000,
      2175 / 4, 999961 / 1000000⟩ asymLink (1 / 300) (1 / 400) 0 100000 (1 / 20) (4887 / 10) 790
      (2988 / 5) := by
  level_cert

private theorem rf_level_asymmetricLan_lipSync_universal :
    LevelCert.Valid ⟨![152679 / 2, 0, 7633 / 10, 0],
      ![1254 / 25, 1254 / 25, 1254 / 25, 1254 / 25], ![1332687 / 100, 0, 13313 / 100, 0],
      ![56591 / 10000, 0, 283 / 50, 0], 1173 / 10000, 33049 / 50, 999961 / 1000000⟩ asymLink
      (1 / 300) (1 / 400) 0 100000 (1 / 20) (3997 / 5) 790 (1443 / 2) := by
  level_cert

/-- **Certified floors of `asymmetricLan` under `lipSyncWeights`.** -/
theorem asymmetricLan_lipSync_floors : CertifiedFloors asymmetricLan lipSyncWeights
    { cap := 790, joint := 597.6, bayes := 0.38, star := 361.8, combined := 568.7,
      universal := 715.2, starEndToEnd := 806.3, noArq := 127.8 } :=
  rf_certifiedFloors_of_numbers
    (wE := 4887 / 10) (sqE := 254939) (sfE := 180220) (sqC := 12574) (sfC := 8889) (Ls := 723 / 2)
    rf_lipSync_profile (by norm_num) rf_asymmetricLan_rtt (by norm_num) rf_asymmetricLan_pause.1
    rf_asymmetricLan_pause.2 rf_level_asymmetricLan_lipSync_e2e rf_level_asymmetricLan_lipSync_e2e
    (by norm_num) (by floor_norm) (by norm_num) (by norm_num) (by norm_num)
    (asymmetricLan_bayesAsymRisk_ge (by norm_num [lipSyncWeights]))
    (by norm_num [asymmetricLan, asymLink]) (by norm_num) (by norm_num [asymmetricLan, asymLink])
    (rf_branch3_value rf_lipSync_profile (by norm_num) (rf_tilt_zero rf_lipSync_profile
    (by norm_num)) rf_asymmetricLan_pause.1 rf_asymmetricLan_pause.2
    rf_level_asymmetricLan_lipSync_universal rf_level_asymmetricLan_lipSync_universal
    (by norm_num) (by floor_norm) (by floor_norm) (by norm_num)) (by floor_norm)
    (asymmetricLan_noArqOutageFloor_ge (by norm_num [lipSyncWeights])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_clusteredWifi_lowLatency_e2e :
    LevelCert.Valid ⟨![2601987 / 10, 0, 520397 / 10, 563254 / 5],
      ![101863 / 5000, 101863 / 5000, 101863 / 5000, 23527 / 10000], ![0, 0, 0, 1200],
      ![0, 0, 0, 26981 / 5000], 0, 326239 / 100, 997201 / 1000000⟩ clusteredWifiLink (1 / 10)
      (1 / 50) 1200 0 (1 / 20) (5521 / 10) 3500 3258 := by
  level_cert

private theorem rf_level_clusteredWifi_lowLatency_universal :
    LevelCert.Valid ⟨![3411527 / 10, 0, 136461 / 2, 738973 / 5],
      ![101863 / 5000, 101863 / 5000, 101863 / 5000, 23527 / 10000], ![0, 0, 0, 1200],
      ![0, 0, 0, 2267 / 400], 0, 340077 / 100, 997201 / 1000000⟩ clusteredWifiLink (1 / 10)
      (1 / 50) 1200 0 (1 / 20) (3622 / 5) 3500 3396 := by
  level_cert

/-- **Certified floors of `clusteredWifi` under `lowLatencyWeights`.** -/
theorem clusteredWifi_lowLatency_floors : CertifiedFloors clusteredWifi lowLatencyWeights
    { cap := 3500, joint := 3258, bayes := 140.6, star := 285.7, combined := 3514.5,
      universal := 3535.9, starEndToEnd := 3521.7, noArq := 43941.4 } :=
  rf_certifiedFloors_of_numbers
    (wE := 5521 / 10) (sqE := 0) (sfE := 0) (sqC := 0) (sfC := 0) (Ls := 2857 / 10)
    rf_lowLatency_profile (by norm_num) rf_clusteredWifi_rtt (by norm_num)
    rf_clusteredWifi_pause.1 rf_clusteredWifi_pause.2 rf_level_clusteredWifi_lowLatency_e2e
    rf_level_clusteredWifi_lowLatency_e2e (by norm_num) (by floor_norm) (by norm_num)
    (by norm_num) (by norm_num) (clusteredWifi_bayesAsymRisk_ge (by norm_num [lowLatencyWeights]))
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink]) (by norm_num)
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink]) (rf_branch2_value
    rf_lowLatency_profile (by norm_num) (rf_tilt_zero rf_lowLatency_profile (by norm_num))
    rf_clusteredWifi_pause.1 rf_clusteredWifi_pause.2 rf_clusteredWifi_rtt
    rf_level_clusteredWifi_lowLatency_universal rf_level_clusteredWifi_lowLatency_universal
    (by norm_num) (by floor_norm) (by floor_norm) (by norm_num) (by norm_num)
    (rf_interiorProb_ge fun h => (rf_clusteredWifi_rtt h).trans (by norm_num))
    (clusteredWifi_bayesAsymRisk_ge (by simp [syncWeights, lowLatencyWeights]))) (by floor_norm)
    (clusteredWifi_noArqOutageFloor_ge (by norm_num [lowLatencyWeights])) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

private theorem rf_level_clusteredWifi_lipSync_e2e :
    LevelCert.Valid ⟨![2393377 / 10, 0, 95735 / 2, 517973 / 5],
      ![101863 / 5000, 101863 / 5000, 101863 / 5000, 23527 / 10000],
      ![40663 / 100, 0, 0, 8251337 / 100], ![1877 / 200, 0, 0, 1083 / 1000], 2323 / 5000,
      5192647 / 100, 997201 / 1000000⟩ clusteredWifiLink (1 / 10) (1 / 50) 0 100000 (1 / 20)
      (5077 / 10) 68000 (260559 / 5) := by
  level_cert

private theorem rf_level_clusteredWifi_lipSync_universal :
    LevelCert.Valid ⟨![1773421 / 5, 0, 354684 / 5, 1536689 / 10],
      ![101863 / 5000, 101863 / 5000, 101863 / 5000, 23527 / 10000],
      ![5227 / 50, 0, 0, 4998773 / 50], ![2783 / 250, 0, 0, 6427 / 5000], 344 / 625, 1342677 / 20,
      997201 / 1000000⟩ clusteredWifiLink (1 / 10) (1 / 50) 0 100000 (1 / 20) (3766 / 5) 68000
      (673451 / 10) := by
  level_cert

/-- **Certified floors of `clusteredWifi` under `lipSyncWeights`.** -/
theorem clusteredWifi_lipSync_floors : CertifiedFloors clusteredWifi lipSyncWeights
    { cap := 68000, joint := 52111.8, bayes := 140.6, star := 285.9, combined := 67192.5,
      universal := 67281.9, starEndToEnd := 52244.9, noArq := 43941.4 } :=
  rf_certifiedFloors_of_numbers
    (wE := 5077 / 10) (sqE := 254629) (sfE := 180001) (sqC := 116652) (sfC := 82463)
    (Ls := 2857 / 10) rf_lipSync_profile (by norm_num) rf_clusteredWifi_rtt (by norm_num)
    rf_clusteredWifi_pause.1 rf_clusteredWifi_pause.2 rf_level_clusteredWifi_lipSync_e2e
    rf_level_clusteredWifi_lipSync_e2e (by norm_num) (by floor_norm) (by norm_num) (by norm_num)
    (by norm_num) (clusteredWifi_bayesAsymRisk_ge (by norm_num [lipSyncWeights]))
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink]) (by norm_num)
    (by norm_num [clusteredWifi, clusteredWifiLink, wifiLink]) (rf_branch3_value
    rf_lipSync_profile (by norm_num) (rf_tilt_zero rf_lipSync_profile (by norm_num))
    rf_clusteredWifi_pause.1 rf_clusteredWifi_pause.2 rf_level_clusteredWifi_lipSync_universal
    rf_level_clusteredWifi_lipSync_universal (by norm_num) (by floor_norm) (by floor_norm)
    (by norm_num)) (by floor_norm)
    (clusteredWifi_noArqOutageFloor_ge (by norm_num [lipSyncWeights])) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by floor_norm) (by floor_norm) (by floor_norm)

end Rows

/-! ## Lower bounds on the expected cost -/

section ExpectedCost

variable {r : RegimeLayout} {c : Weights} {t : FloorRow} (h : CertifiedFloors r c t)
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {world : Ω → World (Fin 3) 2}
  (hW : Holds r.told (mkRegimeMember r) P world) {lookahead : ℕ+}
include h hW

/-- Every compared coded solution costs at least the universal floor. -/
theorem CertifiedFloors.coded_expectedCost_ge {Msg : Type} {σ : CodedSolution (Fin 3) 2 Msg}
    (hσ : CodedCompared r.told (mkRegimeMember r) lookahead c (1 / 1000) Msg σ) :
    ENNReal.ofReal t.universal ≤ σ.expectedCost P world lookahead c :=
  h.universal.trans (universalCodedFloor_le_expectedCost hσ hW)

/-- Every compared uncoded solution costs at least the universal floor. -/
theorem CertifiedFloors.expectedCost_ge {Msg : Type} {τ : Solution (Fin 3) 2 Msg}
    (hτ : Compared r.told (mkRegimeMember r) lookahead c (1 / 1000) Msg τ) :
    ENNReal.ofReal t.universal ≤ τ.expectedCost P world lookahead c :=
  h.universalUncoded.trans (universalUncodedFloor_le_expectedCost hτ hW)

/-- Every compared solution that exchanges messages only with the sender costs at least the largest
of the universal floor, the star asymmetry floor and the star end-to-end floor. -/
theorem CertifiedFloors.star_expectedCost_ge {Msg : Type} {τ : Solution (Fin 3) 2 Msg}
    (hτ : Compared r.told (mkRegimeMember r) lookahead c (1 / 1000) Msg τ) (hstar : τ.IsStar 0) :
    ENNReal.ofReal (max t.universal (max t.star t.starEndToEnd))
      ≤ τ.expectedCost P world lookahead c := by
  rw [ENNReal.ofReal_max, ENNReal.ofReal_max]
  refine max_le (h.expectedCost_ge hW hτ) (max_le ?_ ?_)
  · exact h.star.trans (Compared.star_asymmetry_lower_bound hτ hstar hW (mkRegimeTold_covers _ _ _)
      (by norm_num) (by norm_num) (by norm_num) h.codedCond.2.2.2.2.2.2)
  · exact h.starEndToEnd.trans (Compared.star_end_to_end_lower_bound hτ hstar hW
      (mkRegimeTold_covers _ _ _) (by norm_num) (by norm_num) (by norm_num) h.pos.1.le
      h.codedCond.2.2.2.2.1 h.codedCond.2.2.2.2.2.1)

/-- Every compared coded solution that exchanges messages only with the sender costs at least the
larger of the universal floor and the star end-to-end floor. -/
theorem CertifiedFloors.coded_star_expectedCost_ge {Msg : Type} {σ : CodedSolution (Fin 3) 2 Msg}
    (hσ : CodedCompared r.told (mkRegimeMember r) lookahead c (1 / 1000) Msg σ)
    (hstar : σ.IsStar 0) :
    ENNReal.ofReal (max t.universal t.starEndToEnd) ≤ σ.expectedCost P world lookahead c := by
  rw [ENNReal.ofReal_max]
  exact max_le (h.coded_expectedCost_ge hW hσ) (h.starEndToEnd.trans
    (CodedCompared.star_end_to_end_lower_bound hσ hstar hW (mkRegimeTold_covers _ _ _)
      (by norm_num) (by norm_num) (by norm_num) h.pos.1.le h.codedCond.2.2.2.2.1
      h.codedCond.2.2.2.2.2.1))

/-- The star floors for the fixed-delay baseline. -/
theorem CertifiedFloors.fixedDelay_star_expectedCost_ge
    (p : Unisono.Solutions.FixedDelay.Params (Fin 3)) (hps : p.sender = 0)
    (hτ : Compared r.told (mkRegimeMember r) lookahead c (1 / 1000)
      Unisono.Solutions.FixedDelay.Payload (Unisono.Solutions.FixedDelay.solution p)) :
    ENNReal.ofReal (max t.universal (max t.star t.starEndToEnd))
      ≤ (Unisono.Solutions.FixedDelay.solution p : Solution (Fin 3) 2 _).expectedCost
          P world lookahead c :=
  h.star_expectedCost_ge hW hτ (hps ▸ fixedDelay_isStar p)

/-- The star floors for the star controller. -/
theorem CertifiedFloors.controller_star_expectedCost_ge
    (p : Unisono.Solutions.FixedDelay.Params (Fin 3)) (hps : p.sender = 0)
    (clockEst : Unisono.Solutions.Controller.ClockEstimator)
    (deviceEst : Unisono.Solutions.Controller.DeviceEstimator)
    (levelRule : Unisono.Solutions.Controller.LevelRule (Fin 3) 2)
    (hτ : Compared r.told (mkRegimeMember r) lookahead c (1 / 1000)
      Unisono.Solutions.Controller.Payload
      (Unisono.Solutions.Controller.solution p clockEst deviceEst levelRule)) :
    ENNReal.ofReal (max t.universal (max t.star t.starEndToEnd))
      ≤ (Unisono.Solutions.Controller.solution p clockEst deviceEst levelRule).expectedCost
          P world lookahead c :=
  h.star_expectedCost_ge hW hτ
    (hps ▸ Unisono.Solutions.Controller.isStar p clockEst deviceEst levelRule)

/-- The star floors for the combined star controller. -/
theorem CertifiedFloors.combined_star_expectedCost_ge
    (p : Unisono.Solutions.FixedDelay.Params (Fin 3)) (hps : p.sender = 0)
    (s : Unisono.Solutions.Controller.TimingSettings)
    (q : Unisono.Solutions.Controller.LevelSettings) (share u_f J : ℝ)
    (hτ : Compared r.told (mkRegimeMember r) lookahead c (1 / 1000)
      Unisono.Solutions.Controller.Payload
      (Unisono.Solutions.Controller.combined p s q share u_f J)) :
    ENNReal.ofReal (max t.universal (max t.star t.starEndToEnd))
      ≤ (Unisono.Solutions.Controller.combined p s q share u_f J :
          Solution (Fin 3) 2 _).expectedCost P world lookahead c :=
  h.star_expectedCost_ge hW hτ
    (hps ▸ Unisono.Solutions.Controller.combined_isStar p s q share u_f J)

/-- The star floors for the production core without peers. -/
theorem CertifiedFloors.core_no_peers_expectedCost_ge
    (p : Unisono.Solutions.Core.Params (Fin 3)) (N M K : Aeneas.Std.Usize) (hps : p.sender = 0)
    (hno : ∀ i, p.peers i = [])
    (hτ : Compared r.told (mkRegimeMember r) lookahead c (1 / 1000) Unisono.Solutions.Core.CoreMsg
      (Unisono.Solutions.Core.solution p N M K)) :
    ENNReal.ofReal (max t.universal (max t.star t.starEndToEnd))
      ≤ (Unisono.Solutions.Core.solution p N M K : Solution (Fin 3) 2 _).expectedCost
          P world lookahead c :=
  h.star_expectedCost_ge hW hτ (hps ▸ Unisono.Solutions.Core.isStar_of_no_peers p N M K hno)

/-- The outage floor for the fixed-delay baseline, for any number of copies. -/
theorem CertifiedFloors.fixedDelay_expectedCost_ge
    (p : Unisono.Solutions.FixedDelay.Params (Fin 3)) (hps : p.sender = 0)
    (hslew0 : 0 ≤ p.slew) (hslew : p.slew ≤ 1 / 1000) (lookahead : ℕ+) :
    ENNReal.ofReal t.noArq ≤ (Unisono.Solutions.FixedDelay.solution p :
      Solution (Fin 3) 2 Unisono.Solutions.FixedDelay.Payload).expectedCost P world lookahead c :=
  h.noArq.trans (fixedDelay_expectedCost_ge_noArqOutageFloor
    (by norm_num [RegimeLayout.told, mkRegimeTold]) hW p hps hslew0 hslew (by norm_num) lookahead c)

/-- The outage floor for the combined star controller, for any number of copies. -/
theorem CertifiedFloors.combined_expectedCost_ge
    (p : Unisono.Solutions.FixedDelay.Params (Fin 3)) (hps : p.sender = 0)
    (s : Unisono.Solutions.Controller.TimingSettings)
    (q : Unisono.Solutions.Controller.LevelSettings) (share J : ℝ) (hJ : 1 ≤ J)
    (lookahead : ℕ+) :
    ENNReal.ofReal t.noArq ≤ (Unisono.Solutions.Controller.combined p s q share (1 / 1000) J :
      Solution (Fin 3) 2 Unisono.Solutions.Controller.Payload).expectedCost P world lookahead c :=
  h.noArq.trans (controller_combined_expectedCost_ge_noArqOutageFloor
    (by norm_num [RegimeLayout.told, mkRegimeTold]) hW p hps s q share (by norm_num) (by norm_num)
    hJ lookahead c)

omit h in
/-- Silence costs at least `38398080` per second in every deployment. -/
theorem silence_expectedCost_ge (hcm : (c.missed : ℝ) = 800) :
    ENNReal.ofReal 38398080
      ≤ (silenceSolution : Solution (Fin 3) 2 Unit).expectedCost P world lookahead c := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (silenceSolution_expectedCost_ge hW lookahead c (by norm_num))
  have hexp := Real.add_one_le_exp (-(1 / 20000 : ℝ))
  change _ ≤ (c.missed : ℝ) * 48000 * Real.exp (-(1 / 20000))
  rw [hcm]
  linarith

end ExpectedCost

end Unisono.Solutions.Adaptive
