/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunDeviceLags
public import Unisono.Solutions.Adaptive.RunTimerBlocks

/-!
# The square of the handover lag grows slower than linearly

`timerBlocks_le` of `Unisono.Solutions.Adaptive.RunTimerBlocks` bounds the capture blocks handed
over since the last timer event of the sender by the handover lag, and the cost bound of a run
asks that the square of that count grow slower than linearly. This file shows that the square of
the handover lag does, almost surely in the streaming model, and removes the count from the
hypotheses of the cost bound.

* `ae_sublinear_of_summable`: the first Borel–Cantelli lemma, for variables whose probabilities
  of exceeding `η n` are summable for every `η > 0`.
* `ae_sublinear_sq_of_expTail`: the squares of variables with one exponential tail are almost
  surely sublinear.
* `ae_growthRateLe_handed_lag_sq`: the square of the handover lag grows slower than linearly,
  almost surely.
* `run_cost_le_of_square_lags`: `run_cost_le_of_lags` without a hypothesis on the blocks handed
  over since the last timer event of the sender.

What this file does not show: the rates of the remaining counts.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

/-! ## Borel–Cantelli for squares -/

/-- `e^(-y) ≤ 256 / (256 + y⁴)` for `y ≥ 0`, from `1 + y / 4 ≤ e^(y / 4)`. -/
theorem exp_neg_le_div_pow_four {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 256 / (256 + y ^ 4) := by
  have h1 : 1 + y / 4 ≤ Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
  have h2 : (1 + y / 4) ^ 4 ≤ Real.exp (y / 4) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h3 : Real.exp (y / 4) ^ 4 = Real.exp y := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h4 : 1 + y ^ 4 / 256 ≤ (1 + y / 4) ^ 4 := by
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  linarith

/-- **Variables that seldom exceed a linear bound are almost surely sublinear**
(`ae_sublinear_of_summable`). If the probabilities of `V n > η n` are summable for every `η > 0`,
then almost surely, for every `η > 0`, there is a constant `b` with `V n ≤ η n + b` for all `n`.
This is the first Borel–Cantelli lemma. -/
theorem ae_sublinear_of_summable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : ℕ → Ω → ℝ}
    (hsum : ∀ η : ℝ, 0 < η → ∑' n : ℕ, P {ω | η * n < V n ω} ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ n : ℕ, V n ω ≤ η * n + b := by
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ω ∉ {ω | (1 / ((j : ℝ) + 1)) * n < V n ω} := fun j =>
    ae_eventually_notMem (hsum _ (by positivity))
  filter_upwards [ae_all_iff.2 hj] with ω hω η hη
  obtain ⟨j, hjη⟩ := exists_nat_one_div_lt hη
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hω j)
  refine ⟨∑ i ∈ range n₀, |V i ω|, fun n => ?_⟩
  have hb : 0 ≤ ∑ i ∈ range n₀, |V i ω| := sum_nonneg fun i _ => abs_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases lt_or_ge n n₀ with h | h
  · have h1 : |V n ω| ≤ ∑ i ∈ range n₀, |V i ω| :=
      single_le_sum (f := fun i => |V i ω|) (fun i _ => abs_nonneg _) (mem_range.2 h)
    nlinarith [le_abs_self (V n ω)]
  · have h1 : V n ω ≤ 1 / ((j : ℝ) + 1) * n := not_lt.1 (hn₀ n h)
    have h2 : 1 / ((j : ℝ) + 1) * n ≤ η * n := mul_le_mul_of_nonneg_right hjη.le hn
    linarith

/-- **The squares of variables with one exponential tail are almost surely sublinear**
(`ae_sublinear_sq_of_expTail`). If `P (V n > x) ≤ C exp (-α x)` for every `n` and `x ≥ 0`, with
`α > 0`, then almost surely, for every `η > 0`, there is a constant `b` with
`max 0 (V n) ^ 2 ≤ η n + b` for all `n`: the probability of `V n > √(η n)` is of the order of
`1 / n²`. -/
theorem ae_sublinear_sq_of_expTail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hV : ∀ n (x : ℝ), 0 ≤ x → P {ω | x < V n ω} ≤ ENNReal.ofReal (C * Real.exp (-α * x))) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ b : ℝ, ∀ n : ℕ, max 0 (V n ω) ^ 2 ≤ η * n + b := by
  refine ae_sublinear_of_summable (V := fun n ω => max 0 (V n ω) ^ 2) fun η hη => ?_
  set c : ℝ := α ^ 4 * η ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set K : ℝ := 2 + 512 / c with hK
  have hK2 : 2 ≤ K := by
    have : 0 ≤ 512 / c := by positivity
    linarith
  have hKc : K * c = 2 * c + 512 := by
    rw [hK]
    field_simp
  have hsum : Summable fun n : ℕ => C * K * (1 / (((n + 1 : ℕ) : ℝ)) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left (C * K)
  have hterm : ∀ n : ℕ, P {ω | η * n < max 0 (V n ω) ^ 2}
      ≤ ENNReal.ofReal (C * K * (1 / (((n + 1 : ℕ) : ℝ)) ^ 2)) := fun n => by
    have hn : (0 : ℝ) ≤ η * n := mul_nonneg hη.le (Nat.cast_nonneg n)
    have hsub : {ω | η * n < max 0 (V n ω) ^ 2} ⊆ {ω | Real.sqrt (η * n) < V n ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 : Real.sqrt (η * n) < max 0 (V n ω) := by
        have := Real.sqrt_lt_sqrt hn hω
        rwa [Real.sqrt_sq (le_max_left 0 _)] at this
      rcases max_cases 0 (V n ω) with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h2] at h1
        exact absurd h1 (not_lt.2 (Real.sqrt_nonneg _))
      · rwa [h2] at h1
    refine ((measure_mono hsub).trans (hV n _ (Real.sqrt_nonneg _))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h3 := exp_neg_le_div_pow_four
      (mul_nonneg hα.le (Real.sqrt_nonneg (η * n)))
    have h4 : (α * Real.sqrt (η * n)) ^ 4 = c * (n : ℝ) ^ 2 := by
      have hs : Real.sqrt (η * n) ^ 2 = η * n := Real.sq_sqrt hn
      calc (α * Real.sqrt (η * n)) ^ 4 = α ^ 4 * (Real.sqrt (η * n) ^ 2) ^ 2 := by ring
        _ = c * (n : ℝ) ^ 2 := by rw [hs, hc]; ring
    rw [h4, ← neg_mul] at h3
    have hpos : (0 : ℝ) < 256 + c * (n : ℝ) ^ 2 := by positivity
    have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have h5 : 256 / (256 + c * (n : ℝ) ^ 2) ≤ K * (1 / ((n : ℝ) + 1) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ hpos hn1]
      have h6 : K * (256 + c * (n : ℝ) ^ 2) = 256 * K + (2 * c + 512) * (n : ℝ) ^ 2 := by
        rw [← hKc]
        ring
      rw [h6]
      nlinarith [sq_nonneg ((n : ℝ) - 1), mul_nonneg hc0.le (sq_nonneg (n : ℝ))]
    have h7 := mul_le_mul_of_nonneg_left (h3.trans h5) hC
    push_cast
    linarith
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-! ## The handover lag -/

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **The square of the handover lag grows slower than linearly, almost surely**
(`ae_growthRateLe_handed_lag_sq`): in the worlds built from the streaming model, when the handling
jitter of the capture device and the pauses of the sender have exponential moments and the pauses
leave the sender idle part of the time. -/
theorem ae_growthRateLe_handed_lag_sq (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsubH : SubExpLaw (f.hostPauseLength m.sender) θh Mh)
    (hgap : f.hostPauseRate m.sender * (Mh - 1) < θh) :
    ∀ᵐ ω ∂P, GrowthRateLe (fun j => ((world ω).source.handed j
      - (world ω).source.capture ((world ω).source.first j)) ^ 2) 0 := by
  obtain ⟨C, α, hC, hα, htail⟩ := exists_handed_lag_tail hD hsubD hsubH hgap
  have hsub := ae_sublinear_sq_of_expTail (P := P)
    (V := fun b ω => (D ω).handedAtM f b
      - (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1)) hC hα htail
  filter_upwards [hsub, hD.ae_regular] with ω hω hd η hη
  obtain ⟨c, hc⟩ := hω (η / 2) (half_pos hη)
  have hw := (hB ω).toDevices
  set K : ℝ := (m.devBlockSize none : ℝ) * (Real.exp m.clockTolerance / m.rate) with hK
  refine ⟨2 * c + 2 * K ^ 2, fun j => ?_⟩
  have h1 := hc j
  have hbs := m.devBlockSize_pos none
  have hidx : (j + 1) * m.devBlockSize none - 1 = j * m.devBlockSize none
      + (m.devBlockSize none - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 := (devices_capture_add_bounds hw hd (j * m.devBlockSize none)
    (m.devBlockSize none - 1)).2
  rw [← hidx, devices_capture_eq_captureAt hw hd, devices_capture_eq_captureAt hw hd] at h2
  have h3 : ((m.devBlockSize none - 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate) ≤ K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _)
      (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
  have h0 := devices_capture_first_le_handed hw j
  have h4 : (world ω).source.handed j - (world ω).source.capture ((world ω).source.first j)
      ≤ max 0 ((D ω).handedAtM f j - (D ω).captureAt f ((j + 1) * m.devBlockSize none - 1))
        + K := by
    have h5 := le_max_right 0
      ((D ω).handedAtM f j - (D ω).captureAt f ((j + 1) * m.devBlockSize none - 1))
    rw [handed_eq_handedAtM (hB ω) hex hd (hD.shaped ω) j, hw.capture_first,
      devices_capture_eq_captureAt hw hd]
    linarith
  have h6 := le_max_left 0
    ((D ω).handedAtM f j - (D ω).captureAt f ((j + 1) * m.devBlockSize none - 1))
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  show ((world ω).source.handed j - (world ω).source.capture ((world ω).source.first j)) ^ 2
    ≤ (0 + η) * j + (2 * c + 2 * K ^ 2)
  set x := (world ω).source.handed j - (world ω).source.capture ((world ω).source.first j)
  set z := max 0 ((D ω).handedAtM f j - (D ω).captureAt f ((j + 1) * m.devBlockSize none - 1))
  have hx0 : 0 ≤ x := sub_nonneg.2 h0
  have h7 : x ^ 2 ≤ (z + K) ^ 2 := pow_le_pow_left₀ hx0 h4 2
  nlinarith [sq_nonneg (z - K)]

/-! ## The cost bound without the count of blocks since the last timer event -/

variable {d : Draw H R} {w : World H R} {la : ℕ+} {c : Weights}
  {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

omit [Countable H] in
/-- **The long-run cost of a run from lags that grow slower than linearly, the handover lag in
square** (`run_cost_le_of_square_lags`): `run_cost_le_of_lags` with the blocks handed over since
the last timer event of the sender bounded by `timerBlocks_le_timerBlockBound`. -/
theorem run_cost_le_of_square_lags (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : ∀ r, RunRequests m w la c u adaptTime r (B r) (n r)) (hu1 : u < 1)
    (hg : 0 ≤ optGain c m.rate) (hh : 0 < optGainE c m.rate)
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hEρ : E ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (hpass : ∀ T : Time, ∃ s, T < (adaptiveCodedSolution (ToldConfig.ofTold m)
      (paramsOfTold m la c u adaptTime)).eventTime w la s)
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick) (hT : 0 < adaptTime)
    (hbd : 0 < (ToldConfig.ofTold m).blockDur)
    (htl : 0 ≤ m.targetLatency) {θ ε δ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (σ : Fin R → ℝ) (σ₀ : ℝ) {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (hδ : ∀ j, w.source.capture (j + 1) - w.source.capture j ≤ δ)
    (htgt : ∀ j, w.target j = m.targetLatency) {amin cmax : ℝ} (hamin0 : 0 ≤ amin)
    (hamin : ∀ z, amin ≤ holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z)
    (hcmax : ∀ z, holdCost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) z ≤ cmax)
    (y : Decision R) {C : ℝ}
    (hCα : δ * (1 + ε) * (1 + θ) * ((ToldConfig.ofTold m).capBlock : ℝ) * (R : ℝ)⁻¹ ≤ C)
    (hCβ : (R : ℝ)⁻¹ * lateBlockCost m la c u Δ ρ χ
      ≤ C * ((paramsOfTold m la c u adaptTime).weights.missed
        + (paramsOfTold m la c u adaptTime).weights.discontinuities))
    (hfin : w.accruedCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c 0 ≠ ⊤)
    {L : Fin R → ℕ → ℝ} (hL : ∀ r, GrowthRateLe (L r) 0)
    (hcov : ∀ r (T : Time), ∃ K : ℕ, ∀ k, K ≤ k → T + L r k ≤ (w.speaker r).out k)
    (hlat : ∀ r k x, (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (w.speaker r).out k - w.captured x ≤ L r k)
    (hV2 : GrowthRateLe
      (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2) 0)
    (hW : ∀ r, GrowthRateLe
      (fun j => (w.speaker r).asked j - (w.speaker r).out ((w.speaker r).first j)) 0)
    {F : ℕ → ℝ}
    (hF : ∀ N, ∀ t ≤ senderRound m w la c u adaptTime
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) + 1,
      (runObsRecords (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (roundEnds m w la c u adaptTime (stepAfter _ w la hpass (coverTime hw hd L hcov B N)))
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N))
        (senderRound m w la c u adaptTime
          (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) + 1)).inFlight t ≤ F N)
    {q φ μ a₁ a₂ : Fin R → ℝ}
    (hq : ∀ r, 0 ≤ q r) (hφ : ∀ r, 0 ≤ φ r) (hμ : ∀ r, 0 ≤ μ r) (ha₁ : ∀ r, 0 ≤ a₁ r)
    (ha₂ : ∀ r, 0 ≤ a₂ r)
    (hFr : GrowthRateLe F 0)
    (hlate : ∀ r, GrowthRateLe (fun N => (((netList (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime) w la
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) r).filter fun x =>
        blockLateAt (latencyGrid (paramsOfTold m la c u adaptTime).maxLat (y (some r)))
          (x.outcome (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) r)).length : ℝ))
      (q r))
    (hfar : ∀ r, GrowthRateLe (fun N : ℕ =>
      (farCount m w la c u adaptTime r (B r) (n r) E (X r)
        (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1) : ℝ)) (φ r))
    (hmuted : ∀ r, GrowthRateLe (fun N : ℕ =>
      (mutedOtherCount m w la c u adaptTime r (B r) (n r)
        (coverCount hw hd r (L r) (hcov r) (N : ℝ))
        (stepAfter _ w la hpass (coverTime hw hd L hcov B N)) : ℝ)) (μ r))
    (hage₁ : ∀ r, GrowthRateLe (fun N : ℕ => refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ
        (coverCount hw hd r (L r) (hcov r) (N : ℝ) + 1))
      (a₁ r))
    (hage₂ : ∀ r, GrowthRateLe (fun N : ℕ => refAgeTail m w la c u adaptTime r (B r) (n r)
      (devAtAge m la c u adaptTime Δ ρ ε (σ r)) Λ (coverCount hw hd r (L r) (hcov r) (N : ℝ)))
      (a₂ r)) :
    w.cost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c
      ≤ ENNReal.ofReal (runCostRate m la c u adaptTime Δ E ρ ε θ δ Λ σ σ₀ y C amin
          (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock)
          (m.rate * Real.exp (-m.clockTolerance) / (ToldConfig.ofTold m).capBlock)
          (m.rate * Real.exp m.clockTolerance) q φ μ a₁ a₂) := by
  have hV := GrowthRateLe.of_sq le_rfl hV2
  exact run_cost_le_of_lags hR hw hd hreq hu1 hg hh hκ hχ0 hχ1 hδu hΔ hρ0 hEρ hρ hρr
    hmild hpass hT hbd htl hθ hε hδ0 σ σ₀ hX hΛ hδ htgt hamin0 hamin hcmax y hCα hCβ hfin
    hL hcov hlat hV hW hF hq hφ hμ ha₁ ha₂
    (G := timerBlockBound m w (paramsOfTold m la c u adaptTime) (coverTime hw hd L hcov B))
    (fun N _ hs' => timerBlocks_le_timerBlockBound hw hd _ la htick hpass _ N hs')
    (growthRateLe_timerBlockBound_sq m w _ zero_le_one
      (growthRateLe_coverTime hw hd L hcov B hL hV hW fun r k => (hreq r k).1) hV2)
    hFr hlate hfar hmuted hage₁ hage₂

end Unisono.Solutions.Adaptive
