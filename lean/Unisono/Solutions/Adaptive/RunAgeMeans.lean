/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.MeanTailSums
public import Unisono.Solutions.Adaptive.RunCover
public import Unisono.Solutions.Adaptive.RunSessionFrames
public import Unisono.Solutions.Adaptive.CodedCostBridgeV3

/-!
# Mean rates of the sums over the ages of the capture reference

`adaptive_avgExpectedCost_le_of_probabilities` asks for the mean rates of two sums of a function
of the age of the capture reference over the output samples with an age beyond a threshold `Λ`
(`refAgeTail`), up to a count of samples that depends on the outcome (`coverCount`), and for the
excess of that count over a sequence that does not depend on the outcome. This file derives
them from one exponential tail of the age that holds for all output samples.

* `outIndexBefore_le_outIndexCap`: the samples that leave before a time are at most the cap
  that the bound of the clock offsets gives.
* `exists_lt_latency_of_lt_coverCount`, `measure_lt_coverCount_le`: if the count exceeds the cap
  by more than `i`, a later sample has a latency bound that grows linearly in its distance
  from the cap; with an exponential tail of the age this has a probability that decays
  exponentially in `i`.
* `linear_le_sq`, `devAtAge_le_sq`: the two functions of the age that are summed grow at most
  quadratically.
* `exists_meanRateLe_refAgeTail`: the mean rate of `refAgeTail` decays like `e^(-α Λ / 2)`.

What this file does not show: the tail of the age, which is `streaming_refAge_expTail`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## The count of samples and the cap from the clock offsets -/

section Count

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- The samples of speaker `r` that leave before `T` are at most `outIndexCap`, when the offset
of the clock of its host is within the range of the model. -/
theorem outIndexBefore_le_outIndexCap (hB : Builds m f d w) (hd : d.Regular f)
    (hs : d.Shaped f) (r : Fin R) (hoff : |d.offset (m.host r)| ≤ f.offsetRange) (T : Time) :
    outIndexBefore hB.toDevices hd r T ≤ outIndexCap m f r T := by
  by_contra h
  have h1 := (out_lt_iff_lt_outIndexBefore hB.toDevices hd r T _).2 (not_le.1 h)
  exact lt_irrefl _ (streaming_out_lt_imp_lt hB hs r hoff h1)

/-- **A count beyond the cap needs a large latency bound** (`exists_lt_latency_of_lt_coverCount`):
if the count of samples used for the first `N` seconds exceeds a number `K₀` at or above the
cap plus two by more than `i`, then for some `j ≥ i` the latency bound of sample `K₀ + j`
exceeds `j` shortest sample times. -/
theorem exists_lt_latency_of_lt_coverCount (hB : Builds m f d w) (hd : d.Regular f)
    (hs : d.Shaped f) (r : Fin R) (hoff : |d.offset (m.host r)| ≤ f.offsetRange) (L : ℕ → ℝ)
    (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L k ≤ (w.speaker r).out k) {N K₀ i : ℕ}
    (hK₀ : outIndexCap m f r (N : ℝ) + 2 ≤ K₀)
    (h : K₀ + i < coverCount hB.toDevices hd r L hcov (N : ℝ)) :
    ∃ j, i ≤ j ∧ (j : ℝ) * (Real.exp (-m.clockTolerance) / m.rate) < L (K₀ + j) := by
  classical
  have h1 := outIndexBefore_le_outIndexCap hB hd hs r hoff (N : ℝ)
  have hcs : K₀ + i < Nat.find (hcov (N : ℝ)) := by
    have e : coverCount hB.toDevices hd r L hcov (N : ℝ)
        = max (outIndexBefore hB.toDevices hd r (N : ℝ) + 2) (coverSample w r L hcov (N : ℝ)) :=
      rfl
    rw [e] at h
    rcases lt_max_iff.1 h with h2 | h2
    · omega
    · exact h2
  have hmin := Nat.find_min (hcov (N : ℝ)) hcs
  push Not at hmin
  obtain ⟨k, hk, hlt⟩ := hmin
  have e : K₀ + (k - K₀) = k := by omega
  refine ⟨k - K₀, by omega, ?_⟩
  rw [e]
  set δ₀ : ℝ := Real.exp (-m.clockTolerance) / m.rate with hδ₀
  have hδ : 0 < δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hout := streaming_out_ge hB hs r k
  rw [mul_div_assoc, ← hδ₀] at hout
  have ho0 := (abs_le.1 (streaming_abs_out_zero_le hB hs r hoff)).1
  have hcap : ((N : ℝ) + outZeroBound m f r) * m.rate * Real.exp m.clockTolerance
      ≤ (outIndexCap m f r (N : ℝ) : ℝ) := Nat.le_ceil _
  have hinv : m.rate * Real.exp m.clockTolerance * δ₀ = 1 := by
    rw [hδ₀, Real.exp_neg]
    have := m.rate_pos.ne'
    have := (Real.exp_pos m.clockTolerance).ne'
    field_simp
  have h2 : (N : ℝ) + outZeroBound m f r ≤ (outIndexCap m f r (N : ℝ) : ℝ) * δ₀ := by
    have h3 := mul_le_mul_of_nonneg_right hcap hδ.le
    have h4 : ((N : ℝ) + outZeroBound m f r) * m.rate * Real.exp m.clockTolerance * δ₀
        = ((N : ℝ) + outZeroBound m f r) * (m.rate * Real.exp m.clockTolerance * δ₀) := by ring
    rw [h4, hinv, mul_one] at h3
    exact h3
  have hK : (outIndexCap m f r (N : ℝ) : ℝ) ≤ (K₀ : ℝ) := by
    exact_mod_cast (by omega : outIndexCap m f r (N : ℝ) ≤ K₀)
  have h5 := mul_le_mul_of_nonneg_right hK hδ.le
  have hk' : (k : ℝ) = (K₀ : ℝ) + ((k - K₀ : ℕ) : ℝ) := by
    rw [← Nat.cast_add, e]
  have h6 : (k : ℝ) * δ₀ = (K₀ : ℝ) * δ₀ + ((k - K₀ : ℕ) : ℝ) * δ₀ := by rw [hk']; ring
  linarith

end Count

section CountTail

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **The excess of the count of samples has an exponential tail** (`measure_lt_coverCount_le`):
let the count `Ns` be at most the count of samples used for the first `N` seconds at a latency
bound `L` with `L k ≤ a + b V k`, where every `V k` has the tail `C e^(-α t)`, and let `nS N` be
at or above the cap plus two. Then `Ns` exceeds `nS N` by more than `i` with a probability that
decays exponentially in `i`. -/
theorem measure_lt_coverCount_le {V : ℕ → Ω → ℝ} {C α a b : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hb : 0 < b)
    (hV : ∀ k (t : ℝ), P {ω | t < V k ω} ≤ ENNReal.ofReal (C * Real.exp (-α * t)))
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω)) (r : Fin R)
    {Ns : Ω → ℕ → ℕ} {L : Ω → ℕ → ℝ} {nS : ℕ → ℕ}
    (hnS : ∀ N : ℕ, outIndexCap m f r (N : ℝ) + 2 ≤ nS N)
    (hNs : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ (hd : (D ω).Regular f)
      (hcov : ∀ T : Time, ∃ K : ℕ, ∀ k, K ≤ k → T + L ω k ≤ ((world ω).speaker r).out k),
      Ns ω N ≤ coverCount (hB ω).toDevices hd r (L ω) hcov (N : ℝ))
    (hL : ∀ᵐ ω ∂P, ∀ k, L ω k ≤ a + b * V k ω) (N i : ℕ) :
    P {ω | nS N + i < Ns ω N}
      ≤ ENNReal.ofReal (C * Real.exp (α * (a / b))
          * (1 - Real.exp (-(α * (Real.exp (-m.clockTolerance) / m.rate / b))))⁻¹
          * Real.exp (-(α * (Real.exp (-m.clockTolerance) / m.rate / b)) * i)) := by
  set δ₀ : ℝ := Real.exp (-m.clockTolerance) / m.rate with hδ₀
  have hδ : 0 < δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  refine (measure_mono_ae ?_).trans
    (measure_exists_scaled_lt_le (a := a / b) hC hα (div_pos hδ hb) hV (fun j => nS N + j) i)
  filter_upwards [hNs, hL, streaming_ae_abs_offset_le hD (m.host r)] with ω h1 h2 hoff hlt
  obtain ⟨hd, hcov, hle⟩ := h1 N
  obtain ⟨j, hij, hj⟩ := exists_lt_latency_of_lt_coverCount (hB ω) hd (hD.shaped ω) r hoff
    (L ω) hcov (hnS N) (lt_of_lt_of_le hlt hle)
  refine ⟨j, hij, ?_⟩
  show δ₀ / b * (j : ℝ) - a / b < V (nS N + j) ω
  have h3 := h2 (nS N + j)
  have e : δ₀ / b * (j : ℝ) - a / b = ((j : ℝ) * δ₀ - a) / b := by ring
  rw [e, div_lt_iff₀ hb]
  linarith

end CountTail

/-! ## The growth of the functions of the age -/

/-- A linear function with coefficients that are not negative is at most the sum of the
coefficients times `(1 + s) ^ 2`. -/
theorem linear_le_sq {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    a * s + b ≤ (a + b) * (1 + s) ^ 2 := by
  nlinarith [mul_nonneg ha hs, mul_nonneg hb hs, mul_nonneg (mul_nonneg ha hs) hs,
    mul_nonneg (mul_nonneg hb hs) hs]

/-- A linear plus a quadratic function of `b + e s` is at most its value at `s = 1` times
`(1 + s) ^ 2`. -/
theorem affine_quadratic_le {cl Q b e s : ℝ} (hcl : 0 ≤ cl) (hQ : 0 ≤ Q) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hs : 0 ≤ s) :
    cl * (b + e * s) + Q * (b + e * s) ^ 2
      ≤ (cl * (b + e * 1) + Q * (b + e * 1) ^ 2) * (1 + s) ^ 2 := by
  have hW : 0 ≤ b + e * s := add_nonneg hb (mul_nonneg he hs)
  have hW1 : 0 ≤ b + e * 1 := by linarith
  have h1 : b + e * s ≤ (b + e * 1) * (1 + s) := by nlinarith [mul_nonneg hb hs]
  have h2 : (b + e * s) ^ 2 ≤ ((b + e * 1) * (1 + s)) ^ 2 := pow_le_pow_left₀ hW h1 2
  have h3 : (b + e * 1) * (1 + s) ≤ (b + e * 1) * (1 + s) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hW1
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) hcl
  have h5 := mul_le_mul_of_nonneg_left h2 hQ
  calc cl * (b + e * s) + Q * (b + e * s) ^ 2
      ≤ cl * ((b + e * 1) * (1 + s) ^ 2) + Q * ((b + e * 1) * (1 + s)) ^ 2 := add_le_add h4 h5
    _ = _ := by ring

section Growth

variable {H : Type} {R : ℕ}

/-- **The cost of the deviation at an age grows at most quadratically** (`devAtAge_le_sq`): it
is at most its value at age `1` times `(1 + s) ^ 2`. -/
theorem devAtAge_le_sq (m : Told H R) (la : ℕ+) (c : Weights) {u : ℝ} (adaptTime : ℝ)
    {Δ ρ ε s : ℝ} (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hρ : 0 ≤ ρ)
    (hε : 0 < ε) (hs : 0 ≤ s) (σ : ℝ) :
    devAtAge m la c u adaptTime Δ ρ ε σ s
      ≤ devAtAge m la c u adaptTime Δ ρ ε σ 1 * (1 + s) ^ 2 := by
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hpf := playedFrameErr_nonneg m hu hρ
  have he : 0 ≤ Real.exp m.clockTolerance / m.rate :=
    (div_pos (Real.exp_pos _) m.rate_pos).le
  have hν : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hz : 0 ≤ (paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate := by
    have := abs_nonneg σ
    have := (one_div_pos.2 m.rate_pos).le
    linarith
  have hpc := potentialCap_nonneg m la c u adaptTime hh hΔ hz
  have hQ : 0 ≤ (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) :=
    mul_nonneg (by have := inv_pos.2 hε; linarith)
      (by have := c.sync.coe_nonneg; have := c.tracking.coe_nonneg; linarith)
  have hb : 0 ≤ playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
      * potentialCap m la c u adaptTime Δ
        ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)
      + (paramsOfTold m la c u adaptTime).maxLat + |σ| := by
    have := mul_nonneg he hpc
    have := abs_nonneg σ
    linarith
  have key := affine_quadratic_le (s := s) c.latency.coe_nonneg hQ hb (mul_nonneg he hν) hs
  have e1 : ∀ x : ℝ, devAtAge m la c u adaptTime Δ ρ ε σ x
      = (c.latency : ℝ) * (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
          * potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)
          + (paramsOfTold m la c u adaptTime).maxLat + |σ|
          + Real.exp m.clockTolerance / m.rate * (m.rate * Real.exp m.clockTolerance) * x)
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * (playedFrameErr m u ρ + Real.exp m.clockTolerance / m.rate
            * potentialCap m la c u adaptTime Δ
              ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)
            + (paramsOfTold m la c u adaptTime).maxLat + |σ|
            + Real.exp m.clockTolerance / m.rate * (m.rate * Real.exp m.clockTolerance) * x)
            ^ 2 := fun x => by
    unfold devAtAge devCost potentialAtAge
    ring
  rw [e1 s, e1 1]
  exact key

end Growth

/-! ## The mean rate of the sum over the ages beyond a threshold -/

section AgeSum

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω}

open Classical in
/-- **The mean rate of the sum of a function of the age over the samples with an old capture
reference** (`exists_meanRateLe_refAgeTail`). There is a constant `K` that depends on the tail
`C e^(-α t)` only, such that whenever the age of the capture reference has that tail at every
output sample, the function `ψ` of the age is between `0` and `q (1 + s) ^ 2`, and the count
`J N` of samples exceeds `nS N` by more than `i` with a probability that decays exponentially in
`i`, the sum `refAgeTail` over the first `J N` samples has mean rate at most
`q (K + C) / 2 e^(-α Λ / 2) ν`, where `ν` is the rate of `nS`. -/
theorem exists_meanRateLe_refAgeTail {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (world : Ω → World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
      (r : Fin R) (B n : Ω → ℕ → ℕ) (J : ℕ → Ω → ℕ) (nS : ℕ → ℕ) (ψ : ℝ → ℝ)
      (q Λ ν C' α' : ℝ), 0 ≤ q → 0 ≤ ν → 0 ≤ C' → 0 < α' →
      (∀ k (t : ℝ), P {ω | t < refAge m (world ω) la c u adaptTime r (n ω) k}
        ≤ ENNReal.ofReal (C * Real.exp (-α * t))) →
      (∀ s, 0 ≤ s → 0 ≤ ψ s) → (∀ s, 0 ≤ s → ψ s ≤ q * (1 + s) ^ 2) →
      GrowthRateLe (fun N => (nS N : ℝ)) ν →
      (∀ N (i : ℕ), P {ω | nS N + i < J N ω} ≤ ENNReal.ofReal (C' * Real.exp (-α' * i))) →
      MeanRateLe P (fun N ω => refAgeTail m (world ω) la c u adaptTime r (B ω) (n ω) ψ Λ
        (J N ω)) (q * ((K + C) / 2) * Real.exp (-α * Λ / 2) * ν) := by
  obtain ⟨K, hK0, hK⟩ := exists_meanRateLe_sum_tail (P := P) hC hα
  refine ⟨K, hK0, fun world la c u adaptTime r B n J nS ψ q Λ ν C' α' hq hν hC' hα' hV hψ0 hψ
    hnS hJ => ?_⟩
  have hage : ∀ k ω, 0 ≤ refAge m (world ω) la c u adaptTime r (n ω) k := fun k ω =>
    refAge_nonneg m (world ω) la c u adaptTime r (n ω) k
  have h := hK (fun k ω => refAge m (world ω) la c u adaptTime r (n ω) k)
    (fun k ω => if runPosted m (world ω) la c u adaptTime r (B ω) (n ω) k
        ∧ Λ < refAge m (world ω) la c u adaptTime r (n ω) k
      then ψ (refAge m (world ω) la c u adaptTime r (n ω) k) else 0)
    J nS q Λ ν C' α' hq hν hC' hα' hage hV
    (fun k ω => by
      split_ifs
      · exact hψ0 _ (hage k ω)
      · exact le_rfl)
    (fun k ω => by
      split_ifs
      · exact hψ _ (hage k ω)
      · exact mul_nonneg hq (sq_nonneg _))
    (fun k ω hle => by
      rw [ite_eq_right fun hc => absurd hc.2 (not_lt.2 hle)])
    hnS hJ
  refine h.mono_fun fun N => ae_of_all _ fun ω => le_of_eq ?_
  unfold refAgeTail
  rw [Finset.sum_filter]

end AgeSum

end Unisono.Solutions.Adaptive

end
