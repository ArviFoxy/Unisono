/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunStops

/-!
# The output cost of a session, by what causes the bad samples

`run_output_le` bounds the missed samples, the discontinuities and the roughness of a session by
the number of bad samples, the total change of the latency aimed at, and the excess of the
potential. `Unisono.Solutions.Adaptive.RunCounts` bounds these by counts whose causes lie outside
the playback. This file puts the two together.

* `speakerOutputBound`: the bound for one speaker, as a function of the counts.
* `run_output_le_counts`: the output cost of a session is at most the mean over the speakers of
  `speakerOutputBound` at the counts of the speaker.

What this file does not show: how large the counts are.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R}

/-! ## The bound for one speaker -/

/-- The bound of the potential after a sample whose capture reference has age `Λ`, for a
speaker with shift `σ`. -/
def potentialAtAge (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ Λ σ : ℝ) : ℝ :=
  m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ
    ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)

/-- The bound of the number of samples outside the barrier: `Far` samples have a far target, the
host reaches round `Rd`, and the ages of the capture reference beyond `Λ` add up to `RT`. -/
def outsideBound (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ Λ σ Far Rd RT : ℝ) : ℝ :=
  (m.rate * Real.exp m.clockTolerance * ((paramsOfTold m la c u adaptTime).maxLat * Rd)
    + (Far + 1) * potentialAtAge m la c u adaptTime Δ Λ σ + RT) / runFall m c u Δ

/-- The bound of the number of samples at which the latency aimed at changed recently. -/
def debtBound (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime χ Rd : ℝ) : ℝ :=
  (m.rate * Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).maxLat
    + debtDrain m χ) * Rd / debtDrain m χ

/-- The bound of the number of bad samples: `Mu` are muted for another cause, `Low` have a low
position, and `Late` records are late at their own level. -/
def badBound (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ ρ χ Λ σ Mu Low Late Far Rd RT : ℝ) : ℝ :=
  Mu + Low + mutedPerLate m la c u Δ ρ χ * Late + 2 * Far + 2
    + 2 * outsideBound m la c u adaptTime Δ Λ σ Far Rd RT + debtBound m la c u adaptTime χ Rd

/-- **What one bad sample costs at most** (`badSampleCost`): the frames missed around it, a
discontinuity, and the roughness of two samples. -/
def badSampleCost (m : Told H R) (c : Weights) (u Δ ρ : ℝ) : ℝ :=
  (c.missed : ℝ) * (2 * (Real.exp m.clockTolerance * Real.exp m.clockTolerance)
      + 2 * Real.exp m.clockTolerance * (Real.exp m.clockTolerance * (ρ + 1) - 1)
      + 2 * (Real.exp m.clockTolerance * Real.exp m.clockTolerance) * runFall m c u Δ)
    + (c.discontinuities : ℝ) + 2 * (c.roughness : ℝ) * badSampleRoughness m u

/-- **What one record that is late at its own level costs at most** (`lateBlockCost`): the frames
of the samples that it mutes, the frames missed when the playback resumes, one discontinuity, and
the roughness of two samples. -/
def lateBlockCost (m : Told H R) (la : ℕ+) (c : Weights) (u Δ ρ χ : ℝ) : ℝ :=
  (c.missed : ℝ) * (Real.exp m.clockTolerance * Real.exp m.clockTolerance
        * (mutedPerLate m la c u Δ ρ χ : ℝ)
      + Real.exp m.clockTolerance * Real.exp m.clockTolerance
      + 2 * Real.exp m.clockTolerance * (Real.exp m.clockTolerance * (ρ + 1) - 1)
      + 2 * (Real.exp m.clockTolerance * Real.exp m.clockTolerance) * runFall m c u Δ)
    + (c.discontinuities : ℝ) + 2 * (c.roughness : ℝ) * badSampleRoughness m u

omit [DecidableEq H] in
/-- **What a late record costs, in closed form** (`lateBlockCost_le`). With the capture block of
`capBlock` frames, the lookahead `la`, and the fraction `χ` of the advance of a position set aside
for the changes of the latency: the missed frames number at most `e^(2 κ)` times
`(capBlock - 1 + 2 la + 2 (ρ + runFall + 1 + u)) / ((1 - χ) (2 - e^(2 κ))) + 2`, plus
`2 e^κ (e^κ (ρ + 1) - 1) + 2 e^(2 κ) runFall`; besides these there is one discontinuity and the
roughness of two samples. -/
theorem lateBlockCost_le (m : Told H R) (la : ℕ+) (c : Weights) {u Δ ρ χ : ℝ}
    (hκ : Real.exp (2 * m.clockTolerance) < 2) (hχ1 : χ < 1) (hu : 0 ≤ u) (hρ : 0 ≤ ρ)
    (hfall : 0 ≤ runFall m c u Δ) :
    lateBlockCost m la c u Δ ρ χ
      ≤ (c.missed : ℝ) * (Real.exp m.clockTolerance * Real.exp m.clockTolerance
            * (((((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ)
              + 2 * (ρ + runFall m c u Δ + 1 + u)) / calmAdvance m χ + 2)
          + 2 * Real.exp m.clockTolerance * (Real.exp m.clockTolerance * (ρ + 1) - 1)
          + 2 * (Real.exp m.clockTolerance * Real.exp m.clockTolerance) * runFall m c u Δ)
        + (c.discontinuities : ℝ) + 2 * (c.roughness : ℝ) * badSampleRoughness m u := by
  have hα := calmAdvance_pos m hκ hχ1
  have hnum : (0 : ℝ) ≤ (((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ)
      + 2 * (ρ + runFall m c u Δ + 1 + u) :=
    add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
      (by linarith)
  have hfl := Nat.floor_le (div_nonneg hnum hα.le)
  have hmpl : (mutedPerLate m la c u Δ ρ χ : ℝ)
      ≤ ((((ToldConfig.ofTold m).capBlock - 1 : ℕ) : ℝ) + 2 * (la : ℕ)
        + 2 * (ρ + runFall m c u Δ + 1 + u)) / calmAdvance m χ + 1 := by
    unfold mutedPerLate
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hee : 0 ≤ Real.exp m.clockTolerance * Real.exp m.clockTolerance :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_left hmpl hee
  unfold lateBlockCost
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ c.missed.coe_nonneg) le_rfl) le_rfl
  linarith

/-- **The bound of the output cost of one speaker** (`speakerOutputBound`), as a function of the
counts: `lateBlockCost` for each record late at its own level; `badSampleCost` for each other bad
sample; the frames missed when the latency aimed at changes and where the potential exceeds
`runFall`; the frames `Wc` missed at the first sample; one discontinuity; and the roughness of a
smooth step for each of `Ns` samples. -/
def speakerOutputBound (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime Δ E ρ χ Λ σ Mu Low Late Far Rd RT Wc Ns : ℝ) : ℝ :=
  lateBlockCost m la c u Δ ρ χ * Late
    + badSampleCost m c u Δ ρ * badBound m la c u adaptTime Δ ρ χ Λ σ Mu Low 0 Far Rd RT
    + (c.missed : ℝ) * (m.rate * Real.exp m.clockTolerance)
      * ((paramsOfTold m la c u adaptTime).maxLat * Rd)
    + 2 * (c.missed : ℝ) * (Real.exp m.clockTolerance * Real.exp m.clockTolerance)
      * (outsideBound m la c u adaptTime Δ Λ σ Far Rd RT * potentialAtAge m la c u adaptTime Δ Λ σ
        + RT)
    + (c.missed : ℝ) * Wc + (c.discontinuities : ℝ)
    + (c.roughness : ℝ) * (Ns * sampleRoughnessOfPaceChange m u
      (optGainE c m.rate * (E + ρ + runFall m c u Δ) + optGain c m.rate * u))

/-- The algebra of `run_output_le`: its bound is linear in the numbers of muted samples, of stops
and of samples far from their positions, in the total change and in the excess, with coefficients
that are not negative. Here `L` records are late, each mutes at most `mpl` samples, and `Rest`
bounds the other bad samples. -/
theorem output_expr_le
    {mis dis rgh e rate ρ c₀ br sr mpl 𝔅 𝔖 𝔒 V Xc Wc Ns L Rest V' Xc' : ℝ}
    (hmis : 0 ≤ mis) (hdis : 0 ≤ dis) (hrgh : 0 ≤ rgh) (he : 1 ≤ e) (hrate : 0 < rate)
    (hρ : 0 ≤ ρ) (hc₀ : 0 ≤ c₀) (hbr : 0 ≤ br) (h𝔅 : 𝔅 ≤ mpl * L + Rest)
    (h𝔖 : 𝔖 + 1 ≤ L + Rest) (h𝔒 : 𝔖 + 𝔒 ≤ L + Rest) (hV : V ≤ V') (hXc : Xc ≤ Xc') :
    mis * (e * e * 𝔅 + (e * e + rate * e * (2 * ((e * (ρ + 1) - 1) / rate))) * (𝔖 + 1)
          + rate * e * (V + e / rate * (2 * c₀ * (𝔖 + 1) + 2 * Xc)) + Wc)
        + dis * (𝔖 + 1 + 1) + rgh * (Ns * sr + (2 * 𝔖 + 2 * 𝔒) * br)
      ≤ (mis * (e * e * mpl + e * e + 2 * e * (e * (ρ + 1) - 1) + 2 * (e * e) * c₀) + dis
            + 2 * rgh * br) * L
        + (mis * (2 * (e * e) + 2 * e * (e * (ρ + 1) - 1) + 2 * (e * e) * c₀) + dis
            + 2 * rgh * br) * Rest
        + mis * (rate * e) * V' + 2 * mis * (e * e) * Xc' + mis * Wc + dis
        + rgh * (Ns * sr) := by
  have he0 : 0 ≤ e := le_trans zero_le_one he
  have hee : 0 ≤ e * e := mul_nonneg he0 he0
  have h1 : 0 ≤ e * (ρ + 1) - 1 := by nlinarith
  have hrc : 0 ≤ mis * (e * e + 2 * e * (e * (ρ + 1) - 1) + 2 * (e * e) * c₀) + dis := by
    positivity
  have hid : (mis * (e * e * mpl + e * e + 2 * e * (e * (ρ + 1) - 1) + 2 * (e * e) * c₀) + dis
            + 2 * rgh * br) * L
        + (mis * (2 * (e * e) + 2 * e * (e * (ρ + 1) - 1) + 2 * (e * e) * c₀) + dis
            + 2 * rgh * br) * Rest
        + mis * (rate * e) * V' + 2 * mis * (e * e) * Xc' + mis * Wc + dis
        + rgh * (Ns * sr)
      - (mis * (e * e * 𝔅 + (e * e + rate * e * (2 * ((e * (ρ + 1) - 1) / rate))) * (𝔖 + 1)
          + rate * e * (V + e / rate * (2 * c₀ * (𝔖 + 1) + 2 * Xc)) + Wc)
        + dis * (𝔖 + 1 + 1) + rgh * (Ns * sr + (2 * 𝔖 + 2 * 𝔒) * br))
      = mis * (e * e) * (mpl * L + Rest - 𝔅)
        + (mis * (e * e + 2 * e * (e * (ρ + 1) - 1) + 2 * (e * e) * c₀) + dis)
          * (L + Rest - (𝔖 + 1))
        + 2 * rgh * br * (L + Rest - (𝔖 + 𝔒))
        + mis * (rate * e) * (V' - V) + 2 * mis * (e * e) * (Xc' - Xc) := by
    field_simp
    ring
  have a1 := mul_nonneg (mul_nonneg hmis hee) (sub_nonneg.2 h𝔅)
  have a2 := mul_nonneg hrc (sub_nonneg.2 h𝔖)
  have a3 := mul_nonneg (show 0 ≤ 2 * rgh * br by positivity) (sub_nonneg.2 h𝔒)
  have a4 := mul_nonneg (show 0 ≤ mis * (rate * e) by positivity) (sub_nonneg.2 hV)
  have a5 := mul_nonneg (show 0 ≤ 2 * mis * (e * e) by positivity) (sub_nonneg.2 hXc)
  linarith

/-! ## The tail of the ages grows with the samples -/

/-- `refAgeTail` of a function that is not negative on the ages grows with the number of
samples. -/
theorem refAgeTail_mono (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ s → 0 ≤ ψ s) (Λ : ℝ) {N N' : ℕ}
    (h : N ≤ N') :
    refAgeTail m w la c u adaptTime r B n ψ Λ N ≤ refAgeTail m w la c u adaptTime r B n ψ Λ N' := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.range_mono h))
    fun k _ _ => hψ _ (refAge_nonneg m w la c u adaptTime r n k)

/-- `refAgeTail` of a function that is not negative on the ages is not negative. -/
theorem refAgeTail_nonneg (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (r : Fin R) (B n : ℕ → ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ s → 0 ≤ ψ s) (Λ : ℝ)
    (N : ℕ) : 0 ≤ refAgeTail m w la c u adaptTime r B n ψ Λ N :=
  Finset.sum_nonneg fun k _ => hψ _ (refAge_nonneg m w la c u adaptTime r n k)

omit [DecidableEq H] in
/-- The bound of the potential at the age `Λ ≥ 0` is not negative. -/
theorem potentialAtAge_nonneg (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {Δ Λ : ℝ}
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (σ : ℝ) :
    0 ≤ potentialAtAge m la c u adaptTime Δ Λ σ := by
  have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have hz : 0 ≤ (paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate := by
    have := one_div_pos.2 m.rate_pos
    linarith [abs_nonneg σ]
  exact add_nonneg (mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hΛ)
    (potentialCap_nonneg m la c u adaptTime hh hΔ hz)

/-! ## The output cost of a session -/

section Session

variable {la : ℕ+} {c : Weights} {u adaptTime Δ E ρ χ Λ : ℝ} {B n : Fin R → ℕ → ℕ}

/-- **The samples outside the barrier, by the counts** (`run_outside_le_outsideBound`): among
the first `N` samples, at most `outsideBound` at the samples with a far target, the round of the
host and the tail of the ages over the first `N + 1`. -/
theorem run_outside_le_outsideBound (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R}
    {B n : ℕ → ℕ} (hreq : RunRequests m w la c u adaptTime r B n) (hg : 0 ≤ optGain c m.rate)
    (hh : 0 < optGainE c m.rate) (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ)
    (hρ0 : 0 ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (htl : 0 ≤ m.targetLatency) {σ : ℝ} {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (hΛ : 0 ≤ Λ) (N : ℕ) :
    (outsideCount m w la c u adaptTime r B n Δ ρ X N : ℝ)
      ≤ outsideBound m la c u adaptTime Δ Λ σ (farCount m w la c u adaptTime r B n E X (N + 1))
        (runRound m w la c u adaptTime r n (N + 1))
        (refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ (N + 1)) := by
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hO := run_outside_le_counts hw hd hreq hg hh hδu.le hΔ hρ0 hρ hρr hmild htl hX hΛ N
  unfold outsideBound potentialAtAge
  rw [le_div_iff₀ hfall]
  linarith

/-- **The counts of one speaker bound its bad samples, its changes and its excess**
(`speaker_counts_le`). Over the first `N` samples of speaker `r`, whose requests are handled
before step `M`, and for `N₀ + 2 ≤ N`: the bad samples among the first `N₀ + 2` number at most
`badBound`, and the excess over the first `N₀` is at most `outsideBound` times `potentialAtAge`
plus the tail of the ages. -/
theorem speaker_counts_le (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hg : 0 ≤ optGain c m.rate)
    (hh : 0 < optGainE c m.rate) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ) (hχ1 : χ < 1)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hEρ : E ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (htl : 0 ≤ m.targetLatency) {σ : ℝ} {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (hΛ : 0 ≤ Λ) {N₀ N M : ℕ} (hN : N₀ + 2 ≤ N) (hM : ∀ k < N, n k + 1 ≤ M) :
    (badCount m w la c u adaptTime r B n Δ E ρ X (N₀ + 2) : ℝ)
        ≤ badBound m la c u adaptTime Δ ρ χ Λ σ (mutedOtherCount m w la c u adaptTime r B n N M)
          (lowCount X E N) (lateOwnCount m w la c u adaptTime M r)
          (farCount m w la c u adaptTime r B n E X (N + 1))
          (runRound m w la c u adaptTime r n (N + 1))
          (refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
            + potentialCap m la c u adaptTime Δ
              ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ (N + 1))
      ∧ ∑ k ∈ Finset.range N₀, runExcess m w la c u adaptTime r B n Δ ρ X (runFall m c u Δ) k
        ≤ outsideBound m la c u adaptTime Δ Λ σ (farCount m w la c u adaptTime r B n E X (N + 1))
            (runRound m w la c u adaptTime r n (N + 1))
            (refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ (N + 1))
          * potentialAtAge m la c u adaptTime Δ Λ σ
          + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
            + potentialCap m la c u adaptTime Δ
              ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ (N + 1) := by
  classical
  have hu : 0 ≤ u := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hha : 0 < debtDrain m χ := debtDrain_pos m hκ hχ0
  have hA := potentialAtAge_nonneg m la c u adaptTime hh hΔ hΛ σ
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hz : 0 ≤ (paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate := by
    have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
      deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
    have := one_div_pos.2 m.rate_pos
    linarith [abs_nonneg σ]
  have hψ : ∀ s, 0 ≤ s → 0 ≤ m.rate * Real.exp m.clockTolerance * s
      + potentialCap m la c u adaptTime Δ
        ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate) := fun s hs =>
    add_nonneg (mul_nonneg hrE hs) (potentialCap_nonneg m la c u adaptTime hh hΔ hz)
  have hRT := refAgeTail_mono m w la c u adaptTime r B n hψ Λ (Nat.le_succ N)
  -- the samples outside the barrier
  have hO' := run_outside_le_outsideBound (Λ := Λ) hw hd hreq hg hh hδu hΔ hρ0 hρ hρr hmild htl
    hX hΛ N
  constructor
  · obtain ⟨D, hbad, hD⟩ := run_bad_le_counts (Δ := Δ) hw hd hreq hM hκ hχ0 hχ1 hh hδu hΔ hEρ htl hX
    have hmono : badCount m w la c u adaptTime r B n Δ E ρ X (N₀ + 2)
        ≤ badCount m w la c u adaptTime r B n Δ E ρ X N :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hN))
    have hD' : (D : ℝ)
        ≤ debtBound m la c u adaptTime χ (runRound m w la c u adaptTime r n (N + 1)) := by
      unfold debtBound
      rw [le_div_iff₀ hha]
      have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
        deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
      have hrd : (runRound m w la c u adaptTime r n N : ℝ)
          ≤ runRound m w la c u adaptTime r n (N + 1) := by
        exact_mod_cast runRound_mono hreq (Nat.le_succ N)
      have hcoef : 0 ≤ m.rate * Real.exp m.clockTolerance
          * (paramsOfTold m la c u adaptTime).maxLat + debtDrain m χ :=
        add_nonneg (mul_nonneg hrE (by linarith)) hha.le
      have := mul_le_mul_of_nonneg_left hrd hcoef
      linarith
    have hfar : (farCount m w la c u adaptTime r B n E X N : ℝ)
        ≤ farCount m w la c u adaptTime r B n E X (N + 1) := by
      exact_mod_cast farCount_mono m w la c u adaptTime r B n E X (Nat.le_succ N)
    have hbadR : (badCount m w la c u adaptTime r B n Δ E ρ X (N₀ + 2) : ℝ)
        ≤ (mutedOtherCount m w la c u adaptTime r B n N M : ℝ) + lowCount X E N
          + mutedPerLate m la c u Δ ρ χ * lateOwnCount m w la c u adaptTime M r
          + 2 * farCount m w la c u adaptTime r B n E X N + 2
          + 2 * outsideCount m w la c u adaptTime r B n Δ ρ X N + D := by
      exact_mod_cast hmono.trans hbad
    unfold badBound
    linarith
  · have hsub : ∑ k ∈ Finset.range N₀,
          runExcess m w la c u adaptTime r B n Δ ρ X (runFall m c u Δ) k
        ≤ ∑ k ∈ Finset.range N,
          runExcess m w la c u adaptTime r B n Δ ρ X (runFall m c u Δ) k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun k _ _ => runExcess_nonneg m w la c u adaptTime r B n Δ ρ X _ k
    have hX' := run_excess_le_counts hw hd hreq hu hh hΔ hρ0 hfall.le htl hX hΛ N
    have hprod := mul_le_mul_of_nonneg_right hO' hA
    unfold potentialAtAge at hprod hX' ⊢
    linarith

open Classical in
/-- **The counts of one speaker bound its stops and its samples far from their positions**
(`speaker_stops_le`). Over the first `N` samples of speaker `r`, whose requests are handled before
step `M`, and for `N₀ + 2 ≤ N`: the stops among the first `N₀ + 1` samples (a played sample
followed by a muted one) number at most the samples muted for another cause plus the records late
at their own level; the samples among the first `N₀ + 2` after which the potential is at least
`runFall`, or whose target is far, number at most `outsideCount` plus `farCount`; and these two
counts, the samples muted for another cause and one more are at most `badBound` without the late
records. -/
theorem speaker_stops_le (hw : Devices m f d w) (hd : d.Regular f) {r : Fin R} {B n : ℕ → ℕ}
    (hreq : RunRequests m w la c u adaptTime r B n) (hu1 : u ≤ 1) (hg : 0 ≤ optGain c m.rate)
    (hh : 0 < optGainE c m.rate) (hκ : Real.exp (2 * m.clockTolerance) < 2)
    (hχ0 : 0 < χ)
    (hδu : Real.exp (2 * m.clockTolerance) - 1 < u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    (htl : 0 ≤ m.targetLatency) {σ : ℝ} {X : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - runAim m w la c u adaptTime r n σ k)
    (hΛ : 0 ≤ Λ) {N₀ N M : ℕ} (hN : N₀ + 2 ≤ N) (hM : ∀ k < N, n k + 1 ≤ M) :
    ((Finset.range (N₀ + 1)).filter fun k =>
          ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome = true
            ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = none).card
        ≤ mutedOtherCount m w la c u adaptTime r B n N M + lateOwnCount m w la c u adaptTime M r
      ∧ ((Finset.range (N₀ + 2)).filter fun k =>
          runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k
            ∨ E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
              r (n k) (B k) k - X k|).card
        ≤ outsideCount m w la c u adaptTime r B n Δ ρ X N
          + farCount m w la c u adaptTime r B n E X N
      ∧ (mutedOtherCount m w la c u adaptTime r B n N M : ℝ) + 1
          + (outsideCount m w la c u adaptTime r B n Δ ρ X N : ℝ)
          + (farCount m w la c u adaptTime r B n E X N : ℝ)
        ≤ badBound m la c u adaptTime Δ ρ χ Λ σ (mutedOtherCount m w la c u adaptTime r B n N M)
          (lowCount X E N) 0 (farCount m w la c u adaptTime r B n E X (N + 1))
          (runRound m w la c u adaptTime r n (N + 1))
          (refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
            + potentialCap m la c u adaptTime Δ
              ((paramsOfTold m la c u adaptTime).maxLat + |σ| + 1 / m.rate)) Λ (N + 1)) := by
  have hu : 0 ≤ u := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  refine ⟨?_, ?_, ?_⟩
  · refine (run_card_stops_le hw hreq hu hu1 (N := N₀ + 1) (M := M)
      fun k hk => hM (k + 1) (by omega)).trans (Nat.add_le_add_right ?_ _)
    unfold mutedOtherCount
    refine Finset.card_le_card_of_injOn (fun k => k + 1) (fun k hk => ?_)
      fun k₁ _ k₂ _ he => Nat.add_right_cancel he
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have hk3 := Finset.mem_range.1 hk1
    change k + 1 ∈ _
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk2⟩
  · unfold outsideCount farCount
    rw [Finset.filter_or]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hN)))
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hN))))
  · have hO' := run_outside_le_outsideBound (Λ := Λ) hw hd hreq hg hh hδu hΔ hρ0 hρ hρr hmild
      htl hX hΛ N
    have hfar : (farCount m w la c u adaptTime r B n E X N : ℝ)
        ≤ farCount m w la c u adaptTime r B n E X (N + 1) := by
      exact_mod_cast farCount_mono m w la c u adaptTime r B n E X (Nat.le_succ N)
    have hha : 0 < debtDrain m χ := debtDrain_pos m hκ hχ0
    have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
      deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
    have hD : 0 ≤ debtBound m la c u adaptTime χ (runRound m w la c u adaptTime r n (N + 1)) := by
      unfold debtBound
      exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg m.rate_pos.le
        (Real.exp_pos _).le) (by linarith)) hha.le) (Nat.cast_nonneg _)) hha.le
    have hlow : (0 : ℝ) ≤ lowCount X E N := Nat.cast_nonneg _
    have hoc : (0 : ℝ) ≤ outsideCount m w la c u adaptTime r B n Δ ρ X N := Nat.cast_nonneg _
    have hfc : (0 : ℝ) ≤ farCount m w la c u adaptTime r B n E X N := Nat.cast_nonneg _
    unfold badBound
    linarith

/-- **The output cost of a session, by the counts** (`run_output_le_counts`). Let `N r` samples
of speaker `r` cover the session and two more, and let their requests be handled before step
`M`. Then the missed samples, the discontinuities and the roughness of the session cost at most
the mean over the speakers of `speakerOutputBound` at: the samples muted for another cause, the
samples with a low position, the records late at their own level, the samples with a far
target, the round of the host, the tail of the ages of the capture reference, and the samples
missed at the first played sample. -/
theorem run_output_le_counts (hR : 0 < R) (hw : Devices m f d w) (hd : d.Regular f)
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
    (htl : 0 ≤ m.targetLatency) {σ : Fin R → ℝ} {X : Fin R → ℕ → ℝ}
    (hX : ∀ r k, w.captured (X r k)
      = (w.speaker r).out k - runAim m w la c u adaptTime r (n r) (σ r) k)
    (hΛ : 0 ≤ Λ) (t₀ t : Time) {N : Fin R → ℕ} {M : ℕ}
    (hN : ∀ r, outIndexBefore hw hd r (t₀ + t) + 2 ≤ N r)
    (hM : ∀ r, ∀ k < N r, n r k + 1 ≤ M) :
    alignedOutputAccrued w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
        speakerOutputBound m la c u adaptTime Δ E ρ χ Λ (σ r)
          (mutedOtherCount m w la c u adaptTime r (B r) (n r) (N r) M)
          (lowCount (X r) E (N r)) (lateOwnCount m w la c u adaptTime M r)
          (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1))
          (runRound m w la c u adaptTime r (n r) (N r + 1))
          (refAgeTail m w la c u adaptTime r (B r) (n r)
            (fun s => m.rate * Real.exp m.clockTolerance * s
              + potentialCap m la c u adaptTime Δ
                ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1))
          (windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
            (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)))
          (N r)) := by
  classical
  have hu0 : 0 ≤ u := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]
  have hfall : 0 < runFall m c u Δ := lt_min (by positivity) (by linarith)
  have hmax : (0 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    le_trans (by norm_num) (deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _)
  have hcnt := fun r => speaker_counts_le (Δ := Δ) (Λ := Λ) hw hd (hreq r) hg hh hκ hχ0 hχ1 hδu hΔ
    hρ0 hEρ hρ hρr hmild htl (hX r) hΛ (hN r) (hM r)
  have hV : ∀ r, ∑ i ∈ Finset.range (outIndexBefore hw hd r (t₀ + t)),
      |runAim m w la c u adaptTime r (n r) (σ r) (i + 2)
        - runAim m w la c u adaptTime r (n r) (σ r) (i + 1)|
      ≤ (paramsOfTold m la c u adaptTime).maxLat
        * runRound m w la c u adaptTime r (n r) (N r + 1) := fun r => by
    have h1 := sum_abs_runAim_change_le (hreq r) htl (σ r) (outIndexBefore hw hd r (t₀ + t) + 1)
    rw [Finset.sum_range_succ'] at h1
    have hrd : (runRound m w la c u adaptTime r (n r) (outIndexBefore hw hd r (t₀ + t) + 1) : ℝ)
        ≤ runRound m w la c u adaptTime r (n r) (N r + 1) := by
      exact_mod_cast runRound_mono (hreq r) (by have := hN r; omega)
    have h2 := mul_le_mul_of_nonneg_left hrd hmax
    linarith [abs_nonneg (runAim m w la c u adaptTime r (n r) (σ r) (0 + 1)
      - runAim m w la c u adaptTime r (n r) (σ r) 0)]
  have hstp := fun r => speaker_stops_le (Δ := Δ) (Λ := Λ) hw hd (hreq r) hu1.le hg hh hκ hχ0
    hδu hΔ hρ0 hρ hρr hmild htl (hX r) hΛ (hN r) (hM r)
  refine (run_output_le hR hw hd la c adaptTime hreq hu0 hu1 hg hh hΔ hρ0 hfall.le hX t₀ t
    (𝔅 := fun r => badCount m w la c u adaptTime r (B r) (n r) Δ E ρ (X r)
      (outIndexBefore hw hd r (t₀ + t) + 2))
    (𝔖 := fun r => mutedOtherCount m w la c u adaptTime r (B r) (n r) (N r) M
      + lateOwnCount m w la c u adaptTime M r)
    (𝔒 := fun r => outsideCount m w la c u adaptTime r (B r) (n r) Δ ρ (X r) (N r)
      + farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r))
    (Ns := N) (fun r => ?_) (fun r => (hstp r).1) (fun r => (hstp r).2.1) hV
    (fun r => (hcnt r).2) (fun r => by have := hN r; omega) (fun r => le_rfl)).trans ?_
  · unfold badCount
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have hk3 := Finset.mem_range.1 hk1
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Or.inl hk2⟩
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg R)))
  have h2 : Real.exp (2 * m.clockTolerance)
      = Real.exp m.clockTolerance * Real.exp m.clockTolerance := by
    rw [two_mul, Real.exp_add]
  have hb := (hcnt r).1
  have h3 := (hstp r).2.2
  have hoc : (0 : ℝ) ≤ outsideCount m w la c u adaptTime r (B r) (n r) Δ ρ (X r) (N r) :=
    Nat.cast_nonneg _
  have hfc : (0 : ℝ) ≤ farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r) :=
    Nat.cast_nonneg _
  rw [h2]
  simp only [Nat.cast_add, Nat.cast_one]
  refine (output_expr_le (mpl := (mutedPerLate m la c u Δ ρ χ : ℝ))
    (L := (lateOwnCount m w la c u adaptTime M r : ℝ))
    (Rest := badBound m la c u adaptTime Δ ρ χ Λ (σ r)
      (mutedOtherCount m w la c u adaptTime r (B r) (n r) (N r) M) (lowCount (X r) E (N r)) 0
      (farCount m w la c u adaptTime r (B r) (n r) E (X r) (N r + 1))
      (runRound m w la c u adaptTime r (n r) (N r + 1))
      (refAgeTail m w la c u adaptTime r (B r) (n r)
        (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ
            ((paramsOfTold m la c u adaptTime).maxLat + |σ r| + 1 / m.rate)) Λ (N r + 1)))
    (NNReal.coe_nonneg _)
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    (Real.one_le_exp m.clockTolerance_nonneg) m.rate_pos hρ0 hfall.le
    (badSampleRoughness_nonneg m u) ?_ ?_ ?_ le_rfl le_rfl).trans (le_of_eq ?_)
  · unfold badBound at hb ⊢
    linarith
  · linarith
  · linarith
  · unfold speakerOutputBound badSampleCost lateBlockCost
    ring

end Session

end Unisono.Solutions.Adaptive
