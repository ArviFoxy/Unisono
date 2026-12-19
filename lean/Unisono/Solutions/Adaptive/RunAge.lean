/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunDeviation
public import Unisono.Solutions.Adaptive.RunBad

/-!
# The potential of the playback, summed by the age of the capture reference

After a sample for which the host computes a position, the potential of the playback is at most
`rate e^κ` times the age of the capture reference of the host, plus a constant
(`run_potential_le_age`). This file sums that bound over samples.

* `refAge`: the time from the capture of the reference frame of the host to the next output
  sample.
* `refAgeTail`: the sum, over the samples with a computed position and a reference older than
  `Λ`, of a function of the age.
* `run_sum_apply_potential_le`: a monotone function of the potential, summed over samples with a
  computed position, is at most its value at the age `Λ` for each sample, plus `refAgeTail`.
* `run_card_outside_le_refAge`: the samples after which the potential is at least its fall per
  sample are counted by the total change of the latency, the samples with a far target, and
  `refAgeTail`.
* `run_sum_excess_le`: the excess of the potential over a threshold, summed.

What this file does not show: how many samples have a far target, or how old the capture reference
is.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Sums of a function of a quantity bounded by an age -/

open Classical in
/-- **A monotone function of quantities bounded by ages, summed** (`sum_apply_le_of_le_age`). If
`0 ≤ P k ≤ a age k + C` on `S`, then the sum of `ψ (P k)` over `S` is at most `ψ (a Λ + C)` for
each member, plus the sum of `ψ (a age k + C)` over the members older than `Λ`. -/
theorem sum_apply_le_of_le_age {S : Finset ℕ} {P age : ℕ → ℝ} {a C Λ : ℝ} (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hP0 : ∀ k ∈ S, 0 ≤ P k) (hP : ∀ k ∈ S, P k ≤ a * age k + C)
    {ψ : ℝ → ℝ} (hψ : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y) (hψ0 : 0 ≤ ψ 0) :
    ∑ k ∈ S, ψ (P k)
      ≤ (S.card : ℝ) * ψ (a * Λ + C) + ∑ k ∈ S.filter (fun k => Λ < age k), ψ (a * age k + C) := by
  have hψn : ∀ x, 0 ≤ x → 0 ≤ ψ x := fun x hx => hψ0.trans (hψ 0 x le_rfl hx)
  have hΛC : 0 ≤ a * Λ + C := add_nonneg (mul_nonneg ha hΛ) hC
  have hpt : ∀ k ∈ S, ψ (P k)
      ≤ ψ (a * Λ + C) + if Λ < age k then ψ (a * age k + C) else 0 := fun k hk => by
    split_ifs with hold
    · have h1 := hψ _ _ (hP0 k hk) (hP k hk)
      have h2 := hψn _ hΛC
      linarith
    · rw [add_zero]
      refine hψ _ _ (hP0 k hk) ((hP k hk).trans ?_)
      have := mul_le_mul_of_nonneg_left (not_lt.1 hold) ha
      linarith
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]

/-- **Once a sample has been played, a playback has a sample played last**
(`GapRun.fst_ne_none_of_le`). -/
theorem GapRun.fst_ne_none_of_le {h g u : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hrun : GapRun h g u G tgt A) {k k' : ℕ} (hk : k ≤ k')
    (hne : (A k).1 ≠ none) : (A k').1 ≠ none := by
  induction k', hk using Nat.le_induction with
  | base => exact hne
  | succ j _ ih =>
    rw [hrun.succ j]
    unfold gapStep
    split_ifs
    · exact Option.some_ne_none _
    · exact ih

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-! ## The age of the capture reference -/

/-- **The host computes a position for output sample `k`** (`runPosted`). -/
def runPosted (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ x, (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n k)
    (B k) k).1 = some (k, x)

/-- **The age of the capture reference at output sample `k`** (`refAge`): the time between the
capture of the reference frame that the host of speaker `r` holds when it handles the request of
the sample and the next output sample; zero if the host holds no reference. -/
def refAge (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) (r : Fin R)
    (n : ℕ → ℕ) (k : ℕ) : ℝ :=
  ((hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r)
    (n k)).capRef).elim 0 fun x => |(w.speaker r).out (k + 1) - w.source.capture x.1|

/-- The age of the capture reference is not negative. -/
theorem refAge_nonneg (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (n : ℕ → ℕ) (k : ℕ) : 0 ≤ refAge m w la c u adaptTime r n k := by
  unfold refAge
  cases (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r)
    (n k)).capRef with
  | none => exact le_rfl
  | some x => exact abs_nonneg _

/-- **The constant of the bound of the potential by the age** (`potentialCap`), for latencies `z`
of size at most `zmax`. -/
def potentialCap (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime Δ zmax : ℝ) : ℝ :=
  m.rate * Real.exp m.clockTolerance * zmax
    + ((paramsOfTold m la c u adaptTime).maxLat + 1) * m.rate
    + (m.devBlockSize none : ℝ) + ((la : ℕ) : ℝ)
    + (Real.exp (2 * m.clockTolerance) - 1 + u) ^ 2 / (2 * (optGainE c m.rate * Δ))

omit [DecidableEq H] in
/-- The constant of the bound of the potential by the age is not negative. -/
theorem potentialCap_nonneg (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {Δ zmax : ℝ}
    (hh : 0 < optGainE c m.rate) (hΔ : 0 < Δ) (hz : 0 ≤ zmax) :
    0 ≤ potentialCap m la c u adaptTime Δ zmax := by
  unfold potentialCap
  have hmax : (10 : ℝ) ≤ (paramsOfTold m la c u adaptTime).maxLat :=
    deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _
  have h1 : 0 ≤ m.rate * Real.exp m.clockTolerance * zmax :=
    mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hz
  have h2 : 0 ≤ ((paramsOfTold m la c u adaptTime).maxLat + 1) * m.rate :=
    mul_nonneg (by linarith) m.rate_pos.le
  have h3 : (0 : ℝ) ≤ (m.devBlockSize none : ℝ) + ((la : ℕ) : ℝ) := by positivity
  have h4 : 0 ≤ (Real.exp (2 * m.clockTolerance) - 1 + u) ^ 2
      / (2 * (optGainE c m.rate * Δ)) := by positivity
  linarith

/-- **The potential after a sample with a computed position, by the age of the capture
reference** (`run_potential_le_refAge`): at most `rate e^κ` times the age, plus `potentialCap`. -/
theorem run_potential_le_refAge (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) {X z : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {zmax : ℝ}
    (hz : ∀ k, |z k| ≤ zmax) {k : ℕ} (hk : runPosted m w la c u adaptTime r B n k) :
    runPotential m w la c u adaptTime r B n Δ ρ X k
      ≤ m.rate * Real.exp m.clockTolerance * refAge m w la c u adaptTime r n k
        + potentialCap m la c u adaptTime Δ zmax := by
  obtain ⟨x, hx⟩ := hk
  obtain ⟨ref, refRead, tgt, hc, hle⟩ := run_potential_le_age hw hd la c adaptTime hreq hu hh hΔ
    hρ0 hX hx
  have hage : refAge m w la c u adaptTime r n k
      = |(w.speaker r).out (k + 1) - w.source.capture ref| := by
    unfold refAge
    rw [hc]
    rfl
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_left (hz (k + 1)) hrE
  rw [hage]
  unfold potentialCap
  linarith

/-- The potential after the first sample is zero if the host computes no position for it. -/
theorem runPotential_zero_of_not_posted (hreq : RunRequests m w la c u adaptTime r B n)
    (hu : 0 ≤ u) (Δ ρ : ℝ) (X : ℕ → ℝ) (h0 : ¬ runPosted m w la c u adaptTime r B n 0) :
    runPotential m w la c u adaptTime r B n Δ ρ X 0 = 0 := by
  have hinv := (algorithm_gapRun m w la c u adaptTime r hreq).inv hu 0
  unfold runPotential gapPotential
  rcases hA : (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r (n 0)
      (B 0) 0).1 with _ | ⟨k', x⟩
  · rfl
  · have hk' : k' = 0 := Nat.le_zero.1 (hinv k' x hA).1
    subst hk'
    exact absurd ⟨x, hA⟩ h0

open Classical in
/-- **The sum of a function of the age over the samples with a computed position and an old
capture reference** (`refAgeTail`): the samples `k < N` for which the host computes a position
while its capture reference is older than `Λ`. -/
def refAgeTail (m : Told H R) (w : World H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    (r : Fin R) (B n : ℕ → ℕ) (ψ : ℝ → ℝ) (Λ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range N).filter (fun k => runPosted m w la c u adaptTime r B n k
      ∧ Λ < refAge m w la c u adaptTime r n k), ψ (refAge m w la c u adaptTime r n k)

/-- **A monotone function of the potential, summed over samples with a computed position**
(`run_sum_apply_potential_le`): at most its value at `rate e^κ Λ + potentialCap` for each sample,
plus `refAgeTail` beyond the age `Λ`. -/
theorem run_sum_apply_potential_le (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) {X z : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {zmax : ℝ}
    (hz : ∀ k, |z k| ≤ zmax) {Λ : ℝ} (hΛ : 0 ≤ Λ) {N : ℕ} (S : Finset ℕ)
    (hS : ∀ k ∈ S, k < N ∧ runPosted m w la c u adaptTime r B n k)
    {ψ : ℝ → ℝ} (hψ : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y) (hψ0 : 0 ≤ ψ 0) :
    ∑ k ∈ S, ψ (runPotential m w la c u adaptTime r B n Δ ρ X k)
      ≤ (S.card : ℝ) * ψ (m.rate * Real.exp m.clockTolerance * Λ
          + potentialCap m la c u adaptTime Δ zmax)
        + refAgeTail m w la c u adaptTime r B n (fun s => ψ (m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ zmax)) Λ N := by
  classical
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hzmax : 0 ≤ zmax := (abs_nonneg (z 0)).trans (hz 0)
  have hC := potentialCap_nonneg m la c u adaptTime hh hΔ hzmax
  have hψn : ∀ x, 0 ≤ x → 0 ≤ ψ x := fun x hx => hψ0.trans (hψ 0 x le_rfl hx)
  have h := sum_apply_le_of_le_age (S := S) (age := refAge m w la c u adaptTime r n) hrE hC hΛ
    (fun k _ => runPotential_nonneg m w la c u adaptTime r B n Δ ρ X k)
    (fun k hk => run_potential_le_refAge hw hd hreq hu hh hΔ hρ0 hX hz (hS k hk).2) hψ hψ0
  refine h.trans (add_le_add le_rfl ?_)
  unfold refAgeTail
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ?_
  · obtain ⟨hkS, hold⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hS k hkS).1, (hS k hkS).2, hold⟩
  · exact hψn _ (add_nonneg (mul_nonneg hrE (refAge_nonneg m w la c u adaptTime r n k)) hC)

/-! ## The samples outside the barrier -/

open Classical in
/-- At most one sample is the first for which the host computes a position. -/
theorem card_first_posted_le_one (hreq : RunRequests m w la c u adaptTime r B n) (M : ℕ) :
    ((Finset.range M).filter fun k => runPosted m w la c u adaptTime r B n k
      ∧ (k = 0 ∨ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n (k - 1)) (B (k - 1)) (k - 1)).1 = none)).card ≤ 1 := by
  have hrun := algorithm_gapRun m w la c u adaptTime r hreq
  have key : ∀ a b : ℕ, a < b → runPosted m w la c u adaptTime r B n a →
      ¬ (b = 0 ∨ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n (b - 1)) (B (b - 1)) (b - 1)).1 = none) := by
    intro a b hab ⟨x, hx⟩ hb
    rcases hb with hb | hb
    · omega
    · have hne : (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n a) (B a) a).1 ≠ none := by
        rw [hx]
        exact Option.some_ne_none _
      exact hrun.fst_ne_none_of_le (show a ≤ b - 1 by omega) hne hb
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨-, hpa, hfa⟩ := Finset.mem_filter.1 ha
  obtain ⟨-, hpb, hfb⟩ := Finset.mem_filter.1 hb
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd hfb (key a b hlt hpa)
  · exact heq
  · exact absurd hfa (key b a hgt hpb)

open Classical in
/-- **The potential after the first sample and the charges, summed**
(`run_sum_charge_le`): at most the sum of the potential over the samples with a computed position
that have a far target or are the first such sample. -/
theorem run_sum_charge_le (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u)
    (Δ E ρ : ℝ) (X : ℕ → ℝ) (N : ℕ) :
    runPotential m w la c u adaptTime r B n Δ ρ X 0
        + ∑ k ∈ Finset.range N, runCharge m w la c u adaptTime r B n Δ E ρ X (k + 1)
      ≤ ∑ k ∈ (Finset.range (N + 1)).filter (fun k => runPosted m w la c u adaptTime r B n k
          ∧ (E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
              (n k) (B k) k - X k|
            ∨ k = 0 ∨ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
              (n (k - 1)) (B (k - 1)) (k - 1)).1 = none)),
        runPotential m w la c u adaptTime r B n Δ ρ X k := by
  rw [Finset.sum_filter, Finset.sum_range_succ', add_comm]
  refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
  · unfold runCharge runPosted
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.elim Or.inl fun h => Or.inr (Or.inr h)⟩ h2
    · exact runPotential_nonneg m w la c u adaptTime r B n Δ ρ X (k + 1)
    · exact le_rfl
  · split_ifs with h
    · exact le_rfl
    · have h0 : ¬ runPosted m w la c u adaptTime r B n 0 := fun hp =>
        h ⟨hp, Or.inr (Or.inl rfl)⟩
      rw [runPotential_zero_of_not_posted hreq hu Δ ρ X h0]

open Classical in
/-- **The samples outside the barrier, counted by the far targets and the age of the capture
reference** (`run_card_outside_le_refAge`). Let `X k` be the position whose latency at output
sample `k` of speaker `r` is `z k`, of size at most `zmax`. Then `runFall` times the number of
the first `N` samples after which the potential is at least `runFall` is at most: `rate e^κ` times
the total change of `z`; `rate e^κ Λ + potentialCap` for each sample with a target farther than
`E` from `X k`, and once more; and `refAgeTail` beyond the age `Λ`. -/
theorem run_card_outside_le_refAge (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hg : 0 ≤ optGain c m.rate)
    (hh : 0 < optGainE c m.rate) {Δ E ρ : ℝ}
    (hδu : Real.exp (2 * m.clockTolerance) - 1 ≤ u) (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ)
    (hρ : barrierRadius (optGain c m.rate) (optGainE c m.rate) u
      (Real.exp (2 * m.clockTolerance) - 1) E Δ ≤ ρ)
    (hρr : E + 1 + (Real.exp (2 * m.clockTolerance) - 1)
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ)) ≤ ρ)
    (hmild : runFall m c u Δ + 2 * u
      + (Real.exp (2 * m.clockTolerance) - 1) ^ 2 / (2 * (optGainE c m.rate * Δ))
        ≤ 1 - (Real.exp (2 * m.clockTolerance) - 1))
    {X z : ℕ → ℝ} (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {zmax : ℝ}
    (hz : ∀ k, |z k| ≤ zmax) {Λ : ℝ} (hΛ : 0 ≤ Λ) (N : ℕ) :
    runFall m c u Δ * (((Finset.range N).filter fun k =>
        runFall m c u Δ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card : ℝ)
      ≤ m.rate * Real.exp m.clockTolerance * ∑ k ∈ Finset.range N, |z (k + 2) - z (k + 1)|
        + ((((Finset.range (N + 1)).filter fun k =>
            E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
              (n k) (B k) k - X k|).card : ℝ) + 1)
          * (m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ zmax)
        + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ zmax) Λ (N + 1) := by
  have hu : 0 ≤ u := le_trans (by
    linarith [Real.one_le_exp (show 0 ≤ 2 * m.clockTolerance by
      linarith [m.clockTolerance_nonneg])]) hδu
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hzmax : 0 ≤ zmax := (abs_nonneg (z 0)).trans (hz 0)
  have hC := potentialCap_nonneg m la c u adaptTime hh hΔ hzmax
  have hΛC : 0 ≤ m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ zmax :=
    add_nonneg (mul_nonneg hrE hΛ) hC
  have h1 := run_card_outside_le' hw hd la c adaptTime hreq hg hh hδu hΔ hρ hρr hmild hX N
  have h2 := run_sum_charge_le hreq hu Δ E ρ X N
  set S := (Finset.range (N + 1)).filter (fun k => runPosted m w la c u adaptTime r B n k
    ∧ (E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k - X k|
      ∨ k = 0 ∨ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n (k - 1)) (B (k - 1)) (k - 1)).1 = none)) with hS
  have h3 : ∑ k ∈ S, runPotential m w la c u adaptTime r B n Δ ρ X k
      ≤ (S.card : ℝ) * (m.rate * Real.exp m.clockTolerance * Λ
          + potentialCap m la c u adaptTime Δ zmax)
        + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ zmax) Λ (N + 1) :=
    run_sum_apply_potential_le hw hd hreq hu hh hΔ hρ0 hX hz hΛ S (fun k hk => by
      obtain ⟨hkN, hp, -⟩ := Finset.mem_filter.1 hk
      exact ⟨Finset.mem_range.1 hkN, hp⟩) (ψ := fun x => x) (fun _ _ _ hxy => hxy) le_rfl
  have h4 : S.card ≤ ((Finset.range (N + 1)).filter fun k =>
      E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k - X k|).card + 1 := by
    refine (Finset.card_le_card (t := ((Finset.range (N + 1)).filter fun k =>
        E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n k) (B k) k - X k|)
      ∪ ((Finset.range (N + 1)).filter fun k => runPosted m w la c u adaptTime r B n k
        ∧ (k = 0 ∨ (stepAskedPost (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n (k - 1)) (B (k - 1)) (k - 1)).1 = none))) fun k hk => ?_).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (card_first_posted_le_one hreq (N + 1)) _))
    obtain ⟨hkN, hp, hq⟩ := Finset.mem_filter.1 hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hq with hq | hq
    · exact Or.inl ⟨hkN, hq⟩
    · exact Or.inr ⟨hkN, hp, hq⟩
  have h5 : (S.card : ℝ) ≤ (((Finset.range (N + 1)).filter fun k =>
      E < |stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n k) (B k) k - X k|).card : ℝ) + 1 := by exact_mod_cast h4
  have h6 := mul_le_mul_of_nonneg_right h5 hΛC
  linarith

open Classical in
/-- **The excess of the potential over a threshold, summed** (`run_sum_excess_le`): over the
first `N` samples, at most `rate e^κ Λ + potentialCap` for each sample after which the potential is
at least the threshold `c₀`, plus `refAgeTail` beyond the age `Λ`. -/
theorem run_sum_excess_le (hw : Devices m f d w) (hd : d.Regular f)
    (hreq : RunRequests m w la c u adaptTime r B n) (hu : 0 ≤ u) (hh : 0 < optGainE c m.rate)
    {Δ ρ c₀ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 ≤ ρ) (hc₀ : 0 ≤ c₀) {X z : ℕ → ℝ}
    (hX : ∀ k, w.captured (X k) = (w.speaker r).out k - z k) {zmax : ℝ}
    (hz : ∀ k, |z k| ≤ zmax) {Λ : ℝ} (hΛ : 0 ≤ Λ) (N : ℕ) :
    ∑ k ∈ Finset.range N, runExcess m w la c u adaptTime r B n Δ ρ X c₀ k
      ≤ (((Finset.range N).filter fun k =>
            c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card : ℝ)
          * (m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ zmax)
        + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ zmax) Λ N := by
  have hrE : 0 ≤ m.rate * Real.exp m.clockTolerance :=
    mul_nonneg m.rate_pos.le (Real.exp_pos _).le
  have hzmax : 0 ≤ zmax := (abs_nonneg (z 0)).trans (hz 0)
  have hC := potentialCap_nonneg m la c u adaptTime hh hΔ hzmax
  have hΛC : 0 ≤ m.rate * Real.exp m.clockTolerance * Λ + potentialCap m la c u adaptTime Δ zmax :=
    add_nonneg (mul_nonneg hrE hΛ) hC
  set S := (Finset.range N).filter (fun k => runPosted m w la c u adaptTime r B n k
    ∧ c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k) with hS
  have h1 : ∑ k ∈ Finset.range N, runExcess m w la c u adaptTime r B n Δ ρ X c₀ k
      ≤ ∑ k ∈ S, runPotential m w la c u adaptTime r B n Δ ρ X k := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    have hP := runPotential_nonneg m w la c u adaptTime r B n Δ ρ X k
    unfold runExcess runPosted
    split_ifs with h1 h2 h2
    · exact max_le hP (by linarith)
    · have : runPotential m w la c u adaptTime r B n Δ ρ X k < c₀ :=
        not_le.1 fun hle => h2 ⟨h1, hle⟩
      rw [max_eq_left (by linarith)]
    · exact hP
    · exact le_rfl
  have h3 : ∑ k ∈ S, runPotential m w la c u adaptTime r B n Δ ρ X k
      ≤ (S.card : ℝ) * (m.rate * Real.exp m.clockTolerance * Λ
          + potentialCap m la c u adaptTime Δ zmax)
        + refAgeTail m w la c u adaptTime r B n (fun s => m.rate * Real.exp m.clockTolerance * s
          + potentialCap m la c u adaptTime Δ zmax) Λ N :=
    run_sum_apply_potential_le hw hd hreq hu hh hΔ hρ0 hX hz hΛ S (fun k hk => by
      obtain ⟨hkN, hp, -⟩ := Finset.mem_filter.1 hk
      exact ⟨Finset.mem_range.1 hkN, hp⟩) (ψ := fun x => x) (fun _ _ _ hxy => hxy) le_rfl
  have h4 : (S.card : ℝ) ≤ (((Finset.range N).filter fun k =>
      c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card : ℝ) := by
    have : S.card ≤ ((Finset.range N).filter fun k =>
        c₀ ≤ runPotential m w la c u adaptTime r B n Δ ρ X k).card :=
      Finset.card_le_card fun k hk => by
        obtain ⟨hkN, -, hc⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨hkN, hc⟩
    exact_mod_cast this
  have h5 := mul_le_mul_of_nonneg_right h4 hΛC
  linarith

end Unisono.Solutions.Adaptive
