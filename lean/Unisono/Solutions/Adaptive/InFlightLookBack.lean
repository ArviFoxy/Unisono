/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.InFlightKnown

/-!
# How far back the knowledge of the sender dates

`card_inFlight_remote_le` of `Unisono.Solutions.Adaptive.InFlightKnown` bounds the records in
flight of a receiver in a round by the time since the sender learnt its records. This file shows
that this time has an exponential tail, at every second of a grid of true time, in the streaming
model.

For a second `j` of the grid and a length `L + 1`, the look-back of length `L + 1` is good
(`LookGood`) when the sender has learnt by time `j - 1` the records that the host of the speaker
had made before a time `s` that is a multiple of `L + 1` earlier, and the host has received
before `s` a block whose capture starts at most a multiple of `L + 1` before `s`.

* `streaming_forwardLag_target_expTail`: the forward delivery lag from the first block captured
  from a fixed time on has one exponential tail, for all times.
* `exists_measure_not_lookGood_le`: a look-back of length `L + 1` is not good with a probability
  that decays exponentially in `L`.
* `lookBack`, `measure_lt_lookBack_le`, `ae_exists_of_exp_tail`: the shortest good look-back
  exists almost surely and has an exponential tail.
* `ae_card_inFlight_lookGood_le`: with a good look-back of length `L + 1` at the second of the
  grid before a round begins, the records in flight of the speaker in the round number at most
  the capacity of the cache, the size of a group, the blocks of the round, and a multiple of
  `L + 1`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## Sums of exponential tails -/

/-- A linear factor costs half of the rate of an exponential decay. -/
theorem mul_exp_neg_le {α : ℝ} (hα : 0 < α) (x : ℝ) :
    x * Real.exp (-α * x) ≤ 2 / α * Real.exp (-(α / 2) * x) := by
  have h1 : α / 2 * x ≤ Real.exp (α / 2 * x) := by linarith [Real.add_one_le_exp (α / 2 * x)]
  have h2 : Real.exp (-α * x) = Real.exp (-(α / 2) * x) * Real.exp (-(α / 2) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (α / 2 * x) * Real.exp (-(α / 2) * x) = 1 := by
    rw [← Real.exp_add, show α / 2 * x + -(α / 2) * x = 0 by ring, Real.exp_zero]
  have hE := Real.exp_pos (-(α / 2) * x)
  have h4 : α / 2 * x * Real.exp (-(α / 2) * x) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 hE.le).trans (le_of_eq h3)
  have h5 : x * Real.exp (-(α / 2) * x) ≤ 2 / α := by
    rw [le_div_iff₀ hα]
    nlinarith [h4]
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 hE.le

/-- **A geometric term, an exponential term with a linear factor and an exponential term are
together at most one exponential term** (`exists_exp_decay_bound`). -/
theorem exists_exp_decay_bound {γ K α a b C α' : ℝ} (hγ1 : γ < 1) (hK : 0 ≤ K) (hα : 0 < α)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hα' : 0 < α') :
    ∃ C₀ α₀ : ℝ, 0 ≤ C₀ ∧ 0 < α₀ ∧ ∀ n : ℕ,
      2 * ENNReal.ofReal γ ^ n
          + ENNReal.ofReal (K * (1 + (a * (n : ℝ) + b)) * Real.exp (-α * (n : ℝ)))
          + ENNReal.ofReal (C * Real.exp (-α' * (n : ℝ)))
        ≤ ENNReal.ofReal (C₀ * Real.exp (-α₀ * (n : ℝ))) := by
  set g : ℝ := max γ 0 with hg
  have hg0 : 0 ≤ g := le_max_right _ _
  have hg1 : g < 1 := max_lt hγ1 zero_lt_one
  set α₀ : ℝ := min (1 - g) (min (α / 2) α') with hα₀
  have hα₀0 : 0 < α₀ := lt_min (by linarith) (lt_min (half_pos hα) hα')
  have hα₀g : α₀ ≤ 1 - g := min_le_left _ _
  have hα₀α : α₀ ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hα₀' : α₀ ≤ α' := (min_le_right _ _).trans (min_le_right _ _)
  have hKab : 0 ≤ K * (1 + b + 2 * a / α) :=
    mul_nonneg hK (by have := div_nonneg (mul_nonneg zero_le_two ha) hα.le; linarith)
  refine ⟨2 + K * (1 + b + 2 * a / α) + C, α₀, by linarith, hα₀0, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set E : ℝ := Real.exp (-α₀ * (n : ℝ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hle : ∀ β : ℝ, α₀ ≤ β → Real.exp (-β * (n : ℝ)) ≤ E := fun β hβ =>
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hβ hn])
  have t1 : g ^ n ≤ E := by
    have h1 : g ≤ Real.exp (g - 1) := by linarith [Real.add_one_le_exp (g - 1)]
    refine (pow_le_pow_left₀ hg0 h1 n).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hα₀g hn])
  have t2 : K * (1 + (a * (n : ℝ) + b)) * Real.exp (-α * (n : ℝ))
      ≤ K * (1 + b + 2 * a / α) * E := by
    have u1 : K * (1 + b) * Real.exp (-α * (n : ℝ)) ≤ K * (1 + b) * E :=
      mul_le_mul_of_nonneg_left (hle α (by linarith)) (mul_nonneg hK (by linarith))
    have u2 : K * a * ((n : ℝ) * Real.exp (-α * (n : ℝ))) ≤ K * a * (2 / α * E) :=
      mul_le_mul_of_nonneg_left ((mul_exp_neg_le hα _).trans
        (mul_le_mul_of_nonneg_left (hle (α / 2) hα₀α) (div_nonneg zero_le_two hα.le)))
        (mul_nonneg hK ha)
    have e1 : K * (1 + (a * (n : ℝ) + b)) * Real.exp (-α * (n : ℝ))
        = K * (1 + b) * Real.exp (-α * (n : ℝ))
          + K * a * ((n : ℝ) * Real.exp (-α * (n : ℝ))) := by ring
    have e2 : K * (1 + b + 2 * a / α) * E = K * (1 + b) * E + K * a * (2 / α * E) := by ring
    rw [e1, e2]
    exact add_le_add u1 u2
  have t3 : C * Real.exp (-α' * (n : ℝ)) ≤ C * E := mul_le_mul_of_nonneg_left (hle α' hα₀') hC
  have hA : 0 ≤ 2 * g ^ n := mul_nonneg zero_le_two (pow_nonneg hg0 n)
  have hB : 0 ≤ K * (1 + (a * (n : ℝ) + b)) * Real.exp (-α * (n : ℝ)) :=
    mul_nonneg (mul_nonneg hK (by nlinarith [mul_nonneg ha hn])) (Real.exp_pos _).le
  have h2γ : 2 * ENNReal.ofReal γ ^ n ≤ ENNReal.ofReal (2 * g ^ n) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow hg0, ENNReal.ofReal_ofNat]
    gcongr
    exact le_max_left _ _
  refine (add_le_add (add_le_add h2γ le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_add (add_nonneg hA hB)
    (mul_nonneg hC (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e3 : (2 + K * (1 + b + 2 * a / α) + C) * E
      = 2 * E + K * (1 + b + 2 * a / α) * E + C * E := by ring
  rw [e3]
  linarith

/-- **A threshold above which a sub-exponential law has little mass.** -/
theorem exists_subExp_threshold {μ : Measure ℝ} {θ M ε : ℝ} (hμ : SubExpLaw μ θ M)
    (hε : 0 < ε) : ∃ J : ℝ, 0 ≤ J ∧ μ (Set.Ioi J) ≤ ENNReal.ofReal ε := by
  have hθ := hμ.θ_pos
  have hM := hμ.one_le_M
  have hM0 : 0 < M := by linarith
  refine ⟨M / (θ * ε), div_nonneg hM0.le (mul_pos hθ hε).le,
    (subExpLaw_Ioi_le hμ _).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : -θ * (M / (θ * ε)) = -(M / ε) := by
    field_simp
  have h2 : M / ε ≤ Real.exp (M / ε) := by linarith [Real.add_one_le_exp (M / ε)]
  rw [h1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc M = ε * (M / ε) := by field_simp
    _ ≤ ε * Real.exp (M / ε) := mul_le_mul_of_nonneg_left h2 hε.le

/-! ## The shortest good look-back -/

section LookBack

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

open Classical in
/-- **The shortest good look-back** (`lookBack`): the least `L` with `G j L`; `0` when there is
none. -/
def lookBack (G : ℕ → ℕ → Ω → Prop) (j : ℕ) (ω : Ω) : ℕ :=
  if h : ∃ L, G j L ω then Nat.find h else 0

omit [MeasurableSpace Ω] in
theorem lookBack_spec {G : ℕ → ℕ → Ω → Prop} {j : ℕ} {ω : Ω} (h : ∃ L, G j L ω) :
    G j (lookBack G j ω) ω := by
  classical
  unfold lookBack
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- **The shortest good look-back has an exponential tail** (`measure_lt_lookBack_le`) when a
look-back of length `L + 1` is not good with a probability that decays exponentially. -/
theorem measure_lt_lookBack_le {G : ℕ → ℕ → Ω → Prop} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hG : ∀ j L, P {ω | ¬ G j L ω}
      ≤ ENNReal.ofReal (C * Real.exp (-α * ((L + 1 : ℕ) : ℝ))))
    (j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    P {ω | x < (lookBack G j ω : ℝ)} ≤ ENNReal.ofReal (C * Real.exp (-α * x)) := by
  classical
  refine (measure_mono fun ω hω => ?_).trans ((hG j ⌊x⌋₊).trans (ENNReal.ofReal_le_ofReal ?_))
  · have hω' : x < (lookBack G j ω : ℝ) := hω
    by_cases h : ∃ L, G j L ω
    · unfold lookBack at hω'
      rw [dite_eq_left h] at hω'
      exact Nat.find_min h ((Nat.floor_lt hx).2 hω')
    · exact fun hg => h ⟨_, hg⟩
  · have h1 : x ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one x).le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left h1 hα.le)

/-- **A good look-back exists almost surely** (`ae_exists_of_exp_tail`), at every second of the
grid. -/
theorem ae_exists_of_exp_tail {G : ℕ → ℕ → Ω → Prop} {C α : ℝ} (hα : 0 < α)
    (hG : ∀ j L, P {ω | ¬ G j L ω}
      ≤ ENNReal.ofReal (C * Real.exp (-α * ((L + 1 : ℕ) : ℝ)))) :
    ∀ᵐ ω ∂P, ∀ j, ∃ L, G j L ω := by
  rw [ae_all_iff]
  intro j
  have h0 : P {ω | ¬ ∃ L, G j L ω} = 0 := by
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun L : ℕ => ENNReal.ofReal
        (C * Real.exp (-α * ((L + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ => Real.exp (-α) ^ (L + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
          ((Real.exp_lt_exp.2 (neg_lt_zero.2 hα)).trans_eq Real.exp_zero)).comp
          (tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul C
      rw [mul_zero] at h2
      have h3 := ENNReal.tendsto_ofReal h2
      rw [ENNReal.ofReal_zero] at h3
      refine h3.congr fun L => ?_
      rw [← Real.exp_natCast_mul, mul_comm ((L + 1 : ℕ) : ℝ) (-α)]
    refine ge_of_tendsto' htend fun L => (measure_mono ?_).trans (hG j L)
    intro ω hω
    have hω' : ¬ ∃ L, G j L ω := hω
    show ¬ G j L ω
    exact fun hg => hω' ⟨L, hg⟩
  exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω => not_not.1 hω

end LookBack

/-! ## The forward lag from a fixed time -/

section Target

variable {H : Type} {R : ℕ}

/-- The first block captured from a time on depends only on the clocks. -/
theorem firstCapBlockGe_drawOfSubsetParts [DecidableEq H] (m : Told H R) (f : Member m)
    (target : Time) (d : Draw H R) :
    firstCapBlockGe m f target
      (drawOfSubsetParts (oscParts H R)
        fun p => d.part (GenerativeWorld.refOrientation H) p.1)
      = firstCapBlockGe m f target d := by
  classical
  have hcap : ∀ b : ℕ,
      (drawOfSubsetParts (oscParts H R)
        fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
          (b * m.devBlockSize none)
      = d.captureAtM f (b * m.devBlockSize none) := fun b =>
    drawOfSubsetParts_captureAtM f Set.Subset.rfl d _
  unfold firstCapBlockGe
  dsimp only
  simp only [hcap]

variable [DecidableEq H] [Countable H] {m : Told H R} {f : Member m} {Ω : Type}
  [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- **One exponential tail for the forward delivery lag from the first block captured from a
fixed time on** (`streaming_forwardLag_target_expTail`), for all times. -/
theorem streaming_forwardLag_target_expTail (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ} (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (x : Time) (u : ℝ),
      P {ω | ENNReal.ofReal u < forwardDeliveryLag m f r (fun b => Q b ω)
          (firstCapBlockGe m f x (D ω)) (D ω)}
        ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := by
  obtain ⟨C, α, hC, hα, h⟩ := streaming_forward_delivery_exp_tail_kept hD hsub hst hsubS hstS
    hsubC hstC hjit hdev r hQ hbuf
  refine ⟨C, α, hC, hα, fun x u => ?_⟩
  have hφ : Measurable fun vv : (p : oscParts H R) → p.1.Val =>
      firstCapBlockGe m f x (drawOfSubsetParts (oscParts H R) vv) :=
    measurable_firstCapBlockGe m f measurable_const (measurable_drawOfSubsetParts _)
  have h1 := h _ hφ u
  simp only [firstCapBlockGe_drawOfSubsetParts] at h1
  exact h1

end Target

/-! ## Good look-backs -/

section Good

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- The time from which the records of a look-back of length `L + 1` at second `j` date: the
slots of length `W`, four limits of length `L + 1` and the constant `c₀` before `j - 1`. -/
def lookStart (W c₀ : ℝ) (j L : ℕ) : ℝ :=
  (j : ℝ) - 1 - (((L + 1 : ℕ) : ℝ) * W + (4 * ((L + 1 : ℕ) : ℝ) + c₀))

/-- **A good look-back of length `L + 1` at second `j`** (`LookGood`), for speaker `r`: the
sender has learnt by time `j - 1` the records that the host of `r` had made before the time
`lookStart`, and the forward delivery lag from the first block captured from `2 capBlockSpanHi`
and `L + 2` before `lookStart` on is at most `L + 1`. -/
def LookGood (m : Told H R) (f : Member m) (world : Ω → World H R) (D : Ω → Draw H R)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) (r : Fin R) (W c₀ : ℝ) (j L : ℕ) (ω : Ω) : Prop :=
  KnownBy (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la r
      (lookStart W c₀ j L) (lookStart W c₀ j L + ((L + 1 : ℕ) : ℝ) * W) ((j : ℝ) - 1)
    ∧ ¬ ENNReal.ofReal ((L + 1 : ℕ) : ℝ) < forwardDeliveryLag m f r
        (fun b => handoverNumber f (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω))
        (firstCapBlockGe m f
          (lookStart W c₀ j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1) (D ω)) (D ω)

omit [Fintype H] in
/-- The probability that a look-back is not good, from the tails of its two parts. -/
theorem measure_not_lookGood_le_of {la : ℕ+} {c : Weights} {u adaptTime : ℝ} {r : Fin R}
    {W rt J γ K α C α' C₀ α₀ : ℝ}
    (hkn : ∀ (s : Time) (L : ℕ) (ℓ : ℝ), 0 ≤ ℓ →
      P {ω | ¬ KnownBy (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω)
          la r s (s + (L : ℝ) * W) (s + (L : ℝ) * W + (4 * ℓ + rt + J))}
        ≤ 2 * ENNReal.ofReal γ ^ L
          + ENNReal.ofReal (K * (1 + ((L : ℝ) * W + (3 * ℓ + rt + J))) * Real.exp (-α * ℓ)))
    (hfw : ∀ (x : Time) (v : ℝ),
      P {ω | ENNReal.ofReal v < forwardDeliveryLag m f r
          (fun b => handoverNumber f (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω))
          (firstCapBlockGe m f x (D ω)) (D ω)}
        ≤ ENNReal.ofReal (C * Real.exp (-α' * v)))
    (hdec : ∀ n : ℕ, 2 * ENNReal.ofReal γ ^ n
          + ENNReal.ofReal (K * (1 + ((W + 3) * (n : ℝ) + (rt + J))) * Real.exp (-α * (n : ℝ)))
          + ENNReal.ofReal (C * Real.exp (-α' * (n : ℝ)))
        ≤ ENNReal.ofReal (C₀ * Real.exp (-α₀ * (n : ℝ)))) (j L : ℕ) :
    P {ω | ¬ LookGood m f world D la c u adaptTime r W (rt + J) j L ω}
      ≤ ENNReal.ofReal (C₀ * Real.exp (-α₀ * ((L + 1 : ℕ) : ℝ))) := by
  have hℓ0 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := hkn (lookStart W (rt + J) j L) (L + 1) ((L + 1 : ℕ) : ℝ) hℓ0
  have e : lookStart W (rt + J) j L + ((L + 1 : ℕ) : ℝ) * W
      + (4 * ((L + 1 : ℕ) : ℝ) + rt + J) = (j : ℝ) - 1 := by
    unfold lookStart
    ring
  have e2 : K * (1 + (((L + 1 : ℕ) : ℝ) * W + (3 * ((L + 1 : ℕ) : ℝ) + rt + J)))
      = K * (1 + ((W + 3) * ((L + 1 : ℕ) : ℝ) + (rt + J))) := by ring
  rw [e, e2] at h1
  have h2 := hfw (lookStart W (rt + J) j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1)
    ((L + 1 : ℕ) : ℝ)
  refine (measure_mono (fun ω hω => ?_)).trans
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (hdec (L + 1))))
  have hω' : ¬ LookGood m f world D la c u adaptTime r W (rt + J) j L ω := hω
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω' (And.intro hc.1 hc.2)

/-- **A look-back of length `L + 1` is not good with a probability that decays exponentially in
`L`** (`exists_measure_not_lookGood_le`), at every second of the grid, for a speaker on a host
other than the sender, in the streaming model. -/
theorem exists_measure_not_lookGood_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (la : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) {N : ℕ}
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    {θ M θj Mj θd Md : ℝ} (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m)
    (r : Fin R) (hh : m.host r ≠ m.sender)
    (htick : 0 < (paramsOfTold m la c u adaptTime).tick)
    (hroom : ⌊(ToldConfig.ofTold m).rateBound / (paramsOfTold m la c u adaptTime).tick⌋₊ + 1
      ≤ (paramsOfTold m la c u adaptTime).fbMsgs)
    (hmax : 0 ≤ (paramsOfTold m la c u adaptTime).maxLat) :
    ∃ W c₀ C α : ℝ, 0 < W ∧ 0 ≤ c₀ ∧ 0 ≤ C ∧ 0 < α ∧ ∀ j L : ℕ,
      P {ω | ¬ LookGood m f world D la c u adaptTime r W c₀ j L ω}
        ≤ ENNReal.ofReal (C * Real.exp (-α * ((L + 1 : ℕ) : ℝ))) := by
  have hl1 := f.lossProbability_lt_one (m.host r) m.sender
  have hε0 : 0 < (1 - f.lossProbability (m.host r) m.sender) / 2 := half_pos (sub_pos.2 hl1)
  obtain ⟨J, hJ0, hJ⟩ := exists_subExp_threshold (hjit.pkt (m.host r) m.sender) hε0
  obtain ⟨Wd, K, α, hWd, hK, hα, hkn⟩ := measure_not_knownBy_le hD hB hex la c u hadapt la
    hsub hst hsubS hstS hsubC hstC hjit r hh htick hroom hmax hJ0 hε0.le hJ (by linarith)
  obtain ⟨C, α', hC, hα', hfw⟩ := streaming_forwardLag_target_expTail hD hsub hst
    (hsubS m.sender) (hstS m.sender) hsubC hstC hjit hdev r
    (Q := fun b ω => handoverNumber f (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω))
    (fun hr => streaming_keptNumbers_adaptive (world := world) hD hB hex la c u hadapt hmsg
      hfr hN hr) hbuf
  have hrt := f.roundTrip_pos (m.host r) m.sender
  have hσ0 : 0 ≤ Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick :=
    mul_nonneg (Real.exp_pos _).le htick.le
  have hσt : (paramsOfTold m la c u adaptTime).tick ≤ Real.exp (-m.clockTolerance)
      * (Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hkn' := hkn _ _ hσ0 hσt le_rfl
  have hW0 : 0 < Wd + (Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick
      + f.roundTrip (m.host r) m.sender) := by linarith
  have hidle : 0 < idleProb (LaneQueue.rate f (m.host r) m.sender)
      (Wd + (Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick
        + f.roundTrip (m.host r) m.sender)) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  have hγ1 : 1 - (1 - (f.lossProbability (m.host r) m.sender
        + (1 - f.lossProbability (m.host r) m.sender) / 2))
      * (idleProb (LaneQueue.rate f (m.host r) m.sender)
        (Wd + (Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick
          + f.roundTrip (m.host r) m.sender)) / 8) < 1 := by
    have h1 : 0 < (1 - (f.lossProbability (m.host r) m.sender
        + (1 - f.lossProbability (m.host r) m.sender) / 2))
      * (idleProb (LaneQueue.rate f (m.host r) m.sender)
        (Wd + (Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick
          + f.roundTrip (m.host r) m.sender)) / 8) :=
      mul_pos (by linarith) (div_pos hidle (by norm_num))
    linarith
  obtain ⟨C₀, α₀, hC₀, hα₀, hdec⟩ := exists_exp_decay_bound hγ1 hK hα
    (a := Wd + (Real.exp m.clockTolerance * (paramsOfTold m la c u adaptTime).tick
      + f.roundTrip (m.host r) m.sender) + 3)
    (b := f.roundTrip (m.host r) m.sender + J) (by linarith) (by linarith) hC.le hα'
  exact ⟨_, f.roundTrip (m.host r) m.sender + J, C₀, α₀, hW0, by linarith, hC₀, hα₀,
    measure_not_lookGood_le_of hkn' hfw hdec⟩

/-- **The records in flight of a remote speaker at a good look-back**
(`ae_card_inFlight_lookGood_le`). For almost every outcome: when the look-back of length `L + 1`
at second `j` is good, and the blocks that the sender has counted at the step at which round `e`
ends are handed over by a time `τ` from `j` to before `j + 1` that is not after that step, the
records in flight of the speaker in round `e + 1` number at most the capacity of the cache, the
size of a group, the blocks of the round, and `1` plus the blocks that the fastest clock
captures in `(L + 1) (W + 5) + c₀ + 2 capBlockSpanHi + 3`. -/
theorem ae_card_inFlight_lookGood_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (la : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) {N : ℕ}
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m la c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m la c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m la c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m la c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m la c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m la c u adaptTime).freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    (hmax : 0 ≤ (paramsOfTold m la c u adaptTime).maxLat) (r : Fin R)
    (hh : m.host r ≠ m.sender) {W c₀ : ℝ} (hW : 0 ≤ W) (hc₀ : 0 ≤ c₀) :
    ∀ᵐ ω ∂P, ∀ (M e j L : ℕ) (τ : ℝ),
      LookGood m f world D la c u adaptTime r W c₀ j L ω → (j : ℝ) ≤ τ → τ < (j : ℝ) + 1 →
      τ ≤ (adaptiveCodedSolution (ToldConfig.ofTold m)
        (paramsOfTold m la c u adaptTime)).eventTime (world ω) la
        (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la M e) →
      (∀ b < (hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
        (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la M e)
        (ToldConfig.ofTold m).sender).capCount, (world ω).source.handed b ≤ τ) →
      (((Finset.range (netList (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
          (world ω) la M r).length).filter fun i =>
        (recSeq (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la r i).round
            ≤ e + 1
          ∧ stepKnown (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
            (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la M)
            (e + 1) r ≤ i).card : ℝ)
        ≤ (paramsOfTold m la c u adaptTime).cacheCap
          + (((paramsOfTold m la c u adaptTime).fecK : ℕ) : ℝ)
          + ((stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
              (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la M)
              (e + 1 + 1) : ℝ)
            - stepBlocks (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la
              (roundEnd (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (world ω) la M)
              (e + 1))
          + 1 + (((L + 1 : ℕ) : ℝ) * (W + 5) + c₀ + 2 * capBlockSpanHi m + 3)
            / capBlockSpanLo m := by
  filter_upwards [ae_run_canSend_kept hD hB hex la c u hadapt hmsg hfr hN] with ω hrun M e j L τ
    hgood hjτ hτj hτe hτb
  obtain ⟨hR, hcan⟩ := hrun
  obtain ⟨hkn, hlag⟩ : KnownBy (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
        (world ω) la r (lookStart W c₀ j L) (lookStart W c₀ j L + ((L + 1 : ℕ) : ℝ) * W)
        ((j : ℝ) - 1)
      ∧ ¬ ENNReal.ofReal ((L + 1 : ℕ) : ℝ) < forwardDeliveryLag m f r
        (fun b => handoverNumber f (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω))
        (firstCapBlockGe m f
          (lookStart W c₀ j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1) (D ω)) (D ω) :=
    hgood
  have hℓ0 : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hhi := capBlockSpanHi_pos m
  have hlo := capBlockSpanLo_pos m
  have hs : lookStart W c₀ j L
      = (j : ℝ) - 1 - (((L + 1 : ℕ) : ℝ) * W + (4 * ((L + 1 : ℕ) : ℝ) + c₀)) := rfl
  have hWℓ : 0 ≤ ((L + 1 : ℕ) : ℝ) * W := mul_nonneg hℓ0 hW
  have hspec := firstCapBlockGe_spec hR.regular hR.shaped
    (lookStart W c₀ j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1)
  have hfw : firstCapBlockGe m f
        (lookStart W c₀ j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1) (D ω) = 0
      ∨ ∃ b t, firstCapBlockGe m f
          (lookStart W c₀ j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1) (D ω) ≤ b
        ∧ t < lookStart W c₀ j L
        ∧ capBlockDelivAtM m f r (fun b => handoverNumber f (paramsOfTold m la c u adaptTime)
          la (m.host r) b (D ω)) b (D ω) = some t := by
    by_cases h0 : firstCapBlockGe m f
        (lookStart W c₀ j L - 2 * capBlockSpanHi m - ((L + 1 : ℕ) : ℝ) - 1) (D ω) = 0
    · exact Or.inl h0
    · right
      have hend := (hspec.2 (Nat.pos_of_ne_zero h0)).2
      have hlt := lt_of_le_of_lt (not_lt.1 hlag) ((ENNReal.ofReal_lt_ofReal_iff
        (by linarith : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) + 1)).2 (lt_add_one _))
      unfold forwardDeliveryLag at hlt
      obtain ⟨⟨b, hb⟩, hbt⟩ := iInf_lt_iff.1 hlt
      dsimp only at hbt
      cases hcd : capBlockDelivAtM m f r (fun b => handoverNumber f
          (paramsOfTold m la c u adaptTime) la (m.host r) b (D ω)) b (D ω) with
      | none =>
        simp only [hcd] at hbt
        exact absurd hbt (not_lt.2 le_top)
      | some t =>
        simp only [hcd] at hbt
        have h1 := (ENNReal.ofReal_lt_ofReal_iff
          (by linarith : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) + 1)).1 hbt
        exact ⟨b, t, hb, by linarith, hcd⟩
  have h := card_inFlight_remote_le (hB ω) hR hmax hh (M := M) (e := e) hkn
    (by rw [hs]; linarith) (by linarith) hτb hspec.1 hfw (fun b hk => hcan _ b hk)
  refine h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (max_le ?_ ?_) hlo.le))
  · linarith [mul_nonneg hℓ0 (by linarith : (0 : ℝ) ≤ W + 5)]
  · rw [hs]
    linarith

end Good

end Unisono.Solutions.Adaptive
