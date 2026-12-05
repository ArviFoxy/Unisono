/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.FeedbackSlot

/-!
# The probability that no slot of a run gives the sender the records of a receiver

`feedback_slot_known` gives the sender the records of a receiver from a slot of time in which the
link of the feedback message is idle, the limits of the jitters and of the pauses of the sender
hold, and the first feedback message is neither dropped nor late. This file bounds the
probability that none of `L` slots in a row is such a slot.

* `measure_forall_not_or_le`: when events `B k` have probability at most `q` given any pattern of
  events `I k`, the probability that for every `k` the event `I k` fails or `B k` holds is at most
  the mean of `q` to the power of the number of the `I k` that hold.
* `measure_backlog_stretch_gt_le`, `measure_jitter_stretch_gt_le`, `measure_not_limitsHold_le`:
  the limits fail over a stretch of time of length `Γ` with probability at most
  `K (1 + Γ) e^(-α ℓ)`.
* `idleDraws`, `idlePattern`, `maskInvariant_idlePattern`: which slots are idle is an event of the
  draw that does not depend on the jitters and drops of the messages.
* `measure_idle_or_firstBad_le`: in every one of `L` slots the link is not idle or the first
  feedback message is bad with probability at most the mean of `q` to the power of the number of
  idle slots.
* `KnownBy`, `measure_not_knownBy_le`: the sender learns the records of a receiver within `L`
  slots, except with a probability that is at most `2 γ ^ L + K (1 + Γ) e^(-α ℓ)` for limits
  `ℓ`.

What this file does not show: what the sender does with the records.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable

/-! ## Events that are unlikely given any pattern of other events -/

/-- **Events that are unlikely given any pattern of other events**
(`measure_forall_not_or_le`): when, for every set `U` of indices below `L`, the events `B k` with
`k` in `U` all hold with probability at most `q ^ U.card` times the probability that the events
`I k` that hold are exactly those with `k` in `U`, the probability that for every `k` below `L`
the event `I k` fails or `B k` holds is at most the mean of `q` to the power of the number of the
`I k` that hold. -/
theorem measure_forall_not_or_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (L : ℕ)
    {I B : ℕ → Set Ω} {q : ℝ≥0∞} (hI : ∀ k, NullMeasurableSet (I k) P)
    (hU : ∀ U ⊆ Finset.range L,
      P {ω | (∀ k ∈ Finset.range L, (ω ∈ I k ↔ k ∈ U)) ∧ ∀ k ∈ U, ω ∈ B k}
        ≤ P {ω | ∀ k ∈ Finset.range L, (ω ∈ I k ↔ k ∈ U)} * q ^ U.card) :
    P {ω | ∀ k ∈ Finset.range L, ω ∉ I k ∨ ω ∈ B k}
      ≤ ∫⁻ ω, ∏ k ∈ Finset.range L, (open Classical in if ω ∈ I k then q else 1) ∂P := by
  classical
  set A : Finset ℕ → Set Ω := fun U => {ω | ∀ k ∈ Finset.range L, (ω ∈ I k ↔ k ∈ U)} with hAdef
  have hA : ∀ U, NullMeasurableSet (A U) P := fun U => by
    have e : A U = ⋂ k ∈ Finset.range L, {ω | ω ∈ I k ↔ k ∈ U} := by
      ext ω
      simp only [hAdef, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine Finset.nullMeasurableSet_biInter _ fun k _ => ?_
    by_cases hk : k ∈ U
    · have e' : {ω | ω ∈ I k ↔ k ∈ U} = I k := by
        ext ω
        simp [hk]
      rw [e']
      exact hI k
    · have e' : {ω | ω ∈ I k ↔ k ∈ U} = (I k)ᶜ := by
        ext ω
        simp [hk]
      rw [e']
      exact (hI k).compl
  set Uof : Ω → Finset ℕ := fun ω => (Finset.range L).filter fun k => ω ∈ I k with hUof
  have hmemA : ∀ ω, ω ∈ A (Uof ω) := fun ω k hk => by
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  have huniq : ∀ ω U, U ⊆ Finset.range L → ω ∈ A U → U = Uof ω := fun ω U hsub hω => by
    ext k
    rw [Finset.mem_filter]
    exact ⟨fun hk => ⟨hsub hk, (hω k (hsub hk)).2 hk⟩, fun hk => (hω k hk.1).1 hk.2⟩
  have hcover : {ω | ∀ k ∈ Finset.range L, ω ∉ I k ∨ ω ∈ B k}
      ⊆ ⋃ U ∈ (Finset.range L).powerset, {ω | ω ∈ A U ∧ ∀ k ∈ U, ω ∈ B k} := fun ω hω => by
    refine Set.mem_biUnion (x := Uof ω)
      (Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
      ⟨hmemA ω, fun k hk => ?_⟩
    rw [Finset.mem_filter] at hk
    exact (hω k hk.1).resolve_left (not_not.2 hk.2)
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hsum : ∑ U ∈ (Finset.range L).powerset, P {ω | ω ∈ A U ∧ ∀ k ∈ U, ω ∈ B k}
      ≤ ∑ U ∈ (Finset.range L).powerset, P (A U) * q ^ U.card :=
    Finset.sum_le_sum fun U hUm => hU U (Finset.mem_powerset.1 hUm)
  refine hsum.trans (le_of_eq ?_)
  have hpt : ∀ ω, ∏ k ∈ Finset.range L, (if ω ∈ I k then q else 1)
      = ∑ U ∈ (Finset.range L).powerset, (A U).indicator (fun _ => q ^ U.card) ω := fun ω => by
    rw [Finset.sum_eq_single (Uof ω)]
    · rw [Set.indicator_of_mem (hmemA ω), ← Finset.prod_filter, Finset.prod_const]
    · intro U hUm hne
      exact Set.indicator_of_notMem
        (fun hω => hne (huniq ω U (Finset.mem_powerset.1 hUm) hω)) _
    · intro hnot
      exact absurd (Finset.mem_powerset.2 (Finset.filter_subset _ _)) hnot
  simp only [hpt]
  rw [lintegral_finsetSum' _ fun U _ => (aemeasurable_const.indicator₀ (hA U))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [lintegral_indicator_const₀ (hA U), mul_comm]

/-! ## The limits over a stretch of time -/

section Limits

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R}

/-- **The backlog of a stable queue over a stretch of time** (`measure_backlog_stretch_gt_le`):
it exceeds `ℓ` at some time of a stretch of length `Γ` with probability at most
`(1 + e^θ) (1 + Γ) e^(-θ ℓ / 2)`. -/
theorem measure_backlog_stretch_gt_le {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ)
    (t₀ : Time) {Γ ℓ : ℝ} (hΓ : 0 ≤ Γ) (hℓ : 0 ≤ ℓ) :
    P {ω | ∃ τ, t₀ ≤ τ ∧ τ ≤ t₀ + Γ ∧ ℓ < GenerativeWorld.backlog (X ω) τ}
      ≤ ENNReal.ofReal ((1 + Real.exp θ) * (1 + Γ) * Real.exp (-(θ / 2) * ℓ)) := by
  set n : ℕ := ⌊Γ⌋₊ + 1 with hn
  have hcover : {ω | ∃ τ, t₀ ≤ τ ∧ τ ≤ t₀ + Γ ∧ ℓ < GenerativeWorld.backlog (X ω) τ}
      ⊆ ⋃ i ∈ Finset.range n, {ω | ∃ T ∈ Set.Icc (t₀ + (i : ℝ)) (t₀ + (i : ℝ) + 1),
        ℓ / 2 + ℓ / 2 < GenerativeWorld.backlog (X ω) T} := by
    rintro ω ⟨τ, h₁, h₂, hlt⟩
    have h0 : 0 ≤ τ - t₀ := sub_nonneg.2 h₁
    refine Set.mem_biUnion (x := ⌊τ - t₀⌋₊) (Finset.mem_coe.2 (Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))))) ⟨τ, ⟨?_, ?_⟩, ?_⟩
    · linarith [Nat.floor_le h0]
    · linarith [Nat.lt_floor_add_one (τ - t₀)]
    · rw [add_halves]
      exact hlt
  have hone : ∀ i : ℕ, P {ω | ∃ T ∈ Set.Icc (t₀ + (i : ℝ)) (t₀ + (i : ℝ) + 1),
        ℓ / 2 + ℓ / 2 < GenerativeWorld.backlog (X ω) T}
      ≤ ENNReal.ofReal ((1 + Real.exp θ) * Real.exp (-(θ / 2) * ℓ)) := fun i => by
    refine (measure_backlog_window_gt_le hX hμ hstab (t₀ + i) zero_le_one
      (by linarith : (0 : ℝ) ≤ ℓ / 2) (ℓ / 2)).trans ?_
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-θ * (ℓ / 2)) = Real.exp (-(θ / 2) * ℓ) := by
      congr 1
      ring
    have e2 : Real.exp (rate * 1 * (M - 1) - θ * (ℓ / 2))
        ≤ Real.exp θ * Real.exp (-(θ / 2) * ℓ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e3 : rate * 1 * (M - 1) = rate * (M - 1) := by ring
      rw [e3]
      linarith
    have e4 : (1 + Real.exp θ) * Real.exp (-(θ / 2) * ℓ)
        = Real.exp (-(θ / 2) * ℓ) + Real.exp θ * Real.exp (-(θ / 2) * ℓ) := by ring
    rw [e1, e4]
    linarith
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : (n : ℝ) ≤ 1 + Γ := by
    rw [hn]
    push_cast
    linarith [Nat.floor_le hΓ]
  have hpos : 0 ≤ (1 + Real.exp θ) * Real.exp (-(θ / 2) * ℓ) := by positivity
  calc (n : ℝ) * ((1 + Real.exp θ) * Real.exp (-(θ / 2) * ℓ))
      ≤ (1 + Γ) * ((1 + Real.exp θ) * Real.exp (-(θ / 2) * ℓ)) :=
        mul_le_mul_of_nonneg_right hn' hpos
    _ = (1 + Real.exp θ) * (1 + Γ) * Real.exp (-(θ / 2) * ℓ) := by ring

/-- **A jitter over a stretch of time** (`measure_jitter_stretch_gt_le`): with a
sub-exponential law of its levels, one of its levels in a stretch of length `Γ` is above `ℓ` with
probability at most `(1 + redraws Γ) M e^(-θ ℓ)`. -/
theorem measure_jitter_stretch_gt_le (hD : Prior m f P D) {θj Mj : ℝ}
    (hjit : JitterSubExp f θj Mj) (a b : H) {x : DelayProc} (hx : x.jitter = true) (t₀ : Time)
    {Γ ℓ : ℝ} (hΓ : 0 ≤ Γ) (hℓ : 0 ≤ ℓ) :
    P {ω | x.Above ℓ Γ t₀ (x.value a b (D ω))}
      ≤ ENNReal.ofReal ((1 + x.redraws f a b * Γ) * (Mj * Real.exp (-(θj * ℓ)))) := by
  set w : DelayWindows := DelayWindows.ofSubExp (fun y => Real.exp (-y)) (fun _ => θj)
    (fun _ => Mj) (fun y => if y.jitter = true then ℓ else 0) (fun _ => Γ) with hw
  have hv : w.Valid f a b := DelayWindows.valid_ofSubExp (fun _ _ => le_rfl)
    (fun y => by
      split_ifs
      exacts [hℓ, le_rfl])
    (fun s => by simp [DelayProc.jitter]) (fun _ => hΓ) (fun y hy => by
      cases y with
      | tx s => exact hjit.tx _
      | own s => exact hjit.link _ _
      | rx s => exact hjit.rx _
      | _ => exact absurd hy (by simp [DelayProc.jitter]))
  have h := measure_jitter_above_le hD hv hx t₀
  have e1 : w.limit x = ℓ := by simp [hw, DelayWindows.ofSubExp, hx]
  have e2 : w.length x = Γ := rfl
  have e3 : w.tail x = Mj * Real.exp (-(θj * ℓ)) := by simp [hw, DelayWindows.ofSubExp, hx]
  rw [e1, e2, e3] at h
  exact h

/-- **The limits fail over a stretch of time with a small probability**
(`measure_not_limitsHold_le`): at most `K (1 + Γ) e^(-α ℓ)` for a stretch of length `Γ`, with
constants `K` and `α > 0` of the two hosts. -/
theorem measure_not_limitsHold_le (hD : Prior m f P D) {θ M θj Mj : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (hjit : JitterSubExp f θj Mj)
    (a b : H) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ ∀ (t₀ : Time) (Γ ℓ : ℝ), 0 ≤ Γ → 0 ≤ ℓ →
      P {ω | ¬ LimitsHold (D ω) a b ℓ t₀ (t₀ + Γ)}
        ≤ ENNReal.ofReal (K * (1 + Γ) * Real.exp (-α * ℓ)) := by
  have hθj := (hjit.tx a).θ_pos
  have hθ := (hsub.host b).θ_pos
  have hMj : 1 ≤ Mj := (hjit.tx a).one_le_M
  set rt : ℝ := f.txJitterRate a with hrt
  set ro : ℝ := f.jitterRate a b with hro
  set rr : ℝ := f.rxJitterRate b with hrr
  have hrt0 : 0 ≤ rt := f.txJitterRate_nonneg a
  have hro0 : 0 ≤ ro := (f.jitterRate_pos a b).le
  have hrr0 : 0 ≤ rr := f.rxJitterRate_nonneg b
  set α : ℝ := min θj (θ / 2) with hα
  set K : ℝ := Mj * (3 + rt + ro + rr) + (1 + Real.exp θ) with hK
  refine ⟨K, α, by positivity, lt_min hθj (half_pos hθ), fun t₀ Γ ℓ hΓ hℓ => ?_⟩
  have hcover : {ω | ¬ LimitsHold (D ω) a b ℓ t₀ (t₀ + Γ)}
      ⊆ {ω | (DelayProc.tx true).Above ℓ Γ t₀ ((DelayProc.tx true).value a b (D ω))}
        ∪ {ω | (DelayProc.own true).Above ℓ Γ t₀ ((DelayProc.own true).value a b (D ω))}
        ∪ {ω | (DelayProc.rx false).Above ℓ Γ t₀ ((DelayProc.rx false).value a b (D ω))}
        ∪ {ω | ∃ τ, t₀ ≤ τ ∧ τ ≤ t₀ + Γ
          ∧ ℓ < GenerativeWorld.backlog ((D ω).hostPaused b) τ} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    exact hω fun τ hτ₀ hτ₁ =>
      ⟨DelayProc.redrawn_le_of_not_above (hD.shaped ω) rfl h1 hτ₀ hτ₁,
        DelayProc.redrawn_le_of_not_above (hD.shaped ω) rfl h2 hτ₀ hτ₁,
        DelayProc.redrawn_le_of_not_above (hD.shaped ω) rfl h3 hτ₀ hτ₁,
        not_lt.1 fun hlt => h4 ⟨τ, hτ₀, hτ₁, hlt⟩⟩
  have p1 : P {ω | (DelayProc.tx true).Above ℓ Γ t₀ ((DelayProc.tx true).value a b (D ω))}
      ≤ ENNReal.ofReal ((1 + rt * Γ) * (Mj * Real.exp (-(θj * ℓ)))) :=
    measure_jitter_stretch_gt_le hD hjit a b rfl t₀ hΓ hℓ
  have p2 : P {ω | (DelayProc.own true).Above ℓ Γ t₀ ((DelayProc.own true).value a b (D ω))}
      ≤ ENNReal.ofReal ((1 + ro * Γ) * (Mj * Real.exp (-(θj * ℓ)))) :=
    measure_jitter_stretch_gt_le hD hjit a b rfl t₀ hΓ hℓ
  have p3 : P {ω | (DelayProc.rx false).Above ℓ Γ t₀ ((DelayProc.rx false).value a b (D ω))}
      ≤ ENNReal.ofReal ((1 + rr * Γ) * (Mj * Real.exp (-(θj * ℓ)))) :=
    measure_jitter_stretch_gt_le hD hjit a b rfl t₀ hΓ hℓ
  have p4 := measure_backlog_stretch_gt_le (streaming_hostPaused_episode hD b) (hsub.host b)
    (hst.host b) t₀ hΓ hℓ
  set E : ℝ := Real.exp (-α * ℓ) with hE
  set Ej : ℝ := Real.exp (-(θj * ℓ)) with hEj
  set Eh : ℝ := Real.exp (-(θ / 2) * ℓ) with hEh
  have hEj0 : 0 ≤ Ej := (Real.exp_pos _).le
  have hEh0 : 0 ≤ Eh := (Real.exp_pos _).le
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hEjE : Ej ≤ E := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_left θj (θ / 2)) hℓ
    rw [← hα] at this
    linarith)
  have hEhE : Eh ≤ E := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right θj (θ / 2)) hℓ
    rw [← hα] at this
    linarith)
  have hA : ∀ r : ℝ, 0 ≤ r → (1 + r * Γ) * (Mj * Ej) ≤ (1 + r) * (Mj * ((1 + Γ) * E)) :=
    fun r hr => by
      have h1 : 1 + r * Γ ≤ (1 + r) * (1 + Γ) := by nlinarith [mul_nonneg hr hΓ]
      have h2 : Mj * Ej ≤ Mj * E := mul_le_mul_of_nonneg_left hEjE (by linarith)
      calc (1 + r * Γ) * (Mj * Ej) ≤ ((1 + r) * (1 + Γ)) * (Mj * E) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (1 + r) * (Mj * ((1 + Γ) * E)) := by ring
  have h4 : (1 + Real.exp θ) * (1 + Γ) * Eh ≤ (1 + Real.exp θ) * (1 + Γ) * E :=
    mul_le_mul_of_nonneg_left hEhE (by positivity)
  have hnn : ∀ r : ℝ, 0 ≤ r → 0 ≤ (1 + r * Γ) * (Mj * Ej) := fun r hr => by positivity
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add p1 p2)) p3)) p4).trans ?_))
  rw [← ENNReal.ofReal_add (hnn rt hrt0) (hnn ro hro0),
    ← ENNReal.ofReal_add (add_nonneg (hnn rt hrt0) (hnn ro hro0)) (hnn rr hrr0),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hnn rt hrt0) (hnn ro hro0)) (hnn rr hrr0))
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : K * (1 + Γ) * E = (1 + rt) * (Mj * ((1 + Γ) * E)) + (1 + ro) * (Mj * ((1 + Γ) * E))
      + (1 + rr) * (Mj * ((1 + Γ) * E)) + (1 + Real.exp θ) * (1 + Γ) * E := by
    rw [hK]
    ring
  rw [e]
  linarith [hA rt hrt0, hA ro hro0, hA rr hrr0]

end Limits

/-! ## The idle slots as events of the draw -/

section Idle

variable {H : Type} {R : ℕ}

/-- The draws in which slot `k` is idle for the processes at `a` and on its link to `b`. -/
def idleDraws (a b : H) (s Wd Wu : ℝ) (k : ℕ) : Set (Draw H R) :=
  {d | IdleSlot (LaneQueue.path a b d) s Wd Wu k}

/-- The draws in which the idle slots among the first `L` are those of `U`. -/
def idlePattern (a b : H) (s Wd Wu : ℝ) (L : ℕ) (U : Finset ℕ) : Set (Draw H R) :=
  {d | ∀ k ∈ Finset.range L, (d ∈ idleDraws a b s Wd Wu k ↔ k ∈ U)}

/-- The path of a process is a measurable function of the draw. -/
theorem LaneQueue.measurable_path (a b : H) (x : LaneQueue) :
    Measurable fun d : Draw H R => LaneQueue.path a b d x := by
  have hp := fun p : Part H R => measurable_part (GenerativeWorld.refOrientation H) p
  cases x
  exacts [hp (.outage a b), hp (.mediumStorm a), hp .channelStorm, hp (.hostPaused a),
    hp (.linkPaused a b)]

theorem measurableSet_idleDraws (a b : H) (s Wd Wu : ℝ) (k : ℕ) :
    MeasurableSet (idleDraws (R := R) a b s Wd Wu k) := by
  have e : idleDraws (R := R) a b s Wd Wu k = ⋂ x : LaneQueue,
      ({d | backlogM (LaneQueue.path a b d x) (s + (k : ℝ) * (Wd + Wu) + Wd) = 0}
        ∩ {d | LaneQueue.path a b d x (s + ((k + 1 : ℕ) : ℝ) * (Wd + Wu))
          - LaneQueue.path a b d x (s + (k : ℝ) * (Wd + Wu)) = 0}) := by
    ext d
    simp only [idleDraws, IdleSlot, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun x => ?_
  have hx := LaneQueue.measurable_path (R := R) a b x
  exact (measurableSet_eq_fun (measurable_backlogM_comp hx measurable_const)
      measurable_const).inter
    (measurableSet_eq_fun (((measurable_pi_apply _).comp hx).sub ((measurable_pi_apply _).comp hx))
      measurable_const)

/-- The paths of the processes do not depend on the jitters and drops of the messages. -/
theorem LaneQueue.path_maskDraw (a b : H) (c : H × H → ℕ) (d : Draw H R) :
    LaneQueue.path a b (maskDraw c d) = LaneQueue.path a b d := by
  funext x
  cases x <;> rfl

/-- Which slots are idle does not depend on the jitters and drops of the messages. -/
theorem maskInvariant_idlePattern (a b : H) (s Wd Wu : ℝ) (L : ℕ) (U : Finset ℕ) :
    MaskInvariant (idlePattern (R := R) a b s Wd Wu L U) := by
  refine ⟨?_, fun c d => by
    simp only [idlePattern, idleDraws, Set.mem_ofPred_eq, LaneQueue.path_maskDraw]⟩
  have e : idlePattern (R := R) a b s Wd Wu L U
      = ⋂ k ∈ Finset.range L, {d | d ∈ idleDraws a b s Wd Wu k ↔ k ∈ U} := by
    ext d
    simp only [idlePattern, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine Finset.measurableSet_biInter _ fun k _ => ?_
  by_cases hk : k ∈ U
  · have e' : {d : Draw H R | d ∈ idleDraws a b s Wd Wu k ↔ k ∈ U}
        = idleDraws a b s Wd Wu k := by
      ext d
      simp [hk]
    rw [e']
    exact measurableSet_idleDraws a b s Wd Wu k
  · have e' : {d : Draw H R | d ∈ idleDraws a b s Wd Wu k ↔ k ∈ U}
        = (idleDraws a b s Wd Wu k)ᶜ := by
      ext d
      simp [hk]
    rw [e']
    exact (measurableSet_idleDraws a b s Wd Wu k).compl

end Idle

/-! ## The first feedback messages of the idle slots -/

/-- The boundaries of the windows of the slots: boundary `2 k` is the fixed time of slot `k`, and
boundary `2 k + 1` is `σ` later. -/
def slotBound (s W Wd σ : ℝ) (n : ℕ) : Time :=
  s + ((n / 2 : ℕ) : ℝ) * W + Wd + if n % 2 = 0 then 0 else σ

theorem slotBound_even (s W Wd σ : ℝ) (k : ℕ) :
    slotBound s W Wd σ (2 * k) = s + (k : ℝ) * W + Wd := by
  unfold slotBound
  rw [Nat.mul_div_cancel_left k (by norm_num), ite_eq_left (Nat.mul_mod_right 2 k), add_zero]

theorem slotBound_odd (s W Wd σ : ℝ) (k : ℕ) :
    slotBound s W Wd σ (2 * k + 1) = s + (k : ℝ) * W + Wd + σ := by
  unfold slotBound
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : ¬ (2 * k + 1) % 2 = 0 := by omega
  rw [h1, ite_eq_right h2]

theorem slotBound_mono {s W Wd σ : ℝ} (hσ0 : 0 ≤ σ) (hσW : σ ≤ W) :
    Monotone (slotBound s W Wd σ) :=
  monotone_nat_of_le_succ fun n => by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [slotBound_even, slotBound_odd]
      linarith
    · have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e, slotBound_even, slotBound_odd]
      push_cast
      linarith

/-- **The messages of a kind in a window** (`windowRule`): those from `a` to `b` with a content in
`C` that `a` sends at a reading of its clock from `tStart` to before `tStop`. -/
def windowRule {H : Type} {R : ℕ} (a b : H) (C : Set (Msg H R ℝ × CodedSend))
    (tStart tStop : Draw H R → ℝ) : SendRule H R (Msg H R ℝ) where
  host := a
  dest := b
  content := C
  start := tStart
  stop := tStop

/-- **The first messages of a kind in separate windows are bad independently**
(`measure_windowRule_subproduct_le`): for windows that do not overlap and a set `A` of jitters
and drops of probability at most `q`, the probability that an event `F` of the rest of the draw
holds and the first message of every window of `U` has its jitter and drop in `A` is at most
`P(F) q ^ U.card`. -/
theorem measure_windowRule_subproduct_le {H : Type} {R : ℕ} [Finite H] [DecidableEq H]
    [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {τ : CodedSolution H R (Msg H R ℝ)} (hτ : CodedMeasurableSolution τ) (la : ℕ+)
    (a b : H) (C : Set (Msg H R ℝ × CodedSend)) {tStart tStop : ℕ → Draw H R → ℝ}
    (hd : ∀ k, (windowRule a b C (tStart k) (tStop k)).Decided)
    (hsep : ∀ k₁ k₂, k₁ ≠ k₂ →
      (∀ d, tStop k₁ d ≤ tStart k₂ d) ∨ ∀ d, tStop k₂ d ≤ tStart k₁ d)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {q : ℝ≥0∞} (hq : drawLaw f (a, b) A ≤ q)
    (U : Finset ℕ) {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ ∀ k ∈ U,
        D ω ∈ ((windowRule a b C (tStart k) (tStop k)).message hτ m f la (hd k)).sentIn
          Set.univ A}
      ≤ P {ω | D ω ∈ F} * q ^ U.card := by
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  have hbound := measure_chosen_sentIn_le hD (knownAt_sentBefore τ m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la) hτ t)
    (fun d => sentBefore_mono d)
    (fun k => (windowRule a b C (tStart k) (tStop k)).message hτ m f la (hd k))
    (fun k₁ k₂ hne t => SendRule.disjoint_message hτ (hd k₁) (hd k₂)
      (Or.inr (Or.inr (Or.inr ⟨rfl, hsep k₁ k₂ hne⟩))) t)
    hA (p := fun _ => q) (fun _ => hq) U hF
  simpa only [Finset.prod_const] using hbound

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **In every slot of a run, the link is not idle or the first message of a kind is bad**
(`measure_idle_or_firstBad_le`), for the messages from `a` to `b` with a content in a measurable
set `C`: the probability is at most the mean of `q` to the power of the number of idle slots,
where `q` bounds the probability that a message is dropped or has a jitter above `J`. -/
theorem measure_idle_or_firstBad_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    (a b : H) {C : Set (Msg H R ℝ × CodedSend)}
    (hC : ∀ [MeasurableSpace H] [DiscreteMeasurableSpace H], MeasurableSet C)
    {s Wd Wu σ J ρ : ℝ} (hσ0 : 0 ≤ σ) (hσW : σ ≤ Wd + Wu) (hρ0 : 0 ≤ ρ)
    (hρ : f.pktJitterLaw a b (Set.Ioi J) ≤ ENNReal.ofReal ρ) (L : ℕ) :
    P {ω | ∀ k ∈ Finset.range L, ¬ IdleSlot (LaneQueue.path a b (D ω)) s Wd Wu k
        ∨ FirstBad (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) (world ω) la
          (D ω) J a b C (s + (k : ℝ) * (Wd + Wu) + Wd)
          (s + (k : ℝ) * (Wd + Wu) + Wd + σ)}
      ≤ ∫⁻ ω, ∏ k ∈ Finset.range L,
        (open Classical in if IdleSlot (LaneQueue.path a b (D ω)) s Wd Wu k
          then ENNReal.ofReal (f.lossProbability a b + ρ) else 1) ∂P := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  set cfg := ToldConfig.ofTold m with hcfg
  set p := paramsOfTold m lookahead c u adaptTime with hp
  have hτ : CodedMeasurableSolution (adaptiveCodedSolution cfg p) :=
    adaptiveCodedSolutionOfTold_codedMeasurable m lookahead c u adaptTime
  set φ : ℕ → ((q : scheduleParts (R := R) a b) → q.1.Val) → Time :=
    fun n _ => slotBound s (Wd + Wu) Wd σ n with hφ
  have hφm : ∀ n, Measurable (φ n) := fun n => measurable_const
  have hmono : ∀ d : Draw H R, Monotone fun n => φ n (scheduleOf a b d) := fun d =>
    slotBound_mono hσ0 hσW
  set tStart : ℕ → Draw H R → ℝ := fun k => boundaryReading f φ a (2 * k) with htStart
  set tStop : ℕ → Draw H R → ℝ := fun k => boundaryReading f φ a (2 * k + 1) with htStop
  have hdec : ∀ k, (windowRule a b C (tStart k) (tStop k)).Decided := fun k =>
    ⟨hC, measurable_boundaryReading f hφm a _, measurable_boundaryReading f hφm a _,
      boundaryReading_maskDraw f φ a _, boundaryReading_maskDraw f φ a _⟩
  have hlt : ∀ k₁ k₂ : ℕ, k₁ < k₂ → ∀ d, tStop k₁ d ≤ tStart k₂ d := fun k₁ k₂ h d =>
    fifoMax_mono _ (by omega)
  have hsep : ∀ k₁ k₂, k₁ ≠ k₂ →
      (∀ d, tStop k₁ d ≤ tStart k₂ d) ∨ ∀ d, tStop k₂ d ≤ tStart k₁ d := fun k₁ k₂ hne => by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [Or.inl (hlt k₁ k₂ h), Or.inr (hlt k₂ k₁ h)]
  have hA : MeasurableSet (badDraws J) :=
    (measurable_snd (measurableSet_singleton true)).union (measurable_fst measurableSet_Ioi)
  refine measure_forall_not_or_le L (I := fun k => {ω | D ω ∈ idleDraws a b s Wd Wu k})
    (B := fun k => {ω | FirstBad cfg p (world ω) la (D ω) J a b C
      (s + (k : ℝ) * (Wd + Wu) + Wd) (s + (k : ℝ) * (Wd + Wu) + Wd + σ)})
    (fun k => hD.aemeasurable.nullMeasurable (measurableSet_idleDraws a b s Wd Wu k))
    fun U _ => ?_
  have hsub := measure_windowRule_subproduct_le hD hτ la a b C hdec hsep hA
    (drawLaw_badDraws_le f (a, b) hρ0 hρ) U (maskInvariant_idlePattern a b s Wd Wu L U)
  refine (measure_mono_ae ?_).trans hsub
  filter_upwards [ae_runOfDraw hD hB hex lookahead c u hadapt la] with ω hR
  rintro ⟨hpat, hbadU⟩
  refine ⟨hpat, fun k hk => FirstBad.mem_sentIn hR hτ (hdec k) ?_ ?_ (hbadU k hk)⟩
  · change boundaryReading f φ a (2 * k) (D ω) = _
    rw [boundaryReading_eq hR.regular (hmono _) a (2 * k), hR.clock, hφ]
    dsimp only
    rw [slotBound_even]
    rfl
  · change boundaryReading f φ a (2 * k + 1) (D ω) = _
    rw [boundaryReading_eq hR.regular (hmono _) a (2 * k + 1), hR.clock, hφ]
    dsimp only
    rw [slotBound_odd]
    rfl

/-- **The sender has learnt the records of a receiver** (`KnownBy`): there is a step `ν` before
every step from the time `t₁` on and after every step before the time `t₀` at which the host of
speaker `r` handles an event, whose records of `r` the sender holds at every step after the time
`t₂`. -/
def KnownBy (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (t₀ t₁ t₂ : Time) : Prop :=
  ∃ ν, (∀ n, t₁ ≤ (adaptiveCodedSolution cfg p).eventTime w la n → ν ≤ n)
    ∧ (∀ n' obs, HandlesAt (adaptiveCodedSolution cfg p) w la n' (cfg.host r) obs →
      (adaptiveCodedSolution cfg p).eventTime w la n' < t₀ → n' < ν)
    ∧ ∀ n, t₂ < (adaptiveCodedSolution cfg p).eventTime w la n →
      (netList cfg p w la ν r).length ≤ ((hostAt cfg p w la n cfg.sender).epochStats r).total

/-- **The sender learns the records of a receiver within `L` slots, except with a small
probability** (`measure_not_knownBy_le`). For a speaker `r` on a host other than the sender, with
`q < 1` a bound of the probability that a feedback message is dropped or has a jitter above `J`:
there are a length `Wd` and constants `K` and `α > 0` such that, for slots of length `Wd + Wu`
from any time `s` on, the sender fails to hold, after `s` plus `L` slots plus `4 ℓ`, the round
trip and `J`, the records that the host had made before `s`, with probability at most
`2 γ ^ L + K (1 + Γ) e^(-α ℓ)`, where `γ < 1` and `Γ` is the length of the stretch. -/
theorem measure_not_knownBy_le (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) {θ M θj Mj : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (r : Fin R) (hh : m.host r ≠ m.sender)
    (htick : 0 < (paramsOfTold m lookahead c u adaptTime).tick)
    (hroom : ⌊(ToldConfig.ofTold m).rateBound / (paramsOfTold m lookahead c u adaptTime).tick⌋₊
      + 1 ≤ (paramsOfTold m lookahead c u adaptTime).fbMsgs)
    (hmax : 0 ≤ (paramsOfTold m lookahead c u adaptTime).maxLat) {J ρ : ℝ} (hJ0 : 0 ≤ J)
    (hρ0 : 0 ≤ ρ) (hρ : f.pktJitterLaw (m.host r) m.sender (Set.Ioi J) ≤ ENNReal.ofReal ρ)
    (hq1 : f.lossProbability (m.host r) m.sender + ρ < 1) :
    ∃ Wd K α : ℝ, 1 ≤ Wd ∧ 0 ≤ K ∧ 0 < α ∧ ∀ (Wu σ : ℝ), 0 ≤ σ →
      (paramsOfTold m lookahead c u adaptTime).tick ≤ Real.exp (-m.clockTolerance) * σ →
      σ + f.roundTrip (m.host r) m.sender ≤ Wu → ∀ (s : Time) (L : ℕ) (ℓ : ℝ), 0 ≤ ℓ →
      P {ω | ¬ KnownBy (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) (world ω)
          la r s (s + (L : ℝ) * (Wd + Wu))
          (s + (L : ℝ) * (Wd + Wu) + (4 * ℓ + f.roundTrip (m.host r) m.sender + J))}
        ≤ 2 * ENNReal.ofReal (1 - (1 - (f.lossProbability (m.host r) m.sender + ρ))
            * (idleProb (LaneQueue.rate f (m.host r) m.sender) (Wd + Wu) / 8)) ^ L
          + ENNReal.ofReal (K * (1 + ((L : ℝ) * (Wd + Wu)
            + (3 * ℓ + f.roundTrip (m.host r) m.sender + J))) * Real.exp (-α * ℓ)) := by
  obtain ⟨Wd, hWd, hidle⟩ := lintegral_prod_laneIdle_le hD hsub hst hsubS hstS hsubC hstC
    (m.host r) m.sender
  obtain ⟨K, α, hK, hα, hlim⟩ := measure_not_limitsHold_le hD hsub hst hjit (m.host r) m.sender
  refine ⟨Wd, K, α, hWd, hK, hα, fun Wu σ hσ0 hσ hWu s L ℓ hℓ => ?_⟩
  have hrt := f.roundTrip_pos (m.host r) m.sender
  have hWu0 : 0 ≤ Wu := by linarith
  have hWd0 : 0 ≤ Wd := by linarith
  have hW0 : 0 ≤ Wd + Wu := by linarith
  have hLW : 0 ≤ (L : ℝ) * (Wd + Wu) := mul_nonneg (Nat.cast_nonneg L) hW0
  have hq0 : 0 ≤ f.lossProbability (m.host r) m.sender + ρ :=
    add_nonneg (f.lossProbability_nonneg _ _) hρ0
  have h1 := (measure_idle_or_firstBad_le hD hB hex lookahead c u hadapt la (m.host r) m.sender
    (C := feedbackContent) measurableSet_feedbackContent (s := s) (J := J) hσ0
    (by linarith : σ ≤ Wd + Wu) hρ0 hρ L).trans
    (hidle Wu hWu0 s _ hq0 hq1 L)
  have h2 := hlim s ((L : ℝ) * (Wd + Wu) + (3 * ℓ + f.roundTrip (m.host r) m.sender + J)) ℓ
    (by linarith) hℓ
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  filter_upwards [ae_runOfDraw hD hB hex lookahead c u hadapt la] with ω hR
  refine fun hω => by_contra fun hnot => ?_
  have hA' : ¬ ∀ k ∈ Finset.range L,
      ¬ IdleSlot (LaneQueue.path (m.host r) m.sender (D ω)) s Wd Wu k
        ∨ FirstBad (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) (world ω) la
          (D ω) J (m.host r) m.sender feedbackContent (s + (k : ℝ) * (Wd + Wu) + Wd)
          (s + (k : ℝ) * (Wd + Wu) + Wd + σ) := fun h => hnot (Or.inl h)
  have hB' : LimitsHold (D ω) (m.host r) m.sender ℓ s
      (s + ((L : ℝ) * (Wd + Wu) + (3 * ℓ + f.roundTrip (m.host r) m.sender + J))) :=
    not_not.1 fun h => hnot (Or.inr h)
  push Not at hA'
  obtain ⟨k, hk, hidlek, hbadk⟩ := hA'
  have hkL : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Finset.mem_range.1 hk
  have hkW := mul_le_mul_of_nonneg_right hkL hW0
  have hk0 : 0 ≤ (k : ℝ) * (Wd + Wu) := mul_nonneg (Nat.cast_nonneg k) hW0
  have e : f.roundTrip ((ToldConfig.ofTold m).host r) (ToldConfig.ofTold m).sender
      = f.roundTrip (m.host r) m.sender := rfl
  obtain ⟨ν, g1, g2, g3⟩ := feedback_slot_known hR htick hh hroom hmax rfl hWd0 hℓ hJ0 hσ0 hσ hWu
    hidlek (hB'.mono (by linarith) (by linarith [e])) hbadk
  exact hω (Exists.intro ν ⟨fun n hn => g1 n (by linarith),
    fun n' obs hat hn' => g2 n' obs hat (by linarith), fun n hn => g3 n (by linarith [e])⟩)

end Run

end Unisono.Solutions.Adaptive
