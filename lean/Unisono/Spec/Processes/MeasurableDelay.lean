/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.MeasureTheory.Function.Floor
public import Unisono.Spec.Processes.Backlog
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public noncomputable section

namespace Unisono.Spec.Processes

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- A rational time after `t`, at most `1 / (n + 1)` later. -/
def ratAfter (n : ℕ) (t : ℝ) : ℚ := ((⌊t * ((n : ℝ) + 1)⌋ : ℚ) + 1) / ((n : ℚ) + 1)

theorem measurable_ratAfter (n : ℕ) : Measurable (ratAfter n) :=
  (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
    (Int.measurable_floor.comp (measurable_id.mul_const _))

theorem lt_ratAfter (n : ℕ) (t : ℝ) : t < (ratAfter n t : ℝ) := by
  unfold ratAfter
  push_cast
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hn]
  exact Int.lt_floor_add_one _

theorem ratAfter_le (n : ℕ) (t : ℝ) : (ratAfter n t : ℝ) ≤ t + 1 / ((n : ℝ) + 1) := by
  unfold ratAfter
  push_cast
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hn, add_mul, one_div, inv_mul_cancel₀ hn.ne']
  linarith [Int.floor_le (t * ((n : ℝ) + 1))]

theorem tendsto_ratAfter (t : ℝ) :
    Tendsto (fun n : ℕ => (ratAfter n t : ℝ)) atTop (𝓝[Set.Ici t] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (lt_ratAfter n t).le⟩
  have hlim : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (lt_ratAfter n t).le) (fun n => ratAfter_le n t)

/-- The value of a function of time just after the time `t`: the upper limit
of its values at rational times that decrease to `t`. -/
def valueAfter (X : Time → ℝ) (t : ℝ) : ℝ :=
  limsup (fun n : ℕ => X (ratAfter n t)) atTop

/-- Where a function of time is continuous from the right, its value just
after a time is its value at the time. -/
theorem valueAfter_eq {X : Time → ℝ} {t : ℝ} (h : ContinuousWithinAt X (Set.Ici t) t) :
    valueAfter X t = X t :=
  (h.tendsto.comp (tendsto_ratAfter t)).limsup_eq

theorem measurable_valueAfter : Measurable fun p : (Time → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (Time → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  exact h.comp (measurable_fst.prodMk ((measurable_ratAfter n).comp measurable_snd))

/-- The backlog at true time `t` of a link or a host whose paused time is
`X`, from the values of `X` just after `t` and just after the earlier times
at rational distances from `t`. -/
def backlogM (X : Time → ℝ) (t : ℝ) : ℝ :=
  ⨆ q : {q : ℚ // 0 ≤ q}, valueAfter X t - valueAfter X (t - (q : ℚ)) - (q : ℚ)

theorem measurable_backlogM : Measurable fun p : (Time → ℝ) × ℝ => backlogM p.1 p.2 :=
  Measurable.iSup fun _ => (measurable_valueAfter.sub (measurable_valueAfter.comp
    (measurable_fst.prodMk (measurable_snd.sub_const _)))).sub_const _

/-- For a paused time that is continuous from the right, the backlog from
its values at the earlier times at rational distances. -/
theorem backlogM_eq_iSup {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (t : ℝ) : backlogM X t = ⨆ q : {q : ℚ // 0 ≤ q}, X t - X (t - (q : ℚ)) - (q : ℚ) := by
  unfold backlogM
  simp only [valueAfter_eq (hright _)]

/-- **`backlogM` is the backlog**, for a paused time that never decreases
and is continuous from the right. -/
theorem backlogM_eq {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {t v : ℝ} (h : IsBacklog X t v) :
    backlogM X t = v := by
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hright]
  refine IsLUB.ciSup_eq ⟨?_, ?_⟩
  · rintro x ⟨q, rfl⟩
    have hq : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2
    exact h.1 ⟨t - (q : ℚ), by linarith, by ring⟩
  · intro y hy
    refine h.2 ?_
    rintro x ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - s < t - s + ε by linarith)
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := (sub_nonneg.mpr hs).trans hq1.le
      exact_mod_cast this
    have h1 : X t - X (t - (q : ℝ)) - (q : ℝ) ≤ y := hy ⟨⟨q, hq0⟩, rfl⟩
    have h2 := hmono (show t - (q : ℝ) ≤ s by linarith)
    linarith

end Unisono.Spec.Processes
