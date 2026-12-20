/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.World

@[expose] public noncomputable section

namespace Unisono.Spec.Processes

/-- `v` is the backlog at true time `t` of a link or a host whose paused time
is recorded by `paused`: the paused time that has begun and is not yet over.
A link or a host works one second of it off per second while any is left,
so the backlog is the largest, over the earlier true times `s`, of the paused
time that began between `s` and `t` minus the time between them. -/
def IsBacklog (paused : Time → ℝ) (t : Time) (v : ℝ) : Prop :=
  IsLUB {x | ∃ s ≤ t, x = paused t - paused s - (t - s)} v

/-- The backlog at true time `t` of a link or a host whose paused time is
recorded by `paused`: the least upper bound that `IsBacklog` describes, when
there is one. -/
def backlog (paused : Time → ℝ) (t : Time) : ℝ :=
  sSup {x | ∃ s ≤ t, x = paused t - paused s - (t - s)}

/-- A backlog is not negative. -/
theorem IsBacklog.nonneg {paused : Time → ℝ} {t : Time} {v : ℝ} (h : IsBacklog paused t v) :
    0 ≤ v :=
  h.1 ⟨t, le_rfl, by simp⟩

/-- **A backlog falls by at most one second per second.** When the paused
time that has begun never decreases, the true time at which the backlog of
time `t` is worked off, `t + v`, is no later than that of any later time. -/
theorem IsBacklog.add_le_add {paused : Time → ℝ} (hmono : Monotone paused) {t t' : Time}
    {v v' : ℝ} (h : IsBacklog paused t v) (h' : IsBacklog paused t' v') (htt' : t ≤ t') :
    t + v ≤ t' + v' := by
  have hv : v ≤ v' + (t' - t) := by
    apply h.2
    rintro x ⟨s, hs, rfl⟩
    have h1 := h'.1 ⟨s, hs.trans htt', rfl⟩
    have h2 := hmono htt'
    linarith
  linarith

end Unisono.Spec.Processes

namespace Unisono.Spec.Streaming

/-- Running maximum of `g` over blocks `b' ≤ b`, modeling a FIFO callback queue. -/
def fifoMax (g : ℕ → Time) (b : ℕ) : Time :=
  (Finset.range (b + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero b)) g

theorem le_fifoMax (g : ℕ → Time) (b : ℕ) : g b ≤ fifoMax g b :=
  Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_self b))

theorem fifoMax_mono (g : ℕ → Time) : Monotone (fifoMax g) := by
  intro a b hab
  unfold fifoMax
  refine Finset.sup'_le _ _ fun c hc => ?_
  exact Finset.le_sup' g (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hc)
    (Nat.succ_le_succ hab)))

theorem fifoMax_add_const (g : ℕ → Time) (c : ℝ) (b : ℕ) :
    fifoMax (fun b' => g b' + c) b = fifoMax g b + c := by
  unfold fifoMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun b' hb' => ?_
    exact add_le_add (Finset.le_sup' g hb') le_rfl
  · rw [← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun b' hb' => ?_
    have h1 := Finset.le_sup' (fun k => g k + c) hb'
    linarith

theorem backlog_nonneg (X : Time → ℝ) (t : Time) : 0 ≤ Processes.backlog X t := by
  unfold Processes.backlog
  by_cases hb : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}
  · exact le_csSup hb ⟨t, le_rfl, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hb]

end Unisono.Spec.Streaming
