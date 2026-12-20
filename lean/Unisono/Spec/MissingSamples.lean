/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CostLimits
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public noncomputable section

namespace Unisono.Spec

open scoped ENNReal NNReal
open Filter Topology

variable {H : Type} {R : ℕ}

/-- If, at every horizon, a cost accrued is at most a finite constant plus
`k` times another cost accrued, its long-run average is at most `k` times the
long-run average of the other. -/
theorem longRun_le_mul_add {A B : Time → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (k : ℝ≥0)
    (h : ∀ T, A T ≤ C + k * B T) : longRun A ≤ k * longRun B := by
  unfold longRun
  have h0 : Tendsto (fun T : ℝ => C / ENNReal.ofReal T) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr hC)
  rw [← limsup_weighted]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ T : ℝ in atTop, C / ENNReal.ofReal T ≤ ε :=
    (h0.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε))).mono
      fun T hT => hT.le
  have hbound : ∀ᶠ T : ℝ in atTop,
      A T / ENNReal.ofReal T ≤ (k : ℝ≥0∞) * B T / ENNReal.ofReal T + ε := by
    filter_upwards [hev] with T hT
    calc A T / ENNReal.ofReal T ≤ (C + k * B T) / ENNReal.ofReal T :=
          ENNReal.div_le_div_right (h T) _
      _ = C / ENNReal.ofReal T + k * B T / ENNReal.ofReal T := ENNReal.add_div
      _ ≤ ε + k * B T / ENNReal.ofReal T := by gcongr
      _ = k * B T / ENNReal.ofReal T + ε := add_comm _ _
  calc limsup (fun T => A T / ENNReal.ofReal T) atTop
      ≤ limsup (fun T : ℝ => (k : ℝ≥0∞) * B T / ENNReal.ofReal T + ε) atTop :=
        limsup_le_limsup hbound
    _ = limsup (fun T : ℝ => (k : ℝ≥0∞) * B T / ENNReal.ofReal T) atTop + ε :=
        limsup_add_const atTop _ _ (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
          (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))

/-- When a playback device's output samples leave without end, those that
leave before the true time `T` are the first ones, up to a number. -/
theorem PlaybackDevice.tsum_out_lt (d : PlaybackDevice) {T : Time}
    (hunb : ∃ k, T ≤ d.out k) (cost : ℕ → ℝ≥0∞) :
    ∑' k, (if d.out k < T then cost k else 0)
      = ∑ k ∈ Finset.range (Nat.find hunb), cost k := by
  rw [tsum_eq_sum (s := Finset.range (Nat.find hunb))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : d.out k < T := not_le.mp (Nat.find_min hunb (Finset.mem_range.mp hk))
    simp [hlt]
  · intro k hk
    have hge : Nat.find hunb ≤ k := by simpa using hk
    have hT : T ≤ d.out k := (Nat.find_spec hunb).trans (d.out_strictMono.monotone hge)
    simp [not_lt.mpr hT]

/-- A cost of the output samples accrued until `T`, as a finite sum, when
the output samples of every speaker leave without end. -/
theorem World.accruedOutputs_eq_sum (w : World H R) (cost : Fin R → ℕ → ℝ≥0∞) {T : Time}
    (hout : ∀ r, ∃ k, T ≤ (w.speaker r).out k) :
    w.accruedOutputs cost T
      = (R : ℝ≥0∞)⁻¹ * ∑ r, ∑ k ∈ Finset.range (Nat.find (hout r)), cost r k := by
  unfold World.accruedOutputs
  congr 1
  exact Finset.sum_congr rfl fun r _ => (w.speaker r).tsum_out_lt (hout r) (cost r)

/-- The number of output samples just before `M` that play nothing of the
source, back to the last one that plays it. -/
def trailing (plays : ℕ → Option ℝ) : ℕ → ℕ
  | 0 => 0
  | M + 1 =>
      match plays M with
      | none => trailing plays M + 1
      | some _ => 0

theorem trailing_succ_none {plays : ℕ → Option ℝ} {M : ℕ} (h : plays M = none) :
    trailing plays (M + 1) = trailing plays M + 1 := by
  simp [trailing, h]

theorem trailing_succ_some {plays : ℕ → Option ℝ} {M : ℕ} {x : ℝ} (h : plays M = some x) :
    trailing plays (M + 1) = 0 := by
  simp [trailing, h]

/-- The output sample just before the trailing ones that play nothing plays
the source. -/
theorem isSome_before_trailing (plays : ℕ → Option ℝ) (M : ℕ) (h : trailing plays M < M) :
    (plays (M - 1 - trailing plays M)).isSome := by
  induction M with
  | zero => simp at h
  | succ M ih =>
    cases hM : plays M with
    | none =>
      rw [trailing_succ_none hM] at h ⊢
      have h' : trailing plays M < M := by omega
      have e : M + 1 - 1 - (trailing plays M + 1) = M - 1 - trailing plays M := by omega
      rw [e]
      exact ih h'
    | some x =>
      rw [trailing_succ_some hM]
      simp [hM]

end Unisono.Spec
