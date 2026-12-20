/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.CodedTransport

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport

variable {H Msg : Type} [DecidableEq H]

/-- The number of the first `l` entries of a list of sends that go to host `j`. -/
def countTo (L : List (H × Msg × CodedSend)) (l : ℕ) (j : H) : ℕ :=
  ∑ k ∈ Finset.range l, if L[k]?.map Prod.fst = some j then 1 else 0

/-- `countTo` counts the entries of the first `l` that go to `j`. -/
theorem countTo_eq_countP (L : List (H × Msg × CodedSend)) (l : ℕ) (j : H) :
    countTo L l j = (L.take l).countP fun s => decide (s.1 = j) := by
  induction l with
  | zero => simp [countTo]
  | succ l ih =>
    rw [countTo, Finset.sum_range_succ, ← countTo, ih, List.take_add_one, List.countP_append]
    congr 1
    cases L[l]? with
    | none => simp
    | some s => by_cases hs : s.1 = j <;> simp [hs]

/-- `countTo` grows with the number of entries. -/
theorem countTo_mono (L : List (H × Msg × CodedSend)) (j : H) : Monotone fun l => countTo L l j :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- `countTo` is at most the number of all entries that go to `j`. -/
theorem countTo_le (L : List (H × Msg × CodedSend)) (l : ℕ) (j : H) :
    countTo L l j ≤ L.countP fun s => decide (s.1 = j) := by
  rw [countTo_eq_countP]
  exact (List.take_sublist l L).countP_le

/-- The entry `l` of a list of sends, when it goes to `j`, raises the count by one. -/
theorem countTo_succ {L : List (H × Msg × CodedSend)} {l : ℕ} {j : H} {s : H × Msg × CodedSend}
    (hs : L[l]? = some s) (hj : s.1 = j) : countTo L (l + 1) j = countTo L l j + 1 := by
  rw [countTo, Finset.sum_range_succ, ← countTo]
  simp [hs, hj]

end Unisono.Solutions.Adaptive
