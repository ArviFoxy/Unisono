/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.Data.Sym.Sym2

@[expose] public noncomputable section

namespace Unisono.Spec.Processes

variable {H : Type}

/-- A choice of one of the two orders of every pair of distinct hosts. The
split of a pair in one order determines its split in the other, so the
independence of the splits is stated for one order of each pair. -/
abbrev Orientation (H : Type) : Type :=
  (z : {z : Sym2 H // ¬ z.IsDiag}) → {p : H × H // s(p.1, p.2) = z.1}

/-- The pair of two distinct hosts. -/
def pairOf (i j : H) (h : i ≠ j) : {z : Sym2 H // ¬ z.IsDiag} :=
  ⟨s(i, j), by simpa using h⟩

/-- A fixed order of every pair of distinct hosts, chosen once. -/
def refOrientation (H : Type) : Orientation H := fun z =>
  ⟨Quot.out z.1, Quot.out_eq z.1⟩

/-- The fixed order of the pair of `i` and `j` is `(i, j)` or `(j, i)`. -/
theorem refOrientation_pairOf (i j : H) (h : i ≠ j) :
    (refOrientation H (pairOf i j h)).1 = (i, j)
      ∨ (refOrientation H (pairOf i j h)).1 = (j, i) := by
  have hp := (refOrientation H (pairOf i j h)).2
  rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

end Unisono.Spec.Processes
