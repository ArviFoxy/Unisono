/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm

/-!
# What the sender reads off the handover of a capture block

In a world of the streaming model the handover of capture block `b` brings the frames of the
block, or no frame when the capture device has overwritten the block. The sender of the adaptive
algorithm takes the block's first frame from the handover and falls back to
`b * capBlock` when the handover is empty.

* `handed_first_eq`: both cases give the block's first frame `b * capBlock`.
* `handed_isEmpty_iff`: the handover is empty exactly when the device has overwritten the block.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld

variable {H : Type} {R : ℕ}

/-- The first frame the sender reads off the handover of capture block `b` is `b * capBlock`,
whether or not the capture device still has the block. -/
theorem handed_first_eq {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (b : ℕ) :
    ((((w.source.brings b).map fun j => (j, w.target j)).head?.map Prod.fst).getD
        (b * (ToldConfig.ofTold m).capBlock)) = b * (ToldConfig.ofTold m).capBlock := by
  cases hh : ((w.source.brings b).map fun j => (j, w.target j)).head? with
  | none => rfl
  | some x =>
    have hcap : (ToldConfig.ofTold m).capBlock = m.devBlockSize none :=
      max_eq_right (m.devBlockSize_pos none)
    rw [Option.map_some, Option.getD_some, (CaptureDevice.of_head?_brings_map hh).2,
      hw.capture_first b, hcap]

/-- The handover of capture block `b` is empty exactly when the capture device has overwritten the
block. -/
theorem handed_isEmpty_iff {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (b : ℕ) :
    ((w.source.brings b).map fun j => (j, w.target j)).isEmpty = true ↔ w.source.kept b = false := by
  have hbs := m.devBlockSize_pos none
  have hne : w.source.block b ≠ [] := by
    unfold CaptureDevice.block
    rw [hw.capture_first b, hw.capture_first (b + 1), Nat.add_mul, one_mul,
      Nat.add_sub_cancel_left]
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [List.isEmpty_iff, List.map_eq_nil_iff]
  constructor
  · intro h
    by_contra hk
    rw [Bool.not_eq_false] at hk
    rw [CaptureDevice.brings_of_kept hk] at h
    exact hne h
  · exact CaptureDevice.brings_of_not_kept

end Unisono.Solutions.Adaptive

end
