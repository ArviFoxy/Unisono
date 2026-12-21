-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorldKernel

/-!
# Sampling a stationary Ornstein–Uhlenbeck path

Time arguments are durations divided by the sampled correlation time.
Using tanh avoids subtracting two nearly equal numbers for slow processes.
-/
@[expose] public section

namespace Unisono.Spec.Processes.OU
open Unisono.Spec.UnifiedWorldKernel

structure Coefficients (K : Type) where
  weight : K
  noise : K

variable {K : Type} [WorldScalar K]

/-- Advance from the last value by a full step. At correlation
a = exp(-step), the innovation variance is (1+a²)tanh(step) = 1-a². -/
def transition (step : K) : Coefficients K :=
  let a := sExp (sNeg step)
  ⟨a, AlgScalar.sqrt (sMul (sAdd s1 (sMul a a)) (sTanh step))⟩

/-- Insert one value given both neighbors, each half a step away.
The weight multiplies the sum of the two endpoints. -/
def midpoint (halfStep : K) : Coefficients K :=
  let a := sExp (sNeg halfStep)
  ⟨sDiv a (sAdd s1 (sMul a a)), AlgScalar.sqrt (sTanh halfStep)⟩

def Coefficients.draw (c : Coefficients K) (input z : K) : K :=
  sAdd (sMul c.weight input) (sMul c.noise z)

end Unisono.Spec.Processes.OU
