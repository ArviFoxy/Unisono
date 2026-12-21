-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Models.UnifiedWorldKernel

/-!
# Sampling the two episode streams of a switched Cox queue

The proposal rate is constant until the next switch. At each proposed
time, evaluate the instantaneous load on the same path as the packets.
One uniform mark chooses the first duration law, the second, or neither.
-/
@[expose] public section

namespace Unisono.Spec.Processes.Cox
open Unisono.Spec.UnifiedWorldKernel

structure Regime (K : Type) where
  cap : K
  weight : K
  first : K
  second : K

variable {K : Type} [WorldScalar K]

/-- The stall and bias queues have equal means and equal component
rates. Their load is constant within a regime, so every proposal counts. -/
def single (load duration : K) : Regime K :=
  ⟨load, sDiv s1 (sAdd s1 s1), duration, duration⟩

def Regime.mean (p : Regime K) : K :=
  sAdd (sMul p.weight p.first) (sMul (sSub s1 p.weight) p.second)

def Regime.rate (p : Regime K) : K := sDiv p.cap p.mean

inductive Component where
  | first
  | second
  deriving DecidableEq

/-- The accepted portion of the unit interval has length load/cap.
Its two parts have relative lengths weight and 1 − weight. -/
def Regime.select (p : Regime K) (load u : K) : Option Component :=
  let keep := sDiv load p.cap
  if AlgScalar.lt u keep then
    some (if AlgScalar.lt u (sMul p.weight keep) then .first else .second)
  else none

end Unisono.Spec.Processes.Cox
