/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section

namespace Unisono.Spec

/-- Band-limited power-law frequency noise of a clock or audio device: the
IEEE Std 1139-2008 one-sided power spectral density of its fractional frequency
is `white + flicker / f + walk / f²` for `f ∈ [lowFreq, highFreq]` (`0 < lowFreq
≤ highFreq`) and `0` outside that band. -/
structure ClockNoise where
  /-- White frequency noise coefficient `h₀`, in `Hz⁻¹`. The corresponding
  in-band phase diffusion variance rate is `white / 2` (`s² / s`). -/
  white : ℝ
  white_nonneg : 0 ≤ white
  /-- Flicker frequency noise coefficient `h₋₁`, dimensionless. -/
  flicker : ℝ
  flicker_nonneg : 0 ≤ flicker
  /-- Random-walk frequency noise coefficient `h₋₂`, in `Hz`. The
  corresponding in-band fractional-frequency Brownian-motion variance rate is
  `2 π² * walk` (`s⁻¹`). -/
  walk : ℝ
  walk_nonneg : 0 ≤ walk
  /-- Lower cutoff frequency `f_lo > 0` in Hz (cuts off infrared drift). -/
  lowFreq : ℝ
  /-- Upper cutoff frequency `f_hi ≥ f_lo` in Hz (cuts off ultraviolet noise). -/
  highFreq : ℝ
  lowFreq_pos : 0 < lowFreq
  lowFreq_le_highFreq : lowFreq ≤ highFreq

/-- Phase diffusion variance rate (in `s`) corresponding to white frequency
noise `h₀`: `Var(φ(t + τ) - φ(t)) = (h₀ / 2) * τ`. -/
def ClockNoise.whiteVarianceRate (n : ClockNoise) : ℝ :=
  n.white / 2

/-- Fractional-frequency random-walk variance rate (in `s⁻¹`) corresponding to
IEEE 1139 coefficient `h₋₂`: `Var(y(t + τ) - y(t)) = 2 π² h₋₂ τ`, matching
Allan variance `σ_y²(τ) = (2 π² / 3) h₋₂ τ`. -/
def ClockNoise.walkVarianceRate (n : ClockNoise) : ℝ :=
  2 * Real.pi ^ 2 * n.walk

end Unisono.Spec
