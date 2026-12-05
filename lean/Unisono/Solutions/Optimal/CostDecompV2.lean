/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Restarts
public import Unisono.Spec.CodedTransport
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Order.Filter.ENNReal

/-!
# From finite horizons to the cost, and the cost of a frame term by term

Tools that turn bounds on what a playback accrues over finite horizons into bounds
on the approved objectives, for any solution and any weights `c`.

* **What a coded speaker plays has arrived** (`coded_plays_implies_causal_arrival`).
  If a speaker of a coded solution (`Unisono.Spec.CodedTransport`) plays a
  position, every frame that the resampler needs for it reached the speaker's host
  through a chain of messages that the network delivers, before the output sample
  left the device. So no code lets a speaker play a frame before the network can
  bring it (`coded_plays_out_gt`, `coded_latency_ge_of_links`).
* **The long-run average over whole seconds** (`longRun_eq_limsup_nat`): for a
  cost that only grows with the horizon, the limit superior over all horizons is
  that over whole numbers of seconds.
* **Which way finite horizons bound the expected cost.** The expected cost
  `∫ limsup_N A_N / N` is at least the limit superior of the expected averages
  when the averages are dominated (`limsup_expectedAverage_le`, from reverse
  Fatou). It is not at most that limit superior in general: averages that are
  large at horizons that differ from one outcome to another have small
  expectations at every horizon, while every outcome has a large cost. An upper
  bound needs rates that hold outcome by outcome (`cost_le_of_accrued_le`,
  `lintegral_cost_le_of_ae_rate`).
* **The Poisson-restart cost needs only expectations over finite horizons**
  (`lintegral_renewalCost_le_of_marginal_rate`,
  `restartExpectedCost_le_of_marginal_rate`): it is an expectation over an
  `Exp(lam)` horizon, so if the expected accrued cost up to every horizon `t` is
  at most `C_inf t + C_trans`, the restart cost is at most `C_inf + lam C_trans`.
* **The cost of a frame against levels** (`frameCost_le`,
  `frameCost_accrued_le`): if every speaker `r` plays every frame `n` it plays with
  a latency within `η r n` of a level `L r`, the synchronization, latency and
  tracking costs of the frame, weighted, are at most the cost `coupledObj` of the
  levels (`Unisono.Solutions.Optimal.PolynomialBufferOpt`) plus an explicit term
  linear and quadratic in `η` (`framePerturb`).
* **Shifts without bias** (`expected_frameCost_unbiased_split`): for levels
  `L + δ` with shifts `δ` of mean zero, the expected cost `coupledObj` is the
  expected cost of the shifts (`shiftCost`) plus that of `L`, exactly.
* **Output samples**: a gap of `g` non-source outputs resumed within `1 + δ`
  frames per sample costs at most `(g + 1)(1 + δ)` missed samples
  (`gap_missed_le`); the roughness at a sample is at most the square of the change
  of speed over the least time between output samples
  (`roughnessCost_le_of_speed_change`).
* **The expected cost, term by term** (`expectedCost_le_master`,
  `restartExpectedCost_le_master`): the expected cost of the shifts, plus
  `coupledObj` of `L`, plus the rates of what the deviations and the output
  samples accrue.

What this file does not show: it bounds no particular solution. The deviations
`η`, the rates of what the output samples accrue and the measurability of what is
integrated are hypotheses, to be shown for a solution in a named model of the
specification. It gives no bound of what a playback in the streaming model accrues
per second that holds whatever the playback, and it does not relate the changes
of speed to the regulator of `Unisono.Solutions.Optimal.LqrPlayout`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.CodedTransport MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ} {Msg : Type}

/-! ## What a coded speaker plays has arrived through the network -/

section CodedPlays

/-- What `playable` lets an output sample play is the position the solution
chose, it is not negative, and every frame that the resampler needs for it is
held. -/
theorem eq_some_of_playable {lookahead : ℕ+} {held : Finset ℕ} {y : Option ℝ} {x : ℝ}
    (h : playable lookahead held y = some x) :
    y = some x ∧ 0 ≤ x ∧ ∀ n : ℕ, |(n : ℝ) - x| < (lookahead : ℕ) → n ∈ held := by
  cases y with
  | none => simp [playable] at h
  | some y =>
    simp only [playable] at h
    split_ifs at h with hc
    cases h
    exact ⟨rfl, hc.1, hc.2⟩

variable [DecidableEq H] (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)

/-- A host that handles an event keeps the devices' next requests. -/
theorem coded_handle_askedNext (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w lookahead h t obs).askedNext = st.askedNext := by
  show ((st.observe w h t obs).sendAll w h t _ _).askedNext = _
  rw [(CodedState.sendAll_fields w h t _ _ _).2.2.2.1]
  rfl

/-- **A step of a coded run changes the next request of speaker `r` only by
handling it.** Either the next request stays, or the step handles the request of
block `b = st.askedNext r`, the next request is that of block `b + 1`, and every
output sample of block `b` that plays a position leaves the device after the
request is handled, with every frame that the resampler needs for it held by the
speaker's host before the step. -/
theorem coded_step_askedNext (st : CodedState H R Msg) (r : Fin R) :
    (st.step σ w lookahead).askedNext r = st.askedNext r ∨
      (earliest (st.toState.key w) st.toState.due = some (.asked r (st.askedNext r)) ∧
        (st.step σ w lookahead).askedNext r = st.askedNext r + 1 ∧
        ∀ k ∈ (w.speaker r).block (st.askedNext r), ∀ x : ℝ,
          (st.step σ w lookahead).plays r k = some x →
            (w.speaker r).asked (st.askedNext r) < (w.speaker r).out k ∧
              ∀ n : ℕ, |(n : ℝ) - x| < (lookahead : ℕ) → n ∈ st.held (w.host r)) := by
  rcases he : earliest (st.toState.key w) st.toState.due with _ | (b | ⟨r', b⟩ | p | p)
  · left
    simp only [CodedState.step, he]
  · left
    simp only [CodedState.step, he]
    exact congrFun (coded_handle_askedNext σ w lookahead st _ _ _) r
  · have hb : b = st.askedNext r' := by
      rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with h | ⟨r'', h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, h⟩
      · cases h
      · cases h
        rfl
      · cases h
      · cases h
    subst hb
    by_cases hr : r' = r
    · subst hr
      right
      refine ⟨rfl, by simp [CodedState.step, he], fun k hk x hx => ?_⟩
      simp only [CodedState.step, he, CodedState.handle, Observation.frames,
        Finset.union_empty, true_and, hk, ↓reduceIte] at hx
      split_ifs at hx with hlt
      exact ⟨hlt, (eq_some_of_playable hx).2.2⟩
    · left
      simp [CodedState.step, he, Function.update_of_ne (Ne.symm hr)]
  · left
    simp only [CodedState.step, he]
    split
    · exact congrFun (coded_handle_askedNext σ w lookahead _ _ _ _) r
    · rfl
  · left
    simp only [CodedState.step, he]
    split
    · exact congrFun (coded_handle_askedNext σ w lookahead _ _ _ _) r
    · rfl

/-- **No code lets a speaker play what has not arrived.** If speaker `r` of a coded
solution plays the position `x` at output sample `k`, then every frame `n` that the
resampler needs for `x` (`|n - x| < lookahead`) is a frame of some block `b` of the
capture device, and a chain of deliveries leads from the sender's host, at the
handover of `b`, to the speaker's host, ending before the output sample leaves the
device. -/
theorem coded_plays_implies_causal_arrival {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : σ.plays w lookahead r k = some x) {n : ℕ} (hn : |(n : ℝ) - x| < (lookahead : ℕ)) :
    ∃ b, n ∈ w.source.block b ∧ ∃ a < (w.speaker r).out k,
      Chain w w.sender (w.source.handed b) (w.host r) a := by
  classical
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  -- The step at which the request of the block of `k` is handled.
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this
    simp [CodedSolution.states, CodedState.start, State.start, (w.speaker r).first_zero] at this
  have hafter : k < (w.speaker r).first ((σ.states w lookahead (m + 1)).askedNext r) :=
    hm ▸ Nat.find_spec hex
  have hbefore : ¬ k < (w.speaker r).first ((σ.states w lookahead m).askedNext r) :=
    Nat.find_min hex (by omega)
  rw [hm] at hx
  set st := σ.states w lookahead m with hst
  rcases coded_step_askedNext σ w lookahead st r with heq | ⟨he, hsucc, hplays⟩
  · exact absurd (heq ▸ hafter) hbefore
  · rw [show σ.states w lookahead (m + 1) = st.step σ w lookahead from rfl, hsucc] at hafter
    have hk : k ∈ (w.speaker r).block (st.askedNext r) := by
      unfold PlaybackDevice.block
      rw [List.mem_range'_1]
      have := (w.speaker r).first_strictMono (Nat.lt_succ_self (st.askedNext r))
      omega
    obtain ⟨hlt, hheld⟩ := hplays k hk x hx
    obtain ⟨b, hb, j, hj, hc⟩ := coded_held_implies_causal_arrival σ w lookahead (hheld n hn)
    refine ⟨b, hb, σ.eventTime w lookahead j, ?_, hc⟩
    have htm : σ.eventTime w lookahead m = (w.speaker r).asked (st.askedNext r) := by
      simp only [CodedSolution.eventTime, ← hst, he, State.key]
    exact lt_of_le_of_lt ((σ.eventTime_mono w lookahead hj.le).trans htm.le) hlt

/-- **No code plays a frame before the network can bring it.** If speaker `r` of a
coded solution plays, at output sample `k`, a position for which the resampler
needs frame `n` of block `b`, and every chain of deliveries from the sender's host,
started at the handover of `b`, reaches the speaker's host at `tMin` or later, then
the output sample leaves the device after `tMin`. -/
theorem coded_plays_out_gt {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : σ.plays w lookahead r k = some x) {b n : ℕ} (hnb : n ∈ w.source.block b)
    (hn : |(n : ℝ) - x| < (lookahead : ℕ)) {tMin : Time}
    (hslow : ∀ a, Chain w w.sender (w.source.handed b) (w.host r) a → tMin ≤ a) :
    tMin < (w.speaker r).out k := by
  obtain ⟨b', hb', a, ha, hc⟩ := coded_plays_implies_causal_arrival σ w lookahead hx hn
  rw [block_eq_of_mem hb' hnb] at hc
  exact lt_of_le_of_lt (hslow a hc) ha

/-- **No code beats a quiet speaker host.** If the network has the host of speaker
`r`, other than the sender's host, handle every message sent to it at or after the
handover of block `b` only at `tMin` or later, then no coded solution plays at `r`,
at an output sample that leaves the device at `tMin` or earlier, a position that
needs a frame of `b`. -/
theorem coded_latency_ge_of_links {r : Fin R} (hh : w.host r ≠ w.sender) {b n : ℕ}
    (hnb : n ∈ w.source.block b) {tMin : Time}
    (hlinks : ∀ k s q a, w.network.deliver k (w.host r) s q = some a →
      w.source.handed b ≤ s → tMin ≤ a)
    {k : ℕ} {x : ℝ} (hx : σ.plays w lookahead r k = some x)
    (hn : |(n : ℝ) - x| < (lookahead : ℕ)) : tMin < (w.speaker r).out k :=
  coded_plays_out_gt σ w lookahead hx hnb hn fun _ hc => Chain.ge_of_links hh hlinks hc

end CodedPlays

/-! ## From finite horizons to the long-run average -/

section LongRun

/-- **The long-run average over whole seconds.** For a cost that only grows with
the horizon, the limit superior of its averages over all horizons is that over
whole numbers of seconds: between `M` and `M + 1` seconds the average moves by at
most the factor `1 + 1 / M`, which tends to one. -/
theorem longRun_eq_limsup_nat {A : Time → ℝ≥0∞} (hA : Monotone A) :
    longRun A = limsup (fun N : ℕ => A ((N + 1 : ℕ) : ℝ) / ENNReal.ofReal ((N + 1 : ℕ) : ℝ))
      atTop := by
  set h : ℕ → ℝ≥0∞ := fun N => A ((N + 1 : ℕ) : ℝ) / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) with hh
  unfold longRun
  refine le_antisymm ?_ ?_
  · -- From `n` seconds on, the average is within the factor `1 + 1 / n` of one over
    -- whole seconds.
    have key : ∀ n : ℕ, 1 ≤ n → limsup (fun T : Time => A T / ENNReal.ofReal T) atTop
        ≤ (1 + (n : ℝ≥0∞)⁻¹) * limsup h atTop := by
      intro n hn
      have hK : 1 + (n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (by exact_mod_cast
          (by omega : n ≠ 0))⟩
      have hev : ∀ᶠ T : Time in atTop,
          A T / ENNReal.ofReal T ≤ h ⌊T⌋₊ * (1 + (n : ℝ≥0∞)⁻¹) := by
        filter_upwards [eventually_ge_atTop (n : ℝ)] with T hT
        set M := ⌊T⌋₊ with hM
        have hnM : n ≤ M := Nat.le_floor hT
        have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg n) hT
        have h1 : A T ≤ A ((M + 1 : ℕ) : ℝ) :=
          hA (by push_cast; exact (Nat.lt_floor_add_one T).le)
        have h2 : (M : ℝ≥0∞) ≤ ENNReal.ofReal T := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.floor_le hT0)
        have hsplit : (M : ℝ≥0∞)⁻¹ = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ * (1 + (M : ℝ≥0∞)⁻¹) := by
          have : (1 : ℝ≥0∞) + (M : ℝ≥0∞)⁻¹ = ((M + 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, ENNReal.mul_inv_cancel hM0
              (ENNReal.natCast_ne_top M), one_mul, add_comm]
          rw [this, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
        calc A T / ENNReal.ofReal T ≤ A ((M + 1 : ℕ) : ℝ) / (M : ℝ≥0∞) :=
              ENNReal.div_le_div h1 h2
          _ = h M * (1 + (M : ℝ≥0∞)⁻¹) := by
              rw [hh]
              dsimp only
              rw [ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← hsplit]
          _ ≤ h M * (1 + (n : ℝ≥0∞)⁻¹) := by
              gcongr
      calc limsup (fun T : Time => A T / ENNReal.ofReal T) atTop
          ≤ limsup (fun T : Time => h ⌊T⌋₊ * (1 + (n : ℝ≥0∞)⁻¹)) atTop := limsup_le_limsup hev
        _ = (1 + (n : ℝ≥0∞)⁻¹) * limsup (fun T : Time => h ⌊T⌋₊) atTop :=
            ENNReal.limsup_mul_const_of_ne_top hK
        _ ≤ (1 + (n : ℝ≥0∞)⁻¹) * limsup h atTop := by
            gcongr
            exact (tendsto_nat_floor_atTop (α := ℝ)).limsup_comp_le_limsup (u := h)
    have hlim : Tendsto (fun n : ℕ => (1 + (n : ℝ≥0∞)⁻¹) * limsup h atTop) atTop
        (𝓝 (limsup h atTop)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) + (n : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, key⟩)
  · have hv : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact hv.limsup_comp_le_limsup (u := fun T : Time => A T / ENNReal.ofReal T)

/-- The cost of a playback is the limit superior of its accrued cost averaged over
whole numbers of seconds. -/
theorem cost_eq_limsup_nat (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) :
    w.cost plays c = limsup (fun N : ℕ => w.accruedCost plays c ((N + 1 : ℕ) : ℝ)
      / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) atTop := by
  rw [World.cost_eq_longRun_accruedCost, longRun_eq_limsup_nat (w.accruedCost_monotone plays c)]

/-- **Expected averages over finite horizons bound the expected cost from below
(reverse Fatou).** If the averages of the accrued cost over whole seconds are
dominated by a function of finite expectation, the limit superior of their
expectations is at most the expected cost. The other inequality fails in general:
averages that are large at horizons that differ from one outcome to another have
small expectations at every horizon while every outcome has a large cost; an
upper bound on the expected cost needs bounds that hold outcome by outcome
(`lintegral_cost_le_of_ae_rate`). -/
theorem limsup_expectedAverage_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (c : Weights) (M : Ω → ℝ≥0∞)
    (hM : ∫⁻ ω, M ω ∂P ≠ ⊤)
    (hmeas : ∀ N : ℕ, Measurable fun ω => (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ))
    (hdom : ∀ N : ℕ, ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ)
      / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) ≤ M ω) :
    limsup (fun N : ℕ => (∫⁻ ω, (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ) ∂P)
      / ENNReal.ofReal ((N + 1 : ℕ) : ℝ)) atTop ≤ ∫⁻ ω, (world ω).cost (plays ω) c ∂P := by
  have hmeas' : ∀ N : ℕ, Measurable fun ω => (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ)
      / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := fun N => by
    simpa only [div_eq_mul_inv] using (hmeas N).mul_const _
  have hdiv : ∀ N : ℕ, (∫⁻ ω, (world ω).accruedCost (plays ω) c ((N + 1 : ℕ) : ℝ) ∂P)
      / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) = ∫⁻ ω, (world ω).accruedCost (plays ω) c
        ((N + 1 : ℕ) : ℝ) / ENNReal.ofReal ((N + 1 : ℕ) : ℝ) ∂P := fun N => by
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hmeas N)]
  simp only [hdiv]
  refine (limsup_lintegral_le M hmeas' hdom hM).trans (le_of_eq ?_)
  congr 1
  funext ω
  rw [cost_eq_limsup_nat]

/-- **A rate bounds the cost.** If from some horizon `T₀` on the accrued cost is at
most `K T + B`, the cost is at most `K`. -/
theorem cost_le_of_accrued_le (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    {K B T₀ : ℝ} (h : ∀ T ≥ T₀, w.accruedCost plays c T ≤ ENNReal.ofReal (K * T + B)) :
    w.cost plays c ≤ ENNReal.ofReal K := by
  rw [World.cost_eq_longRun_accruedCost]
  unfold longRun
  have hlim : Tendsto (fun T : Time => ENNReal.ofReal (K + B / T)) atTop
      (𝓝 (ENNReal.ofReal K)) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun T : Time => B / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := K)).add h1
  calc limsup (fun T => w.accruedCost plays c T / ENNReal.ofReal T) atTop
      ≤ limsup (fun T : Time => ENNReal.ofReal (K + B / T)) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop 0] with T hT hT0
        calc w.accruedCost plays c T / ENNReal.ofReal T
            ≤ ENNReal.ofReal (K * T + B) / ENNReal.ofReal T := ENNReal.div_le_div_right (h T hT) _
          _ = ENNReal.ofReal ((K * T + B) / T) := (ENNReal.ofReal_div_of_pos hT0).symm
          _ = ENNReal.ofReal (K + B / T) := by
              congr 1
              field_simp
    _ = ENNReal.ofReal K := hlim.limsup_eq

/-- **Rates outcome by outcome bound the expected cost.** If in almost every
outcome `ω` the accrued cost grows at most at the rate `K ω`, the expected cost is
at most the expectation of `K`. -/
theorem lintegral_cost_le_of_ae_rate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (c : Weights) (K : Ω → ℝ)
    (h : ∀ᵐ ω ∂P, ∃ T₀ B : ℝ, ∀ T ≥ T₀,
      (world ω).accruedCost (plays ω) c T ≤ ENNReal.ofReal (K ω * T + B)) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P ≤ ∫⁻ ω, ENNReal.ofReal (K ω) ∂P := by
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ω ⟨T₀, B, hω⟩
  exact cost_le_of_accrued_le _ _ _ hω

end LongRun

/-! ## The Poisson-restart cost from expectations over finite horizons -/

section Restart

/-- **The renewal cost needs only expected accrued costs.** Let `F ω` be an accrued
cost that grows with the horizon, in each outcome `ω`. If for every horizon
`t > 0` its expectation is at most `C_inf t + C_trans`, then for every restart
rate `lam > 0` the expected renewal cost is at most `C_inf + lam C_trans`. The
renewal cost is an expectation over an `Exp(lam)` horizon, so the two expectations
exchange (Tonelli), on a grid of horizons that the accrued cost only rounds up. -/
theorem lintegral_renewalCost_le_of_marginal_rate {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {F : Ω → Time → ℝ≥0∞} {lam C_inf C_trans : ℝ} (hlam : 0 < lam)
    (hC : 0 ≤ C_inf) (hC' : 0 ≤ C_trans) (hmono : ∀ ω, Monotone (F ω))
    (hmeas : ∀ t, Measurable fun ω => F ω t)
    (hrate : ∀ t > 0, ∫⁻ ω, F ω t ∂P ≤ ENNReal.ofReal (C_inf * t + C_trans)) :
    ∫⁻ ω, renewalCost lam (F ω) ∂P ≤ ENNReal.ofReal (C_inf + lam * C_trans) := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  -- On a grid of step `g`, round each horizon up to the grid.
  have hgrid : ∀ g : ℝ, 0 < g → ∫⁻ ω, renewalCost lam (F ω) ∂P
      ≤ ENNReal.ofReal (C_inf + lam * C_trans + lam * C_inf * g) := by
    intro g hg
    have hφ_ge : ∀ t : Time, t ≤ g * ⌈t / g⌉ := fun t => by
      have := Int.le_ceil (t / g)
      rw [div_le_iff₀ hg] at this
      linarith
    have hφ_le : ∀ t : Time, g * ⌈t / g⌉ ≤ t + g := fun t => by
      have h2 : g * (⌈t / g⌉ : ℝ) < g * (t / g + 1) :=
        mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (t / g)) hg
      rw [mul_add, mul_div_cancel₀ t hg.ne', mul_one] at h2
      exact h2.le
    have hjoint : Measurable (Function.uncurry fun (ω : Ω) (t : Time) =>
        ENNReal.ofReal (lam * Real.exp (-lam * t)) * F ω (g * ⌈t / g⌉)) := by
      have hG : Measurable fun p : Ω × ℤ => F p.1 (g * p.2) :=
        measurable_from_prod_countable_left fun z => hmeas (g * z)
      have hceil : Measurable fun p : Ω × Time => ((p.1, ⌈p.2 / g⌉) : Ω × ℤ) :=
        measurable_fst.prodMk (Int.measurable_ceil.comp (measurable_snd.div_const g))
      exact ((measurable_expDensity lam).comp measurable_snd).mul (hG.comp hceil)
    have hrhs : Measurable fun t : ℝ =>
        ENNReal.ofReal C_inf * ENNReal.ofReal t + ENNReal.ofReal (C_inf * g + C_trans) := by
      fun_prop
    calc ∫⁻ ω, renewalCost lam (F ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal lam * (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * F ω t) ∂P := rfl
      _ ≤ ∫⁻ ω, ENNReal.ofReal lam * (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * F ω (g * ⌈t / g⌉)) ∂P := by
          refine lintegral_mono fun ω => mul_le_mul_right (lintegral_mono fun t => ?_) _
          exact mul_le_mul_right (hmono ω (hφ_ge t)) _
      _ = ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ ω,
            ENNReal.ofReal (lam * Real.exp (-lam * t)) * F ω (g * ⌈t / g⌉) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hjoint.aemeasurable]
      _ = ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-lam * t))
            * (∫⁻ ω, F ω (g * ⌈t / g⌉) ∂P) := by
          congr 1
          exact lintegral_congr fun t => lintegral_const_mul _ (hmeas _)
      _ ≤ ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-lam * t))
            * (ENNReal.ofReal C_inf * ENNReal.ofReal t + ENNReal.ofReal (C_inf * g + C_trans)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) _
          refine mul_le_mul_right ((hrate _ (lt_of_lt_of_le ht (hφ_ge t))).trans ?_) _
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg hC (Set.mem_Ioi.mp ht).le)
            (add_nonneg (mul_nonneg hC hg.le) hC')]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [hφ_le t]
      _ = ENNReal.ofReal lam * (ENNReal.ofReal C_inf * ENNReal.ofReal (1 / lam)
            + ENNReal.ofReal (C_inf * g + C_trans)) := by
          rw [← lintegral_expSessionMeasure hrhs, lintegral_add_right _ measurable_const,
            lintegral_const_mul _ ENNReal.measurable_ofReal, lintegral_id_expSessionMeasure hlam,
            lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (C_inf + lam * C_trans + lam * C_inf * g) := by
          rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc,
            ← ENNReal.ofReal_mul hlam.le, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one, mul_one,
            ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_add hC
              (mul_nonneg hlam.le (add_nonneg (mul_nonneg hC hg.le) hC'))]
          congr 1
          ring
  -- Let the step of the grid tend to zero.
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C_inf + lam * C_trans
      + lam * C_inf * (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal (C_inf + lam * C_trans))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      (lam * C_inf))
  exact ge_of_tendsto' hlim fun n => hgrid _ (by positivity)

variable [DecidableEq H]

/-- **The Poisson-restart cost of a solution needs only its expected accrued
costs.** If for every horizon `t > 0` the expected accrued cost of `σ` is at most
`C_inf t + C_trans`, then for every restart rate `lam > 0` its Poisson-restart
expected cost is at most `C_inf + lam C_trans`. -/
theorem restartExpectedCost_le_of_marginal_rate {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {world : Ω → World H R} {σ : Solution H R Msg}
    {lookahead : ℕ+} {c : Weights} {lam C_inf C_trans : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C_inf)
    (hC' : 0 ≤ C_trans) (hmeas : ∀ t, Measurable fun ω => σ.accruedCost (world ω) lookahead c t)
    (hrate : ∀ t > 0,
      ∫⁻ ω, σ.accruedCost (world ω) lookahead c t ∂P ≤ ENNReal.ofReal (C_inf * t + C_trans)) :
    restartExpectedCost lam hlam P world σ lookahead c ≤ ENNReal.ofReal (C_inf + lam * C_trans) :=
  lintegral_renewalCost_le_of_marginal_rate (F := fun ω => σ.accruedCost (world ω) lookahead c)
    hlam hC hC' (fun ω => σ.accruedCost_monotone (world ω) lookahead c) hmeas hrate

end Restart

/-! ## The cost of a frame, term by term -/

section FrameCost

/-- Every speaker plays every frame that it plays with a latency within `η r n` of
its level `L r`. -/
def LatencyWithin (w : World H R) (plays : Fin R → ℕ → Option ℝ) (L : Fin R → ℝ)
    (η : Fin R → ℕ → ℝ) : Prop :=
  ∀ r n l, w.latency plays r n = some l → |l - L r| ≤ η r n

/-- A square under a perturbation of size at most `e`. -/
theorem sq_add_le_of_abs_le {a d e : ℝ} (hd : |d| ≤ e) :
    (a + d) ^ 2 ≤ a ^ 2 + (2 * |a| * e + e ^ 2) := by
  have h1 : a * d ≤ |a| * e :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg a))
  have h2 : d ^ 2 ≤ e ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg d) hd 2
  nlinarith

/-- What the deviations `η` of the latencies from the levels `L` can add to the
synchronization cost of frame `n`: over the pairs of speakers, twice the distance
of their levels times the sum of their deviations, plus the square of that sum,
divided by the square of the number of speakers. -/
def syncPerturb (L : Fin R → ℝ) (η : Fin R → ℕ → ℝ) (n : ℕ) : ℝ :=
  ((R : ℝ) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
    (2 * |L p.1 - L p.2| * (η p.1 n + η p.2 n) + (η p.1 n + η p.2 n) ^ 2)

/-- What the deviations `η` can add to the weighted cost of frame `n`, against the
levels `L` and the target latency `L_tgt`. -/
def framePerturb (c : Weights) (L : Fin R → ℝ) (L_tgt : ℝ) (η : Fin R → ℕ → ℝ) (n : ℕ) : ℝ :=
  c.sync * syncPerturb L η n + (R : ℝ)⁻¹ * ∑ r, (c.latency * η r n
    + c.tracking * (2 * |L r - L_tgt| * η r n + η r n ^ 2))

/-- The capture time of the frames captured before `T`: each adds the time until
the next frame is captured. -/
def frameSpan (w : World H R) (T : Time) : ℝ≥0∞ := w.accruedFrames (fun _ => 1) T

/-- What a sum of costs of frames accrues is the sum of what each accrues. -/
theorem accruedFrames_add (w : World H R) (f g : ℕ → ℝ≥0∞) (T : Time) :
    w.accruedFrames (fun n => f n + g n) T = w.accruedFrames f T + w.accruedFrames g T := by
  unfold World.accruedFrames
  rw [← tsum_add]
  congr 1
  funext n
  split_ifs <;> simp [add_mul]

/-- What a constant multiple of a cost of frames accrues is that multiple of what
the cost accrues. -/
theorem accruedFrames_const_mul (w : World H R) (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (T : Time) :
    w.accruedFrames (fun n => a * f n) T = a * w.accruedFrames f T := by
  unfold World.accruedFrames
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext n
  split_ifs <;> simp [mul_assoc]

/-- A larger cost of frames accrues more. -/
theorem accruedFrames_mono (w : World H R) {f g : ℕ → ℝ≥0∞} (h : ∀ n, f n ≤ g n) (T : Time) :
    w.accruedFrames f T ≤ w.accruedFrames g T := by
  unfold World.accruedFrames
  refine tsum_le_tsum fun n => ?_
  split_ifs
  · gcongr
    exact h n
  · exact le_rfl

variable {w : World H R} {plays : Fin R → ℕ → Option ℝ} {L : Fin R → ℝ} {η : Fin R → ℕ → ℝ}

/-- The latency of a frame that a speaker plays is its play time less its capture
time. -/
theorem latency_eq_of_playTime {r : Fin R} {n : ℕ} {t : Time}
    (h : w.playTime plays r n = some t) : w.latency plays r n = some (t - w.source.capture n) := by
  simp [World.latency, h]

/-- The squared difference of two speakers' play times of a frame, when both play
it, is at most the squared distance of their levels plus what their deviations
add. -/
theorem pairCost_le (hη : LatencyWithin w plays L η) (r r' : Fin R) (n : ℕ) :
    w.pairCost plays r r' n ≤ ENNReal.ofReal ((L r - L r') ^ 2
      + (2 * |L r - L r'| * (η r n + η r' n) + (η r n + η r' n) ^ 2)) := by
  unfold World.pairCost
  rcases ht : w.playTime plays r n with _ | t
  · exact zero_le
  rcases ht' : w.playTime plays r' n with _ | t'
  · exact zero_le
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hη r n _ (latency_eq_of_playTime ht)
  have h2 := hη r' n _ (latency_eq_of_playTime ht')
  have hd : |(t - w.source.capture n - L r) - (t' - w.source.capture n - L r')|
      ≤ η r n + η r' n := (abs_sub _ _).trans (add_le_add h1 h2)
  have heq : t - t' = (L r - L r')
      + ((t - w.source.capture n - L r) - (t' - w.source.capture n - L r')) := by ring
  rw [heq]
  exact sq_add_le_of_abs_le hd

/-- **Synchronization of a frame.** It is at most the variance of the levels,
which is the synchronization cost when every speaker plays at its level
(`varFin_eq_pairs`), plus `syncPerturb`. -/
theorem syncCost_le (hR : 0 < R) (hη : LatencyWithin w plays L η) (hη0 : ∀ r n, 0 ≤ η r n)
    (n : ℕ) : w.syncCost plays n ≤ ENNReal.ofReal (varFin L + syncPerturb L η n) := by
  have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  have hinv : ((R : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hR', ENNReal.ofReal_pow (Nat.cast_nonneg R),
      ENNReal.ofReal_natCast]
  unfold World.syncCost
  rw [hinv, varFin_eq_pairs, syncPerturb, ← mul_add, ← Finset.sum_add_distrib,
    ENNReal.ofReal_mul (inv_nonneg.mpr hR'.le), ENNReal.ofReal_sum_of_nonneg fun p _ =>
      add_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
        (add_nonneg (hη0 _ _) (hη0 _ _))) (sq_nonneg _))]
  gcongr with p hp
  exact pairCost_le hη p.1 p.2 n

/-- **Latency of a frame.** It is at most the mean over the speakers of their levels
plus their deviations. -/
theorem latencyCost_le (hR : 0 < R) (hη : LatencyWithin w plays L η) (hL : ∀ r, 0 ≤ L r)
    (hη0 : ∀ r n, 0 ≤ η r n) (n : ℕ) :
    w.latencyCost plays n ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, (L r + η r n)) := by
  have hinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hR), ENNReal.ofReal_natCast]
  unfold World.latencyCost
  rw [hinv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun r _ => add_nonneg (hL r) (hη0 r n)]
  gcongr with r
  unfold World.latencyAt
  rcases hl : w.latency plays r n with _ | l
  · exact zero_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have := hη r n l hl
    linarith [le_abs_self (l - L r)]

/-- **Tracking of a frame.** It is at most the mean over the speakers of the squared
distance of their levels from the target latency plus what their deviations
add. -/
theorem trackingCost_le (hR : 0 < R) (hη : LatencyWithin w plays L η) (hη0 : ∀ r n, 0 ≤ η r n)
    {L_tgt : ℝ} {n : ℕ} (htgt : w.target n = L_tgt) :
    w.trackingCost plays n ≤ ENNReal.ofReal ((R : ℝ)⁻¹
      * ∑ r, ((L r - L_tgt) ^ 2 + (2 * |L r - L_tgt| * η r n + η r n ^ 2))) := by
  have hinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hR), ENNReal.ofReal_natCast]
  unfold World.trackingCost
  rw [hinv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun r _ =>
    add_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
      (hη0 r n)) (sq_nonneg _))]
  gcongr with r
  unfold World.trackingAt
  rcases hl : w.latency plays r n with _ | l
  · exact zero_le
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [htgt, show l - L_tgt = (L r - L_tgt) + (l - L r) by ring]
    exact sq_add_le_of_abs_le (hη r n l hl)

/-- What the deviations can add to the synchronization cost is not negative. -/
theorem syncPerturb_nonneg (L : Fin R → ℝ) (hη0 : ∀ r n, 0 ≤ η r n) (n : ℕ) :
    0 ≤ syncPerturb L η n :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun p _ =>
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
      (add_nonneg (hη0 _ _) (hη0 _ _))) (sq_nonneg _))

/-- What the deviations can add to the cost of a frame is not negative. -/
theorem framePerturb_nonneg (c : Weights) (L : Fin R → ℝ) (L_tgt : ℝ) (hη0 : ∀ r n, 0 ≤ η r n)
    (n : ℕ) : 0 ≤ framePerturb c L L_tgt η n :=
  add_nonneg (mul_nonneg c.sync.2 (syncPerturb_nonneg L hη0 n))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ =>
      add_nonneg (mul_nonneg c.latency.2 (hη0 r n)) (mul_nonneg c.tracking.2
        (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (hη0 r n))
          (sq_nonneg _)))))

/-- The cost `coupledObj` of levels that are not negative, with no cost of missed
samples, is not negative. -/
theorem coupledObj_zero_nonneg (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ) (hL : ∀ r, 0 ≤ L r) :
    0 ≤ coupledObj R c L_tgt (fun _ _ => 0) L :=
  add_nonneg (mul_nonneg c.sync.2 (varFin_nonneg L))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ => by
      simp only [levelPenalty, add_zero]
      exact add_nonneg (mul_nonneg c.latency.2 (hL r)) (mul_nonneg c.tracking.2 (sq_nonneg _))))

/-- **The weighted cost of a frame against the levels.** The synchronization,
latency and tracking costs of frame `n`, weighted by `c`, are at most the cost
`coupledObj` of the levels `L` (`Unisono.Solutions.Optimal.PolynomialBufferOpt`,
with no cost of missed samples) plus `framePerturb`, what the deviations of the
latencies from the levels can add. -/
theorem frameCost_le (hR : 0 < R) (c : Weights) {L_tgt : ℝ} (hη : LatencyWithin w plays L η)
    (hL : ∀ r, 0 ≤ L r) (hη0 : ∀ r n, 0 ≤ η r n) {n : ℕ} (htgt : w.target n = L_tgt) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L)
        + ENNReal.ofReal (framePerturb c L L_tgt η n) := by
  have hcoe : ∀ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := fun a =>
    (ENNReal.ofReal_coe_nnreal).symm
  have hsum : (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r + η r n))
      + (c.tracking : ℝ) * ((R : ℝ)⁻¹
        * ∑ r, ((L r - L_tgt) ^ 2 + (2 * |L r - L_tgt| * η r n + η r n ^ 2)))
      = (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + 0) + (R : ℝ)⁻¹ * ∑ r,
        (c.latency * η r n + c.tracking * (2 * |L r - L_tgt| * η r n + η r n ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [levelPenalty]
    ring
  have hlat := latencyCost_le hR hη hL hη0 n
  have htr := trackingCost_le hR hη hη0 htgt
  have hsy := syncCost_le hR hη hη0 n
  calc (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ (c.sync : ℝ≥0∞) * ENNReal.ofReal (varFin L + syncPerturb L η n)
        + c.latency * ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r, (L r + η r n))
        + c.tracking * ENNReal.ofReal ((R : ℝ)⁻¹
          * ∑ r, ((L r - L_tgt) ^ 2 + (2 * |L r - L_tgt| * η r n + η r n ^ 2))) := by
        gcongr
    _ = ENNReal.ofReal ((c.sync : ℝ) * (varFin L + syncPerturb L η n)
        + ((c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r + η r n))
          + (c.tracking : ℝ) * ((R : ℝ)⁻¹
            * ∑ r, ((L r - L_tgt) ^ 2 + (2 * |L r - L_tgt| * η r n + η r n ^ 2))))) := by
        have h0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg R)
        have hA : 0 ≤ (c.sync : ℝ) * (varFin L + syncPerturb L η n) :=
          mul_nonneg c.sync.coe_nonneg (add_nonneg (varFin_nonneg L) (syncPerturb_nonneg L hη0 n))
        have hB : 0 ≤ (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (L r + η r n)) :=
          mul_nonneg c.latency.coe_nonneg (mul_nonneg h0 (Finset.sum_nonneg fun r _ =>
            add_nonneg (hL r) (hη0 r n)))
        have hC : 0 ≤ (c.tracking : ℝ) * ((R : ℝ)⁻¹
            * ∑ r, ((L r - L_tgt) ^ 2 + (2 * |L r - L_tgt| * η r n + η r n ^ 2))) :=
          mul_nonneg c.tracking.coe_nonneg (mul_nonneg h0 (Finset.sum_nonneg fun r _ =>
            add_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two
              (abs_nonneg _)) (hη0 r n)) (sq_nonneg _))))
        rw [ENNReal.ofReal_add hA (add_nonneg hB hC), ENNReal.ofReal_add hB hC,
          ENNReal.ofReal_mul c.sync.coe_nonneg, ENNReal.ofReal_mul c.latency.coe_nonneg,
          ENNReal.ofReal_mul c.tracking.coe_nonneg, ← hcoe, ← hcoe, ← hcoe, add_assoc]
    _ = ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L + framePerturb c L L_tgt η n) := by
        congr 1
        rw [hsum]
        simp only [coupledObj, framePerturb]
        ring
    _ = ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L)
        + ENNReal.ofReal (framePerturb c L L_tgt η n) :=
        ENNReal.ofReal_add (coupledObj_zero_nonneg c L_tgt L hL)
          (framePerturb_nonneg c L L_tgt hη0 n)

/-- **The accrued synchronization, latency and tracking costs.** Up to every
horizon `T` they are at most the cost `coupledObj` of the levels times the capture
time of the frames captured before `T`, plus what the deviations accrue. -/
theorem frameCost_accrued_le (hR : 0 < R) (c : Weights) {L_tgt : ℝ}
    (hη : LatencyWithin w plays L η) (hL : ∀ r, 0 ≤ L r) (hη0 : ∀ r n, 0 ≤ η r n)
    (htgt : ∀ n, w.target n = L_tgt) (T : Time) :
    (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + c.latency * w.accruedFrames (w.latencyCost plays) T
        + c.tracking * w.accruedFrames (w.trackingCost plays) T
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L) * frameSpan w T
        + w.accruedFrames (fun n => ENNReal.ofReal (framePerturb c L L_tgt η n)) T := by
  rw [← accruedFrames_const_mul, ← accruedFrames_const_mul, ← accruedFrames_const_mul,
    ← accruedFrames_add, ← accruedFrames_add, frameSpan, ← accruedFrames_const_mul,
    ← accruedFrames_add]
  refine accruedFrames_mono w (fun n => ?_) T
  simpa using frameCost_le hR c hη hL hη0 (htgt n)

end FrameCost

/-! ## Levels shifted without bias -/

section Shift

/-- The cost of shifts `δ` of the levels of the speakers: the synchronization
weight times their variance, plus the tracking weight times their mean square. -/
def shiftCost (c : Weights) (δ : Fin R → ℝ) : ℝ :=
  c.sync * varFin δ + (R : ℝ)⁻¹ * ∑ r, c.tracking * δ r ^ 2

/-- The weight of the shift of speaker `r` in the part of the cost of shifted
levels that is linear in the shifts. -/
def shiftSlope (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ) (r : Fin R) : ℝ :=
  (R : ℝ)⁻¹ * (2 * c.sync * (L r - meanFin L) + c.latency + 2 * c.tracking * (L r - L_tgt))

/-- The variance of shifted levels: that of the levels, that of the shifts, and
twice their covariance. -/
theorem varFin_add (hR : 0 < R) (L δ : Fin R → ℝ) :
    varFin (fun r => L r + δ r)
      = varFin L + varFin δ + 2 * ((R : ℝ)⁻¹ * ∑ r, (L r - meanFin L) * δ r) := by
  have hm : meanFin (fun r => L r + δ r) = meanFin L + meanFin δ := by
    simp only [meanFin, Finset.sum_add_distrib, mul_add]
  have h0 := sum_sub_meanFin hR L
  have hsq : ∀ r, (L r + δ r - meanFin (fun r => L r + δ r)) ^ 2 = (L r - meanFin L) ^ 2
      + (δ r - meanFin δ) ^ 2 + 2 * ((L r - meanFin L) * δ r)
      - 2 * meanFin δ * (L r - meanFin L) := fun r => by
    rw [hm]
    ring
  simp only [varFin, hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
  ring

/-- **The cost of shifted levels, exactly.** The cost `coupledObj` of the levels
`L + δ` is the cost of the shifts, plus that of the levels `L`, plus a part
linear in the shifts. -/
theorem coupledObj_shift_eq (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L δ : Fin R → ℝ) :
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ r)
      = shiftCost c δ + coupledObj R c L_tgt (fun _ _ => 0) L
        + ∑ r, shiftSlope c L_tgt L r * δ r := by
  have hS2 : ∑ r, (levelPenalty c L_tgt (L r + δ r) + 0) = ∑ r, (levelPenalty c L_tgt (L r) + 0)
      + ∑ r, (c.tracking : ℝ) * δ r ^ 2
      + ∑ r, (((c.latency : ℝ) + 2 * c.tracking * (L r - L_tgt)) * δ r) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [levelPenalty]; ring
  have hS5 : ∑ r, shiftSlope c L_tgt L r * δ r = (R : ℝ)⁻¹ * (2 * c.sync
      * ∑ r, (L r - meanFin L) * δ r
      + ∑ r, (((c.latency : ℝ) + 2 * c.tracking * (L r - L_tgt)) * δ r)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [shiftSlope]; ring
  simp only [coupledObj, shiftCost]
  rw [varFin_add hR, hS2, hS5]
  ring

/-- **Unbiased shifts cost only their own cost, in expectation.** If the shifts
`δ` of the levels `L` have mean zero, the expected cost `coupledObj` of the
shifted levels is the expected cost of the shifts plus the cost of the levels:
the part linear in the shifts has mean zero. -/
theorem expected_frameCost_unbiased_split {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ)
    (δ : Ω → Fin R → ℝ) (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r) ∂P
      = ∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L := by
  simp_rw [coupledObj_shift_eq hR c L_tgt L]
  rw [integral_add (f := fun ω => shiftCost c (δ ω) + coupledObj R c L_tgt (fun _ _ => 0) L)
      (g := fun ω => ∑ r, shiftSlope c L_tgt L r * δ ω r) (hshift.add (integrable_const _))
      (integrable_finsetSum _ fun r _ => (hint r).const_mul _),
    integral_add (f := fun ω => shiftCost c (δ ω)) hshift (integrable_const _),
    integral_finsetSum _ fun r _ => (hint r).const_mul _]
  simp [integral_const_mul, hmean]

/-- The cost of the shifted levels is integrable when the shifts and their cost
are. -/
theorem integrable_coupledObj_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ)
    {δ : Ω → Fin R → ℝ} (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) :
    Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r)) P := by
  simp_rw [coupledObj_shift_eq hR c L_tgt L]
  exact (hshift.add (integrable_const _)).add
    (integrable_finsetSum _ fun r _ => (hint r).const_mul _)

end Shift

/-! ## Gaps, discontinuities and roughness at an output sample -/

section Samples

/-- The natural number part of an integer is at most any bound of the integer
that is not negative. -/
theorem toNat_cast_le {z : ℤ} {B : ℝ} (hB : 0 ≤ B) (hz : (z : ℝ) ≤ B) : (z.toNat : ℝ) ≤ B := by
  rcases le_or_gt z 0 with h | h
  · rw [Int.toNat_eq_zero.mpr h, Nat.cast_zero]
    exact hB
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    exact hz

/-- **A gap and the resumption after it.** Let output sample `j` play position `x`,
the samples after it up to `k` play nothing of the source, and sample `k` resume at
`y`, with `x ≤ y ≤ x + (k - j)(1 + δ)`: the position advanced by at most `1 + δ`
frames per sample over the gap. Then the missed samples counted from `j + 1` to `k`
are at most `(k - j)(1 + δ)`: at most `1 + δ` for each output sample of the gap and
of its resumption. A gap counts one discontinuity (`discontinuities_gap`). -/
theorem gap_missed_le (plays : ℕ → Option ℝ) {j k : ℕ} {x y δ : ℝ} (hjk : j < k)
    (hj : plays j = some x) (hk : plays k = some y)
    (hnone : ∀ i, j < i → i < k → plays i = none) (hxy : x ≤ y) (hδ : 0 ≤ δ)
    (hy : y - x ≤ ((k - j : ℕ) : ℝ) * (1 + δ)) :
    ∑ i ∈ Finset.Ioc j k, (missedAt plays i : ℝ) ≤ ((k - j : ℕ) : ℝ) * (1 + δ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hjm : j ≤ m := by omega
  rw [Finset.sum_Ioc_succ_top hjm]
  have hgap : ∑ i ∈ Finset.Ioc j m, (missedAt plays i : ℝ) = ((m - j : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [missedAt_none plays (hnone i (Finset.mem_Ioc.mp hi).1
        (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hi).2))]]
    simp
  have hcast : ((m + 1 - j : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + 1 := by
    rw [show m + 1 - j = (m - j) + 1 by omega]
    push_cast
    ring
  rw [hgap, missedAt_after plays hjk hj hk hnone, show m + 1 - 1 - j = m - j by omega]
  have h1 : (((⌊y - x - 1⌋ - ((m - j : ℕ) : ℤ)).toNat : ℕ) : ℝ) ≤ ((m + 1 - j : ℕ) : ℝ) * δ := by
    refine toNat_cast_le (mul_nonneg (Nat.cast_nonneg _) hδ) ?_
    push_cast
    have := Int.floor_le (y - x - 1)
    rw [hcast] at hy ⊢
    nlinarith
  have h2 : ((⌊1 - (y - x)⌋.toNat : ℕ) : ℝ) ≤ 1 := by
    refine toNat_cast_le zero_le_one ?_
    have := Int.floor_le (1 - (y - x))
    linarith
  push_cast
  rw [hcast] at h1 ⊢
  nlinarith

/-- An output sample counts at most one discontinuity. -/
theorem discontinuityAt_le_one (plays : ℕ → Option ℝ) (k : ℕ) : discontinuityAt plays k ≤ 1 := by
  unfold discontinuityAt
  split_ifs <;> omega

/-- **Roughness at one output sample.** If the output samples of speaker `r` leave
at least `dt > 0` apart, and the speed of the step from output sample `k` and that
of the next continuous step differ by at most `D`, the roughness at `k` is at most
`D² / dt`. In continuous playback the next continuous step is the next step, so
`D` bounds the change of speed from one sample to the next; across a break it
bounds the change of speed over the break. -/
theorem roughnessCost_le_of_speed_change (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (r : Fin R) (k : ℕ) {D dt : ℝ} (hdt : 0 < dt)
    (hgap : ∀ i, dt ≤ (w.speaker r).out (i + 1) - (w.speaker r).out i)
    (hD : ∀ j v v', w.speed plays r k = some v → nextContinuous (plays r) k = some j →
      w.speed plays r j = some v' → |v' - v| ≤ D) :
    w.roughnessCost plays r k ≤ ENNReal.ofReal (D ^ 2 / dt) := by
  classical
  unfold World.roughnessCost
  rcases hv : w.speed plays r k with _ | v
  · simp
  rcases hj : nextContinuous (plays r) k with _ | j
  · simp
  rcases hv' : w.speed plays r j with _ | v'
  · simp [hv']
  have hkj : k < j := by
    unfold nextContinuous at hj
    split_ifs at hj with hex
    cases hj
    exact (Nat.find_spec hex).1
  have hmono := (w.speaker r).out_strictMono.monotone
  have h1 : (w.speaker r).out (k + 1) ≤ (w.speaker r).out j := hmono hkj
  have h2 : (w.speaker r).out (k + 2) ≤ (w.speaker r).out (j + 1) := hmono (by omega)
  have h3 := hgap k
  have h4 := hgap (k + 1)
  have hden : dt ≤ ((w.speaker r).out j + (w.speaker r).out (j + 1) - (w.speaker r).out k
      - (w.speaker r).out (k + 1)) / 2 := by linarith
  have hnum : (v' - v) ^ 2 ≤ D ^ 2 := by
    have := hD j v v' hv hj hv'
    nlinarith [abs_nonneg (v' - v), sq_abs (v' - v)]
  simp only [hv']
  refine ENNReal.ofReal_le_ofReal ?_
  exact div_le_div₀ (sq_nonneg D) hnum hdt hden

end Samples

/-! ## The expected cost, term by term -/

section Master

/-- The part of the accrued cost of a playback that is charged to output samples:
roughness, missed samples and discontinuities, weighted. -/
def outputAccrued (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) (T : Time) :
    ℝ≥0∞ :=
  c.roughness * w.accruedOutputs (w.roughnessCost plays) T
    + c.missed * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
    + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T

/-- The accrued cost is that of the frames plus that of the output samples. -/
theorem accruedCost_eq (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights) (T : Time) :
    w.accruedCost plays c T = (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
      + c.latency * w.accruedFrames (w.latencyCost plays) T
      + c.tracking * w.accruedFrames (w.trackingCost plays) T + outputAccrued w plays c T := by
  simp only [World.accruedCost, outputAccrued, add_assoc]

/-- **The expected cost, term by term.** Let the speakers play at the levels
`L + δ ω`, where the shifts `δ` have mean zero, with latencies within `η ω` of
those levels, at the target latency `L_tgt`. If in almost every outcome the
capture time of the frames before `T` exceeds `T` by a bounded amount, what the
deviations accrue grows at most at rate `e`, and what the output samples accrue at
most at rate `o`, then the expected cost is at most the expected cost of the
shifts, plus the cost `coupledObj` of the levels `L`, plus `e + o`. -/
theorem expectedCost_le_master {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L : Fin R → ℝ)
    (δ : Ω → Fin R → ℝ) (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ)
    (η : Ω → Fin R → ℕ → ℝ) {e o : ℝ} (he : 0 ≤ e) (ho : 0 ≤ o)
    (hlat : ∀ ω, LatencyWithin (world ω) (plays ω) (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (htgt : ∀ ω n, (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∃ a : ℝ, ∀ T ≥ 0, frameSpan (world ω) T ≤ ENNReal.ofReal (T + a))
    (hpert : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ T ≥ 0, (world ω).accruedFrames (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) T
        ≤ ENNReal.ofReal (e * T + B))
    (hout : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ T ≥ 0, outputAccrued (world ω) (plays ω) c T
      ≤ ENNReal.ofReal (o * T + B))
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L
        + e + o) := by
  set base : Ω → ℝ := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r)
    with hbase
  have hbase0 : ∀ ω, 0 ≤ base ω := fun ω => coupledObj_zero_nonneg c L_tgt _ (hlev ω)
  -- Outcome by outcome, the cost is at most `base ω + e + o`.
  have hpath : ∀ᵐ ω ∂P, (world ω).cost (plays ω) c ≤ ENNReal.ofReal (base ω + e + o) := by
    filter_upwards [hspan, hpert, hout] with ω ⟨a, ha⟩ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    refine cost_le_of_accrued_le (B := base ω * max a 0 + max B₁ 0 + max B₂ 0) (T₀ := 0) _ _ _
      fun T hT => ?_
    rw [accruedCost_eq]
    have hframe := frameCost_accrued_le hR c (hlat ω) (hlev ω) (hη0 ω) (htgt ω) T
    have hs : frameSpan (world ω) T ≤ ENNReal.ofReal (T + max a 0) :=
      (ha T hT).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left a 0]))
    have hp : (world ω).accruedFrames (fun n =>
        ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) T
          ≤ ENNReal.ofReal (e * T + max B₁ 0) :=
      (hB₁ T hT).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₁ 0]))
    have ho' : outputAccrued (world ω) (plays ω) c T ≤ ENNReal.ofReal (o * T + max B₂ 0) :=
      (hB₂ T hT).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₂ 0]))
    have hTa : 0 ≤ T + max a 0 := add_nonneg hT (le_max_right a 0)
    calc _ ≤ ENNReal.ofReal (base ω) * frameSpan (world ω) T
          + (world ω).accruedFrames (fun n =>
            ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) T
          + outputAccrued (world ω) (plays ω) c T := add_le_add hframe le_rfl
      _ ≤ ENNReal.ofReal (base ω) * ENNReal.ofReal (T + max a 0)
          + ENNReal.ofReal (e * T + max B₁ 0) + ENNReal.ofReal (o * T + max B₂ 0) := by
          gcongr
      _ = ENNReal.ofReal ((base ω + e + o) * T + (base ω * max a 0 + max B₁ 0 + max B₂ 0)) := by
          rw [← ENNReal.ofReal_mul (hbase0 ω),
            ← ENNReal.ofReal_add (mul_nonneg (hbase0 ω) hTa)
              (add_nonneg (mul_nonneg he hT) (le_max_right B₁ 0)),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hbase0 ω) hTa)
              (add_nonneg (mul_nonneg he hT) (le_max_right B₁ 0)))
              (add_nonneg (mul_nonneg ho hT) (le_max_right B₂ 0))]
          congr 1
          ring
  have hbint : Integrable base P := integrable_coupledObj_shift hR c L_tgt L hint hshift
  calc ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (base ω + e + o) ∂P := lintegral_mono_ae hpath
    _ = ENNReal.ofReal (∫ ω, (base ω + e + o) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hbint.add (integrable_const e)).add
          (integrable_const o)) (Filter.Eventually.of_forall fun ω =>
            add_nonneg (add_nonneg (hbase0 ω) he) ho)).symm
    _ = ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L
        + e + o) := by
        rw [integral_add (f := fun ω => base ω + e) (g := fun _ => o)
            (hbint.add (integrable_const e)) (integrable_const o),
          integral_add (f := base) (g := fun _ => e) hbint (integrable_const e), hbase,
          expected_frameCost_unbiased_split P hR c L_tgt L δ hint hshift hmean]
        simp

/-- **The Poisson-restart cost, term by term, from expectations over finite
horizons.** With the levels, shifts and deviations of `expectedCost_le_master`,
suppose the capture time of the frames before `T` exceeds `T` by at most `a` in
every outcome, and the expectations of what the deviations and the output samples
accrue up to `t` are at most `e t + e'` and `o t + o'`. Then for every restart rate
`lam > 0` the Poisson-restart expected cost of `σ` is at most `C + lam C'`, where
`C` is the expected cost of the shifts plus the cost `coupledObj` of the levels `L`
plus `e + o`. No bound outcome by outcome is needed for what the deviations and
the output samples accrue. -/
theorem restartExpectedCost_le_master [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    (L : Fin R → ℝ) (δ : Ω → Fin R → ℝ) (world : Ω → World H R) (σ : Solution H R Msg)
    (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ) {lam a e e' o o' : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) (he : 0 ≤ e) (he' : 0 ≤ e') (ho : 0 ≤ o) (ho' : 0 ≤ o')
    (hlat : ∀ ω, LatencyWithin (world ω) (σ.plays (world ω) lookahead)
      (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (htgt : ∀ ω n, (world ω).target n = L_tgt)
    (hspan : ∀ ω, ∀ T ≥ 0, frameSpan (world ω) T ≤ ENNReal.ofReal (T + a))
    (hmeas : ∀ t, Measurable fun ω => σ.accruedCost (world ω) lookahead c t)
    (hpertMeas : ∀ t, AEMeasurable (fun ω => (world ω).accruedFrames (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) t) P)
    (hpert : ∀ t > 0, ∫⁻ ω, (world ω).accruedFrames (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) t ∂P
        ≤ ENNReal.ofReal (e * t + e'))
    (hout : ∀ t > 0, ∫⁻ ω, outputAccrued (world ω) (σ.plays (world ω) lookahead) c t ∂P
      ≤ ENNReal.ofReal (o * t + o'))
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    restartExpectedCost lam hlam P world σ lookahead c
      ≤ ENNReal.ofReal ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
        + e + o + lam * ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
          * a + e' + o')) := by
  set base : Ω → ℝ := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r)
    with hbase
  set E := ∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L with hE
  have hbase0 : ∀ ω, 0 ≤ base ω := fun ω => coupledObj_zero_nonneg c L_tgt _ (hlev ω)
  have hbint : Integrable base P := integrable_coupledObj_shift hR c L_tgt L hint hshift
  have hEint : ∫ ω, base ω ∂P = E := by
    rw [hbase, expected_frameCost_unbiased_split P hR c L_tgt L δ hint hshift hmean]
  have hE0 : 0 ≤ E := hEint ▸ integral_nonneg hbase0
  refine restartExpectedCost_le_of_marginal_rate hlam (by positivity)
    (by positivity) hmeas fun t ht => ?_
  have hpath : ∀ ω, σ.accruedCost (world ω) lookahead c t
      ≤ ENNReal.ofReal (base ω * (t + a))
        + (world ω).accruedFrames (fun n =>
          ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) t
        + outputAccrued (world ω) (σ.plays (world ω) lookahead) c t := by
    intro ω
    rw [Solution.accruedCost, accruedCost_eq, ENNReal.ofReal_mul (hbase0 ω)]
    refine add_le_add ((frameCost_accrued_le hR c (hlat ω) (hlev ω) (hη0 ω) (htgt ω) t).trans
      (add_le_add ?_ le_rfl)) le_rfl
    exact mul_le_mul_right (hspan ω t ht.le) _
  have hfirst : AEMeasurable (fun ω => ENNReal.ofReal (base ω * (t + a))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hbint.aestronglyMeasurable.aemeasurable.mul_const _)
  calc ∫⁻ ω, σ.accruedCost (world ω) lookahead c t ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (base ω * (t + a))
          + (world ω).accruedFrames (fun n =>
            ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) t
          + outputAccrued (world ω) (σ.plays (world ω) lookahead) c t) ∂P :=
        lintegral_mono hpath
    _ = ∫⁻ ω, ENNReal.ofReal (base ω * (t + a)) ∂P
          + ∫⁻ ω, (world ω).accruedFrames (fun n =>
            ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) t ∂P
          + ∫⁻ ω, outputAccrued (world ω) (σ.plays (world ω) lookahead) c t ∂P := by
        rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal (base ω * (t + a))
            + (world ω).accruedFrames (fun n =>
              ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) t)
            (hfirst.add (hpertMeas t)),
          lintegral_add_left' hfirst]
    _ ≤ ENNReal.ofReal (E * (t + a)) + ENNReal.ofReal (e * t + e')
          + ENNReal.ofReal (o * t + o') := by
        refine add_le_add (add_le_add (le_of_eq ?_) (hpert t ht)) (hout t ht)
        rw [← ofReal_integral_eq_lintegral_ofReal (hbint.mul_const _)
          (Filter.Eventually.of_forall fun ω => mul_nonneg (hbase0 ω) (by linarith)),
          integral_mul_const, hEint]
    _ = ENNReal.ofReal ((E + e + o) * t + (E * a + e' + o')) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hE0 (by linarith)) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Master

end Unisono.Solutions.Optimal.V2

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.CodedTransport MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ} {Msg : Type}

/-! ## Tight second-moment bounds on frame perturbations -/

section SecondMomentPerturb

/-- Young's inequality in quadratic form: for any `ε > 0`, `2 * a * b ≤ ε * a² + ε⁻¹ * b²`. -/
theorem two_mul_le_young {a b ε : ℝ} (hε : 0 < ε) :
    2 * a * b ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg hsq hε.le
  have heq : (ε * a - b) ^ 2 / ε = ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * a * b := by
    field_simp [hε.ne']
    ring
  linarith

/-- Weighted AM-GM / Young square split: for any `α > 0`,
`(a + b)² ≤ (1 + α) * a² + (1 + α⁻¹) * b²`. -/
theorem sq_add_le_young {a b α : ℝ} (hα : 0 < α) :
    (a + b) ^ 2 ≤ (1 + α) * a ^ 2 + (1 + α⁻¹) * b ^ 2 := by
  have h := two_mul_le_young (a := a) (b := b) hα
  nlinarith

private theorem sum_lt_pairs_add_le {R : ℕ} (f : Fin R → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (f p.1 + f p.2)
      ≤ (R : ℝ) * ∑ r : Fin R, f r := by
  set S := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  have hdisj : Disjoint S (S.image Prod.swap) := Finset.disjoint_left.2 fun p hp1 hp2 => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp2
    exact not_lt.2 (Finset.mem_filter.1 hq).2.le (Finset.mem_filter.1 hp1).2
  have hswap : ∑ p ∈ S.image Prod.swap, (f p.1 + f p.2) = ∑ p ∈ S, (f p.1 + f p.2) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
    exact Finset.sum_congr rfl fun p _ => add_comm (f p.2) (f p.1)
  have hun : ∑ p ∈ S ∪ S.image Prod.swap, (f p.1 + f p.2)
      ≤ ∑ p : Fin R × Fin R, (f p.1 + f p.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      add_nonneg (hf p.1) (hf p.2)
  rw [Finset.sum_union hdisj, hswap] at hun
  have hall : ∑ p : Fin R × Fin R, (f p.1 + f p.2) = 2 * ((R : ℝ) * ∑ r : Fin R, f r) := by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  linarith

/-- **Young bound on `syncPerturb` without any level-cap blowup.** For any `ε > 0`, the cross term
between `|L p.1 - L p.2|` and `η p.1 n + η p.2 n` is absorbed into `ε * varFin L`, while the
quadratic deviation term scales strictly with the mean square `(R : ℝ)⁻¹ * ∑ r, η r n ^ 2`. -/
theorem syncPerturb_le_young (hR : 0 < R) (L : Fin R → ℝ) (η : Fin R → ℕ → ℝ) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    syncPerturb L η n
      ≤ ε * varFin L + 2 * (1 + ε⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η r n ^ 2) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set S := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  have hpt : ∀ p ∈ S,
      2 * |L p.1 - L p.2| * (η p.1 n + η p.2 n) + (η p.1 n + η p.2 n) ^ 2
        ≤ ε * (L p.1 - L p.2) ^ 2 + 2 * (1 + ε⁻¹) * (η p.1 n ^ 2 + η p.2 n ^ 2) := fun p _ => by
    have h1 : 2 * |L p.1 - L p.2| * (η p.1 n + η p.2 n)
        ≤ 2 * |L p.1 - L p.2| * |η p.1 n + η p.2 n| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg zero_le_two (abs_nonneg _))
    have h2 : 2 * |L p.1 - L p.2| * |η p.1 n + η p.2 n|
        ≤ ε * |L p.1 - L p.2| ^ 2 + ε⁻¹ * |η p.1 n + η p.2 n| ^ 2 :=
      two_mul_le_young hε
    rw [sq_abs, sq_abs] at h2
    have h3 : (η p.1 n + η p.2 n) ^ 2 ≤ 2 * (η p.1 n ^ 2 + η p.2 n ^ 2) := by
      nlinarith [sq_nonneg (η p.1 n - η p.2 n)]
    have h4 : 0 ≤ 1 + ε⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have hsum : ∑ p ∈ S, (2 * |L p.1 - L p.2| * (η p.1 n + η p.2 n) + (η p.1 n + η p.2 n) ^ 2)
      ≤ ε * (∑ p ∈ S, (L p.1 - L p.2) ^ 2)
        + 2 * (1 + ε⁻¹) * ∑ p ∈ S, (η p.1 n ^ 2 + η p.2 n ^ 2) := by
    calc ∑ p ∈ S, _
        ≤ ∑ p ∈ S, (ε * (L p.1 - L p.2) ^ 2
            + 2 * (1 + ε⁻¹) * (η p.1 n ^ 2 + η p.2 n ^ 2)) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpairs : ∑ p ∈ S, (η p.1 n ^ 2 + η p.2 n ^ 2) ≤ (R : ℝ) * ∑ r, η r n ^ 2 :=
    sum_lt_pairs_add_le (fun r => η r n ^ 2) (fun r => sq_nonneg _)
  have hmul : 2 * (1 + ε⁻¹) * ∑ p ∈ S, (η p.1 n ^ 2 + η p.2 n ^ 2)
      ≤ 2 * (1 + ε⁻¹) * ((R : ℝ) * ∑ r, η r n ^ 2) :=
    mul_le_mul_of_nonneg_left hpairs (by positivity)
  have hinv_nn : 0 ≤ ((R : ℝ) ^ 2)⁻¹ := by positivity
  calc syncPerturb L η n
      ≤ ((R : ℝ) ^ 2)⁻¹ * (ε * (∑ p ∈ S, (L p.1 - L p.2) ^ 2)
          + 2 * (1 + ε⁻¹) * ((R : ℝ) * ∑ r, η r n ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (add_le_add le_rfl hmul)) hinv_nn
    _ = ε * varFin L + 2 * (1 + ε⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η r n ^ 2) := by
        rw [varFin_eq_pairs]
        dsimp only [S]
        field_simp [hRpos.ne']

/-- When all speakers share a common level `L r₁ = L r₂`, `syncPerturb` has zero cross term and
is bounded directly by `2 * (R : ℝ)⁻¹ * ∑ r, η r n ^ 2`. -/
theorem syncPerturb_const_le (hR : 0 < R) (L : Fin R → ℝ) (hconst : ∀ r₁ r₂, L r₁ = L r₂)
    (η : Fin R → ℕ → ℝ) (n : ℕ) :
    syncPerturb L η n ≤ 2 * ((R : ℝ)⁻¹ * ∑ r, η r n ^ 2) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set S := Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2)
  have hpt : ∀ p ∈ S,
      2 * |L p.1 - L p.2| * (η p.1 n + η p.2 n) + (η p.1 n + η p.2 n) ^ 2
        ≤ 2 * (η p.1 n ^ 2 + η p.2 n ^ 2) := fun p _ => by
    rw [hconst p.1 p.2, sub_self, abs_zero, mul_zero, zero_mul, zero_add]
    nlinarith [sq_nonneg (η p.1 n - η p.2 n)]
  have hsum : ∑ p ∈ S, (2 * |L p.1 - L p.2| * (η p.1 n + η p.2 n) + (η p.1 n + η p.2 n) ^ 2)
      ≤ 2 * ((R : ℝ) * ∑ r, η r n ^ 2) := by
    calc ∑ p ∈ S, _
        ≤ ∑ p ∈ S, (2 * (η p.1 n ^ 2 + η p.2 n ^ 2)) := Finset.sum_le_sum hpt
      _ = 2 * ∑ p ∈ S, (η p.1 n ^ 2 + η p.2 n ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((R : ℝ) * ∑ r, η r n ^ 2) :=
          mul_le_mul_of_nonneg_left
            (sum_lt_pairs_add_le (fun r => η r n ^ 2) (fun r => sq_nonneg _)) zero_le_two
  calc syncPerturb L η n
      ≤ ((R : ℝ) ^ 2)⁻¹ * (2 * ((R : ℝ) * ∑ r, η r n ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ((R : ℝ)⁻¹ * ∑ r, η r n ^ 2) := by field_simp [hRpos.ne']

/-- **Pointwise Young bound on `framePerturb`.** Absorbs both the synchronization and tracking
cross terms into `ε * coupledObj R c L_tgt (fun _ _ => 0) L`, eliminating any `c.sync * L_cap²`
dependence: the quadratic term scales purely with `(2 * c.sync + c.tracking)` times the mean
square of `η`. -/
theorem framePerturb_le_young (hR : 0 < R) (c : Weights) (L : Fin R → ℝ) (L_tgt : ℝ)
    (η : Fin R → ℕ → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hL : ∀ r, 0 ≤ L r) :
    framePerturb c L L_tgt η n
      ≤ ε * coupledObj R c L_tgt (fun _ _ => 0) L
        + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, |η r n|)
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) * ((R : ℝ)⁻¹ * ∑ r, η r n ^ 2) := by
  have hsync := mul_le_mul_of_nonneg_left (syncPerturb_le_young hR L η n hε) c.sync.coe_nonneg
  have htrk_pt : ∀ r : Fin R,
      (c.latency : ℝ) * η r n
        + (c.tracking : ℝ) * (2 * |L r - L_tgt| * η r n + η r n ^ 2)
      ≤ ε * (levelPenalty c L_tgt (L r) + 0) + (c.latency : ℝ) * |η r n|
        + (1 + ε⁻¹) * (c.tracking : ℝ) * η r n ^ 2 := fun r => by
    have hlat : (c.latency : ℝ) * η r n ≤ (c.latency : ℝ) * |η r n| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) c.latency.coe_nonneg
    have h1 : 2 * |L r - L_tgt| * η r n ≤ 2 * |L r - L_tgt| * |η r n| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg zero_le_two (abs_nonneg _))
    have h2 : 2 * |L r - L_tgt| * |η r n| ≤ ε * |L r - L_tgt| ^ 2 + ε⁻¹ * |η r n| ^ 2 :=
      two_mul_le_young hε
    rw [sq_abs, sq_abs] at h2
    have h3 : (c.tracking : ℝ) * (2 * |L r - L_tgt| * η r n + η r n ^ 2)
        ≤ ε * ((c.tracking : ℝ) * (L r - L_tgt) ^ 2)
          + (1 + ε⁻¹) * (c.tracking : ℝ) * η r n ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show 2 * |L r - L_tgt| * η r n + η r n ^ 2
        ≤ ε * (L r - L_tgt) ^ 2 + (1 + ε⁻¹) * η r n ^ 2 by linarith) c.tracking.coe_nonneg
      linarith
    have hlatL : 0 ≤ ε * ((c.latency : ℝ) * L r) :=
      mul_nonneg hε.le (mul_nonneg c.latency.coe_nonneg (hL r))
    simp only [levelPenalty, add_zero]
    linarith
  have hsum : (R : ℝ)⁻¹ * ∑ r, ((c.latency : ℝ) * η r n
        + (c.tracking : ℝ) * (2 * |L r - L_tgt| * η r n + η r n ^ 2))
      ≤ ε * ((R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + 0))
        + (c.latency : ℝ) * ((R : ℝ)⁻¹ * ∑ r, |η r n|)
        + (1 + ε⁻¹) * (c.tracking : ℝ) * ((R : ℝ)⁻¹ * ∑ r, η r n ^ 2) := by
    calc (R : ℝ)⁻¹ * ∑ r, ((c.latency : ℝ) * η r n
            + (c.tracking : ℝ) * (2 * |L r - L_tgt| * η r n + η r n ^ 2))
        ≤ (R : ℝ)⁻¹ * ∑ r, (ε * (levelPenalty c L_tgt (L r) + 0) + (c.latency : ℝ) * |η r n|
            + (1 + ε⁻¹) * (c.tracking : ℝ) * η r n ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => htrk_pt r)
            (inv_nonneg.mpr (Nat.cast_nonneg R))
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  unfold framePerturb coupledObj
  linarith

/-- **Pointwise Young + AM-GM split bound on `framePerturb`.** When `|η r n| ≤ η_base + η_age r`,
applying `(a + b)² ≤ (1 + α) a² + (1 + α⁻¹) b²` yields a bound whose synchronization and tracking
quadratic terms scale strictly with `η_base²` and `η_age r²`, with zero `c.sync * L_cap²`
dependence. -/
theorem framePerturb_le_young_split (hR : 0 < R) (c : Weights) (L : Fin R → ℝ) (L_tgt : ℝ)
    (η : Fin R → ℕ → ℝ) (n : ℕ) {ε α η_base : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : ∀ r, 0 ≤ L r) {η_age : Fin R → ℝ}
    (hη : ∀ r, |η r n| ≤ η_base + η_age r) :
    framePerturb c L L_tgt η n
      ≤ ε * coupledObj R c L_tgt (fun _ _ => 0) L
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age r)
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
            * ((1 + α) * η_base ^ 2
              + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age r ^ 2)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRinv : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr hRpos.le
  have h1 : (R : ℝ)⁻¹ * ∑ r, |η r n| ≤ η_base + (R : ℝ)⁻¹ * ∑ r, η_age r := by
    have hs : ∑ r : Fin R, |η r n| ≤ (R : ℝ) * η_base + ∑ r, η_age r := by
      calc ∑ r : Fin R, |η r n|
          ≤ ∑ r : Fin R, (η_base + η_age r) := Finset.sum_le_sum fun r _ => hη r
        _ = (R : ℝ) * η_base + ∑ r, η_age r := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    calc (R : ℝ)⁻¹ * ∑ r, |η r n|
        ≤ (R : ℝ)⁻¹ * ((R : ℝ) * η_base + ∑ r, η_age r) := mul_le_mul_of_nonneg_left hs hRinv
      _ = η_base + (R : ℝ)⁻¹ * ∑ r, η_age r := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
  have h2 : (R : ℝ)⁻¹ * ∑ r, η r n ^ 2
      ≤ (1 + α) * η_base ^ 2 + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age r ^ 2) := by
    have hsq : ∀ r : Fin R,
        η r n ^ 2 ≤ (1 + α) * η_base ^ 2 + (1 + α⁻¹) * η_age r ^ 2 := fun r => by
      have ha : η r n ^ 2 ≤ (η_base + η_age r) ^ 2 := by
        rw [← sq_abs (η r n)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hη r) 2
      exact ha.trans (sq_add_le_young hα)
    have hs : ∑ r : Fin R, η r n ^ 2
        ≤ (R : ℝ) * ((1 + α) * η_base ^ 2) + (1 + α⁻¹) * ∑ r, η_age r ^ 2 := by
      calc ∑ r : Fin R, η r n ^ 2
          ≤ ∑ r : Fin R, ((1 + α) * η_base ^ 2 + (1 + α⁻¹) * η_age r ^ 2) :=
            Finset.sum_le_sum fun r _ => hsq r
        _ = (R : ℝ) * ((1 + α) * η_base ^ 2) + (1 + α⁻¹) * ∑ r, η_age r ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    calc (R : ℝ)⁻¹ * ∑ r, η r n ^ 2
        ≤ (R : ℝ)⁻¹ * ((R : ℝ) * ((1 + α) * η_base ^ 2) + (1 + α⁻¹) * ∑ r, η_age r ^ 2) :=
          mul_le_mul_of_nonneg_left hs hRinv
      _ = (1 + α) * η_base ^ 2 + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age r ^ 2) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
          ring
  have hbase := framePerturb_le_young hR c L L_tgt η n hε hL
  have hcoef : 0 ≤ (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ)) := by
    have := c.sync.coe_nonneg
    have := c.tracking.coe_nonneg
    positivity
  have hlat := mul_le_mul_of_nonneg_left h1 c.latency.coe_nonneg
  have hquad := mul_le_mul_of_nonneg_left h2 hcoef
  linarith

/-- **Tight second-moment expectation bound on `framePerturb`.** For any random levels `L ω ≥ 0`
and deviations `|η ω r n| ≤ η_base + η_age ω r`, the expected frame perturbation scales strictly
with `ε * E[coupledObj(L)]`, `E[η_age]`, and `(2 * c.sync + c.tracking) * (η_base² + E[η_age²])`
(via Young/AM-GM parameters `ε, α > 0`), with zero `c.sync * L_cap²` blowup. -/
theorem framePerturb_second_moment_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L : Ω → Fin R → ℝ)
    (η : Ω → Fin R → ℕ → ℝ) (n : ℕ) {ε α η_base : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : ∀ ω r, 0 ≤ L ω r) (η_age : Ω → Fin R → ℝ)
    (hη : ∀ ω r, |η ω r n| ≤ η_base + η_age ω r)
    (hfp_int : Integrable (fun ω => framePerturb c (L ω) L_tgt (η ω) n) P)
    (hobj_int : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hage_int : ∀ r, Integrable (fun ω => η_age ω r) P)
    (hage2_int : ∀ r, Integrable (fun ω => η_age ω r ^ 2) P) :
    ∫ ω, framePerturb c (L ω) L_tgt (η ω) n ∂P
      ≤ ε * (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P)
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ∂P)
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
            * ((1 + α) * η_base ^ 2
              + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ^ 2 ∂P)) := by
  set Kq : ℝ := (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
  have h_obj : Integrable (fun ω => ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P :=
    hobj_int.const_mul ε
  have h_sum1 : Integrable (fun ω => ∑ r : Fin R, η_age ω r) P :=
    integrable_finsetSum Finset.univ fun r _ => hage_int r
  have h_lat : Integrable (fun ω => (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r)) P :=
    ((integrable_const η_base).add (h_sum1.const_mul (R : ℝ)⁻¹)).const_mul _
  have h_sum2 : Integrable (fun ω => ∑ r : Fin R, η_age ω r ^ 2) P :=
    integrable_finsetSum Finset.univ fun r _ => hage2_int r
  have h_quad : Integrable (fun ω => Kq * ((1 + α) * η_base ^ 2
      + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age ω r ^ 2))) P :=
    ((integrable_const _).add ((h_sum2.const_mul (R : ℝ)⁻¹).const_mul (1 + α⁻¹))).const_mul Kq
  have hrhs_int := (h_obj.add h_lat).add h_quad
  have hle := integral_mono hfp_int hrhs_int fun ω =>
    framePerturb_le_young_split hR c (L ω) L_tgt (η ω) n hε hα (hL ω) (hη ω)
  have heq : ∫ ω, (ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r)
        + Kq * ((1 + α) * η_base ^ 2
            + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age ω r ^ 2))) ∂P
      = ε * (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P)
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ∂P)
        + Kq * ((1 + α) * η_base ^ 2
            + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ^ 2 ∂P)) := by
    rw [integral_add (f := fun ω => ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)
          + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r))
        (h_obj.add h_lat) h_quad,
      integral_add (f := fun ω => ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)) h_obj h_lat,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (f := fun _ => η_base) (integrable_const η_base) (h_sum1.const_mul _),
      integral_add (f := fun _ => (1 + α) * η_base ^ 2)
        (integrable_const _) ((h_sum2.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hage_int r,
      integral_finsetSum Finset.univ fun r _ => hage2_int r]
    simp [integral_const]
  exact hle.trans_eq heq

/-- **`∫⁻` counterpart of `framePerturb_second_moment_le`.** Bounds
`∫⁻ ω, ENNReal.ofReal (framePerturb c (L ω) L_tgt (η ω) n) ∂P` without requiring integrability
or measurability of `framePerturb` or `η`. -/
theorem lintegral_framePerturb_second_moment_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L : Ω → Fin R → ℝ)
    (η : Ω → Fin R → ℕ → ℝ) (n : ℕ) {ε α η_base : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : ∀ ω r, 0 ≤ L ω r) (hηb : 0 ≤ η_base) (η_age : Ω → Fin R → ℝ)
    (hηa : ∀ ω r, 0 ≤ η_age ω r) (hη : ∀ ω r, |η ω r n| ≤ η_base + η_age ω r)
    (hobj_int : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hage_int : ∀ r, Integrable (fun ω => η_age ω r) P)
    (hage2_int : ∀ r, Integrable (fun ω => η_age ω r ^ 2) P) :
    ∫⁻ ω, ENNReal.ofReal (framePerturb c (L ω) L_tgt (η ω) n) ∂P
      ≤ ENNReal.ofReal (ε * (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P)
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ∂P)
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
            * ((1 + α) * η_base ^ 2
              + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ^ 2 ∂P))) := by
  set Kq : ℝ := (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
  set rhs : Ω → ℝ := fun ω =>
    ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)
      + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r)
      + Kq * ((1 + α) * η_base ^ 2 + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age ω r ^ 2))
  have h_obj : Integrable (fun ω => ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P :=
    hobj_int.const_mul ε
  have h_sum1 : Integrable (fun ω => ∑ r : Fin R, η_age ω r) P :=
    integrable_finsetSum Finset.univ fun r _ => hage_int r
  have h_lat : Integrable (fun ω => (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r)) P :=
    ((integrable_const η_base).add (h_sum1.const_mul (R : ℝ)⁻¹)).const_mul _
  have h_sum2 : Integrable (fun ω => ∑ r : Fin R, η_age ω r ^ 2) P :=
    integrable_finsetSum Finset.univ fun r _ => hage2_int r
  have h_quad : Integrable (fun ω => Kq * ((1 + α) * η_base ^ 2
      + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age ω r ^ 2))) P :=
    ((integrable_const _).add ((h_sum2.const_mul (R : ℝ)⁻¹).const_mul (1 + α⁻¹))).const_mul Kq
  have hrhs_int : Integrable rhs P := (h_obj.add h_lat).add h_quad
  have hrhs_nn : ∀ ω, 0 ≤ rhs ω := fun ω => by
    have h1 : 0 ≤ ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω) :=
      mul_nonneg hε.le (coupledObj_zero_nonneg c L_tgt (L ω) (hL ω))
    have h2 : 0 ≤ (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r) :=
      mul_nonneg c.latency.coe_nonneg
        (add_nonneg hηb (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
          (Finset.sum_nonneg fun r _ => hηa ω r)))
    have hKq : 0 ≤ Kq := by
      have := c.sync.coe_nonneg
      have := c.tracking.coe_nonneg
      positivity
    have h3 : 0 ≤ Kq * ((1 + α) * η_base ^ 2
        + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age ω r ^ 2)) :=
      mul_nonneg hKq (add_nonneg (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
          (Finset.sum_nonneg fun r _ => sq_nonneg _))))
    exact add_nonneg (add_nonneg h1 h2) h3
  have heq : ∫ ω, rhs ω ∂P
      = ε * (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P)
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ∂P)
        + Kq * ((1 + α) * η_base ^ 2
            + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, ∫ ω, η_age ω r ^ 2 ∂P)) := by
    change ∫ ω, (ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)
        + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r)
        + Kq * ((1 + α) * η_base ^ 2
            + (1 + α⁻¹) * ((R : ℝ)⁻¹ * ∑ r, η_age ω r ^ 2))) ∂P = _
    rw [integral_add (f := fun ω => ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)
          + (c.latency : ℝ) * (η_base + (R : ℝ)⁻¹ * ∑ r, η_age ω r))
        (h_obj.add h_lat) h_quad,
      integral_add (f := fun ω => ε * coupledObj R c L_tgt (fun _ _ => 0) (L ω)) h_obj h_lat,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (f := fun _ => η_base) (integrable_const η_base) (h_sum1.const_mul _),
      integral_add (f := fun _ => (1 + α) * η_base ^ 2)
        (integrable_const _) ((h_sum2.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hage_int r,
      integral_finsetSum Finset.univ fun r _ => hage2_int r]
    simp [integral_const]
  calc ∫⁻ ω, ENNReal.ofReal (framePerturb c (L ω) L_tgt (η ω) n) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (rhs ω) ∂P := lintegral_mono fun ω =>
        ENNReal.ofReal_le_ofReal
          (framePerturb_le_young_split hR c (L ω) L_tgt (η ω) n hε hα (hL ω) (hη ω))
    _ = ENNReal.ofReal (∫ ω, rhs ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall hrhs_nn)).symm
    _ = _ := by rw [heq]

end SecondMomentPerturb

/-! ## Aligned-restart master cost decomposition -/

section AlignedMaster

/-- Frame cost accrued over frames captured in `[t₀, t₀ + t)`. -/
def alignedFrameAccrued (w : World H R) (cost : ℕ → ℝ≥0∞) (t₀ t : Time) : ℝ≥0∞ :=
  w.accruedFrames (w.framesFrom t₀ cost) (t₀ + t)

/-- Total capture duration of frames captured in `[t₀, t₀ + t)`. -/
def alignedFrameSpan (w : World H R) (t₀ t : Time) : ℝ≥0∞ :=
  alignedFrameAccrued w (fun _ => 1) t₀ t

/-- The part of `World.alignedAccruedCost` charged to output samples leaving in `[t₀, t₀ + t)`:
roughness, missed samples, and discontinuities, weighted. -/
def alignedOutputAccrued (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ t : Time) : ℝ≥0∞ :=
  c.roughness * w.accruedOutputs (w.outputsFrom t₀ (w.roughnessCost plays)) (t₀ + t)
    + c.missed * w.accruedOutputs
        (w.outputsFrom t₀ fun r k => (missedAt (plays r) k : ℝ≥0∞)) (t₀ + t)
    + c.discontinuities * w.accruedOutputs
        (w.outputsFrom t₀ fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (t₀ + t)

/-- `alignedAccruedCost` splits into its weighted frame costs plus `alignedOutputAccrued`. -/
theorem alignedAccruedCost_eq (w : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (t₀ t : Time) :
    w.alignedAccruedCost plays c t₀ t
      = (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost plays) t₀ t
        + c.latency * alignedFrameAccrued w (w.latencyCost plays) t₀ t
        + c.tracking * alignedFrameAccrued w (w.trackingCost plays) t₀ t
        + alignedOutputAccrued w plays c t₀ t := by
  simp only [World.alignedAccruedCost, alignedFrameAccrued, alignedOutputAccrued, add_assoc]

/-- Every speaker plays every frame captured at or after `t₀` with latency within `η r n` of
its level `L r`. -/
def LatencyWithinFrom (w : World H R) (plays : Fin R → ℕ → Option ℝ) (t₀ : Time)
    (L : Fin R → ℝ) (η : Fin R → ℕ → ℝ) : Prop :=
  ∀ r n l, t₀ ≤ w.source.capture n → w.latency plays r n = some l → |l - L r| ≤ η r n

/-- Global `LatencyWithin` implies `LatencyWithinFrom` for any starting time `t₀`. -/
theorem LatencyWithin.toFrom {w : World H R} {plays : Fin R → ℕ → Option ℝ}
    {L : Fin R → ℝ} {η : Fin R → ℕ → ℝ} (h : LatencyWithin w plays L η) (t₀ : Time) :
    LatencyWithinFrom w plays t₀ L η :=
  fun r n l _ hl => h r n l hl

/-- Single-frame version of `frameCost_le`: if at frame `n`, every speaker `r` plays with latency
within `η r n` of `L r`, then the weighted frame cost at `n` is at most
`coupledObj(L) + framePerturb c L L_tgt η n`. -/
theorem frameCost_le_of_frame (hR : 0 < R) (c : Weights) {w : World H R}
    {plays : Fin R → ℕ → Option ℝ} {L : Fin R → ℝ} {L_tgt : ℝ} {η : Fin R → ℕ → ℝ} {n : ℕ}
    (hη : ∀ r l, w.latency plays r n = some l → |l - L r| ≤ η r n)
    (hL : ∀ r, 0 ≤ L r) (hη0 : ∀ r, 0 ≤ η r n) (htgt : w.target n = L_tgt) :
    (c.sync : ℝ≥0∞) * w.syncCost plays n + c.latency * w.latencyCost plays n
        + c.tracking * w.trackingCost plays n
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L)
        + ENNReal.ofReal (framePerturb c L L_tgt η n) := by
  classical
  let η' : Fin R → ℕ → ℝ := fun r m =>
    if m = n then η r n else match w.latency plays r m with | some l => |l - L r| | none => 0
  have hη' : LatencyWithin w plays L η' := fun r m l hl => by
    by_cases hm : m = n
    · subst hm; simp only [η', ↓reduceIte]; exact hη r l hl
    · simp only [η', hm, ↓reduceIte, hl, le_rfl]
  have hη'0 : ∀ r m, 0 ≤ η' r m := fun r m => by
    by_cases hm : m = n
    · subst hm; simp only [η', ↓reduceIte]; exact hη0 r
    · simp only [η', hm, ↓reduceIte]
      cases w.latency plays r m <;> [exact le_rfl; exact abs_nonneg _]
  have hfp : framePerturb c L L_tgt η' n = framePerturb c L L_tgt η n := by
    simp only [framePerturb, syncPerturb, η', ↓reduceIte]
  rw [← hfp]
  exact frameCost_le hR c hη' hL hη'0 htgt

private theorem framesFrom_add (w : World H R) (t₀ : Time) (f g : ℕ → ℝ≥0∞) :
    w.framesFrom t₀ (fun n => f n + g n) = fun n => w.framesFrom t₀ f n + w.framesFrom t₀ g n := by
  funext n
  unfold World.framesFrom
  split_ifs <;> simp

private theorem framesFrom_const_mul (w : World H R) (t₀ : Time) (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    w.framesFrom t₀ (fun n => a * f n) = fun n => a * w.framesFrom t₀ f n := by
  funext n
  unfold World.framesFrom
  split_ifs <;> simp

/-- **Aligned accrued frame cost against levels.** Over `[t₀, t₀ + t)`, the weighted
synchronization, latency, and tracking costs are at most `coupledObj(L) * alignedFrameSpan` plus
the aligned accrued `framePerturb`. -/
theorem frameCost_aligned_le (hR : 0 < R) (c : Weights) {w : World H R}
    {plays : Fin R → ℕ → Option ℝ} {L : Fin R → ℝ} {L_tgt : ℝ} {η : Fin R → ℕ → ℝ} {t₀ : Time}
    (hη : LatencyWithinFrom w plays t₀ L η) (hL : ∀ r, 0 ≤ L r) (hη0 : ∀ r n, 0 ≤ η r n)
    (htgt : ∀ n, t₀ ≤ w.source.capture n → w.target n = L_tgt) (t : Time) :
    (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost plays) t₀ t
        + c.latency * alignedFrameAccrued w (w.latencyCost plays) t₀ t
        + c.tracking * alignedFrameAccrued w (w.trackingCost plays) t₀ t
      ≤ ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) L) * alignedFrameSpan w t₀ t
        + alignedFrameAccrued w (fun n => ENNReal.ofReal (framePerturb c L L_tgt η n)) t₀ t := by
  unfold alignedFrameSpan alignedFrameAccrued
  rw [← accruedFrames_const_mul, ← accruedFrames_const_mul, ← accruedFrames_const_mul,
    ← framesFrom_const_mul, ← framesFrom_const_mul, ← framesFrom_const_mul,
    ← accruedFrames_add, ← framesFrom_add, ← accruedFrames_add, ← framesFrom_add,
    ← accruedFrames_const_mul, ← framesFrom_const_mul, ← accruedFrames_add, ← framesFrom_add]
  refine accruedFrames_mono w (fun n => ?_) (t₀ + t)
  unfold World.framesFrom
  split_ifs with hcap
  · simpa only [mul_one] using frameCost_le_of_frame hR c
      (fun r l hl => hη r n l hcap hl) hL (fun r => hη0 r n) (htgt n hcap)
  · exact le_rfl

/-- **Aligned Poisson-restart expected cost, term by term** (aligned analog of
`restartExpectedCost_le_master`). Uses `alignedRestartExpectedCost_le_of_expected_bound` on
sessions measured from `tStart ω`, eliminating clock-offset startup misalignment. -/
theorem alignedRestartExpectedCost_le_master [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    (L : Fin R → ℝ) (δ : Ω → Fin R → ℝ) (world : Ω → World H R) (tStart : Ω → Time)
    (σ : Solution H R Msg) (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ) {lam a e e' o o' : ℝ}
    (hlam : 0 < lam) (ha : 0 ≤ a) (he : 0 ≤ e) (he' : 0 ≤ e') (ho : 0 ≤ o) (ho' : 0 ≤ o')
    (hlat : ∀ ω, LatencyWithinFrom (world ω) (σ.plays (world ω) lookahead) (tStart ω)
      (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ ω, ∀ t ≥ 0, alignedFrameSpan (world ω) (tStart ω) t ≤ ENNReal.ofReal (t + a))
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hpertMeas : ∀ t, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) (tStart ω) t) P)
    (hpert : ∀ t > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) (tStart ω) t ∂P
        ≤ ENNReal.ofReal (e * t + e'))
    (hout : ∀ t > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
      (tStart ω) t ∂P ≤ ENNReal.ofReal (o * t + o'))
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ ENNReal.ofReal ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
        + e + o + lam * ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
          * a + e' + o')) := by
  set base : Ω → ℝ := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r)
    with hbase
  set E := ∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L with hE
  have hbase0 : ∀ ω, 0 ≤ base ω := fun ω => coupledObj_zero_nonneg c L_tgt _ (hlev ω)
  have hbint : Integrable base P := integrable_coupledObj_shift hR c L_tgt L hint hshift
  have hEint : ∫ ω, base ω ∂P = E := by
    rw [hbase, expected_frameCost_unbiased_split P hR c L_tgt L δ hint hshift hmean]
  have hE0 : 0 ≤ E := hEint ▸ integral_nonneg hbase0
  have hB0 : 0 ≤ E * a + e' + o' := by positivity
  have hC0 : 0 ≤ E + e + o := by positivity
  have hbound : ∀ t > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (E * a + e' + o') + ENNReal.ofReal (E + e + o) * ENNReal.ofReal t := by
    intro t ht
    have hpath : ∀ ω,
        (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t
          ≤ ENNReal.ofReal (base ω * (t + a))
            + alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) (tStart ω) t
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c (tStart ω) t := by
      intro ω
      rw [alignedAccruedCost_eq, ENNReal.ofReal_mul (hbase0 ω)]
      refine add_le_add ((frameCost_aligned_le hR c (hlat ω) (hlev ω) (hη0 ω) (htgt ω) t).trans
        (add_le_add ?_ le_rfl)) le_rfl
      exact mul_le_mul_right (hspan ω t ht.le) _
    have hfirst : AEMeasurable (fun ω => ENNReal.ofReal (base ω * (t + a))) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hbint.aestronglyMeasurable.aemeasurable.mul_const _)
    calc ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (base ω * (t + a))
            + alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) (tStart ω) t
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c (tStart ω) t) ∂P :=
          lintegral_mono hpath
      _ = ∫⁻ ω, ENNReal.ofReal (base ω * (t + a)) ∂P
            + ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
                (tStart ω) t ∂P
            + ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
                (tStart ω) t ∂P := by
          rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal (base ω * (t + a))
              + alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n)) (tStart ω) t)
              (hfirst.add (hpertMeas t)),
            lintegral_add_left' hfirst]
      _ ≤ ENNReal.ofReal (E * (t + a)) + ENNReal.ofReal (e * t + e')
            + ENNReal.ofReal (o * t + o') := by
          refine add_le_add (add_le_add (le_of_eq ?_) (hpert t ht)) (hout t ht)
          rw [← ofReal_integral_eq_lintegral_ofReal (hbint.mul_const _)
            (Eventually.of_forall fun ω => mul_nonneg (hbase0 ω) (by linarith)),
            integral_mul_const, hEint]
      _ = ENNReal.ofReal (E * a + e' + o') + ENNReal.ofReal (E + e + o) * ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (mul_nonneg hE0 (by linarith)) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add hB0 (mul_nonneg hC0 ht.le)]
          congr 1
          ring
  refine (alignedRestartExpectedCost_le_of_expected_bound hlam hmeas hbound).trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_add (mul_nonneg hlam.le hB0) hC0]
  congr 1
  ring

/-- **Two-phase aligned renewal bound with optional phase intercepts.** Extends
`alignedRenewalCost_le_of_expected_phases` to allow a startup intercept `B₀` on `(0, T₀]` and a
steady-state boundary intercept `B₁` on `(T₀, ∞)` (such as one frame duration from discrete
capture times). -/
theorem alignedRenewalCost_le_of_expected_phases_intercept {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {world : Ω → World H R} {plays : Ω → Fin R → ℕ → Option ℝ}
    {tStart : Ω → Time} {c : Weights} {lam T₀ : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T₀)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (plays ω) c (tStart ω) t) P)
    {B₀ B₁ R_boot C_ss : ℝ≥0∞}
    (hboot : ∀ t, 0 < t → t ≤ T₀ →
      ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P
        ≤ B₀ + R_boot * ENNReal.ofReal t)
    (hss : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω + T₀) s ∂P
        ≤ B₁ + C_ss * ENNReal.ofReal s) :
    alignedRenewalCost lam P world plays tStart c
        ≤ ENNReal.ofReal lam * B₀ + R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T₀))
          + (C_ss + ENNReal.ofReal lam * B₁) * ENNReal.ofReal (Real.exp (-lam * T₀))
      ∧ alignedRenewalCost lam P world plays tStart c
        ≤ C_ss + ENNReal.ofReal lam * (B₀ + R_boot * ENNReal.ofReal T₀ + B₁) := by
  have _ : IsProbabilityMeasure (expSessionMeasure lam) :=
    expSessionMeasure_isProbabilityMeasure hlam
  let g : Time → ℝ≥0∞ := fun t =>
    B₀ + R_boot * ENNReal.ofReal (min t T₀) + C_ss * ENNReal.ofReal (t - T₀)
      + (Set.Ici T₀).indicator (fun _ => B₁) t
  have hpt : ∀ t > 0, ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P ≤ g t := by
    intro t ht
    rcases le_or_gt t T₀ with h | h
    · have h1 := hboot t ht h
      have hmin : min t T₀ = t := min_eq_left h
      change _ ≤ B₀ + R_boot * ENNReal.ofReal (min t T₀) + C_ss * ENNReal.ofReal (t - T₀)
        + (Set.Ici T₀).indicator (fun _ => B₁) t
      rw [hmin]
      exact h1.trans (le_self_add.trans le_self_add)
    · have hsplit : ∀ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t
          = (world ω).alignedAccruedCost (plays ω) c (tStart ω) T₀
            + (world ω).alignedAccruedCost (plays ω) c (tStart ω + T₀) (t - T₀) := fun ω => by
        rw [← (world ω).alignedAccruedCost_add (plays ω) c (tStart ω) hT (sub_nonneg.2 h.le)]
        congr 1
        ring
      simp only [hsplit]
      rw [lintegral_add_left' (hmeas T₀)]
      have hfirst : ∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) T₀ ∂P
          ≤ B₀ + R_boot * ENNReal.ofReal T₀ := by
        rcases hT.eq_or_lt with h0 | hpos
        · simp only [← h0, (world _).alignedAccruedCost_of_nonpos (plays _) c (tStart _) le_rfl,
            lintegral_zero]
          exact zero_le
        · exact hboot T₀ hpos le_rfl
      have hsec := hss (t - T₀) (sub_pos.2 h)
      have hmem : t ∈ Set.Ici T₀ := Set.mem_Ici.mpr h.le
      change _ ≤ B₀ + R_boot * ENNReal.ofReal (min t T₀) + C_ss * ENNReal.ofReal (t - T₀)
        + (Set.Ici T₀).indicator (fun _ => B₁) t
      rw [min_eq_right h.le, Set.indicator_of_mem hmem]
      calc _ ≤ (B₀ + R_boot * ENNReal.ofReal T₀) + (B₁ + C_ss * ENNReal.ofReal (t - T₀)) :=
            add_le_add hfirst hsec
        _ = B₀ + R_boot * ENNReal.ofReal T₀ + C_ss * ENNReal.ofReal (t - T₀) + B₁ := by ring
  have hm1 : Measurable fun t : Time => B₀ + R_boot * ENNReal.ofReal (min t T₀) := by fun_prop
  have hm2 : Measurable fun t : Time => C_ss * ENNReal.ofReal (t - T₀) := by fun_prop
  have hm3 : Measurable fun t : Time => (Set.Ici T₀).indicator (fun _ => B₁) t :=
    measurable_const.indicator measurableSet_Ici
  have heval : ∫⁻ t, g t ∂(expSessionMeasure lam)
      = B₀ + R_boot * ENNReal.ofReal ((1 - Real.exp (-lam * T₀)) / lam)
        + C_ss * ENNReal.ofReal (Real.exp (-lam * T₀) / lam)
        + B₁ * ENNReal.ofReal (Real.exp (-lam * T₀)) := by
    change ∫⁻ t, (B₀ + R_boot * ENNReal.ofReal (min t T₀) + C_ss * ENNReal.ofReal (t - T₀)
      + (Set.Ici T₀).indicator (fun _ => B₁) t) ∂(expSessionMeasure lam) = _
    rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
      lintegral_min_expSessionMeasure hlam hT, lintegral_sub_expSessionMeasure hlam hT,
      lintegral_indicator measurableSet_Ici, setLIntegral_const, expSessionMeasure_Ici hlam hT]
  have hmain : alignedRenewalCost lam P world plays tStart c
      ≤ ENNReal.ofReal lam * B₀ + R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T₀))
        + (C_ss + ENNReal.ofReal lam * B₁) * ENNReal.ofReal (Real.exp (-lam * T₀)) := by
    rw [alignedRenewalCost_eq_lintegral_expected hlam hmeas]
    calc ENNReal.ofReal lam * ∫⁻ t, (∫⁻ ω, (world ω).alignedAccruedCost (plays ω) c (tStart ω) t ∂P)
            ∂(expSessionMeasure lam)
        ≤ ENNReal.ofReal lam * ∫⁻ t, g t ∂(expSessionMeasure lam) :=
          mul_le_mul_right (lintegral_expSessionMeasure_mono hpt) _
      _ = ENNReal.ofReal lam * B₀
            + ENNReal.ofReal lam * (R_boot * ENNReal.ofReal ((1 - Real.exp (-lam * T₀)) / lam))
            + ENNReal.ofReal lam * (C_ss * ENNReal.ofReal (Real.exp (-lam * T₀) / lam))
            + ENNReal.ofReal lam * (B₁ * ENNReal.ofReal (Real.exp (-lam * T₀))) := by
          rw [heval, mul_add, mul_add, mul_add]
      _ = ENNReal.ofReal lam * B₀ + R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T₀))
            + (C_ss + ENNReal.ofReal lam * B₁) * ENNReal.ofReal (Real.exp (-lam * T₀)) := by
          rw [mul_left_comm (ENNReal.ofReal lam) R_boot,
            mul_left_comm (ENNReal.ofReal lam) C_ss,
            ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le,
            mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne']
          ring
  refine ⟨hmain, hmain.trans ?_⟩
  have hexp1 : ENNReal.ofReal (1 - Real.exp (-lam * T₀))
      ≤ ENNReal.ofReal lam * ENNReal.ofReal T₀ := by
    rw [← ENNReal.ofReal_mul hlam.le]
    exact ENNReal.ofReal_le_ofReal (by simpa [neg_mul] using one_sub_exp_neg_le (lam * T₀))
  have hexp2 : ENNReal.ofReal (Real.exp (-lam * T₀)) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.mpr (by nlinarith))
  calc ENNReal.ofReal lam * B₀ + R_boot * ENNReal.ofReal (1 - Real.exp (-lam * T₀))
        + (C_ss + ENNReal.ofReal lam * B₁) * ENNReal.ofReal (Real.exp (-lam * T₀))
      ≤ ENNReal.ofReal lam * B₀ + R_boot * (ENNReal.ofReal lam * ENNReal.ofReal T₀)
        + (C_ss + ENNReal.ofReal lam * B₁) * 1 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_right hexp1 _)) (mul_le_mul_right hexp2 _)
    _ = C_ss + ENNReal.ofReal lam * (B₀ + R_boot * ENNReal.ofReal T₀ + B₁) := by ring

/-- **Two-phase aligned Poisson-restart bound from pure real rates.** Direct `ℝ`-valued wrapper
around `alignedRestartExpectedCost_le_of_expected_phases` for startup rate `C₀` on `(0, T₀]` and
steady-state rate `C₁` on `(T₀, ∞)`. -/
theorem alignedRestartExpectedCost_le_twoPhase [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {world : Ω → World H R} {tStart : Ω → Time}
    {σ : Solution H R Msg} {lookahead : ℕ+} {c : Weights} {lam T₀ C₀ C₁ : ℝ}
    (hlam : 0 < lam) (hT₀ : 0 ≤ T₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hboot : ∀ t, 0 < t → t ≤ T₀ →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C₀ * t))
    (hss : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω + T₀) s ∂P
        ≤ ENNReal.ofReal (C₁ * s)) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
        ≤ ENNReal.ofReal (C₀ * (1 - Real.exp (-lam * T₀)) + C₁ * Real.exp (-lam * T₀))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
        ≤ ENNReal.ofReal (C₁ + lam * (C₀ * T₀)) := by
  have h := alignedRestartExpectedCost_le_of_expected_phases hlam hT₀ hmeas
    (R_boot := ENNReal.ofReal C₀) (C_ss := ENNReal.ofReal C₁)
    (fun t ht htT => (hboot t ht htT).trans_eq (ENNReal.ofReal_mul hC₀))
    (fun s hs => (hss s hs).trans_eq (ENNReal.ofReal_mul hC₁))
  have h1e : 0 ≤ 1 - Real.exp (-lam * T₀) := by
    have : Real.exp (-lam * T₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩
  · rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul hC₁,
      ← ENNReal.ofReal_add (mul_nonneg hC₀ h1e) (mul_nonneg hC₁ (Real.exp_pos _).le)]
  · rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (mul_nonneg hlam.le hC₀),
      ← ENNReal.ofReal_add hC₁ (by positivity)]
    congr 1
    ring

/-- **Two-phase aligned-restart master cost decomposition.** During a startup warmup phase
`(0, T₀]` (e.g., fast 1-RTT clock bootstrap), the expected aligned cost accrues at startup rate
`C₀` (with optional intercept `B₀`); after `T₀`, the steady-state master decomposition holds at
shifted levels `L + δ` with steady-state rate `C₁ = E[shiftCost(δ)] + coupledObj(L) + e + o`
and boundary slack `B₁ = E * a + e' + o'`. Yields both the exact exponential-mixture bound and
the linear transient bound `C₁ + lam * (C₀ * T₀ + B₀ + B₁)`. -/
theorem alignedRestartExpectedCost_le_master_twoPhase [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    (L : Fin R → ℝ) (δ : Ω → Fin R → ℝ) (world : Ω → World H R) (tStart : Ω → Time)
    (σ : Solution H R Msg) (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ)
    {lam T₀ C₀ B₀ a e e' o o' : ℝ}
    (hlam : 0 < lam) (hT₀ : 0 ≤ T₀) (hC₀ : 0 ≤ C₀) (hB₀ : 0 ≤ B₀)
    (ha : 0 ≤ a) (he : 0 ≤ e) (he' : 0 ≤ e') (ho : 0 ≤ o) (ho' : 0 ≤ o')
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hboot : ∀ t, 0 < t → t ≤ T₀ →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal (C₀ * t + B₀))
    (hlat : ∀ ω, LatencyWithinFrom (world ω) (σ.plays (world ω) lookahead) (tStart ω + T₀)
      (fun r => L r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (htgt : ∀ ω n, tStart ω + T₀ ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ ω, ∀ s ≥ 0, alignedFrameSpan (world ω) (tStart ω + T₀) s ≤ ENNReal.ofReal (s + a))
    (hpertMeas : ∀ s, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
      (tStart ω + T₀) s) P)
    (hpert : ∀ s > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
      (tStart ω + T₀) s ∂P ≤ ENNReal.ofReal (e * s + e'))
    (hout : ∀ s > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
      (tStart ω + T₀) s ∂P ≤ ENNReal.ofReal (o * s + o'))
    (hint : ∀ r, Integrable (fun ω => δ ω r) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P) (hmean : ∀ r, ∫ ω, δ ω r ∂P = 0) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
        ≤ ENNReal.ofReal (lam * B₀ + C₀ * (1 - Real.exp (-lam * T₀))
          + ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L + e + o)
            + lam * ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L)
              * a + e' + o')) * Real.exp (-lam * T₀))
      ∧ alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
        ≤ ENNReal.ofReal ((∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L
          + e + o) + lam * (C₀ * T₀ + B₀
          + (∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L) * a
          + e' + o')) := by
  set base : Ω → ℝ := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L r + δ ω r)
    with hbase
  set E := ∫ ω, shiftCost c (δ ω) ∂P + coupledObj R c L_tgt (fun _ _ => 0) L with hE
  have hbase0 : ∀ ω, 0 ≤ base ω := fun ω => coupledObj_zero_nonneg c L_tgt _ (hlev ω)
  have hbint : Integrable base P := integrable_coupledObj_shift hR c L_tgt L hint hshift
  have hEint : ∫ ω, base ω ∂P = E := by
    rw [hbase, expected_frameCost_unbiased_split P hR c L_tgt L δ hint hshift hmean]
  have hE0 : 0 ≤ E := hEint ▸ integral_nonneg hbase0
  set C₁ : ℝ := E + e + o
  set B₁ : ℝ := E * a + e' + o'
  have hC₁ : 0 ≤ C₁ := by positivity
  have hB₁ : 0 ≤ B₁ := by positivity
  have hss : ∀ s > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω + T₀) s ∂P
        ≤ ENNReal.ofReal B₁ + ENNReal.ofReal C₁ * ENNReal.ofReal s := by
    intro s hs
    have hpath : ∀ ω,
        (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω + T₀) s
          ≤ ENNReal.ofReal (base ω * (s + a))
            + alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
                (tStart ω + T₀) s
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
                (tStart ω + T₀) s := by
      intro ω
      rw [alignedAccruedCost_eq, ENNReal.ofReal_mul (hbase0 ω)]
      refine add_le_add ((frameCost_aligned_le hR c (hlat ω) (hlev ω) (hη0 ω) (htgt ω) s).trans
        (add_le_add ?_ le_rfl)) le_rfl
      exact mul_le_mul_right (hspan ω s hs.le) _
    have hfirst : AEMeasurable (fun ω => ENNReal.ofReal (base ω * (s + a))) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hbint.aestronglyMeasurable.aemeasurable.mul_const _)
    calc ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω + T₀) s ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (base ω * (s + a))
            + alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
                (tStart ω + T₀) s
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
                (tStart ω + T₀) s) ∂P := lintegral_mono hpath
      _ = ∫⁻ ω, ENNReal.ofReal (base ω * (s + a)) ∂P
            + ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
                (tStart ω + T₀) s ∂P
            + ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
                (tStart ω + T₀) s ∂P := by
          rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal (base ω * (s + a))
              + alignedFrameAccrued (world ω) (fun n =>
                ENNReal.ofReal (framePerturb c (fun r => L r + δ ω r) L_tgt (η ω) n))
                (tStart ω + T₀) s)
              (hfirst.add (hpertMeas s)),
            lintegral_add_left' hfirst]
      _ ≤ ENNReal.ofReal (E * (s + a)) + ENNReal.ofReal (e * s + e')
            + ENNReal.ofReal (o * s + o') := by
          refine add_le_add (add_le_add (le_of_eq ?_) (hpert s hs)) (hout s hs)
          rw [← ofReal_integral_eq_lintegral_ofReal (hbint.mul_const _)
            (Eventually.of_forall fun ω => mul_nonneg (hbase0 ω) (by linarith)),
            integral_mul_const, hEint]
      _ = ENNReal.ofReal B₁ + ENNReal.ofReal C₁ * ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_add (mul_nonneg hE0 (by linarith)) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_add hB₁ (mul_nonneg hC₁ hs.le)]
          congr 1
          ring
  have hboot' : ∀ t, 0 < t → t ≤ T₀ →
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal B₀ + ENNReal.ofReal C₀ * ENNReal.ofReal t := fun t ht htT => by
    refine (hboot t ht htT).trans_eq ?_
    rw [add_comm, ENNReal.ofReal_add hB₀ (mul_nonneg hC₀ ht.le), ENNReal.ofReal_mul hC₀]
  have hres := alignedRenewalCost_le_of_expected_phases_intercept hlam hT₀ hmeas hboot' hss
  have h1e : 0 ≤ 1 - Real.exp (-lam * T₀) := by
    have : Real.exp (-lam * T₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  refine ⟨hres.1.trans_eq ?_, hres.2.trans_eq ?_⟩
  · rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add hC₁ (mul_nonneg hlam.le hB₁),
      ← ENNReal.ofReal_mul (add_nonneg hC₁ (mul_nonneg hlam.le hB₁)),
      ← ENNReal.ofReal_add (mul_nonneg hlam.le hB₀) (mul_nonneg hC₀ h1e),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hlam.le hB₀) (mul_nonneg hC₀ h1e))
        (mul_nonneg (add_nonneg hC₁ (mul_nonneg hlam.le hB₁)) (Real.exp_pos _).le)]
  · rw [← ENNReal.ofReal_mul hC₀,
      ← ENNReal.ofReal_add hB₀ (mul_nonneg hC₀ hT₀),
      ← ENNReal.ofReal_add (add_nonneg hB₀ (mul_nonneg hC₀ hT₀)) hB₁,
      ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add hC₁ (mul_nonneg hlam.le (by positivity))]
    congr 1
    ring

end AlignedMaster

/-! ## Random levels and Epoch-ERM master cost theorems -/

section EpochMaster

/-- **Integrability of randomly shifted `coupledObj`.** When the shift cost, the base `coupledObj`
at random levels `L ω`, and each linear cross term `shiftSlope c L_tgt (L ω) r * δ ω r` are
integrable, so is `coupledObj` at `L ω + δ ω`. -/
theorem integrable_coupledObj_random_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ r, Integrable (fun ω => shiftSlope c L_tgt (L ω) r * δ ω r) P) :
    Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r)) P := by
  simp_rw [coupledObj_shift_eq hR c L_tgt]
  exact (hshift.add hobj).add (integrable_finsetSum Finset.univ fun r _ => hcross r)

/-- **Unbiased shift split for random levels.** Generalizes `expected_frameCost_unbiased_split`
to random levels `L : Ω → Fin R → ℝ` whenever every cross term `shiftSlope c L_tgt (L ω) r * δ ω r`
has expectation zero (e.g., when `δ` has mean zero and is independent of `L`). -/
theorem expected_coupledObj_random_shift_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (hR : 0 < R) (c : Weights) (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ)
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ r, Integrable (fun ω => shiftSlope c L_tgt (L ω) r * δ ω r) P)
    (hzero : ∀ r, ∫ ω, shiftSlope c L_tgt (L ω) r * δ ω r ∂P = 0) :
    ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r) ∂P
      = ∫ ω, shiftCost c (δ ω) ∂P + ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L ω) ∂P := by
  simp_rw [coupledObj_shift_eq hR c L_tgt]
  rw [integral_add (f := fun ω => shiftCost c (δ ω)
        + coupledObj R c L_tgt (fun _ _ => 0) (L ω))
      (hshift.add hobj) (integrable_finsetSum Finset.univ fun r _ => hcross r),
    integral_add (f := fun ω => shiftCost c (δ ω)) hshift hobj,
    integral_finsetSum Finset.univ fun r _ => hcross r]
  simp [hzero]

/-- If `shiftSlope c L_tgt (L ω) r` and `δ ω r` are independent and `E[δ r] = 0`, then their
product has expectation zero. -/
theorem integral_shiftSlope_mul_eq_zero_of_indep {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Weights) (L_tgt : ℝ) (L δ : Ω → Fin R → ℝ) (r : Fin R)
    (hind : IndepFun (fun ω => shiftSlope c L_tgt (L ω) r) (fun ω => δ ω r) P)
    (hs : AEMeasurable (fun ω => shiftSlope c L_tgt (L ω) r) P)
    (hδ : AEMeasurable (fun ω => δ ω r) P)
    (hmean : ∫ ω, δ ω r ∂P = 0) :
    ∫ ω, shiftSlope c L_tgt (L ω) r * δ ω r ∂P = 0 := by
  have _ : IsProbabilityMeasure (P.map fun ω => shiftSlope c L_tgt (L ω) r) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hs MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map fun ω => δ ω r) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hδ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hprod : P.map (fun ω => (shiftSlope c L_tgt (L ω) r, δ ω r))
      = (P.map fun ω => shiftSlope c L_tgt (L ω) r).prod (P.map fun ω => δ ω r) :=
    hind.map_prod_eq_prod_map_map hs hδ
  have h1 : ∫ p : ℝ × ℝ, id p.1 * id p.2
        ∂(P.map fun ω => (shiftSlope c L_tgt (L ω) r, δ ω r))
      = ∫ ω, shiftSlope c L_tgt (L ω) r * δ ω r ∂P :=
    integral_map (hs.prodMk hδ) (by fun_prop)
  have h2 : ∫ y : ℝ, id y ∂(P.map fun ω => δ ω r) = ∫ ω, δ ω r ∂P :=
    integral_map hδ (by fun_prop)
  rw [← h1, hprod, integral_prod_mul, h2, hmean, mul_zero]

/-- **Random-level master expected cost theorem.** Generalizes `expectedCost_le_master` from a
frozen constant level `L` to a random level vector `L : Ω → Fin R → ℝ` and random output rate
`o : Ω → ℝ` (such as the ERM missed-sample rate `D(L ω)`), whenever the linear cross terms
`shiftSlope(L) r * δ r` have expectation zero. -/
theorem expectedCost_le_of_random_level {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    (L δ : Ω → Fin R → ℝ) (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ)
    (η : Ω → Fin R → ℕ → ℝ) (o : Ω → ℝ) {e : ℝ} (he : 0 ≤ e) (ho0 : ∀ ω, 0 ≤ o ω)
    (hlat : ∀ ω, LatencyWithin (world ω) (plays ω) (fun r => L ω r + δ ω r) (η ω))
    (hlev : ∀ ω r, 0 ≤ L ω r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (htgt : ∀ ω n, (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∃ a : ℝ, ∀ T ≥ 0, frameSpan (world ω) T ≤ ENNReal.ofReal (T + a))
    (hpert : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ T ≥ 0, (world ω).accruedFrames (fun n =>
      ENNReal.ofReal (framePerturb c (fun r => L ω r + δ ω r) L_tgt (η ω) n)) T
        ≤ ENNReal.ofReal (e * T + B))
    (hout : ∀ᵐ ω ∂P, ∃ B : ℝ, ∀ T ≥ 0, outputAccrued (world ω) (plays ω) c T
      ≤ ENNReal.ofReal (o ω * T + B))
    (hobj : Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) P)
    (ho_int : Integrable o P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ r, Integrable (fun ω => shiftSlope c L_tgt (L ω) r * δ ω r) P)
    (hzero : ∀ r, ∫ ω, shiftSlope c L_tgt (L ω) r * δ ω r ∂P = 0) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P
        + ∫ ω, (coupledObj R c L_tgt (fun _ _ => 0) (L ω) + o ω) ∂P + e) := by
  set base : Ω → ℝ := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (fun r => L ω r + δ ω r)
    with hbase
  have hbase0 : ∀ ω, 0 ≤ base ω := fun ω => coupledObj_zero_nonneg c L_tgt _ (hlev ω)
  have hpath : ∀ᵐ ω ∂P, (world ω).cost (plays ω) c ≤ ENNReal.ofReal (base ω + o ω + e) := by
    filter_upwards [hspan, hpert, hout] with ω ⟨a, ha⟩ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    refine cost_le_of_accrued_le (B := base ω * max a 0 + max B₁ 0 + max B₂ 0) (T₀ := 0) _ _ _
      fun T hT => ?_
    rw [accruedCost_eq]
    have hframe := frameCost_accrued_le hR c (hlat ω) (hlev ω) (hη0 ω) (htgt ω) T
    have hs : frameSpan (world ω) T ≤ ENNReal.ofReal (T + max a 0) :=
      (ha T hT).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left a 0]))
    have hp : (world ω).accruedFrames (fun n =>
        ENNReal.ofReal (framePerturb c (fun r => L ω r + δ ω r) L_tgt (η ω) n)) T
          ≤ ENNReal.ofReal (e * T + max B₁ 0) :=
      (hB₁ T hT).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₁ 0]))
    have ho' : outputAccrued (world ω) (plays ω) c T ≤ ENNReal.ofReal (o ω * T + max B₂ 0) :=
      (hB₂ T hT).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₂ 0]))
    have hTa : 0 ≤ T + max a 0 := add_nonneg hT (le_max_right a 0)
    calc _ ≤ ENNReal.ofReal (base ω) * frameSpan (world ω) T
          + (world ω).accruedFrames (fun n =>
            ENNReal.ofReal (framePerturb c (fun r => L ω r + δ ω r) L_tgt (η ω) n)) T
          + outputAccrued (world ω) (plays ω) c T := add_le_add hframe le_rfl
      _ ≤ ENNReal.ofReal (base ω) * ENNReal.ofReal (T + max a 0)
          + ENNReal.ofReal (e * T + max B₁ 0) + ENNReal.ofReal (o ω * T + max B₂ 0) := by
          gcongr
      _ = ENNReal.ofReal ((base ω + o ω + e) * T
            + (base ω * max a 0 + max B₁ 0 + max B₂ 0)) := by
          rw [← ENNReal.ofReal_mul (hbase0 ω),
            ← ENNReal.ofReal_add (mul_nonneg (hbase0 ω) hTa)
              (add_nonneg (mul_nonneg he hT) (le_max_right B₁ 0)),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hbase0 ω) hTa)
              (add_nonneg (mul_nonneg he hT) (le_max_right B₁ 0)))
              (add_nonneg (mul_nonneg (ho0 ω) hT) (le_max_right B₂ 0))]
          congr 1
          ring
  have hbint : Integrable base P :=
    integrable_coupledObj_random_shift hR c L_tgt L δ hobj hshift hcross
  calc ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (base ω + o ω + e) ∂P := lintegral_mono_ae hpath
    _ = ENNReal.ofReal (∫ ω, (base ω + o ω + e) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hbint.add ho_int).add (integrable_const e))
          (Eventually.of_forall fun ω => add_nonneg (add_nonneg (hbase0 ω) (ho0 ω)) he)).symm
    _ = ENNReal.ofReal (∫ ω, shiftCost c (δ ω) ∂P
          + ∫ ω, (coupledObj R c L_tgt (fun _ _ => 0) (L ω) + o ω) ∂P + e) := by
        rw [integral_add (f := fun ω => base ω + o ω) (hbint.add ho_int) (integrable_const e),
          integral_add (f := base) hbint ho_int,
          integral_add (f := fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L ω)) hobj ho_int,
          hbase, expected_coupledObj_random_shift_eq P hR c L_tgt L δ hobj hshift hcross hzero]
        simp [add_assoc]

/-- Index of the epoch of duration `W` starting at `t₀` containing time `t`:
`⌊(t - t₀) / W⌋₊`. -/
def epochOf (t₀ W t : ℝ) : ℕ := ⌊(t - t₀) / W⌋₊

/-- For `W > 0` and `t₀ ≤ t`, `t` lies in epoch `e = epochOf t₀ W t`, i.e.,
`t₀ + e * W ≤ t < t₀ + (e + 1) * W`. -/
theorem epochOf_bounds {t₀ W t : ℝ} (hW : 0 < W) (ht : t₀ ≤ t) :
    t₀ + (epochOf t₀ W t : ℝ) * W ≤ t ∧ t < t₀ + ((epochOf t₀ W t + 1 : ℕ) : ℝ) * W := by
  have hnn : 0 ≤ (t - t₀) / W := div_nonneg (sub_nonneg.2 ht) hW.le
  have h1 : (epochOf t₀ W t : ℝ) ≤ (t - t₀) / W := Nat.floor_le hnn
  have h2 : (t - t₀) / W < (epochOf t₀ W t : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hW] at h1
  rw [div_lt_iff₀ hW] at h2
  push_cast
  constructor <;> linarith

/-- Characterization of `epochOf`: for `W > 0`, `t` lies in `[t₀ + e * W, t₀ + (e + 1) * W)`
if and only if `t₀ ≤ t` and `epochOf t₀ W t = e`. -/
theorem epochOf_eq_iff {t₀ W t : ℝ} (hW : 0 < W) (e : ℕ) :
    (t₀ + (e : ℝ) * W ≤ t ∧ t < t₀ + ((e + 1 : ℕ) : ℝ) * W)
      ↔ (t₀ ≤ t ∧ epochOf t₀ W t = e) := by
  constructor
  · rintro ⟨h1, h2⟩
    have ht : t₀ ≤ t := by nlinarith [Nat.cast_nonneg (α := ℝ) e]
    refine ⟨ht, ?_⟩
    unfold epochOf
    rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.2 ht) hW.le)]
    push_cast at h2
    exact ⟨(le_div_iff₀ hW).2 (by linarith), (div_lt_iff₀ hW).2 (by linarith)⟩
  · rintro ⟨ht, rfl⟩
    exact epochOf_bounds hW ht

/-- Every frame captured in epoch `e`, i.e., `[t₀ + e * W, t₀ + (e + 1) * W)`, is played by every
speaker `r` with latency within `η r n` of the epoch level `L_ep e r`. -/
def EpochLatencyWithin (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (t₀ W : ℝ) (L_ep : ℕ → Fin R → ℝ) (η : Fin R → ℕ → ℝ) : Prop :=
  ∀ (e n : ℕ) (r : Fin R) (l : ℝ),
    t₀ + (e : ℝ) * W ≤ w.source.capture n →
    w.source.capture n < t₀ + ((e + 1 : ℕ) : ℝ) * W →
    w.latency plays r n = some l →
    |l - L_ep e r| ≤ η r n

private theorem tsum_finset_sum_ennreal {ι α : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    (∑' a, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑' a, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [tsum_add, ih]

private theorem lintegral_finset_sum_aemeas {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left' (hf i (Finset.mem_insert_self i s)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem ite_interval_eq_sum_epochs {t₀ W t : ℝ} {M : ℕ} (hW : 0 < W)
    (hM : t ≤ (M : ℝ) * W) (g : ℕ → ℝ≥0∞) (x : ℝ) :
    (if t₀ ≤ x ∧ x < t₀ + t then g (epochOf t₀ W x) else 0)
      = ∑ e ∈ Finset.range M,
          if t₀ + (e : ℝ) * W ≤ x ∧ x < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W)
          then g e else 0 := by
  have hcond : ∀ e : ℕ,
      (t₀ + (e : ℝ) * W ≤ x ∧ x < t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W))
        ↔ (t₀ ≤ x ∧ x < t₀ + t ∧ epochOf t₀ W x = e) := fun e => by
    have hmin : t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W)
        = min (t₀ + ((e + 1 : ℕ) : ℝ) * W) (t₀ + t) := by
      rw [add_min]
      congr 1 <;> [push_cast; skip] <;> ring
    rw [hmin, lt_min_iff, ← and_assoc, epochOf_eq_iff hW e]
    tauto
  by_cases hx : t₀ ≤ x ∧ x < t₀ + t
  · rw [ite_eq_left hx]
    have hltM : epochOf t₀ W x < M := by
      unfold epochOf
      rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 hx.1) hW.le), div_lt_iff₀ hW]
      linarith
    rw [Finset.sum_eq_single (epochOf t₀ W x)]
    · rw [ite_eq_left ((hcond _).2 ⟨hx.1, hx.2, rfl⟩)]
    · intro e _ hne
      exact ite_eq_right fun h => hne ((hcond e).1 h).2.2.symm
    · intro hmem
      exact absurd (Finset.mem_range.2 hltM) hmem
  · rw [ite_eq_right hx]
    symm
    refine Finset.sum_eq_zero fun e _ => ite_eq_right fun h => ?_
    have h' := (hcond e).1 h
    exact hx ⟨h'.1, h'.2.1⟩

/-- Exact partition of `alignedOutputAccrued` over epochs `e ∈ Finset.range M` whenever
`t ≤ M * W`. -/
theorem alignedOutputAccrued_eq_sum_epochs (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) {t₀ W t : ℝ} {M : ℕ} (hW : 0 < W) (hM : t ≤ (M : ℝ) * W) :
    alignedOutputAccrued w plays c t₀ t
      = ∑ e ∈ Finset.range M,
          alignedOutputAccrued w plays c (t₀ + (e : ℝ) * W) (min W (t - (e : ℝ) * W)) := by
  have hO : ∀ cost : Fin R → ℕ → ℝ≥0∞,
      w.accruedOutputs (w.outputsFrom t₀ cost) (t₀ + t)
        = ∑ e ∈ Finset.range M,
            w.accruedOutputs (w.outputsFrom (t₀ + (e : ℝ) * W) cost)
              (t₀ + (e : ℝ) * W + min W (t - (e : ℝ) * W)) := fun cost => by
    unfold World.accruedOutputs World.outputsFrom
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← tsum_finset_sum_ennreal]
    refine tsum_congr fun k => ?_
    have hterm : (if (w.speaker r).out k < t₀ + t then
          if t₀ ≤ (w.speaker r).out k then cost r k else 0 else 0)
        = if t₀ ≤ (w.speaker r).out k ∧ (w.speaker r).out k < t₀ + t then cost r k else 0 := by
      split_ifs <;> tauto
    rw [hterm, ite_interval_eq_sum_epochs hW hM (fun _ => cost r k)]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> tauto
  unfold alignedOutputAccrued
  rw [hO, hO, hO, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- **Exact finite-horizon epoch decomposition (`epochAccrued_le`).** When frames in epoch `e`
(`[t₀ + e * W, t₀ + (e + 1) * W)`) play within `η` of `L_ep e + δ`, the aligned accrued cost
over `[t₀, t₀ + t)` (for any `t ≤ M * W`) decomposes into the sum over epochs `e < M` of
`coupledObj(L_ep e + δ)` weighted by each epoch's capture span, plus the aligned accrued
`framePerturb` and `alignedOutputAccrued`. -/
theorem epochAccrued_le (hR : 0 < R) (c : Weights) {w : World H R}
    {plays : Fin R → ℕ → Option ℝ} {L_tgt t₀ W t : ℝ} {M : ℕ}
    (hW : 0 < W) (hM : t ≤ (M : ℝ) * W)
    (L_ep : ℕ → Fin R → ℝ) (δ : Fin R → ℝ) (η : Fin R → ℕ → ℝ)
    (hlat : EpochLatencyWithin w plays t₀ W (fun e r => L_ep e r + δ r) η)
    (hlev : ∀ e < M, ∀ r, 0 ≤ L_ep e r + δ r) (hη0 : ∀ r n, 0 ≤ η r n)
    (htgt : ∀ n, t₀ ≤ w.source.capture n → w.target n = L_tgt) :
    w.alignedAccruedCost plays c t₀ t
      ≤ (∑ e ∈ Finset.range M,
          ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep e r + δ r))
            * alignedFrameSpan w (t₀ + (e : ℝ) * W) (min W (t - (e : ℝ) * W)))
        + alignedFrameAccrued w
            (fun n => ENNReal.ofReal (framePerturb c
              (fun r => L_ep (epochOf t₀ W (w.source.capture n)) r + δ r) L_tgt η n)) t₀ t
        + alignedOutputAccrued w plays c t₀ t := by
  rw [alignedAccruedCost_eq]
  refine add_le_add ?_ le_rfl
  set base : ℕ → ℝ≥0∞ := fun e =>
    ENNReal.ofReal (coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep e r + δ r))
  have hframe_le :
      (c.sync : ℝ≥0∞) * alignedFrameAccrued w (w.syncCost plays) t₀ t
        + c.latency * alignedFrameAccrued w (w.latencyCost plays) t₀ t
        + c.tracking * alignedFrameAccrued w (w.trackingCost plays) t₀ t
      ≤ alignedFrameAccrued w (fun n => base (epochOf t₀ W (w.source.capture n))) t₀ t
        + alignedFrameAccrued w
            (fun n => ENNReal.ofReal (framePerturb c
              (fun r => L_ep (epochOf t₀ W (w.source.capture n)) r + δ r) L_tgt η n)) t₀ t := by
    unfold alignedFrameAccrued
    rw [← accruedFrames_const_mul, ← accruedFrames_const_mul, ← accruedFrames_const_mul,
      ← framesFrom_const_mul, ← framesFrom_const_mul, ← framesFrom_const_mul,
      ← accruedFrames_add, ← framesFrom_add, ← accruedFrames_add, ← framesFrom_add,
      ← accruedFrames_add, ← framesFrom_add]
    unfold World.accruedFrames World.framesFrom
    refine tsum_le_tsum fun n => ?_
    by_cases hlt : w.source.capture n < t₀ + t
    · by_cases hge : t₀ ≤ w.source.capture n
      · simp only [hlt, hge, ↓reduceIte]
        have heb := epochOf_bounds hW hge
        have heM : epochOf t₀ W (w.source.capture n) < M := by
          unfold epochOf
          rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 hge) hW.le), div_lt_iff₀ hW]
          linarith
        have hfc := frameCost_le_of_frame hR c
          (L := fun r => L_ep (epochOf t₀ W (w.source.capture n)) r + δ r) (L_tgt := L_tgt)
          (fun r l hl => hlat _ n r l heb.1 heb.2 hl) (hlev _ heM)
          (fun r => hη0 r n) (htgt n hge)
        exact mul_le_mul_left hfc _
      · simp [hlt, hge]
    · simp [hlt]
  refine hframe_le.trans (add_le_add (le_of_eq ?_) le_rfl)
  unfold alignedFrameSpan alignedFrameAccrued World.accruedFrames World.framesFrom
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_finset_sum_ennreal]
  refine tsum_congr fun n => ?_
  set dt := ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
  have hlhs : (if w.source.capture n < t₀ + t then
        (if t₀ ≤ w.source.capture n then base (epochOf t₀ W (w.source.capture n)) else 0) * dt
      else 0)
      = if t₀ ≤ w.source.capture n ∧ w.source.capture n < t₀ + t
        then base (epochOf t₀ W (w.source.capture n)) * dt else 0 := by
    split_ifs <;> simp_all
  rw [hlhs, ite_interval_eq_sum_epochs hW hM (fun e => base e * dt)]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp_all [base, dt]

/-- **Long-run cost upper bound from aligned epoch-grid rates.** If finitely much accrues before
`t₀` and along whole epoch multiples `(M + 1) * W` the aligned accrued cost eventually grows at
rate at most `K + ε` for every `ε > 0`, then `w.cost plays c ≤ ENNReal.ofReal K`. -/
theorem cost_le_of_aligned_epoch_rate (w : World H R) (plays : Fin R → ℕ → Option ℝ)
    (c : Weights) {t₀ W K : ℝ} (hW : 0 < W) (hK : 0 ≤ K)
    (hfin : w.accruedCost plays c t₀ ≠ ⊤)
    (hrate : ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      w.alignedAccruedCost plays c t₀ (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal ((K + ε) * (((M + 1 : ℕ) : ℝ) * W))) :
    w.cost plays c ≤ ENNReal.ofReal K := by
  have hstep : ∀ ε > 0, w.cost plays c ≤ ENNReal.ofReal (K + ε) := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hrate ε hε)
    set B₀ : ℝ := (w.accruedCost plays c t₀).toReal
    have hB₀_eq : w.accruedCost plays c t₀ = ENNReal.ofReal B₀ :=
      (ENNReal.ofReal_toReal hfin).symm
    have hB₀_nn : 0 ≤ B₀ := ENNReal.toReal_nonneg
    refine cost_le_of_accrued_le (K := K + ε) (B := B₀ + (K + ε) * (W - t₀))
      (T₀ := max (t₀ + ((M₀ + 1 : ℕ) : ℝ) * W) (max t₀ 0)) w plays c fun T hT => ?_
    have hT1 : t₀ + ((M₀ + 1 : ℕ) : ℝ) * W ≤ T := le_trans (le_max_left _ _) hT
    have ht0 : t₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
    set M : ℕ := ⌊(T - t₀) / W⌋₊
    have hMge : M₀ ≤ M := by
      have hdiv : ((M₀ + 1 : ℕ) : ℝ) ≤ (T - t₀) / W := (le_div_iff₀ hW).2 (by linarith)
      exact le_trans (Nat.le_succ M₀) (Nat.le_floor hdiv)
    have hMlo : (M : ℝ) * W ≤ T - t₀ := by
      have := Nat.floor_le (div_nonneg (sub_nonneg.2 ht0) hW.le)
      exact (le_div_iff₀ hW).1 this
    have hMhi : T < t₀ + ((M + 1 : ℕ) : ℝ) * W := by
      have := Nat.lt_floor_add_one ((T - t₀) / W)
      rw [div_lt_iff₀ hW] at this
      push_cast
      linarith
    have hMW_nn : 0 ≤ ((M + 1 : ℕ) : ℝ) * W := by positivity
    calc w.accruedCost plays c T
        ≤ w.accruedCost plays c (t₀ + ((M + 1 : ℕ) : ℝ) * W) :=
          w.accruedCost_monotone plays c hMhi.le
      _ = w.accruedCost plays c t₀ + w.alignedAccruedCost plays c t₀ (((M + 1 : ℕ) : ℝ) * W) :=
          (w.accruedCost_add_alignedAccruedCost plays c hMW_nn).symm
      _ ≤ ENNReal.ofReal B₀ + ENNReal.ofReal ((K + ε) * (((M + 1 : ℕ) : ℝ) * W)) := by
          rw [hB₀_eq]
          exact add_le_add le_rfl (hM₀ M hMge)
      _ = ENNReal.ofReal (B₀ + (K + ε) * (((M + 1 : ℕ) : ℝ) * W)) :=
          (ENNReal.ofReal_add hB₀_nn (mul_nonneg (by linarith) hMW_nn)).symm
      _ ≤ ENNReal.ofReal ((K + ε) * T + (B₀ + (K + ε) * (W - t₀))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hMW_le : ((M + 1 : ℕ) : ℝ) * W ≤ T + (W - t₀) := by
            push_cast
            linarith
          nlinarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (K + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal K)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := K)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' hlim fun n => hstep _ (by positivity)

private theorem sum_min_epoch_lengths_floor {W t : ℝ} (hW : 0 < W) (ht : 0 ≤ t) :
    ∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), min W (t - (e : ℝ) * W) = t := by
  set N := ⌊t / W⌋₊
  have hle : (N : ℝ) * W ≤ t := (le_div_iff₀ hW).1 (Nat.floor_le (div_nonneg ht hW.le))
  have hlt : t < ((N : ℝ) + 1) * W := (div_lt_iff₀ hW).1 (Nat.lt_floor_add_one (t / W))
  rw [Finset.sum_range_succ]
  have hprev : ∑ e ∈ Finset.range N, min W (t - (e : ℝ) * W) = (N : ℝ) * W := by
    have hcongr : ∀ e ∈ Finset.range N, min W (t - (e : ℝ) * W) = W := fun e he => by
      have heN : ((e + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 he)
      push_cast at heN
      exact min_eq_left (by nlinarith)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hprev, min_eq_right (by linarith)]
  ring

/-- **Epoch-ERM long-run expected cost master theorem (`expectedCost_le_of_epoch_avg`).**
Generalizes `expectedCost_le_master` to epoch-varying random levels `L_ep : Ω → ℕ → Fin R → ℝ`
and per-epoch output rates `o_ep : Ω → ℕ → ℝ` (e.g., `J_coded(L_ep ω e)` from Epoch ERM) over
epochs of duration `W > 0` starting at `tStart ω`. If `E[shiftCost(δ)] ≤ S_asym`, the long-run
average of `E[coupledObj(L_ep e)] + E[o_ep e]` is at most `B`, the pathwise Cesàro averages
converge a.s. with an integrable dominating bound, and frame perturbations accrue at rate at
most `e_rate`, then `∫⁻ ω, cost ≤ ENNReal.ofReal ((1 + a_ep / W) * (S_asym + B) + e_rate)`
(which simplifies to `ENNReal.ofReal (S_asym + B + e_rate)` when `a_ep = 0`). -/
theorem expectedCost_le_of_epoch_avg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ) {W : ℝ} (hW : 0 < W)
    (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) {S_asym B e_rate a_ep : ℝ}
    (he : 0 ≤ e_rate) (ha : 0 ≤ a_ep)
    (hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤)
    (hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep))
    (hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
      alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁))
    (hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
      alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂))
    (hobj : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (ho_int : ∀ e, Integrable (fun ω => o_ep ω e) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ e r, Integrable (fun ω => shiftSlope c L_tgt (L_ep ω e) r * δ ω r) P)
    (hzero : ∀ e r, ∫ ω, shiftSlope c L_tgt (L_ep ω e) r * δ ω r ∂P = 0)
    (hS_le : ∫ ω, shiftCost c (δ ω) ∂P ≤ S_asym)
    (hB_le : ∀ᶠ M : ℕ in atTop, ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P) ≤ B)
    (hdom : ∃ D : Ω → ℝ, Integrable D P ∧ ∀ M : ℕ, ∀ᵐ ω ∂P,
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
          + o_ep ω e) ≤ D ω)
    (hconv : ∃ K : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun M : ℕ =>
      ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
        ((1 + a_ep / W)
          * coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
          + o_ep ω e)) atTop (𝓝 (K ω))) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W) * (S_asym + B) + e_rate) := by
  set base : Ω → ℕ → ℝ := fun ω e =>
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
  set avg : ℕ → Ω → ℝ := fun M ω =>
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), ((1 + a_ep / W) * base ω e + o_ep ω e)
  have hbase0 : ∀ ω e, 0 ≤ base ω e := fun ω e => coupledObj_zero_nonneg c L_tgt _ (hlev ω e)
  have havg0 : ∀ M ω, 0 ≤ avg M ω := fun M ω =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
      add_nonneg (mul_nonneg (by positivity) (hbase0 ω e)) (ho0 ω e))
  obtain ⟨D, hD_int, hD_bound⟩ := hdom
  obtain ⟨K, hK_lim⟩ := hconv
  have hK0 : ∀ᵐ ω ∂P, 0 ≤ K ω := by
    filter_upwards [hK_lim] with ω hω
    exact ge_of_tendsto' hω fun M => havg0 M ω
  have hpath : ∀ᵐ ω ∂P, (world ω).cost (plays ω) c ≤ ENNReal.ofReal (K ω + e_rate) := by
    filter_upwards [hfin, hlat, hspan, hpert, hout, hK_lim, hK0] with
        ω hωfin hωlat hωspan ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hωlim hωK0
    refine cost_le_of_aligned_epoch_rate (world ω) (plays ω) c hW
      (add_nonneg hωK0 he) hωfin fun ε hε => ?_
    have hev1 : ∀ᶠ M : ℕ in atTop, avg M ω ≤ K ω + ε / 3 := by
      have := hωlim.eventually (ge_mem_nhds (show K ω < K ω + ε / 3 by linarith))
      exact this
    have hB1lim : Tendsto (fun M : ℕ => max B₁ 0 / (((M + 1 : ℕ) : ℝ) * W)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (max B₁ 0 / W) * (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max B₁ 0 / W)
      refine h1.congr fun M => ?_
      push_cast; field_simp [hW.ne']
    have hB2lim : Tendsto (fun M : ℕ => max B₂ 0 / (((M + 1 : ℕ) : ℝ) * W)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (max B₂ 0 / W) * (1 / ((M : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (max B₂ 0 / W)
      refine h1.congr fun M => ?_
      push_cast; field_simp [hW.ne']
    have hev2 := hB1lim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))
    have hev3 := hB2lim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))
    filter_upwards [hev1, hev2, hev3] with M hM1 hM2 hM3
    set T_M : ℝ := ((M + 1 : ℕ) : ℝ) * W
    have hTM_pos : 0 < T_M := by positivity
    have hepoch := epochAccrued_le hR c hW (le_rfl : T_M ≤ ((M + 1 : ℕ) : ℝ) * W)
      (L_ep ω) (δ ω) (η ω) hωlat (fun e _ => hlev ω e) (hη0 ω) (htgt ω)
    have hsum_ep :
        ∑ e ∈ Finset.range (M + 1),
          ENNReal.ofReal (base ω e)
            * alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) (min W (T_M - (e : ℝ) * W))
        ≤ ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base ω e * (W + a_ep)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hbase0 ω e) (by positivity)]
      refine Finset.sum_le_sum fun e he => ?_
      have heM : ((e + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 he)
      have hminW : min W (T_M - (e : ℝ) * W) = W := by
        apply min_eq_left
        dsimp only [T_M]
        push_cast at heM ⊢
        nlinarith
      rw [hminW, ENNReal.ofReal_mul (hbase0 ω e)]
      exact mul_le_mul_right (hωspan e) _
    have hp : alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) T_M
        ≤ ENNReal.ofReal (e_rate * T_M + max B₁ 0) :=
      (hB₁ M).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₁ 0]))
    have ho' : alignedOutputAccrued (world ω) (plays ω) c (tStart ω) T_M
        ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0) :=
      (hB₂ M).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left B₂ 0]))
    have hs1_nn : 0 ≤ ∑ e ∈ Finset.range (M + 1), base ω e * (W + a_ep) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (hbase0 ω e) (by positivity)
    have hs2_nn : 0 ≤ e_rate * T_M + max B₁ 0 :=
      add_nonneg (mul_nonneg he hTM_pos.le) (le_max_right _ _)
    have hs3_nn : 0 ≤ W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0 :=
      add_nonneg (mul_nonneg hW.le (Finset.sum_nonneg fun e _ => ho0 ω e)) (le_max_right _ _)
    calc (world ω).alignedAccruedCost (plays ω) c (tStart ω) T_M
        ≤ ENNReal.ofReal (∑ e ∈ Finset.range (M + 1), base ω e * (W + a_ep))
            + ENNReal.ofReal (e_rate * T_M + max B₁ 0)
            + ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0) :=
          hepoch.trans (add_le_add (add_le_add hsum_ep hp) ho')
      _ = ENNReal.ofReal ((∑ e ∈ Finset.range (M + 1), base ω e * (W + a_ep))
            + (e_rate * T_M + max B₁ 0)
            + (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + max B₂ 0)) := by
          rw [← ENNReal.ofReal_add hs1_nn hs2_nn,
            ← ENNReal.ofReal_add (add_nonneg hs1_nn hs2_nn) hs3_nn]
      _ ≤ ENNReal.ofReal ((K ω + e_rate + ε) * T_M) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have havg_eq : (∑ e ∈ Finset.range (M + 1), base ω e * (W + a_ep))
              + W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) = avg M ω * T_M := by
            have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            dsimp only [avg, T_M]
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            have hterm : ∑ e ∈ Finset.range (M + 1), (base ω e * (W + a_ep) + W * o_ep ω e)
                = W * ∑ e ∈ Finset.range (M + 1), ((1 + a_ep / W) * base ω e + o_ep ω e) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              field_simp [hW.ne']
            rw [hterm]
            field_simp [hM1]
          have hB1' : max B₁ 0 ≤ (ε / 3) * T_M := (div_le_iff₀ hTM_pos).1 hM2
          have hB2' : max B₂ 0 ≤ (ε / 3) * T_M := (div_le_iff₀ hTM_pos).1 hM3
          nlinarith
  have hbase_int : ∀ e, Integrable (fun ω => base ω e) P := fun e =>
    integrable_coupledObj_random_shift hR c L_tgt (fun ω => L_ep ω e) δ (hobj e) hshift (hcross e)
  have havg_int : ∀ M, Integrable (avg M) P := fun M =>
    (integrable_finsetSum (Finset.range (M + 1)) fun e _ =>
      ((hbase_int e).const_mul (1 + a_ep / W)).add (ho_int e)).const_mul _
  have havg_meas : ∀ M, AEStronglyMeasurable (avg M) P := fun M =>
    (havg_int M).aestronglyMeasurable
  have hnorm_bound : ∀ M, ∀ᵐ ω ∂P, ‖avg M ω‖ ≤ D ω := fun M => by
    filter_upwards [hD_bound M] with ω hω
    rw [Real.norm_of_nonneg (havg0 M ω)]
    exact hω
  have hint_lim : Tendsto (fun M => ∫ ω, avg M ω ∂P) atTop (𝓝 (∫ ω, K ω ∂P)) :=
    tendsto_integral_of_dominated_convergence D havg_meas hD_int hnorm_bound hK_lim
  have hK_int : Integrable K P := by
    have hK_meas : AEStronglyMeasurable K P :=
      aestronglyMeasurable_of_tendsto_ae atTop havg_meas hK_lim
    refine hD_int.mono' hK_meas ?_
    filter_upwards [ae_all_iff.2 hnorm_bound, hK_lim] with ω hωb hωl
    exact le_of_tendsto (hωl.norm) (Eventually.of_forall hωb)
  have havg_le : ∀ᶠ M : ℕ in atTop, ∫ ω, avg M ω ∂P ≤ (1 + a_ep / W) * (S_asym + B) := by
    filter_upwards [hB_le] with M hMB
    have heval : ∫ ω, avg M ω ∂P
        = ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
            ((1 + a_ep / W) * (∫ ω, shiftCost c (δ ω) ∂P
              + ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P)
              + ∫ ω, o_ep ω e ∂P) := by
      dsimp only [avg]
      rw [integral_const_mul,
        integral_finsetSum (f := fun e ω => (1 + a_ep / W) * base ω e + o_ep ω e)
          (Finset.range (M + 1)) fun e _ =>
            ((hbase_int e).const_mul (1 + a_ep / W)).add (ho_int e)]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_add (f := fun ω => (1 + a_ep / W) * base ω e)
          ((hbase_int e).const_mul _) (ho_int e), integral_const_mul,
        expected_coupledObj_random_shift_eq P hR c L_tgt (fun ω => L_ep ω e) δ
          (hobj e) hshift (hcross e) (hzero e)]
    rw [heval]
    have h1a : 1 ≤ 1 + a_ep / W := by
      have : 0 ≤ a_ep / W := div_nonneg ha hW.le
      linarith
    have hterm : ∀ e ∈ Finset.range (M + 1),
        (1 + a_ep / W) * (∫ ω, shiftCost c (δ ω) ∂P
          + ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P) + ∫ ω, o_ep ω e ∂P
        ≤ (1 + a_ep / W) * (S_asym
          + (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P)) := by
      intro e _
      have hoe0 : 0 ≤ ∫ ω, o_ep ω e ∂P := integral_nonneg fun ω => ho0 ω e
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1), _
        ≤ ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
            ((1 + a_ep / W) * (S_asym
              + (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 + a_ep / W) * (S_asym + ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
            (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          field_simp [hM1]
      _ ≤ (1 + a_ep / W) * (S_asym + B) := by
          have : 0 ≤ 1 + a_ep / W := by positivity
          nlinarith
  have hK_le : ∫ ω, K ω ∂P ≤ (1 + a_ep / W) * (S_asym + B) :=
    le_of_tendsto hint_lim havg_le
  calc ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (K ω + e_rate) ∂P := lintegral_mono_ae hpath
    _ = ENNReal.ofReal (∫ ω, (K ω + e_rate) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hK_int.add (integrable_const e_rate))
          (hK0.mono fun ω hω => add_nonneg hω he)).symm
    _ = ENNReal.ofReal (∫ ω, K ω ∂P + e_rate) := by
        rw [integral_add hK_int (integrable_const e_rate)]
        simp [integral_const]
    _ ≤ ENNReal.ofReal ((1 + a_ep / W) * (S_asym + B) + e_rate) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- **Aligned Poisson-restart Epoch-ERM master theorem from Cesàro epoch averages.** Requires no
ergodic convergence or pathwise Cesàro limit: if for every `M`,
`∑_{e < M + 1} (E[coupledObj(L_ep e)] + E[o_ep e]) ≤ B * (M + 1) + B_trans`, `E[shiftCost(δ)]
≤ S_asym`, perturbations accrue in expectation at rate `e_rate` (intercept `e'`), and aligned
outputs accrue in expectation at most `∑_{e < M + 1} E[o_ep e] * min W (t - e * W) + o'`, then
`alignedRestartExpectedCost` is bounded directly via
`alignedRestartExpectedCost_le_of_expected_bound`. -/
theorem alignedRestartExpectedCost_le_of_epoch_avg [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) {lam S_asym B B_trans a_ep e_rate e' o' : ℝ}
    (hlam : 0 < lam) (hS : 0 ≤ S_asym) (hB : 0 ≤ B) (hBt : 0 ≤ B_trans)
    (ha : 0 ≤ a_ep) (he : 0 ≤ e_rate) (he' : 0 ≤ e') (ho' : 0 ≤ o')
    (hlat : ∀ ω, EpochLatencyWithin (world ω) (σ.plays (world ω) lookahead) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ ω e s, 0 ≤ s → s ≤ W →
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) s ≤ ENNReal.ofReal (s + a_ep))
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hpertMeas : ∀ t, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t) P)
    (hpert : ∀ t > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t ∂P ≤ ENNReal.ofReal (e_rate * t + e'))
    (hout : ∀ t > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
      (tStart ω) t ∂P ≤ ENNReal.ofReal
        ((∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o'))
    (hobj : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ e r, Integrable (fun ω => shiftSlope c L_tgt (L_ep ω e) r * δ ω r) P)
    (hzero : ∀ e r, ∫ ω, shiftSlope c L_tgt (L_ep ω e) r * δ ω r ∂P = 0)
    (hS_le : ∫ ω, shiftCost c (δ ω) ∂P ≤ S_asym)
    (hB_le : ∀ M : ℕ, ∑ e ∈ Finset.range (M + 1),
      (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P)
        ≤ B * ((M + 1 : ℕ) : ℝ) + B_trans) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ ENNReal.ofReal ((1 + a_ep / W) * (S_asym + B) + e_rate
        + lam * ((W + a_ep) * (S_asym + B + B_trans) + e' + o')) := by
  set base : Ω → ℕ → ℝ := fun ω e =>
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
  have hbase0 : ∀ ω e, 0 ≤ base ω e := fun ω e => coupledObj_zero_nonneg c L_tgt _ (hlev ω e)
  have hbase_int : ∀ e, Integrable (fun ω => base ω e) P := fun e =>
    integrable_coupledObj_random_shift hR c L_tgt (fun ω => L_ep ω e) δ (hobj e) hshift (hcross e)
  set C_ss : ℝ := (1 + a_ep / W) * (S_asym + B) + e_rate
  set B_boot : ℝ := (W + a_ep) * (S_asym + B + B_trans) + e' + o'
  have hC_nn : 0 ≤ C_ss := by positivity
  have hB_nn : 0 ≤ B_boot := by positivity
  have hbound : ∀ t > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal B_boot + ENNReal.ofReal C_ss * ENNReal.ofReal t := by
    intro t ht
    set N := ⌊t / W⌋₊
    set M := N + 1
    have hM_ge : t ≤ (M : ℝ) * W := by
      have := Nat.lt_floor_add_one (t / W)
      rw [div_lt_iff₀ hW] at this
      dsimp only [M, N]
      push_cast
      linarith
    have hs_nn : ∀ e ∈ Finset.range M, 0 ≤ min W (t - (e : ℝ) * W) := fun e he => by
      have heN : (e : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 he)
      have hNW : (N : ℝ) * W ≤ t := (le_div_iff₀ hW).1 (Nat.floor_le (div_nonneg ht.le hW.le))
      exact le_min hW.le (by nlinarith)
    have hs_le : ∀ e ∈ Finset.range M, min W (t - (e : ℝ) * W) ≤ W := fun _ _ => min_le_left _ _
    have hpath : ∀ ω,
        (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t
          ≤ (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep)))
            + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c (tStart ω) t := by
      intro ω
      refine (epochAccrued_le hR c hW hM_ge (L_ep ω) (δ ω) (η ω) (hlat ω)
        (fun e _ => hlev ω e) (hη0 ω) (htgt ω)).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      refine Finset.sum_le_sum fun e he => ?_
      rw [ENNReal.ofReal_mul (hbase0 ω e)]
      exact mul_le_mul_right (hspan ω e _ (hs_nn e he) (hs_le e he)) _
    have hterm_meas : ∀ e ∈ Finset.range M,
        AEMeasurable (fun ω => ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) P :=
      fun e _ => ENNReal.measurable_ofReal.comp_aemeasurable
        ((hbase_int e).aestronglyMeasurable.aemeasurable.mul_const _)
    have hsum_meas : AEMeasurable (fun ω => ∑ e ∈ Finset.range M,
        ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) P :=
      Finset.aemeasurable_fun_sum (Finset.range M) hterm_meas
    have hsum_int :
        ∫⁻ ω, (∑ e ∈ Finset.range M,
            ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) ∂P
          = ENNReal.ofReal (∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep)) := by
      rw [lintegral_finset_sum_aemeas P (Finset.range M) _ hterm_meas,
        ENNReal.ofReal_sum_of_nonneg fun e he =>
          mul_nonneg (integral_nonneg fun ω => hbase0 ω e) (add_nonneg (hs_nn e he) ha)]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((hbase_int e).mul_const _)
        (Eventually.of_forall fun ω => mul_nonneg (hbase0 ω e) (add_nonneg (hs_nn e he) ha)),
        integral_mul_const]
    have hcomb :
        (∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
          + ((∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o')
          + (e_rate * t + e')
        ≤ B_boot + C_ss * t := by
      have hterm : ∀ e ∈ Finset.range M,
          (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep)
            + (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)
          ≤ (W + a_ep) * (S_asym
            + (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P)) := by
        intro e he
        have heq := expected_coupledObj_random_shift_eq P hR c L_tgt (fun ω => L_ep ω e) δ
          (hobj e) hshift (hcross e) (hzero e)
        have h1 : 0 ≤ ∫ ω, base ω e ∂P := integral_nonneg fun ω => hbase0 ω e
        have h2 : 0 ≤ ∫ ω, o_ep ω e ∂P := integral_nonneg fun ω => ho0 ω e
        have hsle := hs_le e he
        nlinarith
      have hsum_le :
          (∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
            + ∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)
          ≤ (W + a_ep) * ((S_asym + B) * (M : ℝ) + B_trans) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ e ∈ Finset.range M, _
            ≤ ∑ e ∈ Finset.range M, ((W + a_ep) * (S_asym
                + (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P
                  + ∫ ω, o_ep ω e ∂P))) := Finset.sum_le_sum hterm
          _ = (W + a_ep) * (S_asym * (M : ℝ) + ∑ e ∈ Finset.range M,
                (∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P
                  + ∫ ω, o_ep ω e ∂P)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul]
              ring
          _ ≤ (W + a_ep) * ((S_asym + B) * (M : ℝ) + B_trans) := by
              have := hB_le N
              have hWa : 0 ≤ W + a_ep := by positivity
              nlinarith
      have hM_ub : (M : ℝ) ≤ t / W + 1 := by
        have := Nat.floor_le (div_nonneg ht.le hW.le)
        dsimp only [M, N]
        push_cast
        linarith
      have hkey : (W + a_ep) * ((S_asym + B) * (M : ℝ) + B_trans)
          ≤ (1 + a_ep / W) * (S_asym + B) * t + (W + a_ep) * (S_asym + B + B_trans) := by
        have hstep : (W + a_ep) * ((S_asym + B) * (M : ℝ) + B_trans)
            ≤ (W + a_ep) * ((S_asym + B) * (t / W + 1) + B_trans) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hM_ub (add_nonneg hS hB)) le_rfl)
            (add_nonneg hW.le ha)
        have hident : (W + a_ep) * ((S_asym + B) * (t / W + 1) + B_trans)
            = (1 + a_ep / W) * (S_asym + B) * t + (W + a_ep) * (S_asym + B + B_trans) := by
          field_simp [hW.ne']
          ring
        linarith
      dsimp only [B_boot, C_ss]
      linarith
    have hs1_nn : 0 ≤ ∑ e ∈ Finset.range M,
        (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep) :=
      Finset.sum_nonneg fun e he =>
        mul_nonneg (integral_nonneg fun ω => hbase0 ω e) (add_nonneg (hs_nn e he) ha)
    have hs2_nn : 0 ≤ e_rate * t + e' := by positivity
    have hs3_nn : 0 ≤ (∑ e ∈ Finset.range M,
        (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o' :=
      add_nonneg (Finset.sum_nonneg fun e he =>
        mul_nonneg (integral_nonneg fun ω => ho0 ω e) (hs_nn e he)) ho'
    calc ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ∫⁻ ω, ((∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep)))
            + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c (tStart ω) t) ∂P :=
          lintegral_mono hpath
      _ = ∫⁻ ω, (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) ∂P
            + ∫⁻ ω, alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t ∂P
            + ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
                (tStart ω) t ∂P := by
          rw [lintegral_add_left' (f := fun ω => (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep)))
              + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t) (hsum_meas.add (hpertMeas t)),
            lintegral_add_left' hsum_meas]
      _ ≤ ENNReal.ofReal (∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
            + ENNReal.ofReal (e_rate * t + e')
            + ENNReal.ofReal ((∑ e ∈ Finset.range M,
                (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o') := by
          rw [hsum_int]
          exact add_le_add (add_le_add le_rfl (hpert t ht)) (hout t ht)
      _ = ENNReal.ofReal ((∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
            + ((∑ e ∈ Finset.range M,
                (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o')
            + (e_rate * t + e')) := by
          rw [← ENNReal.ofReal_add hs1_nn hs2_nn,
            ← ENNReal.ofReal_add (add_nonneg hs1_nn hs2_nn) hs3_nn]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (B_boot + C_ss * t) := ENNReal.ofReal_le_ofReal hcomb
      _ = ENNReal.ofReal B_boot + ENNReal.ofReal C_ss * ENNReal.ofReal t := by
          rw [ENNReal.ofReal_add hB_nn (mul_nonneg hC_nn ht.le), ENNReal.ofReal_mul hC_nn]
  refine (alignedRestartExpectedCost_le_of_expected_bound hlam hmeas hbound).trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_add (mul_nonneg hlam.le hB_nn) hC_nn]
  congr 1
  ring

/-- **Sharp uniform-epoch aligned Poisson-restart Epoch-ERM theorem.** When every epoch `e`
individually satisfies `E[coupledObj(L_ep e)] + E[o_ep e] ≤ B`, the `lam * W` epoch-rounding
transient disappears completely: the transient depends only on `a_ep`, `e'`, and `o'`. -/
theorem alignedRestartExpectedCost_le_of_epoch_bound [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (L_tgt : ℝ)
    {W : ℝ} (hW : 0 < W) (tStart : Ω → Time) (L_ep : Ω → ℕ → Fin R → ℝ) (δ : Ω → Fin R → ℝ)
    (world : Ω → World H R) (σ : Solution H R Msg) (lookahead : ℕ+) (η : Ω → Fin R → ℕ → ℝ)
    (o_ep : Ω → ℕ → ℝ) {lam S_asym B a_ep e_rate e' o' : ℝ}
    (hlam : 0 < lam) (hS : 0 ≤ S_asym) (hB : 0 ≤ B)
    (ha : 0 ≤ a_ep) (he : 0 ≤ e_rate) (he' : 0 ≤ e') (ho' : 0 ≤ o')
    (hlat : ∀ ω, EpochLatencyWithin (world ω) (σ.plays (world ω) lookahead) (tStart ω) W
      (fun e r => L_ep ω e r + δ ω r) (η ω))
    (hlev : ∀ ω e r, 0 ≤ L_ep ω e r + δ ω r) (hη0 : ∀ ω r n, 0 ≤ η ω r n)
    (ho0 : ∀ ω e, 0 ≤ o_ep ω e)
    (htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt)
    (hspan : ∀ ω e s, 0 ≤ s → s ≤ W →
      alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) s ≤ ENNReal.ofReal (s + a_ep))
    (hmeas : ∀ t, AEMeasurable
      (fun ω => (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t) P)
    (hpertMeas : ∀ t, AEMeasurable (fun ω => alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t) P)
    (hpert : ∀ t > 0, ∫⁻ ω, alignedFrameAccrued (world ω) (fun n =>
      ENNReal.ofReal (framePerturb c
        (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
        L_tgt (η ω) n)) (tStart ω) t ∂P ≤ ENNReal.ofReal (e_rate * t + e'))
    (hout : ∀ t > 0, ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
      (tStart ω) t ∂P ≤ ENNReal.ofReal
        ((∑ e ∈ Finset.range (⌊t / W⌋₊ + 1), (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o'))
    (hobj : ∀ e, Integrable (fun ω => coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e)) P)
    (hshift : Integrable (fun ω => shiftCost c (δ ω)) P)
    (hcross : ∀ e r, Integrable (fun ω => shiftSlope c L_tgt (L_ep ω e) r * δ ω r) P)
    (hzero : ∀ e r, ∫ ω, shiftSlope c L_tgt (L_ep ω e) r * δ ω r ∂P = 0)
    (hS_le : ∫ ω, shiftCost c (δ ω) ∂P ≤ S_asym)
    (hB_le : ∀ e : ℕ,
      ∫ ω, coupledObj R c L_tgt (fun _ _ => 0) (L_ep ω e) ∂P + ∫ ω, o_ep ω e ∂P ≤ B) :
    alignedRestartExpectedCost lam hlam P world tStart σ lookahead c
      ≤ ENNReal.ofReal ((1 + a_ep / W) * (S_asym + B) + e_rate
        + lam * ((S_asym + B) * a_ep + e' + o')) := by
  set base : Ω → ℕ → ℝ := fun ω e =>
    coupledObj R c L_tgt (fun _ _ => 0) (fun r => L_ep ω e r + δ ω r)
  have hbase0 : ∀ ω e, 0 ≤ base ω e := fun ω e => coupledObj_zero_nonneg c L_tgt _ (hlev ω e)
  have hbase_int : ∀ e, Integrable (fun ω => base ω e) P := fun e =>
    integrable_coupledObj_random_shift hR c L_tgt (fun ω => L_ep ω e) δ (hobj e) hshift (hcross e)
  set C_ss : ℝ := (1 + a_ep / W) * (S_asym + B) + e_rate
  set B_boot : ℝ := (S_asym + B) * a_ep + e' + o'
  have hC_nn : 0 ≤ C_ss := by positivity
  have hB_nn : 0 ≤ B_boot := by positivity
  have hbound : ∀ t > 0,
      ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ENNReal.ofReal B_boot + ENNReal.ofReal C_ss * ENNReal.ofReal t := by
    intro t ht
    set N := ⌊t / W⌋₊
    set M := N + 1
    have hM_ge : t ≤ (M : ℝ) * W := by
      have := Nat.lt_floor_add_one (t / W)
      rw [div_lt_iff₀ hW] at this
      dsimp only [M, N]
      push_cast
      linarith
    have hs_nn : ∀ e ∈ Finset.range M, 0 ≤ min W (t - (e : ℝ) * W) := fun e he => by
      have heN : (e : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 he)
      have hNW : (N : ℝ) * W ≤ t := (le_div_iff₀ hW).1 (Nat.floor_le (div_nonneg ht.le hW.le))
      exact le_min hW.le (by nlinarith)
    have hs_le : ∀ e ∈ Finset.range M, min W (t - (e : ℝ) * W) ≤ W := fun _ _ => min_le_left _ _
    have hpath : ∀ ω,
        (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t
          ≤ (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep)))
            + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c (tStart ω) t := by
      intro ω
      refine (epochAccrued_le hR c hW hM_ge (L_ep ω) (δ ω) (η ω) (hlat ω)
        (fun e _ => hlev ω e) (hη0 ω) (htgt ω)).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      refine Finset.sum_le_sum fun e he => ?_
      rw [ENNReal.ofReal_mul (hbase0 ω e)]
      exact mul_le_mul_right (hspan ω e _ (hs_nn e he) (hs_le e he)) _
    have hterm_meas : ∀ e ∈ Finset.range M,
        AEMeasurable (fun ω => ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) P :=
      fun e _ => ENNReal.measurable_ofReal.comp_aemeasurable
        ((hbase_int e).aestronglyMeasurable.aemeasurable.mul_const _)
    have hsum_meas : AEMeasurable (fun ω => ∑ e ∈ Finset.range M,
        ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) P :=
      Finset.aemeasurable_fun_sum (Finset.range M) hterm_meas
    have hsum_int :
        ∫⁻ ω, (∑ e ∈ Finset.range M,
            ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) ∂P
          = ENNReal.ofReal (∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep)) := by
      rw [lintegral_finset_sum_aemeas P (Finset.range M) _ hterm_meas,
        ENNReal.ofReal_sum_of_nonneg fun e he =>
          mul_nonneg (integral_nonneg fun ω => hbase0 ω e) (add_nonneg (hs_nn e he) ha)]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((hbase_int e).mul_const _)
        (Eventually.of_forall fun ω => mul_nonneg (hbase0 ω e) (add_nonneg (hs_nn e he) ha)),
        integral_mul_const]
    have hcomb :
        (∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
          + ((∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o')
          + (e_rate * t + e')
        ≤ B_boot + C_ss * t := by
      have hterm : ∀ e ∈ Finset.range M,
          (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep)
            + (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)
          ≤ (S_asym + B) * (min W (t - (e : ℝ) * W) + a_ep) := by
        intro e he
        have heq := expected_coupledObj_random_shift_eq P hR c L_tgt (fun ω => L_ep ω e) δ
          (hobj e) hshift (hcross e) (hzero e)
        have h2 : 0 ≤ ∫ ω, o_ep ω e ∂P := integral_nonneg fun ω => ho0 ω e
        have hBe := hB_le e
        have hsn := hs_nn e he
        nlinarith
      have hsum_le :
          (∑ e ∈ Finset.range M, (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
            + ∑ e ∈ Finset.range M, (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)
          ≤ (S_asym + B) * (t + (M : ℝ) * a_ep) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ e ∈ Finset.range M, _
            ≤ ∑ e ∈ Finset.range M, ((S_asym + B) * (min W (t - (e : ℝ) * W) + a_ep)) :=
              Finset.sum_le_sum hterm
          _ = (S_asym + B) * (t + (M : ℝ) * a_ep) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_min_epoch_lengths_floor hW ht.le,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM_ub : (M : ℝ) ≤ t / W + 1 := by
        have := Nat.floor_le (div_nonneg ht.le hW.le)
        dsimp only [M, N]
        push_cast
        linarith
      have hkey : (S_asym + B) * (t + (M : ℝ) * a_ep)
          ≤ (1 + a_ep / W) * (S_asym + B) * t + (S_asym + B) * a_ep := by
        have hstep : (S_asym + B) * (t + (M : ℝ) * a_ep)
            ≤ (S_asym + B) * (t + (t / W + 1) * a_ep) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hM_ub ha)) (add_nonneg hS hB)
        have hident : (S_asym + B) * (t + (t / W + 1) * a_ep)
            = (1 + a_ep / W) * (S_asym + B) * t + (S_asym + B) * a_ep := by
          field_simp [hW.ne']
          ring
        linarith
      dsimp only [B_boot, C_ss]
      linarith
    have hs1_nn : 0 ≤ ∑ e ∈ Finset.range M,
        (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep) :=
      Finset.sum_nonneg fun e he =>
        mul_nonneg (integral_nonneg fun ω => hbase0 ω e) (add_nonneg (hs_nn e he) ha)
    have hs2_nn : 0 ≤ e_rate * t + e' := by positivity
    have hs3_nn : 0 ≤ (∑ e ∈ Finset.range M,
        (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o' :=
      add_nonneg (Finset.sum_nonneg fun e he =>
        mul_nonneg (integral_nonneg fun ω => ho0 ω e) (hs_nn e he)) ho'
    calc ∫⁻ ω, (world ω).alignedAccruedCost (σ.plays (world ω) lookahead) c (tStart ω) t ∂P
        ≤ ∫⁻ ω, ((∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep)))
            + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t
            + alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c (tStart ω) t) ∂P :=
          lintegral_mono hpath
      _ = ∫⁻ ω, (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep))) ∂P
            + ∫⁻ ω, alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t ∂P
            + ∫⁻ ω, alignedOutputAccrued (world ω) (σ.plays (world ω) lookahead) c
                (tStart ω) t ∂P := by
          rw [lintegral_add_left' (f := fun ω => (∑ e ∈ Finset.range M,
              ENNReal.ofReal (base ω e * (min W (t - (e : ℝ) * W) + a_ep)))
              + alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
                (fun r => L_ep ω (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
                L_tgt (η ω) n)) (tStart ω) t) (hsum_meas.add (hpertMeas t)),
            lintegral_add_left' hsum_meas]
      _ ≤ ENNReal.ofReal (∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
            + ENNReal.ofReal (e_rate * t + e')
            + ENNReal.ofReal ((∑ e ∈ Finset.range M,
                (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o') := by
          rw [hsum_int]
          exact add_le_add (add_le_add le_rfl (hpert t ht)) (hout t ht)
      _ = ENNReal.ofReal ((∑ e ∈ Finset.range M,
              (∫ ω, base ω e ∂P) * (min W (t - (e : ℝ) * W) + a_ep))
            + ((∑ e ∈ Finset.range M,
                (∫ ω, o_ep ω e ∂P) * min W (t - (e : ℝ) * W)) + o')
            + (e_rate * t + e')) := by
          rw [← ENNReal.ofReal_add hs1_nn hs2_nn,
            ← ENNReal.ofReal_add (add_nonneg hs1_nn hs2_nn) hs3_nn]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (B_boot + C_ss * t) := ENNReal.ofReal_le_ofReal hcomb
      _ = ENNReal.ofReal B_boot + ENNReal.ofReal C_ss * ENNReal.ofReal t := by
          rw [ENNReal.ofReal_add hB_nn (mul_nonneg hC_nn ht.le), ENNReal.ofReal_mul hC_nn]
  refine (alignedRestartExpectedCost_le_of_expected_bound hlam hmeas hbound).trans_eq ?_
  rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_add (mul_nonneg hlam.le hB_nn) hC_nn]
  congr 1
  ring

end EpochMaster

end Unisono.Solutions.Optimal.V2
