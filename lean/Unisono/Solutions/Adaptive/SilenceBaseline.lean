/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingMeasurable

/-!
# The trivial silence baseline solution

Defines `silenceSolution : Solution H R Unit`—which sends no messages, sets no
timers, and outputs `none` (silence) at every output sample—and establishes its
`Compared` membership and sharp two-sided `expectedCost` bounds in
`StreamingWorld`:

* `silenceSolution_plays_eq_none`: every speaker plays `none` at every output sample.
* `silenceSolution_compared`: `silenceSolution` belongs to `StreamingWorld.Compared`
  unconditionally for every member `f` and every weight vector `c`.
* `silenceSolution_expectedCost_ge` and `silenceSolution_expectedCost_le`:
  under `Holds m f P world`,
  `ENNReal.ofReal (c.missed * m.rate * exp (-m.clockTolerance)) ≤ expectedCost ≤
  ENNReal.ofReal (c.missed * m.rate * exp m.clockTolerance)`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Definition, playback invariance, and `Compared` membership -/

/-- The trivial silence solution: sends no messages, sets no timers, and plays
`none` (silence) at every output sample. -/
def silenceSolution : Solution H R Unit :=
  fun _ _ => { sends := [], timers := [], plays := fun _ => none }

private theorem silenceSolution_handle_inv [DecidableEq H] (w : World H R) (lookahead : ℕ+)
    {st : State H R Unit} (hp : st.plays = fun _ _ => none) (hs : st.sent = [])
    (h : H) (t : Time) (obs : Observation H R Unit) :
    (st.handle silenceSolution w lookahead h t obs).plays = (fun _ _ => none)
      ∧ (st.handle silenceSolution w lookahead h t obs).sent = [] := by
  refine ⟨?_, by simp [State.handle, silenceSolution, State.sendAll, hs]⟩
  funext r' k
  dsimp only [State.handle, silenceSolution, State.sendAll, List.foldl_nil]
  cases obs with
  | asked r outputs _ => dsimp only; split_ifs <;> simp [playable, hp]
  | _ => simp [hp]

private theorem silenceSolution_states_inv [DecidableEq H] (w : World H R) (lookahead : ℕ+) :
    ∀ n : ℕ, (silenceSolution.states w lookahead n).plays = (fun _ _ => none)
      ∧ (silenceSolution.states w lookahead n).sent = []
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hp, hs⟩ := silenceSolution_states_inv w lookahead n
    dsimp only [Solution.states, State.step]
    cases earliest ((silenceSolution.states w lookahead n).key w)
        (silenceSolution.states w lookahead n).due with
    | none => exact ⟨hp, hs⟩
    | some e =>
      cases e with
      | handed b => dsimp only; exact silenceSolution_handle_inv w lookahead hp hs _ _ _
      | asked r b => dsimp only; exact silenceSolution_handle_inv w lookahead hp hs _ _ _
      | arrival p =>
        dsimp only
        cases (silenceSolution.states w lookahead n).inFlight[p]? with
        | none => exact ⟨hp, hs⟩
        | some m => dsimp only; apply silenceSolution_handle_inv <;> assumption
      | timer p =>
        dsimp only
        cases (silenceSolution.states w lookahead n).timers[p]? with
        | none => exact ⟨hp, hs⟩
        | some u => dsimp only; apply silenceSolution_handle_inv <;> assumption

/-- `silenceSolution` outputs `none` at every speaker and every output sample in
every world. -/
theorem silenceSolution_plays_eq_none [DecidableEq H] (w : World H R) (lookahead : ℕ+)
    (r : Fin R) (k : ℕ) :
    (silenceSolution : Solution H R Unit).plays w lookahead r k = none := by
  unfold Solution.plays
  split_ifs with h
  · rw [(silenceSolution_states_inv w lookahead (Nat.find h)).1]
  · rfl

/-- `silenceSolution` belongs to `StreamingWorld.Compared` unconditionally for
every member `f`, lookahead, weights `c`, and step bound `u`. -/
theorem silenceSolution_compared [DecidableEq H] [Countable H]
    (m : Told H R) (f : Member m) (lookahead : ℕ+) (c : Weights) (u : ℝ) :
    StreamingWorld.Compared m f lookahead c u Unit silenceSolution := by
  have hplays : StreamingWorld.measurablePlays m f lookahead Unit silenceSolution :=
    ⟨fun _ _ => ∅, fun _ _ _ => 0, fun _ _ => MeasurableSet.empty, fun _ _ => measurable_const,
      fun _ _ _ _ world _ _ r k => Eventually.of_forall fun ω x => by
        simp [silenceSolution_plays_eq_none]⟩
  exact
    { measurable := measurableCost_of_measurablePlays hplays
      playsMeasurable := hplays
      withinStep := fun _ _ _ _ world _ _ => Eventually.of_forall fun ω r k x y hx => by
        simp [silenceSolution_plays_eq_none] at hx
      withinBudget := fun _ _ _ _ world _ _ => Eventually.of_forall fun ω n i j t => by
        simp [(silenceSolution_states_inv (world ω) lookahead n).2]
      carriesFrames := fun _ _ _ _ _ hm => by cases hm }

/-! ## Exact cost expression and two-sided expected-cost bounds -/

/-- For an all-`none` playback, only the missed-sample term contributes to
`World.cost`, counting `1` at every output sample. -/
theorem world_cost_none_eq (w : World H R) (c : Weights) :
    w.cost (fun _ _ => none) c =
      longRun fun T => (c.missed : ℝ≥0∞) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
  have hpt : ∀ r n, w.playTime (fun _ _ => none) r n = none := fun r n => by
    unfold World.playTime Spec.playTime
    exact dite_eq_right fun ⟨_, _, _, hx, _⟩ => by cases hx
  have hsync : w.syncCost (fun _ _ => none) = fun _ => 0 :=
    funext fun n => by simp [World.syncCost, World.pairCost, hpt]
  have hlat : w.latencyCost (fun _ _ => none) = fun _ => 0 :=
    funext fun n => by simp [World.latencyCost, World.latencyAt, World.latency, hpt]
  have htrk : w.trackingCost (fun _ _ => none) = fun _ => 0 :=
    funext fun n => by simp [World.trackingCost, World.trackingAt, World.latency, hpt]
  have hrough : w.roughnessCost (fun _ _ => none) = fun _ _ => 0 :=
    funext fun r => funext fun k => by simp [World.roughnessCost, World.speed]
  have hdisc : ∀ k, discontinuityAt (fun _ => none) k = 0 := fun k => by simp [discontinuityAt]
  have hmiss : ∀ k, missedAt (fun _ => none) k = 1 := fun k => by simp [missedAt]
  unfold World.cost
  congr 1; funext T
  simp [hsync, hlat, htrk, hrough, hdisc, hmiss, World.accruedFrames, World.accruedOutputs]

private theorem speaker_out_sub_bounds {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hdev : Devices m f d w)
    (hlog : ∀ x, d.deviceLogRate x ∈ Set.Icc (-f.rateSpread) f.rateSpread)
    (hw : ∀ x k, Continuous (d.deviceWander x k)) (r : Fin R) (k : ℕ) :
    Real.exp (-m.clockTolerance) * ((w.speaker r).out k - (w.speaker r).out 0) ≤ (k : ℝ) / m.rate
      ∧ (k : ℝ) / m.rate
          ≤ Real.exp m.clockTolerance * ((w.speaker r).out k - (w.speaker r).out 0) := by
  set x := some (m.device r)
  have hc : Continuous (d.deviceLogRateAt f x) :=
    continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_smoothBand (f.deviceWanderSize_nonneg x j) (f.deviceWanderTime_pos x j) (hw x j))
  have hb : ∀ t, |d.deviceLogRateAt f x t| ≤ m.clockTolerance := fun t => by
    have h2 : |∑ j ∈ Finset.range f.scales,
          smoothBand (f.deviceWanderSize x j) (f.deviceWanderTime x j) (d.deviceWander x j) t|
        ≤ ∑ j ∈ Finset.range f.scales, f.deviceWanderSize x j :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ =>
        abs_smoothBand_le (f.deviceWanderSize_nonneg x j) (f.deviceWanderTime_pos x j) _ t
    exact (abs_add_le _ _).trans <|
      (add_le_add (abs_le.mpr (hlog x)) h2).trans (f.deviceClock_within_tolerance x)
  have h := clockAdvance_sub_bounds hc hb ((w.speaker r).out_strictMono.monotone (Nat.zero_le k))
  have heq : clockAdvance (d.deviceLogRateAt f x) ((w.speaker r).out k)
      - clockAdvance (d.deviceLogRateAt f x) ((w.speaker r).out 0) = (k : ℝ) / m.rate :=
    hdev.speaker_out r k
  rwa [heq] at h

private theorem tendsto_ofReal_mul_shift (a ρ b : ℝ) :
    Tendsto (fun T : Time => ENNReal.ofReal (a * (ρ + b / T))) atTop
      (𝓝 (ENNReal.ofReal (a * ρ))) := by
  have h1 : Tendsto (fun T : Time => b / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (tendsto_const_nhds (x := ρ)).add h1
  rw [add_zero] at h2
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h2.const_mul a)

private theorem avg_fin_const (hR : 0 < R) (v : ℝ≥0∞) :
    (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, v = v := by
  have hR0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  simp [← mul_assoc, ENNReal.inv_mul_cancel hR0 (ENNReal.natCast_ne_top R)]

/-- Deterministic lower bound on `silenceSolution.cost` in any device-consistent
world with `0 < R`. -/
theorem silenceSolution_cost_ge [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hdev : Devices m f d w)
    (hlog : ∀ x, d.deviceLogRate x ∈ Set.Icc (-f.rateSpread) f.rateSpread)
    (hw : ∀ x k, Continuous (d.deviceWander x k)) (lookahead : ℕ+) (c : Weights) (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance))
      ≤ (silenceSolution : Solution H R Unit).cost w lookahead c := by
  have hpeq : (silenceSolution : Solution H R Unit).plays w lookahead = fun _ _ => none :=
    funext fun r => funext fun k => silenceSolution_plays_eq_none w lookahead r k
  rw [Solution.cost, hpeq, world_cost_none_eq]
  set ρ := m.rate * Real.exp (-m.clockTolerance)
  have hρ : 0 < ρ := mul_pos m.rate_pos (Real.exp_pos _)
  set M := (Finset.univ : Finset (Fin R)).sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    fun r => (w.speaker r).out 0
  have hle : (fun T : Time => ENNReal.ofReal ((c.missed : ℝ) * (ρ + -(M * ρ + 1) / T)))
      ≤ᶠ[atTop] fun T : Time =>
        (c.missed : ℝ≥0∞) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T / ENNReal.ofReal T := by
    filter_upwards [eventually_gt_atTop (max 0 (M + 1 / ρ))] with T hT
    have hT0 : 0 < T := (le_max_left _ _).trans_lt hT
    have hKpos : 0 ≤ (T - M) * ρ :=
      mul_nonneg (by nlinarith [(le_max_right _ _).trans_lt hT, one_div_pos.mpr hρ]) hρ.le
    set K := ⌊(T - M) * ρ⌋₊
    have hacc : (K : ℝ≥0∞) ≤ w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T := by
      unfold World.accruedOutputs
      rw [← avg_fin_const hR (K : ℝ≥0∞)]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      have hlt : ∀ k ∈ Finset.range K, (w.speaker r).out k < T := fun k hk => by
        have hkK : (k : ℝ) < (T - M) * ρ :=
          (by exact_mod_cast Finset.mem_range.mp hk : (k : ℝ) < K).trans_le (Nat.floor_le hKpos)
        have hbd := (speaker_out_sub_bounds hdev hlog hw r k).1
        have hM : (w.speaker r).out 0 ≤ M :=
          Finset.le_sup' (f := fun r => (w.speaker r).out 0) (Finset.mem_univ r)
        have : (k : ℝ) / m.rate < Real.exp (-m.clockTolerance) * (T - M) := by
          rw [div_lt_iff₀ m.rate_pos]; simpa only [ρ, mul_comm, mul_assoc, mul_left_comm] using hkK
        nlinarith [Real.exp_pos (-m.clockTolerance)]
      calc (K : ℝ≥0∞) = ∑ k ∈ Finset.range K, if (w.speaker r).out k < T then 1 else 0 := by
              rw [Finset.sum_congr rfl fun k hk => ite_eq_left (hlt k hk)]; simp
        _ ≤ _ := sum_le_tsum _
    have hK_ge : ρ + -(M * ρ + 1) / T ≤ (K : ℝ) / T := by
      have hfl : (T - M) * ρ - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one ((T - M) * ρ)]
      have h1 : ((T - M) * ρ - 1) / T ≤ (K : ℝ) / T := div_le_div_of_nonneg_right hfl.le hT0.le
      have h2 : ρ + -(M * ρ + 1) / T = ((T - M) * ρ - 1) / T := by field_simp [hT0.ne']; ring
      linarith
    calc ENNReal.ofReal ((c.missed : ℝ) * (ρ + -(M * ρ + 1) / T))
        ≤ ENNReal.ofReal ((c.missed : ℝ) * ((K : ℝ) / T)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK_ge c.missed.coe_nonneg)
      _ = (c.missed : ℝ≥0∞) * (K : ℝ≥0∞) / ENNReal.ofReal T := by
          rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_div_of_pos hT0, ENNReal.ofReal_natCast, mul_div_assoc]
      _ ≤ _ := ENNReal.div_le_div_right (mul_le_mul_right hacc _) _
  have hlim := tendsto_ofReal_mul_shift (c.missed : ℝ) ρ (-(M * ρ + 1))
  rw [show (c.missed : ℝ) * ρ = (c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance) by
    simp only [ρ, mul_assoc]] at hlim
  exact hlim.limsup_eq.symm.le.trans (Filter.limsup_le_limsup hle)

/-- Deterministic upper bound on `silenceSolution.cost` in any device-consistent
world. -/
theorem silenceSolution_cost_le [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hdev : Devices m f d w)
    (hlog : ∀ x, d.deviceLogRate x ∈ Set.Icc (-f.rateSpread) f.rateSpread)
    (hw : ∀ x k, Continuous (d.deviceWander x k)) (lookahead : ℕ+) (c : Weights) :
    (silenceSolution : Solution H R Unit).cost w lookahead c
      ≤ ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp m.clockTolerance) := by
  have hpeq : (silenceSolution : Solution H R Unit).plays w lookahead = fun _ _ => none :=
    funext fun r => funext fun k => silenceSolution_plays_eq_none w lookahead r k
  rw [Solution.cost, hpeq, world_cost_none_eq]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [longRun, World.accruedOutputs]
  set ρ := m.rate * Real.exp m.clockTolerance
  have hρ : 0 < ρ := mul_pos m.rate_pos (Real.exp_pos _)
  set m₀ := (Finset.univ : Finset (Fin R)).inf' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
    fun r => (w.speaker r).out 0
  have hle : (fun T : Time =>
        (c.missed : ℝ≥0∞) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T / ENNReal.ofReal T)
      ≤ᶠ[atTop] fun T : Time => ENNReal.ofReal ((c.missed : ℝ) * (ρ + (1 - m₀ * ρ) / T)) := by
    filter_upwards [eventually_gt_atTop (max 0 m₀)] with T hT
    have hT0 : 0 < T := (le_max_left _ _).trans_lt hT
    have hKpos : 0 ≤ (T - m₀) * ρ := mul_nonneg (by linarith [(le_max_right _ _).trans_lt hT]) hρ.le
    set K := ⌊(T - m₀) * ρ⌋₊ + 1
    have hacc : w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T ≤ (K : ℝ≥0∞) := by
      unfold World.accruedOutputs
      rw [← avg_fin_const hR (K : ℝ≥0∞)]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      have hsupp : ∀ k ∉ Finset.range K,
          (if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0) = 0 := fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        refine ite_eq_right fun hlt => ?_
        have hk_gt : (T - m₀) * ρ < (k : ℝ) :=
          (Nat.lt_floor_add_one ((T - m₀) * ρ)).trans_le (by exact_mod_cast hk)
        have hbd := (speaker_out_sub_bounds hdev hlog hw r k).2
        have hm₀ : m₀ ≤ (w.speaker r).out 0 :=
          Finset.inf'_le (f := fun r => (w.speaker r).out 0) (Finset.mem_univ r)
        have : Real.exp m.clockTolerance * (T - m₀) < (k : ℝ) / m.rate := by
          rw [lt_div_iff₀ m.rate_pos]
          simpa only [ρ, mul_comm, mul_assoc, mul_left_comm] using hk_gt
        nlinarith [Real.exp_pos m.clockTolerance]
      rw [tsum_eq_sum hsupp]
      calc ∑ k ∈ Finset.range K, (if (w.speaker r).out k < T then (1 : ℝ≥0∞) else 0)
          ≤ ∑ _k ∈ Finset.range K, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact zero_le]
        _ = (K : ℝ≥0∞) := by simp
    have hK_le : (K : ℝ) / T ≤ ρ + (1 - m₀ * ρ) / T := by
      have hfl : (K : ℝ) ≤ (T - m₀) * ρ + 1 := by
        have := Nat.floor_le hKpos; push_cast [K]; linarith
      have h1 : (K : ℝ) / T ≤ ((T - m₀) * ρ + 1) / T := div_le_div_of_nonneg_right hfl hT0.le
      have h2 : ((T - m₀) * ρ + 1) / T = ρ + (1 - m₀ * ρ) / T := by field_simp [hT0.ne']; ring
      linarith
    calc (c.missed : ℝ≥0∞) * w.accruedOutputs (fun _ _ => (1 : ℝ≥0∞)) T / ENNReal.ofReal T
        ≤ (c.missed : ℝ≥0∞) * (K : ℝ≥0∞) / ENNReal.ofReal T :=
          ENNReal.div_le_div_right (mul_le_mul_right hacc _) _
      _ = ENNReal.ofReal ((c.missed : ℝ) * ((K : ℝ) / T)) := by
          rw [ENNReal.ofReal_mul c.missed.coe_nonneg, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_div_of_pos hT0, ENNReal.ofReal_natCast, mul_div_assoc]
      _ ≤ ENNReal.ofReal ((c.missed : ℝ) * (ρ + (1 - m₀ * ρ) / T)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK_le c.missed.coe_nonneg)
  have hlim := tendsto_ofReal_mul_shift (c.missed : ℝ) ρ (1 - m₀ * ρ)
  rw [show (c.missed : ℝ) * ρ = (c.missed : ℝ) * m.rate * Real.exp m.clockTolerance by
    simp only [ρ, mul_assoc]] at hlim
  exact (Filter.limsup_le_limsup hle).trans hlim.limsup_eq.le

/-- **Expected-cost lower bound for `silenceSolution`:** under `Holds m f P world`
and `0 < R`, `silenceSolution` pays at least
`ENNReal.ofReal (c.missed * m.rate * Real.exp (-m.clockTolerance))`. -/
theorem silenceSolution_expectedCost_ge [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world) (lookahead : ℕ+) (c : Weights) (hR : 0 < R) :
    ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance))
      ≤ (silenceSolution : Solution H R Unit).expectedCost P world lookahead c := by
  obtain ⟨D, hD, hB⟩ := hH
  have _ : IsProbabilityMeasure P := hD.prob
  calc ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance))
      = ∫⁻ _, ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance)) ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ (silenceSolution : Solution H R Unit).expectedCost P world lookahead c :=
        lintegral_mono fun ω => silenceSolution_cost_ge (hB ω).toDevices
          (hD.deviceLogRate_mem ω) (hD.deviceWander_continuous ω) lookahead c hR

/-- **Expected-cost upper bound for `silenceSolution`:** under `Holds m f P world`,
`silenceSolution` pays at most
`ENNReal.ofReal (c.missed * m.rate * Real.exp m.clockTolerance)`. -/
theorem silenceSolution_expectedCost_le [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world) (lookahead : ℕ+) (c : Weights) :
    (silenceSolution : Solution H R Unit).expectedCost P world lookahead c
      ≤ ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp m.clockTolerance) := by
  obtain ⟨D, hD, hB⟩ := hH
  have _ : IsProbabilityMeasure P := hD.prob
  calc (silenceSolution : Solution H R Unit).expectedCost P world lookahead c
      ≤ ∫⁻ _, ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp m.clockTolerance) ∂P :=
        lintegral_mono fun ω => silenceSolution_cost_le (hB ω).toDevices
          (hD.deviceLogRate_mem ω) (hD.deviceWander_continuous ω) lookahead c
    _ = ENNReal.ofReal ((c.missed : ℝ) * m.rate * Real.exp m.clockTolerance) := by
        rw [lintegral_const, measure_univ, mul_one]

end Unisono.Solutions.Adaptive
