/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ErgodicBridgesV2
public import Unisono.Solutions.Optimal.CleanProbeTailV2
public import Mathlib.Analysis.PSeries

/-!
# Shifts of i.i.d. sequences, a strong law for dependent trials, and dependent concentration

## Shifts of i.i.d. sequences

The left shift `shiftNat s k = s (k + 1)` preserves the law of an i.i.d. sequence
(`measurePreserving_shiftNat`), so the maximal ergodic inequality bounds the expected limit
superior of the averages of any measurable `g ≥ 0` along the shifts by the mean of `g`
(`lintegral_limsup_shiftNat_le`). It applies to the i.i.d. sequences of the streaming prior:
handling jitters, per-message jitters, report outliers, report quantization, and the drops
of a link, whose sequence has the product law (`streaming_dropped_hasLaw`). Over a budget of
at most `C T + C₀` indices by time `T`, the expected rate per second is at most `C` times
the mean (`lintegral_limsup_budget_le`, `streaming_lintegral_limsup_dropped_budget_le`).

## A strong law from nonpositive correlations

For values in `[0, 1]` with `E[(X a - μ) (X b - μ)] ≤ 0` for `a < b`, the sum of the first
`N` deviations from `μ` has second moment at most `N` (`integral_sq_sum_sub_le`); Chebyshev's
inequality along the squares and the Borel–Cantelli lemma give that almost surely the limit
superior of the averages is at most `μ` (`ae_limsup_avg_le_of_cov_nonpos`). The condition is
on correlations: a bound `E[X b | past] ≤ μ` on conditional means does not imply it, because
`X a - μ` can be negative. For blocks of `M` attempts at message indices chosen from the
earlier drops of a link, the block indicators have exactly zero correlation and mean `p ^ M`
(`streaming_prob_dropped_predictable_set`), so the rate of blocks whose attempts are all
dropped is at most `p ^ M` almost surely and in mean (`limsup_adapted_drop_avg_le`,
`lintegral_limsup_adapted_drop_avg_le`); no independence of the blocks is assumed.

## Concentration of dependent averages

Let observations with values in `[0, 1]` equal local observations except with probability at
most `δ` each, where the local observations are mutually independent within each residue
class of their index modulo `m + 1`. The averages of `K` families are within `ε` of their
means except with probability at most
`K (m + 1) · 2 exp (-2 ⌊N / (m + 1)⌋ (ε / 2)²) + 2 K δ / ε` (`dependent_empirical_excess_le`),
and the expected largest deviation is at most
`t + K (m + 1) · 2 exp (-2 ⌊N / (m + 1)⌋ t²) + K δ` for every `t ≥ 0`
(`dependent_empirical_excess_integral_le`). For the coupled buffer search on windows of
dependent delays, the excess of the true objective over that of any levels in the range of
the grid is at most `gridDiscErr + 2 W (η + η' + δ)` except with probability at most
`R (2 (K + 1) (m + 1) exp (-2 ⌊N / (m + 1)⌋ η²) + δ / η')`
(`dependent_coupledGridOpt_excess_le`); the delays themselves need not be independent.

## Windowed backlogs and redrawn values

`backlogH X W t` is the backlog at `t` seen within `[t - W, t]`. It is not negative, at most
the backlog when the backlog is finite, and equal to it when the window contains an empty
backlog (`backlogH_nonneg`, `backlogH_le_backlog`, `backlogH_eq_backlog`). For an episode
process with sub-exponential lengths and `rate (M - 1) < θ`, it differs from the backlog
with probability at most the bound of `measure_no_zero_backlog_le` for probes in the window
(`measure_backlogH_ne_backlog_le`); choosing the parameters with `θ S > rate N Δ (M - 1)`
makes the bound decay exponentially in `W`. `redrawnH` is a redrawn value seen within a
window; for a Poisson count of rate `rate` it equals the redrawn value except with
probability `exp (-rate W)` (`measure_redrawnH_ne_le`).

## Independence of windowed values

Increments of a process with independent increments over windows that follow one another
are mutually independent across the windows (`iIndepFun_window_increments`, from the
regrouping lemma `iIndepFun_blocks`). The windowed backlog of a path that never decreases
and is continuous from the right is a supremum over rational offsets
(`backlogH_eq_iSup`), so the windowed backlogs at the times `t₀ + k W` are mutually
independent (`iIndepFun_backlogH_spaced`; streaming instances
`streaming_*_iIndepFun_backlogH`). For a redrawn jitter, `redrawnFresh` reads the current
level when the count jumps in the window and otherwise a level of negative index that no
time from `0` on uses; the indices are distinct and chosen from the count alone, so these
values are i.i.d. with the jitter law (`hasLaw_eval_injIndex`, `hasLaw_redrawnFresh`,
`iIndepFun_redrawnFresh_spaced`), and they equal the jitter except with probability
`exp (-rate W)` (`measure_redrawnFresh_ne_le`). In closed form, a window of at least
`N log 2 / rate` sees the whole backlog except with probability `4 exp (-γ N)`
(`measure_backlogH_ne_backlog_le_exp`, `backlogHDecay_pos`). The bound for the coupled
buffer search also holds for delays measurable only up to null sets, as the delays of a
random world are (`dependent_coupledGridOpt_excess_le₀`).

## Windows around a message

A zero backlog at some `u ∈ [s - W, s]` is seen at every `t ∈ [s, s + L]` by the windowed
backlog of length `W + L` and by the backlog seen since `s - W`, `backlogSince`
(`backlogH_add_eq_backlog`, `backlogSince_eq_backlog`). After a jump of a count in
`(s - W, s]`, the indices read at times in `[s, s + L]` lie in
`(⌊C (s - W)⌋, ⌊C (s + L)⌋]`, and these ranges are disjoint for windows at least `W + L`
apart (`floor_mem_Ioc_of_jump`, `disjoint_Ioc_floor`).

## The capped delay of a message and its local version

`realCappedDelay f d i j s q L` is `L` when the message is lost and otherwise the time until
the program of `j` handles it, capped at `L`. The travel time of a message, from its release
onto the link to its arrival, is the fixed part
`linkFixedDelay f d i j = split i j * roundTrip i j`, the same for every message, plus the
contention delay of a storm of the shared medium of `i`, the shared outgoing jitter of `i`, the
own jitter of the link, scaled during a storm, and the per-message jitter (`travelTime`,
`arrivesAtRx_eq_linkFixedDelay`). The storms of the channel that all hosts share are read when the
message reaches that channel, the fixed part `linkFixedDelay f d i m.sender` of the travel time
from `i` to the sending host after it leaves `i`; `channelPath d a` is the path of these storms
shifted by a constant `a` (`backlog_channelPath`). `cappedDelayAt f c a` is the capped delay with
the fixed part of the travel time set to `c` and the one of the access to the channel set to `a`
(`realCappedDelay_eq_cappedDelayAt`). The local capped delay
`localCappedDelayH f c a d i j W s q L` caps every stage at `s + L`, reads the backlogs since
`s - W`, and reads each redrawn jitter with the fresh level `-(q + 1)` unless its count jumps
in `(s - W, s]` (`redrawnSince`). It is the capped delay when each of the seven backlogs, of the
pauses of the two hosts and the link, of the outages of the link, of the storms of the shared
medium of `i` (`mediumStorm i`), of the losses that storms let through on the link
(`stormLoss i j`) and of the shifted storms of the shared channel (`channelPath d a`), is empty
somewhere in `[s - W, s]` and each of the three counts jumps there
(`localCappedDelayH_eq_cappedDelayAt`, `localCappedDelayH_eq_real`), so the two differ with
probability at most the sum of the ten failure probabilities
(`measure_localCappedDelayH_ne_le`), in closed form `28 exp (-γ N) + 3 exp (-ρ W)` for pauses
that fit the window (`AdmissiblePause`), storms that fit the window or do not occur
(`AdmissibleStorm`), and redraw rates at least `ρ` (`measure_localCappedDelayH_ne_le_exp`,
`measure_localCappedDelayH_ne_real_le_exp`; for the real capped delay the storms of the shared
channel fit a window shorter by the round trip of the link to the sending host).

## Independence across windows

Pairs of values from two families, each of independent values and independent of each other,
are independent (`iIndepFun_prodMk`). Values of an i.i.d. sequence read at distinct indices
chosen independently of the sequence are i.i.d. and independent of what chose the indices
(`indepFun_eval_injIndex`). The paths of a process with independent increments within
windows that follow one another are independent (`iIndepFun_windowPath`), and the backlog
seen since the start of a window is a measurable function of the path within the window
(`backlogSince_eq_backlogM`). The local capped delay is a function of the paths of the
pauses, outages, storms and storm losses within its window, of three jitter levels read at
indices that no other window reads, and of the per-message jitter and drop of its message
(`localCappedDelayH_eq_window`, `jumpIndex_injective`). With the fixed part of the travel time
held at a constant `c ≥ 0` and the one of the access to the shared channel at a constant `a`, for
distinct hosts and distinct messages, the local capped delays of windows that do not overlap are
therefore mutually independent (`iIndepFun_localCappedDelayH`,
`iIndepFun_localCappedDelayH_spaced`, `iIndepFun_localCappedDelayH_residue`).

## The coupled buffer search for fixed link delays

For messages `q₀ + k` sent at `t₀ + k δt` with `W + L ≤ (m + 1) δt`, and the fixed parts of
the travel times of the links to the speakers and of the access to the shared channel held at
constants `c r ≥ 0` and `a r`, the search `coupledGridOpt` on the empirical costs of the capped
delays chooses levels whose true objective exceeds that of any levels in the range of the grid by
more than `gridDiscErr + 2 w (η + η' + δ)` with probability at most
`R (2 (K + 1) (m + 1) exp (-2 ⌊N / (m + 1)⌋ η²) + δ / η')`,
`δ = 28 exp (-γ N_W) + 3 exp (-ρ W)` (`streaming_cappedDelayAt_coupledGridOpt_excess_le`).

## Not shown here

The fixed part of the travel time of a link is `split i j * roundTrip i j`, and the
split is one random part of the draw shared by every message on the link, with a Beta law. The
fixed part of the access to the shared channel is the one of the link to the sending host, with
the split of that link.
The capped delays of the messages on a link are therefore dependent through the splits, and
their empirical costs concentrate around the costs for the realized splits, not around the
costs of `missCost`, which average over the splits. The bound for the coupled buffer search is
therefore stated with the fixed parts held at constants `c` and `a`. Since the split is independent
of every other part of the draw, this is the bound given the splits. The bound for the real
capped delays, against the objective for the realized splits, follows by averaging over the
law of the splits, which is not done here.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

section Shift

variable {α : Type*} [MeasurableSpace α]

/-- The left shift of a sequence: `shiftNat s k = s (k + 1)`. -/
def shiftNat (s : ℕ → α) : ℕ → α := fun k => s (k + 1)

/-- The left shift is measurable. -/
theorem measurable_shiftNat : Measurable (shiftNat (α := α)) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (k + 1)

omit [MeasurableSpace α] in
/-- Shifting `i` times shifts by `i` places. -/
theorem iterate_shiftNat (i : ℕ) (s : ℕ → α) : shiftNat^[i] s = fun k => s (k + i) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

/-- **The left shift preserves the law of an i.i.d. sequence.** -/
theorem measurePreserving_shiftNat (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving shiftNat (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => μ) := by
  refine ⟨measurable_shiftNat, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_shiftNat
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : shiftNat ⁻¹' Set.pi (↑s) t
      = Set.pi ↑(s.map (addRightEmbedding 1)) (fun j => t (j - 1)) := by
    ext x
    simp [shiftNat, Set.mem_pi]
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ => μ) (t := fun j => t (j - 1))
    (fun i _ => ht (i - 1)), Finset.prod_map]
  simp [addRightEmbedding]

/-- **The maximal ergodic inequality for an i.i.d. sequence.** If `X` has independent
entries of law `μ`, then for every measurable `g ≥ 0` on sequences, the expected limit
superior of the averages of `g` over the shifts `X, shiftNat X, shiftNat² X, …` is at
most the mean of `g (X)`. -/
theorem lintegral_limsup_shiftNat_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} [IsProbabilityMeasure μ] {X : Ω → ℕ → α}
    (hX : HasLaw X (Measure.infinitePi fun _ : ℕ => μ) P) {g : (ℕ → α) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, limsup (fun N : ℕ => (∑ i ∈ Finset.range N, g (shiftNat^[i] (X ω))) / (N : ℝ≥0∞))
        atTop ∂P
      ≤ ∫⁻ ω, g (X ω) ∂P := by
  have hmain := Unisono.Spec.lintegral_limsup_average_le (measurePreserving_shiftNat μ) hg
  have hmeas : Measurable fun s : ℕ → α =>
      limsup (fun n : ℕ => (∑ i ∈ Finset.range n, g (shiftNat^[i] s)) / (n : ℝ≥0∞)) atTop :=
    Measurable.limsup fun n =>
      (Finset.measurable_sum _ fun i _ => hg.comp (measurable_shiftNat.iterate i)).div_const _
  rw [← hX.lintegral_comp hmeas.aemeasurable, ← hX.lintegral_comp hg.aemeasurable] at hmain
  exact hmain

/-- **From a rate per item to a rate per second, over real horizons.** Let `S n` be
nondecreasing and let at most `C T + C₀` items come before time `T`, for finite `C ≠ 0`
and `C₀`. Then the limit superior of `S (K T) / T` is at most `C` times the limit
superior of `S n / n`. -/
theorem limsup_comp_div_ofReal_le {S : ℕ → ℝ≥0∞} (hS : Monotone S) {K : ℝ → ℕ}
    {C C₀ : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤) (hC₀ : C₀ ≠ ⊤)
    (hK : ∀ T, (K T : ℝ≥0∞) ≤ C * ENNReal.ofReal T + C₀) :
    limsup (fun T : ℝ => S (K T) / ENNReal.ofReal T) atTop
      ≤ C * limsup (fun n : ℕ => S n / n) atTop := by
  set A := limsup (fun n : ℕ => S n / n) atTop
  have key : ∀ a' : ℝ≥0∞, A < a' → a' ≠ ⊤ →
      limsup (fun T : ℝ => S (K T) / ENNReal.ofReal T) atTop ≤ C * a' := by
    intro a' hA ha'
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hA)
    set N₁ := N₀ + 1 with hN₁
    have hN₁0 : (N₁ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N₁ ≠ 0 by omega)
    have hSN₁ : S N₁ ≠ ⊤ := by
      have h1 := hN₀ N₁ (by omega)
      rw [ENNReal.div_lt_iff (Or.inl hN₁0) (Or.inl (ENNReal.natCast_ne_top _))] at h1
      exact (h1.trans (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ha')
        (ENNReal.natCast_lt_top _))).ne
    have hbound : ∀ T, S (K T) ≤ (S N₁ + a' * C₀) + a' * C * ENNReal.ofReal T := by
      intro T
      rcases le_or_gt (K T) N₁ with h | h
      · exact (hS h).trans (le_self_add.trans le_self_add)
      · have h1 := hN₀ (K T) (by omega)
        have hK0 : (K T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show K T ≠ 0 by omega)
        rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _))] at h1
        calc S (K T) ≤ a' * K T := h1.le
          _ ≤ a' * (C * ENNReal.ofReal T + C₀) := by gcongr; exact hK T
          _ = a' * C₀ + a' * C * ENNReal.ofReal T := by ring
          _ ≤ (S N₁ + a' * C₀) + a' * C * ENNReal.ofReal T := by gcongr; exact le_add_self
    have hx : S N₁ + a' * C₀ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hSN₁, ENNReal.mul_ne_top ha' hC₀⟩
    have hinv : Tendsto (fun T : ℝ => (ENNReal.ofReal T)⁻¹) atTop (𝓝 0) := by
      exact ENNReal.inv_top ▸ tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
    have hlim : Tendsto (fun T : ℝ => (S N₁ + a' * C₀) * (ENNReal.ofReal T)⁻¹ + a' * C) atTop
        (𝓝 ((S N₁ + a' * C₀) * 0 + a' * C)) :=
      (ENNReal.Tendsto.const_mul hinv (Or.inr hx)).add tendsto_const_nhds
    calc limsup (fun T : ℝ => S (K T) / ENNReal.ofReal T) atTop
        ≤ limsup (fun T : ℝ => (S N₁ + a' * C₀) * (ENNReal.ofReal T)⁻¹ + a' * C) atTop := by
          refine limsup_le_limsup (eventually_atTop.mpr ⟨1, fun T hT => ?_⟩)
          have hT0 : ENNReal.ofReal T ≠ 0 := by
            rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
          calc S (K T) / ENNReal.ofReal T
              ≤ ((S N₁ + a' * C₀) + a' * C * ENNReal.ofReal T) / ENNReal.ofReal T := by
                gcongr; exact hbound T
            _ = (S N₁ + a' * C₀) * (ENNReal.ofReal T)⁻¹ + a' * C := by
                rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hT0 ENNReal.ofReal_ne_top,
                  div_eq_mul_inv]
      _ = (S N₁ + a' * C₀) * 0 + a' * C := hlim.limsup_eq
      _ = C * a' := by rw [mul_zero, zero_add, mul_comm]
  by_cases hA : A = ⊤
  · rw [hA, ENNReal.mul_top hC0]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεc : (ε : ℝ≥0∞) / C ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε.ne', hC⟩
  have hεc' : (ε : ℝ≥0∞) / C ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hC0
  refine (key (A + ε / C) (ENNReal.lt_add_right hA hεc)
    (ENNReal.add_ne_top.mpr ⟨hA, hεc'⟩)).trans (le_of_eq ?_)
  rw [mul_add, ENNReal.mul_div_cancel hC0 hC]

/-- **Averages per second over a budget of indices.** Let at most `C T + C₀` entries of
an i.i.d. sequence `X` be used by time `T`, for finite `C ≠ 0` and `C₀`. Then the
expected limit superior, over real horizons `T`, of the sum of `g` over the shifts by the
used indices divided by `T` is at most `C` times the mean of `g (X)`. -/
theorem lintegral_limsup_budget_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} [IsProbabilityMeasure μ] {X : Ω → ℕ → α}
    (hX : HasLaw X (Measure.infinitePi fun _ : ℕ => μ) P) {g : (ℕ → α) → ℝ≥0∞}
    (hg : Measurable g) {Q : Ω → ℝ → ℕ} {C C₀ : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤)
    (hC₀ : C₀ ≠ ⊤) (hQ : ∀ ω T, (Q ω T : ℝ≥0∞) ≤ C * ENNReal.ofReal T + C₀) :
    ∫⁻ ω, limsup (fun T : ℝ => (∑ q ∈ Finset.range (Q ω T), g (shiftNat^[q] (X ω)))
        / ENNReal.ofReal T) atTop ∂P
      ≤ C * ∫⁻ ω, g (X ω) ∂P := by
  have hpt : ∀ ω, limsup (fun T : ℝ => (∑ q ∈ Finset.range (Q ω T), g (shiftNat^[q] (X ω)))
        / ENNReal.ofReal T) atTop
      ≤ C * limsup (fun N : ℕ => (∑ i ∈ Finset.range N, g (shiftNat^[i] (X ω)))
        / (N : ℝ≥0∞)) atTop := fun ω =>
    limsup_comp_div_ofReal_le (S := fun N => ∑ i ∈ Finset.range N, g (shiftNat^[i] (X ω)))
      (fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)) hC0 hC hC₀ (hQ ω)
  calc _ ≤ ∫⁻ ω, C * limsup (fun N : ℕ => (∑ i ∈ Finset.range N, g (shiftNat^[i] (X ω)))
          / (N : ℝ≥0∞)) atTop ∂P := lintegral_mono hpt
    _ = C * ∫⁻ ω, limsup (fun N : ℕ => (∑ i ∈ Finset.range N, g (shiftNat^[i] (X ω)))
          / (N : ℝ≥0∞)) atTop ∂P := lintegral_const_mul' _ _ hC
    _ ≤ C * ∫⁻ ω, g (X ω) ∂P := mul_le_mul' le_rfl (lintegral_limsup_shiftNat_le hX hg)

end Shift

/-! ## Shifts of the i.i.d. sequences of the streaming prior -/

section StreamingShifts

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- The drop law of a link is a probability law. -/
instance (f : StreamingWorld.Member m) (i j : H) :
    IsProbabilityMeasure (StreamingWorld.dropLaw (f.lossProbability i j)) :=
  StreamingWorld.dropLaw_prob (f.lossProbability_nonneg i j) (f.lossProbability_lt_one i j).le

/-- The outlier law of the reports of a device is a probability law. -/
instance (f : StreamingWorld.Member m) (x : Option (Fin R)) :
    IsProbabilityMeasure (StreamingWorld.outlierLaw (f.reportOutlierRate x)
      (f.reportOutlierLaw x)) :=
  StreamingWorld.outlierLaw_prob (f.reportOutlierRate_nonneg x)
    (f.reportOutlierRate_le_one x)

/-- The uniform law of the quantization of the reports is a probability law. -/
instance (s : ℝ) : IsProbabilityMeasure (StreamingWorld.rateLaw s) :=
  StreamingWorld.isProbabilityMeasure_rateLaw s

/-- **The drops of the messages of a link are i.i.d.:** their sequence has the product
law of the drop law of the link. -/
theorem streaming_dropped_hasLaw (hD : StreamingWorld.Prior m f P D) (i j : H) :
    HasLaw (fun ω q => (D ω).dropped i j q)
      (Measure.infinitePi fun _ : ℕ => StreamingWorld.dropLaw (f.lossProbability i j)) P := by
  have _ := hD.prob
  have hm : ∀ q, AEMeasurable (fun ω => (D ω).dropped i j q) P := fun q =>
    (hD.dropped_law i j q).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm).mp
    (streaming_iIndepFun_dropped_nat hD i j)
  have hq : ∀ q, P.map (fun ω => (D ω).dropped i j q)
      = StreamingWorld.dropLaw (f.lossProbability i j) := fun q => (hD.dropped_law i j q).map_eq
  refine ⟨aemeasurable_pi_iff.mpr hm, ?_⟩
  rw [hmap]
  simp only [hq]

/-- **Averages over the handling jitters of a device along shifts.** -/
theorem streaming_lintegral_limsup_deviceJitter_shift (hD : StreamingWorld.Prior m f P D)
    (x : Option (Fin R)) {g : (ℕ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, limsup (fun N : ℕ => (∑ i ∈ Finset.range N,
        g (shiftNat^[i] ((D ω).deviceJitter x))) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, g ((D ω).deviceJitter x) ∂P :=
  lintegral_limsup_shiftNat_le (hD.deviceJitter_law x) hg

/-- **Averages over the per-message jitters of a link along shifts.** -/
theorem streaming_lintegral_limsup_pktJitter_shift (hD : StreamingWorld.Prior m f P D)
    (i j : H) {g : (ℕ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, limsup (fun N : ℕ => (∑ k ∈ Finset.range N,
        g (shiftNat^[k] ((D ω).pktJitter i j))) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, g ((D ω).pktJitter i j) ∂P :=
  lintegral_limsup_shiftNat_le (hD.pktJitter_law i j) hg

/-- **Averages over the outliers of the reports of a device along shifts.** -/
theorem streaming_lintegral_limsup_reportOutlier_shift (hD : StreamingWorld.Prior m f P D)
    (x : Option (Fin R)) {g : (ℕ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, limsup (fun N : ℕ => (∑ i ∈ Finset.range N,
        g (shiftNat^[i] ((D ω).reportOutlier x))) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, g ((D ω).reportOutlier x) ∂P :=
  lintegral_limsup_shiftNat_le (hD.reportOutlier_law x) hg

/-- **Averages over the quantization errors of the reports of a device along shifts.** -/
theorem streaming_lintegral_limsup_reportQuant_shift (hD : StreamingWorld.Prior m f P D)
    (x : Option (Fin R)) {g : (ℕ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, limsup (fun N : ℕ => (∑ i ∈ Finset.range N,
        g (shiftNat^[i] ((D ω).reportQuant x))) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, g ((D ω).reportQuant x) ∂P :=
  lintegral_limsup_shiftNat_le (hD.reportQuant_law x) hg

/-- **Averages over the drops of the messages of a link along shifts.** -/
theorem streaming_lintegral_limsup_dropped_shift (hD : StreamingWorld.Prior m f P D)
    (i j : H) {g : (ℕ → Bool) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, limsup (fun N : ℕ => (∑ k ∈ Finset.range N,
        g (shiftNat^[k] (fun q => (D ω).dropped i j q))) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, g (fun q => (D ω).dropped i j q) ∂P :=
  lintegral_limsup_shiftNat_le (streaming_dropped_hasLaw hD i j) hg

/-- **Drops per second over a budget of messages.** If at most `C T + C₀` messages are sent
on link `(i, j)` by time `T`, the expected limit superior of the sum of `g` over the shifts
of the drops by the sent indices, per second, is at most `C` times the mean of `g`. -/
theorem streaming_lintegral_limsup_dropped_budget_le (hD : StreamingWorld.Prior m f P D)
    (i j : H) {g : (ℕ → Bool) → ℝ≥0∞} (hg : Measurable g) {Q : Ω → ℝ → ℕ} {C C₀ : ℝ≥0∞}
    (hC0 : C ≠ 0) (hC : C ≠ ⊤) (hC₀ : C₀ ≠ ⊤)
    (hQ : ∀ ω T, (Q ω T : ℝ≥0∞) ≤ C * ENNReal.ofReal T + C₀) :
    ∫⁻ ω, limsup (fun T : ℝ => (∑ q ∈ Finset.range (Q ω T),
        g (shiftNat^[q] (fun q' => (D ω).dropped i j q'))) / ENNReal.ofReal T) atTop ∂P
      ≤ C * ∫⁻ ω, g (fun q => (D ω).dropped i j q) ∂P :=
  lintegral_limsup_budget_le (streaming_dropped_hasLaw hD i j) hg hC0 hC hC₀ hQ

end StreamingShifts

/-! ## A strong law from nonpositive correlations -/

section Slln

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The second moment of a sum with nonpositive correlations around `μ`.** For values
in `[0, 1]` and `μ ∈ [0, 1]`, if `E[(X a - μ) (X b - μ)] ≤ 0` for `a < b`, the sum of the
first `N` deviations from `μ` has second moment at most `N`. -/
theorem integral_sq_sum_sub_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) (N : ℕ) :
    ∫ ω, (∑ b ∈ Finset.range N, (X b ω - μ)) ^ 2 ∂P ≤ N := by
  have hY : ∀ b ω, |X b ω - μ| ≤ 1 := fun b ω => by
    rw [abs_le]; constructor <;> linarith [(h01 b ω).1, (h01 b ω).2, hμ.1, hμ.2]
  have hYm : ∀ b, AEMeasurable (fun ω => X b ω - μ) P := fun b => (hXm b).sub_const μ
  have hSm : ∀ n, AEMeasurable (fun ω => ∑ b ∈ Finset.range n, (X b ω - μ)) P := fun n =>
    Finset.aemeasurable_fun_sum _ fun b _ => hYm b
  have hS : ∀ n ω, |∑ b ∈ Finset.range n, (X b ω - μ)| ≤ n := fun n ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => hY b ω).trans
      (by simp))
  have hint : ∀ {f : Ω → ℝ} (C : ℝ), AEMeasurable f P → (∀ ω, |f ω| ≤ C) → Integrable f P :=
    fun C hf hb => Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  induction N with
  | zero => simp
  | succ n ih =>
    set S : Ω → ℝ := fun ω => ∑ b ∈ Finset.range n, (X b ω - μ) with hSdef
    have hexp : (fun ω => (∑ b ∈ Finset.range (n + 1), (X b ω - μ)) ^ 2)
        = fun ω => (S ω ^ 2 + 2 * (S ω * (X n ω - μ))) + (X n ω - μ) ^ 2 := by
      funext ω; simp only [hSdef, Finset.sum_range_succ]; ring
    have hS2 : Integrable (fun ω => S ω ^ 2) P :=
      hint ((n : ℝ) ^ 2) ((hSm n).pow_const 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS n ω) 2
    have hSY : Integrable (fun ω => S ω * (X n ω - μ)) P :=
      hint (n : ℝ) ((hSm n).mul (hYm n)) fun ω => by
        rw [abs_mul]
        calc |S ω| * |X n ω - μ| ≤ n * 1 :=
              mul_le_mul (hS n ω) (hY n ω) (abs_nonneg _) (Nat.cast_nonneg _)
          _ = n := mul_one _
    have hY2 : Integrable (fun ω => (X n ω - μ) ^ 2) P :=
      hint 1 ((hYm n).pow_const 2) fun ω => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hY n ω)
    have hcross : ∫ ω, S ω * (X n ω - μ) ∂P ≤ 0 := by
      have hpair : ∀ a ∈ Finset.range n, Integrable (fun ω => (X a ω - μ) * (X n ω - μ)) P :=
        fun a _ => hint 1 ((hYm a).mul (hYm n)) fun ω => by
          rw [abs_mul]
          calc |X a ω - μ| * |X n ω - μ| ≤ 1 * 1 :=
                mul_le_mul (hY a ω) (hY n ω) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      simp only [hSdef, Finset.sum_mul]
      rw [integral_finsetSum _ hpair]
      exact Finset.sum_nonpos fun a ha => hcov a n (Finset.mem_range.mp ha)
    have hsq : ∫ ω, (X n ω - μ) ^ 2 ∂P ≤ 1 := by
      calc ∫ ω, (X n ω - μ) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
            integral_mono hY2 (integrable_const 1) fun ω => by
              have := hY n ω
              rw [← sq_abs]
              exact pow_le_one₀ (abs_nonneg _) this
        _ = 1 := by simp
    rw [hexp, integral_add (f := fun ω => S ω ^ 2 + 2 * (S ω * (X n ω - μ)))
        (g := fun ω => (X n ω - μ) ^ 2) (hS2.add (hSY.const_mul 2)) hY2,
      integral_add (f := fun ω => S ω ^ 2) (g := fun ω => 2 * (S ω * (X n ω - μ))) hS2
        (hSY.const_mul 2), integral_const_mul]
    push_cast
    linarith

/-- **Chebyshev's inequality for the sum.** Under the hypotheses of
`integral_sq_sum_sub_le`, the sum of the first `N > 0` values exceeds `N (μ + ε)` with
probability at most `1 / (N ε²)`. -/
theorem measure_sum_ge_le_of_cov_nonpos [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | (N : ℝ) * (μ + ε) ≤ ∑ b ∈ Finset.range N, X b ω}
      ≤ ENNReal.ofReal (1 / (N * ε ^ 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set S : Ω → ℝ := fun ω => ∑ b ∈ Finset.range N, (X b ω - μ) with hSdef
  have hSsum : ∀ ω, S ω = ∑ b ∈ Finset.range N, X b ω - N * μ := fun ω => by
    simp [hSdef, Finset.sum_sub_distrib]
  have hY : ∀ b ω, |X b ω - μ| ≤ 1 := fun b ω => by
    rw [abs_le]; constructor <;> linarith [(h01 b ω).1, (h01 b ω).2, hμ.1, hμ.2]
  have hS2m : AEMeasurable (fun ω => S ω ^ 2) P :=
    (Finset.aemeasurable_fun_sum _ fun b _ => (hXm b).sub_const μ).pow_const 2
  have hS2int : Integrable (fun ω => S ω ^ 2) P :=
    Integrable.of_bound hS2m.aestronglyMeasurable ((N : ℝ) ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun b _ => hY b ω).trans (by simp))) 2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg (S ω))
    hS2int (((N : ℝ) * ε) ^ 2)
  have hsecond := integral_sq_sum_sub_le hμ hXm h01 hcov N
  have hsub : {ω | (N : ℝ) * (μ + ε) ≤ ∑ b ∈ Finset.range N, X b ω}
      ⊆ {ω | ((N : ℝ) * ε) ^ 2 ≤ S ω ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : (N : ℝ) * ε ≤ S ω := by rw [hSsum]; nlinarith
    have h0 : 0 ≤ (N : ℝ) * ε := by positivity
    nlinarith
  have hreal : P.real {ω | ((N : ℝ) * ε) ^ 2 ≤ S ω ^ 2} ≤ 1 / (N * ε ^ 2) := by
    have hpos : 0 < ((N : ℝ) * ε) ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity)]
    have : ((N : ℝ) * ε) ^ 2 * P.real {ω | ((N : ℝ) * ε) ^ 2 ≤ S ω ^ 2} ≤ N :=
      hmarkov.trans hsecond
    nlinarith
  calc P {ω | (N : ℝ) * (μ + ε) ≤ ∑ b ∈ Finset.range N, X b ω}
      ≤ P {ω | ((N : ℝ) * ε) ^ 2 ≤ S ω ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | ((N : ℝ) * ε) ^ 2 ≤ S ω ^ 2}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (1 / (N * ε ^ 2)) := ENNReal.ofReal_le_ofReal hreal

omit [MeasurableSpace Ω] in
/-- **From the averages over squares to all averages.** If, for every `j`, the sums of a
nonnegative sequence over the first `(k + 1)²` terms are eventually below
`(k + 1)² (μ + 1 / (j + 1))`, the limit superior of its averages is at most `μ`. -/
theorem limsup_avg_le_of_squares {x : ℕ → ℝ} (hx : ∀ b, 0 ≤ x b) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ j : ℕ, ∀ᶠ k in atTop,
      ∑ b ∈ Finset.range ((k + 1) ^ 2), x b < (((k + 1) ^ 2 : ℕ) : ℝ) * (μ + 1 / (j + 1))) :
    limsup (fun N : ℕ => ENNReal.ofReal ((∑ b ∈ Finset.range N, x b) / N)) atTop
      ≤ ENNReal.ofReal μ := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ) < η := hη
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hη')
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (h j)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (6 * (μ + 1) / η)
  set K := max (max k₀ K₁) 1 with hK
  have hev : ∀ᶠ N : ℕ in atTop, (∑ b ∈ Finset.range N, x b) / N ≤ μ + η := by
    refine eventually_atTop.mpr ⟨K * K, fun N hN => ?_⟩
    set k := Nat.sqrt N with hkdef
    have hkK : K ≤ k := Nat.le_sqrt.mpr hN
    have hk1 : k ^ 2 ≤ N := Nat.sqrt_le' N
    have hk2 : N < (k + 1) ^ 2 := Nat.lt_succ_sqrt' N
    have hkpos : 1 ≤ k := le_trans (le_max_right _ _) hkK
    have hkk₀ : k₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkK
    have hkK₁ : K₁ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkK
    have hA := hk₀ k hkk₀
    have hsum : ∑ b ∈ Finset.range N, x b ≤ ∑ b ∈ Finset.range ((k + 1) ^ 2), x b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk2.le) fun b _ _ => hx b
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    have hNk : ((k : ℝ)) ^ 2 ≤ N := by exact_mod_cast hk1
    have hNpos : (0 : ℝ) < N := by nlinarith
    have hkη : 6 * (μ + 1) < k * η := by
      have h1 : 6 * (μ + 1) / η < k := lt_of_lt_of_le hK₁ (by exact_mod_cast hkK₁)
      rwa [div_lt_iff₀ hη'] at h1
    have hε : 1 / ((j : ℝ) + 1) < η / 2 := hj
    have hε0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hε1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hS0 : 0 ≤ ∑ b ∈ Finset.range N, x b := Finset.sum_nonneg fun b _ => hx b
    rw [div_le_iff₀ hNpos]
    push_cast at hA
    have key : ((k : ℝ) + 1) ^ 2 * (μ + 1 / ((j : ℝ) + 1)) ≤ (μ + η) * (k : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hε.le (sq_nonneg (k : ℝ))]
    nlinarith
  calc limsup (fun N : ℕ => ENNReal.ofReal ((∑ b ∈ Finset.range N, x b) / N)) atTop
      ≤ ENNReal.ofReal (μ + η) :=
        limsup_le_of_le (by isBoundedDefault) (hev.mono fun N hN => ENNReal.ofReal_le_ofReal hN)
    _ = ENNReal.ofReal μ + η := by
        rw [ENNReal.ofReal_add hμ η.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **A strong law from nonpositive correlations** (`ae_limsup_avg_le_of_cov_nonpos`). Let
the values `X b` lie in `[0, 1]`, let `μ ∈ [0, 1]`, and let `E[(X a - μ) (X b - μ)] ≤ 0`
for `a < b`. Then almost surely the limit superior of the averages of `X` is at most `μ`.
The proof bounds the second moment of the sum by `N` (`integral_sq_sum_sub_le`), applies
Chebyshev's inequality along the squares `N = (k + 1)²` with the Borel–Cantelli lemma, and
fills in the other `N` from the nonnegativity of the values. -/
theorem ae_limsup_avg_le_of_cov_nonpos [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ => ENNReal.ofReal ((∑ b ∈ Finset.range N, X b ω) / N)) atTop
      ≤ ENNReal.ofReal μ := by
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∑ b ∈ Finset.range ((k + 1) ^ 2), X b ω
      < (((k + 1) ^ 2 : ℕ) : ℝ) * (μ + 1 / (j + 1)) := by
    intro j
    have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hs : Summable fun k : ℕ => 1 / ((((k + 1) ^ 2 : ℕ) : ℝ) * (1 / ((j : ℝ) + 1)) ^ 2) := by
      have h1 : Summable fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      have h2 := h1.mul_left (1 / (1 / ((j : ℝ) + 1)) ^ 2)
      refine h2.congr fun k => ?_
      push_cast
      field_simp
    have hsum : ∑' k, P {ω | (((k + 1) ^ 2 : ℕ) : ℝ) * (μ + 1 / ((j : ℝ) + 1))
        ≤ ∑ b ∈ Finset.range ((k + 1) ^ 2), X b ω} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k =>
        measure_sum_ge_le_of_cov_nonpos hμ hXm h01 hcov (by positivity) hε)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    exact hω.mono fun k hk => not_le.mp hk
  filter_upwards [ae_all_iff.mpr hj] with ω hω
  exact limsup_avg_le_of_squares (fun b => (h01 b ω).1) hμ.1 hω

/-- **The expected limit superior of the averages** under the hypotheses of
`ae_limsup_avg_le_of_cov_nonpos` is at most `μ`. -/
theorem lintegral_limsup_avg_le_of_cov_nonpos [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    ∫⁻ ω, limsup (fun N : ℕ => ENNReal.ofReal ((∑ b ∈ Finset.range N, X b ω) / N)) atTop ∂P
      ≤ ENNReal.ofReal μ :=
  (lintegral_mono_ae (ae_limsup_avg_le_of_cov_nonpos hμ hXm h01 hcov)).trans
    (by simp [lintegral_const])

end Slln

/-! ## Blocks of attempts at predictable message indices -/

section Drops

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- **Drops of a finite set of predictably chosen messages.** Let the message indices
`Q 0 < Q 1 < …` of link `(a, b)` be predictable from the earlier drops of the link. For a
finite set `S` of positions, all the messages `Q k`, `k ∈ S`, are dropped with
probability `p ^ |S|`, for the loss probability `p` of the link. -/
theorem streaming_prob_dropped_predictable_set (hD : StreamingWorld.Prior m f P D) (a b : H)
    {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k, IsPredictable (fun _ => ()) (fun ω q => (D ω).dropped a b q) (Q k))
    (hmono : ∀ k ω, Q k ω < Q (k + 1) ω) (S : Finset ℕ) :
    P {ω | ∀ k ∈ S, (D ω).dropped a b (Q k ω) = true}
      = ENNReal.ofReal (f.lossProbability a b) ^ S.card := by
  classical
  have _ := hD.prob
  obtain ⟨n, hn⟩ : ∃ n, S ⊆ Finset.range n :=
    ⟨S.sup id + 1, fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  set A : ℕ → Set Bool := fun k => if k ∈ S then {true} else Set.univ with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => by
    simp only [hA]; split_ifs
    · exact measurableSet_singleton true
    · exact MeasurableSet.univ
  have hset : {ω | ∀ k ∈ S, (D ω).dropped a b (Q k ω) = true}
      = {ω | ∀ k < n, (D ω).dropped a b (Q k ω) ∈ A k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hA]
    constructor
    · intro h k _
      split_ifs with hk
      · exact h k hk
      · exact Set.mem_univ _
    · intro h k hk
      have := h k (Finset.mem_range.mp (hn hk))
      rwa [ite_eq_left hk] at this
  have hlaw := measure_forall_eval_predictable (μ := StreamingWorld.dropLaw (f.lossProbability a b))
    (G := fun _ : Ω => ()) (X := fun ω q => (D ω).dropped a b q) aemeasurable_const
    (fun q => hD.dropped_law a b q)
    (indepFun_pastOf_of_iIndepFun (streaming_iIndepFun_dropped_nat hD a b)
      fun q => (hD.dropped_law a b q).aemeasurable) hQ hmono hAm n
  rw [hset, hlaw]
  have hfac : ∀ k, StreamingWorld.dropLaw (f.lossProbability a b) (A k)
      = if k ∈ S then ENNReal.ofReal (f.lossProbability a b) else 1 := fun k => by
    simp only [hA]
    split_ifs
    · exact StreamingWorld.dropLaw_true _
    · exact measure_univ
  simp only [hfac]
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hn, Finset.prod_const]

/-- The positions of the attempts of block `n`, when every block makes `M` attempts. -/
def blockAttempts (M n : ℕ) : Finset ℕ := Finset.Ico (n * M) (n * M + M)

/-- Every block makes `M` attempts. -/
theorem card_blockAttempts (M n : ℕ) : (blockAttempts M n).card = M := by
  simp [blockAttempts]

/-- Different blocks use different attempts. -/
theorem disjoint_blockAttempts {M a b : ℕ} (hab : a < b) :
    Disjoint (blockAttempts M a) (blockAttempts M b) := by
  rw [Finset.disjoint_left]
  intro k hka hkb
  simp only [blockAttempts, Finset.mem_Ico] at hka hkb
  have : a * M + M ≤ b * M := by nlinarith
  omega

/-- The indicator that every attempt of block `n` is dropped. -/
def blockDropped (D : Ω → StreamingWorld.Draw H R) (a b : H) (Q : ℕ → Ω → ℕ) (M n : ℕ)
    (ω : Ω) : ℝ :=
  if ∀ k ∈ blockAttempts M n, (D ω).dropped a b (Q k ω) = true then 1 else 0

/-- The event that every message `Q k`, `k ∈ S`, is dropped is null-measurable. -/
theorem nullMeasurableSet_dropped_predictable (hD : StreamingWorld.Prior m f P D) (a b : H)
    {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k, IsPredictable (fun _ => ()) (fun ω q => (D ω).dropped a b q) (Q k))
    (S : Finset ℕ) :
    NullMeasurableSet {ω | ∀ k ∈ S, (D ω).dropped a b (Q k ω) = true} P := by
  have hpast : ∀ q, AEMeasurable (pastOf (fun _ : Ω => ()) (fun ω q => (D ω).dropped a b q) q)
      P := fun q =>
    aemeasurable_const.prodMk (aemeasurable_pi_iff.mpr fun i => (hD.dropped_law a b i).aemeasurable)
  have hQq : ∀ k q, NullMeasurableSet {ω | Q k ω = q} P := fun k q => by
    obtain ⟨T, hT, hTeq⟩ := MeasurableSpace.measurableSet_comap.mp (hQ k q)
    rw [← hTeq]
    exact (hpast q).nullMeasurable hT
  have hdq : ∀ q, NullMeasurableSet {ω | (D ω).dropped a b q = true} P := fun q =>
    (hD.dropped_law a b q).aemeasurable.nullMeasurable (measurableSet_singleton true)
  have heq : {ω | ∀ k ∈ S, (D ω).dropped a b (Q k ω) = true}
      = ⋂ k ∈ (S : Set ℕ), ⋃ q, ({ω | Q k ω = q} ∩ {ω | (D ω).dropped a b q = true}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_coe]
    constructor
    · intro h k hk; exact ⟨Q k ω, rfl, h k hk⟩
    · intro h k hk; obtain ⟨q, hq, hd⟩ := h k hk; rw [hq]; exact hd
  rw [heq]
  exact NullMeasurableSet.biInter S.countable_toSet fun k _ =>
    NullMeasurableSet.iUnion fun q => (hQq k q).inter (hdq q)

/-- **The rate of blocks whose attempts are all dropped** (`limsup_adapted_drop_avg_le`).
Let a protocol make `M` attempts per block on link `(a, b)`, using the messages
`Q (n M), …, Q (n M + M - 1)` for block `n`, where the message indices `Q 0 < Q 1 < …`
are chosen from the earlier drops of the link. Then almost surely the limit superior of
the fraction of the first `N` blocks whose attempts are all dropped is at most `p ^ M`, for
the loss probability `p` of the link; no independence of the outcomes of the blocks is
assumed (it follows from the prior through `measure_forall_eval_predictable`). -/
theorem limsup_adapted_drop_avg_le (hD : StreamingWorld.Prior m f P D) (a b : H)
    {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k, IsPredictable (fun _ => ()) (fun ω q => (D ω).dropped a b q) (Q k))
    (hmono : ∀ k ω, Q k ω < Q (k + 1) ω) (M : ℕ) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ => ENNReal.ofReal
        ((∑ n ∈ Finset.range N, blockDropped D a b Q M n ω) / N)) atTop
      ≤ ENNReal.ofReal (f.lossProbability a b ^ M) := by
  classical
  have _ := hD.prob
  set p := f.lossProbability a b with hp
  have hp0 : 0 ≤ p := f.lossProbability_nonneg a b
  have hp1 : p ≤ 1 := (f.lossProbability_lt_one a b).le
  set E : ℕ → Set Ω := fun n => {ω | ∀ k ∈ blockAttempts M n, (D ω).dropped a b (Q k ω) = true}
    with hE
  have hEnull : ∀ n, NullMeasurableSet (E n) P := fun n =>
    nullMeasurableSet_dropped_predictable hD a b hQ (blockAttempts M n)
  have hXeq : ∀ n, blockDropped D a b Q M n = (E n).indicator 1 := fun n => by
    funext ω; simp [blockDropped, hE, Set.indicator_apply]
  have hXm : ∀ n, AEMeasurable (blockDropped D a b Q M n) P := fun n => by
    rw [hXeq n]; exact aemeasurable_const.indicator₀ (hEnull n)
  have h01 : ∀ n ω, blockDropped D a b Q M n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ω => by
    unfold blockDropped; split_ifs <;> norm_num
  have hreal : ∀ S : Finset ℕ, P.real {ω | ∀ k ∈ S, (D ω).dropped a b (Q k ω) = true}
      = p ^ S.card := fun S => by
    rw [measureReal_def, streaming_prob_dropped_predictable_set hD a b hQ hmono S,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hp0]
  have hint : ∀ n, ∫ ω, blockDropped D a b Q M n ω ∂P = p ^ M := fun n => by
    rw [hXeq n, integral_indicator₀ (hEnull n)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    exact (hreal _).trans (by rw [card_blockAttempts])
  have hint2 : ∀ n n', n < n' → ∫ ω, blockDropped D a b Q M n ω * blockDropped D a b Q M n' ω ∂P
      = p ^ (2 * M) := by
    intro n n' hnn'
    have hprod : (fun ω => blockDropped D a b Q M n ω * blockDropped D a b Q M n' ω)
        = {ω | ∀ k ∈ blockAttempts M n ∪ blockAttempts M n',
            (D ω).dropped a b (Q k ω) = true}.indicator 1 := by
      funext ω
      simp only [blockDropped, Set.indicator_apply, Set.mem_ofPred_eq, Finset.forall_mem_union,
        Pi.one_apply]
      split_ifs <;> simp_all
    rw [hprod, integral_indicator₀ (nullMeasurableSet_dropped_predictable hD a b hQ _)]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    refine (hreal _).trans ?_
    rw [Finset.card_union_of_disjoint (disjoint_blockAttempts hnn'), card_blockAttempts,
      card_blockAttempts]
    ring_nf
  have hbound : ∀ n ω, |blockDropped D a b Q M n ω| ≤ 1 := fun n ω => by
    rw [abs_le]; constructor <;> linarith [(h01 n ω).1, (h01 n ω).2]
  have hIntX : ∀ n, Integrable (blockDropped D a b Q M n) P := fun n =>
    Integrable.of_bound (hXm n).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbound n ω)
  have hcov : ∀ n n', n < n' → ∫ ω, (blockDropped D a b Q M n ω - p ^ M)
      * (blockDropped D a b Q M n' ω - p ^ M) ∂P ≤ 0 := by
    intro n n' hnn'
    have hprodInt : Integrable (fun ω => blockDropped D a b Q M n ω
        * blockDropped D a b Q M n' ω) P :=
      Integrable.of_bound ((hXm n).mul (hXm n')).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |blockDropped D a b Q M n ω| * |blockDropped D a b Q M n' ω| ≤ 1 * 1 :=
                mul_le_mul (hbound n ω) (hbound n' ω) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1)
    have hexp : (fun ω => (blockDropped D a b Q M n ω - p ^ M)
        * (blockDropped D a b Q M n' ω - p ^ M))
        = fun ω => (blockDropped D a b Q M n ω * blockDropped D a b Q M n' ω
          - p ^ M * blockDropped D a b Q M n ω)
          - (p ^ M * blockDropped D a b Q M n' ω - p ^ M * p ^ M) := by
      funext ω; ring
    rw [hexp, integral_sub (f := fun ω => blockDropped D a b Q M n ω
          * blockDropped D a b Q M n' ω - p ^ M * blockDropped D a b Q M n ω)
        (g := fun ω => p ^ M * blockDropped D a b Q M n' ω - p ^ M * p ^ M)
        (hprodInt.sub ((hIntX n).const_mul _))
        (((hIntX n').const_mul _).sub (integrable_const _)),
      integral_sub (f := fun ω => blockDropped D a b Q M n ω * blockDropped D a b Q M n' ω)
        (g := fun ω => p ^ M * blockDropped D a b Q M n ω) hprodInt ((hIntX n).const_mul _),
      integral_sub (f := fun ω => p ^ M * blockDropped D a b Q M n' ω)
        (g := fun _ => p ^ M * p ^ M) ((hIntX n').const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, hint2 n n' hnn', hint n, hint n']
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    rw [two_mul, pow_add]
    linarith
  have hμ : p ^ M ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hp0 M, pow_le_one₀ hp0 hp1⟩
  exact ae_limsup_avg_le_of_cov_nonpos hμ hXm h01 hcov


/-- **The expected rate of blocks whose attempts are all dropped** is at most `p ^ M`,
under the hypotheses of `limsup_adapted_drop_avg_le`. -/
theorem lintegral_limsup_adapted_drop_avg_le (hD : StreamingWorld.Prior m f P D) (a b : H)
    {Q : ℕ → Ω → ℕ}
    (hQ : ∀ k, IsPredictable (fun _ => ()) (fun ω q => (D ω).dropped a b q) (Q k))
    (hmono : ∀ k ω, Q k ω < Q (k + 1) ω) (M : ℕ) :
    ∫⁻ ω, limsup (fun N : ℕ => ENNReal.ofReal
        ((∑ n ∈ Finset.range N, blockDropped D a b Q M n ω) / N)) atTop ∂P
      ≤ ENNReal.ofReal (f.lossProbability a b ^ M) := by
  have _ := hD.prob
  exact (lintegral_mono_ae (limsup_adapted_drop_avg_le hD a b hQ hmono M)).trans
    (by simp [lintegral_const])

end Drops

/-! ## Concentration of dependent averages -/

section Dependent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two values in `[0, 1]` differ by at most one, and by nothing when they are equal. -/
theorem abs_sub_le_ite_ne {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ if a ≠ b then 1 else 0 := by
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [not_not] at h; rw [h, sub_self, abs_zero]

/-- **Hoeffding's inequality over residue classes.** Let `N > 0` values in `[0, 1]` with
mean `p` each be mutually independent within each residue class of their index modulo
`m + 1`. Then their average is at least `t` away from `p` with probability at most
`(m + 1) · 2 exp (-2 ⌊N / (m + 1)⌋ t²)`. -/
theorem measureReal_abs_avg_sub_ge_le [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) (m : ℕ)
    {Z : Fin N → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (h01 : ∀ i ω, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => Z i) P) {p : ℝ}
    (hmean : ∀ i, P[Z i] = p) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(N : ℝ)⁻¹ * ∑ i, Z i ω - p|}
      ≤ (m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2)) := by
  classical
  set E : Fin (m + 1) → Set Ω := fun b =>
    {ω | ((Finset.univ.filter fun i => residueClass m i = b).card : ℝ) * t
      ≤ |∑ i ∈ Finset.univ.filter (fun i => residueClass m i = b), (Z i ω - P[Z i])|} with hE
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {ω | t ≤ |(N : ℝ)⁻¹ * ∑ i, Z i ω - p|} ⊆ ⋃ b, E b := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hS : (N : ℝ)⁻¹ * ∑ i, Z i ω - p = (N : ℝ)⁻¹ * ∑ i, (Z i ω - P[Z i]) := by
      simp only [hmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hS, abs_mul, abs_inv, abs_of_pos hN', le_inv_mul_iff₀ hN'] at hω
    obtain ⟨b, hb⟩ := exists_class_dev hN (residueClass m) _ hω
    exact Set.mem_iUnion.mpr ⟨b, hb⟩
  have hEle : ∀ b, P.real (E b) ≤ 2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2) := by
    intro b
    have hcls := measureReal_abs_sum_dev_le P (fun i : {i : Fin N // residueClass m i = b} => Z i)
      (fun i => hZ i) (hind b) (fun i ω => h01 i ω) ht
    have hcard : (Fintype.card {i : Fin N // residueClass m i = b} : ℝ)
        = ((Finset.univ.filter fun i : Fin N => residueClass m i = b).card : ℝ) := by
      rw [Fintype.card_subtype]
    have hsum : ∀ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin N => residueClass m i = b),
        (Z i ω - P[Z i])
        = ∑ i : {i : Fin N // residueClass m i = b}, (Z i ω - P[Z i]) := fun ω =>
      Finset.sum_subtype _ (fun x => by simp) (fun i => Z i ω - P[Z i])
    have hEeq : E b = {ω | (Fintype.card {i : Fin N // residueClass m i = b} : ℝ) * t
        ≤ |∑ i : {i : Fin N // residueClass m i = b}, (Z i ω - P[Z i])|} := by
      ext ω
      simp only [hE, Set.mem_ofPred_eq, hsum, hcard]
    rw [hEeq]
    refine hcls.trans ?_
    have hle : ((N / (m + 1) : ℕ) : ℝ) ≤ Fintype.card {i : Fin N // residueClass m i = b} := by
      rw [hcard]
      exact_mod_cast card_residueClass_ge N m b
    have : -2 * (Fintype.card {i : Fin N // residueClass m i = b} : ℝ) * t ^ 2
        ≤ -2 * ((N / (m + 1) : ℕ) : ℝ) * t ^ 2 := by
      nlinarith [sq_nonneg t]
    have := Real.exp_le_exp.mpr this
    linarith
  calc P.real {ω | t ≤ |(N : ℝ)⁻¹ * ∑ i, Z i ω - p|} ≤ P.real (⋃ b, E b) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ b, P.real (E b) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _b : Fin (m + 1), 2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2) :=
        Finset.sum_le_sum fun b _ => hEle b
    _ = (m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The fraction of the window where two families of observations differ. -/
def mismatchFrac {N : ℕ} (A B : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, if A i ω ≠ B i ω then (1 : ℝ) else 0

/-- The fraction of mismatches is measurable. -/
theorem measurable_mismatchFrac {N : ℕ} {A B : Fin N → Ω → ℝ} (hA : ∀ i, Measurable (A i))
    (hB : ∀ i, Measurable (B i)) : Measurable (mismatchFrac A B) :=
  (Finset.measurable_sum _ fun i _ => Measurable.ite
    ((measurableSet_eq_fun (hA i) (hB i)).compl) measurable_const measurable_const).const_mul _

omit [MeasurableSpace Ω] in
/-- The fraction of mismatches is not negative. -/
theorem mismatchFrac_nonneg {N : ℕ} (A B : Fin N → Ω → ℝ) (ω : Ω) : 0 ≤ mismatchFrac A B ω := by
  unfold mismatchFrac
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)

/-- **The expected fraction of mismatches** is at most the largest probability of a
mismatch. -/
theorem integral_mismatchFrac_le [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {A B : Fin N → Ω → ℝ} (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) {δ : ℝ}
    (hδ : ∀ i, P.real {ω | A i ω ≠ B i ω} ≤ δ) : ∫ ω, mismatchFrac A B ω ∂P ≤ δ := by
  have hset : ∀ i, MeasurableSet {ω | A i ω ≠ B i ω} := fun i =>
    (measurableSet_eq_fun (hA i) (hB i)).compl
  have hind : ∀ i, (fun ω => if A i ω ≠ B i ω then (1 : ℝ) else 0)
      = {ω | A i ω ≠ B i ω}.indicator 1 := fun i => by
    funext ω; simp [Set.indicator_apply]
  have hint : ∀ i, Integrable (fun ω => if A i ω ≠ B i ω then (1 : ℝ) else 0) P := fun i => by
    rw [hind i]; exact (integrable_const 1).indicator (hset i)
  unfold mismatchFrac
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [inv_mul_le_iff₀ hN']
  calc ∑ i, ∫ ω, (if A i ω ≠ B i ω then (1 : ℝ) else 0) ∂P
      = ∑ i, P.real {ω | A i ω ≠ B i ω} := Finset.sum_congr rfl fun i _ => by
        rw [hind i, integral_indicator_one (hset i)]
    _ ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => hδ i
    _ = N * δ := by simp

/-- **Markov's inequality for the fraction of mismatches.** -/
theorem measureReal_mismatchFrac_ge_le [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {A B : Fin N → Ω → ℝ} (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) {δ : ℝ}
    (hδ : ∀ i, P.real {ω | A i ω ≠ B i ω} ≤ δ) {s : ℝ} (hs : 0 < s) :
    P.real {ω | s ≤ mismatchFrac A B ω} ≤ δ / s := by
  have hint : Integrable (mismatchFrac A B) P :=
    Integrable.of_bound (measurable_mismatchFrac hA hB).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mismatchFrac_nonneg A B ω)]
        unfold mismatchFrac
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        rw [inv_mul_le_iff₀ hN', mul_one]
        calc ∑ i, (if A i ω ≠ B i ω then (1 : ℝ) else 0) ≤ ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
          _ = N := by simp)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (mismatchFrac_nonneg A B)) hint s
  rw [le_div_iff₀ hs, mul_comm]
  exact h.trans (integral_mismatchFrac_le hN hA hB hδ)

omit [MeasurableSpace Ω] in
/-- The average of a window of values differs from that of another window by at most
the fraction of the window where they differ, for values in `[0, 1]`. -/
theorem abs_avg_sub_avg_le {N : ℕ} {A B : Fin N → Ω → ℝ}
    (hA : ∀ i ω, A i ω ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i ω, B i ω ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    |(N : ℝ)⁻¹ * ∑ i, A i ω - (N : ℝ)⁻¹ * ∑ i, B i ω| ≤ mismatchFrac A B ω := by
  unfold mismatchFrac
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_sub_le_ite_ne (hA i ω) (hB i ω))) (by positivity)

/-- **Concentration of dependent averages** (`dependent_empirical_excess_le`). Let `K`
families of `N > 0` observations `fg k` with values in `[0, 1]` be close to local
observations `fl k`: equal except with probability at most `δ` each. Let the local
observations of each family have mean `p k` and be mutually independent within each
residue class of their index modulo `m + 1` (as for `m`-dependent observations). Then
some family's average is more than `ε` away from its mean with probability at most
`K (m + 1) · 2 exp (-2 ⌊N / (m + 1)⌋ (ε / 2)²) + 2 K δ / ε`. -/
theorem dependent_empirical_excess_le [IsProbabilityMeasure P] {K N : ℕ} (hN : 0 < N)
    (m : ℕ) {fg fl : Fin K → Fin N → Ω → ℝ} (hfg : ∀ k i, Measurable (fg k i))
    (hfl : ∀ k i, Measurable (fl k i)) (h01g : ∀ k i ω, fg k i ω ∈ Set.Icc (0 : ℝ) 1)
    (h01l : ∀ k i ω, fl k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ k b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => fl k i) P)
    {p : Fin K → ℝ} (hmean : ∀ k i, P[fl k i] = p k) {δ : ℝ}
    (hδ : ∀ k i, P.real {ω | fg k i ω ≠ fl k i ω} ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ k, ε < |(N : ℝ)⁻¹ * ∑ i, fg k i ω - p k|}
      ≤ K * ((m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * (ε / 2) ^ 2)))
        + 2 * K * δ / ε := by
  have hsub : {ω | ∃ k, ε < |(N : ℝ)⁻¹ * ∑ i, fg k i ω - p k|}
      ⊆ ⋃ k, ({ω | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ i, fl k i ω - p k|}
        ∪ {ω | ε / 2 ≤ mismatchFrac (fg k) (fl k) ω}) := by
    rintro ω ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 := abs_avg_sub_avg_le (h01g k) (h01l k) ω
    have h2 := abs_sub_le ((N : ℝ)⁻¹ * ∑ i, fg k i ω) ((N : ℝ)⁻¹ * ∑ i, fl k i ω) (p k)
    linarith
  have hε2 : (0 : ℝ) ≤ ε / 2 := by linarith
  calc P.real {ω | ∃ k, ε < |(N : ℝ)⁻¹ * ∑ i, fg k i ω - p k|}
      ≤ P.real (⋃ k, ({ω | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ i, fl k i ω - p k|}
        ∪ {ω | ε / 2 ≤ mismatchFrac (fg k) (fl k) ω})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k, P.real ({ω | ε / 2 ≤ |(N : ℝ)⁻¹ * ∑ i, fl k i ω - p k|}
        ∪ {ω | ε / 2 ≤ mismatchFrac (fg k) (fl k) ω}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin K, ((m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * (ε / 2) ^ 2))
        + δ / (ε / 2)) := by
        refine Finset.sum_le_sum fun k _ => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · exact measureReal_abs_avg_sub_ge_le hN m (hfl k) (h01l k) (hind k) (hmean k) hε2
        · exact measureReal_mismatchFrac_ge_le hN (hfg k) (hfl k) (hδ k) (by linarith)
    _ = K * ((m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * (ε / 2) ^ 2)))
        + 2 * K * δ / ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **The expected largest deviation of dependent averages**
(`dependent_empirical_excess_integral_le`). Under the hypotheses of
`dependent_empirical_excess_le`, with `K > 0` families and means `p k ∈ [0, 1]`, for every
`t ≥ 0` the expected largest distance of an average from its mean is at most
`t + K (m + 1) · 2 exp (-2 ⌊N / (m + 1)⌋ t²) + K δ`. -/
theorem dependent_empirical_excess_integral_le [IsProbabilityMeasure P] {K N : ℕ} (hK : 0 < K)
    (hN : 0 < N) (m : ℕ) {fg fl : Fin K → Fin N → Ω → ℝ} (hfg : ∀ k i, Measurable (fg k i))
    (hfl : ∀ k i, Measurable (fl k i)) (h01g : ∀ k i ω, fg k i ω ∈ Set.Icc (0 : ℝ) 1)
    (h01l : ∀ k i ω, fl k i ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ k b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => fl k i) P)
    {p : Fin K → ℝ} (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ k i, P[fl k i] = p k)
    {δ : ℝ} (hδ : ∀ k i, P.real {ω | fg k i ω ≠ fl k i ω} ≤ δ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (⨆ k, |(N : ℝ)⁻¹ * ∑ i, fg k i ω - p k|) ∂P
      ≤ t + K * ((m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2))) + K * δ := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set avg : (Fin N → Ω → ℝ) → Ω → ℝ := fun A ω => (N : ℝ)⁻¹ * ∑ i, A i ω with havg
  have hmeas_avg : ∀ A : Fin N → Ω → ℝ, (∀ i, Measurable (A i)) → Measurable (avg A) :=
    fun A hA => (Finset.measurable_sum _ fun i _ => hA i).const_mul _
  have havg01 : ∀ (A : Fin N → Ω → ℝ), (∀ i ω, A i ω ∈ Set.Icc (0 : ℝ) 1) →
      ∀ ω, avg A ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro A hA ω
    simp only [havg]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hA i ω).1)
    · rw [inv_mul_le_iff₀ hN', mul_one]
      calc ∑ i, A i ω ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hA i ω).2
        _ = N := by simp
  -- the event where some local average is at least `t` away from its mean
  set Bad := {ω | ∃ k, t ≤ |avg (fl k) ω - p k|} with hBad
  have hBadm : MeasurableSet Bad := by
    have : Bad = ⋃ k, {ω | t ≤ |avg (fl k) ω - p k|} := by ext ω; simp [hBad]
    rw [this]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
      (((hmeas_avg _ (hfl k)).sub_const _).abs)
  have hpt : ∀ ω, (⨆ k, |avg (fg k) ω - p k|)
      ≤ t + Bad.indicator 1 ω + ∑ k, mismatchFrac (fg k) (fl k) ω := by
    intro ω
    refine ciSup_le fun k => ?_
    have h1 := abs_avg_sub_avg_le (h01g k) (h01l k) ω
    have h2 := abs_sub_le (avg (fg k) ω) (avg (fl k) ω) (p k)
    have h3 : mismatchFrac (fg k) (fl k) ω ≤ ∑ k, mismatchFrac (fg k) (fl k) ω :=
      Finset.single_le_sum (fun k _ => mismatchFrac_nonneg _ _ ω) (Finset.mem_univ k)
    have h4 : |avg (fl k) ω - p k| ≤ t + Bad.indicator 1 ω := by
      by_cases hω : ω ∈ Bad
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have ha := havg01 (fl k) (h01l k) ω
        have hpk := hp k
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hpk.1, hpk.2]
      · rw [Set.indicator_of_notMem hω, add_zero]
        by_contra hlt
        exact hω ⟨k, (not_le.mp hlt).le⟩
    linarith
  have hint_mis : ∀ k, Integrable (mismatchFrac (fg k) (fl k)) P := fun k =>
    Integrable.of_bound (measurable_mismatchFrac (hfg k) (hfl k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mismatchFrac_nonneg _ _ ω)]
        unfold mismatchFrac
        rw [inv_mul_le_iff₀ hN', mul_one]
        calc ∑ i, (if fg k i ω ≠ fl k i ω then (1 : ℝ) else 0) ≤ ∑ _i : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
          _ = N := by simp)
  have hint_ind : Integrable (Bad.indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hBadm
  have hsup_meas : Measurable fun ω => ⨆ k, |avg (fg k) ω - p k| :=
    Measurable.iSup fun k => ((hmeas_avg _ (hfg k)).sub_const _).abs
  have hint_sup : Integrable (fun ω => ⨆ k, |avg (fg k) ω - p k|) P := by
    refine Integrable.of_bound hsup_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ ⨆ k, |avg (fg k) ω - p k| :=
      le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hK⟩ (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine ciSup_le fun k => ?_
    have ha := havg01 (fg k) (h01g k) ω
    have hpk := hp k
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hpk.1, hpk.2]
  calc ∫ ω, (⨆ k, |avg (fg k) ω - p k|) ∂P
      ≤ ∫ ω, (t + Bad.indicator 1 ω + ∑ k, mismatchFrac (fg k) (fl k) ω) ∂P :=
        integral_mono hint_sup (((integrable_const t).add hint_ind).add
          (integrable_finsetSum _ fun k _ => hint_mis k)) hpt
    _ = t + P.real Bad + ∑ k, ∫ ω, mismatchFrac (fg k) (fl k) ω ∂P := by
        rw [integral_add (f := fun ω => t + Bad.indicator 1 ω)
            (g := fun ω => ∑ k, mismatchFrac (fg k) (fl k) ω)
            ((integrable_const t).add hint_ind) (integrable_finsetSum _ fun k _ => hint_mis k),
          integral_add (f := fun _ => t) (g := Bad.indicator 1) (integrable_const t) hint_ind,
          integral_const, integral_indicator_one hBadm,
          integral_finsetSum (f := fun k ω => mismatchFrac (fg k) (fl k) ω) _
            fun k _ => hint_mis k]
        simp
    _ ≤ t + K * ((m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2))) + K * δ := by
        have hB : P.real Bad ≤ K * ((m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2))) := by
          have hsub : Bad ⊆ ⋃ k, {ω | t ≤ |avg (fl k) ω - p k|} := by
            rintro ω ⟨k, hk⟩; exact Set.mem_iUnion.mpr ⟨k, hk⟩
          calc P.real Bad ≤ P.real (⋃ k, {ω | t ≤ |avg (fl k) ω - p k|}) :=
                measureReal_mono hsub (measure_ne_top _ _)
            _ ≤ ∑ k, P.real {ω | t ≤ |avg (fl k) ω - p k|} := measureReal_iUnion_fintype_le _
            _ ≤ ∑ _k : Fin K, (m + 1) * (2 * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2)) :=
                Finset.sum_le_sum fun k _ =>
                  measureReal_abs_avg_sub_ge_le hN m (hfl k) (h01l k) (hind k) (hmean k) ht
            _ = _ := by simp
        have hM : ∑ k, ∫ ω, mismatchFrac (fg k) (fl k) ω ∂P ≤ K * δ := by
          calc ∑ k, ∫ ω, mismatchFrac (fg k) (fl k) ω ∂P ≤ ∑ _k : Fin K, δ :=
                Finset.sum_le_sum fun k _ => integral_mismatchFrac_le hN (hfg k) (hfl k) (hδ k)
            _ = K * δ := by simp
        linarith

omit [MeasurableSpace Ω] in
/-- The fraction of a window above a grid point, as an average of indicators. -/
theorem histTailCurve_ofWindow_eq {K N : ℕ} (G : Fin (K + 1) → ℝ) (obs : Fin N → ℝ)
    (j : Fin (K + 1)) :
    (histTailCurve (HistDelayCurve.ofWindow G obs) j : ℝ)
      = (N : ℝ)⁻¹ * ∑ i, (if G j < obs i then (1 : ℝ) else 0) := by
  simp [histTailCurve, HistDelayCurve.ofWindow, tailCount, div_eq_inv_mul]

omit [MeasurableSpace Ω] in
/-- **Empirical tails of close windows.** The fractions of two windows above a grid point
differ by at most the fraction of the window where the windows differ. -/
theorem abs_histTailCurve_sub_le {K N : ℕ} (G : Fin (K + 1) → ℝ) (A B : Fin N → Ω → ℝ)
    (j : Fin (K + 1)) (ω : Ω) :
    |(histTailCurve (HistDelayCurve.ofWindow G fun i => A i ω) j : ℝ)
        - histTailCurve (HistDelayCurve.ofWindow G fun i => B i ω) j|
      ≤ mismatchFrac A B ω := by
  rw [histTailCurve_ofWindow_eq, histTailCurve_ofWindow_eq]
  unfold mismatchFrac
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
  by_cases h : A i ω = B i ω
  · simp [h]
  · rw [ite_eq_left h]
    split_ifs <;> norm_num

/-- **Mean tails of close windows.** The mean tail probabilities of two windows differ by
at most the largest probability that the windows differ at an index. -/
theorem abs_meanTail_sub_le [IsProbabilityMeasure P] {K N : ℕ} (hN : 0 < N)
    (G : Fin (K + 1) → ℝ) {A B : Fin N → Ω → ℝ} {δ : ℝ}
    (hδ : ∀ i, P.real {ω | A i ω ≠ B i ω} ≤ δ) (j : Fin (K + 1)) :
    |meanTail P G A j - meanTail P G B j| ≤ δ := by
  unfold meanTail
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hN',
    inv_mul_le_iff₀ hN']
  have hterm : ∀ i, |P.real {ω | G j < A i ω} - P.real {ω | G j < B i ω}|
      ≤ P.real {ω | A i ω ≠ B i ω} := by
    intro i
    have h1 : P.real {ω | G j < A i ω} ≤ P.real {ω | G j < B i ω} + P.real {ω | A i ω ≠ B i ω} :=
      (measureReal_mono (fun ω hω => by
        by_cases h : A i ω = B i ω
        · left; simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← h]; exact hω
        · right; exact h) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have h2 : P.real {ω | G j < B i ω} ≤ P.real {ω | G j < A i ω} + P.real {ω | A i ω ≠ B i ω} :=
      (measureReal_mono (fun ω hω => by
        by_cases h : A i ω = B i ω
        · left; simp only [Set.mem_ofPred_eq] at hω ⊢; rw [h]; exact hω
        · right; exact h) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith
  calc |∑ i, (P.real {ω | G j < A i ω} - P.real {ω | G j < B i ω})|
      ≤ ∑ i, |P.real {ω | G j < A i ω} - P.real {ω | G j < B i ω}| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => (hterm i).trans (hδ i)
    _ = N * δ := by simp

/-- **The coupled buffer search on dependent delays** (`dependent_coupledGridOpt_excess_le`).
Let each of the `R` speakers have a window of `N > 0` delays `X r i` that may depend on each
other, and let local delays `Y r i` equal them except with probability at most `δ` each and
be mutually independent within each residue class of their index modulo `m + 1`. On a
monotone grid with steps at most `Δ`, the search `coupledGridOpt` run on the empirical
costs of the windows of `X` chooses levels whose true objective exceeds that of some levels
in the range of the grid by more than `gridDiscErr + 2 W (η + η' + δ)` with probability at
most `R (2 (K + 1) (m + 1) exp (-2 ⌊N / (m + 1)⌋ η²) + δ / η')`. No independence of the
delays `X` themselves is assumed. -/
theorem dependent_coupledGridOpt_excess_le [IsProbabilityMeasure P] {R K N : ℕ} (hN : 0 < N)
    (m : ℕ) (c : Weights) (L_tgt : ℝ) {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ)
    (X Y : Fin R → Fin N → Ω → ℝ) (hX : ∀ r i, Measurable (X r i))
    (hY : ∀ r i, Measurable (Y r i))
    (hind : ∀ r b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => Y r i) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ r i, P.real {ω | X r i ω ≠ Y r i ω} ≤ δ) {W η η' : ℝ}
    (hW : 0 ≤ W) (hη : 0 ≤ η) (hη' : 0 < η') :
    P.real {ω | ∃ L : Fin R → ℝ, (∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) ∧
        coupledObj R c L_tgt (missCost P W X) L + gridDiscErr c L_tgt (G (Fin.last K)) Δ
          + 2 * (W * (η + η' + δ))
        < coupledObj R c L_tgt (missCost P W X)
            (coupledGridOpt c L_tgt G (empiricalMissCost W fun r i => X r i ω))}
      ≤ R * (2 * (K + 1) * (m + 1) * Real.exp (-2 * (N / (m + 1) : ℕ) * η ^ 2) + δ / η') := by
  set Bad : Fin R → Set Ω := fun r =>
    {ω | ∃ j, η ≤ |histTailCurve (HistDelayCurve.ofWindow G fun i => Y r i ω) j
      - meanTail P G (Y r) j|} ∪ {ω | η' ≤ mismatchFrac (X r) (Y r) ω} with hBad
  have hsub : {ω | ∃ L : Fin R → ℝ, (∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) ∧
        coupledObj R c L_tgt (missCost P W X) L + gridDiscErr c L_tgt (G (Fin.last K)) Δ
          + 2 * (W * (η + η' + δ))
        < coupledObj R c L_tgt (missCost P W X)
            (coupledGridOpt c L_tgt G (empiricalMissCost W fun r i => X r i ω))}
      ⊆ ⋃ r, Bad r := by
    rintro ω ⟨L, hL, hlt⟩
    by_contra hnot
    have hclose : ∀ r j, |empiricalMissCost W (fun r i => X r i ω) r (G j)
        - missCost P W X r (G j)| ≤ W * (η + η' + δ) := by
      intro r j
      have hr : ω ∉ Bad r := fun h => hnot (Set.mem_iUnion.2 ⟨r, h⟩)
      simp only [hBad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hr
      have h1 := abs_histTailCurve_sub_le G (X r) (Y r) j ω
      have h2 := hr.1 j
      have h3 := abs_meanTail_sub_le (P := P) hN G (A := Y r) (B := X r)
        (fun i => by simpa [ne_comm] using hδ r i) j
      have hmiss : missCost P W X r (G j) = W * meanTail P G (X r) j := rfl
      rw [empiricalMissCost_grid, hmiss, ← mul_sub, abs_mul, abs_of_nonneg hW]
      refine mul_le_mul_of_nonneg_left ?_ hW
      have htri := abs_sub_le
        (histTailCurve (HistDelayCurve.ofWindow G fun i => X r i ω) j : ℝ)
        (histTailCurve (HistDelayCurve.ofWindow G fun i => Y r i ω) j : ℝ)
        (meanTail P G (X r) j)
      have htri2 := abs_sub_le
        (histTailCurve (HistDelayCurve.ofWindow G fun i => Y r i ω) j : ℝ)
        (meanTail P G (Y r) j) (meanTail P G (X r) j)
      linarith [hr.2]
    have := coupledObj_le_of_close c L_tgt hG hΔ hstep
      (fun r => (missCost_antitone P hW X r).antitoneOn _)
      (fun r => empiricalMissCost_antitone hW (fun r i => X r i ω) r)
      (mul_nonneg hW (by linarith)) hclose L hL
    linarith
  calc _ ≤ P.real (⋃ r, Bad r) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ r, P.real (Bad r) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _r : Fin R, (2 * (K + 1) * (m + 1) * Real.exp (-2 * (N / (m + 1) : ℕ) * η ^ 2)
          + δ / η') := by
        refine Finset.sum_le_sum fun r _ => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
        · exact histTailCurve_concentration_residue hN m G (Y r) (hY r) (hind r) hη
        · exact measureReal_mismatchFrac_ge_le hN (hX r) (hY r) (hδ r) hη'
    _ = R * (2 * (K + 1) * (m + 1) * Real.exp (-2 * (N / (m + 1) : ℕ) * η ^ 2) + δ / η') := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The coupled buffer search on dependent delays that are only measurable up to null
sets** (`dependent_coupledGridOpt_excess_le₀`). The bound of
`dependent_coupledGridOpt_excess_le` holds for delays `X` and local delays `Y` that are
measurable up to sets of probability zero, as the delays of a random world are. -/
theorem dependent_coupledGridOpt_excess_le₀ [IsProbabilityMeasure P] {R K N : ℕ} (hN : 0 < N)
    (m : ℕ) (c : Weights) (L_tgt : ℝ) {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ)
    (X Y : Fin R → Fin N → Ω → ℝ) (hX : ∀ r i, AEMeasurable (X r i) P)
    (hY : ∀ r i, AEMeasurable (Y r i) P)
    (hind : ∀ r b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => Y r i) P)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ r i, P.real {ω | X r i ω ≠ Y r i ω} ≤ δ) {W η η' : ℝ}
    (hW : 0 ≤ W) (hη : 0 ≤ η) (hη' : 0 < η') :
    P.real {ω | ∃ L : Fin R → ℝ, (∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) ∧
        coupledObj R c L_tgt (missCost P W X) L + gridDiscErr c L_tgt (G (Fin.last K)) Δ
          + 2 * (W * (η + η' + δ))
        < coupledObj R c L_tgt (missCost P W X)
            (coupledGridOpt c L_tgt G (empiricalMissCost W fun r i => X r i ω))}
      ≤ R * (2 * (K + 1) * (m + 1) * Real.exp (-2 * (N / (m + 1) : ℕ) * η ^ 2) + δ / η') := by
  set X' : Fin R → Fin N → Ω → ℝ := fun r i => (hX r i).mk (X r i) with hX'
  set Y' : Fin R → Fin N → Ω → ℝ := fun r i => (hY r i).mk (Y r i) with hY'
  have hXe : ∀ r i, X r i =ᵐ[P] X' r i := fun r i => (hX r i).ae_eq_mk
  have hYe : ∀ r i, Y r i =ᵐ[P] Y' r i := fun r i => (hY r i).ae_eq_mk
  have hind' : ∀ r b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => Y' r i) P :=
    fun r b => (hind r b).congr fun i => hYe r i
  have hδ' : ∀ r i, P.real {ω | X' r i ω ≠ Y' r i ω} ≤ δ := by
    intro r i
    refine le_of_eq_of_le (measureReal_congr ?_) (hδ r i)
    filter_upwards [hXe r i, hYe r i] with ω h1 h2
    rw [← h1, ← h2]
  have hmiss : missCost P W X' = missCost P W X := by
    funext r x
    unfold missCost
    congr 3
    funext i
    refine measureReal_congr ?_
    filter_upwards [hXe r i] with ω h
    rw [← h]
  have hmain := dependent_coupledGridOpt_excess_le hN m c L_tgt hG hΔ hstep X' Y'
    (fun r i => (hX r i).measurable_mk) (fun r i => (hY r i).measurable_mk) hind' hδ0 hδ' hW
    hη hη'
  rw [hmiss] at hmain
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hmain
  have hall : ∀ᵐ ω ∂P, ∀ r i, X r i ω = X' r i ω :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => hXe r i
  filter_upwards [hall] with ω hω
  rintro ⟨L, hL, hlt⟩
  have hfun : (fun r i => X r i ω) = fun r i => X' r i ω := funext fun r => funext fun i => hω r i
  rw [hfun] at hlt
  exact ⟨L, hL, hlt⟩

end Dependent

/-! ## Windowed backlogs and redrawn values -/

section LocalBacklog

/-- The backlog at `t` seen within a window of length `W`: the largest
`X t - X s - (t - s)` over the times `s ∈ [t - W, t]`. -/
def backlogH (X : Time → ℝ) (W : ℝ) (t : Time) : ℝ :=
  sSup {x | ∃ s ∈ Set.Icc (t - W) t, x = X t - X s - (t - s)}

/-- For a path that never decreases, the values over the window are bounded above. -/
theorem bddAbove_backlogH_set {X : Time → ℝ} (hmono : Monotone X) (W : ℝ) (t : Time) :
    BddAbove {x | ∃ s ∈ Set.Icc (t - W) t, x = X t - X s - (t - s)} := by
  refine ⟨X t - X (t - W), ?_⟩
  rintro x ⟨s, hs, rfl⟩
  have := hmono hs.1
  linarith [hs.2]

/-- **The windowed backlog is not negative.** -/
theorem backlogH_nonneg {X : Time → ℝ} (hmono : Monotone X) {W : ℝ} (hW : 0 ≤ W) (t : Time) :
    0 ≤ backlogH X W t :=
  le_csSup (bddAbove_backlogH_set hmono W t) ⟨t, ⟨by linarith, le_rfl⟩, by ring⟩

/-- **The windowed backlog is at most the backlog**, when the backlog is finite (the set
of `X t - X s - (t - s)` over `s ≤ t` is bounded above). -/
theorem backlogH_le_backlog {X : Time → ℝ} {W : ℝ} (hW : 0 ≤ W) (t : Time)
    (hbdd : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)}) :
    backlogH X W t ≤ GenerativeWorld.backlog X t :=
  csSup_le_csSup hbdd ⟨0, t, ⟨by linarith, le_rfl⟩, by ring⟩ fun _ ⟨s, hs, hx⟩ => ⟨s, hs.2, hx⟩

/-- **A window that contains an empty backlog sees the whole backlog.** If the backlog at
some `s ∈ [t - W, t]` is zero, the backlog at `t` is its value over the window. -/
theorem backlogH_eq_backlog {X : Time → ℝ} (hmono : Monotone X) {W : ℝ} {t s : Time}
    (hs : s ∈ Set.Icc (t - W) t) (hzero : GenerativeWorld.IsBacklog X s 0) :
    backlogH X W t = GenerativeWorld.backlog X t := by
  have hW : 0 ≤ W := by linarith [hs.1, hs.2]
  have hBb := bddAbove_backlogH_set hmono W t
  -- every value over `u ≤ t` is at most a value over the window
  have hdom : ∀ u ≤ t, X t - X u - (t - u) ≤ backlogH X W t := by
    intro u hu
    rcases le_or_gt s u with hsu | hus
    · exact le_csSup hBb ⟨u, ⟨by linarith [hs.1], hu⟩, rfl⟩
    · have h1 : X s - X u - (s - u) ≤ 0 := hzero.1 ⟨u, hus.le, rfl⟩
      have h2 : X t - X s - (t - s) ≤ backlogH X W t := le_csSup hBb ⟨s, hs, rfl⟩
      linarith
  have hbdd : BddAbove {x | ∃ s ≤ t, x = X t - X s - (t - s)} :=
    ⟨backlogH X W t, by rintro x ⟨u, hu, rfl⟩; exact hdom u hu⟩
  refine le_antisymm (backlogH_le_backlog hW t hbdd) ?_
  exact csSup_le ⟨0, t, le_rfl, by ring⟩ fun x ⟨u, hu, hx⟩ => hx ▸ hdom u hu

/-- A tame path that never decreases has bounded backlogs: the set of
`X s - X u - (s - u)` over `u ≤ s` is bounded above at every `s`. -/
theorem bddAbove_of_tame {X : Time → ℝ} (hmono : Monotone X) (htame : Tame X) (s : Time) :
    BddAbove {x | ∃ u ≤ s, x = X s - X u - (s - u)} := by
  obtain ⟨B, hB⟩ := htame
  refine ⟨|X s - X 0| + B + 1 + |s|, ?_⟩
  rintro x ⟨u, hu, rfl⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · have := hmono hu0
    have := le_abs_self (X s - X 0)
    have := abs_nonneg s
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    linarith
  · set n := ⌈-u⌉₊ with hn
    have hn1 : -u ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < -u + 1 := Nat.ceil_lt_add_one (by linarith)
    have hXu : X (-(n : ℝ)) ≤ X u := hmono (by linarith)
    have hBn := hB n
    have := le_abs_self (X s - X 0)
    have := neg_abs_le s
    linarith

/-- **A window contains an empty backlog except with exponentially small probability.**
Let `X` be an episode process with sub-exponential episode lengths and
`rate (M - 1) < θ`. Probe the window `[t - W, t]` at `N` times `Δ > 0` apart, `N Δ ≤ W`.
For `β ≥ 0`, `S` and `n` with `n Δ + β + S ≤ N Δ`, the backlog is positive at every time of
the window with probability at most
`exp (-θ β) + exp (rate N Δ (M - 1) - θ S) + (1 - exp (-rate Δ)) ^ n`
(`measure_no_zero_backlog_le`): some probe finds the backlog empty. -/
theorem measure_no_zero_backlog_in_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) (t : Time) {W Δ : ℝ} (hΔ : 0 < Δ)
    (N n : ℕ) (hNW : (N : ℝ) * Δ ≤ W) {β S : ℝ} (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | ¬ ∃ u ∈ Set.Icc (t - W) t, GenerativeWorld.IsBacklog (X ω) u 0}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (rate * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(rate * Δ))) ^ n := by
  set t₀ := t - N * Δ with ht₀
  have hcover : {ω | ¬ ∃ u ∈ Set.Icc (t - W) t, GenerativeWorld.IsBacklog (X ω) u 0}
      ⊆ {ω | ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
        ∪ {ω | ¬ Tame (X ω)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, not_lt,
      not_not] at hnot
    obtain ⟨⟨k, hk, hk0⟩, htame⟩ := hnot
    set s := t₀ + ((k + 1 : ℕ) : ℝ) * Δ with hs
    have hsW : s ∈ Set.Icc (t - W) t := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      have hk0' : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> nlinarith
    have hb := bddAbove_of_tame (hX.monotone ω) htame s
    have hzero : GenerativeWorld.backlog (X ω) s = 0 :=
      le_antisymm hk0 (StreamingWorld.backlog_nonneg _ _)
    have hlub : GenerativeWorld.IsBacklog (X ω) s 0 := by
      have hne : ({x | ∃ u ≤ s, x = X ω s - X ω u - (s - u)} : Set ℝ).Nonempty :=
        ⟨0, s, le_rfl, by ring⟩
      have := isLUB_csSup hne hb
      unfold GenerativeWorld.backlog at hzero
      rw [hzero] at this
      exact this
    exact hω ⟨s, hsW, hlub⟩
  have hnull : P {ω | ¬ Tame (X ω)} = 0 := ae_iff.mp (ae_tame_of_subExp hX hμ hstab)
  calc P {ω | ¬ ∃ u ∈ Set.Icc (t - W) t, GenerativeWorld.IsBacklog (X ω) u 0}
      ≤ P {ω | ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)}
        + P {ω | ¬ Tame (X ω)} := (measure_mono hcover).trans (measure_union_le _ _)
    _ = P {ω | ∀ k < N, 0 < GenerativeWorld.backlog (X ω) (t₀ + ((k + 1 : ℕ) : ℝ) * Δ)} := by
        rw [hnull, add_zero]
    _ ≤ _ := measure_no_zero_backlog_le hX hμ hstab.le t₀ hΔ N n hβ hnN

/-- **The windowed backlog equals the backlog except with exponentially small
probability.** With the probes of `measure_no_zero_backlog_in_le`, the windowed backlog
differs from the backlog with probability at most
`exp (-θ β) + exp (rate N Δ (M - 1) - θ S) + (1 - exp (-rate Δ)) ^ n`: the window that
contains an empty backlog sees the whole backlog (`backlogH_eq_backlog`). -/
theorem measure_backlogH_ne_backlog_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) (t : Time) {W Δ : ℝ} (hΔ : 0 < Δ)
    (N n : ℕ) (hNW : (N : ℝ) * Δ ≤ W) {β S : ℝ} (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | backlogH (X ω) W t ≠ GenerativeWorld.backlog (X ω) t}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (rate * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(rate * Δ))) ^ n := by
  refine (measure_mono ?_).trans (measure_no_zero_backlog_in_le hX hμ hstab t hΔ N n hNW hβ hnN)
  intro ω hω
  rintro ⟨u, hu, hzero⟩
  exact hω (backlogH_eq_backlog (hX.monotone ω) hu hzero)

/-- The law of the sum of `n` lengths equal to one is the point mass at `n`. -/
theorem sumLaw_dirac_one_eq (n : ℕ) :
    GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [GenerativeWorld.sumLaw]
  | succ n ih =>
    show GenerativeWorld.sumLaw (Measure.dirac 1) n ∗ Measure.dirac 1
      = Measure.dirac ((n + 1 : ℕ) : ℝ)
    rw [ih, Measure.dirac_conv_dirac]
    push_cast
    rfl

/-- **A Poisson count stays still over a window with probability `exp (-rate τ)`.** For an
episode process with unit lengths and rate `rate`, the increment over a window of length
`τ ≥ 0` is below one with probability `exp (-rate τ)`. -/
theorem measure_inc_lt_one_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ}
    {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate (Measure.dirac 1) X P) (t : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    P {ω | X ω (t + τ) - X ω t < 1} = ENNReal.ofReal (Real.exp (-(rate * τ))) := by
  have hlaw := hX.law t (t + τ) (by linarith)
  change P ((fun ω => X ω (t + τ) - X ω t) ⁻¹' Set.Iio 1) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio, hlaw.map_eq]
  have e : rate * (t + τ - t) = rate * τ := by ring
  rw [e, GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Iio]
  have hterm : ∀ n : ℕ, (poissonMeasure (Real.toNNReal (rate * τ)) {n}
      • GenerativeWorld.sumLaw (Measure.dirac 1) n) (Set.Iio 1)
      = if n = 0 then poissonMeasure (Real.toNNReal (rate * τ)) {0} else 0 := by
    intro n
    rw [smul_apply, sumLaw_dirac_one_eq, Measure.dirac_apply' _ measurableSet_Iio]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : ¬ ((n : ℝ) < 1) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simp [Set.indicator, this, hn.ne']
  rw [tsum_congr hterm, tsum_ite_eq, poissonMeasure_singleton,
    Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hτ)]
  simp

/-- The value redrawn at the jumps of `count`, seen within a window of length `W`: the
current level when the count rises by at least one over `(t - W, t]`, and `0` otherwise. -/
def redrawnH (count : Time → ℝ) (level : ℤ → ℝ) (W : ℝ) (t : Time) : ℝ :=
  if 1 ≤ count t - count (t - W) then level ⌊count t⌋ else 0

/-- **The windowed redrawn value equals the redrawn value except with probability
`exp (-rate W)`**, for a Poisson count of rate `rate`: they differ only when the count
does not jump in the window. -/
theorem measure_redrawnH_ne_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ}
    {count : Ω → ℝ → ℝ} (hX : EpisodeProcess rate (Measure.dirac 1) count P)
    (level : Ω → ℤ → ℝ) (t : Time) {W : ℝ} (hW : 0 ≤ W) :
    P {ω | redrawnH (count ω) (level ω) W t ≠ StreamingWorld.redrawn (count ω) (level ω) t}
      ≤ ENNReal.ofReal (Real.exp (-(rate * W))) := by
  have hsub : {ω | redrawnH (count ω) (level ω) W t
        ≠ StreamingWorld.redrawn (count ω) (level ω) t}
      ⊆ {ω | count ω (t - W + W) - count ω (t - W) < 1} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_add_cancel]
    by_contra hge
    apply hω
    simp only [redrawnH, StreamingWorld.redrawn, ite_eq_left (not_lt.mp hge)]
  exact (measure_mono hsub).trans (measure_inc_lt_one_eq hX (t - W) hW).le

end LocalBacklog

/-! ## Independence of windowed values at times `W` apart -/

section WindowIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Independent blocks of an independent family.** If random variables indexed by the
pairs `(i, j)` are mutually independent, so are the blocks `(X i j)_j` for different `i`,
for countably many blocks of countably many variables each. -/
theorem iIndepFun_blocks [IsProbabilityMeasure P] {ι : Type*} [Countable ι] {κ : ι → Type*}
    [∀ i, Countable (κ i)] {β : Type*} [MeasurableSpace β] {X : (i : ι) → κ i → Ω → β}
    (hX : ∀ i j, AEMeasurable (X i j) P)
    (h : iIndepFun (fun p : (Σ i, κ i) => X p.1 p.2) P) :
    iIndepFun (fun i ω (j : κ i) => X i j ω) P := by
  have hblock : ∀ i, AEMeasurable (fun ω (j : κ i) => X i j ω) P := fun i =>
    aemeasurable_pi_iff.mpr fun j => hX i j
  have hpairs : AEMeasurable (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) P :=
    aemeasurable_pi_iff.mpr fun p => hX p.1 p.2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hblock]
  have hlaw := (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun p : (Σ i, κ i) => hX p.1 p.2)).mp h
  have hcurry : (fun ω (i : ι) (j : κ i) => X i j ω)
      = (MeasurableEquiv.piCurry (fun _ _ => β)) ∘ (fun ω (p : Σ i, κ i) => X p.1 p.2 ω) := by
    funext ω; rfl
  have hin : ∀ i, P.map (fun ω (j : κ i) => X i j ω)
      = Measure.infinitePi fun j => P.map (X i j) := fun i =>
    (iIndepFun_iff_map_fun_eq_infinitePi_map₀' (hX i)).mp
      (h.precomp (g := fun j : κ i => (⟨i, j⟩ : Σ i, κ i)) sigma_mk_injective)
  rw [hcurry, ← AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.piCurry (fun _ _ => β)).measurable.aemeasurable hpairs, hlaw]
  have hc := Measure.infinitePi_map_piCurry (X := fun _ _ => β) (fun i j => P.map (X i j))
  rw [hc]
  simp only [hin]

/-- The place of a time among the sorted times does not decrease with the time. -/
theorem timeIndex_mono {I : Finset ℝ} {x y : ℝ} (hx : x ∈ insert 0 I) (hy : y ∈ insert 0 I)
    (hxy : x ≤ y) : timeIndex I x ≤ timeIndex I y := by
  by_contra hlt
  have h1 := sortedTimes_monotone I (le_of_lt (not_le.mp hlt))
  rw [sortedTimes_timeIndex hx, sortedTimes_timeIndex hy] at h1
  have hxy' : x = y := le_antisymm hxy h1
  subst hxy'
  exact lt_irrefl _ (not_le.mp hlt)

/-- **Increments over the sorted times add up.** -/
theorem sub_eq_sum_sortedTimes {I : Finset ℝ} (f : ℝ → ℝ) {x y : ℝ} (hx : x ∈ insert 0 I)
    (hy : y ∈ insert 0 I) (hxy : x ≤ y) :
    f y - f x = ∑ l ∈ Finset.Ico (timeIndex I x) (timeIndex I y),
      (f (sortedTimes I (l + 1)) - f (sortedTimes I l)) := by
  rw [Finset.sum_Ico_eq_sub _ (timeIndex_mono hx hy hxy),
    Finset.sum_range_sub (fun l => f (sortedTimes I l)),
    Finset.sum_range_sub (fun l => f (sortedTimes I l)),
    sortedTimes_timeIndex hx, sortedTimes_timeIndex hy]
  ring

/-- **Increments over disjoint windows are independent.** Let `X` have independent
increments, and let the windows `[a k, b k]`, for `k` in a finite set `I`, follow one
another (`b k ≤ a k'` for `k < k'`). For finitely many times `s` in each window, the vectors
of increments `X (b k) - X s` are mutually independent across the windows. -/
theorem iIndepFun_window_increments [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : HasIndepIncrements X P) (hXm : ∀ t, AEMeasurable (X t) P) (I : Finset ℕ)
    {a b : ℕ → ℝ} (hdisj : ∀ k k', k < k' → b k ≤ a k') (J : I → Finset ℝ)
    (hJ : ∀ k, ∀ s ∈ J k, a k ≤ s ∧ s ≤ b k) :
    iIndepFun (fun (k : I) ω (s : J k) => X (b k) ω - X s ω) P := by
  classical
  set T : Finset ℝ := I.attach.biUnion (fun k => insert (a k) (insert (b k) (J k))) with hT
  have hmemT : ∀ (k : I) x, x = a k ∨ x = b k ∨ x ∈ J k → x ∈ insert 0 T := by
    intro k x hx
    apply Finset.mem_insert_of_mem
    rw [hT, Finset.mem_biUnion]
    refine ⟨k, Finset.mem_attach _ _, ?_⟩
    rcases hx with h | h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have ha : ∀ k : I, a k ∈ insert 0 T := fun k => hmemT k _ (Or.inl rfl)
  have hb : ∀ k : I, b k ∈ insert 0 T := fun k => hmemT k _ (Or.inr (Or.inl rfl))
  have hs : ∀ (k : I) (s : J k), (s : ℝ) ∈ insert 0 T := fun k s => hmemT k _ (Or.inr (Or.inr s.2))
  set G : I → Finset ℕ := fun k => Finset.Ico (timeIndex T (a k)) (timeIndex T (b k)) with hG
  have hGdisj : ∀ k k' : I, k ≠ k' → Disjoint (G k) (G k') := by
    intro k k' hne
    have hne' : (k : ℕ) ≠ k' := fun h => hne (Subtype.ext h)
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [hG, Finset.mem_Ico] at hl hl'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have := timeIndex_mono (hb k) (ha k') (hdisj k k' hlt)
      omega
    · have := timeIndex_mono (hb k') (ha k) (hdisj k' k hlt)
      omega
  set Δ : ℕ → Ω → ℝ := fun l ω => X (sortedTimes T (l + 1)) ω - X (sortedTimes T l) ω
    with hΔdef
  have hΔ : iIndepFun Δ P := hX.nat (sortedTimes_monotone T)
  have hΔm : ∀ l, AEMeasurable (Δ l) P := fun l => (hXm _).sub (hXm _)
  have hpairs : iIndepFun (fun p : (Σ k : I, {l // l ∈ G k}) => Δ (p.2 : ℕ)) P := by
    refine hΔ.precomp (g := fun p : (Σ k : I, {l // l ∈ G k}) => (p.2 : ℕ)) ?_
    rintro ⟨k, l⟩ ⟨k', l'⟩ h
    simp only at h
    have hk : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hGdisj k k' hne) l.2 (h ▸ l'.2)
    subst hk
    have hl : l = l' := Subtype.ext h
    subst hl
    rfl
  have hblocks := iIndepFun_blocks (X := fun (k : I) (l : {l // l ∈ G k}) => Δ (l : ℕ))
    (fun k l => hΔm _) hpairs
  set ψ : (k : I) → ({l // l ∈ G k} → ℝ) → (J k → ℝ) := fun k v s =>
    ∑ l ∈ (G k).attach, if timeIndex T s ≤ (l : ℕ) then v l else 0 with hψ
  have hψm : ∀ k, Measurable (ψ k) := fun k => by
    refine measurable_pi_iff.mpr fun s => Finset.measurable_sum _ fun l _ => ?_
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hcomp := hblocks.comp ψ hψm
  have heq : (fun (k : I) => ψ k ∘ fun ω (l : {l // l ∈ G k}) => Δ (l : ℕ) ω)
      = fun (k : I) ω (s : J k) => X (b k) ω - X s ω := by
    funext k ω s
    have hsJ := hJ k s s.2
    rw [sub_eq_sum_sortedTimes (fun t => X t ω) (hs k s) (hb k) hsJ.2]
    simp only [Function.comp_apply, hψ, hΔdef]
    rw [Finset.sum_attach (G k) (fun l => if timeIndex T s ≤ l then
      X (sortedTimes T (l + 1)) ω - X (sortedTimes T l) ω else 0), ← Finset.sum_filter]
    congr 1
    have hlo := timeIndex_mono (ha k) (hs k s) hsJ.1
    ext l
    simp only [hG, Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [← heq]
  exact hcomp

/-- The rational offsets in `[0, W]`, over which the windowed backlog of a path that is
continuous from the right takes its supremum. -/
abbrev WindowOffset (W : ℝ) := {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ W}

/-- **The windowed backlog over rational offsets.** For a path that never decreases and is
continuous from the right, the windowed backlog is the supremum of
`X t - X (t - q) - q` over the rationals `q ∈ [0, W]`. -/
theorem backlogH_eq_iSup {X : ℝ → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {W : ℝ} (hW : 0 ≤ W) (t : ℝ) :
    backlogH X W t = ⨆ q : WindowOffset W, (X t - X (t - (q : ℚ)) - (q : ℚ)) := by
  have _ : Nonempty (WindowOffset W) := ⟨⟨0, le_rfl, by simpa using hW⟩⟩
  have hbddR : BddAbove (Set.range fun q : WindowOffset W => X t - X (t - (q : ℚ)) - (q : ℚ)) := by
    refine ⟨X t - X (t - W), ?_⟩
    rintro x ⟨q, rfl⟩
    have h1 := hmono (show t - W ≤ t - ((q : ℚ) : ℝ) by linarith [q.2.2])
    have h2 : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2.1
    linarith
  have hbddS := bddAbove_backlogH_set hmono W t
  unfold backlogH
  apply le_antisymm
  · refine csSup_le ⟨0, t, ⟨by linarith, le_rfl⟩, by ring⟩ ?_
    rintro x ⟨s, hs, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rcases eq_or_lt_of_le hs.2 with hst | hst
    · have h0 := le_ciSup hbddR ⟨0, le_rfl, by simpa using hW⟩
      simp only [Rat.cast_zero, sub_zero] at h0
      rw [hst]
      linarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hright s) ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - s - δ) < t - s by
        rw [max_lt_iff]; constructor <;> linarith)
      have hq0 : (0 : ℝ) ≤ q := le_trans (le_max_left _ _) hq1.le
      have hqW : (q : ℝ) ≤ W := by linarith [hs.1]
      have hmem : t - (q : ℝ) ∈ Set.Ici s := by simp only [Set.mem_Ici]; linarith
      have hdist : dist (t - (q : ℝ)) s < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (t - s - δ)]
      have hX := hball hmem hdist
      rw [Real.dist_eq, abs_lt] at hX
      have hle := le_ciSup hbddR ⟨q, by exact_mod_cast hq0, hqW⟩
      simp only at hle
      linarith [hX.2]
  · refine ciSup_le fun q => le_csSup hbddS ⟨t - (q : ℚ), ⟨by linarith [q.2.2], by
      have : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2.1
      linarith⟩, by ring⟩

/-- **Windowed backlogs at times `W` apart are independent** (`iIndepFun_backlogH_spaced`).
For an episode process, the backlogs seen within the windows `[t₀ + (k - 1) W, t₀ + k W]`,
`k = 0, 1, 2, …`, are mutually independent: each is a function of the increments of the
path within its window (`backlogH_eq_iSup`), and the increments within windows that follow
one another are independent (`iIndepFun_window_increments`). -/
theorem iIndepFun_backlogH_spaced [IsProbabilityMeasure P] {rate : ℝ} {μ : Measure ℝ}
    {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P) {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) :
    iIndepFun (fun (k : ℕ) ω => backlogH (X ω) W (t₀ + k * W)) P := by
  classical
  set V : (k : ℕ) → WindowOffset W → Ω → ℝ := fun k q ω =>
    X ω (t₀ + k * W) - X ω (t₀ + k * W - (q : ℚ)) with hVdef
  have hVm : ∀ k q, AEMeasurable (V k q) P := fun k q =>
    (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  have hfin : ∀ (I : Finset ℕ) (J : (k : I) → Finset (WindowOffset W)),
      iIndepFun (fun (k : I) ω (q : J k) => V k q ω) P := by
    intro I J
    set J' : I → Finset ℝ := fun k =>
      (J k).image fun q : WindowOffset W => t₀ + ((k : ℕ) : ℝ) * W - ((q.1 : ℚ) : ℝ)
    have hwin := iIndepFun_window_increments (X := fun t ω => X ω t) hX.increments
      (fun t => hX.aemeasurable_eval t) I (a := fun k => t₀ + k * W - W)
      (b := fun k => t₀ + k * W) (fun k k' hkk' => by
        have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
        nlinarith) J' (fun k s hs => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hs
        have h1 : (0 : ℝ) ≤ ((q : ℚ) : ℝ) := by exact_mod_cast q.2.1
        exact ⟨by linarith [q.2.2], by linarith⟩)
    set ρ : (k : I) → (J' k → ℝ) → (J k → ℝ) := fun k v q =>
      v ⟨t₀ + (k : ℕ) * W - (q.1 : ℚ), Finset.mem_image_of_mem _ q.2⟩
    have hρ : ∀ k, Measurable (ρ k) := fun k => measurable_pi_iff.mpr fun q => measurable_pi_apply _
    exact hwin.comp ρ hρ
  have hV : iIndepFun (fun (k : ℕ) ω (q : WindowOffset W) => V k q ω) P :=
    iIndepFun.iIndepFun_process₀ hVm hfin
  set Φ : (WindowOffset W → ℝ) → ℝ := fun v => ⨆ q : WindowOffset W, (v q - (q : ℚ))
  have hΦ : Measurable Φ := Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
  have hcomp := hV.comp (fun _ => Φ) (fun _ => hΦ)
  have heq : (fun (k : ℕ) => Φ ∘ fun ω (q : WindowOffset W) => V k q ω)
      = fun (k : ℕ) ω => backlogH (X ω) W (t₀ + k * W) := by
    funext k ω
    simp only [Function.comp_apply, Φ, hVdef]
    rw [backlogH_eq_iSup (hX.monotone ω) (hX.rightContinuous ω) hW]
  rw [← heq]
  exact hcomp

/-- **An i.i.d. sequence read at independent, distinct random indices.** If the entries of
`X` are independent with law `μ`, and the random index map `K ω : κ → ι` is independent of
`X` and injective, then the entries `X ω (K ω k)` are independent with law `μ`. -/
theorem hasLaw_eval_injIndex [IsProbabilityMeasure P] {ι κ : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable κ] [MeasurableSpace κ]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {K : Ω → κ → ι}
    (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P) (hK : AEMeasurable K P)
    (hind : IndepFun K X P) (hinj : ∀ ω, Function.Injective (K ω)) :
    HasLaw (fun ω k => X ω (K ω k)) (Measure.infinitePi fun _ : κ => μ) P := by
  classical
  have hXm := hX.aemeasurable
  have hev : Measurable fun p : (ι → ℝ) × (κ → ι) => fun k => p.1 (p.2 k) := by
    refine measurable_pi_iff.mpr fun k => ?_
    have h : Measurable fun p : (ι → ℝ) × ι => p.1 p.2 :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply i
    exact h.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hZ : AEMeasurable (fun ω k => X ω (K ω k)) P := hev.comp_aemeasurable (hXm.prodMk hK)
  refine ⟨hZ, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply_of_aemeasurable hZ (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  -- split according to the indices of the coordinates of `s`
  set E : (s → ι) → Set Ω := fun v => (fun ω => fun k : s => K ω k) ⁻¹' {v} with hE
  have hEm : ∀ v, NullMeasurableSet (E v) P := fun v =>
    (aemeasurable_pi_iff.mpr fun k : s => (measurable_pi_apply (k : κ)).comp_aemeasurable hK)
      |>.nullMeasurable (measurableSet_singleton v)
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun v w hvw =>
    Set.disjoint_left.mpr fun ω hv hw => hvw ((Set.mem_singleton_iff.mp hv).symm.trans
      (Set.mem_singleton_iff.mp hw))
  have hcover : (⋃ v, E v) = Set.univ := Set.eq_univ_of_forall fun ω =>
    Set.mem_iUnion.mpr ⟨fun k : s => K ω k, rfl⟩
  set A : (s → ι) → Set (ι → ℝ) := fun v => {x | ∀ k : s, x (v k) ∈ t k} with hA
  have hAm : ∀ v, MeasurableSet (A v) := fun v => by
    have : A v = ⋂ k : s, (fun x : ι → ℝ => x (v k)) ⁻¹' t k := by ext x; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun k => measurable_pi_apply _ (ht k)
  have hset : (fun ω k => X ω (K ω k)) ⁻¹' Set.pi ↑s t = ⋃ v, E v ∩ X ⁻¹' A v := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_inter_iff,
      hE, Set.mem_singleton_iff, hA]
    constructor
    · intro h
      exact ⟨fun k : s => K ω k, rfl, fun k => h k k.2⟩
    · rintro ⟨v, hv, hx⟩ k hk
      have := hx ⟨k, hk⟩
      rwa [← hv] at this
  have hterm : ∀ v, P (E v ∩ X ⁻¹' A v) = P (E v) * ∏ k ∈ s, μ (t k) := by
    intro v
    by_cases hv : Function.Injective v
    · have hEpre : E v = K ⁻¹' {f : κ → ι | ∀ k : s, f k = v k} := by
        ext ω; simp only [hE, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          funext_iff]
      have hmeasF : MeasurableSet {f : κ → ι | ∀ k : s, f k = v k} := by
        have : {f : κ → ι | ∀ k : s, f k = v k} = ⋂ k : s, (fun f : κ → ι => f k) ⁻¹' {v k} := by
          ext f; simp
        rw [this]
        exact MeasurableSet.iInter fun k => measurable_pi_apply _ (measurableSet_singleton _)
      rw [hEpre, hind.measure_inter_preimage_eq_mul _ _ hmeasF (hAm v),
        ← Measure.map_apply_of_aemeasurable hXm (hAm v), hX.map_eq]
      congr 1
      have hmapinj := Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ι => μ) (f := v) hv
      have hApre : A v = (fun x : ι → ℝ => fun k : s => x (v k)) ⁻¹' Set.pi Set.univ
          (fun k : s => t k) := by
        ext x; simp [hA]
      rw [hApre, ← Measure.map_apply (f := fun x : ι → ℝ => fun k : s => x (v k))
        (measurable_pi_iff.mpr fun k => measurable_pi_apply _)
        (MeasurableSet.univ_pi fun k => ht k), hmapinj,
        Measure.infinitePi_pi_univ (fun _ : s => μ) (fun k => ht k)]
      rw [tprod_fintype, ← s.prod_coe_sort]
    · -- a non-injective index vector is never taken
      have hempty : E v = ∅ := by
        ext ω
        simp only [hE, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hω
        apply hv
        intro a b hab
        have := hinj ω (show K ω a = K ω b by
          have ha := congrFun hω a; have hb := congrFun hω b
          rw [ha, hb, hab])
        exact Subtype.ext this
      rw [hempty, Set.empty_inter, measure_empty, zero_mul]
  rw [hset, measure_iUnion₀ ((hdisj.mono fun v w h => h.mono Set.inter_subset_left
      Set.inter_subset_left).mono fun _ _ h => h.aedisjoint)
    (fun v => (hEm v).inter (hXm.nullMeasurable (hAm v)))]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint) hEm,
    hcover, measure_univ, one_mul]

/-- The index of the level used at `t₀ + k W` by the windowed redrawn value: the current
index `⌊count (t₀ + k W)⌋` when the count rises by at least one over the window
`(t₀ + k W - W, t₀ + k W]`, and otherwise the index `-(k + 1)`, which no time from `0` on
uses. -/
def freshIndex (count : ℝ → ℝ) (W t₀ : ℝ) (k : ℕ) : ℤ :=
  if 1 ≤ count (t₀ + k * W) - count (t₀ + k * W - W) then ⌊count (t₀ + k * W)⌋
  else -((k : ℤ) + 1)

/-- The windowed redrawn value with a fresh level when the count does not jump in the
window: the level of index `freshIndex count W t₀ k`. -/
def redrawnFresh (count : ℝ → ℝ) (level : ℤ → ℝ) (W t₀ : ℝ) (k : ℕ) : ℝ :=
  level (freshIndex count W t₀ k)

/-- **The fresh indices are distinct.** For a count that starts at zero and never
decreases, and windows that start at or after time `0`, different windows use different
levels. -/
theorem freshIndex_injective {count : ℝ → ℝ} (hmono : Monotone count) (hzero : count 0 = 0)
    {W t₀ : ℝ} (hW : 0 ≤ W) (ht₀ : W ≤ t₀) : Function.Injective (freshIndex count W t₀) := by
  have hstart : ∀ k : ℕ, 0 ≤ count (t₀ + k * W - W) := fun k => by
    have h := hmono (show (0 : ℝ) ≤ t₀ + k * W - W by
      have : (0 : ℝ) ≤ k * W := mul_nonneg (Nat.cast_nonneg k) hW
      linarith)
    rwa [hzero] at h
  have hpos : ∀ k : ℕ, 1 ≤ count (t₀ + k * W) - count (t₀ + k * W - W) →
      1 ≤ ⌊count (t₀ + k * W)⌋ := fun k hk => by
    rw [Int.le_floor]; push_cast; linarith [hstart k]
  have hlt : ∀ k k' : ℕ, k < k' → 1 ≤ count (t₀ + k' * W) - count (t₀ + k' * W - W) →
      ⌊count (t₀ + k * W)⌋ < ⌊count (t₀ + k' * W)⌋ := by
    intro k k' hkk' hk'
    have hle : t₀ + k * W ≤ t₀ + k' * W - W := by
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
      nlinarith
    have h1 := hmono hle
    have h2 : count (t₀ + k * W) + 1 ≤ count (t₀ + k' * W) := by linarith
    calc ⌊count (t₀ + k * W)⌋ < ⌊count (t₀ + k * W)⌋ + 1 := lt_add_one _
      _ = ⌊count (t₀ + k * W) + 1⌋ := (Int.floor_add_one _).symm
      _ ≤ ⌊count (t₀ + k' * W)⌋ := Int.floor_mono h2
  intro k k' h
  unfold freshIndex at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkk' | hkk'
  · split_ifs at h with h1 h2 h2
    · exact absurd h (hlt k k' hkk' h2).ne
    · have := hpos k h1; omega
    · have := hpos k' h2; omega
    · omega
  · split_ifs at h with h1 h2 h2
    · exact absurd h.symm (hlt k' k hkk' h1).ne
    · have := hpos k h1; omega
    · have := hpos k' h2; omega
    · omega

/-- The fresh indices are a measurable function of the count path. -/
theorem measurable_freshIndex (W t₀ : ℝ) :
    Measurable fun c : ℝ → ℝ => fun k : ℕ => freshIndex c W t₀ k := by
  classical
  refine measurable_pi_iff.mpr fun k => ?_
  unfold freshIndex
  have hd : Measurable fun c : ℝ → ℝ => c (t₀ + k * W) - c (t₀ + k * W - W) :=
    (measurable_pi_apply (t₀ + k * W)).sub (measurable_pi_apply (t₀ + k * W - W))
  exact Measurable.ite (measurableSet_le measurable_const hd)
    (Int.measurable_floor.comp (measurable_pi_apply _)) measurable_const

/-- **The windowed redrawn values with fresh levels are i.i.d.** For a Poisson count of
redraws, independent of i.i.d. levels of law `μ`, the windowed redrawn values at the times
`t₀ + k W`, `t₀ ≥ W ≥ 0`, are independent with law `μ`: they read the levels at distinct
indices chosen from the count alone (`hasLaw_eval_injIndex`). -/
theorem hasLaw_redrawnFresh [IsProbabilityMeasure P] {rate : ℝ} {count : Ω → ℝ → ℝ}
    {level : Ω → ℤ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcount : EpisodeProcess rate (Measure.dirac 1) count P) (hpath : AEMeasurable count P)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P) (hind : IndepFun count level P)
    {W t₀ : ℝ} (hW : 0 ≤ W) (ht₀ : W ≤ t₀) :
    HasLaw (fun ω k => redrawnFresh (count ω) (level ω) W t₀ k)
      (Measure.infinitePi fun _ : ℕ => μ) P :=
  hasLaw_eval_injIndex (K := fun ω k => freshIndex (count ω) W t₀ k) hlevel
    ((measurable_freshIndex W t₀).comp_aemeasurable hpath)
    (hind.comp (measurable_freshIndex W t₀) measurable_id)
    (fun ω => freshIndex_injective (hcount.monotone ω) (hcount.zero ω) hW ht₀)

/-- **Windowed redrawn values at times `W` apart are independent**
(`iIndepFun_redrawnFresh_spaced`). -/
theorem iIndepFun_redrawnFresh_spaced [IsProbabilityMeasure P] {rate : ℝ}
    {count : Ω → ℝ → ℝ} {level : Ω → ℤ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcount : EpisodeProcess rate (Measure.dirac 1) count P) (hpath : AEMeasurable count P)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P) (hind : IndepFun count level P)
    {W t₀ : ℝ} (hW : 0 ≤ W) (ht₀ : W ≤ t₀) :
    iIndepFun (fun (k : ℕ) ω => redrawnFresh (count ω) (level ω) W t₀ k) P := by
  have hlaw := hasLaw_redrawnFresh hcount hpath hlevel hind hW ht₀
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ => μ) (fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).hasLaw.fun_comp hlaw)
    hlaw.aemeasurable).mpr hlaw

/-- **The windowed redrawn value equals the redrawn value except with probability
`exp (-rate W)`:** they differ only when the count does not jump in the window. -/
theorem measure_redrawnFresh_ne_le {rate : ℝ} {count : Ω → ℝ → ℝ}
    (hcount : EpisodeProcess rate (Measure.dirac 1) count P) (level : Ω → ℤ → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (t₀ : ℝ) (k : ℕ) :
    P {ω | redrawnFresh (count ω) (level ω) W t₀ k
        ≠ StreamingWorld.redrawn (count ω) (level ω) (t₀ + k * W)}
      ≤ ENNReal.ofReal (Real.exp (-(rate * W))) := by
  have hsub : {ω | redrawnFresh (count ω) (level ω) W t₀ k
        ≠ StreamingWorld.redrawn (count ω) (level ω) (t₀ + k * W)}
      ⊆ {ω | count ω (t₀ + k * W - W + W) - count ω (t₀ + k * W - W) < 1} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_add_cancel]
    by_contra hge
    apply hω
    simp only [redrawnFresh, freshIndex, StreamingWorld.redrawn, ite_eq_left (not_lt.mp hge)]
  exact (measure_mono hsub).trans (measure_inc_lt_one_eq hcount (t₀ + k * W - W) hW).le

/-- The decay rate per probe of the closed form `measure_backlogH_ne_backlog_le_exp`:
`(1 - ρ) / 4 · min (θ log 2 / rate) (log 2)`, with `ρ = rate (M - 1) / θ`. -/
def backlogHDecay (rate θ M : ℝ) : ℝ :=
  (1 - rate * (M - 1) / θ) / 4 * min (θ * Real.log 2 / rate) (Real.log 2)

/-- **A window contains an empty backlog, in closed form.** For an episode process with rate
`rate > 0`, sub-exponential episode lengths and `rate (M - 1) < θ`, a window of length at
least `N log 2 / rate` contains an empty backlog except with probability at most
`4 exp (-γ N)`, `γ = backlogHDecay rate θ M > 0`: probes `log 2 / rate` apart. -/
theorem measure_no_zero_backlog_in_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) (hrate : 0 < rate) (t : Time) (N : ℕ)
    {W : ℝ} (hNW : (N : ℝ) * (Real.log 2 / rate) ≤ W) :
    P {ω | ¬ ∃ u ∈ Set.Icc (t - W) t, GenerativeWorld.IsBacklog (X ω) u 0}
      ≤ ENNReal.ofReal (4 * Real.exp (-(backlogHDecay rate θ M * N))) := by
  have hθ := hμ.θ_pos
  have hM1 : 0 ≤ M - 1 := by linarith [hμ.one_le_M]
  set ρ := rate * (M - 1) / θ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hrate.le hM1) hθ.le
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hθ]; exact hstab
  set Δ := Real.log 2 / rate with hΔ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΔ0 : 0 < Δ := div_pos hlog2 hrate
  set x : ℝ := N * Δ with hx
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) hΔ0.le
  set n : ℕ := ⌊(1 - ρ) * N / 4⌋₊ with hn
  have hnle : (n : ℝ) ≤ (1 - ρ) * N / 4 := Nat.floor_le (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith)
  have hnge : (1 - ρ) * N / 4 - 1 ≤ n := by
    have := Nat.lt_floor_add_one ((1 - ρ) * N / 4); linarith
  have hbudget : n * Δ + (1 - ρ) * x / 4 + (1 + ρ) * x / 2 ≤ N * Δ := by
    have : (n : ℝ) * Δ ≤ (1 - ρ) * N / 4 * Δ := mul_le_mul_of_nonneg_right hnle hΔ0.le
    rw [hx]; nlinarith
  have hβ : 0 ≤ (1 - ρ) * x / 4 := by nlinarith
  have hmain := measure_no_zero_backlog_in_le hX hμ hstab t hΔ0 N n hNW hβ hbudget
  -- the three terms
  set a := θ * Δ * (1 - ρ) / 4 with ha
  set b := Real.log 2 * (1 - ρ) / 4 with hb
  have hγ : backlogHDecay rate θ M = min a b := by
    unfold backlogHDecay
    rw [← hρ, mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ (1 - ρ) / 4), ha, hb, hΔ]
    congr 1 <;> ring
  have hT1 : Real.exp (-θ * ((1 - ρ) * x / 4)) ≤ Real.exp (-(min a b * N)) := by
    refine Real.exp_le_exp.mpr ?_
    have : min a b * N ≤ a * N := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
    rw [ha] at this ⊢; rw [hx]; nlinarith
  have hT2 : Real.exp (rate * x * (M - 1) - θ * ((1 + ρ) * x / 2))
      ≤ Real.exp (-(min a b * N)) := by
    refine Real.exp_le_exp.mpr ?_
    have hrM : rate * (M - 1) = θ * ρ := by rw [hρ]; field_simp
    have : min a b * N ≤ a * N := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
    rw [ha] at this
    have e : rate * x * (M - 1) - θ * ((1 + ρ) * x / 2) = -(θ * (1 - ρ) * x / 2) := by
      rw [show rate * x * (M - 1) = (rate * (M - 1)) * x by ring, hrM]; ring
    rw [e, hx]
    nlinarith [mul_nonneg (mul_nonneg hθ.le (by linarith : (0 : ℝ) ≤ 1 - ρ)) hx0]
  have hhalf : 1 - Real.exp (-(rate * Δ)) = 1 / 2 := by
    rw [hΔ, mul_div_cancel₀ _ hrate.ne', Real.exp_neg, Real.exp_log two_pos]; norm_num
  have hT3 : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-(min a b * N)) := by
    have hpow : (1 / 2 : ℝ) ^ n = Real.exp (n * -Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log two_pos]; norm_num
    rw [hpow]
    have h1 : (n : ℝ) * -Real.log 2 ≤ -(b * N) + Real.log 2 := by
      rw [hb]; nlinarith
    have h2 : -(b * N) ≤ -(min a b * N) := by
      have := mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg N); linarith
    calc Real.exp (n * -Real.log 2) ≤ Real.exp (-(b * N) + Real.log 2) := Real.exp_le_exp.mpr h1
      _ = 2 * Real.exp (-(b * N)) := by
          rw [Real.exp_add, Real.exp_log two_pos, mul_comm]
      _ ≤ 2 * Real.exp (-(min a b * N)) := by
          gcongr
  rw [hhalf] at hmain
  refine hmain.trans ?_
  rw [hγ, ← ENNReal.ofReal_pow (by norm_num)]
  calc ENNReal.ofReal (Real.exp (-θ * ((1 - ρ) * x / 4)))
        + ENNReal.ofReal (Real.exp (rate * (N * Δ) * (M - 1) - θ * ((1 + ρ) * x / 2)))
        + ENNReal.ofReal ((1 / 2 : ℝ) ^ n)
      ≤ ENNReal.ofReal (Real.exp (-(min a b * N))) + ENNReal.ofReal (Real.exp (-(min a b * N)))
        + ENNReal.ofReal (2 * Real.exp (-(min a b * N))) := by
        gcongr
    _ = ENNReal.ofReal (4 * Real.exp (-(min a b * N))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring


/-- **The windowed backlog in closed form.** For an episode process with rate `rate > 0`,
sub-exponential episode lengths and `rate (M - 1) < θ`, a window of length at least
`N log 2 / rate` sees the whole backlog except with probability at most
`4 exp (-γ N)`, `γ = backlogHDecay rate θ M > 0` (`measure_no_zero_backlog_in_le_exp`). -/
theorem measure_backlogH_ne_backlog_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) (hrate : 0 < rate) (t : Time) (N : ℕ)
    {W : ℝ} (hNW : (N : ℝ) * (Real.log 2 / rate) ≤ W) :
    P {ω | backlogH (X ω) W t ≠ GenerativeWorld.backlog (X ω) t}
      ≤ ENNReal.ofReal (4 * Real.exp (-(backlogHDecay rate θ M * N))) := by
  refine (measure_mono ?_).trans (measure_no_zero_backlog_in_le_exp hX hμ hstab hrate t N hNW)
  intro ω hω
  rintro ⟨u, hu, hzero⟩
  exact hω (backlogH_eq_backlog (hX.monotone ω) hu hzero)

/-- The decay rate of `measure_backlogH_ne_backlog_le_exp` is positive. -/
theorem backlogHDecay_pos {rate θ M : ℝ} (hrate : 0 < rate) (hθ : 0 < θ)
    (hstab : rate * (M - 1) < θ) : 0 < backlogHDecay rate θ M := by
  unfold backlogHDecay
  have hρ : rate * (M - 1) / θ < 1 := by rw [div_lt_one hθ]; exact hstab
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : 0 < min (θ * Real.log 2 / rate) (Real.log 2) :=
    lt_min (div_pos (mul_pos hθ hlog2) hrate) hlog2
  have h1 : 0 < (1 - rate * (M - 1) / θ) / 4 := by linarith
  positivity

end WindowIndependence

/-! ## Windows around a message -/

section LocalDelay

/-- The backlog at `t` seen since the time `a`: the largest `X t - X u - (t - u)` over the
times `u ∈ [a, t]`, the windowed backlog over the window `[a, t]`. -/
def backlogSince (X : Time → ℝ) (a t : Time) : ℝ := backlogH X (t - a) t

/-- The backlog seen since `a ≤ t` is not negative. -/
theorem backlogSince_nonneg {X : Time → ℝ} (hmono : Monotone X) {a t : Time} (hat : a ≤ t) :
    0 ≤ backlogSince X a t :=
  backlogH_nonneg hmono (by linarith) t

/-- **A zero backlog in `[s - W, s]` is seen from every time in `[s, s + L]`** by the
windowed backlog of length `W + L`. -/
theorem backlogH_add_eq_backlog {X : Time → ℝ} (hmono : Monotone X) {W L : ℝ}
    {s u t : Time} (hu : u ∈ Set.Icc (s - W) s) (hzero : GenerativeWorld.IsBacklog X u 0)
    (ht : t ∈ Set.Icc s (s + L)) :
    backlogH X (W + L) t = GenerativeWorld.backlog X t :=
  backlogH_eq_backlog hmono ⟨by linarith [hu.1, ht.2], hu.2.trans ht.1⟩ hzero

/-- **The backlog seen since `a` is the backlog at every time from `s` on**, when the
backlog is zero at some `u ∈ [a, s]`. -/
theorem backlogSince_eq_backlog {X : Time → ℝ} (hmono : Monotone X) {a s u t : Time}
    (hu : u ∈ Set.Icc a s) (hzero : GenerativeWorld.IsBacklog X u 0) (hst : s ≤ t) :
    backlogSince X a t = GenerativeWorld.backlog X t :=
  backlogH_eq_backlog hmono ⟨by linarith [hu.1], hu.2.trans hst⟩ hzero

/-- **The levels read after a jump lie in the window of the jump.** If the count rises by
at least one over `(s - W, s]`, the index `⌊C τ⌋` read at any `τ ∈ [s, s + L]` lies in
`(⌊C (s - W)⌋, ⌊C (s + L)⌋]`. -/
theorem floor_mem_Ioc_of_jump {C : Time → ℝ} (hmono : Monotone C) {s W L τ : ℝ}
    (hjump : 1 ≤ C s - C (s - W)) (hτ : τ ∈ Set.Icc s (s + L)) :
    ⌊C τ⌋ ∈ Set.Ioc ⌊C (s - W)⌋ ⌊C (s + L)⌋ := by
  constructor
  · have h1 : C (s - W) + 1 ≤ C τ := by linarith [hmono hτ.1]
    calc ⌊C (s - W)⌋ < ⌊C (s - W)⌋ + 1 := lt_add_one _
      _ = ⌊C (s - W) + 1⌋ := (Int.floor_add_one _).symm
      _ ≤ ⌊C τ⌋ := Int.floor_mono h1
  · exact Int.floor_mono (hmono hτ.2)

/-- **Windows of indices at least `W + L` apart are disjoint**: the ranges of
`floor_mem_Ioc_of_jump` for `s + L ≤ s' - W`. -/
theorem disjoint_Ioc_floor {C : Time → ℝ} (hmono : Monotone C) {s s' W L : ℝ}
    (hss' : s + L ≤ s' - W) :
    Disjoint (Set.Ioc ⌊C (s - W)⌋ ⌊C (s + L)⌋) (Set.Ioc ⌊C (s' - W)⌋ ⌊C (s' + L)⌋) := by
  rw [Set.disjoint_left]
  rintro n ⟨-, hn⟩ ⟨hn', -⟩
  have := Int.floor_mono (hmono hss')
  omega

/-- **A clamped step.** Clamping at `T` commutes with a step `g ≥ 0` that the clamped stage
reads correctly whenever the stage is below `T`. -/
theorem min_add_min_eq {T x g g' : ℝ} (hg : 0 ≤ g) (hg' : 0 ≤ g') (heq : x < T → g' = g) :
    min (min x T + g') T = min (x + g) T := by
  rcases lt_or_ge x T with hx | hx
  · rw [min_eq_left hx.le, heq hx]
  · rw [min_eq_right hx, min_eq_right (by linarith), min_eq_right (by linarith)]

/-- A time clamped at `s + L`, less `s` and capped at `L`, is the time less `s` capped at
`L`. -/
theorem min_min_sub_eq (x s L : ℝ) : min (min x (s + L) - s) L = min (x - s) L := by
  rcases le_total x (s + L) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right (by linarith : L ≤ x - s)]
    simp

/-- The value redrawn at the jumps of `count`, read at `τ` with a fresh level unless the
count jumps in the window `(s - W, s]`: the current level `level ⌊count τ⌋` when the count
rises by at least one over the window, and otherwise the level of index `fresh`. -/
def redrawnSince (count : Time → ℝ) (level : ℤ → ℝ) (W s : Time) (fresh : ℤ) (τ : Time) : ℝ :=
  if 1 ≤ count s - count (s - W) then level ⌊count τ⌋ else level fresh

/-- After a jump in the window, the value read is the redrawn value. -/
theorem redrawnSince_eq_redrawn {count : Time → ℝ} {level : ℤ → ℝ} {W s : Time} (fresh : ℤ)
    (τ : Time) (hjump : 1 ≤ count s - count (s - W)) :
    redrawnSince count level W s fresh τ = StreamingWorld.redrawn count level τ := by
  rw [redrawnSince, ite_eq_left hjump, StreamingWorld.redrawn]

/-- Values read from levels that are not negative are not negative. -/
theorem redrawnSince_nonneg {count : Time → ℝ} {level : ℤ → ℝ} (h : ∀ n, 0 ≤ level n)
    (W s : Time) (fresh : ℤ) (τ : Time) : 0 ≤ redrawnSince count level W s fresh τ := by
  unfold redrawnSince
  split_ifs <;> exact h _

end LocalDelay


/-! ## Windowed delays of the streaming prior -/

section StreamingLocal

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- **The windowed backlog of the pauses of a host** equals its backlog except with the
probability of `measure_backlogH_ne_backlog_le`. -/
theorem streaming_hostPause_backlogH_ne_le (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (h : H) (hstab : f.hostPauseRate h * (M - 1) < θ) (t : Time)
    {W Δ : ℝ} (hΔ : 0 < Δ) (N n : ℕ) (hNW : (N : ℝ) * Δ ≤ W) {β S : ℝ} (hβ : 0 ≤ β)
    (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | backlogH ((D ω).hostPaused h) W t
        ≠ GenerativeWorld.backlog ((D ω).hostPaused h) t}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (f.hostPauseRate h * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(f.hostPauseRate h * Δ))) ^ n :=
  measure_backlogH_ne_backlog_le (streaming_hostPaused_episode hD h) (hsub.host h) hstab t hΔ
    N n hNW hβ hnN

/-- **The windowed backlog of the pauses of a link** equals its backlog except with the
probability of `measure_backlogH_ne_backlog_le`. -/
theorem streaming_linkPause_backlogH_ne_le (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (i j : H) (hstab : f.linkPauseRate i j * (M - 1) < θ)
    (t : Time) {W Δ : ℝ} (hΔ : 0 < Δ) (N n : ℕ) (hNW : (N : ℝ) * Δ ≤ W) {β S : ℝ}
    (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | backlogH ((D ω).linkPaused i j) W t
        ≠ GenerativeWorld.backlog ((D ω).linkPaused i j) t}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (f.linkPauseRate i j * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(f.linkPauseRate i j * Δ))) ^ n :=
  measure_backlogH_ne_backlog_le (streaming_linkPaused_episode hD i j) (hsub.link i j) hstab t
    hΔ N n hNW hβ hnN

/-- **The windowed backlog of the outages of a link** equals its backlog except with the
probability of `measure_backlogH_ne_backlog_le`. -/
theorem streaming_outage_backlogH_ne_le (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (i j : H) (hstab : f.outageRate i j * (M - 1) < θ)
    (t : Time) {W Δ : ℝ} (hΔ : 0 < Δ) (N n : ℕ) (hNW : (N : ℝ) * Δ ≤ W) {β S : ℝ}
    (hβ : 0 ≤ β) (hnN : n * Δ + β + S ≤ N * Δ) :
    P {ω | backlogH ((D ω).outage i j) W t ≠ GenerativeWorld.backlog ((D ω).outage i j) t}
      ≤ ENNReal.ofReal (Real.exp (-θ * β))
        + ENNReal.ofReal (Real.exp (f.outageRate i j * (N * Δ) * (M - 1) - θ * S))
        + ENNReal.ofReal (1 - Real.exp (-(f.outageRate i j * Δ))) ^ n :=
  measure_backlogH_ne_backlog_le (streaming_outage_episode hD i j) (hsub.outage i j) hstab t
    hΔ N n hNW hβ hnN

/-- **The windowed shared outgoing jitter of a host** equals the jitter except with
probability `exp (-rate W)`. -/
theorem streaming_txJitter_redrawnH_ne_le (hD : StreamingWorld.Prior m f P D) (h : H)
    (t : Time) {W : ℝ} (hW : 0 ≤ W) :
    P {ω | redrawnH ((D ω).txJitterCount h) ((D ω).txJitterLevel h) W t ≠ (D ω).txJitter h t}
      ≤ ENNReal.ofReal (Real.exp (-(f.txJitterRate h * W))) :=
  have _ := hD.prob
  measure_redrawnH_ne_le (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg h)
    (hD.txJitterCount_law h)) (fun ω => (D ω).txJitterLevel h) t hW

/-- **The windowed shared incoming jitter of a host** equals the jitter except with
probability `exp (-rate W)`. -/
theorem streaming_rxJitter_redrawnH_ne_le (hD : StreamingWorld.Prior m f P D) (h : H)
    (t : Time) {W : ℝ} (hW : 0 ≤ W) :
    P {ω | redrawnH ((D ω).rxJitterCount h) ((D ω).rxJitterLevel h) W t ≠ (D ω).rxJitter h t}
      ≤ ENNReal.ofReal (Real.exp (-(f.rxJitterRate h * W))) :=
  have _ := hD.prob
  measure_redrawnH_ne_le (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg h)
    (hD.rxJitterCount_law h)) (fun ω => (D ω).rxJitterLevel h) t hW

/-- **The windowed own jitter of a link** equals the jitter except with probability
`exp (-rate W)`. -/
theorem streaming_linkJitter_redrawnH_ne_le (hD : StreamingWorld.Prior m f P D) (i j : H)
    (t : Time) {W : ℝ} (hW : 0 ≤ W) :
    P {ω | redrawnH ((D ω).jitterCount i j) ((D ω).jitterLevel i j) W t
        ≠ (D ω).jitter i j t}
      ≤ ENNReal.ofReal (Real.exp (-(f.jitterRate i j * W))) :=
  have _ := hD.prob
  measure_redrawnH_ne_le (episodeProcess_of_isEpisodePath (f.jitterRate_pos i j).le
    (hD.jitterCount_law i j)) (fun ω => (D ω).jitterLevel i j) t hW


/-- **The windowed backlogs of the pauses of a host at times `W` apart are independent.** -/
theorem streaming_hostPause_iIndepFun_backlogH (hD : StreamingWorld.Prior m f P D) (h : H)
    {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) :
    iIndepFun (fun (k : ℕ) ω => backlogH ((D ω).hostPaused h) W (t₀ + k * W)) P :=
  have _ := hD.prob
  iIndepFun_backlogH_spaced (streaming_hostPaused_episode hD h) hW t₀

/-- **The windowed backlogs of the pauses of a link at times `W` apart are independent.** -/
theorem streaming_linkPause_iIndepFun_backlogH (hD : StreamingWorld.Prior m f P D) (i j : H)
    {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) :
    iIndepFun (fun (k : ℕ) ω => backlogH ((D ω).linkPaused i j) W (t₀ + k * W)) P :=
  have _ := hD.prob
  iIndepFun_backlogH_spaced (streaming_linkPaused_episode hD i j) hW t₀

/-- **The windowed backlogs of the outages of a link at times `W` apart are independent.** -/
theorem streaming_outage_iIndepFun_backlogH (hD : StreamingWorld.Prior m f P D) (i j : H)
    {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) :
    iIndepFun (fun (k : ℕ) ω => backlogH ((D ω).outage i j) W (t₀ + k * W)) P :=
  have _ := hD.prob
  iIndepFun_backlogH_spaced (streaming_outage_episode hD i j) hW t₀

/-- **The windowed shared outgoing jitters of a host with fresh levels are i.i.d.** with the
told jitter law of the host, at the times `t₀ + k W`, `t₀ ≥ W ≥ 0`. -/
theorem streaming_txJitter_redrawnFresh_hasLaw (hD : StreamingWorld.Prior m f P D) (h : H)
    {W t₀ : ℝ} (hW : 0 ≤ W) (ht₀ : W ≤ t₀) :
    HasLaw (fun ω k => redrawnFresh ((D ω).txJitterCount h) ((D ω).txJitterLevel h) W t₀ k)
      (Measure.infinitePi fun _ : ℕ => f.txJitterLaw h) P :=
  have _ := hD.prob
  hasLaw_redrawnFresh (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg h)
    (hD.txJitterCount_law h)) (hD.txJitterCount_law h).aemeasurable_path
    (hD.txJitterLevel_law h) (streaming_indep_txJitter hD h) hW ht₀

/-- **The windowed shared incoming jitters of a host with fresh levels are i.i.d.** -/
theorem streaming_rxJitter_redrawnFresh_hasLaw (hD : StreamingWorld.Prior m f P D) (h : H)
    {W t₀ : ℝ} (hW : 0 ≤ W) (ht₀ : W ≤ t₀) :
    HasLaw (fun ω k => redrawnFresh ((D ω).rxJitterCount h) ((D ω).rxJitterLevel h) W t₀ k)
      (Measure.infinitePi fun _ : ℕ => f.rxJitterLaw h) P :=
  have _ := hD.prob
  hasLaw_redrawnFresh (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg h)
    (hD.rxJitterCount_law h)) (hD.rxJitterCount_law h).aemeasurable_path
    (hD.rxJitterLevel_law h) (streaming_indep_rxJitter hD h) hW ht₀

/-- **The windowed own jitters of a link with fresh levels are i.i.d.** -/
theorem streaming_linkJitter_redrawnFresh_hasLaw (hD : StreamingWorld.Prior m f P D)
    (i j : H) {W t₀ : ℝ} (hW : 0 ≤ W) (ht₀ : W ≤ t₀) :
    HasLaw (fun ω k => redrawnFresh ((D ω).jitterCount i j) ((D ω).jitterLevel i j) W t₀ k)
      (Measure.infinitePi fun _ : ℕ => f.jitterLaw i j) P :=
  have _ := hD.prob
  hasLaw_redrawnFresh (episodeProcess_of_isEpisodePath (f.jitterRate_pos i j).le
    (hD.jitterCount_law i j)) (hD.jitterCount_law i j).aemeasurable_path
    (hD.jitterLevel_law i j) (streaming_indep_linkJitter hD i j) hW ht₀

/-- **The windowed shared outgoing jitter with a fresh level equals the jitter at
`t₀ + k W` except with probability `exp (-rate W)`.** -/
theorem streaming_txJitter_redrawnFresh_ne_le (hD : StreamingWorld.Prior m f P D) (h : H)
    {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) (k : ℕ) :
    P {ω | redrawnFresh ((D ω).txJitterCount h) ((D ω).txJitterLevel h) W t₀ k
        ≠ (D ω).txJitter h (t₀ + k * W)}
      ≤ ENNReal.ofReal (Real.exp (-(f.txJitterRate h * W))) :=
  have _ := hD.prob
  measure_redrawnFresh_ne_le (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg h)
    (hD.txJitterCount_law h)) (fun ω => (D ω).txJitterLevel h) hW t₀ k

/-- **The windowed shared incoming jitter with a fresh level equals the jitter at
`t₀ + k W` except with probability `exp (-rate W)`.** -/
theorem streaming_rxJitter_redrawnFresh_ne_le (hD : StreamingWorld.Prior m f P D) (h : H)
    {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) (k : ℕ) :
    P {ω | redrawnFresh ((D ω).rxJitterCount h) ((D ω).rxJitterLevel h) W t₀ k
        ≠ (D ω).rxJitter h (t₀ + k * W)}
      ≤ ENNReal.ofReal (Real.exp (-(f.rxJitterRate h * W))) :=
  have _ := hD.prob
  measure_redrawnFresh_ne_le (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg h)
    (hD.rxJitterCount_law h)) (fun ω => (D ω).rxJitterLevel h) hW t₀ k

/-- **The windowed own jitter of a link with a fresh level equals the jitter at
`t₀ + k W` except with probability `exp (-rate W)`.** -/
theorem streaming_linkJitter_redrawnFresh_ne_le (hD : StreamingWorld.Prior m f P D)
    (i j : H) {W : ℝ} (hW : 0 ≤ W) (t₀ : ℝ) (k : ℕ) :
    P {ω | redrawnFresh ((D ω).jitterCount i j) ((D ω).jitterLevel i j) W t₀ k
        ≠ (D ω).jitter i j (t₀ + k * W)}
      ≤ ENNReal.ofReal (Real.exp (-(f.jitterRate i j * W))) :=
  have _ := hD.prob
  measure_redrawnFresh_ne_le (episodeProcess_of_isEpisodePath (f.jitterRate_pos i j).le
    (hD.jitterCount_law i j)) (fun ω => (D ω).jitterLevel i j) hW t₀ k

end StreamingLocal

/-! ## The capped delay of a message and its local version -/

section StreamingCappedDelay

variable {m : StreamingWorld.Told H R}

open Classical in
/-- **The capped delay of a message** from `i` to `j` sent at `s` with index `q`: the time
until the program of `j` handles it, capped at `L`, and `L` when the message is lost. -/
def realCappedDelay (f : StreamingWorld.Member m) (d : StreamingWorld.Draw H R) (i j : H)
    (s : Time) (q : ℕ) (L : ℝ) : ℝ :=
  if d.lost f i j s q then L else min (d.observed f i j s q - s) L

/-- **The fixed part of the travel time on the link from `i` to `j`**: the part
`split i j * roundTrip i j` of the round trip of the link that the direction from `i` to `j`
takes. It is the same for every message (`arrivesAtRx_eq_linkFixedDelay`). -/
def linkFixedDelay (f : StreamingWorld.Member m) (d : StreamingWorld.Draw H R) (i j : H) : ℝ :=
  d.split i j * f.roundTrip i j

/-- The fixed part of the travel time is not negative. -/
theorem linkFixedDelay_nonneg {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i j : H) : 0 ≤ linkFixedDelay f d i j :=
  mul_nonneg (hd.split_mem i j).1.le (f.roundTrip_pos i j).le

/-- The arrival time is the release time plus the contention delays of the storm of the shared
medium of `i`, with backlog `sb` when the message leaves `i`, and of the storm of the shared
channel, with backlog `chb` when the message reaches that channel, the shared outgoing jitter, the
fixed part of the travel time, the own jitter of the link, scaled by `jScale` during the storms,
and the per-message jitter. -/
theorem arrivesAtRx_eq_linkFixedDelay (f : StreamingWorld.Member m)
    (d : StreamingWorld.Draw H R) (i j : H) (s : Time) (q : ℕ) :
    let sb := GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
    let chb := GenerativeWorld.backlog d.channelStorm (d.leaves i s + linkFixedDelay f d i m.sender)
    let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
      + (if 0 < chb then f.channelJitterFactor i j else 0)
    d.arrivesAtRx f i j s q = d.released i j s + f.stormCoupling i j * sb
      + f.channelCoupling i j * chb + d.txJitter i (d.leaves i s) + linkFixedDelay f d i j
      + jScale * d.jitter i j (d.released i j s) + d.pktJitter i j q :=
  rfl

/-- **The storms of the shared channel, shifted by a constant**: the path
`t ↦ channelStorm (t + a) - channelStorm a`, which starts at zero at time zero. A message that
reaches the channel `a` seconds after it leaves its host reads the storms of the channel in this
path at the time it leaves (`backlog_channelPath`). -/
def channelPath (d : StreamingWorld.Draw H R) (a : ℝ) (t : Time) : ℝ :=
  d.channelStorm (t + a) - d.channelStorm a

/-- The shifted path of the storms of the shared channel never decreases. -/
theorem channelPath_monotone {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (a : ℝ) : Monotone (channelPath d a) := fun _ _ h =>
  sub_le_sub_right (hd.channelStorm_monotone (by linarith)) _

/-- The shifted path of the storms of the shared channel is continuous from the right. -/
theorem channelPath_right {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (a : ℝ) (t : Time) :
    ContinuousWithinAt (channelPath d a) (Set.Ici t) t := by
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  exact (hd.channelStorm_right (t + a)).comp (f := fun u : ℝ => u + a) (by fun_prop)
    fun u hu => add_le_add_left (Set.mem_Ici.mp hu) a

/-- The differences whose supremum is the backlog of the shifted path are those of the path of the
storms at the shifted time. -/
theorem channelPath_backlog_set (d : StreamingWorld.Draw H R) (a t : ℝ) :
    {x | ∃ s ≤ t, x = channelPath d a t - channelPath d a s - (t - s)}
      = {x | ∃ s ≤ t + a, x = d.channelStorm (t + a) - d.channelStorm s - (t + a - s)} := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s + a, by linarith, by unfold channelPath; ring⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s - a, by linarith, ?_⟩
    unfold channelPath
    rw [sub_add_cancel]
    ring

/-- The backlog of the shifted path is the backlog of the storms of the shared channel at the
shifted time. -/
theorem backlog_channelPath (d : StreamingWorld.Draw H R) (a t : ℝ) :
    GenerativeWorld.backlog (channelPath d a) t
      = GenerativeWorld.backlog d.channelStorm (t + a) :=
  congrArg sSup (channelPath_backlog_set d a t)

/-- A backlog of the shifted path is a backlog of the storms of the shared channel at the shifted
time. -/
theorem isBacklog_channelPath {d : StreamingWorld.Draw H R} {a t v : ℝ} :
    GenerativeWorld.IsBacklog (channelPath d a) t v
      ↔ GenerativeWorld.IsBacklog d.channelStorm (t + a) v := by
  unfold GenerativeWorld.IsBacklog
  rw [channelPath_backlog_set]

/-- **The travel time of a message**, from its release onto the link to its arrival, when its
fixed part is `c`: `c`, the contention delays `κ sb` and `κ' chb` for the storm backlogs `sb` of
the shared medium of the sending host and `chb` of the shared channel and the couplings `κ κ'` of
the link to them, the shared outgoing jitter `v₁`, the own jitter `v₂` of the link, scaled by one
plus `φ` during a storm of the medium (`0 < sb`) plus `φ'` during a storm of the channel
(`0 < chb`) for the storm jitter factors `φ φ'` of the link, and the per-message jitter `p`. -/
def travelTime (κ φ κ' φ' c sb chb v₁ v₂ p : ℝ) : ℝ :=
  c + κ * sb + κ' * chb + v₁
    + (1 + (if 0 < sb then φ else 0) + (if 0 < chb then φ' else 0)) * v₂ + p

/-- The travel time is not negative when none of its parts is. -/
theorem travelTime_nonneg {κ φ κ' φ' c sb chb v₁ v₂ p : ℝ} (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hκ' : 0 ≤ κ') (hφ' : 0 ≤ φ') (hc : 0 ≤ c) (hsb : 0 ≤ sb) (hchb : 0 ≤ chb) (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 ≤ v₂) (hp : 0 ≤ p) : 0 ≤ travelTime κ φ κ' φ' c sb chb v₁ v₂ p := by
  unfold travelTime
  split_ifs <;> positivity

/-- The travel time is measurable in the fixed part, the storm backlogs and the jitters. -/
theorem measurable_travelTime_comp {β : Type*} [MeasurableSpace β] (κ φ κ' φ' : ℝ)
    {c sb chb v₁ v₂ p : β → ℝ} (hc : Measurable c) (hsb : Measurable sb) (hchb : Measurable chb)
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (hp : Measurable p) :
    Measurable fun z => travelTime κ φ κ' φ' (c z) (sb z) (chb z) (v₁ z) (v₂ z) (p z) :=
  ((((hc.add (hsb.const_mul κ)).add (hchb.const_mul κ')).add hv₁).add (((measurable_const.add
    (Measurable.ite (measurableSet_lt measurable_const hsb) measurable_const
      measurable_const)).add (Measurable.ite (measurableSet_lt measurable_const hchb)
      measurable_const measurable_const)).mul hv₂)).add hp

/-- The arrival at `j` of a message sent at `s` with index `q`, with the fixed part of the
travel time on the link set to `c` and the one of the access to the shared channel set to `a`. -/
def arrivesAt (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (s : Time) (q : ℕ) : Time :=
  d.released i j s + travelTime (f.stormCoupling i j) (f.stormJitterFactor i j)
    (f.channelCoupling i j) (f.channelJitterFactor i j) c
    (GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s))
    (GenerativeWorld.backlog (channelPath d a) (d.leaves i s)) (d.txJitter i (d.leaves i s))
    (d.jitter i j (d.released i j s)) (d.pktJitter i j q)

/-- When the message reaches the kernel of `j`, with the fixed part of the travel time set
to `c` and the one of the access to the shared channel set to `a`. -/
def reachesAt (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (s : Time) (q : ℕ) : Time :=
  arrivesAt f c a d i j s q + d.rxJitter j (arrivesAt f c a d i j s q)

/-- When the program of `j` handles the message, with the fixed part of the travel time set
to `c` and the one of the access to the shared channel set to `a`. -/
def observedAt (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (s : Time) (q : ℕ) : Time :=
  reachesAt f c a d i j s q
    + GenerativeWorld.backlog (d.hostPaused j) (reachesAt f c a d i j s q)

/-- **Whether a message is lost, with the fixed part of the access to the shared channel set to
`a`**: the link is in an outage when the message is released onto it, or the message is dropped,
or a storm of the shared medium of `i` or of the shared channel goes on together with a storm loss
of the link when the message leaves `i`. -/
def lostAt (a : ℝ) (d : StreamingWorld.Draw H R) (i j : H) (s : Time) (q : ℕ) : Prop :=
  0 < GenerativeWorld.backlog (d.outage i j) (d.released i j s)
    ∨ (d.dropped i j q = true
      ∨ ((0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
          ∨ 0 < GenerativeWorld.backlog (channelPath d a) (d.leaves i s))
        ∧ 0 < GenerativeWorld.backlog (d.stormLoss i j) (d.leaves i s)))

open Classical in
/-- **The capped delay of a message with the fixed part of the travel time set to `c` and the one
of the access to the shared channel set to `a`.** For `c = linkFixedDelay f d i j` and
`a = linkFixedDelay f d i m.sender` it is the capped delay (`realCappedDelay_eq_cappedDelayAt`);
for constants `c` and `a` it does not depend on the splits of the links. -/
def cappedDelayAt (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (s : Time) (q : ℕ) (L : ℝ) : ℝ :=
  if lostAt a d i j s q then L else min (observedAt f c a d i j s q - s) L

/-- A message is lost when it is lost with the fixed part of the access to the shared channel set
to the fixed part of the travel time from `i` to the sending host. -/
theorem lost_iff_lostAt (f : StreamingWorld.Member m) (d : StreamingWorld.Draw H R) (i j : H)
    (s : Time) (q : ℕ) : d.lost f i j s q ↔ lostAt (linkFixedDelay f d i m.sender) d i j s q := by
  unfold lostAt
  rw [backlog_channelPath]
  exact Iff.rfl

/-- The capped delay is the capped delay with the fixed parts of the travel time of the link and
of the access to the shared channel. -/
theorem realCappedDelay_eq_cappedDelayAt (f : StreamingWorld.Member m)
    (d : StreamingWorld.Draw H R) (i j : H) (s : Time) (q : ℕ) (L : ℝ) :
    realCappedDelay f d i j s q L
      = cappedDelayAt f (linkFixedDelay f d i j) (linkFixedDelay f d i m.sender) d i j s q L := by
  have harr : d.arrivesAtRx f i j s q
      = arrivesAt f (linkFixedDelay f d i j) (linkFixedDelay f d i m.sender) d i j s q := by
    rw [arrivesAtRx_eq_linkFixedDelay]
    unfold arrivesAt travelTime
    rw [backlog_channelPath]
    ring
  have h : d.observed f i j s q
      = observedAt f (linkFixedDelay f d i j) (linkFixedDelay f d i m.sender) d i j s q := by
    unfold StreamingWorld.Draw.observed StreamingWorld.Draw.reaches observedAt reachesAt
    rw [harr]
  unfold realCappedDelay cappedDelayAt
  rw [h]
  classical
  exact if_congr (lost_iff_lostAt f d i j s q) rfl rfl

/-- When a message sent at `s` leaves host `i`, seen within `[s - W, s]` and capped at
`s + L`. -/
def localLeaves (d : StreamingWorld.Draw H R) (i : H) (W s L : ℝ) : Time :=
  min (s + backlogH (d.hostPaused i) W s) (s + L)

/-- When the message is released onto the link, seen since `s - W` and capped at `s + L`. -/
def localReleased (d : StreamingWorld.Draw H R) (i j : H) (W s L : ℝ) : Time :=
  min (localLeaves d i W s L
    + backlogSince (d.linkPaused i j) (s - W) (localLeaves d i W s L)) (s + L)

/-- When the message arrives at `j`, with the fixed part of the travel time set to `c` and the one
of the access to the shared channel to `a`, the storm backlogs seen since `s - W` when the message
leaves `i`, and the redrawn jitters read with the fresh level `-(q + 1)` unless their counts jump
in `(s - W, s]`, capped at `s + L`. -/
def localArrives (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (W s : ℝ) (q : ℕ) (L : ℝ) : Time :=
  min (localReleased d i j W s L
    + travelTime (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
      (f.channelJitterFactor i j) c
      (backlogSince (d.mediumStorm i) (s - W) (localLeaves d i W s L))
      (backlogSince (channelPath d a) (s - W) (localLeaves d i W s L))
      (redrawnSince (d.txJitterCount i) (d.txJitterLevel i) W s (-((q : ℤ) + 1))
        (localLeaves d i W s L))
      (redrawnSince (d.jitterCount i j) (d.jitterLevel i j) W s (-((q : ℤ) + 1))
        (localReleased d i j W s L))
      (d.pktJitter i j q)) (s + L)

/-- When the message reaches the kernel of `j`, locally and capped at `s + L`. -/
def localReaches (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (W s : ℝ) (q : ℕ) (L : ℝ) : Time :=
  min (localArrives f c a d i j W s q L
    + redrawnSince (d.rxJitterCount j) (d.rxJitterLevel j) W s (-((q : ℤ) + 1))
      (localArrives f c a d i j W s q L)) (s + L)

/-- When the program of `j` handles the message, locally and capped at `s + L`. -/
def localObserved (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R) (i j : H)
    (W s : ℝ) (q : ℕ) (L : ℝ) : Time :=
  min (localReaches f c a d i j W s q L
    + backlogSince (d.hostPaused j) (s - W) (localReaches f c a d i j W s q L)) (s + L)

open Classical in
/-- **The local capped delay of a message**: the capped delay computed from the draw within
`[s - W, s + L]` only, with every stage capped at `s + L`, the backlogs seen since `s - W`,
and fresh levels for the redrawn jitters whose counts do not jump in `(s - W, s]`. -/
def localCappedDelayH (f : StreamingWorld.Member m) (c a : ℝ) (d : StreamingWorld.Draw H R)
    (i j : H) (W s : ℝ) (q : ℕ) (L : ℝ) : ℝ :=
  if 0 < backlogSince (d.outage i j) (s - W) (localReleased d i j W s L)
      ∨ (d.dropped i j q = true
        ∨ ((0 < backlogSince (d.mediumStorm i) (s - W) (localLeaves d i W s L)
            ∨ 0 < backlogSince (channelPath d a) (s - W) (localLeaves d i W s L))
          ∧ 0 < backlogSince (d.stormLoss i j) (s - W) (localLeaves d i W s L))) then L
  else min (localObserved f c a d i j W s q L - s) L

/-- **The local capped delay is the capped delay** when the pauses of the two hosts and the
link, the outages of the link, the storms of the shared medium of `i`, the storm losses of
the link and the shifted storms of the shared channel each have an empty backlog somewhere in
`[s - W, s]`, and each of the three redraw counts jumps in `(s - W, s]`. The fixed parts `c ≥ 0`
of the travel time and `a` of the access to the shared channel are the same on both sides. -/
theorem localCappedDelayH_eq_cappedDelayAt {f : StreamingWorld.Member m}
    {d : StreamingWorld.Draw H R} (hd : d.Shaped f) {i j : H} {c a W s L : ℝ} (q : ℕ)
    (hc : 0 ≤ c) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hz₁ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.hostPaused i) u 0)
    (hz₂ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.linkPaused i j) u 0)
    (hz₃ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.outage i j) u 0)
    (hz₄ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.hostPaused j) u 0)
    (hz₅ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.mediumStorm i) u 0)
    (hz₆ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.stormLoss i j) u 0)
    (hz₇ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (channelPath d a) u 0)
    (hj₁ : 1 ≤ d.txJitterCount i s - d.txJitterCount i (s - W))
    (hj₂ : 1 ≤ d.jitterCount i j s - d.jitterCount i j (s - W))
    (hj₃ : 1 ≤ d.rxJitterCount j s - d.rxJitterCount j (s - W)) :
    localCappedDelayH f c a d i j W s q L = cappedDelayAt f c a d i j s q L := by
  obtain ⟨u₁, hu₁, hz₁⟩ := hz₁
  obtain ⟨u₂, hu₂, hz₂⟩ := hz₂
  obtain ⟨u₃, hu₃, hz₃⟩ := hz₃
  obtain ⟨u₄, hu₄, hz₄⟩ := hz₄
  obtain ⟨u₅, hu₅, hz₅⟩ := hz₅
  obtain ⟨u₆, hu₆, hz₆⟩ := hz₆
  obtain ⟨u₇, hu₇, hz₇⟩ := hz₇
  have hb := StreamingWorld.backlog_nonneg
  -- the stages of the delay follow one another
  have hslv : s ≤ d.leaves i s := by
    unfold StreamingWorld.Draw.leaves; linarith [hb (d.hostPaused i) s]
  have hlvrel : d.leaves i s ≤ d.released i j s := by
    unfold StreamingWorld.Draw.released; linarith [hb (d.linkPaused i j) (d.leaves i s)]
  have hstep : 0 ≤ travelTime (f.stormCoupling i j) (f.stormJitterFactor i j)
      (f.channelCoupling i j) (f.channelJitterFactor i j) c
      (GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s))
      (GenerativeWorld.backlog (channelPath d a) (d.leaves i s)) (d.txJitter i (d.leaves i s))
      (d.jitter i j (d.released i j s)) (d.pktJitter i j q) :=
    travelTime_nonneg (f.stormCoupling_nonneg i j) (f.stormJitterFactor_nonneg i j)
      (f.channelCoupling_nonneg i j) (f.channelJitterFactor_nonneg i j) hc (hb _ _) (hb _ _)
      (hd.txJitterLevel_nonneg i _) (hd.jitterLevel_nonneg i j _) (hd.pktJitter_nonneg i j q)
  have hrelarr : d.released i j s ≤ arrivesAt f c a d i j s q := by
    unfold arrivesAt; linarith
  have harrrch : arrivesAt f c a d i j s q ≤ reachesAt f c a d i j s q := by
    have : 0 ≤ d.rxJitter j (arrivesAt f c a d i j s q) := hd.rxJitterLevel_nonneg j _
    unfold reachesAt; linarith
  have hrchobs : reachesAt f c a d i j s q ≤ observedAt f c a d i j s q := by
    unfold observedAt; linarith [hb (d.hostPaused j) (reachesAt f c a d i j s q)]
  have hsT : s - W ≤ s + L := by linarith
  have hWs : s - W ≤ s := by linarith
  -- the stages of the local delay are the stages of the delay, capped at `s + L`
  have e₁ : localLeaves d i W s L = min (d.leaves i s) (s + L) := by
    unfold localLeaves
    rw [backlogH_eq_backlog (hd.hostPaused_monotone i) hu₁ hz₁]
    rfl
  have e₂ : localReleased d i j W s L = min (d.released i j s) (s + L) := by
    unfold localReleased
    rw [e₁]
    refine min_add_min_eq (hb _ _) (backlogSince_nonneg (hd.linkPaused_monotone i j)
      (le_min (hWs.trans hslv) hsT)) fun h => ?_
    rw [min_eq_left h.le]
    exact backlogSince_eq_backlog (hd.linkPaused_monotone i j) hu₂ hz₂ hslv
  have e₃ : localArrives f c a d i j W s q L = min (arrivesAt f c a d i j s q) (s + L) := by
    unfold localArrives
    rw [e₁, e₂]
    refine min_add_min_eq hstep ?_ fun h => ?_
    · exact travelTime_nonneg (f.stormCoupling_nonneg i j) (f.stormJitterFactor_nonneg i j)
        (f.channelCoupling_nonneg i j) (f.channelJitterFactor_nonneg i j) hc
        (backlogSince_nonneg (hd.mediumStorm_monotone i) (le_min (hWs.trans hslv) hsT))
        (backlogSince_nonneg (channelPath_monotone hd a) (le_min (hWs.trans hslv) hsT))
        (redrawnSince_nonneg (hd.txJitterLevel_nonneg i) W s _ _)
        (redrawnSince_nonneg (hd.jitterLevel_nonneg i j) W s _ _) (hd.pktJitter_nonneg i j q)
    · rw [min_eq_left h.le, min_eq_left (hlvrel.trans_lt h).le,
        redrawnSince_eq_redrawn _ _ hj₁, redrawnSince_eq_redrawn _ _ hj₂,
        backlogSince_eq_backlog (hd.mediumStorm_monotone i) hu₅ hz₅ hslv,
        backlogSince_eq_backlog (channelPath_monotone hd a) hu₇ hz₇ hslv]
      rfl
  have e₄ : localReaches f c a d i j W s q L = min (reachesAt f c a d i j s q) (s + L) := by
    unfold localReaches
    rw [e₃]
    refine min_add_min_eq (hd.rxJitterLevel_nonneg j _)
      (redrawnSince_nonneg (hd.rxJitterLevel_nonneg j) W s _ _) fun h => ?_
    rw [min_eq_left h.le, redrawnSince_eq_redrawn _ _ hj₃]
    rfl
  have hsrch : s ≤ reachesAt f c a d i j s q :=
    hslv.trans (hlvrel.trans (hrelarr.trans harrrch))
  have e₅ : localObserved f c a d i j W s q L = min (observedAt f c a d i j s q) (s + L) := by
    unfold localObserved
    rw [e₄]
    refine min_add_min_eq (hb _ _) (backlogSince_nonneg (hd.hostPaused_monotone j)
      (le_min (hWs.trans hsrch) hsT)) fun h => ?_
    rw [min_eq_left h.le]
    exact backlogSince_eq_backlog (hd.hostPaused_monotone j) hu₄ hz₄ hsrch
  unfold localCappedDelayH cappedDelayAt lostAt
  rw [e₅, e₂, e₁, min_min_sub_eq]
  by_cases hrel : d.released i j s < s + L
  · rw [min_eq_left hrel.le, min_eq_left (hlvrel.trans_lt hrel).le,
      backlogSince_eq_backlog (hd.outage_monotone i j) hu₃ hz₃ (hslv.trans hlvrel),
      backlogSince_eq_backlog (hd.mediumStorm_monotone i) hu₅ hz₅ hslv,
      backlogSince_eq_backlog (channelPath_monotone hd a) hu₇ hz₇ hslv,
      backlogSince_eq_backlog (hd.stormLoss_monotone i j) hu₆ hz₆ hslv]
    split_ifs <;> rfl
  · have hobs : min (observedAt f c a d i j s q - s) L = L := by
      refine min_eq_right ?_
      linarith [not_lt.mp hrel, hrelarr, harrrch, hrchobs]
    rw [hobs]
    split_ifs <;> rfl

/-- **The local capped delay is the capped delay of the message** (`realCappedDelay`), with
the fixed parts of the travel time of the link and of the access to the shared channel, under the
conditions of `localCappedDelayH_eq_cappedDelayAt`. -/
theorem localCappedDelayH_eq_real {f : StreamingWorld.Member m}
    {d : StreamingWorld.Draw H R} (hd : d.Shaped f) {i j : H} {W s L : ℝ} (q : ℕ)
    (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hz₁ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.hostPaused i) u 0)
    (hz₂ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.linkPaused i j) u 0)
    (hz₃ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.outage i j) u 0)
    (hz₄ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.hostPaused j) u 0)
    (hz₅ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.mediumStorm i) u 0)
    (hz₆ : ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (d.stormLoss i j) u 0)
    (hz₇ : ∃ u ∈ Set.Icc (s - W) s,
      GenerativeWorld.IsBacklog (channelPath d (linkFixedDelay f d i m.sender)) u 0)
    (hj₁ : 1 ≤ d.txJitterCount i s - d.txJitterCount i (s - W))
    (hj₂ : 1 ≤ d.jitterCount i j s - d.jitterCount i j (s - W))
    (hj₃ : 1 ≤ d.rxJitterCount j s - d.rxJitterCount j (s - W)) :
    localCappedDelayH f (linkFixedDelay f d i j) (linkFixedDelay f d i m.sender) d i j W s q L
      = realCappedDelay f d i j s q L := by
  rw [realCappedDelay_eq_cappedDelayAt]
  exact localCappedDelayH_eq_cappedDelayAt hd q (linkFixedDelay_nonneg hd i j) hW hL hz₁ hz₂ hz₃
    hz₄ hz₅ hz₆ hz₇ hj₁ hj₂ hj₃

end StreamingCappedDelay

section StreamingLocalDelay

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- A redraw count jumps in a window of length `W` except with probability `exp (-rate W)`. -/
theorem measure_no_jump_eq [IsProbabilityMeasure P] {rate : ℝ} {C : Ω → Time → ℝ}
    (hC : EpisodeProcess rate (Measure.dirac 1) C P) {W : ℝ} (hW : 0 ≤ W) (s : Time) :
    P {ω | C ω s - C ω (s - W) < 1} = ENNReal.ofReal (Real.exp (-(rate * W))) := by
  have h := measure_inc_lt_one_eq hC (s - W) hW
  simp only [sub_add_cancel] at h
  exact h

/-- The time of the storm losses of a link of the streaming prior is an episode process. -/
theorem streaming_stormLoss_episode (hD : StreamingWorld.Prior m f P D) (i j : H) :
    EpisodeProcess (f.stormLossRate i j) (f.stormLossLaw i j) (fun ω => (D ω).stormLoss i j) P :=
  have _ := hD.prob
  episodeProcess_of_isEpisodePath (f.stormLossRate_nonneg i j) (hD.stormLoss_law i j)

/-- **The shifted storms of the shared channel are an episode process** with the rate and the law
of the storms of the channel. -/
theorem streaming_channelPath_episode (hD : StreamingWorld.Prior m f P D) (a : ℝ) :
    EpisodeProcess f.channelStormRate f.channelStormLaw (fun ω => channelPath (D ω) a) P := by
  have h := streaming_channelStorm_episode hD
  refine ⟨h.prob, h.rate_nonneg, fun ω => by simp [channelPath], fun ω =>
    channelPath_monotone (hD.shaped ω) a, fun ω => channelPath_right (hD.shaped ω) a, ?_,
    fun s t hst => ?_⟩
  · have hinc := h.increments
    intro n t ht
    have hi := hinc n (fun k => t k + a) fun k l hkl => by
      have := ht hkl
      simp only
      linarith
    convert hi using 3 with k ω
    simp only [channelPath]
    ring
  · have hl := h.law (s + a) (t + a) (by linarith)
    rw [show t + a - (s + a) = t - s by ring] at hl
    refine hl.congr ?_
    filter_upwards with ω
    simp only [channelPath]
    ring

/-- **The local capped delay equals the capped delay except with small probability**: at
most the probabilities that a backlog stays positive throughout `[s - W, s]`, for the pauses
of the two hosts and the link, for the outages of the link, for the storms of the shared medium
of `i`, for the storm losses of the link and for the shifted storms of the shared channel, plus
`exp (-rate W)` for each of the three redraw counts. The fixed parts `c ω ≥ 0` of the travel time
and `a ω` of the access to the shared channel may depend on the draw. -/
theorem measure_localCappedDelayH_ne_le (hD : StreamingWorld.Prior m f P D) (i j : H)
    {c : Ω → ℝ} (hc : ∀ ω, 0 ≤ c ω) (a : Ω → ℝ) {W L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) (s : Time)
    (q : ℕ) :
    P {ω | localCappedDelayH f (c ω) (a ω) (D ω) i j W s q L
        ≠ cappedDelayAt f (c ω) (a ω) (D ω) i j s q L}
      ≤ P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog ((D ω).hostPaused i) u 0}
        + P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
            GenerativeWorld.IsBacklog ((D ω).linkPaused i j) u 0}
        + P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog ((D ω).outage i j) u 0}
        + P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog ((D ω).hostPaused j) u 0}
        + P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog ((D ω).mediumStorm i) u 0}
        + P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
            GenerativeWorld.IsBacklog ((D ω).stormLoss i j) u 0}
        + P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
            GenerativeWorld.IsBacklog (channelPath (D ω) (a ω)) u 0}
        + ENNReal.ofReal (Real.exp (-(f.txJitterRate i * W)))
        + ENNReal.ofReal (Real.exp (-(f.jitterRate i j * W)))
        + ENNReal.ofReal (Real.exp (-(f.rxJitterRate j * W))) := by
  have _ := hD.prob
  set Z₁ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog ((D ω).hostPaused i) u 0} with hZ₁
  set Z₂ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog ((D ω).linkPaused i j) u 0} with hZ₂
  set Z₃ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog ((D ω).outage i j) u 0} with hZ₃
  set Z₄ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog ((D ω).hostPaused j) u 0} with hZ₄
  set Z₅ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog ((D ω).mediumStorm i) u 0} with hZ₅
  set Z₆ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog ((D ω).stormLoss i j) u 0} with hZ₆
  set Z₇ := {ω | ¬ ∃ u ∈ Set.Icc (s - W) s,
    GenerativeWorld.IsBacklog (channelPath (D ω) (a ω)) u 0} with hZ₇
  set J₁ := {ω | (D ω).txJitterCount i s - (D ω).txJitterCount i (s - W) < 1} with hJ₁'
  set J₂ := {ω | (D ω).jitterCount i j s - (D ω).jitterCount i j (s - W) < 1} with hJ₂'
  set J₃ := {ω | (D ω).rxJitterCount j s - (D ω).rxJitterCount j (s - W) < 1} with hJ₃'
  have hsub : {ω | localCappedDelayH f (c ω) (a ω) (D ω) i j W s q L
      ≠ cappedDelayAt f (c ω) (a ω) (D ω) i j s q L}
      ⊆ Z₁ ∪ Z₂ ∪ Z₃ ∪ Z₄ ∪ Z₅ ∪ Z₆ ∪ Z₇ ∪ J₁ ∪ J₂ ∪ J₃ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩ := hnot
    simp only [hZ₁, hZ₂, hZ₃, hZ₄, hZ₅, hZ₆, hZ₇, hJ₁', hJ₂', hJ₃', Set.mem_ofPred_eq, not_not,
      not_lt] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    exact hω (localCappedDelayH_eq_cappedDelayAt (hD.shaped ω) q (hc ω) hW hL h₁ h₂ h₃ h₄ h₅
      h₆ h₇ h₈ h₉ h₁₀)
  have hJ₁ : P J₁ = ENNReal.ofReal (Real.exp (-(f.txJitterRate i * W))) :=
    measure_no_jump_eq (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg i)
      (hD.txJitterCount_law i)) hW s
  have hJ₂ : P J₂ = ENNReal.ofReal (Real.exp (-(f.jitterRate i j * W))) :=
    measure_no_jump_eq (episodeProcess_of_isEpisodePath (f.jitterRate_pos i j).le
      (hD.jitterCount_law i j)) hW s
  have hJ₃ : P J₃ = ENNReal.ofReal (Real.exp (-(f.rxJitterRate j * W))) :=
    measure_no_jump_eq (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg j)
      (hD.rxJitterCount_law j)) hW s
  rw [← hJ₁, ← hJ₂, ← hJ₃]
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measure_union_le _ _

/-- The conditions on a pause process of rate `ρ` for the closed form over a window of length
`W`: `ρ > 0`, `ρ (M - 1) < θ`, room for `N` probes `log 2 / ρ` apart (`N log 2 / ρ ≤ W`), and
a decay rate `backlogHDecay ρ θ M` of at least `γ`. -/
def AdmissiblePause (ρ θ M W γ : ℝ) (N : ℕ) : Prop :=
  0 < ρ ∧ ρ * (M - 1) < θ ∧ (N : ℝ) * (Real.log 2 / ρ) ≤ W ∧ γ ≤ backlogHDecay ρ θ M

/-- The conditions on a storm process of rate `ρ` whose episode lengths have the law `μ`, for the
closed form over a window of length `W`: there are no episodes (`ρ = 0`), or the lengths are
sub-exponential with constants `θ, M` and the process fits the window (`AdmissiblePause`). The
processes are the storms of the shared medium of a host, with `stormRate` and `stormLaw`, the
storm losses of a link, with `stormLossRate` and `stormLossLaw`, and the storms of the shared
channel, with `channelStormRate` and `channelStormLaw`. -/
def AdmissibleStorm (ρ : ℝ) (μ : Measure ℝ) (θ M W γ : ℝ) (N : ℕ) : Prop :=
  ρ = 0 ∨ (SubExpLaw μ θ M ∧ AdmissiblePause ρ θ M W γ N)

/-- The closed form of one pause source: a window contains an empty backlog except with
probability `4 exp (-γ N)`. -/
theorem measure_no_zero_backlog_in_le_of_fits {rate θ M W γ : ℝ} {N : ℕ} {μ : Measure ℝ}
    {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M)
    (hfit : AdmissiblePause rate θ M W γ N) (t : Time) :
    P {ω | ¬ ∃ u ∈ Set.Icc (t - W) t, GenerativeWorld.IsBacklog (X ω) u 0}
      ≤ ENNReal.ofReal (4 * Real.exp (-(γ * N))) := by
  obtain ⟨hrate, hstab, hNW, hγ⟩ := hfit
  refine (measure_no_zero_backlog_in_le_exp hX hμ hstab hrate t N hNW).trans ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by norm_num))
  have := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-- An episode process of rate zero is zero at all times, almost surely. -/
theorem ae_eq_zero_of_rate_zero {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess 0 μ X P) : ∀ᵐ ω ∂P, ∀ t, X ω t = 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ ω ∂P, X ω n - X ω (-(n : ℝ)) = 0 := fun n => by
    have hlaw := hX.law (-(n : ℝ)) n (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [zero_mul, Real.toNNReal_zero, GenerativeWorld.pauseLaw_zero] at hlaw
    exact hlaw.ae_eq_of_dirac
  filter_upwards [ae_all_iff.mpr hn] with ω hω t
  obtain ⟨n, hnt⟩ := exists_nat_ge |t|
  have h1 := hX.monotone ω (neg_le_of_abs_le hnt)
  have h2 := hX.monotone ω (le_of_abs_le hnt)
  have h3 := hX.monotone ω (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) n))
  have h4 := hX.monotone ω (Nat.cast_nonneg (α := ℝ) n)
  rw [hX.zero ω] at h3 h4
  linarith [hω n]

/-- A storm process that satisfies the conditions of the closed form is tame almost surely. -/
theorem ae_tame_of_storm {rate θ M W γ : ℝ} {N : ℕ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (hfit : AdmissibleStorm rate μ θ M W γ N) :
    ∀ᵐ ω ∂P, Tame (X ω) := by
  rcases hfit with rfl | ⟨hμ, hfit⟩
  · filter_upwards [ae_eq_zero_of_rate_zero hX] with ω hω
    exact ⟨0, fun n => by simp [hω]⟩
  · exact ae_tame_of_subExp hX hμ hfit.2.1

/-- The closed form of one storm process: a window contains an empty backlog except with
probability `4 exp (-γ N)`. -/
theorem measure_no_zero_backlog_in_le_of_storm {rate θ M W γ : ℝ} {N : ℕ} {μ : Measure ℝ}
    {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P) (hW : 0 ≤ W)
    (hfit : AdmissibleStorm rate μ θ M W γ N) (t : Time) :
    P {ω | ¬ ∃ u ∈ Set.Icc (t - W) t, GenerativeWorld.IsBacklog (X ω) u 0}
      ≤ ENNReal.ofReal (4 * Real.exp (-(γ * N))) := by
  rcases hfit with rfl | ⟨hμ, hfit⟩
  · refine (ae_iff.mp ?_).trans_le zero_le
    filter_upwards [ae_eq_zero_of_rate_zero hX] with ω hω
    refine ⟨t, ⟨by linarith, le_rfl⟩, ?_, fun B hB => hB ⟨t, le_rfl, by simp⟩⟩
    rintro x ⟨s, hs, rfl⟩
    rw [hω, hω]
    linarith
  · exact measure_no_zero_backlog_in_le_of_fits hX hμ hfit t

/-- Seven terms of at most `4 A` and three terms of at most `B` add up to at most
`28 A + 3 B`. -/
theorem sum_window_terms_le {z₁ z₂ z₃ z₄ z₅ z₆ z₇ j₁ j₂ j₃ : ℝ≥0∞} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hz₁ : z₁ ≤ ENNReal.ofReal (4 * A)) (hz₂ : z₂ ≤ ENNReal.ofReal (4 * A))
    (hz₃ : z₃ ≤ ENNReal.ofReal (4 * A)) (hz₄ : z₄ ≤ ENNReal.ofReal (4 * A))
    (hz₅ : z₅ ≤ ENNReal.ofReal (4 * A)) (hz₆ : z₆ ≤ ENNReal.ofReal (4 * A))
    (hz₇ : z₇ ≤ ENNReal.ofReal (4 * A)) (hj₁ : j₁ ≤ ENNReal.ofReal B)
    (hj₂ : j₂ ≤ ENNReal.ofReal B) (hj₃ : j₃ ≤ ENNReal.ofReal B) :
    z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇ + j₁ + j₂ + j₃ ≤ ENNReal.ofReal (28 * A + 3 * B) := by
  have h0 : (0 : ℝ) ≤ 4 * A := by positivity
  calc _ ≤ ENNReal.ofReal (4 * A) + ENNReal.ofReal (4 * A) + ENNReal.ofReal (4 * A)
        + ENNReal.ofReal (4 * A) + ENNReal.ofReal (4 * A) + ENNReal.ofReal (4 * A)
        + ENNReal.ofReal (4 * A) + ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B := by
        gcongr
    _ = ENNReal.ofReal (28 * A + 3 * B) := by
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0,
          ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h0,
          ← ENNReal.ofReal_add (by positivity) h0, ← ENNReal.ofReal_add (by positivity) h0,
          ← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_add (by positivity) hB,
          ← ENNReal.ofReal_add (by positivity) hB]
        congr 1
        ring

/-- The probability that a redraw count of rate at least `r` does not jump in a window of length
`W` is at most `exp (-r W)`. -/
theorem ofReal_exp_neg_mul_le {r rate W : ℝ} (hr : r ≤ rate) (hW : 0 ≤ W) :
    ENNReal.ofReal (Real.exp (-(rate * W))) ≤ ENNReal.ofReal (Real.exp (-(r * W))) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr hW)))

/-- **The local capped delay in closed form.** If the pauses of the two hosts and the link
and the outages of the link have sub-exponential lengths and fit the window
(`AdmissiblePause`, with decay rate at least `γ`), the storms of the shared medium of `i`, the
storm losses of the link and the storms of the shared channel do so or do not occur
(`AdmissibleStorm`), and the three redraw counts have rates at least `r`, the local capped delay
equals the capped delay except with probability at most `28 exp (-γ N) + 3 exp (-r W)`, with the
fixed part of the access to the shared channel held at a constant `a`. -/
theorem measure_localCappedDelayH_ne_le_exp (hD : StreamingWorld.Prior m f P D) {θ M : ℝ}
    (hsub : MemberSubExp f θ M) (i j : H) {c : Ω → ℝ} (hc : ∀ ω, 0 ≤ c ω) (a : ℝ)
    {W L γ r : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) {N : ℕ}
    (h₁ : AdmissiblePause (f.hostPauseRate i) θ M W γ N)
    (h₂ : AdmissiblePause (f.linkPauseRate i j) θ M W γ N)
    (h₃ : AdmissiblePause (f.outageRate i j) θ M W γ N)
    (h₄ : AdmissiblePause (f.hostPauseRate j) θ M W γ N)
    (h₅ : AdmissibleStorm (f.stormRate i) (f.stormLaw i) θ M W γ N)
    (h₆ : AdmissibleStorm (f.stormLossRate i j) (f.stormLossLaw i j) θ M W γ N)
    (h₇ : AdmissibleStorm f.channelStormRate f.channelStormLaw θ M W γ N)
    (hr : r ≤ f.txJitterRate i ∧ r ≤ f.jitterRate i j ∧ r ≤ f.rxJitterRate j)
    (s : Time) (q : ℕ) :
    P {ω | localCappedDelayH f (c ω) a (D ω) i j W s q L
        ≠ cappedDelayAt f (c ω) a (D ω) i j s q L}
      ≤ ENNReal.ofReal (28 * Real.exp (-(γ * N)) + 3 * Real.exp (-(r * W))) := by
  refine (measure_localCappedDelayH_ne_le hD i j hc (fun _ => a) hW hL s q).trans ?_
  have hz₁ := measure_no_zero_backlog_in_le_of_fits (streaming_hostPaused_episode hD i)
    (hsub.host i) h₁ s
  have hz₂ := measure_no_zero_backlog_in_le_of_fits (streaming_linkPaused_episode hD i j)
    (hsub.link i j) h₂ s
  have hz₃ := measure_no_zero_backlog_in_le_of_fits (streaming_outage_episode hD i j)
    (hsub.outage i j) h₃ s
  have hz₄ := measure_no_zero_backlog_in_le_of_fits (streaming_hostPaused_episode hD j)
    (hsub.host j) h₄ s
  have hz₅ := measure_no_zero_backlog_in_le_of_storm (streaming_mediumStorm_episode hD i) hW h₅ s
  have hz₆ := measure_no_zero_backlog_in_le_of_storm (streaming_stormLoss_episode hD i j) hW h₆ s
  have hz₇ := measure_no_zero_backlog_in_le_of_storm (streaming_channelPath_episode hD a) hW h₇ s
  exact sum_window_terms_le (Real.exp_pos _).le (Real.exp_pos _).le hz₁ hz₂ hz₃ hz₄ hz₅ hz₆ hz₇
    (ofReal_exp_neg_mul_le hr.1 hW) (ofReal_exp_neg_mul_le hr.2.1 hW)
    (ofReal_exp_neg_mul_le hr.2.2 hW)

/-- The shifted storms of the shared channel have an empty backlog somewhere in `[s - W, s]`,
for every shift `a ∈ [0, ρ]`, when the storms have one somewhere in `[s - W + ρ, s]`. -/
theorem exists_isBacklog_channelPath {d : StreamingWorld.Draw H R} {W ρ s a : ℝ} (ha : 0 ≤ a)
    (haρ : a ≤ ρ)
    (h : ∃ u ∈ Set.Icc (s - (W - ρ)) s, GenerativeWorld.IsBacklog d.channelStorm u 0) :
    ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog (channelPath d a) u 0 := by
  obtain ⟨u, ⟨hu₁, hu₂⟩, hz⟩ := h
  refine ⟨u - a, ⟨by linarith, by linarith⟩, isBacklog_channelPath.mpr ?_⟩
  rwa [sub_add_cancel]

/-- **The local capped delay equals the capped delay of the message except with
probability `28 exp (-γ N) + 3 exp (-r W)`** (`measure_localCappedDelayH_ne_le` with the
fixed parts of the travel time of the link and of the access to the shared channel). The storms of
the shared channel fit a window shorter by the round trip between `i` and the sending host, or do
not occur. -/
theorem measure_localCappedDelayH_ne_real_le_exp (hD : StreamingWorld.Prior m f P D)
    {θ M : ℝ} (hsub : MemberSubExp f θ M) (i j : H) {W L γ r : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L)
    {N : ℕ}
    (h₁ : AdmissiblePause (f.hostPauseRate i) θ M W γ N)
    (h₂ : AdmissiblePause (f.linkPauseRate i j) θ M W γ N)
    (h₃ : AdmissiblePause (f.outageRate i j) θ M W γ N)
    (h₄ : AdmissiblePause (f.hostPauseRate j) θ M W γ N)
    (h₅ : AdmissibleStorm (f.stormRate i) (f.stormLaw i) θ M W γ N)
    (h₆ : AdmissibleStorm (f.stormLossRate i j) (f.stormLossLaw i j) θ M W γ N)
    (hρW : f.roundTrip i m.sender ≤ W)
    (h₇ : AdmissibleStorm f.channelStormRate f.channelStormLaw θ M (W - f.roundTrip i m.sender)
      γ N)
    (hr : r ≤ f.txJitterRate i ∧ r ≤ f.jitterRate i j ∧ r ≤ f.rxJitterRate j)
    (s : Time) (q : ℕ) :
    P {ω | localCappedDelayH f (linkFixedDelay f (D ω) i j) (linkFixedDelay f (D ω) i m.sender)
        (D ω) i j W s q L ≠ realCappedDelay f (D ω) i j s q L}
      ≤ ENNReal.ofReal (28 * Real.exp (-(γ * N)) + 3 * Real.exp (-(r * W))) := by
  simp only [realCappedDelay_eq_cappedDelayAt]
  refine (measure_localCappedDelayH_ne_le hD i j
    (fun ω => linkFixedDelay_nonneg (hD.shaped ω) i j) _ hW hL s q).trans ?_
  have hz₁ := measure_no_zero_backlog_in_le_of_fits (streaming_hostPaused_episode hD i)
    (hsub.host i) h₁ s
  have hz₂ := measure_no_zero_backlog_in_le_of_fits (streaming_linkPaused_episode hD i j)
    (hsub.link i j) h₂ s
  have hz₃ := measure_no_zero_backlog_in_le_of_fits (streaming_outage_episode hD i j)
    (hsub.outage i j) h₃ s
  have hz₄ := measure_no_zero_backlog_in_le_of_fits (streaming_hostPaused_episode hD j)
    (hsub.host j) h₄ s
  have hz₅ := measure_no_zero_backlog_in_le_of_storm (streaming_mediumStorm_episode hD i) hW h₅ s
  have hz₆ := measure_no_zero_backlog_in_le_of_storm (streaming_stormLoss_episode hD i j) hW h₆ s
  have hz₇ : P {ω | ¬ ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog
      (channelPath (D ω) (linkFixedDelay f (D ω) i m.sender)) u 0}
      ≤ ENNReal.ofReal (4 * Real.exp (-(γ * N))) := by
    have hsub : {ω | ¬ ∃ u ∈ Set.Icc (s - W) s, GenerativeWorld.IsBacklog
        (channelPath (D ω) (linkFixedDelay f (D ω) i m.sender)) u 0}
        ⊆ {ω | ¬ ∃ u ∈ Set.Icc (s - (W - f.roundTrip i m.sender)) s,
          GenerativeWorld.IsBacklog (D ω).channelStorm u 0} := fun ω hω hz =>
      hω (exists_isBacklog_channelPath (linkFixedDelay_nonneg (hD.shaped ω) i m.sender)
        (mul_le_of_le_one_left (f.roundTrip_pos i m.sender).le
          ((hD.shaped ω).split_mem i m.sender).2.le) hz)
    exact (measure_mono hsub).trans (measure_no_zero_backlog_in_le_of_storm
      (streaming_channelStorm_episode hD) (sub_nonneg.mpr hρW) h₇ s)
  exact sum_window_terms_le (Real.exp_pos _).le (Real.exp_pos _).le hz₁ hz₂ hz₃ hz₄ hz₅ hz₆ hz₇
    (ofReal_exp_neg_mul_le hr.1 hW) (ofReal_exp_neg_mul_le hr.2.1 hW)
    (ofReal_exp_neg_mul_le hr.2.2 hW)

end StreamingLocalDelay

/-! ## Independence of local values across windows -/

section LocalIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Pairs of independent families.** If the values `U k` are mutually independent, the
values `V k` are mutually independent, and the family `U` is independent of the family `V`,
then the pairs `(U k, V k)` are mutually independent (measurable version). -/
theorem iIndepFun_prodMk_of_measurable [IsProbabilityMeasure P] {ι : Type*} {β γ : ι → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, MeasurableSpace (γ k)]
    {U : (k : ι) → Ω → β k} {V : (k : ι) → Ω → γ k}
    (hU : ∀ k, Measurable (U k)) (hV : ∀ k, Measurable (V k))
    (hUi : iIndepFun U P) (hVi : iIndepFun V P)
    (hUV : IndepFun (fun ω k => U k ω) (fun ω k => V k ω) P) :
    iIndepFun (fun k ω => (U k ω, V k ω)) P := by
  classical
  -- the σ-algebras of the single values sit inside those of the families
  have hUle : ∀ k, MeasurableSpace.comap (U k) inferInstance
      ≤ MeasurableSpace.comap (fun ω k => U k ω) inferInstance := fun k => by
    have : U k = (fun u : (k : ι) → β k => u k) ∘ fun ω k => U k ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le
  have hVle : ∀ k, MeasurableSpace.comap (V k) inferInstance
      ≤ MeasurableSpace.comap (fun ω k => V k ω) inferInstance := fun k => by
    have : V k = (fun v : (k : ι) → γ k => v k) ∘ fun ω k => V k ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le
  have hUVi := (IndepFun_iff _ _ _).1 hUV
  have hUi' := (iIndepFun_iff_iIndep _ _ _).1 hUi
  have hVi' := (iIndepFun_iff_iIndep _ _ _).1 hVi
  rw [iIndepFun_iff_iIndep]
  set π : ι → Set (Set Ω) := fun k => {s | ∃ A B, MeasurableSet[MeasurableSpace.comap (U k)
      inferInstance] A ∧ MeasurableSet[MeasurableSpace.comap (V k) inferInstance] B ∧
      s = A ∩ B} with hπ
  refine iIndepSets.iIndep (fun k => ((hU k).prodMk (hV k)).comap_le) π (fun k => ?_)
    (fun k => ?_) ?_
  · rintro _ ⟨A, B, hA, hB, rfl⟩ _ ⟨A', B', hA', hB', rfl⟩ _
    refine ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', ?_⟩
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  · erw [MeasurableSpace.comap_prodMk]
    refine le_antisymm (sup_le (fun A hA => ?_) (fun B hB => ?_))
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, (Set.inter_univ A).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, (Set.univ_inter B).symm⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact MeasurableSet.inter (le_sup_left (a := MeasurableSpace.comap (U k) inferInstance)
        (b := MeasurableSpace.comap (V k) inferInstance) A hA)
        (le_sup_right (a := MeasurableSpace.comap (U k) inferInstance)
        (b := MeasurableSpace.comap (V k) inferInstance) B hB)
  · rw [iIndepSets_iff]
    intro S g hg
    choose! A B hA hB hAB using hg
    have hg' : ∀ k ∈ S, g k = A k ∩ B k := hAB
    have hinter : (⋂ k ∈ S, g k) = (⋂ k ∈ S, A k) ∩ ⋂ k ∈ S, B k := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun k hk => ((hg' k hk) ▸ h k hk).1, fun k hk => ((hg' k hk) ▸ h k hk).2⟩
      · rintro ⟨h1, h2⟩ k hk
        rw [hg' k hk]
        exact ⟨h1 k hk, h2 k hk⟩
    have hAm : MeasurableSet[MeasurableSpace.comap (fun ω k => U k ω) inferInstance]
        (⋂ k ∈ S, A k) :=
      Finset.measurableSet_biInter S fun k hk => hUle k _ (hA k hk)
    have hBm : MeasurableSet[MeasurableSpace.comap (fun ω k => V k ω) inferInstance]
        (⋂ k ∈ S, B k) :=
      Finset.measurableSet_biInter S fun k hk => hVle k _ (hB k hk)
    rw [hinter, hUVi _ _ hAm hBm, hUi'.meas_biInter hA, hVi'.meas_biInter hB,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [hg' k hk, hUVi _ _ (hUle k _ (hA k hk)) (hVle k _ (hB k hk))]

/-- **Pairs of independent families**, for values that are measurable up to null sets. -/
theorem iIndepFun_prodMk [IsProbabilityMeasure P] {ι : Type*} [Countable ι] {β γ : ι → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, MeasurableSpace (γ k)]
    {U : (k : ι) → Ω → β k} {V : (k : ι) → Ω → γ k}
    (hU : ∀ k, AEMeasurable (U k) P) (hV : ∀ k, AEMeasurable (V k) P)
    (hUi : iIndepFun U P) (hVi : iIndepFun V P)
    (hUV : IndepFun (fun ω k => U k ω) (fun ω k => V k ω) P) :
    iIndepFun (fun k ω => (U k ω, V k ω)) P := by
  set U' : (k : ι) → Ω → β k := fun k => (hU k).mk (U k)
  set V' : (k : ι) → Ω → γ k := fun k => (hV k).mk (V k)
  have hUe : ∀ k, U k =ᵐ[P] U' k := fun k => (hU k).ae_eq_mk
  have hVe : ∀ k, V k =ᵐ[P] V' k := fun k => (hV k).ae_eq_mk
  have hUfam : (fun ω k => U k ω) =ᵐ[P] fun ω k => U' k ω := by
    filter_upwards [ae_all_iff.2 hUe] with ω hω
    funext k
    exact hω k
  have hVfam : (fun ω k => V k ω) =ᵐ[P] fun ω k => V' k ω := by
    filter_upwards [ae_all_iff.2 hVe] with ω hω
    funext k
    exact hω k
  have h := iIndepFun_prodMk_of_measurable (fun k => (hU k).measurable_mk)
    (fun k => (hV k).measurable_mk) (hUi.congr hUe) (hVi.congr hVe) (hUV.congr hUfam hVfam)
  refine h.congr fun k => ?_
  filter_upwards [hUe k, hVe k] with ω h1 h2
  simp only [U', V'] at h1 h2 ⊢
  rw [h1, h2]

/-- **An i.i.d. sequence read at distinct random indices is independent of what chose them.**
If the entries of `X` are independent with law `μ`, the pair of `Y` and the random index map
`K ω : κ → ι` is independent of `X`, and `K ω` is injective, then the entries `X ω (K ω k)`
are independent of `Y` (and have the product law, `hasLaw_eval_injIndex`). -/
theorem indepFun_eval_injIndex [IsProbabilityMeasure P] {ι κ β : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable κ] [MeasurableSpace κ]
    [MeasurableSpace β] {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → β}
    {K : Ω → κ → ι} (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P)
    (hY : AEMeasurable Y P) (hK : AEMeasurable K P) (hind : IndepFun (fun ω => (Y ω, K ω)) X P)
    (hinj : ∀ ω, Function.Injective (K ω)) :
    IndepFun Y (fun ω k => X ω (K ω k)) P := by
  classical
  have hXm := hX.aemeasurable
  have hev : Measurable fun p : (ι → ℝ) × (κ → ι) => fun k => p.1 (p.2 k) := by
    refine measurable_pi_iff.mpr fun k => ?_
    have h : Measurable fun p : (ι → ℝ) × ι => p.1 p.2 :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply i
    exact h.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hZ : AEMeasurable (fun ω k => X ω (K ω k)) P := hev.comp_aemeasurable (hXm.prodMk hK)
  have hlaw : HasLaw (fun ω k => X ω (K ω k)) (Measure.infinitePi fun _ : κ => μ) P :=
    hasLaw_eval_injIndex hX hK (hind.comp measurable_snd measurable_id) hinj
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A C hA hC
  have hYA : NullMeasurableSet (Y ⁻¹' A) P := hY.nullMeasurable hA
  -- the product formula on cylinders, by splitting according to the indices read
  have hcyl : ∀ (s : Finset κ) (S : Set ((k : s) → ℝ)), MeasurableSet S →
      P ((fun ω k => X ω (K ω k)) ⁻¹' cylinder s S ∩ Y ⁻¹' A)
        = P (Y ⁻¹' A) * (Measure.pi fun _ : s => μ) S := by
    intro s S hS
    set E : (s → ι) → Set Ω := fun v => (fun ω => fun k : s => K ω k) ⁻¹' {v} with hE
    have hEm : ∀ v, NullMeasurableSet (E v) P := fun v =>
      (aemeasurable_pi_iff.mpr fun k : s => (measurable_pi_apply (k : κ)).comp_aemeasurable hK)
        |>.nullMeasurable (measurableSet_singleton v)
    have hdisj : Pairwise (Function.onFun Disjoint E) := fun v w hvw =>
      Set.disjoint_left.mpr fun ω hv hw => hvw ((Set.mem_singleton_iff.mp hv).symm.trans
        (Set.mem_singleton_iff.mp hw))
    have hcover : (⋃ v, E v) = Set.univ := Set.eq_univ_of_forall fun ω =>
      Set.mem_iUnion.mpr ⟨fun k : s => K ω k, rfl⟩
    set F : (s → ι) → Set (ι → ℝ) := fun v => (fun x : ι → ℝ => fun k : s => x (v k)) ⁻¹' S
      with hF
    have hFm : ∀ v, MeasurableSet (F v) := fun v =>
      (measurable_pi_iff.mpr fun k => measurable_pi_apply _) hS
    have hset : (fun ω k => X ω (K ω k)) ⁻¹' cylinder s S ∩ Y ⁻¹' A
        = ⋃ v, (E v ∩ Y ⁻¹' A) ∩ X ⁻¹' F v := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, hE, hF,
        Set.mem_singleton_iff, mem_cylinder]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun k : s => K ω k, ⟨rfl, h2⟩, h1⟩
      · rintro ⟨v, ⟨rfl, h2⟩, h1⟩
        exact ⟨h1, h2⟩
    have hterm : ∀ v, P ((E v ∩ Y ⁻¹' A) ∩ X ⁻¹' F v)
        = P (E v ∩ Y ⁻¹' A) * (Measure.pi fun _ : s => μ) S := by
      intro v
      by_cases hv : Function.Injective v
      · have hGm : MeasurableSet {f : κ → ι | ∀ k : s, f k = v k} := by
          have : {f : κ → ι | ∀ k : s, f k = v k}
              = ⋂ k : s, (fun f : κ → ι => f k) ⁻¹' {v k} := by
            ext f; simp
          rw [this]
          exact MeasurableSet.iInter fun k => measurable_pi_apply _ (measurableSet_singleton _)
        have hEpre : E v ∩ Y ⁻¹' A
            = (fun ω => (Y ω, K ω)) ⁻¹' (A ×ˢ {f : κ → ι | ∀ k : s, f k = v k}) := by
          ext ω
          simp only [hE, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_prod, Set.mem_ofPred_eq, funext_iff]
          tauto
        rw [hEpre, hind.measure_inter_preimage_eq_mul _ _ (hA.prod hGm) (hFm v)]
        congr 1
        rw [← Measure.map_apply_of_aemeasurable hXm (hFm v), hX.map_eq, hF,
          ← Measure.map_apply (measurable_pi_iff.mpr fun k => measurable_pi_apply _) hS,
          Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) (f := v) hv,
          Measure.infinitePi_eq_pi]
      · have hempty : E v = ∅ := by
          ext ω
          simp only [hE, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          intro hω
          apply hv
          intro a b hab
          have := hinj ω (show K ω a = K ω b by
            have ha := congrFun hω a; have hb := congrFun hω b
            rw [ha, hb, hab])
          exact Subtype.ext this
        rw [hempty, Set.empty_inter, Set.empty_inter, measure_empty, zero_mul]
    have hpair : Pairwise (Function.onFun Disjoint fun v => E v ∩ Y ⁻¹' A) :=
      hdisj.mono fun v w h => h.mono Set.inter_subset_left Set.inter_subset_left
    rw [hset, measure_iUnion₀ ((hpair.mono fun v w h => h.mono Set.inter_subset_left
        Set.inter_subset_left).mono fun _ _ h => h.aedisjoint)
      (fun v => ((hEm v).inter hYA).inter (hXm.nullMeasurable (hFm v)))]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hpair.mono fun _ _ h => h.aedisjoint)
      (fun v => (hEm v).inter hYA), ← Set.iUnion_inter, hcover, Set.univ_inter]
  have hcylZ : ∀ (s : Finset κ) (S : Set ((k : s) → ℝ)), MeasurableSet S →
      (Measure.infinitePi fun _ : κ => μ) (cylinder s S) = (Measure.pi fun _ : s => μ) S := by
    intro s S hS
    rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict _) hS,
      Measure.infinitePi_map_restrict]
  -- extend from cylinders to all measurable sets
  have hmeas : (P.restrict (Y ⁻¹' A)).map (fun ω k => X ω (K ω k))
      = P (Y ⁻¹' A) • P.map (fun ω k => X ω (K ω k)) := by
    refine ext_of_generate_finite (measurableCylinders fun _ : κ => ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro C' hC'
      obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C').1 hC'
      rw [Measure.map_apply_of_aemeasurable hZ.restrict (hS.cylinder),
        Measure.restrict_apply₀' hYA, hcyl s S hS, smul_apply, smul_eq_mul,
        hlaw.map_eq, hcylZ s S hS]
    · rw [Measure.map_apply_of_aemeasurable hZ.restrict MeasurableSet.univ,
        Measure.restrict_apply₀' hYA, Set.preimage_univ, Set.univ_inter, smul_apply,
        smul_eq_mul, Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ,
        measure_univ, mul_one]
  have h : (P.restrict (Y ⁻¹' A)).map (fun ω k => X ω (K ω k)) C
      = (P (Y ⁻¹' A) • P.map (fun ω k => X ω (K ω k))) C := by rw [hmeas]
  rw [Measure.map_apply_of_aemeasurable hZ.restrict hC, Measure.restrict_apply₀' hYA,
    smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hZ hC] at h
  rw [Set.inter_comm, h]


/-- **An i.i.d. sequence read at distinct fixed indices is i.i.d.** -/
theorem iIndepFun_eval_injective [IsProbabilityMeasure P] {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : HasLaw X (Measure.infinitePi fun _ : ι => μ) P) {q : ℕ → ι}
    (hq : Function.Injective q) : iIndepFun (fun k ω => X ω (q k)) P := by
  have hlaw : HasLaw (fun ω k => X ω (q k)) (Measure.infinitePi fun _ : ℕ => μ) P :=
    hasLaw_eval_injIndex (K := fun _ => q) hX aemeasurable_const (indepFun_const_left q X)
      fun _ => hq
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ => μ) (fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).hasLaw.fun_comp hlaw)
    hlaw.aemeasurable).mpr hlaw

/-- The path of `X` within the window `[a, b]`, relative to its value at `a`: it is `0` up to
`a`, `X t - X a` on `[a, b]`, and `X b - X a` from `b` on. -/
def windowPath (X : Time → ℝ) (a b t : Time) : ℝ := X (max a (min t b)) - X a

theorem windowPath_eq {X : Time → ℝ} {a b t : Time} (hat : a ≤ t) (htb : t ≤ b) :
    windowPath X a b t = X t - X a := by
  rw [windowPath, min_eq_left htb, max_eq_right hat]

theorem windowPath_eq_zero {X : Time → ℝ} {a b t : Time} (hta : t ≤ a) :
    windowPath X a b t = 0 := by
  rw [windowPath, max_eq_left ((min_le_left t b).trans hta), sub_self]

theorem windowPath_monotone {X : Time → ℝ} (hmono : Monotone X) (a b : Time) :
    Monotone (windowPath X a b) := fun t u htu => by
  unfold windowPath
  have := hmono (max_le_max le_rfl (min_le_min htu le_rfl) :
    max a (min t b) ≤ max a (min u b))
  linarith

theorem windowPath_right {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (a b t : Time) : ContinuousWithinAt (windowPath X a b) (Set.Ici t) t := by
  have hg : Continuous fun u : Time => max a (min u b) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hmaps : Set.MapsTo (fun u : Time => max a (min u b)) (Set.Ici t)
      (Set.Ici (max a (min t b))) := fun u hu =>
    max_le_max le_rfl (min_le_min hu le_rfl)
  exact ((hright _).comp hg.continuousWithinAt hmaps).sub continuousWithinAt_const

theorem measurable_windowPath (a b : Time) :
    Measurable fun X : Time → ℝ => windowPath X a b :=
  measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- **The backlog seen since `a` is the backlog of the path within the window.** For a path
that never decreases and is continuous from the right, and `a ≤ τ ≤ b`, the backlog at `τ`
seen since `a` is the backlog at `τ` of the path within `[a, b]`, a measurable function of
that path (`measurable_backlogM`). -/
theorem backlogSince_eq_backlogM {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {a b τ : Time} (haτ : a ≤ τ)
    (hτb : τ ≤ b) : backlogSince X a τ = backlogM (windowPath X a b) τ := by
  symm
  have hBb := bddAbove_backlogH_set hmono (τ - a) τ
  refine backlogM_eq (windowPath_monotone hmono a b) (windowPath_right hright a b) ⟨?_, ?_⟩
  · rintro x ⟨u, hu, rfl⟩
    rcases le_or_gt a u with hau | hua
    · rw [windowPath_eq haτ hτb, windowPath_eq hau (hu.trans hτb)]
      have e : X τ - X a - (X u - X a) - (τ - u) = X τ - X u - (τ - u) := by ring
      rw [e]
      exact le_csSup hBb ⟨u, ⟨by linarith, hu⟩, rfl⟩
    · rw [windowPath_eq haτ hτb, windowPath_eq_zero hua.le]
      have h1 : X τ - X a - (τ - a) ≤ backlogSince X a τ :=
        le_csSup hBb ⟨a, ⟨by linarith, haτ⟩, rfl⟩
      linarith
  · intro B hB
    refine csSup_le ⟨0, τ, ⟨by linarith, le_rfl⟩, by ring⟩ ?_
    rintro x ⟨u, hu, rfl⟩
    have hau : a ≤ u := by linarith [hu.1]
    have := hB ⟨u, hu.2, rfl⟩
    rw [windowPath_eq haτ hτb, windowPath_eq hau (hu.2.trans hτb)] at this
    linarith

/-- **The paths within windows that follow one another are independent**, for a process
with independent increments. -/
theorem iIndepFun_windowPath [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : HasIndepIncrements X P) (hXm : ∀ t, AEMeasurable (X t) P) {a b : ℕ → ℝ}
    (hab : ∀ k, a k ≤ b k) (hdisj : ∀ k k', k < k' → b k ≤ a k') :
    iIndepFun (fun k ω => windowPath (fun t => X t ω) (a k) (b k)) P := by
  classical
  refine iIndepFun.iIndepFun_process₀
    (X := fun k t ω => windowPath (fun t => X t ω) (a k) (b k) t)
    (fun k t => (hXm _).sub (hXm _)) fun I J => ?_
  set J' : I → Finset ℝ := fun k =>
    insert (a k) ((J k).image fun t => max (a k) (min t (b k))) with hJ'
  have hwin := iIndepFun_window_increments hX hXm I hdisj J' (fun k s hs => by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨le_rfl, hab k⟩
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨le_max_left _ _, max_le (hab k) (min_le_right _ _)⟩)
  set ρ : (k : I) → (J' k → ℝ) → (J k → ℝ) := fun k v t =>
    v ⟨a k, Finset.mem_insert_self _ _⟩
      - v ⟨max (a k) (min t (b k)), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ t.2)⟩
    with hρ
  have hρm : ∀ k, Measurable (ρ k) := fun k =>
    measurable_pi_iff.mpr fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have heq : (fun (k : I) => ρ k ∘ fun ω (s : J' k) => X (b k) ω - X s ω)
      = fun (k : I) ω (t : J k) => windowPath (fun t => X t ω) (a k) (b k) t := by
    funext k ω t
    simp only [Function.comp_apply, hρ, windowPath]
    ring
  rw [← heq]
  exact hwin.comp ρ hρm

end LocalIndependence

/-! ## The local capped delay from the paths within the window -/

section WindowDelay

/-- When a message sent at `s` leaves its host, from the path `x₁` of the pauses of the host
within the window, capped at `s + L`. -/
def windowLeaves (s L : ℝ) (x₁ : Time → ℝ) : ℝ := min (s + backlogM x₁ s) (s + L)

/-- When the message is released onto the link, from the window paths `x₁` and `x₂` (the
pauses of the link), capped at `s + L`. -/
def windowReleased (s L : ℝ) (x₁ x₂ : Time → ℝ) : ℝ :=
  min (windowLeaves s L x₁ + backlogM x₂ (windowLeaves s L x₁)) (s + L)

/-- When the message arrives, with the couplings `κ κ'` and the jitter factors `φ φ'` of the link
to the storms of the shared medium and of the shared channel, the fixed part `c` of the travel
time, the jitter values `v₁ v₂`, the per-message jitter `p` and the window paths `x₅` of the storms
of the shared medium of the sending host and `x₇` of the shifted storms of the shared channel,
capped at `s + L`. -/
def windowArrives (κ φ κ' φ' c s L : ℝ) (x₁ x₂ : Time → ℝ) (v₁ v₂ p : ℝ) (x₅ x₇ : Time → ℝ) : ℝ :=
  min (windowReleased s L x₁ x₂ + travelTime κ φ κ' φ' c (backlogM x₅ (windowLeaves s L x₁))
    (backlogM x₇ (windowLeaves s L x₁)) v₁ v₂ p) (s + L)

/-- When the message reaches the kernel of the receiver, with the jitter value `v₃`. -/
def windowReaches (κ φ κ' φ' c s L : ℝ) (x₁ x₂ : Time → ℝ) (v₁ v₂ v₃ p : ℝ)
    (x₅ x₇ : Time → ℝ) : ℝ :=
  min (windowArrives κ φ κ' φ' c s L x₁ x₂ v₁ v₂ p x₅ x₇ + v₃) (s + L)

/-- When the program of the receiver handles the message, from the window path `x₄` of the
pauses of the receiving host. -/
def windowObserved (κ φ κ' φ' c s L : ℝ) (x₁ x₂ x₄ : Time → ℝ) (v₁ v₂ v₃ p : ℝ)
    (x₅ x₇ : Time → ℝ) : ℝ :=
  min (windowReaches κ φ κ' φ' c s L x₁ x₂ v₁ v₂ v₃ p x₅ x₇
    + backlogM x₄ (windowReaches κ φ κ' φ' c s L x₁ x₂ v₁ v₂ v₃ p x₅ x₇)) (s + L)

open Classical in
/-- **The local capped delay from the paths within the window and the values read**: the couplings
`κ κ'` and the jitter factors `φ φ'` of the link to the storms of the shared medium and of the
shared channel; the window paths `x₁ x₂ x₃ x₄` of the pauses of the sending host, of the link, of
the outages of the link and of the pauses of the receiving host; the three jitter values
`v₁ v₂ v₃`; the per-message jitter `p`; whether the message is dropped, `b`; and the window paths
`x₅ x₆ x₇` of the storms of the shared medium of the sending host, of the storm losses of the link
and of the shifted storms of the shared channel. -/
def windowCappedDelay (κ φ κ' φ' c s L : ℝ) (x₁ x₂ x₃ x₄ : Time → ℝ) (v₁ v₂ v₃ p : ℝ) (b : Bool)
    (x₅ x₆ x₇ : Time → ℝ) : ℝ :=
  if 0 < backlogM x₃ (windowReleased s L x₁ x₂)
      ∨ (b = true ∨ ((0 < backlogM x₅ (windowLeaves s L x₁)
          ∨ 0 < backlogM x₇ (windowLeaves s L x₁))
        ∧ 0 < backlogM x₆ (windowLeaves s L x₁))) then L
  else min (windowObserved κ φ κ' φ' c s L x₁ x₂ x₄ v₁ v₂ v₃ p x₅ x₇ - s) L

section Measurability

variable {β : Type*} [MeasurableSpace β] {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : β → Time → ℝ}
  {v₁ v₂ v₃ p : β → ℝ}

theorem measurable_windowLeaves_comp (s L : ℝ) (h₁ : Measurable x₁) :
    Measurable fun z => windowLeaves s L (x₁ z) :=
  (measurable_const.add (measurable_backlogM.comp (h₁.prodMk measurable_const))).min
    measurable_const

theorem measurable_windowReleased_comp (s L : ℝ) (h₁ : Measurable x₁) (h₂ : Measurable x₂) :
    Measurable fun z => windowReleased s L (x₁ z) (x₂ z) := by
  have hlv := measurable_windowLeaves_comp s L h₁
  exact (hlv.add (measurable_backlogM.comp (h₂.prodMk hlv))).min measurable_const

theorem measurable_windowArrives_comp (κ φ κ' φ' c s L : ℝ) (h₁ : Measurable x₁)
    (h₂ : Measurable x₂) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (hp : Measurable p)
    (h₅ : Measurable x₅) (h₇ : Measurable x₇) :
    Measurable fun z => windowArrives κ φ κ' φ' c s L (x₁ z) (x₂ z) (v₁ z) (v₂ z) (p z) (x₅ z)
      (x₇ z) := by
  have hlv := measurable_windowLeaves_comp s L h₁
  exact ((measurable_windowReleased_comp s L h₁ h₂).add (measurable_travelTime_comp κ φ κ' φ'
    measurable_const (measurable_backlogM.comp (h₅.prodMk hlv))
    (measurable_backlogM.comp (h₇.prodMk hlv)) hv₁ hv₂ hp)).min measurable_const

theorem measurable_windowObserved_comp (κ φ κ' φ' c s L : ℝ) (h₁ : Measurable x₁)
    (h₂ : Measurable x₂) (h₄ : Measurable x₄) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (hv₃ : Measurable v₃) (hp : Measurable p) (h₅ : Measurable x₅) (h₇ : Measurable x₇) :
    Measurable fun z => windowObserved κ φ κ' φ' c s L (x₁ z) (x₂ z) (x₄ z) (v₁ z) (v₂ z) (v₃ z)
      (p z) (x₅ z) (x₇ z) := by
  have hrch : Measurable fun z => windowReaches κ φ κ' φ' c s L (x₁ z) (x₂ z) (v₁ z) (v₂ z) (v₃ z)
      (p z) (x₅ z) (x₇ z) :=
    ((measurable_windowArrives_comp κ φ κ' φ' c s L h₁ h₂ hv₁ hv₂ hp h₅ h₇).add hv₃).min
      measurable_const
  exact (hrch.add (measurable_backlogM.comp (h₄.prodMk hrch))).min measurable_const

theorem measurable_windowCappedDelay_comp (κ φ κ' φ' c s L : ℝ) {b : β → Bool}
    (h₁ : Measurable x₁) (h₂ : Measurable x₂) (h₃ : Measurable x₃) (h₄ : Measurable x₄)
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) (hv₃ : Measurable v₃) (hp : Measurable p)
    (hb : Measurable b) (h₅ : Measurable x₅) (h₆ : Measurable x₆) (h₇ : Measurable x₇) :
    Measurable fun z => windowCappedDelay κ φ κ' φ' c s L (x₁ z) (x₂ z) (x₃ z) (x₄ z) (v₁ z)
      (v₂ z) (v₃ z) (p z) (b z) (x₅ z) (x₆ z) (x₇ z) := by
  classical
  have hlv := measurable_windowLeaves_comp s L h₁
  have hrel := measurable_windowReleased_comp s L h₁ h₂
  have hcond : MeasurableSet {z | 0 < backlogM (x₃ z) (windowReleased s L (x₁ z) (x₂ z))
      ∨ (b z = true ∨ ((0 < backlogM (x₅ z) (windowLeaves s L (x₁ z))
          ∨ 0 < backlogM (x₇ z) (windowLeaves s L (x₁ z)))
        ∧ 0 < backlogM (x₆ z) (windowLeaves s L (x₁ z))))} :=
    (measurableSet_lt measurable_const (measurable_backlogM.comp (h₃.prodMk hrel))).union
      ((hb (measurableSet_singleton true)).union
        (((measurableSet_lt measurable_const (measurable_backlogM.comp (h₅.prodMk hlv))).union
          (measurableSet_lt measurable_const (measurable_backlogM.comp (h₇.prodMk hlv)))).inter
          (measurableSet_lt measurable_const (measurable_backlogM.comp (h₆.prodMk hlv)))))
  exact Measurable.ite hcond measurable_const
    (((measurable_windowObserved_comp κ φ κ' φ' c s L h₁ h₂ h₄ hv₁ hv₂ hv₃ hp h₅ h₇).sub
      measurable_const).min measurable_const)

end Measurability

/-- The index read by `redrawnSince` at `τ`, through the value of the count just after `τ`,
which makes it a measurable function of the count path and of `τ`. -/
def jumpIndex (C : Time → ℝ) (W s : ℝ) (fresh : ℤ) (τ : Time) : ℤ :=
  if 1 ≤ C s - C (s - W) then ⌊valueAfter C τ⌋ else fresh

/-- `redrawnSince` reads the level of index `jumpIndex` when the count is continuous from the
right at `τ`. -/
theorem redrawnSince_eq_jumpIndex {C : Time → ℝ} (level : ℤ → ℝ) (W s : ℝ) (fresh : ℤ)
    {τ : Time} (hright : ContinuousWithinAt C (Set.Ici τ) τ) :
    redrawnSince C level W s fresh τ = level (jumpIndex C W s fresh τ) := by
  unfold redrawnSince jumpIndex
  rw [valueAfter_eq hright]
  split_ifs <;> rfl

theorem measurable_jumpIndex_comp {β : Type*} [MeasurableSpace β] (W s : ℝ) (fresh : ℤ)
    {C : β → Time → ℝ} {τ : β → Time} (hC : Measurable C) (hτ : Measurable τ) :
    Measurable fun z => jumpIndex (C z) W s fresh (τ z) := by
  classical
  unfold jumpIndex
  have hd : Measurable fun z => C z s - C z (s - W) :=
    ((measurable_pi_apply s).comp hC).sub ((measurable_pi_apply (s - W)).comp hC)
  exact Measurable.ite (measurableSet_le measurable_const hd)
    (Int.measurable_floor.comp (measurable_valueAfter.comp (hC.prodMk hτ))) measurable_const

/-- **Different windows read different levels.** For a count that starts at zero, never
decreases and is continuous from the right, windows `[s k - W, s k + L]` that start at or
after time `0` and do not overlap, distinct messages `q k`, and read times
`τ k ∈ [s k, s k + L]`, the indices read are distinct. -/
theorem jumpIndex_injective {C : Time → ℝ} (hmono : Monotone C) (hzero : C 0 = 0)
    (hright : ∀ t, ContinuousWithinAt C (Set.Ici t) t) {W L : ℝ} {s : ℕ → ℝ}
    (hs0 : ∀ k, W ≤ s k) (hsep : ∀ k k', k < k' → s k + L ≤ s k' - W) {q : ℕ → ℕ}
    (hq : Function.Injective q) {τ : ℕ → Time} (hτ : ∀ k, s k ≤ τ k ∧ τ k ≤ s k + L) :
    Function.Injective fun k : ℕ => jumpIndex C W (s k) (-((q k : ℤ) + 1)) (τ k) := by
  have hstart : ∀ k : ℕ, 0 ≤ C (s k - W) := fun k => by
    have h := hmono (show (0 : ℝ) ≤ s k - W by linarith [hs0 k])
    rwa [hzero] at h
  have hval : ∀ k, valueAfter C (τ k) = C (τ k) := fun k => valueAfter_eq (hright _)
  have hpos : ∀ k : ℕ, 1 ≤ C (s k) - C (s k - W) → 1 ≤ ⌊C (τ k)⌋ := fun k hk => by
    rw [Int.le_floor]
    push_cast
    linarith [hstart k, hmono (hτ k).1]
  have hlt : ∀ k k' : ℕ, k < k' → 1 ≤ C (s k') - C (s k' - W) →
      ⌊C (τ k)⌋ < ⌊C (τ k')⌋ := by
    intro k k' hkk' hk'
    have h1 := hmono ((hτ k).2.trans (hsep k k' hkk'))
    have h2 := hmono (hτ k').1
    have h3 : C (τ k) + 1 ≤ C (τ k') := by linarith
    calc ⌊C (τ k)⌋ < ⌊C (τ k)⌋ + 1 := lt_add_one _
      _ = ⌊C (τ k) + 1⌋ := (Int.floor_add_one _).symm
      _ ≤ ⌊C (τ k')⌋ := Int.floor_mono h3
  intro k k' h
  simp only [jumpIndex, hval] at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkk' | hkk'
  · split_ifs at h with h1 h2 h2
    · exact absurd h (hlt k k' hkk' h2).ne
    · have := hpos k h1; omega
    · have := hpos k' h2; omega
    · exact hne (hq (by omega))
  · split_ifs at h with h1 h2 h2
    · exact absurd h.symm (hlt k' k hkk' h1).ne
    · have := hpos k h1; omega
    · have := hpos k' h2; omega
    · exact hne (hq (by omega))

/-- A stage that starts in `[s, T]` and moves by a step `g ≥ 0`, capped at `T`, stays in
`[s, T]`. -/
theorem min_add_mem {s x g T : ℝ} (hx : s ≤ x ∧ x ≤ T) (hg : 0 ≤ g) :
    s ≤ min (x + g) T ∧ min (x + g) T ≤ T :=
  ⟨le_min (by linarith [hx.1]) (hx.1.trans hx.2), min_le_right _ _⟩

variable {m : StreamingWorld.Told H R}

/-- The local stages lie in `[s, s + L]`. -/
theorem localLeaves_mem {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i : H) {W s L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    s ≤ localLeaves d i W s L ∧ localLeaves d i W s L ≤ s + L :=
  min_add_mem ⟨le_rfl, by linarith⟩ (backlogH_nonneg (hd.hostPaused_monotone i) hW s)

theorem localReleased_mem {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i j : H) {W s L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    s ≤ localReleased d i j W s L ∧ localReleased d i j W s L ≤ s + L := by
  have h := localLeaves_mem hd i (s := s) hW hL
  exact min_add_mem h (backlogSince_nonneg (hd.linkPaused_monotone i j) (by linarith [h.1]))

theorem localArrives_mem {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i j : H) {c W s L : ℝ} (hc : 0 ≤ c) (a : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (q : ℕ) :
    s ≤ localArrives f c a d i j W s q L ∧ localArrives f c a d i j W s q L ≤ s + L := by
  have hlv := localLeaves_mem hd i (s := s) hW hL
  have h := localReleased_mem hd i j (s := s) hW hL
  exact min_add_mem h (travelTime_nonneg (f.stormCoupling_nonneg i j)
    (f.stormJitterFactor_nonneg i j) (f.channelCoupling_nonneg i j)
    (f.channelJitterFactor_nonneg i j) hc
    (backlogSince_nonneg (hd.mediumStorm_monotone i) (by linarith [hlv.1]))
    (backlogSince_nonneg (channelPath_monotone hd a) (by linarith [hlv.1]))
    (redrawnSince_nonneg (hd.txJitterLevel_nonneg i) W s _ _)
    (redrawnSince_nonneg (hd.jitterLevel_nonneg i j) W s _ _) (hd.pktJitter_nonneg i j q))

theorem localReaches_mem {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i j : H) {c W s L : ℝ} (hc : 0 ≤ c) (a : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (q : ℕ) :
    s ≤ localReaches f c a d i j W s q L ∧ localReaches f c a d i j W s q L ≤ s + L :=
  min_add_mem (localArrives_mem hd i j hc a hW hL q)
    (redrawnSince_nonneg (hd.rxJitterLevel_nonneg j) W s _ _)

/-- **The local stages from the paths within the window.** -/
theorem localLeaves_eq_window {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i : H) {W s L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    localLeaves d i W s L
      = windowLeaves s L (windowPath (d.hostPaused i) (s - W) (s + L)) := by
  unfold localLeaves windowLeaves
  rw [← backlogSince_eq_backlogM (hd.hostPaused_monotone i) (hd.hostPaused_right i)
    (by linarith : s - W ≤ s) (by linarith : s ≤ s + L), backlogSince, sub_sub_cancel]

theorem localReleased_eq_window {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i j : H) {W s L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    localReleased d i j W s L = windowReleased s L (windowPath (d.hostPaused i) (s - W) (s + L))
      (windowPath (d.linkPaused i j) (s - W) (s + L)) := by
  have h := localLeaves_mem hd i (s := s) hW hL
  unfold localReleased windowReleased
  rw [← localLeaves_eq_window hd i hW hL,
    ← backlogSince_eq_backlogM (hd.linkPaused_monotone i j) (hd.linkPaused_right i j)
      (by linarith [h.1]) h.2]

theorem localArrives_eq_window {f : StreamingWorld.Member m} {d : StreamingWorld.Draw H R}
    (hd : d.Shaped f) (i j : H) (c a : ℝ) {W s L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) (q : ℕ) :
    localArrives f c a d i j W s q L
      = windowArrives (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
        (f.channelJitterFactor i j) c s L
        (windowPath (d.hostPaused i) (s - W) (s + L))
        (windowPath (d.linkPaused i j) (s - W) (s + L))
        (redrawnSince (d.txJitterCount i) (d.txJitterLevel i) W s (-((q : ℤ) + 1))
          (localLeaves d i W s L))
        (redrawnSince (d.jitterCount i j) (d.jitterLevel i j) W s (-((q : ℤ) + 1))
          (localReleased d i j W s L)) (d.pktJitter i j q)
        (windowPath (d.mediumStorm i) (s - W) (s + L))
        (windowPath (channelPath d a) (s - W) (s + L)) := by
  have h := localLeaves_mem hd i (s := s) hW hL
  unfold localArrives windowArrives
  rw [← localReleased_eq_window hd i j hW hL, ← localLeaves_eq_window hd i hW hL,
    ← backlogSince_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i)
      (by linarith [h.1]) h.2,
    ← backlogSince_eq_backlogM (channelPath_monotone hd a) (channelPath_right hd a)
      (by linarith [h.1]) h.2]

theorem localCappedDelayH_eq_window {f : StreamingWorld.Member m}
    {d : StreamingWorld.Draw H R} (hd : d.Shaped f) (i j : H) {c W s L : ℝ} (hc : 0 ≤ c) (a : ℝ)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (q : ℕ) :
    localCappedDelayH f c a d i j W s q L
      = windowCappedDelay (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
        (f.channelJitterFactor i j) c s L
        (windowPath (d.hostPaused i) (s - W) (s + L))
        (windowPath (d.linkPaused i j) (s - W) (s + L))
        (windowPath (d.outage i j) (s - W) (s + L))
        (windowPath (d.hostPaused j) (s - W) (s + L))
        (redrawnSince (d.txJitterCount i) (d.txJitterLevel i) W s (-((q : ℤ) + 1))
          (localLeaves d i W s L))
        (redrawnSince (d.jitterCount i j) (d.jitterLevel i j) W s (-((q : ℤ) + 1))
          (localReleased d i j W s L))
        (redrawnSince (d.rxJitterCount j) (d.rxJitterLevel j) W s (-((q : ℤ) + 1))
          (localArrives f c a d i j W s q L))
        (d.pktJitter i j q) (d.dropped i j q) (windowPath (d.mediumStorm i) (s - W) (s + L))
        (windowPath (d.stormLoss i j) (s - W) (s + L))
        (windowPath (channelPath d a) (s - W) (s + L)) := by
  have hlv := localLeaves_mem hd i (s := s) hW hL
  have hrel := localReleased_mem hd i j (s := s) hW hL
  have hrch := localReaches_mem hd i j (s := s) hc a hW hL q
  have hobs : localObserved f c a d i j W s q L
      = windowObserved (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
        (f.channelJitterFactor i j) c s L
        (windowPath (d.hostPaused i) (s - W) (s + L))
        (windowPath (d.linkPaused i j) (s - W) (s + L))
        (windowPath (d.hostPaused j) (s - W) (s + L))
        (redrawnSince (d.txJitterCount i) (d.txJitterLevel i) W s (-((q : ℤ) + 1))
          (localLeaves d i W s L))
        (redrawnSince (d.jitterCount i j) (d.jitterLevel i j) W s (-((q : ℤ) + 1))
          (localReleased d i j W s L))
        (redrawnSince (d.rxJitterCount j) (d.rxJitterLevel j) W s (-((q : ℤ) + 1))
          (localArrives f c a d i j W s q L)) (d.pktJitter i j q)
        (windowPath (d.mediumStorm i) (s - W) (s + L))
        (windowPath (channelPath d a) (s - W) (s + L)) := by
    have e : localReaches f c a d i j W s q L = min (localArrives f c a d i j W s q L
        + redrawnSince (d.rxJitterCount j) (d.rxJitterLevel j) W s (-((q : ℤ) + 1))
          (localArrives f c a d i j W s q L)) (s + L) := rfl
    unfold localObserved windowObserved windowReaches
    rw [← localArrives_eq_window hd i j c a hW hL q, ← e,
      ← backlogSince_eq_backlogM (hd.hostPaused_monotone j) (hd.hostPaused_right j)
        (by linarith [hrch.1]) hrch.2]
  unfold localCappedDelayH windowCappedDelay
  rw [hobs, ← localReleased_eq_window hd i j hW hL, ← localLeaves_eq_window hd i hW hL,
    ← backlogSince_eq_backlogM (hd.outage_monotone i j) (hd.outage_right i j)
      (by linarith [hrel.1]) hrel.2,
    ← backlogSince_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i)
      (by linarith [hlv.1]) hlv.2,
    ← backlogSince_eq_backlogM (channelPath_monotone hd a) (channelPath_right hd a)
      (by linarith [hlv.1]) hlv.2,
    ← backlogSince_eq_backlogM (hd.stormLoss_monotone i j) (hd.stormLoss_right i j)
      (by linarith [hlv.1]) hlv.2]

end WindowDelay

/-! ## Independence of the local capped delays for a fixed link delay -/

section StreamingLocalIndependence

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- Functions of disjoint sets of parts of the draw are independent. -/
theorem streaming_indepFun_parts [Countable H] (hD : StreamingWorld.Prior m f P D)
    {S T : Set (StreamingWorld.Part H R)} (hST : Disjoint S T) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {φ : ((p : S) → (p : StreamingWorld.Part H R).Val) → α}
    {ψ : ((p : T) → (p : StreamingWorld.Part H R).Val) → β}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω => φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p)
      (fun ω => ψ fun p => (D ω).part (GenerativeWorld.refOrientation H) p) P := by
  have _ := hD.prob
  exact ((hD.independent _).indepFun_set₀ hST fun p =>
    (StreamingWorld.measurable_part _ p).comp_aemeasurable hD.aemeasurable).comp hφ hψ

/-- The parts of the draw that the local delays on the link from `i` to `j` read, apart from
the redrawn levels. -/
def linkSourceParts (i j : H) : Set (StreamingWorld.Part H R) :=
  {p | p = .hostPaused i ∨ p = .linkPaused i j ∨ p = .outage i j ∨ p = .hostPaused j
    ∨ p = .pktJitter i j ∨ (∃ n, p = .dropped i j n) ∨ p = .txJitterCount i
    ∨ p = .jitterCount i j ∨ p = .rxJitterCount j ∨ p = .mediumStorm i ∨ p = .stormLoss i j
    ∨ p = .channelStorm}

/-- The type of the values of the sources of the local delays on a link (`linkSources`). -/
abbrev LinkSourceValues : Type :=
  (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (ℕ → ℝ) × (ℕ → Bool) × (Time → ℝ)
    × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)

/-- The values of the parts in `linkSourceParts`: the pauses of the sending host, of the link,
the outages of the link, the pauses of the receiving host, the per-message jitters, the drops,
the three redraw counts, the storms of the shared medium of the sending host, the storm losses
of the link and the storms of the shared channel. -/
def linkSources (d : StreamingWorld.Draw H R) (i j : H) : LinkSourceValues :=
  (d.hostPaused i, d.linkPaused i j, d.outage i j, d.hostPaused j, d.pktJitter i j,
    d.dropped i j, d.txJitterCount i, d.jitterCount i j, d.rxJitterCount j, d.mediumStorm i,
    d.stormLoss i j, d.channelStorm)

/-- `linkSources` from the values of the parts in `linkSourceParts`. -/
def linkSourcesOfParts (i j : H)
    (x : (p : linkSourceParts (R := R) i j) → (p : StreamingWorld.Part H R).Val) :
    LinkSourceValues :=
  (x ⟨_, Or.inl rfl⟩, x ⟨_, Or.inr (Or.inl rfl)⟩, x ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
    fun n => x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))))))))⟩,
    x ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr rfl))))))))))⟩)

theorem measurable_linkSourcesOfParts (i j : H) :
    Measurable (linkSourcesOfParts (R := R) i j) := by
  unfold linkSourcesOfParts
  refine (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk ((measurable_pi_iff.mpr fun n => measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))))))))))

theorem disjoint_linkSourceParts_level (i j : H) {p : StreamingWorld.Part H R}
    (hp : p = .txJitterLevel i ∨ p = .jitterLevel i j ∨ p = .rxJitterLevel j) :
    p ∉ linkSourceParts i j := by
  rcases hp with rfl | rfl | rfl <;> simp [linkSourceParts]

/-- The sources of the local delays and the three redrawn levels, in the order in which the
local delays read them, are independent of what comes before. -/
theorem streaming_indepFun_levels [Countable H] (hD : StreamingWorld.Prior m f P D) (i j : H) :
    IndepFun (fun ω => linkSources (D ω) i j) (fun ω => (D ω).txJitterLevel i) P
    ∧ IndepFun (fun ω => (linkSources (D ω) i j, (D ω).txJitterLevel i))
        (fun ω => (D ω).jitterLevel i j) P
    ∧ IndepFun (fun ω => (linkSources (D ω) i j, (D ω).txJitterLevel i, (D ω).jitterLevel i j))
        (fun ω => (D ω).rxJitterLevel j) P := by
  have hres : ∀ {T : Set (StreamingWorld.Part H R)} (hT : linkSourceParts i j ⊆ T), Measurable
      fun x : (p : T) → (p : StreamingWorld.Part H R).Val =>
        linkSourcesOfParts (R := R) i j fun p => x ⟨p.1, hT p.2⟩ :=
    fun _ => (measurable_linkSourcesOfParts i j).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  refine ⟨?_, ?_, ?_⟩
  · exact streaming_indepFun_parts hD (S := linkSourceParts i j) (T := {.txJitterLevel i})
      (Set.disjoint_singleton_right.mpr (disjoint_linkSourceParts_level i j (Or.inl rfl)))
      (measurable_linkSourcesOfParts i j) (measurable_pi_apply ⟨_, rfl⟩)
  · refine streaming_indepFun_parts hD
      (S := linkSourceParts i j ∪ {.txJitterLevel i}) (T := {.jitterLevel i j}) ?_
      ((hres Set.subset_union_left).prodMk (measurable_pi_apply ⟨_, Or.inr rfl⟩))
      (measurable_pi_apply ⟨_, rfl⟩)
    refine Set.disjoint_singleton_right.mpr fun h => ?_
    rcases h with h | h
    · exact disjoint_linkSourceParts_level i j (Or.inr (Or.inl rfl)) h
    · simp at h
  · refine streaming_indepFun_parts hD
      (S := linkSourceParts i j ∪ {.txJitterLevel i, .jitterLevel i j})
      (T := {.rxJitterLevel j}) ?_
      ((hres Set.subset_union_left).prodMk ((measurable_pi_apply ⟨_, Or.inr (Or.inl rfl)⟩).prodMk
        (measurable_pi_apply ⟨_, Or.inr (Or.inr rfl)⟩))) (measurable_pi_apply ⟨_, rfl⟩)
    refine Set.disjoint_singleton_right.mpr fun h => ?_
    rcases h with h | h
    · exact disjoint_linkSourceParts_level i j (Or.inr (Or.inr rfl)) h
    · simp at h

/-- The pauses of the two hosts and the link, the outages of the link, the per-message
jitters, the drops, the storms of the shared medium of the sending host, the storm losses of
the link and the storms of the shared channel are independent of what comes before them in this
order. -/
theorem streaming_indepFun_sources [Countable H] (hD : StreamingWorld.Prior m f P D) {i j : H}
    (hij : i ≠ j) :
    IndepFun (fun ω => (D ω).hostPaused i) (fun ω => (D ω).linkPaused i j) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j))
        (fun ω => (D ω).outage i j) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j, (D ω).outage i j))
        (fun ω => (D ω).hostPaused j) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j, (D ω).outage i j,
        (D ω).hostPaused j)) (fun ω => (D ω).pktJitter i j) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j, (D ω).outage i j,
        (D ω).hostPaused j, (D ω).pktJitter i j)) (fun ω => (D ω).dropped i j) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j, (D ω).outage i j,
        (D ω).hostPaused j, (D ω).pktJitter i j, (D ω).dropped i j))
        (fun ω => (D ω).mediumStorm i) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j, (D ω).outage i j,
        (D ω).hostPaused j, (D ω).pktJitter i j, (D ω).dropped i j, (D ω).mediumStorm i))
        (fun ω => (D ω).stormLoss i j) P
    ∧ IndepFun (fun ω => ((D ω).hostPaused i, (D ω).linkPaused i j, (D ω).outage i j,
        (D ω).hostPaused j, (D ω).pktJitter i j, (D ω).dropped i j, (D ω).mediumStorm i,
        (D ω).stormLoss i j)) (fun ω => (D ω).channelStorm) P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact streaming_indepFun_parts hD (S := {.hostPaused i}) (T := {.linkPaused i j})
      (by simp) (measurable_pi_apply ⟨_, rfl⟩) (measurable_pi_apply ⟨_, rfl⟩)
  · exact streaming_indepFun_parts hD (S := {.hostPaused i, .linkPaused i j})
      (T := {.outage i j}) (by simp)
      ((measurable_pi_apply ⟨_, Or.inl rfl⟩).prodMk (measurable_pi_apply ⟨_, Or.inr rfl⟩))
      (measurable_pi_apply ⟨_, rfl⟩)
  · exact streaming_indepFun_parts hD (S := {.hostPaused i, .linkPaused i j, .outage i j})
      (T := {.hostPaused j}) (by simp [Ne.symm hij])
      ((measurable_pi_apply ⟨_, Or.inl rfl⟩).prodMk
        ((measurable_pi_apply ⟨_, Or.inr (Or.inl rfl)⟩).prodMk
          (measurable_pi_apply ⟨_, Or.inr (Or.inr rfl)⟩)))
      (measurable_pi_apply ⟨_, rfl⟩)
  · exact streaming_indepFun_parts hD
      (S := {.hostPaused i, .linkPaused i j, .outage i j, .hostPaused j})
      (T := {.pktJitter i j}) (by simp)
      ((measurable_pi_apply ⟨_, Or.inl rfl⟩).prodMk
        ((measurable_pi_apply ⟨_, Or.inr (Or.inl rfl)⟩).prodMk
          ((measurable_pi_apply ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩).prodMk
            (measurable_pi_apply ⟨_, Or.inr (Or.inr (Or.inr rfl))⟩))))
      (measurable_pi_apply ⟨_, rfl⟩)
  · refine streaming_indepFun_parts hD
      (S := {.hostPaused i, .linkPaused i j, .outage i j, .hostPaused j, .pktJitter i j})
      (T := Set.range (StreamingWorld.Part.dropped i j)) ?_
      ((measurable_pi_apply ⟨_, Or.inl rfl⟩).prodMk
        ((measurable_pi_apply ⟨_, Or.inr (Or.inl rfl)⟩).prodMk
          ((measurable_pi_apply ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩).prodMk
            ((measurable_pi_apply ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩).prodMk
              (measurable_pi_apply ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))))
      (measurable_pi_iff.mpr fun n => measurable_pi_apply
        (⟨.dropped i j n, n, rfl⟩ : ↥(Set.range (StreamingWorld.Part.dropped (R := R) i j))))
    refine Set.disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨n, rfl⟩ := hp'
    simp at hp
  · let S : Set (StreamingWorld.Part H R) :=
      {.hostPaused i, .linkPaused i j, .outage i j, .hostPaused j, .pktJitter i j}
        ∪ Set.range (StreamingWorld.Part.dropped i j)
    exact streaming_indepFun_parts hD (S := S) (T := {.mediumStorm i}) (by simp [S])
      ((measurable_pi_apply ⟨_, Or.inl (Or.inl rfl)⟩).prodMk
        ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inl rfl))⟩).prodMk
          ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩).prodMk
            ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩).prodMk
              ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩).prodMk
                (measurable_pi_iff.mpr fun n =>
                  measurable_pi_apply (⟨.dropped i j n, Or.inr ⟨n, rfl⟩⟩ : S)))))))
      (measurable_pi_apply ⟨_, rfl⟩)
  · let S : Set (StreamingWorld.Part H R) :=
      {.hostPaused i, .linkPaused i j, .outage i j, .hostPaused j, .pktJitter i j, .mediumStorm i}
        ∪ Set.range (StreamingWorld.Part.dropped i j)
    exact streaming_indepFun_parts hD (S := S) (T := {.stormLoss i j}) (by simp [S])
      ((measurable_pi_apply ⟨_, Or.inl (Or.inl rfl)⟩).prodMk
        ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inl rfl))⟩).prodMk
          ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩).prodMk
            ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩).prodMk
              ((measurable_pi_apply
                ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩).prodMk
                ((measurable_pi_iff.mpr fun n =>
                  measurable_pi_apply (⟨.dropped i j n, Or.inr ⟨n, rfl⟩⟩ : S)).prodMk
                  (measurable_pi_apply
                    ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)))))))
      (measurable_pi_apply ⟨_, rfl⟩)
  · let S : Set (StreamingWorld.Part H R) :=
      {.hostPaused i, .linkPaused i j, .outage i j, .hostPaused j, .pktJitter i j, .mediumStorm i,
        .stormLoss i j} ∪ Set.range (StreamingWorld.Part.dropped i j)
    exact streaming_indepFun_parts hD (S := S) (T := {.channelStorm}) (by simp [S])
      ((measurable_pi_apply ⟨_, Or.inl (Or.inl rfl)⟩).prodMk
        ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inl rfl))⟩).prodMk
          ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩).prodMk
            ((measurable_pi_apply ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩).prodMk
              ((measurable_pi_apply
                ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩).prodMk
                ((measurable_pi_iff.mpr fun n =>
                  measurable_pi_apply (⟨.dropped i j n, Or.inr ⟨n, rfl⟩⟩ : S)).prodMk
                  ((measurable_pi_apply
                    ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩).prodMk
                    (measurable_pi_apply
                      ⟨_, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩))))))))
      (measurable_pi_apply ⟨_, rfl⟩)

/-- The values of a sequence read at given indices, as a measurable function of the sequence
and the indices. -/
theorem measurable_eval_index {ι κ : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] :
    Measurable fun p : (ι → ℝ) × (κ → ι) => fun k => p.1 (p.2 k) := by
  refine measurable_pi_iff.mpr fun k => ?_
  have h : Measurable fun p : (ι → ℝ) × ι => p.1 p.2 :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact h.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- An i.i.d. sequence is a family of independent values. -/
theorem iIndepFun_of_hasLaw_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {V : Ω → ℕ → ℝ}
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => μ) P) : iIndepFun (fun k ω => V ω k) P :=
  (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ => μ) (fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) k).hasLaw.fun_comp hV)
    hV.aemeasurable).mpr hV

theorem measurable_linkSources (i j : H) :
    Measurable fun d : StreamingWorld.Draw H R => linkSources d i j := by
  unfold linkSources
  refine ((measurable_pi_apply i).comp StreamingWorld.measurable_draw_hostPaused).prodMk
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_linkPaused)).prodMk
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_outage)).prodMk
    (((measurable_pi_apply j).comp StreamingWorld.measurable_draw_hostPaused).prodMk
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_pktJitter)).prodMk
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_dropped)).prodMk
    (((measurable_pi_apply i).comp StreamingWorld.measurable_draw_txJitterCount).prodMk
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_jitterCount)).prodMk
    (((measurable_pi_apply j).comp StreamingWorld.measurable_draw_rxJitterCount).prodMk
    (((measurable_pi_apply i).comp StreamingWorld.measurable_draw_mediumStorm).prodMk
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      StreamingWorld.measurable_draw_stormLoss)).prodMk
    StreamingWorld.measurable_draw_channelStorm))))))))))

/-- The shifted path of the storms of the shared channel is a measurable function of the path. -/
theorem measurable_channelPath (a : ℝ) :
    Measurable fun x : Time → ℝ => fun t => x (t + a) - x a :=
  measurable_pi_iff.mpr fun t => (measurable_pi_apply (t + a)).sub (measurable_pi_apply a)

/-- **The local capped delays of windows that do not overlap are independent**, with the
fixed part of the travel time on the link held at a constant `c ≥ 0` and the one of the access to
the shared channel at a constant `a`. For distinct hosts `i ≠ j`, times `s k` with `W ≤ s k` whose
windows `[s k - W, s k + L]` do not overlap, and distinct messages `q k`, the local capped delays
are mutually independent.
Each is a function of the paths of the pauses, outages, storms and storm losses within its
window, of three jitter levels read at indices that no other window reads
(`jumpIndex_injective`), and of the per-message jitter and drop of its message
(`localCappedDelayH_eq_window`). -/
theorem iIndepFun_localCappedDelayH [Countable H] (hD : StreamingWorld.Prior m f P D)
    {i j : H} (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) {W L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L)
    {s : ℕ → ℝ} (hs0 : ∀ k, W ≤ s k) (hsep : ∀ k k', k < k' → s k + L ≤ s k' - W)
    {q : ℕ → ℕ} (hq : Function.Injective q) :
    iIndepFun (fun k ω => localCappedDelayH f c a (D ω) i j W (s k) (q k) L) P := by
  have _ := hD.prob
  classical
  have hab : ∀ k, s k - W ≤ s k + L := fun k => by linarith
  set wf : (Time → ℝ) → ℕ → Time → ℝ := fun X k => windowPath X (s k - W) (s k + L) with hwf
  have hwfm' : ∀ k, Measurable fun X => wf X k := fun k => measurable_windowPath _ _
  have hwfm : Measurable wf := measurable_pi_iff.mpr hwfm'
  -- the paths of each process within the windows are independent across the windows
  have hwin : ∀ {rate : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}, EpisodeProcess rate μ X P →
      iIndepFun (fun k ω => wf (X ω) k) P := fun hX =>
    iIndepFun_windowPath hX.increments hX.aemeasurable_eval (a := fun k => s k - W)
      (b := fun k => s k + L) hab hsep
  have hwm : ∀ {X : Ω → Time → ℝ}, AEMeasurable X P → ∀ k,
      AEMeasurable (fun ω => wf (X ω) k) P := fun hX k => (hwfm' k).comp_aemeasurable hX
  have hpm₁ : AEMeasurable (fun ω => (D ω).hostPaused i) P :=
    (hD.hostPaused_law i).aemeasurable_path
  have hpm₂ : AEMeasurable (fun ω => (D ω).linkPaused i j) P :=
    (hD.linkPaused_law i j).aemeasurable_path
  have hpm₃ : AEMeasurable (fun ω => (D ω).outage i j) P :=
    (hD.outage_law i j).aemeasurable_path
  have hpm₄ : AEMeasurable (fun ω => (D ω).hostPaused j) P :=
    (hD.hostPaused_law j).aemeasurable_path
  have hpm₅ : AEMeasurable (fun ω => (D ω).mediumStorm i) P :=
    (hD.mediumStorm_law i).aemeasurable_path
  have hpm₆ : AEMeasurable (fun ω => (D ω).stormLoss i j) P :=
    (hD.stormLoss_law i j).aemeasurable_path
  have hpm₇ : AEMeasurable (fun ω => channelPath (D ω) a) P :=
    (measurable_channelPath a).comp_aemeasurable hD.channelStorm_law.aemeasurable_path
  have hpktm : ∀ k, AEMeasurable (fun ω => (D ω).pktJitter i j (q k)) P := fun k =>
    (measurable_pi_apply _).comp_aemeasurable (hD.pktJitter_law i j).aemeasurable
  have hdropm : ∀ k, AEMeasurable (fun ω => (D ω).dropped i j (q k)) P := fun k =>
    (hD.dropped_law i j (q k)).aemeasurable
  obtain ⟨F₁, F₂, F₃, F₄, F₅, F₆, F₇, F₈⟩ := streaming_indepFun_sources hD hij
  obtain ⟨G₁, G₂, G₃⟩ := streaming_indepFun_levels hD i j
  have hpkt : iIndepFun (fun k ω => (D ω).pktJitter i j (q k)) P :=
    iIndepFun_eval_injective (hD.pktJitter_law i j) hq
  have hdrop : iIndepFun (fun k ω => (D ω).dropped i j (q k)) P :=
    (hD.independent (GenerativeWorld.refOrientation H)).precomp
      (g := fun k => StreamingWorld.Part.dropped i j (q k))
      (fun k k' h => hq (StreamingWorld.Part.dropped.inj h).2.2)
  -- the paths within the windows, the per-message jitters and the drops, window by window
  have hm₂ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) => (wf z.1 k, wf z.2 k) :=
    fun k => ((hwfm' k).comp measurable_fst).prodMk ((hwfm' k).comp measurable_snd)
  have hm₃ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
      ((wf z.1 k, wf z.2.1 k), wf z.2.2 k) := fun k =>
    ((hm₂ k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((hwfm' k).comp (measurable_snd.comp measurable_snd))
  have hm₄ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
      (((wf z.1 k, wf z.2.1 k), wf z.2.2.1 k), wf z.2.2.2 k) := fun k =>
    ((hm₃ k).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
      ((hwfm' k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hm₅ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
      × (ℕ → ℝ) => ((((wf z.1 k, wf z.2.1 k), wf z.2.2.1 k), wf z.2.2.2.1 k), z.2.2.2.2 (q k)) :=
    fun k => ((hm₄ k).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))).prodMk
      ((measurable_pi_apply (q k)).comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))
  have hm₆ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
      × (ℕ → ℝ) × (ℕ → Bool) => (((((wf z.1 k, wf z.2.1 k), wf z.2.2.1 k), wf z.2.2.2.1 k),
        z.2.2.2.2.1 (q k)), z.2.2.2.2.2 (q k)) := fun k =>
    ((hm₅ k).comp (g := fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (ℕ → ℝ) =>
      ((((wf z.1 k, wf z.2.1 k), wf z.2.2.1 k), wf z.2.2.2.1 k), z.2.2.2.2 (q k)))
      (f := fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (ℕ → ℝ) × (ℕ → Bool) =>
        (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1)) (by fun_prop)).prodMk
      ((measurable_pi_apply (q k)).comp (by fun_prop))
  have hm₇ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
      × (ℕ → ℝ) × (ℕ → Bool) × (Time → ℝ) => ((((((wf z.1 k, wf z.2.1 k), wf z.2.2.1 k),
        wf z.2.2.2.1 k), z.2.2.2.2.1 (q k)), z.2.2.2.2.2.1 (q k)), wf z.2.2.2.2.2.2 k) := fun k =>
    ((hm₆ k).comp (f := fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
        × (ℕ → ℝ) × (ℕ → Bool) × (Time → ℝ) =>
        (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1)) (by fun_prop)).prodMk
      ((hwfm' k).comp (by fun_prop))
  have hm₈ : ∀ k, Measurable fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
      × (ℕ → ℝ) × (ℕ → Bool) × (Time → ℝ) × (Time → ℝ) => (((((((wf z.1 k, wf z.2.1 k),
        wf z.2.2.1 k), wf z.2.2.2.1 k), z.2.2.2.2.1 (q k)), z.2.2.2.2.2.1 (q k)),
        wf z.2.2.2.2.2.2.1 k), wf z.2.2.2.2.2.2.2 k) := fun k =>
    ((hm₇ k).comp (f := fun z : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
        × (ℕ → ℝ) × (ℕ → Bool) × (Time → ℝ) × (Time → ℝ) =>
        (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1))
      (by fun_prop)).prodMk ((hwfm' k).comp (by fun_prop))
  have hwc : Measurable fun x : Time → ℝ => wf fun t => x (t + a) - x a :=
    hwfm.comp (measurable_channelPath a)
  have hqm : Measurable fun v : ℕ → ℝ => fun k => v (q k) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (q k)
  have hqb : Measurable fun v : ℕ → Bool => fun k => v (q k) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply (q k)
  have hU₁ := iIndepFun_prodMk (hwm hpm₁) (hwm hpm₂) (hwin (streaming_hostPaused_episode hD i))
    (hwin (streaming_linkPaused_episode hD i j)) (F₁.comp hwfm hwfm)
  have hU₂ := iIndepFun_prodMk (fun k => (hwm hpm₁ k).prodMk (hwm hpm₂ k)) (hwm hpm₃) hU₁
    (hwin (streaming_outage_episode hD i j)) (F₂.comp (measurable_pi_iff.mpr hm₂) hwfm)
  have hU₃ := iIndepFun_prodMk (fun k => ((hwm hpm₁ k).prodMk (hwm hpm₂ k)).prodMk (hwm hpm₃ k))
    (hwm hpm₄) hU₂ (hwin (streaming_hostPaused_episode hD j))
    (F₃.comp (measurable_pi_iff.mpr hm₃) hwfm)
  have hU₄ := iIndepFun_prodMk
    (fun k => (((hwm hpm₁ k).prodMk (hwm hpm₂ k)).prodMk (hwm hpm₃ k)).prodMk (hwm hpm₄ k))
    hpktm hU₃ hpkt (F₄.comp (measurable_pi_iff.mpr hm₄) hqm)
  have hUm₅ := fun k => ((((hwm hpm₁ k).prodMk (hwm hpm₂ k)).prodMk (hwm hpm₃ k)).prodMk
    (hwm hpm₄ k)).prodMk (hpktm k)
  have hU₅ := iIndepFun_prodMk hUm₅ hdropm hU₄ hdrop (F₅.comp (measurable_pi_iff.mpr hm₅) hqb)
  have hUm₆ := fun k => (hUm₅ k).prodMk (hdropm k)
  have hU₆ := iIndepFun_prodMk hUm₆ (hwm hpm₅) hU₅ (hwin (streaming_mediumStorm_episode hD i))
    (F₆.comp (measurable_pi_iff.mpr hm₆) hwfm)
  have hUm₇ := fun k => (hUm₆ k).prodMk (hwm hpm₅ k)
  have hU₇ := iIndepFun_prodMk hUm₇ (hwm hpm₆) hU₆ (hwin (streaming_stormLoss_episode hD i j))
    (F₇.comp (measurable_pi_iff.mpr hm₇) hwfm)
  have hUm₈ := fun k => (hUm₇ k).prodMk (hwm hpm₆ k)
  have hU₈ := iIndepFun_prodMk hUm₈ (hwm hpm₇) hU₇ (hwin (streaming_channelPath_episode hD a))
    (F₈.comp (measurable_pi_iff.mpr hm₈) hwc)
  -- the levels read, each independent of the sources and of the levels read before it
  set base : Ω → LinkSourceValues := fun ω => linkSources (D ω) i j with hbase
  have hbasem : AEMeasurable base P :=
    (measurable_linkSources i j).comp_aemeasurable hD.aemeasurable
  set κ₁ : LinkSourceValues → ℕ → ℤ := fun x k => jumpIndex x.2.2.2.2.2.2.1 W (s k)
    (-((q k : ℤ) + 1)) (windowLeaves (s k) L (wf x.1 k)) with hκ₁
  set κ₂ : LinkSourceValues → ℕ → ℤ := fun x k => jumpIndex x.2.2.2.2.2.2.2.1 W (s k)
    (-((q k : ℤ) + 1)) (windowReleased (s k) L (wf x.1 k) (wf x.2.1 k)) with hκ₂
  set κ₃ : LinkSourceValues × (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℤ := fun y k =>
    jumpIndex y.1.2.2.2.2.2.2.2.2.1 W (s k) (-((q k : ℤ) + 1))
      (windowArrives (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
        (f.channelJitterFactor i j) c (s k) L (wf y.1.1 k)
        (wf y.1.2.1 k) (y.2.1 k) (y.2.2 k) (y.1.2.2.2.2.1 (q k))
        (wf y.1.2.2.2.2.2.2.2.2.2.1 k)
        (wf (fun t => y.1.2.2.2.2.2.2.2.2.2.2.2 (t + a) - y.1.2.2.2.2.2.2.2.2.2.2.2 a) k))
    with hκ₃
  have hκ₁m : Measurable κ₁ := measurable_pi_iff.mpr fun k =>
    measurable_jumpIndex_comp W (s k) _ (by fun_prop)
      (measurable_windowLeaves_comp (s k) L ((hwfm' k).comp measurable_fst))
  have hκ₂m : Measurable κ₂ := measurable_pi_iff.mpr fun k =>
    measurable_jumpIndex_comp W (s k) _ (by fun_prop)
      (measurable_windowReleased_comp (s k) L ((hwfm' k).comp measurable_fst)
        ((hwfm' k).comp (measurable_fst.comp measurable_snd)))
  have hκ₃m : Measurable κ₃ := measurable_pi_iff.mpr fun k =>
    measurable_jumpIndex_comp W (s k) _ (by fun_prop)
      (measurable_windowArrives_comp _ _ _ _ c (s k) L ((hwfm' k).comp (by fun_prop))
        ((hwfm' k).comp (by fun_prop)) ((measurable_pi_apply k).comp (by fun_prop))
        ((measurable_pi_apply k).comp (by fun_prop))
        ((measurable_pi_apply (q k)).comp (by fun_prop)) ((hwfm' k).comp (by fun_prop))
        (((hwfm' k).comp (measurable_channelPath a)).comp (by fun_prop)))
  set V₁ : Ω → ℕ → ℝ := fun ω k => (D ω).txJitterLevel i (κ₁ (base ω) k) with hV₁
  set V₂ : Ω → ℕ → ℝ := fun ω k => (D ω).jitterLevel i j (κ₂ (base ω) k) with hV₂
  set V₃ : Ω → ℕ → ℝ := fun ω k => (D ω).rxJitterLevel j (κ₃ (base ω, V₁ ω, V₂ ω) k)
    with hV₃
  -- the values read are the jitters of the local delays
  have hV₁eq : ∀ ω k, V₁ ω k = redrawnSince ((D ω).txJitterCount i) ((D ω).txJitterLevel i) W
      (s k) (-((q k : ℤ) + 1)) (localLeaves (D ω) i W (s k) L) := fun ω k => by
    rw [redrawnSince_eq_jumpIndex _ _ _ _ ((hD.shaped ω).txJitterCount_right i _),
      localLeaves_eq_window (hD.shaped ω) i hW hL]
    rfl
  have hV₂eq : ∀ ω k, V₂ ω k = redrawnSince ((D ω).jitterCount i j) ((D ω).jitterLevel i j) W
      (s k) (-((q k : ℤ) + 1)) (localReleased (D ω) i j W (s k) L) := fun ω k => by
    rw [redrawnSince_eq_jumpIndex _ _ _ _ ((hD.shaped ω).jitterCount_right i j _),
      localReleased_eq_window (hD.shaped ω) i j hW hL]
    rfl
  have hV₃eq : ∀ ω k, V₃ ω k = redrawnSince ((D ω).rxJitterCount j) ((D ω).rxJitterLevel j) W
      (s k) (-((q k : ℤ) + 1)) (localArrives f c a (D ω) i j W (s k) (q k) L) := fun ω k => by
    rw [redrawnSince_eq_jumpIndex _ _ _ _ ((hD.shaped ω).rxJitterCount_right j _),
      localArrives_eq_window (hD.shaped ω) i j c a hW hL (q k), ← hV₁eq ω k, ← hV₂eq ω k]
    rfl
  -- the indices read are distinct
  have hinj₁ : ∀ ω, Function.Injective (κ₁ (base ω)) := fun ω => by
    have h : κ₁ (base ω) = fun k => jumpIndex ((D ω).txJitterCount i) W (s k)
        (-((q k : ℤ) + 1)) (localLeaves (D ω) i W (s k) L) := by
      funext k
      rw [localLeaves_eq_window (hD.shaped ω) i hW hL]
      rfl
    rw [h]
    exact jumpIndex_injective ((hD.shaped ω).txJitterCount_monotone i)
      ((hD.shaped ω).txJitterCount_zero i) ((hD.shaped ω).txJitterCount_right i) hs0 hsep hq
      fun k => localLeaves_mem (hD.shaped ω) i (s := s k) hW hL
  have hinj₂ : ∀ ω, Function.Injective (κ₂ (base ω)) := fun ω => by
    have h : κ₂ (base ω) = fun k => jumpIndex ((D ω).jitterCount i j) W (s k)
        (-((q k : ℤ) + 1)) (localReleased (D ω) i j W (s k) L) := by
      funext k
      rw [localReleased_eq_window (hD.shaped ω) i j hW hL]
      rfl
    rw [h]
    exact jumpIndex_injective ((hD.shaped ω).jitterCount_monotone i j)
      ((hD.shaped ω).jitterCount_zero i j) ((hD.shaped ω).jitterCount_right i j) hs0 hsep hq
      fun k => localReleased_mem (hD.shaped ω) i j (s := s k) hW hL
  have hinj₃ : ∀ ω, Function.Injective (κ₃ (base ω, V₁ ω, V₂ ω)) := fun ω => by
    have h : κ₃ (base ω, V₁ ω, V₂ ω) = fun k => jumpIndex ((D ω).rxJitterCount j) W (s k)
        (-((q k : ℤ) + 1)) (localArrives f c a (D ω) i j W (s k) (q k) L) := by
      funext k
      rw [localArrives_eq_window (hD.shaped ω) i j c a hW hL (q k), ← hV₁eq ω k, ← hV₂eq ω k]
      rfl
    rw [h]
    exact jumpIndex_injective ((hD.shaped ω).rxJitterCount_monotone j)
      ((hD.shaped ω).rxJitterCount_zero j) ((hD.shaped ω).rxJitterCount_right j) hs0 hsep hq
      fun k => localArrives_mem (hD.shaped ω) i j (s := s k) hc a hW hL (q k)
  have hV₁m : AEMeasurable V₁ P := measurable_eval_index.comp_aemeasurable
    ((hD.txJitterLevel_law i).aemeasurable.prodMk (hκ₁m.comp_aemeasurable hbasem))
  have hV₂m : AEMeasurable V₂ P := measurable_eval_index.comp_aemeasurable
    ((hD.jitterLevel_law i j).aemeasurable.prodMk (hκ₂m.comp_aemeasurable hbasem))
  have hY₃m : AEMeasurable (fun ω => (base ω, V₁ ω, V₂ ω)) P := hbasem.prodMk (hV₁m.prodMk hV₂m)
  have hV₃m : AEMeasurable V₃ P := measurable_eval_index.comp_aemeasurable
    ((hD.rxJitterLevel_law j).aemeasurable.prodMk (hκ₃m.comp_aemeasurable hY₃m))
  have hg₇ : Measurable fun z : LinkSourceValues × (ℤ → ℝ) =>
      (z.1, fun k => z.2 (κ₁ z.1 k)) :=
    measurable_fst.prodMk (measurable_eval_index.comp (measurable_snd.prodMk
      (hκ₁m.comp measurable_fst)))
  have hg₈ : Measurable fun z : LinkSourceValues × (ℤ → ℝ) × (ℤ → ℝ) =>
      (z.1, (fun k => z.2.1 (κ₁ z.1 k)), fun k => z.2.2 (κ₂ z.1 k)) :=
    measurable_fst.prodMk ((measurable_eval_index.comp ((measurable_fst.comp measurable_snd).prodMk
      (hκ₁m.comp measurable_fst))).prodMk (measurable_eval_index.comp
      ((measurable_snd.comp measurable_snd).prodMk (hκ₂m.comp measurable_fst))))
  have hV₁ind : IndepFun base V₁ P :=
    indepFun_eval_injIndex (hD.txJitterLevel_law i) hbasem (hκ₁m.comp_aemeasurable hbasem)
      (G₁.comp (measurable_id.prodMk hκ₁m) measurable_id) hinj₁
  have hV₁i : iIndepFun (fun k ω => V₁ ω k) P := iIndepFun_of_hasLaw_infinitePi
    (hasLaw_eval_injIndex (hD.txJitterLevel_law i) (hκ₁m.comp_aemeasurable hbasem)
      (G₁.comp hκ₁m measurable_id) hinj₁)
  have hV₂ind : IndepFun (fun ω => (base ω, V₁ ω)) V₂ P :=
    indepFun_eval_injIndex (hD.jitterLevel_law i j) (hbasem.prodMk hV₁m)
      (hκ₂m.comp_aemeasurable hbasem)
      (G₂.comp (hg₇.prodMk (hκ₂m.comp measurable_fst)) measurable_id) hinj₂
  have hV₂i : iIndepFun (fun k ω => V₂ ω k) P := iIndepFun_of_hasLaw_infinitePi
    (hasLaw_eval_injIndex (hD.jitterLevel_law i j) (hκ₂m.comp_aemeasurable hbasem)
      (G₂.comp (hκ₂m.comp measurable_fst) measurable_id) hinj₂)
  have hV₃ind : IndepFun (fun ω => (base ω, V₁ ω, V₂ ω)) V₃ P :=
    indepFun_eval_injIndex (hD.rxJitterLevel_law j) hY₃m (hκ₃m.comp_aemeasurable hY₃m)
      (G₃.comp (hg₈.prodMk (hκ₃m.comp hg₈)) measurable_id) hinj₃
  have hV₃i : iIndepFun (fun k ω => V₃ ω k) P := iIndepFun_of_hasLaw_infinitePi
    (hasLaw_eval_injIndex (hD.rxJitterLevel_law j) (hκ₃m.comp_aemeasurable hY₃m)
      (G₃.comp (hκ₃m.comp hg₈) measurable_id) hinj₃)
  -- window by window: the sources, then the three levels read
  have hπ₇ : Measurable fun x : LinkSourceValues => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
      x.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1) := by fun_prop
  have hπ₈ : Measurable fun x : LinkSourceValues => x.2.2.2.2.2.2.2.2.2.2.1 := by fun_prop
  have hπ₉ : Measurable fun x : LinkSourceValues => x.2.2.2.2.2.2.2.2.2.2.2 := by fun_prop
  have hgU : Measurable fun x : LinkSourceValues => fun k =>
      ((((((((wf x.1 k, wf x.2.1 k), wf x.2.2.1 k), wf x.2.2.2.1 k), x.2.2.2.2.1 (q k)),
        x.2.2.2.2.2.1 (q k)), wf x.2.2.2.2.2.2.2.2.2.1 k), wf x.2.2.2.2.2.2.2.2.2.2.1 k),
        wf (fun t => x.2.2.2.2.2.2.2.2.2.2.2 (t + a) - x.2.2.2.2.2.2.2.2.2.2.2 a) k) :=
    measurable_pi_iff.mpr fun k => (((hm₇ k).comp hπ₇).prodMk ((hwfm' k).comp hπ₈)).prodMk
      (((hwfm' k).comp (measurable_channelPath a)).comp hπ₉)
  have hUm : ∀ k, AEMeasurable (fun ω => ((((((((wf ((D ω).hostPaused i) k,
      wf ((D ω).linkPaused i j) k), wf ((D ω).outage i j) k), wf ((D ω).hostPaused j) k),
      (D ω).pktJitter i j (q k)), (D ω).dropped i j (q k)), wf ((D ω).mediumStorm i) k),
      wf ((D ω).stormLoss i j) k), wf (channelPath (D ω) a) k)) P :=
    fun k => (hUm₈ k).prodMk (hwm hpm₇ k)
  have hT₁ := iIndepFun_prodMk hUm (fun k => (measurable_pi_apply k).comp_aemeasurable hV₁m)
    hU₈ hV₁i (hV₁ind.comp hgU measurable_id)
  have hT₂ := iIndepFun_prodMk (fun k => (hUm k).prodMk
      ((measurable_pi_apply k).comp_aemeasurable hV₁m))
    (fun k => (measurable_pi_apply k).comp_aemeasurable hV₂m) hT₁ hV₂i
    (hV₂ind.comp (measurable_pi_iff.mpr fun k => ((measurable_pi_apply k).comp
      (hgU.comp measurable_fst)).prodMk ((measurable_pi_apply k).comp measurable_snd))
      measurable_id)
  have hT₃ := iIndepFun_prodMk (fun k => ((hUm k).prodMk
      ((measurable_pi_apply k).comp_aemeasurable hV₁m)).prodMk
      ((measurable_pi_apply k).comp_aemeasurable hV₂m))
    (fun k => (measurable_pi_apply k).comp_aemeasurable hV₃m) hT₂ hV₃i
    (hV₃ind.comp (measurable_pi_iff.mpr fun k => (((measurable_pi_apply k).comp
      (hgU.comp measurable_fst)).prodMk ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd))).prodMk ((measurable_pi_apply k).comp
      (measurable_snd.comp measurable_snd))) measurable_id)
  have hfin := hT₃.comp (fun k z => windowCappedDelay (f.stormCoupling i j)
      (f.stormJitterFactor i j) (f.channelCoupling i j) (f.channelJitterFactor i j) c (s k) L
      z.1.1.1.1.1.1.1.1.1.1.1 z.1.1.1.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.1.1.1.2
      z.1.1.1.1.1.1.1.1.2 z.1.1.2 z.1.2 z.2 z.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.2
      z.1.1.1.1.1.2 z.1.1.1.1.2 z.1.1.1.2)
    (fun k => measurable_windowCappedDelay_comp _ _ _ _ c (s k) L (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have heq : (fun k ω => localCappedDelayH f c a (D ω) i j W (s k) (q k) L)
      = fun k => (fun z => windowCappedDelay (f.stormCoupling i j) (f.stormJitterFactor i j)
          (f.channelCoupling i j) (f.channelJitterFactor i j) c (s k) L
          z.1.1.1.1.1.1.1.1.1.1.1 z.1.1.1.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.1.1.1.2
          z.1.1.1.1.1.1.1.1.2 z.1.1.2 z.1.2 z.2 z.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.2
          z.1.1.1.1.1.2 z.1.1.1.1.2 z.1.1.1.2) ∘ fun ω => (((((((((((wf ((D ω).hostPaused i) k,
            wf ((D ω).linkPaused i j) k), wf ((D ω).outage i j) k),
            wf ((D ω).hostPaused j) k), (D ω).pktJitter i j (q k)), (D ω).dropped i j (q k)),
            wf ((D ω).mediumStorm i) k), wf ((D ω).stormLoss i j) k), wf (channelPath (D ω) a) k),
            V₁ ω k), V₂ ω k), V₃ ω k) := by
    funext k ω
    rw [localCappedDelayH_eq_window (hD.shaped ω) i j hc a hW hL (q k), ← hV₁eq ω k,
      ← hV₂eq ω k, ← hV₃eq ω k]
    rfl
  rw [heq]
  exact hfin

/-- **The local capped delays at times `Δ ≥ W + L` apart are independent**, with the fixed
parts of the travel time and of the access to the shared channel held at constants
(`iIndepFun_localCappedDelayH` with `s k = t₀ + k Δ`, `W ≤ t₀`). -/
theorem iIndepFun_localCappedDelayH_spaced [Countable H] (hD : StreamingWorld.Prior m f P D)
    {i j : H} (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) {W L Δ t₀ : ℝ} (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hΔ : W + L ≤ Δ) (ht₀ : W ≤ t₀) {q : ℕ → ℕ} (hq : Function.Injective q) :
    iIndepFun (fun (k : ℕ) ω => localCappedDelayH f c a (D ω) i j W (t₀ + k * Δ) (q k) L) P := by
  have hΔ0 : 0 ≤ Δ := by linarith
  refine iIndepFun_localCappedDelayH hD hij hc a hW hL (s := fun k => t₀ + k * Δ)
    (fun k => ?_) (fun k k' hkk' => ?_) hq
  · have : (0 : ℝ) ≤ k * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ0
    linarith
  · have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hΔ0]

end StreamingLocalIndependence

/-! ## The coupled buffer search on the capped delays for fixed link delays -/

section StreamingHeadline

variable {Ω : Type} [MeasurableSpace Ω] {m : StreamingWorld.Told H R}
  {f : StreamingWorld.Member m} {P : Measure Ω} {D : Ω → StreamingWorld.Draw H R}

/-- The type of the values of `linkData`. -/
abbrev LinkDataValues : Type :=
  (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
    × (ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ) × ℝ × Bool × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)

/-- The parts of the draw that the delay of the message `q` from `i` to `j` reads: the pauses
of the sending host, of the link, the outages of the link, the pauses of the receiving host,
the three redraw counts and their levels, the per-message jitter, the drop, the storms of the
shared medium of the sending host, the storm losses of the link and the storms of the shared
channel. -/
def linkData (d : StreamingWorld.Draw H R) (i j : H) (q : ℕ) : LinkDataValues :=
  (d.hostPaused i, d.linkPaused i j, d.outage i j, d.hostPaused j, d.txJitterCount i,
    d.jitterCount i j, d.rxJitterCount j, d.txJitterLevel i, d.jitterLevel i j,
    d.rxJitterLevel j, d.pktJitter i j q, d.dropped i j q, d.mediumStorm i, d.stormLoss i j,
    d.channelStorm)

theorem aemeasurable_linkData (hD : StreamingWorld.Prior m f P D) (i j : H) (q : ℕ) :
    AEMeasurable (fun ω => linkData (D ω) i j q) P :=
  (hD.hostPaused_law i).aemeasurable_path.prodMk ((hD.linkPaused_law i j).aemeasurable_path.prodMk
    ((hD.outage_law i j).aemeasurable_path.prodMk ((hD.hostPaused_law j).aemeasurable_path.prodMk
    ((hD.txJitterCount_law i).aemeasurable_path.prodMk
    ((hD.jitterCount_law i j).aemeasurable_path.prodMk
    ((hD.rxJitterCount_law j).aemeasurable_path.prodMk ((hD.txJitterLevel_law i).aemeasurable.prodMk
    ((hD.jitterLevel_law i j).aemeasurable.prodMk ((hD.rxJitterLevel_law j).aemeasurable.prodMk
    (((measurable_pi_apply q).comp_aemeasurable (hD.pktJitter_law i j).aemeasurable).prodMk
    ((hD.dropped_law i j q).aemeasurable.prodMk ((hD.mediumStorm_law i).aemeasurable_path.prodMk
    ((hD.stormLoss_law i j).aemeasurable_path.prodMk
    hD.channelStorm_law.aemeasurable_path)))))))))))))

/-- The level of a redrawn value read at the time `τ z`, as a measurable function of `z`. -/
theorem measurable_levelRead_comp {β : Type*} [MeasurableSpace β] {Λ : β → ℤ → ℝ}
    {C : β → Time → ℝ} {τ : β → ℝ} (hΛ : Measurable Λ) (hC : Measurable C) (hτ : Measurable τ) :
    Measurable fun z => Λ z ⌊valueAfter (C z) (τ z)⌋ :=
  (measurable_from_prod_countable_left fun n => measurable_pi_apply n :
    Measurable fun p : (ℤ → ℝ) × ℤ => p.1 p.2).comp
    (hΛ.prodMk (Int.measurable_floor.comp (measurable_valueAfter.comp (hC.prodMk hτ))))

/-- When a message sent at `s` leaves its host, from the path `x₁` of the pauses of the host
through `backlogM`. -/
def leavesOf (s : ℝ) (x₁ : Time → ℝ) : ℝ := s + backlogM x₁ s

/-- When the message is released onto the link, from the path `x₂` of the pauses of the
link. -/
def releasedOf (s : ℝ) (x₁ x₂ : Time → ℝ) : ℝ := leavesOf s x₁ + backlogM x₂ (leavesOf s x₁)

/-- When the message arrives, with the couplings `κ κ'` and the jitter factors `φ φ'` of the link
to the storms of the shared medium and of the shared channel, the fixed part `c` of the travel
time, the redraw counts `C₁ C₂` and levels `Λ₁ Λ₂` of the outgoing and link jitters, the
per-message jitter `p` and the paths `x₅` of the storms of the shared medium of the sending host
and `x₇` of the shifted storms of the shared channel. -/
def arrivesOf (κ φ κ' φ' c s : ℝ) (x₁ x₂ C₁ C₂ : Time → ℝ) (Λ₁ Λ₂ : ℤ → ℝ) (p : ℝ)
    (x₅ x₇ : Time → ℝ) : ℝ :=
  releasedOf s x₁ x₂ + travelTime κ φ κ' φ' c (backlogM x₅ (leavesOf s x₁))
    (backlogM x₇ (leavesOf s x₁)) (Λ₁ ⌊valueAfter C₁ (leavesOf s x₁)⌋)
    (Λ₂ ⌊valueAfter C₂ (releasedOf s x₁ x₂)⌋) p

/-- When the message reaches the kernel of the receiver, with the redraw count `C₃` and
levels `Λ₃` of the incoming jitter. -/
def reachesOf (κ φ κ' φ' c s : ℝ) (x₁ x₂ C₁ C₂ C₃ : Time → ℝ) (Λ₁ Λ₂ Λ₃ : ℤ → ℝ) (p : ℝ)
    (x₅ x₇ : Time → ℝ) : ℝ :=
  arrivesOf κ φ κ' φ' c s x₁ x₂ C₁ C₂ Λ₁ Λ₂ p x₅ x₇
    + Λ₃ ⌊valueAfter C₃ (arrivesOf κ φ κ' φ' c s x₁ x₂ C₁ C₂ Λ₁ Λ₂ p x₅ x₇)⌋

open Classical in
/-- **`cappedDelayAt` through measurable operations**: backlogs through `backlogM` and redrawn
values through the values of the counts just after the times read (`valueAfter`), with the
couplings `κ κ'` and the jitter factors `φ φ'` of the link to the storms of the shared medium and
of the shared channel, the paths `x₃` of the outages and `x₄` of the pauses of the receiving host,
the drop `b`, and the paths `x₅` of the storms of the shared medium of the sending host, `x₆` of
the storm losses of the link and `x₇` of the shifted storms of the shared channel. -/
def cappedDelayOf (κ φ κ' φ' c s L : ℝ) (x₁ x₂ x₃ x₄ C₁ C₂ C₃ : Time → ℝ) (Λ₁ Λ₂ Λ₃ : ℤ → ℝ)
    (p : ℝ) (b : Bool) (x₅ x₆ x₇ : Time → ℝ) : ℝ :=
  if 0 < backlogM x₃ (releasedOf s x₁ x₂)
      ∨ (b = true ∨ ((0 < backlogM x₅ (leavesOf s x₁) ∨ 0 < backlogM x₇ (leavesOf s x₁))
        ∧ 0 < backlogM x₆ (leavesOf s x₁))) then L
  else min (reachesOf κ φ κ' φ' c s x₁ x₂ C₁ C₂ C₃ Λ₁ Λ₂ Λ₃ p x₅ x₇
    + backlogM x₄ (reachesOf κ φ κ' φ' c s x₁ x₂ C₁ C₂ C₃ Λ₁ Λ₂ Λ₃ p x₅ x₇) - s) L

/-- `backlogM` of a measurable path at a measurable time is measurable. -/
theorem measurable_backlogM_apply {β : Type*} [MeasurableSpace β] {X : β → Time → ℝ}
    {τ : β → ℝ} (hX : Measurable X) (hτ : Measurable τ) :
    Measurable fun z => backlogM (X z) (τ z) :=
  Measurable.comp (g := fun p : (Time → ℝ) × ℝ => backlogM p.1 p.2) (f := fun z => (X z, τ z))
    measurable_backlogM (hX.prodMk hτ)

theorem measurable_cappedDelayOf_comp {β : Type*} [MeasurableSpace β] (κ φ κ' φ' c s L : ℝ)
    {x₁ x₂ x₃ x₄ C₁ C₂ C₃ x₅ x₆ x₇ : β → Time → ℝ} {Λ₁ Λ₂ Λ₃ : β → ℤ → ℝ} {p : β → ℝ}
    {b : β → Bool}
    (hx₁ : Measurable x₁) (hx₂ : Measurable x₂) (hx₃ : Measurable x₃) (hx₄ : Measurable x₄)
    (hC₁ : Measurable C₁) (hC₂ : Measurable C₂) (hC₃ : Measurable C₃) (hΛ₁ : Measurable Λ₁)
    (hΛ₂ : Measurable Λ₂) (hΛ₃ : Measurable Λ₃) (hp : Measurable p) (hb : Measurable b)
    (hx₅ : Measurable x₅) (hx₆ : Measurable x₆) (hx₇ : Measurable x₇) :
    Measurable fun z => cappedDelayOf κ φ κ' φ' c s L (x₁ z) (x₂ z) (x₃ z) (x₄ z) (C₁ z) (C₂ z)
      (C₃ z) (Λ₁ z) (Λ₂ z) (Λ₃ z) (p z) (b z) (x₅ z) (x₆ z) (x₇ z) := by
  classical
  have hlv : Measurable fun z => leavesOf s (x₁ z) :=
    measurable_const.add (measurable_backlogM_apply hx₁ measurable_const)
  have hrel : Measurable fun z => releasedOf s (x₁ z) (x₂ z) :=
    hlv.add (measurable_backlogM_apply hx₂ hlv)
  have harr : Measurable fun z => arrivesOf κ φ κ' φ' c s (x₁ z) (x₂ z) (C₁ z) (C₂ z) (Λ₁ z)
      (Λ₂ z) (p z) (x₅ z) (x₇ z) :=
    hrel.add (measurable_travelTime_comp κ φ κ' φ' measurable_const
      (measurable_backlogM_apply hx₅ hlv) (measurable_backlogM_apply hx₇ hlv)
      (measurable_levelRead_comp hΛ₁ hC₁ hlv) (measurable_levelRead_comp hΛ₂ hC₂ hrel) hp)
  have hrch : Measurable fun z => reachesOf κ φ κ' φ' c s (x₁ z) (x₂ z) (C₁ z) (C₂ z) (C₃ z)
      (Λ₁ z) (Λ₂ z) (Λ₃ z) (p z) (x₅ z) (x₇ z) :=
    harr.add (measurable_levelRead_comp hΛ₃ hC₃ harr)
  unfold cappedDelayOf
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_lt measurable_const (measurable_backlogM_apply hx₃ hrel)).union
      ((hb (measurableSet_singleton true)).union
        (((measurableSet_lt measurable_const (measurable_backlogM_apply hx₅ hlv)).union
          (measurableSet_lt measurable_const (measurable_backlogM_apply hx₇ hlv))).inter
          (measurableSet_lt measurable_const (measurable_backlogM_apply hx₆ hlv))))
  · exact ((hrch.add (measurable_backlogM_apply hx₄ hrch)).sub measurable_const).min
      measurable_const

/-- `cappedDelayOf` computes `cappedDelayAt` when the pauses, outages, storms and storm losses
are tame. -/
theorem cappedDelayAt_eq_cappedDelayOf {f : StreamingWorld.Member m}
    {d : StreamingWorld.Draw H R} (hd : d.Shaped f) {i j : H} (c a : ℝ) (s : Time) (q : ℕ)
    (L : ℝ) (h₁ : Tame (d.hostPaused i)) (h₂ : Tame (d.linkPaused i j))
    (h₃ : Tame (d.outage i j)) (h₄ : Tame (d.hostPaused j)) (h₅ : Tame (d.mediumStorm i))
    (h₆ : Tame (d.stormLoss i j)) (h₇ : Tame (channelPath d a)) :
    cappedDelayAt f c a d i j s q L
      = cappedDelayOf (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
        (f.channelJitterFactor i j) c s L (d.hostPaused i)
        (d.linkPaused i j) (d.outage i j) (d.hostPaused j) (d.txJitterCount i)
        (d.jitterCount i j) (d.rxJitterCount j) (d.txJitterLevel i) (d.jitterLevel i j)
        (d.rxJitterLevel j) (d.pktJitter i j q) (d.dropped i j q) (d.mediumStorm i)
        (d.stormLoss i j) (channelPath d a) := by
  have eb : ∀ {X : Time → ℝ}, Monotone X → (∀ t, ContinuousWithinAt X (Set.Ici t) t) →
      Tame X → ∀ t, backlogM X t = GenerativeWorld.backlog X t := fun hm hr ht t =>
    backlogM_eq hm hr (GenerativeWorld.isBacklog_backlog ht hm t)
  have e₁ : leavesOf s (d.hostPaused i) = d.leaves i s := by
    unfold leavesOf
    rw [eb (hd.hostPaused_monotone i) (hd.hostPaused_right i) h₁]
    rfl
  have e₂ : releasedOf s (d.hostPaused i) (d.linkPaused i j) = d.released i j s := by
    unfold releasedOf
    rw [e₁, eb (hd.linkPaused_monotone i j) (hd.linkPaused_right i j) h₂]
    rfl
  have e₃ : arrivesOf (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
      (f.channelJitterFactor i j) c s (d.hostPaused i)
      (d.linkPaused i j) (d.txJitterCount i) (d.jitterCount i j) (d.txJitterLevel i)
      (d.jitterLevel i j) (d.pktJitter i j q) (d.mediumStorm i) (channelPath d a)
      = arrivesAt f c a d i j s q := by
    unfold arrivesOf
    rw [e₁, e₂, valueAfter_eq (hd.txJitterCount_right i _),
      valueAfter_eq (hd.jitterCount_right i j _),
      eb (hd.mediumStorm_monotone i) (hd.mediumStorm_right i) h₅,
      eb (channelPath_monotone hd a) (channelPath_right hd a) h₇]
    rfl
  have e₄ : reachesOf (f.stormCoupling i j) (f.stormJitterFactor i j) (f.channelCoupling i j)
      (f.channelJitterFactor i j) c s (d.hostPaused i)
      (d.linkPaused i j) (d.txJitterCount i) (d.jitterCount i j) (d.rxJitterCount j)
      (d.txJitterLevel i) (d.jitterLevel i j) (d.rxJitterLevel j) (d.pktJitter i j q)
      (d.mediumStorm i) (channelPath d a) = reachesAt f c a d i j s q := by
    unfold reachesOf
    rw [e₃, valueAfter_eq (hd.rxJitterCount_right j _)]
    rfl
  unfold cappedDelayOf cappedDelayAt lostAt
  rw [e₁, e₂, e₄, eb (hd.outage_monotone i j) (hd.outage_right i j) h₃,
    eb (hd.hostPaused_monotone j) (hd.hostPaused_right j) h₄,
    eb (hd.mediumStorm_monotone i) (hd.mediumStorm_right i) h₅,
    eb (channelPath_monotone hd a) (channelPath_right hd a) h₇,
    eb (hd.stormLoss_monotone i j) (hd.stormLoss_right i j) h₆]
  split_ifs <;> rfl

/-- **The capped delay is measurable up to null sets**, when the pauses of the two hosts and
the link, the outages of the link, the storms of the shared medium of the sending host, the
storm losses of the link and the shifted storms of the shared channel are tame almost surely. -/
theorem aemeasurable_cappedDelayAt (hD : StreamingWorld.Prior m f P D) (i j : H) (c a : ℝ)
    (s : Time) (q : ℕ) (L : ℝ) (ht₁ : ∀ᵐ ω ∂P, Tame ((D ω).hostPaused i))
    (ht₂ : ∀ᵐ ω ∂P, Tame ((D ω).linkPaused i j)) (ht₃ : ∀ᵐ ω ∂P, Tame ((D ω).outage i j))
    (ht₄ : ∀ᵐ ω ∂P, Tame ((D ω).hostPaused j)) (ht₅ : ∀ᵐ ω ∂P, Tame ((D ω).mediumStorm i))
    (ht₆ : ∀ᵐ ω ∂P, Tame ((D ω).stormLoss i j))
    (ht₇ : ∀ᵐ ω ∂P, Tame (channelPath (D ω) a)) :
    AEMeasurable (fun ω => cappedDelayAt f c a (D ω) i j s q L) P := by
  have hg := measurable_cappedDelayOf_comp (f.stormCoupling i j) (f.stormJitterFactor i j)
    (f.channelCoupling i j) (f.channelJitterFactor i j) c s L
    (by fun_prop : Measurable fun z : LinkDataValues => z.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ((measurable_channelPath a).comp
      (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
  refine (hg.comp_aemeasurable (aemeasurable_linkData hD i j q)).congr ?_
  filter_upwards [ht₁, ht₂, ht₃, ht₄, ht₅, ht₆, ht₇] with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact (cappedDelayAt_eq_cappedDelayOf (hD.shaped ω) c a s q L h₁ h₂ h₃ h₄ h₅ h₆ h₇).symm

/-- **The local capped delay is measurable up to null sets.** -/
theorem aemeasurable_localCappedDelayH (hD : StreamingWorld.Prior m f P D) (i j : H)
    {c W L : ℝ} (hc : 0 ≤ c) (a : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L) (s : Time) (q : ℕ) :
    AEMeasurable (fun ω => localCappedDelayH f c a (D ω) i j W s q L) P := by
  classical
  have hx₁ : Measurable fun z : LinkDataValues => windowPath z.1 (s - W) (s + L) :=
    (measurable_windowPath _ _).comp (by fun_prop)
  have hx₂ : Measurable fun z : LinkDataValues => windowPath z.2.1 (s - W) (s + L) :=
    (measurable_windowPath _ _).comp (by fun_prop)
  have hx₃ : Measurable fun z : LinkDataValues => windowPath z.2.2.1 (s - W) (s + L) :=
    (measurable_windowPath _ _).comp (by fun_prop)
  have hx₄ : Measurable fun z : LinkDataValues => windowPath z.2.2.2.1 (s - W) (s + L) :=
    (measurable_windowPath _ _).comp (by fun_prop)
  have hx₅ : Measurable fun z : LinkDataValues =>
      windowPath z.2.2.2.2.2.2.2.2.2.2.2.2.1 (s - W) (s + L) :=
    (measurable_windowPath _ _).comp (by fun_prop)
  have hx₆ : Measurable fun z : LinkDataValues =>
      windowPath z.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (s - W) (s + L) :=
    (measurable_windowPath _ _).comp (by fun_prop)
  have hx₇ : Measurable fun z : LinkDataValues =>
      windowPath (fun t => z.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t + a)
        - z.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a) (s - W) (s + L) :=
    ((measurable_windowPath _ _).comp (measurable_channelPath a)).comp (by fun_prop)
  have hev : Measurable fun p : (ℤ → ℝ) × ℤ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hv₁ : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.1 (jumpIndex z.2.2.2.2.1 W s
      (-((q : ℤ) + 1)) (windowLeaves s L (windowPath z.1 (s - W) (s + L)))) :=
    hev.comp ((by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.1).prodMk
      (measurable_jumpIndex_comp W s _ (by fun_prop) (measurable_windowLeaves_comp s L hx₁)))
  have hv₂ : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.1 (jumpIndex z.2.2.2.2.2.1 W s
      (-((q : ℤ) + 1)) (windowReleased s L (windowPath z.1 (s - W) (s + L))
        (windowPath z.2.1 (s - W) (s + L)))) :=
    hev.comp ((by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.1).prodMk
      (measurable_jumpIndex_comp W s _ (by fun_prop) (measurable_windowReleased_comp s L hx₁ hx₂)))
  have hp : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.1 := by fun_prop
  have hv₃ : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.1 (jumpIndex z.2.2.2.2.2.2.1
      W s (-((q : ℤ) + 1)) (windowArrives (f.stormCoupling i j) (f.stormJitterFactor i j)
        (f.channelCoupling i j) (f.channelJitterFactor i j) c s L
        (windowPath z.1 (s - W) (s + L)) (windowPath z.2.1 (s - W) (s + L))
        (z.2.2.2.2.2.2.2.1 (jumpIndex z.2.2.2.2.1 W s (-((q : ℤ) + 1))
          (windowLeaves s L (windowPath z.1 (s - W) (s + L)))))
        (z.2.2.2.2.2.2.2.2.1 (jumpIndex z.2.2.2.2.2.1 W s (-((q : ℤ) + 1))
          (windowReleased s L (windowPath z.1 (s - W) (s + L))
            (windowPath z.2.1 (s - W) (s + L)))))
        z.2.2.2.2.2.2.2.2.2.2.1 (windowPath z.2.2.2.2.2.2.2.2.2.2.2.2.1 (s - W) (s + L))
        (windowPath (fun t => z.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t + a)
          - z.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a) (s - W) (s + L)))) :=
    hev.comp ((by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.1).prodMk
      (measurable_jumpIndex_comp W s _ (by fun_prop)
        (measurable_windowArrives_comp _ _ _ _ c s L hx₁ hx₂ hv₁ hv₂ hp hx₅ hx₇)))
  have hg := measurable_windowCappedDelay_comp (f.stormCoupling i j) (f.stormJitterFactor i j)
    (f.channelCoupling i j) (f.channelJitterFactor i j) c s
    L hx₁ hx₂ hx₃ hx₄ hv₁ hv₂ hv₃ hp
    (by fun_prop : Measurable fun z : LinkDataValues => z.2.2.2.2.2.2.2.2.2.2.2.1) hx₅ hx₆ hx₇
  refine (hg.comp_aemeasurable (aemeasurable_linkData hD i j q)).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  have hd := hD.shaped ω
  simp only [Function.comp_apply, linkData]
  rw [localCappedDelayH_eq_window hd i j hc a hW hL q,
    localArrives_eq_window hd i j c a hW hL q,
    redrawnSince_eq_jumpIndex _ _ _ _ (hd.txJitterCount_right i _),
    redrawnSince_eq_jumpIndex _ _ _ _ (hd.jitterCount_right i j _),
    redrawnSince_eq_jumpIndex _ _ _ _ (hd.rxJitterCount_right j _),
    localLeaves_eq_window hd i hW hL, localReleased_eq_window hd i j hW hL]
  rfl

/-- **Each residue class of the windows of a link is a family of independent local
delays.** For messages `q₀ + k` sent at `t₀ + k δt`, `k < N`, with `W ≤ t₀` and
`W + L ≤ (m + 1) δt`, the local capped delays of the messages whose index is `b` modulo
`m + 1` are mutually independent (`iIndepFun_localCappedDelayH_spaced`). -/
theorem iIndepFun_localCappedDelayH_residue [Countable H] (hD : StreamingWorld.Prior m f P D)
    {i j : H} (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) {W L δt t₀ : ℝ} (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hδt : 0 ≤ δt) (ht₀ : W ≤ t₀) {N : ℕ} (mres : ℕ)
    (hsp : W + L ≤ (mres + 1) * δt) (q₀ : ℕ) (b : Fin (mres + 1)) :
    iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => fun ω =>
      localCappedDelayH f c a (D ω) i j W (t₀ + ((k : Fin N) : ℕ) * δt)
        (q₀ + ((k : Fin N) : ℕ)) L) P := by
  set e : {k : Fin N // residueClass mres k = b} → ℕ := fun k => ((k : Fin N) : ℕ) / (mres + 1)
    with he_def
  have he : ∀ k : {k : Fin N // residueClass mres k = b},
      ((k : Fin N) : ℕ) = (b : ℕ) + e k * (mres + 1) := fun k => by
    have h' : ((k : Fin N) : ℕ) % (mres + 1) = b := congrArg Fin.val k.2
    have := Nat.div_add_mod ((k : Fin N) : ℕ) (mres + 1)
    simp only [he_def]
    rw [← h']
    linarith [Nat.mul_comm (mres + 1) (((k : Fin N) : ℕ) / (mres + 1))]
  have he_inj : Function.Injective e := fun a a' h =>
    Subtype.ext (Fin.ext (by rw [he a, he a', h]))
  have hqinj : Function.Injective fun n : ℕ => q₀ + (b : ℕ) + n * (mres + 1) := fun n n' h => by
    have : n * (mres + 1) = n' * (mres + 1) := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos mres) this
  have hmain := iIndepFun_localCappedDelayH_spaced hD hij hc a hW hL (Δ := (mres + 1) * δt)
    (t₀ := t₀ + (b : ℕ) * δt) hsp (by
      have : (0 : ℝ) ≤ ((b : ℕ) : ℝ) * δt := mul_nonneg (Nat.cast_nonneg _) hδt
      linarith) hqinj
  have hfun : (fun k : {k : Fin N // residueClass mres k = b} => fun ω =>
      localCappedDelayH f c a (D ω) i j W (t₀ + ((k : Fin N) : ℕ) * δt)
        (q₀ + ((k : Fin N) : ℕ)) L)
      = fun k => (fun (n : ℕ) ω => localCappedDelayH f c a (D ω) i j W
          (t₀ + (b : ℕ) * δt + n * ((mres + 1) * δt)) (q₀ + (b : ℕ) + n * (mres + 1)) L) (e k) := by
    funext k ω
    have hk := he k
    have hkr : ((((k : Fin N) : ℕ) : ℝ)) = (b : ℕ) + (e k : ℝ) * (mres + 1) := by
      rw [hk]; push_cast; ring
    simp only []
    rw [hkr, hk]
    congr 1
    · ring
    · ring
  rw [hfun]
  exact hmain.precomp he_inj

/-- **The coupled buffer search on the capped delays of the streaming prior**, with the fixed
parts of the travel times of the links and of the access to the shared channel held at constants.
Let speaker `r` be on host
`rcv r ≠ snd`, and let the window of speaker `r` be the capped delays of the messages
`q₀ + k`, `k < N`, sent by `snd` at `t₀ + k δt`, with the fixed part of the travel time on
the link to `rcv r` set to `c r ≥ 0` and the one of the access to the shared channel to `a r`
(`cappedDelayAt`). If the pauses of the hosts and links and the outages of the links fit the
window `W` (`AdmissiblePause`, with `N_W` probes and decay rate `γ`), the storms of the shared
medium of `snd`, the storm losses of the links and the storms of the shared channel do so or do
not occur (`AdmissibleStorm`), the redraw counts have rates at least `ρ`, `W ≤ t₀` and
`W + L ≤ (m + 1) δt`, then the search `coupledGridOpt` run on the empirical costs of the windows
chooses levels whose true objective exceeds that of any levels in the range of the grid by more
than `gridDiscErr + 2 w (η + η' + δ)` with probability at most
`R (2 (K + 1) (m + 1) exp (-2 ⌊N / (m + 1)⌋ η²) + δ / η')`, where
`δ = 28 exp (-γ N_W) + 3 exp (-ρ W)`. -/
theorem streaming_cappedDelayAt_coupledGridOpt_excess_le [Countable H]
    (hD : StreamingWorld.Prior m f P D) {θ M : ℝ} (hsub : MemberSubExp f θ M) {snd : H}
    {rcv : Fin R → H} (hrcv : ∀ r, snd ≠ rcv r) (c : Fin R → ℝ) (hc : ∀ r, 0 ≤ c r)
    (a : Fin R → ℝ)
    {K N : ℕ} (hN : 0 < N) (mres : ℕ) (wts : Weights) (L_tgt : ℝ) {G : Fin (K + 1) → ℝ}
    (hG : Monotone G) {Δg : ℝ} (hΔg : 0 ≤ Δg)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δg) {W L δt t₀ γ ρ : ℝ} (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hδt : 0 ≤ δt) (ht₀ : W ≤ t₀) (hsp : W + L ≤ (mres + 1) * δt) {NW : ℕ}
    (hfit : ∀ r, AdmissiblePause (f.hostPauseRate snd) θ M W γ NW
      ∧ AdmissiblePause (f.linkPauseRate snd (rcv r)) θ M W γ NW
      ∧ AdmissiblePause (f.outageRate snd (rcv r)) θ M W γ NW
      ∧ AdmissiblePause (f.hostPauseRate (rcv r)) θ M W γ NW)
    (hstorm : ∀ r, AdmissibleStorm (f.stormRate snd) (f.stormLaw snd) θ M W γ NW
      ∧ AdmissibleStorm (f.stormLossRate snd (rcv r)) (f.stormLossLaw snd (rcv r)) θ M W γ NW)
    (hchan : AdmissibleStorm f.channelStormRate f.channelStormLaw θ M W γ NW)
    (hρ : ∀ r, ρ ≤ f.txJitterRate snd ∧ ρ ≤ f.jitterRate snd (rcv r)
      ∧ ρ ≤ f.rxJitterRate (rcv r))
    (q₀ : ℕ) {w η η' : ℝ} (hw : 0 ≤ w) (hη : 0 ≤ η) (hη' : 0 < η') :
    P.real {ω | ∃ Lv : Fin R → ℝ, (∀ r, G 0 ≤ Lv r ∧ Lv r ≤ G (Fin.last K)) ∧
        coupledObj R wts L_tgt (missCost P w fun r (k : Fin N) ω =>
            cappedDelayAt f (c r) (a r) (D ω) snd (rcv r) (t₀ + (k : ℕ) * δt) (q₀ + k) L) Lv
          + gridDiscErr wts L_tgt (G (Fin.last K)) Δg
          + 2 * (w * (η + η' + (28 * Real.exp (-(γ * NW)) + 3 * Real.exp (-(ρ * W)))))
        < coupledObj R wts L_tgt (missCost P w fun r (k : Fin N) ω =>
            cappedDelayAt f (c r) (a r) (D ω) snd (rcv r) (t₀ + (k : ℕ) * δt) (q₀ + k) L)
          (coupledGridOpt wts L_tgt G (empiricalMissCost w fun r (k : Fin N) =>
            cappedDelayAt f (c r) (a r) (D ω) snd (rcv r) (t₀ + (k : ℕ) * δt) (q₀ + k) L))}
      ≤ R * (2 * (K + 1) * (mres + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * η ^ 2)
        + (28 * Real.exp (-(γ * NW)) + 3 * Real.exp (-(ρ * W))) / η') := by
  have _ := hD.prob
  have htame : ∀ {rate : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}, EpisodeProcess rate μ X P →
      SubExpLaw μ θ M → AdmissiblePause rate θ M W γ NW → ∀ᵐ ω ∂P, Tame (X ω) :=
    fun hX hμ hfit => ae_tame_of_subExp hX hμ hfit.2.1
  refine dependent_coupledGridOpt_excess_le₀ hN mres wts L_tgt hG hΔg hstep
    (fun r (k : Fin N) ω =>
      cappedDelayAt f (c r) (a r) (D ω) snd (rcv r) (t₀ + (k : ℕ) * δt) (q₀ + k) L)
    (fun r (k : Fin N) ω =>
      localCappedDelayH f (c r) (a r) (D ω) snd (rcv r) W (t₀ + (k : ℕ) * δt) (q₀ + k) L)
    (fun r k => aemeasurable_cappedDelayAt hD snd (rcv r) (c r) (a r) _ _ L
      (htame (streaming_hostPaused_episode hD snd) (hsub.host snd) (hfit r).1)
      (htame (streaming_linkPaused_episode hD snd (rcv r)) (hsub.link snd (rcv r)) (hfit r).2.1)
      (htame (streaming_outage_episode hD snd (rcv r)) (hsub.outage snd (rcv r))
        (hfit r).2.2.1)
      (htame (streaming_hostPaused_episode hD (rcv r)) (hsub.host (rcv r)) (hfit r).2.2.2)
      (ae_tame_of_storm (streaming_mediumStorm_episode hD snd) (hstorm r).1)
      (ae_tame_of_storm (streaming_stormLoss_episode hD snd (rcv r)) (hstorm r).2)
      (ae_tame_of_storm (streaming_channelPath_episode hD (a r)) hchan))
    (fun r k => aemeasurable_localCappedDelayH hD snd (rcv r) (hc r) (a r) hW hL _ _)
    (fun r b => iIndepFun_localCappedDelayH_residue hD (hrcv r) (hc r) (a r) hW hL hδt ht₀ mres
      hsp q₀ b)
    (by positivity) (fun r k => ?_) hw hη hη'
  have h := measure_localCappedDelayH_ne_le_exp hD hsub snd (rcv r) (c := fun _ => c r)
    (fun _ => hc r) (a r) hW hL (hfit r).1 (hfit r).2.1 (hfit r).2.2.1 (hfit r).2.2.2 (hstorm r).1
    (hstorm r).2 hchan (hρ r) (t₀ + (k : ℕ) * δt) (q₀ + k)
  have hset : {ω | cappedDelayAt f (c r) (a r) (D ω) snd (rcv r) (t₀ + (k : ℕ) * δt) (q₀ + k) L
      ≠ localCappedDelayH f (c r) (a r) (D ω) snd (rcv r) W (t₀ + (k : ℕ) * δt) (q₀ + k) L}
      = {ω | localCappedDelayH f (c r) (a r) (D ω) snd (rcv r) W (t₀ + (k : ℕ) * δt) (q₀ + k) L
        ≠ cappedDelayAt f (c r) (a r) (D ω) snd (rcv r) (t₀ + (k : ℕ) * δt) (q₀ + k) L} := by
    ext ω; exact ne_comm
  rw [hset, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

end StreamingHeadline

end Unisono.Solutions.Optimal.V2
