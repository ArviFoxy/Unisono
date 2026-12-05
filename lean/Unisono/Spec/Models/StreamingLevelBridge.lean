/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDisturbanceSpliced
public import Unisono.Spec.BlockCounts

/-!
# Sample-to-frame level bridge, grid packing, and primal infimum limit

Connects the per-cell disturbance lower bounds of `StreamingDisturbanceSpliced`
to the continuous-time frame-level latency and lip-sync tracking objectives:

1. **Exact causality lower bound** (`captureAt_add_split_lt_outAt`,
   `bufAtM_eq_sub`): on any remote speaker `r`, every played output sample `k`
   satisfies `captureAt ⌊x⌋₊ + δ_r < outAt r k`, so `bufAtM` is exact without
   truncation.
2. **Compact-support level decomposition** (`levelPenalty`, `levelF`, `levelQ`,
   `levelG`): decomposes `levelPenalty(B) = c.latency * (δ + B) + c.tracking * (δ + B - target)^2`
   into a compactly supported Lipschitz piece `levelF` (integrated via its
   bounded antiderivative `levelG`, eliminating all `(1 - u)` and `exp (-2κ)`
   multiplicative losses!) and an excess piece `levelQ` (bounded via fractional
   frame credit `r_k`), giving an exact sample-by-sample bridge
   `sum_buf_level_le_accrued` with only `O(1 / m.rate)` discretization error and
   `O(C_lvl / m.rate) * missedBefore` non-continuous loss.
3. **Primal grid-cell packing** (`telescoping_primal_le`, `sum_cells_packed_le`):
   groups `hostCutSample` and `linkCutSample` cells by output sample `k` and
   applies exact primal telescoping on `v1Disc ≤ v2Disc ≤ v3Disc` (requiring NO
   convexity on the disturbance curves `hostCurveDisc`, `linkSlowCurveDisc`,
   `jitterCurveDisc`!).
4. **Discrete-to-continuous infimum convergence** (`liminf_vDisc_ge`,
   `measurable_vCont`): compact-grid proof that the discrete primal infima
   converge from below to the exact continuous-time primal infima
   `v1Cont`, `v2Cont`, `v3Cont`, which are Borel measurable in `δ`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## 1. Exact causality lower bound on `outAt` vs `captureAt` -/

/-- Every played position `x` in `StreamingWorld` is nonnegative. -/
theorem plays_nonneg_streaming [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {k : ℕ} {x : ℝ}
    (hplay : σ.plays (drawWorld m f hex d hd) lookahead r k = some x) :
    0 ≤ x :=
  (σ.earliest_lt_asked_of_plays (drawWorld m f hex d hd) lookahead
    (E := fun _ T => T)
    (fun _ _ _ _ ha _ hT => hT.trans ((drawWorld m f hex d hd).network.after _ _ _ _ _ ha).le)
    (fun _ _ => le_rfl) hframes hr hplay).1

/-- Any delivered message on `(s, h)` sent at `u` arrives at least `u + δ` later. -/
theorem deliver_ge_add_split [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {i j : H} {u a : Time} {q : ℕ}
    (ha : (drawWorld m f hex d hd).network.deliver i j u q = some a) :
    u + d.split i j * f.roundTrip i j ≤ a := by
  have hdel : d.delivery f i j u q = some a := ha
  unfold Draw.delivery at hdel
  classical
  by_cases hlost : d.lost f i j u q
  · rw [ite_eq_left hlost] at hdel; exact absurd hdel (by simp)
  · rw [ite_eq_right hlost, Option.some.injEq] at hdel
    subst hdel
    have h1 : u ≤ d.leaves i u := by
      unfold Draw.leaves
      linarith [(GenerativeWorld.isBacklog_backlog (hd.hostPaused_tame i) (hd.hostPaused_monotone i) u).nonneg]
    have h2 : d.leaves i u ≤ d.released i j u := by
      unfold Draw.released
      linarith [(GenerativeWorld.isBacklog_backlog (hd.linkPaused_tame i j)
        (hd.linkPaused_monotone i j) (d.leaves i u)).nonneg]
    have hrx : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j u q) := hd.rxJitter_nonneg j _
    have harr_le : d.arrivesAtRx f i j u q ≤ d.reaches f i j u q := by
      unfold Draw.reaches; linarith
    have htx : 0 ≤ d.txJitter i (d.leaves i u) := hd.txJitter_nonneg i _
    have hjit : 0 ≤ d.jitter i j (d.released i j u) := hd.jitter_nonneg i j _
    have hsb : 0 ≤ f.stormCoupling i j * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u) :=
      mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
    have hchb : 0 ≤ f.channelCoupling i j
        * GenerativeWorld.backlog d.channelStorm (d.channelTime f i u) :=
      mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
    have hjs : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u)
            then f.stormJitterFactor i j else 0)
          + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i u)
            then f.channelJitterFactor i j else 0))
        * d.jitter i j (d.released i j u) := by
      refine mul_nonneg ?_ hjit
      have hsf : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i u)
          then f.stormJitterFactor i j else 0 := by
        split_ifs
        · exact f.stormJitterFactor_nonneg i j
        · exact le_rfl
      have hcf : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i u)
          then f.channelJitterFactor i j else 0 := by
        split_ifs
        · exact f.channelJitterFactor_nonneg i j
        · exact le_rfl
      linarith
    have hpkt := hd.pktJitter_nonneg i j q
    have h3 : d.released i j u + d.split i j * f.roundTrip i j ≤ d.reaches f i j u q := by
      unfold Draw.arrivesAtRx at harr_le
      dsimp only at harr_le
      linarith
    have h4 : d.reaches f i j u q ≤ d.observed f i j u q :=
      hd.reaches_le_observed i j u q
    linarith

/-- **Exact causality lower bound:** on any remote speaker `r`, whenever output
sample `k` plays position `x`, `captureAt ⌊x⌋₊ + δ_r < outAt r k`. -/
theorem captureAt_add_split_lt_outAt [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {k : ℕ} {x : ℝ}
    (hplay : σ.plays (drawWorld m f hex d hd) lookahead r k = some x) :
    d.captureAt f ⌊x⌋₊ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
      < d.outAt f r k := by
  by_contra hle
  push Not at hle
  have hx0 : 0 ≤ x := plays_nonneg_streaming hex hd σ lookahead hframes hr hplay
  set c := ⌊x⌋₊ / m.devBlockSize none
  have hc_le : ⌊x⌋₊ ≤ (c + 1) * m.devBlockSize none - 1 := by
    have hlt : ⌊x⌋₊ < c * m.devBlockSize none + m.devBlockSize none :=
      Nat.lt_div_mul_add (m.devBlockSize_pos none)
    have hmul : (c + 1) * m.devBlockSize none = c * m.devBlockSize none + m.devBlockSize none := by ring
    omega
  have ht0_le : d.captureAt f ⌊x⌋₊ ≤ (drawWorld m f hex d hd).source.handed c := by
    have h1 : d.captureAt f ⌊x⌋₊ ≤ d.captureAt f ((c + 1) * m.devBlockSize none - 1) :=
      (hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hc_le) m.rate_pos.le)
    have h2 : d.captureAt f ((c + 1) * m.devBlockSize none - 1) ≤ (drawWorld m f hex d hd).source.handed c :=
      (drawWorld m f hex d hd).source.handed_after c
    exact h1.trans h2
  have hquiet : ∀ u q a, d.captureAt f ⌊x⌋₊ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a →
      d.captureAt f ⌊x⌋₊ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ a := by
    intro u q a hu ha
    linarith [deliver_ge_add_split hex hd ha]
  have hx_le := le_P_of_out_le_quiet hex hd σ lookahead hframes hr hquiet ht0_le hle hplay
  have hcm : ((c * m.devBlockSize none : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ (m.devBlockSize none)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hla : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by exact_mod_cast lookahead.pos
  linarith

/-- On any remote speaker `r` and played sample `k`, `bufAtM` equals the exact
buffer above propagation delay without `max · 0` truncation. -/
theorem bufAtM_eq_sub [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {k : ℕ} {x : ℝ}
    (hplay : σ.plays (drawWorld m f hex d hd) lookahead r k = some x) :
    bufAtM m f d r k x
      = d.outAt f r k - d.captureAt f ⌊x⌋₊
        - d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) := by
  unfold bufAtM
  rw [Draw.outAtM_eq hd, Draw.captureAtM_eq hd]
  have hlt := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hplay
  exact max_eq_left (by linarith)

/-! ## 2. Level penalty, compact-support decomposition, and bounded antiderivative -/

/-- Instantaneous level cost per second at propagation delay `δ` and buffer `B`:
`c.latency * (δ + B) + c.tracking * (δ + B - target)^2`. -/
def levelPenalty (c : Weights) (target δ B : ℝ) : ℝ :=
  (c.latency : ℝ) * (δ + B) + (c.tracking : ℝ) * (δ + B - target) ^ 2

theorem levelPenalty_nonneg (c : Weights) (target : ℝ) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    0 ≤ levelPenalty c target δ B := by
  unfold levelPenalty
  positivity

/-- Multiplier `M = 1 + exp(2κ) / (1 - u)` used to pay for buffer levels above
the compact-support cutoff without any `(1 - u)` or `exp(-2κ)` loss. -/
def excessMult (κ u : ℝ) : ℝ := 1 + Real.exp (2 * κ) / (1 - u)

theorem one_lt_excessMult (κ : ℝ) {u : ℝ} (hu1 : u < 1) : 1 < excessMult κ u := by
  unfold excessMult
  have : 0 < Real.exp (2 * κ) / (1 - u) := div_pos (Real.exp_pos _) (sub_pos.mpr hu1)
  linarith

theorem excessMult_cancel (κ : ℝ) {u : ℝ} (hu1 : u < 1) :
    (excessMult κ u - 1) * ((1 - u) * Real.exp (-(2 * κ))) = 1 := by
  unfold excessMult
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  calc (1 + Real.exp (2 * κ) / (1 - u) - 1) * ((1 - u) * Real.exp (-(2 * κ)))
      = (Real.exp (2 * κ) * Real.exp (-(2 * κ))) * ((1 - u) / (1 - u)) := by ring
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_self h1u, one_mul]

/-- Explicit buffer cutoff `B_M ≥ 0` beyond which `levelPenalty ≥ excessMult * C_lvl`. -/
def levelCutoff (c : Weights) (target C_lvl κ u : ℝ) : ℝ :=
  if 0 < (c.latency : ℝ) then
    max (excessMult κ u * C_lvl / (c.latency : ℝ)) 0
  else if 0 < (c.tracking : ℝ) then
    max target 0 + Real.sqrt (excessMult κ u * C_lvl / (c.tracking : ℝ))
  else 0

theorem levelCutoff_nonneg (c : Weights) (target C_lvl κ u : ℝ) :
    0 ≤ levelCutoff c target C_lvl κ u := by
  unfold levelCutoff
  split_ifs
  · exact le_max_right _ _
  · exact add_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem le_levelPenalty_of_ge_cutoff (c : Weights) (target : ℝ) {C_lvl κ u δ B : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) (hδ : 0 ≤ δ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hB : levelCutoff c target C_lvl κ u ≤ B) :
    excessMult κ u * C_lvl ≤ levelPenalty c target δ B := by
  have hM : 0 ≤ excessMult κ u := (zero_lt_one.trans (one_lt_excessMult κ hu1)).le
  unfold levelCutoff at hB
  by_cases hL : 0 < (c.latency : ℝ)
  · rw [ite_eq_left hL] at hB
    have h1 : excessMult κ u * C_lvl / (c.latency : ℝ) ≤ B := (le_max_left _ _).trans hB
    have h2 : excessMult κ u * C_lvl ≤ (c.latency : ℝ) * B := by
      linarith [(div_le_iff₀ hL).mp h1]
    unfold levelPenalty
    have h3 : 0 ≤ (c.latency : ℝ) * δ := mul_nonneg hL.le hδ
    have h4 : 0 ≤ (c.tracking : ℝ) * (δ + B - target) ^ 2 := by positivity
    nlinarith
  · rw [ite_eq_right hL] at hB
    have hT : 0 < (c.tracking : ℝ) := hpos.resolve_left hL
    rw [ite_eq_left hT] at hB
    have hdiff : Real.sqrt (excessMult κ u * C_lvl / (c.tracking : ℝ)) ≤ δ + B - target := by
      have ht : target ≤ max target 0 := le_max_left _ _
      linarith
    have hsq : excessMult κ u * C_lvl / (c.tracking : ℝ) ≤ (δ + B - target) ^ 2 := by
      have hnn : 0 ≤ excessMult κ u * C_lvl / (c.tracking : ℝ) :=
        div_nonneg (mul_nonneg hM hC) hT.le
      calc excessMult κ u * C_lvl / (c.tracking : ℝ)
          = (Real.sqrt (excessMult κ u * C_lvl / (c.tracking : ℝ))) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ (δ + B - target) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    have h2 : excessMult κ u * C_lvl ≤ (c.tracking : ℝ) * (δ + B - target) ^ 2 := by
      linarith [(div_le_iff₀ hT).mp hsq]
    have hB0 : 0 ≤ B := by
      have h1 : 0 ≤ max target 0 + Real.sqrt (excessMult κ u * C_lvl / (c.tracking : ℝ)) :=
        add_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
      linarith
    unfold levelPenalty
    have h3 : 0 ≤ (c.latency : ℝ) * (δ + B) :=
      mul_nonneg c.latency.coe_nonneg (add_nonneg hδ hB0)
    linarith

/-- Global Lipschitz bound for `x ↦ min (c.latency * x + c.tracking * (x - target)^2) K`
on `[0, ∞)` (independent of `δ`, `Rtt`, and `target`). -/
def levelLipBound (c : Weights) (K : ℝ) : ℝ :=
  (c.latency : ℝ) + 2 * Real.sqrt ((c.tracking : ℝ) * K)

theorem levelLipBound_nonneg (c : Weights) (K : ℝ) : 0 ≤ levelLipBound c K := by
  unfold levelLipBound
  positivity

private theorem abs_min_quad_sub_le (c : Weights) (target : ℝ) {K : ℝ}
    (_hK : 0 ≤ K) (x y : ℝ) :
    |min ((c.latency : ℝ) * max y 0 + (c.tracking : ℝ) * (y - target) ^ 2) K
      - min ((c.latency : ℝ) * max x 0 + (c.tracking : ℝ) * (x - target) ^ 2) K|
      ≤ levelLipBound c K * |y - x| := by
  let ψ : ℝ → ℝ := fun z => (c.latency : ℝ) * max z 0 + (c.tracking : ℝ) * (z - target) ^ 2
  have hcont : Continuous ψ := by
    dsimp only [ψ]; fun_prop
  have hboth : ∀ a b : ℝ, ψ a ≤ K → ψ b ≤ K →
      |ψ b - ψ a| ≤ levelLipBound c K * |b - a| := by
    intro a b haK hbK
    have hta : (c.tracking : ℝ) * |a - target| ≤ Real.sqrt ((c.tracking : ℝ) * K) := by
      have h1 : (c.tracking : ℝ) * (a - target) ^ 2 ≤ K := by
        have : 0 ≤ (c.latency : ℝ) * max a 0 := mul_nonneg c.latency.coe_nonneg (le_max_right a 0)
        linarith
      have hsq : ((c.tracking : ℝ) * |a - target|) ^ 2 ≤ (c.tracking : ℝ) * K := by
        calc ((c.tracking : ℝ) * |a - target|) ^ 2
            = (c.tracking : ℝ) * ((c.tracking : ℝ) * (a - target) ^ 2) := by
              rw [mul_pow, sq_abs]; ring
          _ ≤ (c.tracking : ℝ) * K := mul_le_mul_of_nonneg_left h1 c.tracking.coe_nonneg
      exact Real.le_sqrt_of_sq_le hsq
    have htb : (c.tracking : ℝ) * |b - target| ≤ Real.sqrt ((c.tracking : ℝ) * K) := by
      have h1 : (c.tracking : ℝ) * (b - target) ^ 2 ≤ K := by
        have : 0 ≤ (c.latency : ℝ) * max b 0 := mul_nonneg c.latency.coe_nonneg (le_max_right b 0)
        linarith
      have hsq : ((c.tracking : ℝ) * |b - target|) ^ 2 ≤ (c.tracking : ℝ) * K := by
        calc ((c.tracking : ℝ) * |b - target|) ^ 2
            = (c.tracking : ℝ) * ((c.tracking : ℝ) * (b - target) ^ 2) := by
              rw [mul_pow, sq_abs]; ring
          _ ≤ (c.tracking : ℝ) * K := mul_le_mul_of_nonneg_left h1 c.tracking.coe_nonneg
      exact Real.le_sqrt_of_sq_le hsq
    have hsplit : ψ b - ψ a = (c.latency : ℝ) * (max b 0 - max a 0)
        + (b - a) * ((c.tracking : ℝ) * (b - target) + (c.tracking : ℝ) * (a - target)) := by
      dsimp only [ψ]; ring
    rw [hsplit]
    have hmax : |(c.latency : ℝ) * (max b 0 - max a 0)| ≤ (c.latency : ℝ) * |b - a| := by
      rw [abs_mul, abs_of_nonneg c.latency.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs b a 0) c.latency.coe_nonneg
    have hquad : |(b - a) * ((c.tracking : ℝ) * (b - target) + (c.tracking : ℝ) * (a - target))|
        ≤ 2 * Real.sqrt ((c.tracking : ℝ) * K) * |b - a| := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |(c.tracking : ℝ) * (b - target) + (c.tracking : ℝ) * (a - target)|
          ≤ |(c.tracking : ℝ) * (b - target)| + |(c.tracking : ℝ) * (a - target)| := abs_add_le _ _
        _ = (c.tracking : ℝ) * |b - target| + (c.tracking : ℝ) * |a - target| := by
            rw [abs_mul, abs_mul, abs_of_nonneg c.tracking.coe_nonneg]
        _ ≤ 2 * Real.sqrt ((c.tracking : ℝ) * K) := by linarith
    calc _ ≤ |(c.latency : ℝ) * (max b 0 - max a 0)|
            + |(b - a) * ((c.tracking : ℝ) * (b - target) + (c.tracking : ℝ) * (a - target))| :=
          abs_add_le _ _
      _ ≤ (c.latency : ℝ) * |b - a| + 2 * Real.sqrt ((c.tracking : ℝ) * K) * |b - a| :=
          add_le_add hmax hquad
      _ = levelLipBound c K * |b - a| := by unfold levelLipBound; ring
  have hord : ∀ a b : ℝ, a ≤ b →
      |min (ψ b) K - min (ψ a) K| ≤ levelLipBound c K * (b - a) := by
    intro a b hab
    by_cases haK : ψ a ≤ K
    · by_cases hbK : ψ b ≤ K
      · rw [min_eq_left hbK, min_eq_left haK]
        have := hboth a b haK hbK
        rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at this
      · have hbgt : K < ψ b := not_le.mp hbK
        rw [min_eq_right hbgt.le, min_eq_left haK]
        obtain ⟨z, hz, hzk⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨haK, hbgt.le⟩
        have hza : |z - a| ≤ b - a := by
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
        calc |K - ψ a| = |ψ z - ψ a| := by rw [hzk]
          _ ≤ levelLipBound c K * |z - a| := hboth a z haK hzk.le
          _ ≤ levelLipBound c K * (b - a) :=
            mul_le_mul_of_nonneg_left hza (levelLipBound_nonneg c K)
    · have hagt : K < ψ a := not_le.mp haK
      by_cases hbK : ψ b ≤ K
      · rw [min_eq_left hbK, min_eq_right hagt.le]
        obtain ⟨z, hz, hzk⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hbK, hagt.le⟩
        have hbz : |b - z| ≤ b - a := by
          rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith [hz.1]
        calc |ψ b - K| = |ψ b - ψ z| := by rw [hzk]
          _ ≤ levelLipBound c K * |b - z| := hboth z b hzk.le hbK
          _ ≤ levelLipBound c K * (b - a) :=
            mul_le_mul_of_nonneg_left hbz (levelLipBound_nonneg c K)
      · rw [min_eq_right (not_le.mp hbK).le, min_eq_right hagt.le, sub_self, abs_zero]
        exact mul_nonneg (levelLipBound_nonneg c K) (sub_nonneg.mpr hab)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord x y hxy
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord y x hyx

/-- Compactly supported Lipschitz piece of `levelPenalty`: equals
`min (levelPenalty (max B 0)) C_lvl` for `B ≤ B_M`, ramps linearly to `0` on
`[B_M, B_M + 1]`, and vanishes for `B ≥ B_M + 1`. -/
def levelF (c : Weights) (target C_lvl κ u δ B : ℝ) : ℝ :=
  min (levelPenalty c target δ (max B 0)) C_lvl
    * max (min (levelCutoff c target C_lvl κ u + 1 - B) 1) 0

/-- Bounded excess piece `max (min (levelPenalty (max B 0)) (M * C_lvl) - C_lvl) 0`. -/
def levelQ (c : Weights) (target C_lvl κ u δ B : ℝ) : ℝ :=
  max (min (levelPenalty c target δ (max B 0)) (excessMult κ u * C_lvl) - C_lvl) 0

/-- Bounded antiderivative of `levelF` from `0` to `S`. -/
def levelG (c : Weights) (target C_lvl κ u δ S : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..S, levelF c target C_lvl κ u δ t

theorem levelF_nonneg (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (B : ℝ) :
    0 ≤ levelF c target C_lvl κ u δ B :=
  mul_nonneg (le_min (levelPenalty_nonneg c target hδ (le_max_right B 0)) hC) (le_max_right _ _)

theorem levelF_le_C (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (_hδ : 0 ≤ δ) (B : ℝ) :
    levelF c target C_lvl κ u δ B ≤ C_lvl := by
  unfold levelF
  have h1 : min (levelPenalty c target δ (max B 0)) C_lvl ≤ C_lvl := min_le_right _ _
  have h2 : max (min (levelCutoff c target C_lvl κ u + 1 - B) 1) 0 ≤ 1 :=
    max_le (min_le_right _ _) zero_le_one
  calc _ ≤ C_lvl * 1 :=
        mul_le_mul h1 h2 (le_max_right _ _) hC
    _ = C_lvl := mul_one _

theorem levelF_eq_of_le_cutoff (c : Weights) (target C_lvl κ u δ : ℝ) {B : ℝ}
    (hB : B ≤ levelCutoff c target C_lvl κ u) :
    levelF c target C_lvl κ u δ B = min (levelPenalty c target δ (max B 0)) C_lvl := by
  unfold levelF
  have h1 : min (levelCutoff c target C_lvl κ u + 1 - B) 1 = 1 := min_eq_right (by linarith)
  rw [h1, max_eq_left zero_le_one, mul_one]

theorem levelF_eq_zero_of_ge (c : Weights) (target C_lvl κ u δ : ℝ) {B : ℝ}
    (hB : levelCutoff c target C_lvl κ u + 1 ≤ B) :
    levelF c target C_lvl κ u δ B = 0 := by
  unfold levelF
  have h1 : min (levelCutoff c target C_lvl κ u + 1 - B) 1 ≤ 0 :=
    (min_le_left _ _).trans (by linarith)
  rw [max_eq_right h1, mul_zero]

theorem levelQ_nonneg (c : Weights) (target C_lvl κ u δ B : ℝ) :
    0 ≤ levelQ c target C_lvl κ u δ B := le_max_right _ _

theorem levelQ_le (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) (B : ℝ) :
    levelQ c target C_lvl κ u δ B ≤ (excessMult κ u - 1) * C_lvl := by
  unfold levelQ
  have hM : 1 < excessMult κ u := one_lt_excessMult κ hu1
  refine max_le ?_ (mul_nonneg (by linarith) hC)
  have h1 : min (levelPenalty c target δ (max B 0)) (excessMult κ u * C_lvl) ≤ excessMult κ u * C_lvl :=
    min_le_right _ _
  linarith

theorem levelF_add_levelQ_le (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) (hδ : 0 ≤ δ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) (B : ℝ) :
    levelF c target C_lvl κ u δ B + levelQ c target C_lvl κ u δ B
      ≤ min (levelPenalty c target δ (max B 0)) (excessMult κ u * C_lvl) := by
  have hM : 1 < excessMult κ u := one_lt_excessMult κ hu1
  set g := levelPenalty c target δ (max B 0)
  by_cases hB : B ≤ levelCutoff c target C_lvl κ u
  · rw [levelF_eq_of_le_cutoff c target C_lvl κ u δ hB]
    unfold levelQ
    change min g C_lvl + max (min g (excessMult κ u * C_lvl) - C_lvl) 0 ≤ min g (excessMult κ u * C_lvl)
    rcases le_total g C_lvl with hgC | hCg
    · have h1 : g ≤ excessMult κ u * C_lvl := hgC.trans (by nlinarith)
      rw [min_eq_left hgC, min_eq_left h1, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right hCg]
      have h1 : C_lvl ≤ min g (excessMult κ u * C_lvl) := le_min hCg (by nlinarith)
      rw [max_eq_left (by linarith)]; ring_nf; exact le_rfl
  · have hBgt : levelCutoff c target C_lvl κ u ≤ max B 0 :=
      (not_le.mp hB).le.trans (le_max_left B 0)
    have hgM : excessMult κ u * C_lvl ≤ g :=
      le_levelPenalty_of_ge_cutoff c target hC hu1 hδ hpos hBgt
    have hF : levelF c target C_lvl κ u δ B ≤ C_lvl := levelF_le_C c target hC hδ B
    have hQ : levelQ c target C_lvl κ u δ B ≤ (excessMult κ u - 1) * C_lvl :=
      levelQ_le c target hC hu1 B
    rw [min_eq_right hgM]
    linarith

/-- Key exact reconstruction: `levelF + (1 - u) * exp(-2κ) * levelQ ≥ min (levelPenalty (max B 0)) C_lvl`
everywhere with **exact coefficient 1** (zero `(1 - u)` or `exp(-2κ)` loss!). -/
theorem min_levelPenalty_le_levelF_add_scaled_levelQ (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) (hδ : 0 ≤ δ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) (B : ℝ) :
    min (levelPenalty c target δ (max B 0)) C_lvl
      ≤ levelF c target C_lvl κ u δ B
        + ((1 - u) * Real.exp (-(2 * κ))) * levelQ c target C_lvl κ u δ B := by
  by_cases hB : B ≤ levelCutoff c target C_lvl κ u
  · rw [levelF_eq_of_le_cutoff c target C_lvl κ u δ hB]
    have hQ : 0 ≤ ((1 - u) * Real.exp (-(2 * κ))) * levelQ c target C_lvl κ u δ B :=
      mul_nonneg (mul_nonneg (sub_pos.mpr hu1).le (Real.exp_pos _).le)
        (levelQ_nonneg c target C_lvl κ u δ B)
    linarith
  · have hBgt : levelCutoff c target C_lvl κ u ≤ max B 0 :=
      (not_le.mp hB).le.trans (le_max_left B 0)
    have hgM : excessMult κ u * C_lvl ≤ levelPenalty c target δ (max B 0) :=
      le_levelPenalty_of_ge_cutoff c target hC hu1 hδ hpos hBgt
    have hQeq : levelQ c target C_lvl κ u δ B = (excessMult κ u - 1) * C_lvl := by
      unfold levelQ
      rw [min_eq_right hgM]
      have hM : 1 < excessMult κ u := one_lt_excessMult κ hu1
      have : excessMult κ u * C_lvl - C_lvl = (excessMult κ u - 1) * C_lvl := by ring
      rw [this, max_eq_left (mul_nonneg (by linarith) hC)]
    have hF0 : 0 ≤ levelF c target C_lvl κ u δ B := levelF_nonneg c target hC hδ B
    have hsc : ((1 - u) * Real.exp (-(2 * κ))) * ((excessMult κ u - 1) * C_lvl) = C_lvl := by
      have hc := excessMult_cancel κ hu1
      calc ((1 - u) * Real.exp (-(2 * κ))) * ((excessMult κ u - 1) * C_lvl)
          = ((excessMult κ u - 1) * ((1 - u) * Real.exp (-(2 * κ)))) * C_lvl := by ring
        _ = C_lvl := by rw [hc, one_mul]
    rw [hQeq, hsc]
    exact (min_le_right _ _).trans (by linarith)

/-- Global Lipschitz bound for `levelQ`. -/
theorem abs_levelQ_sub_le (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) (hδ : 0 ≤ δ) (a b : ℝ) :
    |levelQ c target C_lvl κ u δ b - levelQ c target C_lvl κ u δ a|
      ≤ levelLipBound c (excessMult κ u * C_lvl) * |b - a| := by
  have hK : 0 ≤ excessMult κ u * C_lvl :=
    mul_nonneg (zero_lt_one.trans (one_lt_excessMult κ hu1)).le hC
  have h1 := abs_min_quad_sub_le c target hK (δ + max a 0) (δ + max b 0)
  rw [max_eq_left (add_nonneg hδ (le_max_right b 0)),
    max_eq_left (add_nonneg hδ (le_max_right a 0))] at h1
  have h2 : |max b 0 - max a 0| ≤ |b - a| := abs_max_sub_max_le_abs b a 0
  have h3 : |(δ + max b 0) - (δ + max a 0)| = |max b 0 - max a 0| := by ring_nf
  have h4 : |levelQ c target C_lvl κ u δ b - levelQ c target C_lvl κ u δ a|
      ≤ |min (levelPenalty c target δ (max b 0)) (excessMult κ u * C_lvl)
          - min (levelPenalty c target δ (max a 0)) (excessMult κ u * C_lvl)| := by
    unfold levelQ
    have hmax := abs_max_sub_max_le_abs
      (min (levelPenalty c target δ (max b 0)) (excessMult κ u * C_lvl) - C_lvl)
      (min (levelPenalty c target δ (max a 0)) (excessMult κ u * C_lvl) - C_lvl) 0
    have hsub : (min (levelPenalty c target δ (max b 0)) (excessMult κ u * C_lvl) - C_lvl)
          - (min (levelPenalty c target δ (max a 0)) (excessMult κ u * C_lvl) - C_lvl)
        = min (levelPenalty c target δ (max b 0)) (excessMult κ u * C_lvl)
          - min (levelPenalty c target δ (max a 0)) (excessMult κ u * C_lvl) := by ring
    rwa [hsub] at hmax
  rw [h3] at h1
  calc _ ≤ levelLipBound c (excessMult κ u * C_lvl) * |max b 0 - max a 0| := h4.trans h1
    _ ≤ levelLipBound c (excessMult κ u * C_lvl) * |b - a| :=
      mul_le_mul_of_nonneg_left h2 (levelLipBound_nonneg c _)

/-- Global Lipschitz bound for `levelF`. -/
def levelFLip (c : Weights) (C_lvl : ℝ) : ℝ :=
  levelLipBound c C_lvl + C_lvl

theorem levelFLip_nonneg (c : Weights) {C_lvl : ℝ} (hC : 0 ≤ C_lvl) :
    0 ≤ levelFLip c C_lvl :=
  add_nonneg (levelLipBound_nonneg c C_lvl) hC

theorem abs_levelF_sub_le (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (a b : ℝ) :
    |levelF c target C_lvl κ u δ b - levelF c target C_lvl κ u δ a|
      ≤ levelFLip c C_lvl * |b - a| := by
  set p := fun x => min (levelPenalty c target δ (max x 0)) C_lvl
  set r := fun x => max (min (levelCutoff c target C_lvl κ u + 1 - x) 1) 0
  have hp_bd : ∀ x, |p x| ≤ C_lvl := fun x => by
    rw [abs_of_nonneg (le_min (levelPenalty_nonneg c target hδ (le_max_right x 0)) hC)]
    exact min_le_right _ _
  have hr_bd : ∀ x, |r x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right _ _) zero_le_one
  have hp_lip : |p b - p a| ≤ levelLipBound c C_lvl * |b - a| := by
    have h1 := abs_min_quad_sub_le c target hC (δ + max a 0) (δ + max b 0)
    rw [max_eq_left (add_nonneg hδ (le_max_right b 0)),
      max_eq_left (add_nonneg hδ (le_max_right a 0))] at h1
    have h2 : |max b 0 - max a 0| ≤ |b - a| := abs_max_sub_max_le_abs b a 0
    have h3 : |(δ + max b 0) - (δ + max a 0)| = |max b 0 - max a 0| := by ring_nf
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (levelLipBound_nonneg c C_lvl))
  have hr_lip : |r b - r a| ≤ |b - a| := by
    have h1 := abs_max_sub_max_le_abs
      (min (levelCutoff c target C_lvl κ u + 1 - b) 1)
      (min (levelCutoff c target C_lvl κ u + 1 - a) 1) 0
    have h2 : |min (levelCutoff c target C_lvl κ u + 1 - b) 1
        - min (levelCutoff c target C_lvl κ u + 1 - a) 1| ≤ |b - a| := by
      rcases le_total (levelCutoff c target C_lvl κ u + 1 - b) 1 with hb1 | hb1 <;>
        rcases le_total (levelCutoff c target C_lvl κ u + 1 - a) 1 with ha1 | ha1
      · rw [min_eq_left hb1, min_eq_left ha1]
        have : (levelCutoff c target C_lvl κ u + 1 - b) - (levelCutoff c target C_lvl κ u + 1 - a)
            = -(b - a) := by ring
        rw [this, abs_neg]
      · rw [min_eq_left hb1, min_eq_right ha1, abs_le]
        have := le_abs_self (b - a); have := neg_le_abs (b - a); constructor <;> linarith
      · rw [min_eq_right hb1, min_eq_left ha1, abs_le]
        have := le_abs_self (b - a); have := neg_le_abs (b - a); constructor <;> linarith
      · rw [min_eq_right hb1, min_eq_right ha1, sub_self, abs_zero]; exact abs_nonneg _
    exact h1.trans h2
  have hsplit : p b * r b - p a * r a = (p b - p a) * r b + p a * (r b - r a) := by ring
  change |p b * r b - p a * r a| ≤ _
  rw [hsplit]
  calc |(p b - p a) * r b + p a * (r b - r a)|
      ≤ |(p b - p a) * r b| + |p a * (r b - r a)| := abs_add_le _ _
    _ = |p b - p a| * |r b| + |p a| * |r b - r a| := by rw [abs_mul, abs_mul]
    _ ≤ (levelLipBound c C_lvl * |b - a|) * 1 + C_lvl * |b - a| :=
        add_le_add (mul_le_mul hp_lip (hr_bd b) (abs_nonneg _)
            (mul_nonneg (levelLipBound_nonneg c C_lvl) (abs_nonneg _)))
          (mul_le_mul (hp_bd a) hr_lip (abs_nonneg _) hC)
    _ = levelFLip c C_lvl * |b - a| := by unfold levelFLip; ring

theorem continuous_levelF (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) :
    Continuous (levelF c target C_lvl κ u δ) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  set L := levelFLip c C_lvl + 1
  have hL : 0 < L := by linarith [levelFLip_nonneg c hC]
  refine ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 := abs_levelF_sub_le (κ := κ) (u := u) c target hC hδ x y
  calc _ ≤ levelFLip c C_lvl * |y - x| := h1
    _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Exact first-order Taylor error of the antiderivative `levelG`:
`|(G b - G a) - f a * (b - a)| ≤ levelFLip * (b - a)^2`. -/
theorem abs_levelG_sub_linear_le (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (a b : ℝ) :
    |(levelG c target C_lvl κ u δ b - levelG c target C_lvl κ u δ a)
        - levelF c target C_lvl κ u δ a * (b - a)|
      ≤ levelFLip c C_lvl * (b - a) ^ 2 := by
  have hcont := continuous_levelF (κ := κ) (u := u) c target hC hδ
  have hsub : levelG c target C_lvl κ u δ b - levelG c target C_lvl κ u δ a
      = ∫ t in a..b, levelF c target C_lvl κ u δ t := by
    unfold levelG
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
    linarith
  have hlin : levelF c target C_lvl κ u δ a * (b - a)
      = ∫ _ in a..b, levelF c target C_lvl κ u δ a := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hsub, hlin, ← intervalIntegral.integral_sub (hcont.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b)]
  have hbd : ∀ t ∈ Set.uIoc a b,
      ‖levelF c target C_lvl κ u δ t - levelF c target C_lvl κ u δ a‖
        ≤ levelFLip c C_lvl * |b - a| := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hta : |t - a| ≤ |b - a| := by
      rcases le_total a b with hab | hba
      · rw [Set.uIoc_of_le hab] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith [ht.2]
      · rw [Set.uIoc_of_ge hba] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hba)]
        linarith [ht.1]
    exact (abs_levelF_sub_le c target hC hδ a t).trans
      (mul_le_mul_of_nonneg_left hta (levelFLip_nonneg c hC))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hint
  calc _ ≤ (levelFLip c C_lvl * |b - a|) * |b - a| := hint
    _ = levelFLip c C_lvl * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- One-sided drop bound: `levelG a - levelG b ≤ C_lvl * max (a - b) 0`. -/
theorem levelG_sub_le (c : Weights) (target : ℝ) {C_lvl κ u δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (a b : ℝ) :
    levelG c target C_lvl κ u δ a - levelG c target C_lvl κ u δ b
      ≤ C_lvl * max (a - b) 0 := by
  have hcont := continuous_levelF (κ := κ) (u := u) c target hC hδ
  have hsub : levelG c target C_lvl κ u δ a - levelG c target C_lvl κ u δ b
      = ∫ t in b..a, levelF c target C_lvl κ u δ t := by
    unfold levelG
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 b) (hcont.intervalIntegrable (μ := volume) b a)
    linarith
  rw [hsub]
  rcases le_total a b with hab | hba
  · have hnn : 0 ≤ ∫ t in a..b, levelF c target C_lvl κ u δ t :=
      intervalIntegral.integral_nonneg hab fun t _ => levelF_nonneg c target hC hδ t
    rw [intervalIntegral.integral_symm a b, max_eq_right (sub_nonpos.mpr hab), mul_zero]
    linarith
  · have hle : ∫ t in b..a, levelF c target C_lvl κ u δ t ≤ ∫ _ in b..a, C_lvl :=
      intervalIntegral.integral_mono_on hba (hcont.intervalIntegrable b a)
        (continuous_const.intervalIntegrable b a) fun t _ => levelF_le_C c target hC hδ t
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
    rwa [max_eq_left (sub_nonneg.mpr hba)]

/-- Global range bound on `levelG`: for any `a ≥ -Δ₀` (`Δ₀ ≥ 0`) and any `b`,
`levelG b - levelG a ≤ C_lvl * (levelCutoff + 1 + Δ₀)`. -/
theorem levelG_sub_le_global (c : Weights) (target : ℝ) {C_lvl κ u δ Δ₀ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ₀) {a : ℝ} (ha : -Δ₀ ≤ a) (b : ℝ) :
    levelG c target C_lvl κ u δ b - levelG c target C_lvl κ u δ a
      ≤ C_lvl * (levelCutoff c target C_lvl κ u + 1 + Δ₀) := by
  have hcont := continuous_levelF (κ := κ) (u := u) c target hC hδ
  set B1 := levelCutoff c target C_lvl κ u + 1
  have hB1 : 0 ≤ B1 := by linarith [levelCutoff_nonneg c target C_lvl κ u]
  have hGb : levelG c target C_lvl κ u δ b ≤ C_lvl * B1 := by
    unfold levelG
    rcases le_total b 0 with hb0 | h0b
    · have hnn : 0 ≤ ∫ t in b..0, levelF c target C_lvl κ u δ t :=
        intervalIntegral.integral_nonneg hb0 fun t _ => levelF_nonneg c target hC hδ t
      rw [intervalIntegral.integral_symm b 0]
      exact (by linarith : -(∫ t in b..0, levelF c target C_lvl κ u δ t) ≤ 0).trans
        (mul_nonneg hC hB1)
    · rcases le_total b B1 with hbB | hBb
      · have hle : ∫ t in 0..b, levelF c target C_lvl κ u δ t ≤ ∫ _ in 0..b, C_lvl :=
          intervalIntegral.integral_mono_on h0b (hcont.intervalIntegrable 0 b)
            (continuous_const.intervalIntegrable 0 b) fun t _ => levelF_le_C c target hC hδ t
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left hbB hC)
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) 0 B1) (hcont.intervalIntegrable (μ := volume) B1 b)
        have hzero : ∫ t in B1..b, levelF c target C_lvl κ u δ t = 0 := by
          have hcon : ∫ t in B1..b, levelF c target C_lvl κ u δ t = ∫ _ in B1..b, (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hBb] at ht
              exact levelF_eq_zero_of_ge c target C_lvl κ u δ ht.1
          rw [hcon, intervalIntegral.integral_zero]
        have hle : ∫ t in 0..B1, levelF c target C_lvl κ u δ t ≤ ∫ _ in 0..B1, C_lvl :=
          intervalIntegral.integral_mono_on hB1 (hcont.intervalIntegrable 0 B1)
            (continuous_const.intervalIntegrable 0 B1) fun t _ => levelF_le_C c target hC hδ t
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hle
        linarith
  have hGa : -(C_lvl * Δ₀) ≤ levelG c target C_lvl κ u δ a := by
    unfold levelG
    rcases le_total 0 a with h0a | ha0
    · have hnn : 0 ≤ ∫ t in 0..a, levelF c target C_lvl κ u δ t :=
        intervalIntegral.integral_nonneg h0a fun t _ => levelF_nonneg c target hC hδ t
      linarith [mul_nonneg hC hΔ]
    · rw [intervalIntegral.integral_symm a 0]
      have hle : ∫ t in a..0, levelF c target C_lvl κ u δ t ≤ ∫ _ in a..0, C_lvl :=
        intervalIntegral.integral_mono_on ha0 (hcont.intervalIntegrable a 0)
          (continuous_const.intervalIntegrable a 0) fun t _ => levelF_le_C c target hC hδ t
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_comm] at hle
      have h1 : C_lvl * (-a) ≤ C_lvl * Δ₀ := mul_le_mul_of_nonneg_left (by linarith) hC
      linarith
  linarith

/-! ## 3. Exact sample-to-frame bridge on `[0, K)` -/

/-- Step `k` is a `GoodStep` when `k ≥ 1` and both `k - 1` and `k` break new ground. -/
def GoodStep (plays : ℕ → Option ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ NewGround plays (k - 1) ∧ NewGround plays k

/-- Exact induction bounding the sum of trailing `none`-run lengths right before
played samples by `missedBefore`. -/
theorem sum_trailing_at_some_le (plays : ℕ → Option ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, if (plays k).isSome then trailing plays k else 0)
      + trailing plays K ≤ missedBefore plays K := by
  induction K with
  | zero => simp [trailing, missedBefore]
  | succ K ih =>
    rw [Finset.sum_range_succ, missedBefore_succ]
    cases hK : plays K with
    | none =>
      have htr : trailing plays (K + 1) = trailing plays K + 1 := by simp [trailing, hK]
      have hm : missedAt plays K = 1 := by unfold missedAt; rw [hK]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, htr, hm]
      omega
    | some x =>
      have htr : trailing plays (K + 1) = 0 := by simp [trailing, hK]
      simp only [Option.isSome_some, ↓reduceIte, htr, add_zero]
      omega

open Classical in
/-- Cardinality of steps `k < K` that are not `GoodStep` is bounded linearly by
`missedBefore plays (K + 1)`. -/
theorem card_not_goodStep_le {plays : ℕ → Option ℝ} {s : ℝ} (hs : 0 < s)
    (hpos : ∀ k x, plays k = some x → 0 ≤ x)
    (hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 → x + s ≤ y)
    (K : ℕ) :
    (((Finset.range K).filter fun k => ¬ GoodStep plays k).card : ℝ)
      ≤ 1 + 2 * (2 + 1 / s) * (missedBefore plays (K + 1) : ℝ) := by
  set badNG := (Finset.range K).filter fun k => ¬ NewGround plays k
  have hsub : ((Finset.range K).filter fun k => ¬ GoodStep plays k)
      ⊆ {0} ∪ badNG ∪ badNG.image (· + 1) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    by_cases hk0 : k = 0
    · exact Or.inl (Or.inl hk0)
    · by_cases hng : NewGround plays k
      · right
        have hklt : k < K := Finset.mem_range.mp hk.1
        have hprev : ¬ NewGround plays (k - 1) := fun hp => hk.2 ⟨Nat.pos_of_ne_zero hk0, hp, hng⟩
        refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev⟩, by omega⟩
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hk.1, hng⟩))
  have hcard_le : ((Finset.range K).filter fun k => ¬ GoodStep plays k).card
      ≤ 1 + 2 * badNG.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ({0} ∪ badNG) (badNG.image (· + 1))
    have h3 := Finset.card_union_le {0} badNG
    have h4 := Finset.card_image_le (f := (· + 1)) (s := badNG)
    simp only [Finset.card_singleton] at h3
    omega
  -- Relate `badNG.card` to `K - newGroundCount plays 0 K`.
  have hng_card : ∀ n : ℕ, ((Finset.range n).filter fun k => NewGround plays k).card
      = newGroundCount plays 0 n := by
    intro n
    induction n with
    | zero => simp [newGroundCount]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hng : NewGround plays n
      · rw [ite_eq_left hng, Finset.card_insert_of_notMem (by simp), ih,
          newGroundCount_succ_of ⟨Nat.zero_le n, hng⟩]
      · rw [ite_eq_right hng, ih, newGroundCount_succ_of_not fun h => hng h.2]
  have hbad_eq : badNG.card + newGroundCount plays 0 K = K := by
    rw [← hng_card K]
    dsimp only [badNG]
    have := Finset.sum_filter_add_sum_filter_not (Finset.range K)
      (fun k => NewGround plays k) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at this
    omega
  have hadd := newGroundCount_add_replay (plays := plays) (a := 0) K (Nat.zero_le K)
  have hcont0 : continuousBefore plays 0 = 0 := rfl
  have hrep0 : replayBefore plays 0 = 0 := rfl
  rw [hcont0, hrep0, add_zero, add_zero] at hadd
  have hnc : (K : ℝ) ≤ (continuousBefore plays K : ℝ) + (missedBefore plays K : ℝ)
      + (missedBefore plays (K + 1) : ℝ) := by
    exact_mod_cast le_continuousBefore_add plays K
  have hmono : (missedBefore plays K : ℝ) ≤ (missedBefore plays (K + 1) : ℝ) := by
    exact_mod_cast missedBefore_mono plays (Nat.le_succ K)
  have hrep := replay_le_missed hpos hslow K
  have hdebt := getD_lastPlayed_le_maxPlayed plays (K + 1)
  have hreplay : (replayBefore plays K : ℝ) ≤ 1 / s * (missedBefore plays (K + 1) : ℝ) := by
    have h1 : s * (replayBefore plays K : ℝ) ≤ (missedBefore plays (K + 1) : ℝ) := by linarith
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]
    linarith
  have hbadR : (badNG.card : ℝ) ≤ (2 + 1 / s) * (missedBefore plays (K + 1) : ℝ) := by
    have he1 : (badNG.card : ℝ) + (newGroundCount plays 0 K : ℝ) = (K : ℝ) := by exact_mod_cast hbad_eq
    have he2 : (newGroundCount plays 0 K : ℝ) + (replayBefore plays K : ℝ)
        = (continuousBefore plays K : ℝ) := by exact_mod_cast hadd
    linarith
  have hcardR : (((Finset.range K).filter fun k => ¬ GoodStep plays k).card : ℝ)
      ≤ 1 + 2 * (badNG.card : ℝ) := by exact_mod_cast hcard_le
  linarith

/-- Telescoping sum over `Finset.Ioc a b` of `g (n + 1) - g n`. -/
private theorem sum_Ioc_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (g (n + 1) - g n) = g (b + 1) - g (a + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hmem : b + 1 ∉ Finset.Ioc a b := by simp
    have hIoc : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert hmem, ih]; ring

/-- Explicit coefficient on `missedBefore` in the sample-to-frame level bridge. -/
def bridgeMissCoeff (κ u : ℝ) : ℝ :=
  Real.exp κ * (2 + 8 * (2 + 1 / (1 - u)))
    + (Real.exp (-κ) * (excessMult κ u - 1)) * (2 * (2 + 1 / (1 - u)))

theorem bridgeMissCoeff_nonneg (κ : ℝ) {u : ℝ} (hu1 : u < 1) :
    0 ≤ bridgeMissCoeff κ u := by
  unfold bridgeMissCoeff
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hM : 1 < excessMult κ u := one_lt_excessMult κ hu1
  positivity

/-- Explicit `O(1 / m.rate)` per-second discretization error in the
sample-to-frame level bridge. -/
def bridgeRateErr (m : Told H R) (c : Weights) (C_lvl u : ℝ) : ℝ :=
  let κ := m.clockTolerance
  let Lq := levelLipBound c (excessMult κ u * C_lvl)
  let Lf := levelFLip c C_lvl
  (Real.exp κ / m.rate)
    * (6 * Lq * Real.exp (2 * κ) + 4 * Lf * Real.exp (2 * κ) + 3 * Lq)

theorem bridgeRateErr_nonneg (m : Told H R) (c : Weights) {C_lvl u : ℝ}
    (hC : 0 ≤ C_lvl) : 0 ≤ bridgeRateErr m c C_lvl u := by
  unfold bridgeRateErr
  have h1 : 0 ≤ levelLipBound c (excessMult m.clockTolerance u * C_lvl) := levelLipBound_nonneg c _
  have h2 : 0 ≤ levelFLip c C_lvl := levelFLip_nonneg c hC
  have h3 : 0 ≤ Real.exp m.clockTolerance / m.rate := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  positivity

/-- Explicit `T`-independent boundary constant in the sample-to-frame level bridge. -/
def bridgeConst (m : Told H R) (c : Weights) (C_lvl u : ℝ) : ℝ :=
  C_lvl * (2 * (levelCutoff c m.targetLatency C_lvl m.clockTolerance u + 1
      + Real.exp m.clockTolerance / m.rate)
    + (4 * Real.exp m.clockTolerance
      + 2 * Real.exp (-m.clockTolerance) * (excessMult m.clockTolerance u - 1)) / m.rate)

theorem bridgeConst_nonneg (m : Told H R) (c : Weights) {C_lvl u : ℝ}
    (hC : 0 ≤ C_lvl) (hu1 : u < 1) : 0 ≤ bridgeConst m c C_lvl u := by
  unfold bridgeConst
  have hM : 1 < excessMult m.clockTolerance u := one_lt_excessMult m.clockTolerance hu1
  have hcut : 0 ≤ levelCutoff c m.targetLatency C_lvl m.clockTolerance u :=
    levelCutoff_nonneg c m.targetLatency C_lvl m.clockTolerance u
  have h1 : 0 ≤ Real.exp m.clockTolerance / m.rate := div_nonneg (Real.exp_pos _).le m.rate_pos.le
  have h2 : 0 ≤ (4 * Real.exp m.clockTolerance
      + 2 * Real.exp (-m.clockTolerance) * (excessMult m.clockTolerance u - 1)) / m.rate :=
    div_nonneg (by positivity) m.rate_pos.le
  positivity

/-- Per-good-step frame-cost lower bound: on any `GoodStep plays k`, the accrued
latency + tracking cost over newly covered frames `Ioc ⌊x⌋₊ ⌊y⌋₊` pays for
`Δc * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0`. -/
private theorem good_step_frame_lower [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u C_lvl : ℝ}
    (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {r : Fin R} (hr : m.host r ≠ m.sender)
    (c : Weights) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) {k : ℕ}
    (hgk : GoodStep (σ.plays (drawWorld m f hex d hd) lookahead r) k) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead r
    let κ := m.clockTolerance
    let δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
    let Δ₀ := Real.exp κ / m.rate
    let M := excessMult κ u
    let Lq := levelLipBound c (M * C_lvl)
    let fP := levelF c m.targetLatency C_lvl κ u δ
    let qP := levelQ c m.targetLatency C_lvl κ u δ
    let lastPos : ℕ → ℝ := fun k => (lastPlayed plays (k + 1)).getD 0
    let S : ℕ → ℝ := fun k => max (d.outAt f r k - d.captureAt f (⌊lastPos k⌋₊ + 1) - δ) (-Δ₀)
    ∃ x y : ℝ, plays k = some x ∧ plays (k + 1) = some y
      ∧ maxPlayed plays (k + 1) = x ∧ maxPlayed plays (k + 2) = y
      ∧ 1 - u ≤ y - x ∧ y - x < 2
      ∧ ENNReal.ofReal ((d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1))
          * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0)
        ≤ ∑ n ∈ Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊,
            ((c.latency : ℝ≥0∞) * w.latencyAt (σ.plays w lookahead) r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
              + (c.tracking : ℝ≥0∞) * w.trackingAt (σ.plays w lookahead) r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead r
  set κ := m.clockTolerance
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp κ / m.rate
  set p₀ := Real.exp (-κ) / m.rate
  set M := excessMult κ u
  set Lq := levelLipBound c (M * C_lvl)
  set fP := levelF c m.targetLatency C_lvl κ u δ
  set qP := levelQ c m.targetLatency C_lvl κ u δ
  let lastPos : ℕ → ℝ := fun k => (lastPlayed plays (k + 1)).getD 0
  let S : ℕ → ℝ := fun k => max (d.outAt f r k - d.captureAt f (⌊lastPos k⌋₊ + 1) - δ) (-Δ₀)
  let Δt : ℕ → ℝ := fun k => d.outAt f r (k + 1) - d.outAt f r k
  have hδ : 0 ≤ δ := mul_nonneg (hd.split_mem m.sender (m.host r)).1.le (f.roundTrip_pos _ _).le
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos (-κ)) m.rate_pos
  have hM1 : 1 < M := one_lt_excessMult κ hu1
  have hLq : 0 ≤ Lq := levelLipBound_nonneg c _
  have hΔt_bounds : ∀ k, p₀ ≤ Δt k ∧ Δt k ≤ Δ₀ := fun k => hd.outAt_succ_sub_bounds r k
  have hcap_bounds : ∀ n, p₀ ≤ d.captureAt f (n + 1) - d.captureAt f n
      ∧ d.captureAt f (n + 1) - d.captureAt f n ≤ Δ₀ := fun n => hd.captureAt_succ_sub_bounds n
  have hnn : ∀ j x, plays j = some x → 0 ≤ x := fun _ _ h =>
    plays_nonneg_streaming hex hd σ lookahead hframes hr h
  obtain ⟨hk1, hprev, hng⟩ := hgk
  have ⟨x, y, hx, hy, hxy, hyx2, _⟩ := hng
  have hmp1 : maxPlayed plays (k + 1) = x := by
    have heq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have h1 := hprev.maxPlayed_eq (by rwa [heq])
    rwa [heq] at h1
  have hmp2 : maxPlayed plays (k + 2) = y := hng.maxPlayed_eq hy
  have hadv : 1 - u ≤ y - x := by
    have hws := hstep r k x y hx hy hxy hyx2
    linarith [abs_le.mp hws]
  have hx0 : 0 ≤ x := hnn k x hx
  have hy0 : 0 ≤ y := hnn (k + 1) y hy
  have hfl_le : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy.le
  have hS_near_B : |bufAtM m f d r k x - max (S k) 0| ≤ Δ₀ := by
    have hBeq := bufAtM_eq_sub hex hd σ lookahead hframes hr hx
    have hlt := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hx
    have hcs := (hcap_bounds ⌊x⌋₊).2
    have hlp : lastPos k = x := by simp [lastPos, lastPlayed_succ_some hx]
    have hSeq : S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ := by
      dsimp only [S]; rw [hlp]; exact max_eq_left (by linarith)
    have ha : |bufAtM m f d r k x - S k| ≤ Δ₀ := by
      rw [show bufAtM m f d r k x - S k = d.captureAt f (⌊x⌋₊ + 1) - d.captureAt f ⌊x⌋₊ by linarith,
        abs_of_nonneg (by linarith [(hcap_bounds ⌊x⌋₊).1, hp₀])]
      exact hcs
    have hb := abs_max_sub_max_le_abs (bufAtM m f d r k x) (S k) 0
    rw [max_eq_left (bufAtM_nonneg m f d r k x)] at hb
    exact hb.trans ha
  refine ⟨x, y, hx, hy, hmp1, hmp2, hadv, by linarith, ?_⟩
  rw [hmp1, hmp2]
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      ENNReal.ofReal ((d.captureAt f (n + 1) - d.captureAt f n)
          * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0)
        ≤ (c.latency : ℝ≥0∞) * w.latencyAt (σ.plays w lookahead) r n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          + (c.tracking : ℝ≥0∞) * w.trackingAt (σ.plays w lookahead) r n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hlo : maxPlayed plays (k + 1) < (n : ℝ) := by
      rw [hmp1]; exact (Nat.floor_lt hx0).mp hn.1
    have hhi : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hn.2
    have hlat := w.latency_of_newGround (σ.plays w lookahead) hng hx hy hlo hhi
    set l := (w.speaker r).out k
      + ((n : ℝ) - x) / (y - x) * ((w.speaker r).out (k + 1) - (w.speaker r).out k)
      - w.source.capture n
    have hfrac0 : 0 ≤ ((n : ℝ) - x) / (y - x) := div_nonneg (by linarith [hmp1]) (by linarith)
    have hfrac1 : ((n : ℝ) - x) / (y - x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hout_k : (w.speaker r).out k = d.outAt f r k := rfl
    have hout_k1 : (w.speaker r).out (k + 1) = d.outAt f r (k + 1) := rfl
    have hcap_n : w.source.capture n = d.captureAt f n := rfl
    have hΔt_nn : 0 ≤ Δt k := hp₀.le.trans (hΔt_bounds k).1
    have hn_le2 : n ≤ ⌊x⌋₊ + 2 := by
      have : (n : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by
        have := Nat.lt_floor_add_one x; linarith
      have : n < ⌊x⌋₊ + 3 := by exact_mod_cast this
      omega
    have hcap_diff : 0 ≤ d.captureAt f n - d.captureAt f ⌊x⌋₊
        ∧ d.captureAt f n - d.captureAt f ⌊x⌋₊ ≤ 2 * Δ₀ := by
      have h1 : d.captureAt f ⌊x⌋₊ ≤ d.captureAt f n :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hn.1.le) m.rate_pos.le)
      have h2 : d.captureAt f n ≤ d.captureAt f (⌊x⌋₊ + 2) :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hn_le2) m.rate_pos.le)
      have h3 := (hcap_bounds ⌊x⌋₊).2
      have h4 := (hcap_bounds (⌊x⌋₊ + 1)).2
      exact ⟨by linarith, by linarith⟩
    have hl_near_B : |l - (δ + bufAtM m f d r k x)| ≤ 2 * Δ₀ := by
      have hBeq := bufAtM_eq_sub hex hd σ lookahead hframes hr hx
      have hsub : l - (δ + bufAtM m f d r k x)
          = ((n : ℝ) - x) / (y - x) * Δt k - (d.captureAt f n - d.captureAt f ⌊x⌋₊) := by
        dsimp only [l, Δt]; rw [hout_k, hout_k1, hcap_n, hBeq]; ring
      rw [hsub, abs_le]
      have hprod1 : 0 ≤ ((n : ℝ) - x) / (y - x) * Δt k := mul_nonneg hfrac0 hΔt_nn
      have hprod2 : ((n : ℝ) - x) / (y - x) * Δt k ≤ Δ₀ := by
        calc _ ≤ 1 * Δt k := mul_le_mul_of_nonneg_right hfrac1 hΔt_nn
          _ = Δt k := one_mul _
          _ ≤ Δ₀ := (hΔt_bounds k).2
      exact ⟨by linarith [hcap_diff.2], by linarith [hcap_diff.1]⟩
    have hl_near_S : |l - (δ + max (S k) 0)| ≤ 3 * Δ₀ := by
      calc |l - (δ + max (S k) 0)|
          = |(l - (δ + bufAtM m f d r k x)) + (bufAtM m f d r k x - max (S k) 0)| := by ring_nf
        _ ≤ |l - (δ + bufAtM m f d r k x)| + |bufAtM m f d r k x - max (S k) 0| := abs_add_le _ _
        _ ≤ 2 * Δ₀ + Δ₀ := add_le_add hl_near_B hS_near_B
        _ = 3 * Δ₀ := by ring
    have hlip_l : min (levelPenalty c m.targetLatency δ (max (S k) 0)) (M * C_lvl)
          - Lq * (3 * Δ₀)
        ≤ (c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - m.targetLatency) ^ 2 := by
      unfold levelPenalty
      have h1 := abs_min_quad_sub_le c m.targetLatency
        (K := M * C_lvl) (mul_nonneg (zero_lt_one.trans hM1).le hC)
        (δ + max (S k) 0) l
      rw [max_eq_left (add_nonneg hδ (le_max_right (S k) 0))] at h1
      have h2 : min ((c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - m.targetLatency) ^ 2)
            (M * C_lvl)
          ≤ (c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - m.targetLatency) ^ 2 :=
        min_le_left _ _
      linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left hl_near_S hLq]
    have hfc_eq : (c.latency : ℝ≥0∞) * w.latencyAt (σ.plays w lookahead) r n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          + (c.tracking : ℝ≥0∞) * w.trackingAt (σ.plays w lookahead) r n
            * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
        = ENNReal.ofReal ((d.captureAt f (n + 1) - d.captureAt f n)
            * ((c.latency : ℝ) * max l 0 + (c.tracking : ℝ) * (l - m.targetLatency) ^ 2)) := by
      unfold World.latencyAt World.trackingAt
      rw [hlat]
      change (c.latency : ℝ≥0∞) * ENNReal.ofReal l
          * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
        + (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((l - m.targetLatency) ^ 2)
          * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) = _
      have hcap_nn : 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := hp₀.le.trans (hcap_bounds n).1
      have hof_max : ENNReal.ofReal l = ENNReal.ofReal (max l 0) := by
        rcases le_total l 0 with h | h
        · rw [ENNReal.ofReal_of_nonpos h, max_eq_right h, ENNReal.ofReal_zero]
        · rw [max_eq_left h]
      rw [hof_max, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul c.latency.coe_nonneg, ← ENNReal.ofReal_mul c.tracking.coe_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg c.latency.coe_nonneg (le_max_right l 0)),
        ← ENNReal.ofReal_mul (mul_nonneg c.tracking.coe_nonneg (sq_nonneg _)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [hfc_eq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hp₀.le.trans (hcap_bounds n).1))
    refine max_le ?_ (by positivity)
    have hfq := levelF_add_levelQ_le (κ := κ) c m.targetLatency hC hu1 hδ hpos (S k)
    linarith
  calc ENNReal.ofReal ((d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1))
          * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0)
      = ENNReal.ofReal ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (d.captureAt f (n + 1) - d.captureAt f n))
          * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0) := by
        rw [sum_Ioc_sub_succ (d.captureAt f) hfl_le]
    _ = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
          ENNReal.ofReal ((d.captureAt f (n + 1) - d.captureAt f n)
            * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun n _ =>
          mul_nonneg (hp₀.le.trans (hcap_bounds n).1) (le_max_right _ _)]
    _ ≤ _ := Finset.sum_le_sum hterm

/-- **Master sample-to-frame level bridge:** for any regular draw `d`, any
compared causal playback `plays` on remote speaker `r` satisfying `WithinStep u`,
any `C_lvl ≥ 0` (when `c.latency > 0 ∨ c.tracking > 0`), and any `K : ℕ`, `T : Time`
with `d.outAt f r K ≤ T`, the sample-weighted capped level cost at `bufAtM` over
`k < K` is bounded above by the frame-weighted latency + tracking cost accrued
before `T`, plus `bridgeMissCoeff * C_lvl / m.rate * missedBefore(K+1)`, plus
`bridgeRateErr * (T - out(0))` and a `T`-independent constant. -/
theorem sum_buf_level_le_accrued [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {u C_lvl : ℝ}
    (_hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {r : Fin R} (hr : m.host r ≠ m.sender)
    (c : Weights) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {K : ℕ} {T : Time} (hKT : d.outAt f r K ≤ T) :
    ∑ k ∈ Finset.range K,
        (if (σ.plays (drawWorld m f hex d hd) lookahead r k).isSome then
          ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
            * min (levelPenalty c m.targetLatency
                (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                (bufAtM m f d r k ((σ.plays (drawWorld m f hex d hd) lookahead r k).getD 0)))
              C_lvl)
        else 0)
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if (drawWorld m f hex d hd).source.capture n < T then
            (drawWorld m f hex d hd).latencyAt (σ.plays (drawWorld m f hex d hd) lookahead) r n
              * ENNReal.ofReal ((drawWorld m f hex d hd).source.capture (n + 1)
                - (drawWorld m f hex d hd).source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if (drawWorld m f hex d hd).source.capture n < T then
            (drawWorld m f hex d hd).trackingAt (σ.plays (drawWorld m f hex d hd) lookahead) r n
              * ENNReal.ofReal ((drawWorld m f hex d hd).source.capture (n + 1)
                - (drawWorld m f hex d hd).source.capture n) else 0)
        + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
            * (missedBefore (σ.plays (drawWorld m f hex d hd) lookahead r) (K + 1) : ℝ))
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by
  classical
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead r
  set κ := m.clockTolerance
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp κ / m.rate
  set p₀ := Real.exp (-κ) / m.rate
  set M := excessMult κ u
  set Lf := levelFLip c C_lvl
  set Lq := levelLipBound c (M * C_lvl)
  set fP := levelF c m.targetLatency C_lvl κ u δ
  set qP := levelQ c m.targetLatency C_lvl κ u δ
  set gP := levelG c m.targetLatency C_lvl κ u δ
  have hδ : 0 ≤ δ := mul_nonneg (hd.split_mem m.sender (m.host r)).1.le (f.roundTrip_pos _ _).le
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos κ) m.rate_pos
  have hp₀ : 0 < p₀ := div_pos (Real.exp_pos (-κ)) m.rate_pos
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hM1 : 1 < M := one_lt_excessMult κ hu1
  have hLf : 0 ≤ Lf := levelFLip_nonneg c hC
  have hLq : 0 ≤ Lq := levelLipBound_nonneg c _
  have hnn : ∀ k x, plays k = some x → 0 ≤ x := fun k x h =>
    plays_nonneg_streaming hex hd σ lookahead hframes hr h
  have hslow : ∀ k x y, plays k = some x → plays (k + 1) = some y → x < y → y < x + 2 →
      x + (1 - u) ≤ y := fun k x y hx hy h1 h2 => by
    have hws := hstep r k x y hx hy h1 h2
    linarith [abs_le.mp hws]
  -- Define `lastPos k`, `S k`, `Δt k`, `rFrac k`.
  let lastPos : ℕ → ℝ := fun k => (lastPlayed plays (k + 1)).getD 0
  let S : ℕ → ℝ := fun k => max (d.outAt f r k - d.captureAt f (⌊lastPos k⌋₊ + 1) - δ) (-Δ₀)
  let Δt : ℕ → ℝ := fun k => d.outAt f r (k + 1) - d.outAt f r k
  let rFrac : ℕ → ℝ := fun k => maxPlayed plays (k + 1) - (⌊maxPlayed plays (k + 1)⌋₊ : ℝ)
  have hS_ge : ∀ k, -Δ₀ ≤ S k := fun k => le_max_right _ _
  have hΔt_bounds : ∀ k, p₀ ≤ Δt k ∧ Δt k ≤ Δ₀ := fun k => hd.outAt_succ_sub_bounds r k
  have hcap_bounds : ∀ n, p₀ ≤ d.captureAt f (n + 1) - d.captureAt f n
      ∧ d.captureAt f (n + 1) - d.captureAt f n ≤ Δ₀ := fun n => hd.captureAt_succ_sub_bounds n
  have hrFrac_bounds : ∀ k, 0 ≤ rFrac k ∧ rFrac k ≤ 1 := fun k => by
    refine ⟨sub_nonneg.mpr (Nat.floor_le (maxPlayed_nonneg plays (k + 1))), ?_⟩
    have := Nat.lt_floor_add_one (maxPlayed plays (k + 1))
    linarith
  have hS_of_some : ∀ k x, lastPlayed plays (k + 1) = some x →
      S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ := by
    intro k x hl
    obtain ⟨htr, hpx⟩ := lastPlayed_some hl
    have hj_le : k + 1 - 1 - trailing plays (k + 1) ≤ k := by omega
    have hout_le : d.outAt f r (k + 1 - 1 - trailing plays (k + 1)) ≤ d.outAt f r k :=
      (hd.deviceTime_strict (some (m.device r)) _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hj_le) m.rate_pos.le)
    have hlt := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hpx
    have hcs := (hcap_bounds ⌊x⌋₊).2
    have hlp : lastPos k = x := by simp [lastPos, hl]
    dsimp only [S]
    rw [hlp]
    exact max_eq_left (by linarith)
  have hS_of_plays : ∀ k x, plays k = some x →
      S k = bufAtM m f d r k x - (d.captureAt f (⌊x⌋₊ + 1) - d.captureAt f ⌊x⌋₊)
        ∧ |bufAtM m f d r k x - S k| ≤ Δ₀ := by
    intro k x hx
    have hl : lastPlayed plays (k + 1) = some x := lastPlayed_succ_some hx
    have hSeq := hS_of_some k x hl
    have hBeq := bufAtM_eq_sub hex hd σ lookahead hframes hr hx
    have hcs := hcap_bounds ⌊x⌋₊
    refine ⟨by linarith, ?_⟩
    rw [show bufAtM m f d r k x - S k = d.captureAt f (⌊x⌋₊ + 1) - d.captureAt f ⌊x⌋₊ by linarith,
      abs_of_nonneg (by linarith [hp₀])]
    exact hcs.2
  -- Define `I k := Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊` for `GoodStep k`.
  -- Show on each `GoodStep k`, the accrued frame cost over `I k` pays for
  -- `Δc⁺ k * (fP (S k) + qP (S k)) - Δc⁺ k * Lq * (3 * Δ₀)`.
  let frameCost : ℕ → ℝ≥0∞ := fun n =>
    (c.latency : ℝ≥0∞) * w.latencyAt (σ.plays w lookahead) r n
      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
    + (c.tracking : ℝ≥0∞) * w.trackingAt (σ.plays w lookahead) r n
      * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
  -- First show `∑ n ∈ newFrames plays 0 K, frameCost n ≤ (c.latency) * tsum + (c.tracking) * tsum`.
  have hnew_le_tsum : ∑ n ∈ newFrames plays 0 K, frameCost n
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt (σ.plays w lookahead) r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt (σ.plays w lookahead) r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
    have hcap_lt_T : ∀ n ∈ newFrames plays 0 K, w.source.capture n < T := by
      intro n hn
      obtain ⟨k, _, hkK, hng, _, hhi⟩ := exists_of_mem_newFrames 0 K n hn
      have ⟨_, y, _, hy, _, _, _⟩ := hng
      rw [hng.maxPlayed_eq hy] at hhi
      have hy0 : 0 ≤ y := hnn (k + 1) y hy
      have hn_le : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hhi
      have h1 : d.captureAt f n ≤ d.captureAt f ⌊y⌋₊ :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hn_le) m.rate_pos.le)
      have h2 := captureAt_add_split_lt_outAt hex hd σ lookahead hframes hr hy
      have h3 : d.outAt f r (k + 1) ≤ d.outAt f r K :=
        (hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast hkK) m.rate_pos.le)
      change d.captureAt f n < T
      linarith
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      calc ∑ n ∈ newFrames plays 0 K,
              w.latencyAt (σ.plays w lookahead) r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          = ∑ n ∈ newFrames plays 0 K,
              (if w.source.capture n < T then
                w.latencyAt (σ.plays w lookahead) r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            Finset.sum_congr rfl fun n hn => (ite_eq_left (hcap_lt_T n hn)).symm
        _ ≤ _ := sum_le_tsum _
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      calc ∑ n ∈ newFrames plays 0 K,
              w.trackingAt (σ.plays w lookahead) r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n)
          = ∑ n ∈ newFrames plays 0 K,
              (if w.source.capture n < T then
                w.trackingAt (σ.plays w lookahead) r n
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) :=
            Finset.sum_congr rfl fun n hn => (ite_eq_left (hcap_lt_T n hn)).symm
        _ ≤ _ := sum_le_tsum _
  -- Decompose `newFrames plays 0 K` step-by-step across `k ∈ range K` where `GoodStep plays k`.
  have hsum_good_frames : ∀ N : ℕ,
      ∑ k ∈ (Finset.range N).filter (fun k => GoodStep plays k),
          ∑ n ∈ Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊, frameCost n
        ≤ ∑ n ∈ newFrames plays 0 N, frameCost n := by
    intro N
    induction N with
    | zero => simp [newFrames]
    | succ N ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hg : GoodStep plays N
      · rw [ite_eq_left hg, Finset.sum_insert (by simp),
          newFrames_succ_of ⟨Nat.zero_le N, hg.2.2⟩]
        have hdisj : Disjoint (newFrames plays 0 N)
            (Finset.Ioc ⌊maxPlayed plays (N + 1)⌋₊ ⌊maxPlayed plays (N + 1 + 1)⌋₊) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          have hle := le_floor_of_mem_newFrames 0 N n h1
          rw [Finset.mem_Ioc] at h2
          omega
        rw [Finset.sum_union hdisj, add_comm]
        exact add_le_add ih le_rfl
      · rw [ite_eq_right hg]
        by_cases hng : NewGround plays N
        · rw [newFrames_succ_of ⟨Nat.zero_le N, hng⟩]
          exact ih.trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
        · rw [newFrames_succ_of_not fun h => hng h.2]
          exact ih
  -- For any `GoodStep plays k`, bound the frame cost on `Ioc ⌊x⌋₊ ⌊y⌋₊` from below.
  have hgood_step : ∀ k, GoodStep plays k →
      ∃ x y : ℝ, plays k = some x ∧ plays (k + 1) = some y
        ∧ maxPlayed plays (k + 1) = x ∧ maxPlayed plays (k + 2) = y
        ∧ 1 - u ≤ y - x ∧ y - x < 2
        ∧ ENNReal.ofReal ((d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1))
            * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0)
          ≤ ∑ n ∈ Finset.Ioc ⌊maxPlayed plays (k + 1)⌋₊ ⌊maxPlayed plays (k + 2)⌋₊, frameCost n :=
    fun _ hgk => good_step_frame_lower hex hd σ lookahead hu1 hC hframes hstep hr c hpos hgk
  -- Now perform the real-valued telescoping + Abel summation over `Good` and `Bad` steps in `range K`.
  set Good := (Finset.range K).filter fun k => GoodStep plays k
  set Bad := (Finset.range K).filter fun k => ¬ GoodStep plays k
  have hG_add_B : ∀ φ : ℕ → ℝ,
      (∑ k ∈ Good, φ k) + (∑ k ∈ Bad, φ k) = ∑ k ∈ Finset.range K, φ k :=
    fun φ => Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => GoodStep plays k) φ
  -- Per-step real lower bound on `Good` steps:
  let stepFrameVal : ℕ → ℝ := fun k =>
    if GoodStep plays k then
      (d.captureAt f (⌊maxPlayed plays (k + 2)⌋₊ + 1)
        - d.captureAt f (⌊maxPlayed plays (k + 1)⌋₊ + 1))
        * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0
    else 0
  have hstepFrame_nn : ∀ k, 0 ≤ stepFrameVal k := fun k => by
    dsimp only [stepFrameVal]
    split_ifs
    · refine mul_nonneg (sub_nonneg.mpr ((hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right ?_ m.rate_pos.le))) (le_max_right _ _)
      exact_mod_cast Nat.succ_le_succ (Nat.floor_le_floor (maxPlayed_mono plays (Nat.le_succ (k + 1))))
    · exact le_rfl
  have hsum_stepFrame_le : ENNReal.ofReal (∑ k ∈ Good, stepFrameVal k)
      ≤ ∑ n ∈ newFrames plays 0 K, frameCost n := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hstepFrame_nn k]
    refine (Finset.sum_le_sum fun k hk => ?_).trans (hsum_good_frames K)
    have hgk : GoodStep plays k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, y, _, _, hmp1, hmp2, _, _, hle⟩ := hgood_step k hgk
    simpa only [stepFrameVal, ite_eq_left hgk, hmp1, hmp2] using hle
  -- Bound the real sum `∑ k ∈ Good, (Δt k * min (levelPenalty δ (buf k)) C_lvl)`
  -- by `∑ k ∈ Good, stepFrameVal k` plus telescoping & discretization terms!
  have hΔ_ratio : Δ₀ = Real.exp (2 * κ) * p₀ := by
    dsimp only [Δ₀, p₀]
    rw [show Real.exp (2 * κ) * (Real.exp (-κ) / m.rate)
        = (Real.exp (2 * κ) * Real.exp (-κ)) / m.rate by ring,
      ← Real.exp_add, show 2 * κ + -κ = κ by ring]
  have hp_ratio : p₀ = Real.exp (-(2 * κ)) * Δ₀ := by
    dsimp only [Δ₀, p₀]
    rw [show Real.exp (-(2 * κ)) * (Real.exp κ / m.rate)
        = (Real.exp (-(2 * κ)) * Real.exp κ) / m.rate by ring,
      ← Real.exp_add, show -(2 * κ) + κ = -κ by ring]
  have hgood_pt : ∀ k ∈ Good,
      Δt k * min (levelPenalty c m.targetLatency δ
          (bufAtM m f d r k ((plays k).getD 0))) C_lvl
        ≤ stepFrameVal k
          + (gP (S (k + 1)) - gP (S k))
          + p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
          + Δt k * bridgeRateErr m c C_lvl u := by
    intro k hk
    have hgk : GoodStep plays k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, y, hx, hy, hmp1, hmp2, hadv, hyx2, _⟩ := hgood_step k hgk
    have hfl_le : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor (by linarith)
    have hfl_le2 : ⌊y⌋₊ ≤ ⌊x⌋₊ + 2 := by
      have hx0 : 0 ≤ x := hnn k x hx
      have h1 : (⌊y⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by
        have := Nat.floor_le (hnn (k + 1) y hy)
        have := Nat.lt_floor_add_one x
        linarith
      have h2 : ⌊y⌋₊ < ⌊x⌋₊ + 3 := by exact_mod_cast h1
      omega
    set Δc := d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1)
    have hΔc_nn : 0 ≤ Δc := sub_nonneg.mpr ((hd.deviceTime_strict none _).monotone
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hfl_le) m.rate_pos.le))
    have hΔc_ub : Δc ≤ 2 * Δ₀ := by
      have h1 : d.captureAt f (⌊y⌋₊ + 1) ≤ d.captureAt f (⌊x⌋₊ + 3) :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hfl_le2) m.rate_pos.le)
      have h2 := (hcap_bounds (⌊x⌋₊ + 1)).2
      have h3 := (hcap_bounds (⌊x⌋₊ + 2)).2
      linarith
    have hΔc_lb : p₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ Δc := by
      have hsum := sum_Ioc_sub_succ (d.captureAt f) hfl_le
      have hlb : ∑ _ ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, p₀
          ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (d.captureAt f (n + 1) - d.captureAt f n) :=
        Finset.sum_le_sum fun n _ => (hcap_bounds n).1
      rw [hsum, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm] at hlb
      exact hlb
    have hSk : S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ :=
      hS_of_some k x (lastPlayed_succ_some hx)
    have hSk1 : S (k + 1) = d.outAt f r (k + 1) - d.captureAt f (⌊y⌋₊ + 1) - δ :=
      hS_of_some (k + 1) y (lastPlayed_succ_some hy)
    have hSdiff : S (k + 1) - S k = Δt k - Δc := by dsimp only [Δt, Δc]; linarith
    have hSdiff_abs : |S (k + 1) - S k| ≤ 2 * Δ₀ := by
      rw [hSdiff, abs_le]
      exact ⟨by linarith [(hΔt_bounds k).1], by linarith [(hΔt_bounds k).2]⟩
    -- 1. Relate `min (levelPenalty δ (buf k)) C_lvl` to `min (levelPenalty δ (max (S k) 0)) C_lvl`.
    have hB_to_S : min (levelPenalty c m.targetLatency δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
        ≤ min (levelPenalty c m.targetLatency δ (max (S k) 0)) C_lvl + Lq * Δ₀ := by
      rw [hx, Option.getD_some]
      unfold levelPenalty
      have h1 := abs_min_quad_sub_le c m.targetLatency hC
        (δ + max (S k) 0) (δ + bufAtM m f d r k x)
      rw [max_eq_left (add_nonneg hδ (le_max_right (S k) 0)),
        max_eq_left (add_nonneg hδ (bufAtM_nonneg m f d r k x))] at h1
      have hS_near_B : |bufAtM m f d r k x - max (S k) 0| ≤ Δ₀ := by
        have ha := (hS_of_plays k x hx).2
        have hb := abs_max_sub_max_le_abs (bufAtM m f d r k x) (S k) 0
        rw [max_eq_left (bufAtM_nonneg m f d r k x)] at hb
        exact hb.trans ha
      have hsub_eq : |(δ + bufAtM m f d r k x) - (δ + max (S k) 0)| = |bufAtM m f d r k x - max (S k) 0| := by
        ring_nf
      rw [hsub_eq] at h1
      have hLip_le : levelLipBound c C_lvl ≤ Lq := by
        unfold Lq levelLipBound
        have hsq : Real.sqrt ((c.tracking : ℝ) * C_lvl) ≤ Real.sqrt ((c.tracking : ℝ) * (M * C_lvl)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) c.tracking.coe_nonneg)
        linarith
      have h2 : levelLipBound c C_lvl * |bufAtM m f d r k x - max (S k) 0| ≤ Lq * Δ₀ :=
        mul_le_mul hLip_le hS_near_B (abs_nonneg _) hLq
      linarith [(abs_le.mp h1).2]
    -- 2. Split `min (levelPenalty δ (max (S k) 0)) C_lvl ≤ fP (S k) + (1 - u) * exp(-2κ) * qP (S k)`.
    have hsplit := min_levelPenalty_le_levelF_add_scaled_levelQ (κ := κ) c m.targetLatency hC hu1 hδ hpos (S k)
    -- 3. `Δt k * fP (S k) ≤ Δc * fP (S k) + (gP (S (k+1)) - gP (S k)) + 4 * Lf * Δ₀^2`.
    have hf_step : Δt k * fP (S k)
        ≤ Δc * fP (S k) + (gP (S (k + 1)) - gP (S k))
          + Δt k * (4 * Lf * Real.exp (2 * κ) * Δ₀) := by
      have htay := abs_levelG_sub_linear_le (κ := κ) (u := u) c m.targetLatency hC hδ (S k) (S (k + 1))
      have hsq : (S (k + 1) - S k) ^ 2 ≤ (2 * Δ₀) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hSdiff_abs 2
      have hLf_err : Lf * (2 * Δ₀) ^ 2 ≤ Δt k * (4 * Lf * Real.exp (2 * κ) * Δ₀) := by
        have h1 : Lf * (2 * Δ₀) ^ 2 = p₀ * (4 * Lf * Real.exp (2 * κ) * Δ₀) := by
          rw [hΔ_ratio]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hΔt_bounds k).1 (by positivity)
      have hmul_eq : fP (S k) * (S (k + 1) - S k) = Δt k * fP (S k) - Δc * fP (S k) := by
        rw [hSdiff]; ring
      linarith [(abs_le.mp htay).1, mul_le_mul_of_nonneg_left hsq hLf]
    -- 4. `Δt k * ((1 - u) * exp(-2κ) * qP (S k)) ≤ Δc * qP (S k) + p₀ * (rFrac (k+1) * qP(S(k+1)) - rFrac k * qP(S k)) + Δt k * (2 * Lq * Δ₀)`.
    have hq_step : Δt k * (((1 - u) * Real.exp (-(2 * κ))) * qP (S k))
        ≤ Δc * qP (S k) + p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
          + Δt k * (2 * Lq * Δ₀) := by
      have hfl_id : ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) = (y - x) + rFrac k - rFrac (k + 1) := by
        rw [Nat.cast_sub hfl_le]
        dsimp only [rFrac]
        rw [hmp1, hmp2]; ring
      have hΔc_q : p₀ * ((1 - u) + rFrac k - rFrac (k + 1)) ≤ Δc := by
        have h1 : p₀ * ((1 - u) + rFrac k - rFrac (k + 1)) ≤ p₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
          rw [hfl_id]
          exact mul_le_mul_of_nonneg_left (by linarith) hp₀.le
        exact h1.trans hΔc_lb
      have hΔt_p0 : Δt k * ((1 - u) * Real.exp (-(2 * κ))) ≤ p₀ * (1 - u) := by
        have h1 : Δt k * ((1 - u) * Real.exp (-(2 * κ))) ≤ Δ₀ * ((1 - u) * Real.exp (-(2 * κ))) :=
          mul_le_mul_of_nonneg_right (hΔt_bounds k).2 (by positivity)
        have h2 : Δ₀ * ((1 - u) * Real.exp (-(2 * κ))) = p₀ * (1 - u) := by
          rw [hp_ratio]; ring
        linarith
      have hqnn : 0 ≤ qP (S k) := levelQ_nonneg c m.targetLatency C_lvl κ u δ (S k)
      have hq_lip : |qP (S (k + 1)) - qP (S k)| ≤ Lq * (2 * Δ₀) :=
        (abs_levelQ_sub_le (κ := κ) c m.targetLatency hC hu1 hδ (S k) (S (k + 1))).trans
          (mul_le_mul_of_nonneg_left hSdiff_abs hLq)
      have hrq_err : -(p₀ * (rFrac (k + 1) * (qP (S (k + 1)) - qP (S k)))) ≤ Δt k * (2 * Lq * Δ₀) := by
        have h1 : rFrac (k + 1) * (qP (S k) - qP (S (k + 1))) ≤ 1 * (Lq * (2 * Δ₀)) := by
          have hb := hrFrac_bounds (k + 1)
          have h2 : qP (S k) - qP (S (k + 1)) ≤ Lq * (2 * Δ₀) := by linarith [(abs_le.mp hq_lip).1]
          rcases le_or_gt (qP (S k) - qP (S (k + 1))) 0 with hneg | hpos'
          · exact (mul_nonpos_of_nonneg_of_nonpos hb.1 hneg).trans (by positivity)
          · exact mul_le_mul hb.2 h2 hpos'.le zero_le_one
        have hneg_eq : -(p₀ * (rFrac (k + 1) * (qP (S (k + 1)) - qP (S k))))
            = p₀ * (rFrac (k + 1) * (qP (S k) - qP (S (k + 1)))) := by ring
        rw [hneg_eq]
        calc p₀ * (rFrac (k + 1) * (qP (S k) - qP (S (k + 1))))
            ≤ p₀ * (2 * Lq * Δ₀) := mul_le_mul_of_nonneg_left (by linarith) hp₀.le
          _ ≤ Δt k * (2 * Lq * Δ₀) := mul_le_mul_of_nonneg_right (hΔt_bounds k).1 (by positivity)
      have hmul_q := mul_le_mul_of_nonneg_right hΔc_q hqnn
      have hmul_p := mul_le_mul_of_nonneg_right hΔt_p0 hqnn
      rw [mul_assoc] at hmul_p
      have halg : p₀ * ((1 - u) + rFrac k - rFrac (k + 1)) * qP (S k)
          = p₀ * (1 - u) * qP (S k)
            - p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
            + p₀ * (rFrac (k + 1) * (qP (S (k + 1)) - qP (S k))) := by ring
      linarith
    -- 5. Relate `Δc * (fP (S k) + qP (S k))` to `stepFrameVal k + Δt k * (6 * Lq * exp(2κ) * Δ₀)`.
    have hsf_eq : stepFrameVal k = Δc * max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0 := by
      dsimp only [stepFrameVal, Δc]; rw [ite_eq_left hgk, hmp1, hmp2]
    have hsf_step : Δc * (fP (S k) + qP (S k))
        ≤ stepFrameVal k + Δt k * (6 * Lq * Real.exp (2 * κ) * Δ₀) := by
      rw [hsf_eq]
      have h1 : fP (S k) + qP (S k) - Lq * (3 * Δ₀) ≤ max (fP (S k) + qP (S k) - Lq * (3 * Δ₀)) 0 :=
        le_max_left _ _
      have h2 : Δc * (Lq * (3 * Δ₀)) ≤ Δt k * (6 * Lq * Real.exp (2 * κ) * Δ₀) := by
        have ha : Δc * (Lq * (3 * Δ₀)) ≤ (2 * Δ₀) * (Lq * (3 * Δ₀)) :=
          mul_le_mul_of_nonneg_right hΔc_ub (by positivity)
        have hb : (2 * Δ₀) * (Lq * (3 * Δ₀)) = p₀ * (6 * Lq * Real.exp (2 * κ) * Δ₀) := by
          rw [hΔ_ratio]; ring
        have hc : p₀ * (6 * Lq * Real.exp (2 * κ) * Δ₀) ≤ Δt k * (6 * Lq * Real.exp (2 * κ) * Δ₀) :=
          mul_le_mul_of_nonneg_right (hΔt_bounds k).1 (by positivity)
        linarith
      nlinarith
    -- Combine 1–5!
    have hΔt_nn : 0 ≤ Δt k := hp₀.le.trans (hΔt_bounds k).1
    have hstep1 : Δt k * min (levelPenalty c m.targetLatency δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
        ≤ Δt k * fP (S k) + Δt k * (((1 - u) * Real.exp (-(2 * κ))) * qP (S k)) + Δt k * (Lq * Δ₀) := by
      have hsp : min (levelPenalty c m.targetLatency δ (max (S k) 0)) C_lvl
          ≤ fP (S k) + ((1 - u) * Real.exp (-(2 * κ))) * qP (S k) := hsplit
      have := mul_le_mul_of_nonneg_left (show min (levelPenalty c m.targetLatency δ
            (bufAtM m f d r k ((plays k).getD 0))) C_lvl
          ≤ fP (S k) + ((1 - u) * Real.exp (-(2 * κ))) * qP (S k) + Lq * Δ₀ by linarith) hΔt_nn
      linarith
    have herr_eq : Δt k * (Lq * Δ₀) + Δt k * (4 * Lf * Real.exp (2 * κ) * Δ₀)
          + Δt k * (2 * Lq * Δ₀) + Δt k * (6 * Lq * Real.exp (2 * κ) * Δ₀)
        = Δt k * bridgeRateErr m c C_lvl u := by
      unfold bridgeRateErr
      change _ = Δt k * (Δ₀ * (6 * Lq * Real.exp (2 * κ) + 4 * Lf * Real.exp (2 * κ) + 3 * Lq))
      ring
    linarith
  -- Bound the telescoping sum of `gP (S (k+1)) - gP (S k)` over `Good`.
  have hgP_bad_sum : ∑ k ∈ Good, (gP (S (k + 1)) - gP (S k))
      ≤ 2 * C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀)
        + C_lvl * Δ₀ * (2 * (missedBefore plays (K + 1) : ℝ) + 3 * (Bad.card : ℝ)) := by
    have htele : (∑ k ∈ Good, (gP (S (k + 1)) - gP (S k)))
          + (∑ k ∈ Bad, (gP (S (k + 1)) - gP (S k)))
        = gP (S K) - gP (S 0) := by
      rw [hG_add_B, Finset.sum_range_sub (fun k => gP (S k)) K]
    have hglob : gP (S K) - gP (S 0) ≤ C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) :=
      levelG_sub_le_global (κ := κ) (u := u) c m.targetLatency hC hδ hΔ₀.le (hS_ge 0) (S K)
    -- At most one `k ∈ Bad` has `lastPlayed plays (k + 1) = none ∧ (plays (k + 1)).isSome`!
    let FirstPlay : Finset ℕ := Bad.filter fun k => lastPlayed plays (k + 1) = none ∧ (plays (k + 1)).isSome
    have hFP_card : FirstPlay.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ha.2.2
        have h1 : (lastPlayed plays (a + 2)).isSome := by
          rw [show a + 2 = (a + 1) + 1 by omega, lastPlayed_succ_some hy]; rfl
        have h2 := lastPlayed_isSome_of_le (show a + 2 ≤ b + 1 by omega) h1
        rw [hb.2.1] at h2; simp at h2
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb.2.2
        have h1 : (lastPlayed plays (b + 2)).isSome := by
          rw [show b + 2 = (b + 1) + 1 by omega, lastPlayed_succ_some hy]; rfl
        have h2 := lastPlayed_isSome_of_le (show b + 2 ≤ a + 1 by omega) h1
        rw [ha.2.1] at h2; simp at h2
    have hbad_pt : ∀ k ∈ Bad,
        gP (S k) - gP (S (k + 1))
          ≤ (if k ∈ FirstPlay then C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) else 0)
            + C_lvl * Δ₀ * ((if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
              + (missedAt plays (k + 1) : ℝ) + 3) := by
      intro k hk
      have hterm2_nn : 0 ≤ C_lvl * Δ₀ * ((if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
          + (missedAt plays (k + 1) : ℝ) + 3) := by
        have : 0 ≤ (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0) := by
          split_ifs <;> positivity
        positivity
      have hterm1_nn : 0 ≤ (if k ∈ FirstPlay then C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) else 0) := by
        split_ifs
        · have := levelCutoff_nonneg c m.targetLatency C_lvl κ u; positivity
        · exact le_rfl
      cases hpk1 : plays (k + 1) with
      | none =>
        rw [hpk1] at hterm2_nn
        -- `lastPos (k + 1) = lastPos k`, so `S k ≤ S (k + 1)` and `gP (S k) - gP (S (k + 1)) ≤ 0`!
        have hlp_eq : lastPos (k + 1) = lastPos k := by
          dsimp only [lastPos]
          rw [lastPlayed_succ_none hpk1]
        have hSle : S k ≤ S (k + 1) := by
          dsimp only [S]
          rw [hlp_eq]
          have h1 : d.outAt f r k ≤ d.outAt f r (k + 1) := by linarith [(hΔt_bounds k).1, hp₀]
          exact max_le_max (by linarith) le_rfl
        have hdrop : gP (S k) - gP (S (k + 1)) ≤ C_lvl * max (S k - S (k + 1)) 0 :=
          levelG_sub_le (κ := κ) (u := u) c m.targetLatency hC hδ (S k) (S (k + 1))
        rw [max_eq_right (sub_nonpos.mpr hSle), mul_zero] at hdrop
        linarith
      | some y =>
        rw [hpk1] at hterm2_nn
        cases hlk1 : lastPlayed plays (k + 1) with
        | none =>
          have hmem : k ∈ FirstPlay := Finset.mem_filter.mpr ⟨hk, hlk1, by simp [hpk1]⟩
          rw [ite_eq_left hmem]
          have hgl : gP (S k) - gP (S (k + 1)) ≤ C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) :=
            levelG_sub_le_global (κ := κ) (u := u) c m.targetLatency hC hδ hΔ₀.le (hS_ge (k + 1)) (S k)
          linarith
        | some x =>
          have hSk : S k = d.outAt f r k - d.captureAt f (⌊x⌋₊ + 1) - δ := hS_of_some k x hlk1
          have hSk1 : S (k + 1) = d.outAt f r (k + 1) - d.captureAt f (⌊y⌋₊ + 1) - δ :=
            hS_of_some (k + 1) y (lastPlayed_succ_some hpk1)
          have hdrop : gP (S k) - gP (S (k + 1)) ≤ C_lvl * max (S k - S (k + 1)) 0 :=
            levelG_sub_le (κ := κ) (u := u) c m.targetLatency hC hδ (S k) (S (k + 1))
          rcases le_total y x with hyx | hxy
          · have hfl : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hyx
            have hcap : d.captureAt f (⌊y⌋₊ + 1) ≤ d.captureAt f (⌊x⌋₊ + 1) :=
              (hd.deviceTime_strict none _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hfl) m.rate_pos.le)
            have hSle : S k ≤ S (k + 1) := by
              rw [hSk, hSk1]; linarith [(hΔt_bounds k).1, hp₀]
            rw [max_eq_right (sub_nonpos.mpr hSle), mul_zero] at hdrop
            linarith
          · have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
            have hmiss_eq := missedAt_of_lastPlayed hpk1 hlk1
            have hyx_bd : y - x ≤ (trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 2 := by
              rw [hmiss_eq]; push_cast
              have h1 : ((⌊y - x - 1⌋ - (trailing plays (k + 1) : ℤ) : ℤ) : ℝ)
                  ≤ (((⌊y - x - 1⌋ - (trailing plays (k + 1) : ℤ)).toNat : ℕ) : ℝ) := by
                exact_mod_cast Int.self_le_toNat _
              have h2 : (0 : ℝ) ≤ (⌊1 - (y - x)⌋.toNat : ℝ) := Nat.cast_nonneg _
              have h3 := Int.lt_floor_add_one (y - x - 1)
              push_cast at h1
              linarith
            have hx0 : 0 ≤ x := by
              obtain ⟨_, hpx⟩ := lastPlayed_some hlk1; exact hnn _ x hpx
            have hy0 : 0 ≤ y := hnn (k + 1) y hpk1
            have hfl_diff : ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ)
                ≤ (trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3 := by
              rw [Nat.cast_sub hfl]
              have h1 := Nat.floor_le hy0
              have h2 := Nat.lt_floor_add_one x
              linarith
            have hcap_diff : d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1)
                ≤ Δ₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
              rw [← sum_Ioc_sub_succ (d.captureAt f) hfl]
              calc ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (d.captureAt f (n + 1) - d.captureAt f n)
                  ≤ ∑ _ ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Δ₀ :=
                    Finset.sum_le_sum fun n _ => (hcap_bounds n).2
                _ = Δ₀ * ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by
                    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]
            have hSsub : max (S k - S (k + 1)) 0
                ≤ Δ₀ * ((trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3) := by
              refine max_le ?_ (by positivity)
              have h1 : S k - S (k + 1) ≤ d.captureAt f (⌊y⌋₊ + 1) - d.captureAt f (⌊x⌋₊ + 1) := by
                rw [hSk, hSk1]; linarith [(hΔt_bounds k).1, hp₀]
              exact h1.trans (hcap_diff.trans (mul_le_mul_of_nonneg_left hfl_diff hΔ₀.le))
            have hdrop2 : gP (S k) - gP (S (k + 1))
                ≤ C_lvl * Δ₀ * ((trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3) := by
              calc _ ≤ C_lvl * max (S k - S (k + 1)) 0 := hdrop
                _ ≤ C_lvl * (Δ₀ * ((trailing plays (k + 1) : ℝ) + (missedAt plays (k + 1) : ℝ) + 3)) :=
                    mul_le_mul_of_nonneg_left hSsub hC
                _ = _ := by ring
            simp only [Option.isSome_some, ↓reduceIte]
            linarith
    have hsum_bad : ∑ k ∈ Bad, (gP (S k) - gP (S (k + 1)))
        ≤ C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀)
          + C_lvl * Δ₀ * (2 * (missedBefore plays (K + 1) : ℝ) + 3 * (Bad.card : ℝ)) := by
      have h1 := Finset.sum_le_sum hbad_pt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul] at h1
      have hFP_sum : ∑ k ∈ Bad,
            (if k ∈ FirstPlay then C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) else 0)
          ≤ C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub : Bad.filter (· ∈ FirstPlay) ⊆ FirstPlay := fun _ hx => (Finset.mem_filter.mp hx).2
        have hc1 : ((Bad.filter (· ∈ FirstPlay)).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans hFP_card
        have hnn_c : 0 ≤ C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀) := by
          have := levelCutoff_nonneg c m.targetLatency C_lvl κ u; positivity
        calc _ ≤ 1 * (C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀)) :=
              mul_le_mul_of_nonneg_right hc1 hnn_c
          _ = _ := one_mul _
      have htr_sum : ∑ k ∈ Bad, (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
          ≤ (missedBefore plays (K + 1) : ℝ) := by
        have hsub : ∑ k ∈ Bad, (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
            ≤ ∑ k ∈ Finset.range K, (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            split_ifs <;> positivity
        have hshift : (∑ k ∈ Finset.range K, if (plays (k + 1)).isSome then trailing plays (k + 1) else 0)
            ≤ ∑ j ∈ Finset.range (K + 1), if (plays j).isSome then trailing plays j else 0 := by
          rw [Finset.sum_range_succ']
          exact Nat.le_add_right _ _
        have htot := sum_trailing_at_some_le plays (K + 1)
        have hnat : (∑ k ∈ Finset.range K, if (plays (k + 1)).isSome then trailing plays (k + 1) else 0)
            ≤ missedBefore plays (K + 1) := hshift.trans (Nat.le_trans (Nat.le_add_right _ _) htot)
        have hcast : (∑ k ∈ Finset.range K,
              (if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0))
            = ((∑ k ∈ Finset.range K, if (plays (k + 1)).isSome then trailing plays (k + 1) else 0 : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [hcast] at hsub
        exact hsub.trans (by exact_mod_cast hnat)
      have hmiss_sum : ∑ k ∈ Bad, (missedAt plays (k + 1) : ℝ) ≤ (missedBefore plays (K + 1) : ℝ) := by
        have hsub : ∑ k ∈ Bad, (missedAt plays (k + 1) : ℝ)
            ≤ ∑ k ∈ Finset.range K, (missedAt plays (k + 1) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        have hnat : ∑ k ∈ Finset.range K, missedAt plays (k + 1) ≤ missedBefore plays (K + 1) := by
          have h1 : ∀ N, ∑ j ∈ Finset.range N, missedAt plays j = missedBefore plays N := by
            intro N; induction N with
            | zero => rfl
            | succ N ih => rw [Finset.sum_range_succ, missedBefore_succ, ih]
          rw [← h1 (K + 1), Finset.sum_range_succ']
          exact Nat.le_add_right _ _
        exact hsub.trans (by exact_mod_cast hnat)
      have hCΔ : 0 ≤ C_lvl * Δ₀ := mul_nonneg hC hΔ₀.le
      have hmul_le := mul_le_mul_of_nonneg_left
        (show (∑ k ∈ Bad, if (plays (k + 1)).isSome then (trailing plays (k + 1) : ℝ) else 0)
            + (∑ k ∈ Bad, (missedAt plays (k + 1) : ℝ)) + (Bad.card : ℝ) * 3
          ≤ 2 * (missedBefore plays (K + 1) : ℝ) + 3 * (Bad.card : ℝ) by linarith) hCΔ
      linarith
    have hneg : -(∑ k ∈ Bad, (gP (S (k + 1)) - gP (S k))) = ∑ k ∈ Bad, (gP (S k) - gP (S (k + 1))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  -- Bound the telescoping sum of `p₀ * (rFrac (k+1) * qP (S (k+1)) - rFrac k * qP (S k))` over `Good`.
  have hrq_bad_sum : ∑ k ∈ Good, p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
      ≤ p₀ * ((M - 1) * C_lvl) * (1 + (Bad.card : ℝ)) := by
    rw [← Finset.mul_sum]
    have htele : (∑ k ∈ Good, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
          + (∑ k ∈ Bad, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
        = rFrac K * qP (S K) - rFrac 0 * qP (S 0) := by
      rw [hG_add_B, Finset.sum_range_sub (fun k => rFrac k * qP (S k)) K]
    have hbd : ∀ k, 0 ≤ rFrac k * qP (S k) ∧ rFrac k * qP (S k) ≤ (M - 1) * C_lvl := fun k =>
      ⟨mul_nonneg (hrFrac_bounds k).1 (levelQ_nonneg _ _ _ _ _ _ _),
        (mul_le_mul (hrFrac_bounds k).2 (levelQ_le (κ := κ) c m.targetLatency hC hu1 (S k))
          (levelQ_nonneg _ _ _ _ _ _ _) zero_le_one).trans (by rw [one_mul])⟩
    have hbad_le : ∑ k ∈ Bad, (rFrac k * qP (S k) - rFrac (k + 1) * qP (S (k + 1)))
        ≤ (Bad.card : ℝ) * ((M - 1) * C_lvl) := by
      calc _ ≤ ∑ _ ∈ Bad, ((M - 1) * C_lvl) :=
            Finset.sum_le_sum fun k _ => by linarith [(hbd k).2, (hbd (k + 1)).1]
        _ = (Bad.card : ℝ) * ((M - 1) * C_lvl) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hneg : -(∑ k ∈ Bad, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
        = ∑ k ∈ Bad, (rFrac k * qP (S k) - rFrac (k + 1) * qP (S (k + 1))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hinner : ∑ k ∈ Good, (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k))
        ≤ ((M - 1) * C_lvl) * (1 + (Bad.card : ℝ)) := by
      linarith [(hbd K).2, (hbd 0).1]
    calc _ ≤ p₀ * (((M - 1) * C_lvl) * (1 + (Bad.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner hp₀.le
      _ = _ := by ring
  -- Now sum everything over `Finset.range K`!
  let lhsReal : ℕ → ℝ := fun k =>
    if (plays k).isSome then
      Δt k * min (levelPenalty c m.targetLatency δ (bufAtM m f d r k ((plays k).getD 0))) C_lvl
    else 0
  have hlhs_nn : ∀ k, 0 ≤ lhsReal k := fun k => by
    dsimp only [lhsReal]
    split_ifs
    · exact mul_nonneg (hp₀.le.trans (hΔt_bounds k).1)
        (le_min (levelPenalty_nonneg c m.targetLatency hδ (bufAtM_nonneg m f d r k _)) hC)
    · exact le_rfl
  have hlhs_eq : ∑ k ∈ Finset.range K,
        (if (plays k).isSome then
          ENNReal.ofReal (Δt k * min (levelPenalty c m.targetLatency δ
            (bufAtM m f d r k ((plays k).getD 0))) C_lvl)
        else 0)
      = ENNReal.ofReal (∑ k ∈ Finset.range K, lhsReal k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hlhs_nn k]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [lhsReal]; split_ifs <;> simp
  have hGood_sum : ∑ k ∈ Good, lhsReal k
      ≤ (∑ k ∈ Good, stepFrameVal k)
        + (∑ k ∈ Good, (gP (S (k + 1)) - gP (S k)))
        + (∑ k ∈ Good, p₀ * (rFrac (k + 1) * qP (S (k + 1)) - rFrac k * qP (S k)))
        + (∑ k ∈ Good, Δt k * bridgeRateErr m c C_lvl u) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hgk : GoodStep plays k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, _, hx, _, _, _, _, _, _⟩ := hgood_step k hgk
    have hsome : (plays k).isSome = true := by simp [hx]
    dsimp only [lhsReal]; rw [ite_eq_left hsome]
    exact hgood_pt k hk
  have hBad_sum : ∑ k ∈ Bad, lhsReal k ≤ (Bad.card : ℝ) * (Δ₀ * C_lvl) := by
    calc _ ≤ ∑ _ ∈ Bad, (Δ₀ * C_lvl) := Finset.sum_le_sum fun k _ => by
          dsimp only [lhsReal]
          split_ifs
          · exact mul_le_mul (hΔt_bounds k).2 (min_le_right _ _)
              (le_min (levelPenalty_nonneg c m.targetLatency hδ (bufAtM_nonneg m f d r k _)) hC) hΔ₀.le
          · exact mul_nonneg hΔ₀.le hC
      _ = (Bad.card : ℝ) * (Δ₀ * C_lvl) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hΔt_sum : ∑ k ∈ Good, Δt k * bridgeRateErr m c C_lvl u
      ≤ bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0 := by
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (bridgeRateErr_nonneg m c hC)
    calc ∑ k ∈ Good, Δt k ≤ ∑ k ∈ Finset.range K, Δt k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            hp₀.le.trans (hΔt_bounds k).1
      _ = d.outAt f r K - d.outAt f r 0 := Finset.sum_range_sub (d.outAt f r) K
      _ ≤ T - d.outAt f r 0 := by linarith
      _ ≤ max (T - d.outAt f r 0) 0 := le_max_left _ _
  have hBad_card := card_not_goodStep_le h1u hnn hslow K
  have hreal_bound : ∑ k ∈ Finset.range K, lhsReal k
      ≤ (∑ k ∈ Good, stepFrameVal k)
        + bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ)
        + bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0
        + bridgeConst m c C_lvl u := by
    rw [← hG_add_B lhsReal]
    have hcoeff_nn : 0 ≤ 4 * C_lvl * Δ₀ + p₀ * ((M - 1) * C_lvl) := by
      have : 0 ≤ (M - 1) * C_lvl := mul_nonneg (by linarith) hC
      positivity
    have hBad_mul : (Bad.card : ℝ) * (4 * C_lvl * Δ₀ + p₀ * ((M - 1) * C_lvl))
        ≤ (1 + 2 * (2 + 1 / (1 - u)) * (missedBefore plays (K + 1) : ℝ))
          * (4 * C_lvl * Δ₀ + p₀ * ((M - 1) * C_lvl)) :=
      mul_le_mul_of_nonneg_right hBad_card hcoeff_nn
    have hident : (2 * (2 + 1 / (1 - u)) * (missedBefore plays (K + 1) : ℝ))
          * (4 * C_lvl * Δ₀ + p₀ * ((M - 1) * C_lvl))
        + C_lvl * Δ₀ * (2 * (missedBefore plays (K + 1) : ℝ))
        = bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ) := by
      unfold bridgeMissCoeff; dsimp only [Δ₀, p₀, M]; ring
    have hconst_id : 2 * C_lvl * (levelCutoff c m.targetLatency C_lvl κ u + 1 + Δ₀)
          + (4 * C_lvl * Δ₀ + 2 * (p₀ * ((M - 1) * C_lvl)))
        = bridgeConst m c C_lvl u := by
      unfold bridgeConst; dsimp only [Δ₀, p₀, M, κ]; ring
    linarith
  -- Convert back to `ℝ≥0∞`!
  rw [hlhs_eq]
  calc ENNReal.ofReal (∑ k ∈ Finset.range K, lhsReal k)
      ≤ ENNReal.ofReal ((∑ k ∈ Good, stepFrameVal k)
          + bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ)
          + bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0
          + bridgeConst m c C_lvl u) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal (∑ k ∈ Good, stepFrameVal k)
        + ENNReal.ofReal (bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ))
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by
        have h1 : 0 ≤ ∑ k ∈ Good, stepFrameVal k := Finset.sum_nonneg fun k _ => hstepFrame_nn k
        have h2 : 0 ≤ bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ) :=
          mul_nonneg (div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg κ hu1) hC) m.rate_pos.le)
            (Nat.cast_nonneg _)
        have h3 : 0 ≤ bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0 :=
          mul_nonneg (bridgeRateErr_nonneg m c hC) (le_max_right _ _)
        have h4 : 0 ≤ bridgeConst m c C_lvl u := bridgeConst_nonneg m c hC hu1
        rw [ENNReal.ofReal_add (by linarith) h4, ENNReal.ofReal_add (by linarith) h3,
          ENNReal.ofReal_add h1 h2]
    _ ≤ ((c.latency : ℝ≥0∞) * _ + (c.tracking : ℝ≥0∞) * _)
        + ENNReal.ofReal (bridgeMissCoeff κ u * C_lvl / m.rate * (missedBefore plays (K + 1) : ℝ))
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by
        gcongr
        exact hsum_stepFrame_le.trans hnew_le_tsum

/-! ## 4. Primal infimum values, telescoping, and grid-cell packing -/

/-- Discrete primal infimum values at propagation delay `δ` (without needing
convexity of the disturbance curves!). -/
def v1Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
      + hostCurveDisc m f wM wD u C_cap ℓ M r B)

def v2Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
      + hostCurveDisc m f wM wD u C_cap ℓ M r B
      + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B)

def v3Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
      + hostCurveDisc m f wM wD u C_cap ℓ M r B
      + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B
      + jitterCurveDisc m f wM wD u C_cap ℓ M r B)

/-- Continuous-time primal infimum values at propagation delay `δ`. -/
def v1Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
      + hostDisturbanceRaw m f wM wD u r B)

def v2Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B)

def v3Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B
      + jitterDisturbanceRaw m f wM wD u r B)

/-- Uncapped continuous-time primal infimum values at propagation delay `δ`. -/
def v1Uncapped [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u : ℝ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (levelPenalty c m.targetLatency δ B)
      + hostDisturbanceRaw m f wM wD u r B)

def v2Uncapped [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u : ℝ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (levelPenalty c m.targetLatency δ B)
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B)

def v3Uncapped [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u : ℝ) (r : Fin R) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ B ∈ Set.Ici (0 : ℝ),
    (ENNReal.ofReal (levelPenalty c m.targetLatency δ B)
      + hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B
      + jitterDisturbanceRaw m f wM wD u r B)

theorem v1Disc_le_v2Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) (δ : ℝ) :
    v1Disc m f c wM wD u C_cap C_lvl ℓ M r δ
      ≤ v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ := by
  refine le_iInf fun B => le_iInf fun hB => ?_
  exact (iInf₂_le B hB).trans le_self_add

theorem v2Disc_le_v3Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) (δ : ℝ) :
    v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
      ≤ v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ := by
  refine le_iInf fun B => le_iInf fun hB => ?_
  exact (iInf₂_le B hB).trans le_self_add

theorem v1Cont_le_v2Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) (δ : ℝ) :
    v1Cont m f c wM wD u C_lvl r δ ≤ v2Cont m f c wM wD u C_lvl r δ := by
  refine le_iInf fun B => le_iInf fun hB => ?_
  exact (iInf₂_le B hB).trans le_self_add

theorem v2Cont_le_v3Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) (δ : ℝ) :
    v2Cont m f c wM wD u C_lvl r δ ≤ v3Cont m f c wM wD u C_lvl r δ := by
  refine le_iInf fun B => le_iInf fun hB => ?_
  exact (iInf₂_le B hB).trans le_self_add

theorem v3Disc_le_cap [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_cap C_lvl ℓ : ℝ} (_hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M : ℕ) (r : Fin R) (δ : ℝ) :
    v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ ≤ ENNReal.ofReal C_lvl := by
  -- For sufficiently large `B`, `hostCurveDisc`, `linkSlowCurveDisc`, `jitterCurveDisc` vanish
  -- because `eventStallCap` is capped by `min L (M*ℓ)`! Even simpler: pick `B` large enough that
  -- `(1 - u) * exp(-κ) * ((M - 1) * ℓ) - exp κ * B ≤ 0`, so all three discrete curves vanish!
  set B₀ : ℝ := max (((M : ℝ) * ℓ + 1) * Real.exp (-m.clockTolerance)) 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hvanish : ∀ (off t : ℝ), 0 ≤ off → t ≤ (M : ℝ) * ℓ →
      eventStallCap m wM wD u C_cap B₀ off t = 0 := by
    intro off t hoff ht
    unfold eventStallCap eventStall stallSampleCost eventExcess
    have hex : m.rate * ((1 - u) * Real.exp (-m.clockTolerance) * t
          - Real.exp m.clockTolerance * B₀ - off)
        - (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) ≤ 0 := by
      have hB1 : ((M : ℝ) * ℓ + 1) * Real.exp (-m.clockTolerance) ≤ B₀ := le_max_left _ _
      have h1 : (1 - u) * Real.exp (-m.clockTolerance) * t
          ≤ Real.exp (-m.clockTolerance) * ((M : ℝ) * ℓ) := by
        have h1u : 1 - u ≤ 1 := by linarith
        have hpos : 0 < Real.exp (-m.clockTolerance) := Real.exp_pos _
        rcases le_or_gt t 0 with htn | htp
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_pos.mpr hu1).le hpos.le) htn).trans
            (mul_nonneg hpos.le (mul_nonneg (Nat.cast_nonneg M) hℓ))
        · calc (1 - u) * Real.exp (-m.clockTolerance) * t
              ≤ 1 * Real.exp (-m.clockTolerance) * ((M : ℝ) * ℓ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1u hpos.le) ht htp.le (by positivity)
            _ = _ := by ring
      have h2 : Real.exp m.clockTolerance * B₀ ≥ ((M : ℝ) * ℓ + 1) := by
        have := mul_le_mul_of_nonneg_left hB1 (Real.exp_pos m.clockTolerance).le
        have hcan : Real.exp m.clockTolerance * (((M : ℝ) * ℓ + 1) * Real.exp (-m.clockTolerance))
            = (M : ℝ) * ℓ + 1 := by
          calc _ = ((M : ℝ) * ℓ + 1) * (Real.exp m.clockTolerance * Real.exp (-m.clockTolerance)) := by ring
            _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        linarith
      have h3 : Real.exp (-m.clockTolerance) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [m.clockTolerance_nonneg])
      have h4 : Real.exp (-m.clockTolerance) * ((M : ℝ) * ℓ) ≤ (M : ℝ) * ℓ := by
        have : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ
        nlinarith
      have h5 : 0 < 3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance) := by
        have : 0 < 1 - u := sub_pos.mpr hu1; positivity
      nlinarith [m.rate_pos]
    rw [ite_eq_right (not_lt.mpr hex), ENNReal.ofReal_zero, min_eq_right zero_le]
  have hexp0 : ∀ (lam off Lmax : ℝ), 0 ≤ off → Lmax ≤ (M : ℝ) * ℓ →
      ∀ L, expTruncate lam (eventStallCap m wM wD u C_cap B₀ off) (min L Lmax) = 0 := by
    intro lam off Lmax hoff hLmax L
    unfold expTruncate
    split_ifs with hle
    · rfl
    · have h1 : min L Lmax ≤ (M : ℝ) * ℓ := (min_le_right _ _).trans hLmax
      rw [hvanish off (min L Lmax) hoff h1, mul_zero, zero_add]
      have hzero : ∫⁻ t in Set.Ioo 0 (min L Lmax),
            ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStallCap m wM wD u C_cap B₀ off t ∂volume
          = ∫⁻ _ in Set.Ioo 0 (min L Lmax), (0 : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
          rw [hvanish off t hoff (ht.2.le.trans h1), mul_zero]
      rw [hzero, lintegral_zero]
  have hMsub : ((M - 1 : ℕ) : ℝ) * ℓ ≤ (M : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 1) hℓ
  have hH0 : hostCurveDisc m f wM wD u C_cap ℓ M r B₀ = 0 := by
    unfold hostCurveDisc
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      have hoff : 0 ≤ hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ :=
        add_nonneg (hostDriftOffset_nonneg m f hu0 r) (mul_nonneg (Real.exp_pos _).le hℓ)
      have hsep : 0 ≤ (if f.hostPauseRate m.sender = 0 then (0 : ℝ) else f.roundTrip m.sender (m.host r)) := by
        split_ifs
        · exact le_rfl
        · exact (f.roundTrip_pos _ _).le
      have h0 : ∀ L, expTruncate (slowRate m f r)
            (eventStallCap m wM wD u C_cap B₀ (hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ))
            (min (L - ℓ) (((M - 1 : ℕ) : ℝ) * ℓ
              - (if f.hostPauseRate m.sender = 0 then (0 : ℝ) else f.roundTrip m.sender (m.host r)) - ℓ)) = 0 :=
        fun L => hexp0 (slowRate m f r) (hostDriftOffset m f u r + Real.exp m.clockTolerance * ℓ)
          (((M - 1 : ℕ) : ℝ) * ℓ
            - (if f.hostPauseRate m.sender = 0 then (0 : ℝ) else f.roundTrip m.sender (m.host r)) - ℓ)
          hoff (by linarith) (L - ℓ)
      simp_rw [h0]; rw [lintegral_zero, mul_zero]
  have hL0 : linkSlowCurveDisc m f wM wD u C_cap ℓ M r B₀ = 0 := by
    unfold linkSlowCurveDisc
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      have hoff : 0 ≤ Real.exp m.clockTolerance * ℓ := mul_nonneg (Real.exp_pos _).le hℓ
      have h0 := hexp0 (slowRate m f r) _ (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ) hoff (by linarith)
      simp_rw [h0]; rw [lintegral_zero, lintegral_zero, mul_zero, mul_zero, add_zero]
  have hJ0 : jitterCurveDisc m f wM wD u C_cap ℓ M r B₀ = 0 := by
    unfold jitterCurveDisc
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      have hoff : 0 ≤ Real.exp m.clockTolerance * ℓ := mul_nonneg (Real.exp_pos _).le hℓ
      have h0 := hexp0 (allRate m f r) _ (((M - 1 : ℕ) : ℝ) * ℓ - 2 * ℓ) hoff (by linarith)
      simp_rw [h0]; rw [lintegral_zero, mul_zero]
  refine (iInf₂_le B₀ hB₀).trans ?_
  rw [hH0, hL0, hJ0, add_zero, add_zero, add_zero]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Exact pointwise primal telescoping inequality in `ℝ≥0∞`:
for any `0 ≤ wJ' ≤ wL' ≤ wH' ≤ Δ` and any `B ≥ 0`,
`wH' * v1 + wL' * (v2 - v1) + wJ' * (v3 - v2) ≤ Δ * g + wH' * φH + wL' * φL + wJ' * φJ`. -/
theorem telescoping_primal_le {Δ wH wL wJ v1 v2 v3 g φH φL φJ : ℝ≥0∞}
    (hJL : wJ ≤ wL) (hLH : wL ≤ wH) (hHΔ : wH ≤ Δ)
    (h12 : v1 ≤ v2) (h23 : v2 ≤ v3)
    (hv1 : v1 ≤ g + φH) (hv2 : v2 ≤ g + φH + φL) (hv3 : v3 ≤ g + φH + φL + φJ) :
    wH * v1 + wL * (v2 - v1) + wJ * (v3 - v2)
      ≤ Δ * g + wH * φH + wL * φL + wJ * φJ := by
  have hL_split : wH = (wH - wL) + wL := (tsub_add_cancel_of_le hLH).symm
  have hJ_split : wL = (wL - wJ) + wJ := (tsub_add_cancel_of_le hJL).symm
  have h1 : wH * v1 + wL * (v2 - v1) = (wH - wL) * v1 + wL * v2 := by
    conv_lhs => rw [hL_split, add_mul, add_assoc, ← mul_add, add_comm v1, tsub_add_cancel_of_le h12]
  have h2 : (wH - wL) * v1 + wL * v2 + wJ * (v3 - v2)
      = (wH - wL) * v1 + (wL - wJ) * v2 + wJ * v3 := by
    have hstep : wL * v2 + wJ * (v3 - v2) = (wL - wJ) * v2 + wJ * v3 := by
      conv_lhs => rw [hJ_split, add_mul, add_assoc, ← mul_add, add_comm v2, tsub_add_cancel_of_le h23]
    rw [add_assoc, hstep, ← add_assoc]
  rw [h1, h2]
  calc (wH - wL) * v1 + (wL - wJ) * v2 + wJ * v3
      ≤ (wH - wL) * (g + φH) + (wL - wJ) * (g + φH + φL) + wJ * (g + φH + φL + φJ) :=
        add_le_add (add_le_add (mul_le_mul_right hv1 _) (mul_le_mul_right hv2 _))
          (mul_le_mul_right hv3 _)
    _ = ((wH - wL) + ((wL - wJ) + wJ)) * g
        + ((wH - wL) + ((wL - wJ) + wJ)) * φH
        + ((wL - wJ) + wJ) * φL
        + wJ * φJ := by ring
    _ = wH * g + wH * φH + wL * φL + wJ * φJ := by
        rw [tsub_add_cancel_of_le hJL, tsub_add_cancel_of_le hLH]
    _ ≤ Δ * g + wH * φH + wL * φL + wJ * φJ := by
        gcongr

/-- Count of cells `j < J` with `j * ℓ ∈ (a, b]` has total `ℓ`-weight at most `(b - a) + ℓ`. -/
private theorem card_cells_Ioc_le {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a ≤ b) (J : ℕ) :
    (((Finset.range J).filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b).card : ℝ) * ℓ
      ≤ (b - a) + ℓ := by
  classical
  set S := (Finset.range J).filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b
  by_cases hne : S.Nonempty
  · set jMin := S.min' hne
    set jMax := S.max' hne
    have hmin_mem : jMin ∈ S := Finset.min'_mem S hne
    have hmax_mem : jMax ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc jMin jMax := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hle : jMin ≤ jMax := Finset.min'_le S jMax hmax_mem
    have hcard : S.card ≤ jMax - jMin + 1 := by
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    have hmin_gt : a < (jMin : ℝ) * ℓ := (Finset.mem_filter.mp hmin_mem).2.1
    have hmax_le : (jMax : ℝ) * ℓ ≤ b := (Finset.mem_filter.mp hmax_mem).2.2
    have hcardR : (S.card : ℝ) ≤ (jMax : ℝ) - (jMin : ℝ) + 1 := by
      have : (S.card : ℝ) ≤ ((jMax - jMin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this; exact this
    have hmul := mul_le_mul_of_nonneg_right hcardR hℓ.le
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith

/-- Count of cells `j < J` with `j * ℓ ∈ (a, b]` (when `0 ≤ a` and `b ≤ (J - 1) * ℓ`)
has total `ℓ`-weight at least `(b - a) - ℓ`. -/
private theorem le_card_cells_Ioc {ℓ a b : ℝ} (hℓ : 0 < ℓ) (ha : 0 ≤ a) (hab : a ≤ b)
    {J : ℕ} (hbJ : b < (J : ℝ) * ℓ) :
    (b - a) - ℓ
      ≤ (((Finset.range J).filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b).card : ℝ) * ℓ := by
  classical
  set S := (Finset.range J).filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b
  set lo := ⌊a / ℓ⌋₊ + 1
  set hi := ⌊b / ℓ⌋₊
  have hsub : Finset.Icc lo hi ⊆ S := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_gt : a < (j : ℝ) * ℓ := by
      have h1 : a / ℓ < (lo : ℝ) := by
        dsimp only [lo]; push_cast; exact Nat.lt_floor_add_one (a / ℓ)
      have h2 : (lo : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      exact (div_lt_iff₀ hℓ).mp (lt_of_lt_of_le h1 h2)
    have hj_le : (j : ℝ) * ℓ ≤ b := by
      have h1 : (hi : ℝ) ≤ b / ℓ := Nat.floor_le (div_nonneg (ha.trans hab) hℓ.le)
      have h2 : (j : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hj.2
      exact (le_div_iff₀ hℓ).mp (h2.trans h1)
    have hj_lt : j < J := by
      have : (j : ℝ) * ℓ < (J : ℝ) * ℓ := lt_of_le_of_lt hj_le hbJ
      have : (j : ℝ) < (J : ℝ) := lt_of_mul_lt_mul_right this hℓ.le
      exact_mod_cast this
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_gt, hj_le⟩
  have hcard : (hi + 1 - lo : ℕ) ≤ S.card := by
    have := Finset.card_le_card hsub; rwa [Nat.card_Icc] at this
  have hcardR : (hi : ℝ) + 1 - (lo : ℝ) ≤ (S.card : ℝ) := by
    rcases le_or_gt lo (hi + 1) with hle | hgt
    · have : ((hi + 1 - lo : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at this; exact this
    · have : (hi : ℝ) + 1 < (lo : ℝ) := by exact_mod_cast hgt
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hlo_le : (lo : ℝ) ≤ a / ℓ + 1 := by
    dsimp only [lo]; push_cast; linarith [Nat.floor_le (div_nonneg ha hℓ.le)]
  have hhi_gt : b / ℓ - 1 < (hi : ℝ) := by
    dsimp only [hi]; linarith [Nat.lt_floor_add_one (b / ℓ)]
  have hdiff : (b - a) / ℓ - 1 ≤ (S.card : ℝ) := by
    have : (b - a) / ℓ = b / ℓ - a / ℓ := sub_div b a ℓ
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiff hℓ.le
  rw [sub_mul, div_mul_cancel₀ _ hℓ.ne', one_mul] at hmul
  exact hmul

open Classical in
/-- **Grid-cell primal packing lemma:** packs the `hostCutSample` and
`linkCutSample` cells of `[J₀, J₁)` inside `[0, J)` by output sample `k < K`
and applies `telescoping_primal_le` pointwise at each played sample `k`,
yielding an exact lower bound in terms of `v1Disc, v2Disc, v3Disc` with only
`5 * K * ℓ * C_lvl` grid slack. -/
theorem sum_cells_packed_le [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (c : Weights) {wM wD u C_cap C_lvl ℓ : ℝ} (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) {M : ℕ} {r : Fin R} {J₀ J₁ J K : ℕ}
    (_hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_cap : d.captureAt f (m.devBlockSize none - 1) + Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₀_out : d.outAt f r 0 + Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₀_pos : Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₁_J : ((J₁ : ℝ) * ℓ) + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < ((J : ℝ) * ℓ))
    (hJ_K : ((J : ℝ) * ℓ) + f.roundTrip m.sender (m.host r) ≤ d.outAt f r K) :
    let δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
    let v1 := v1Disc m f c wM wD u C_cap C_lvl ℓ M r δ
    let v2 := v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
    let v3 := v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
    (∑ j ∈ Finset.Ico J₀ J₁, (if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0))
      + (∑ j ∈ Finset.Ico J₀ J₁,
          (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * (v2 - v1) else 0))
      + (∑ j ∈ Finset.Ico J₀ J₁,
          (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * (v3 - v2) else 0))
      ≤ (∑ k ∈ Finset.range K,
          (if d ∈ S r k then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty c m.targetLatency δ (bufAtM m f d r k (G r k d))) C_lvl)
          else 0))
        + (∑ j ∈ Finset.range J,
            (if d ∈ readyHostSet S m f ℓ r j then
              ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
            else 0))
        + (∑ j ∈ Finset.range J,
            (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
            else 0))
        + (∑ j ∈ Finset.range J,
            (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                ∩ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
            else 0))
        + ENNReal.ofReal (5 * (K : ℝ) * ℓ * C_lvl) := by
  classical
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Rtt := f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set v1 := v1Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  set v2 := v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  set v3 := v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hδ0 : 0 ≤ δ := mul_nonneg (hd.split_mem _ _).1.le (f.roundTrip_pos _ _).le
  have hδR : δ ≤ Rtt := by
    have := (hd.split_mem m.sender (m.host r)).2; nlinarith [f.roundTrip_pos m.sender (m.host r)]
  have hv12 : v1 ≤ v2 := v1Disc_le_v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv23 : v2 ≤ v3 := v2Disc_le_v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl := v3Disc_le_cap m f c hC hℓ.le hu0 hu1 M r δ
  have hv1C : v1 ≤ ENNReal.ofReal C_lvl := hv12.trans (hv23.trans hv3C)
  have hv21C : v2 - v1 ≤ ENNReal.ofReal C_lvl := tsub_le_self.trans (hv23.trans hv3C)
  have hv32C : v3 - v2 ≤ ENNReal.ofReal C_lvl := tsub_le_self.trans hv3C
  have hIco_sub : Finset.Ico J₀ J₁ ⊆ Finset.range J := fun j hj =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hJ₁J)
  -- Per-sample cell sets in `range J` and `Ico J₀ J₁`.
  let JH_all : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1
  let JL_all : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j ∧ linkCutSample m f ℓ r d j = k + 1
  let JJ_all : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j
        ∧ linkCutSample m f ℓ r d j = k + 1
  let JH_int : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1
  let JL_int : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j ∧ linkCutSample m f ℓ r d j = k + 1
  let JJ_int : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j =>
      d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j
        ∧ linkCutSample m f ℓ r d j = k + 1
  -- Every ready cell `j < J` maps to `cutSample j - 1 < K`.
  have hH_maps : ∀ j ∈ Finset.range J, d ∈ readyHostSet S m f ℓ r j →
      1 ≤ hostCutSample m f ℓ r d j ∧ hostCutSample m f ℓ r d j - 1 < K := by
    intro j hj hA
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ := by
      have := hA.2.1; rwa [Draw.outAtM_eq hd] at this
    have hb := (outSampleFromM_bounds hd r hout0).1
    change 1 ≤ hostCutSample m f ℓ r d j at hb
    have hltK : hostCutSample m f ℓ r d j ≤ K := by
      unfold hostCutSample
      have hjR : (j : ℝ) * ℓ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        nlinarith [f.roundTrip_pos m.sender (m.host r)]
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ) (not_le.mp hgt)
      linarith
    exact ⟨hb, by omega⟩
  have hL_maps : ∀ j ∈ Finset.range J, d ∈ readyLinkSet S m f ℓ r j →
      1 ≤ linkCutSample m f ℓ r d j ∧ linkCutSample m f ℓ r d j - 1 < K := by
    intro j hj hA
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ + δ := by
      have := hA.2.1; rwa [Draw.outAtM_eq hd] at this
    have hb := (outSampleFromM_bounds hd r hout0).1
    change 1 ≤ linkCutSample m f ℓ r d j at hb
    have hltK : linkCutSample m f ℓ r d j ≤ K := by
      unfold linkCutSample
      have hjR : (j : ℝ) * ℓ + δ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        nlinarith
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ + δ) (not_le.mp hgt)
      linarith
    exact ⟨hb, by omega⟩
  -- Fiber-sum identities.
  have hfiber_H : ∀ (I : Finset ℕ) (hI : I ⊆ Finset.range J) (val : ℕ → ℝ≥0∞),
      ∑ j ∈ I, (if d ∈ readyHostSet S m f ℓ r j then val (hostCutSample m f ℓ r d j - 1) else 0)
        = ∑ k ∈ Finset.range K,
            ((I.filter fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1).card : ℝ≥0∞)
              * val k := by
    intro I hI val
    rw [← Finset.sum_filter]
    have hmaps : ∀ j ∈ I.filter (fun j => d ∈ readyHostSet S m f ℓ r j),
        hostCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj => by
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr (hH_maps j (hI hj.1) hj.2).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (I.filter fun j => d ∈ readyHostSet S m f ℓ r j).filter
          (fun j => hostCutSample m f ℓ r d j - 1 = k)
        = I.filter (fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1) := by
      ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, hA⟩, hk⟩; have hge1 := (hH_maps j (hI hj) hA).1; exact ⟨hj, hA, by omega⟩
      · rintro ⟨hj, hA, hk⟩; exact ⟨⟨hj, hA⟩, by omega⟩
    rw [hfilt]
    have hcon : ∑ j ∈ I.filter (fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1),
          val (hostCutSample m f ℓ r d j - 1)
        = ∑ _ ∈ I.filter (fun j => d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j = k + 1), val k :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2]; simp
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
  have hfiber_L : ∀ (I : Finset ℕ) (hI : I ⊆ Finset.range J) (P : ℕ → Prop)
      [DecidablePred P] (val : ℕ → ℝ≥0∞),
      ∑ j ∈ I, (if P j ∧ d ∈ readyLinkSet S m f ℓ r j then val (linkCutSample m f ℓ r d j - 1) else 0)
        = ∑ k ∈ Finset.range K,
            ((I.filter fun j => (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1).card : ℝ≥0∞)
              * val k := by
    intro I hI P _ val
    rw [← Finset.sum_filter]
    have hmaps : ∀ j ∈ I.filter (fun j => P j ∧ d ∈ readyLinkSet S m f ℓ r j),
        linkCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj => by
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr (hL_maps j (hI hj.1) hj.2.2).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (I.filter fun j => P j ∧ d ∈ readyLinkSet S m f ℓ r j).filter
          (fun j => linkCutSample m f ℓ r d j - 1 = k)
        = I.filter (fun j => (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1) := by
      ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, hP, hA⟩, hk⟩; have hge1 := (hL_maps j (hI hj) hA).1; exact ⟨hj, ⟨hP, hA⟩, by omega⟩
      · rintro ⟨hj, ⟨hP, hA⟩, hk⟩; exact ⟨⟨hj, hP, hA⟩, by omega⟩
    rw [hfilt]
    have hcon : ∑ j ∈ I.filter (fun j => (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1),
          val (linkCutSample m f ℓ r d j - 1)
        = ∑ _ ∈ I.filter (fun j => (P j ∧ d ∈ readyLinkSet S m f ℓ r j) ∧ linkCutSample m f ℓ r d j = k + 1), val k :=
      Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2.2]; simp
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
  -- Per-sample weights and nested clamped weights.
  let Δt : ℕ → ℝ := fun k => d.outAt f r (k + 1) - d.outAt f r k
  have hΔt_nn : ∀ k, 0 ≤ Δt k := fun k =>
    (div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos).le.trans (hd.outAt_succ_sub_bounds r k).1
  let wH : ℕ → ℝ := fun k => ((JH_all k).card : ℝ) * ℓ
  let wL : ℕ → ℝ := fun k => ((JL_all k).card : ℝ) * ℓ
  let wJ : ℕ → ℝ := fun k => ((JJ_all k).card : ℝ) * ℓ
  let wHint : ℕ → ℝ := fun k => ((JH_int k).card : ℝ) * ℓ
  let wLint : ℕ → ℝ := fun k => ((JL_int k).card : ℝ) * ℓ
  let wJint : ℕ → ℝ := fun k => ((JJ_int k).card : ℝ) * ℓ
  let wH' : ℕ → ℝ := fun k => min (wH k) (Δt k)
  let wL' : ℕ → ℝ := fun k => min (wL k) (wH' k)
  let wJ' : ℕ → ℝ := fun k => min (wJ k) (wL' k)
  have hwH'_nn : ∀ k, 0 ≤ wH' k := fun k => le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) (hΔt_nn k)
  have hwL'_nn : ∀ k, 0 ≤ wL' k := fun k => le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) (hwH'_nn k)
  have hwJ'_nn : ∀ k, 0 ≤ wJ' k := fun k => le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) (hwL'_nn k)
  -- Upper bounds `wH k ≤ Δt k + ℓ`, `wL k ≤ Δt k + ℓ`, `wJ k ≤ wL k`.
  have hwH_ub : ∀ k, wH k ≤ Δt k + ℓ := fun k => by
    have hsub : JH_all k ⊆ (Finset.range J).filter
        fun j => d.outAt f r k < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_, ?_⟩
      · exact outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ)
          (show k < hostCutSample m f ℓ r d j by omega)
      · have h1 := le_outAt_outSampleFromM hd r ((j : ℝ) * ℓ)
        change (j : ℝ) * ℓ ≤ d.outAt f r (hostCutSample m f ℓ r d j) at h1
        rwa [hj.2.2] at h1
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le).trans
      (card_cells_Ioc_le hℓ (by linarith [hΔt_nn k]) J)
  have hwL_ub : ∀ k, wL k ≤ Δt k + ℓ := fun k => by
    have hsub : JL_all k ⊆ (Finset.range J).filter
        fun j => d.outAt f r k - δ < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1) - δ := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_, ?_⟩
      · have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ + δ)
          (show k < linkCutSample m f ℓ r d j by omega)
        linarith
      · have h1 := le_outAt_outSampleFromM hd r ((j : ℝ) * ℓ + δ)
        change (j : ℝ) * ℓ + δ ≤ d.outAt f r (linkCutSample m f ℓ r d j) at h1
        rw [hj.2.2] at h1; linarith
    have hbd := card_cells_Ioc_le hℓ (a := d.outAt f r k - δ) (b := d.outAt f r (k + 1) - δ)
      (by linarith [hΔt_nn k]) J
    have heq : (d.outAt f r (k + 1) - δ) - (d.outAt f r k - δ) = Δt k := by dsimp only [Δt]; ring
    rw [heq] at hbd
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le).trans hbd
  have hwJL_le : ∀ k, wJ k ≤ wL k := fun k => by
    have hsub : JJ_all k ⊆ JL_all k := fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, ⟨hj.2.1.1.1, hj.2.1.2⟩, hj.2.2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le
  -- Tight per-sample gap bounds: `wHint - wH' ≤ ℓ`, `wLint - wL' ≤ 2ℓ`, `wJint - wJ' ≤ 2ℓ`!
  have hdiff_H : ∀ k, wHint k - wH' k ≤ ℓ := fun k => by
    have hsub : JH_int k ⊆ JH_all k := fun j hj => by
      rw [Finset.mem_filter] at hj ⊢; exact ⟨hIco_sub hj.1, hj.2⟩
    have hle : wHint k ≤ wH k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le
    dsimp only [wH']
    rcases le_total (wH k) (Δt k) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hwH_ub k]
  have hwH_lb_of_JL : ∀ k, (JL_int k).Nonempty → Δt k - ℓ ≤ wH k := fun k ⟨j₀, hj₀⟩ => by
    rw [Finset.mem_filter] at hj₀
    have hj₀_ge : (J₀ : ℝ) * ℓ ≤ (j₀ : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hj₀.1).1) hℓ.le
    have hj₀_lt : (j₀ : ℝ) * ℓ < (J₁ : ℝ) * ℓ :=
      mul_lt_mul_of_pos_right (by exact_mod_cast (Finset.mem_Ico.mp hj₀.1).2) hℓ
    have hSk : d ∈ S r k := by
      have h := hj₀.2.1.2.2.2; rw [hj₀.2.2] at h; simpa using h
    have hout_k_lt : d.outAt f r k < (j₀ : ℝ) * ℓ + δ :=
      outAt_lt_of_lt_outSampleFromM hd r ((j₀ : ℝ) * ℓ + δ)
        (show k < linkCutSample m f ℓ r d j₀ by omega)
    have hout_k1_ge : (j₀ : ℝ) * ℓ + δ ≤ d.outAt f r (k + 1) := by
      have := le_outAt_outSampleFromM hd r ((j₀ : ℝ) * ℓ + δ)
      change (j₀ : ℝ) * ℓ + δ ≤ d.outAt f r (linkCutSample m f ℓ r d j₀) at this
      rwa [hj₀.2.2] at this
    have hstep_k : Δt k ≤ Δ₀ := (hd.outAt_succ_sub_bounds r k).2
    have hout_k_ge : (J₀ : ℝ) * ℓ - Δ₀ ≤ d.outAt f r k := by dsimp only [Δt] at hstep_k; linarith
    have hout_k_nn : 0 ≤ d.outAt f r k := by linarith
    have hout_k1_lt : d.outAt f r (k + 1) < (J : ℝ) * ℓ := by dsimp only [Δt] at hstep_k; linarith
    -- Every cell `j < J` with `out(k) < j * ℓ ≤ out(k + 1)` belongs to `JH_all k`!
    have hsub : (Finset.range J).filter (fun j : ℕ => d.outAt f r k < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1))
        ⊆ JH_all k := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      have hcut_eq : hostCutSample m f ℓ r d j = k + 1 := by
        unfold hostCutSample
        have hex : ∃ n, (j : ℝ) * ℓ ≤ d.outAtM f r n :=
          ⟨k + 1, by rw [Draw.outAtM_eq hd]; exact hj.2.2⟩
        unfold outSampleFromM
        rw [dite_eq_left hex]
        refine (Nat.find_eq_iff hex).mpr ⟨by rw [Draw.outAtM_eq hd]; exact hj.2.2, fun n hn => ?_⟩
        rw [Draw.outAtM_eq hd]
        have hn_le : n ≤ k := by omega
        have hmono : d.outAt f r n ≤ d.outAt f r k :=
          (hd.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast hn_le) m.rate_pos.le)
        linarith
      refine ⟨hj.1, ⟨?_, ?_, ?_⟩, hcut_eq⟩
      · rw [Draw.captureAtM_eq hd]; push_cast; linarith
      · rw [Draw.outAtM_eq hd]; linarith
      · rw [hcut_eq]; simpa using hSk
    have hlb := le_card_cells_Ioc hℓ hout_k_nn (by linarith [hΔt_nn k]) hout_k1_lt
    exact hlb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le)
  have hdiff_L : ∀ k, wLint k - wL' k ≤ 2 * ℓ := fun k => by
    by_cases hne : (JL_int k).Nonempty
    · have hsub : JL_int k ⊆ JL_all k := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hIco_sub hj.1, hj.2⟩
      have hle : wLint k ≤ wL k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le
      have hwH'_lb : Δt k - ℓ ≤ wH' k := le_min (hwH_lb_of_JL k hne) (by linarith)
      dsimp only [wL']
      rcases le_total (wL k) (wH' k) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [hwL_ub k]
    · have h0 : wLint k = 0 := by
        dsimp only [wLint]; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; simp
      rw [h0]; linarith [hwL'_nn k]
  have hdiff_J : ∀ k, wJint k - wJ' k ≤ 2 * ℓ := fun k => by
    by_cases hne : (JJ_int k).Nonempty
    · have hsub_L : JJ_int k ⊆ JL_int k := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, ⟨hj.2.1.1.1, hj.2.1.2⟩, hj.2.2⟩
      have hneL : (JL_int k).Nonempty := hne.mono hsub_L
      have hsub : JJ_int k ⊆ JJ_all k := fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hIco_sub hj.1, hj.2⟩
      have hle : wJint k ≤ wJ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le
      have hwH'_lb : Δt k - ℓ ≤ wH' k := le_min (hwH_lb_of_JL k hneL) (by linarith)
      dsimp only [wJ', wL']
      have hwJ_ub : wJ k ≤ Δt k + ℓ := (hwJL_le k).trans (hwL_ub k)
      rcases le_total (wJ k) (min (wL k) (wH' k)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]
        rcases le_total (wL k) (wH' k) with h2 | h2
        · rw [min_eq_left h2]; linarith [hwJL_le k]
        · rw [min_eq_right h2]; linarith
    · have h0 : wJint k = 0 := by
        dsimp only [wJint]; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; simp
      rw [h0]; linarith [hwJ'_nn k]
  -- Pointwise `k`-level inequality!
  have hk_bound : ∀ k ∈ Finset.range K,
      ENNReal.ofReal (wHint k) * v1
          + ENNReal.ofReal (wLint k) * (v2 - v1)
          + ENNReal.ofReal (wJint k) * (v3 - v2)
        ≤ (if d ∈ S r k then
            ENNReal.ofReal (Δt k * min (levelPenalty c m.targetLatency δ (bufAtM m f d r k (G r k d))) C_lvl)
          else 0)
          + ENNReal.ofReal (wH k) * hostCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d))
          + ENNReal.ofReal (wL k) * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d))
          + ENNReal.ofReal (wJ k) * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d))
          + ENNReal.ofReal (5 * ℓ * C_lvl) := by
    intro k _
    -- Step A: replace `wHint, wLint, wJint` by `wH', wL', wJ'` paying `5 * ℓ * C_lvl`.
    have hstepA : ENNReal.ofReal (wHint k) * v1
          + ENNReal.ofReal (wLint k) * (v2 - v1)
          + ENNReal.ofReal (wJint k) * (v3 - v2)
        ≤ ENNReal.ofReal (wH' k) * v1
          + ENNReal.ofReal (wL' k) * (v2 - v1)
          + ENNReal.ofReal (wJ' k) * (v3 - v2)
          + ENNReal.ofReal (5 * ℓ * C_lvl) := by
      have ha1 : ENNReal.ofReal (wHint k) ≤ ENNReal.ofReal (wH' k) + ENNReal.ofReal ℓ := by
        rw [← ENNReal.ofReal_add (hwH'_nn k) hℓ.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [hdiff_H k])
      have ha2 : ENNReal.ofReal (wLint k) ≤ ENNReal.ofReal (wL' k) + ENNReal.ofReal (2 * ℓ) := by
        rw [← ENNReal.ofReal_add (hwL'_nn k) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hdiff_L k])
      have ha3 : ENNReal.ofReal (wJint k) ≤ ENNReal.ofReal (wJ' k) + ENNReal.ofReal (2 * ℓ) := by
        rw [← ENNReal.ofReal_add (hwJ'_nn k) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hdiff_J k])
      have hm1 : ENNReal.ofReal (wHint k) * v1
          ≤ ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl := by
        calc _ ≤ (ENNReal.ofReal (wH' k) + ENNReal.ofReal ℓ) * v1 := mul_le_mul_left ha1 v1
          _ = ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal ℓ * v1 := add_mul _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hv1C _)
      have hm2 : ENNReal.ofReal (wLint k) * (v2 - v1)
          ≤ ENNReal.ofReal (wL' k) * (v2 - v1) + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl := by
        calc _ ≤ (ENNReal.ofReal (wL' k) + ENNReal.ofReal (2 * ℓ)) * (v2 - v1) :=
              mul_le_mul_left ha2 _
          _ = ENNReal.ofReal (wL' k) * (v2 - v1) + ENNReal.ofReal (2 * ℓ) * (v2 - v1) := add_mul _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hv21C _)
      have hm3 : ENNReal.ofReal (wJint k) * (v3 - v2)
          ≤ ENNReal.ofReal (wJ' k) * (v3 - v2) + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl := by
        calc _ ≤ (ENNReal.ofReal (wJ' k) + ENNReal.ofReal (2 * ℓ)) * (v3 - v2) :=
              mul_le_mul_left ha3 _
          _ = ENNReal.ofReal (wJ' k) * (v3 - v2) + ENNReal.ofReal (2 * ℓ) * (v3 - v2) := add_mul _ _ _
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hv32C _)
      have h5 : ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl
            + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl
            + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl
          = ENNReal.ofReal (5 * ℓ * C_lvl) := by
        rw [← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      calc _ ≤ (ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl)
              + (ENNReal.ofReal (wL' k) * (v2 - v1) + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl)
              + (ENNReal.ofReal (wJ' k) * (v3 - v2) + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl) :=
            add_le_add (add_le_add hm1 hm2) hm3
        _ = ENNReal.ofReal (wH' k) * v1 + ENNReal.ofReal (wL' k) * (v2 - v1)
              + ENNReal.ofReal (wJ' k) * (v3 - v2)
              + (ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl
                + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl
                + ENNReal.ofReal (2 * ℓ) * ENNReal.ofReal C_lvl) := by ring
        _ = _ := by rw [h5]
    -- Step B: if `d ∉ S r k`, then `JH_all k = JL_all k = JJ_all k = ∅`, so `wH' = wL' = wJ' = 0`!
    by_cases hSk : d ∈ S r k
    · rw [ite_eq_left hSk]
      set B := bufAtM m f d r k (G r k d)
      have hB0 : 0 ≤ B := bufAtM_nonneg m f d r k (G r k d)
      have htel := telescoping_primal_le
        (Δ := ENNReal.ofReal (Δt k))
        (wH := ENNReal.ofReal (wH' k)) (wL := ENNReal.ofReal (wL' k)) (wJ := ENNReal.ofReal (wJ' k))
        (v1 := v1) (v2 := v2) (v3 := v3)
        (g := ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl))
        (φH := hostCurveDisc m f wM wD u C_cap ℓ M r B)
        (φL := linkSlowCurveDisc m f wM wD u C_cap ℓ M r B)
        (φJ := jitterCurveDisc m f wM wD u C_cap ℓ M r B)
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        hv12 hv23 (iInf₂_le B hB0) (iInf₂_le B hB0) (iInf₂_le B hB0)
      have hmul_g : ENNReal.ofReal (Δt k) * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
          = ENNReal.ofReal (Δt k * min (levelPenalty c m.targetLatency δ B) C_lvl) :=
        (ENNReal.ofReal_mul (hΔt_nn k)).symm
      have hwH_le : ENNReal.ofReal (wH' k) ≤ ENNReal.ofReal (wH k) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have hwL_le : ENNReal.ofReal (wL' k) ≤ ENNReal.ofReal (wL k) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have hwJ_le : ENNReal.ofReal (wJ' k) ≤ ENNReal.ofReal (wJ k) :=
        ENNReal.ofReal_le_ofReal (min_le_left _ _)
      refine hstepA.trans (add_le_add (htel.trans ?_) le_rfl)
      rw [hmul_g]
      gcongr
    · -- `d ∉ S r k` implies `JH_all k = ∅`, so `wH k = 0`, hence `wH' k = wL' k = wJ' k = 0`!
      have hJH0 : JH_all k = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
        rw [Finset.mem_filter] at hj
        have h := hj.2.1.2.2; rw [hj.2.2] at h; exact hSk (by simpa using h)
      have hwH0 : wH k = 0 := by dsimp only [wH]; rw [hJH0]; simp
      have hwH'0 : wH' k = 0 := by dsimp only [wH']; rw [hwH0, min_eq_left (hΔt_nn k)]
      have hwL'0 : wL' k = 0 := by
        dsimp only [wL']; rw [hwH'0, min_eq_right (mul_nonneg (Nat.cast_nonneg _) hℓ.le)]
      have hwJ'0 : wJ' k = 0 := by
        dsimp only [wJ']; rw [hwL'0, min_eq_right (mul_nonneg (Nat.cast_nonneg _) hℓ.le)]
      refine hstepA.trans ?_
      rw [hwH'0, hwL'0, hwJ'0, ENNReal.ofReal_zero, zero_mul, zero_mul, zero_mul,
        zero_add, zero_add, zero_add]
      exact le_add_self
  -- Convert LHS and RHS cell sums to `k`-sums via `hfiber_H` and `hfiber_L` and sum `hk_bound`!
  have hLHS1 : ∑ j ∈ Finset.Ico J₀ J₁, (if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal (wHint k) * v1 := by
    rw [hfiber_H (Finset.Ico J₀ J₁) hIco_sub (fun _ => ENNReal.ofReal ℓ * v1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [wHint, JH_int]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hLHS2 : ∑ j ∈ Finset.Ico J₀ J₁,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v2 - v1) else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal (wLint k) * (v2 - v1) := by
    simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.Ico J₀ J₁) hIco_sub (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ))
      (fun _ => ENNReal.ofReal ℓ * (v2 - v1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [wLint, JL_int]
    simp_rw [Set.mem_inter_iff]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hLHS3 : ∑ j ∈ Finset.Ico J₀ J₁,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal (wJint k) * (v3 - v2) := by
    simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.Ico J₀ J₁) hIco_sub
      (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∈ linkIdleSet m r ((j : ℝ) * ℓ))
      (fun _ => ENNReal.ofReal ℓ * (v3 - v2))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [wJint, JJ_int]
    simp_rw [Set.mem_inter_iff]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS1 : ∑ j ∈ Finset.range J,
        (if d ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal (wH k) * hostCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)) := by
    unfold bufHostAt
    rw [hfiber_H (Finset.range J) (Finset.Subset.refl _)
      (fun k => ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [wH, JH_all]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS2 : ∑ j ∈ Finset.range J,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal (wL k) * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)) := by
    unfold bufLinkAt
    simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.range J) (Finset.Subset.refl _) (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ))
      (fun k => ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [wL, JL_all]
    simp_rw [Set.mem_inter_iff]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hRHS3 : ∑ j ∈ Finset.range J,
        (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal (wJ k) * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)) := by
    unfold bufLinkAt
    simp_rw [Set.mem_inter_iff]
    rw [hfiber_L (Finset.range J) (Finset.Subset.refl _)
      (fun j => d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∈ linkIdleSet m r ((j : ℝ) * ℓ))
      (fun k => ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufAtM m f d r k (G r k d)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [wJ, JJ_all]
    simp_rw [Set.mem_inter_iff]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  dsimp only
  rw [hLHS1, hLHS2, hLHS3, hRHS1, hRHS2, hRHS3]
  have hsum := Finset.sum_le_sum hk_bound
  simp only [Finset.sum_add_distrib] at hsum
  have h5K : ∑ _ ∈ Finset.range K, ENNReal.ofReal (5 * ℓ * C_lvl)
      = ENNReal.ofReal (5 * (K : ℝ) * ℓ * C_lvl) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
    congr 1; ring
  rwa [h5K] at hsum

/-! ## 5. Discrete-to-continuous primal infimum limit and Borel measurability -/

/-- Generic compact-grid limit: for any sequence of antitone curves
`φ_n : ℝ → ℝ≥0∞` converging pointwise to `φ` on `[0, ∞)`, and any `C_lvl`-capped
Lipschitz level cost `g` constant `= C_lvl` for `B ≥ B_M` with `V ≤ C_lvl`,
`⨅ B ≥ 0, (g B + φ B) ≤ liminf_n (⨅ B ≥ 0, (g B + φ_n B))`. -/
theorem liminf_inf_antitone_ge {g : ℝ → ℝ≥0∞} {φ : ℝ → ℝ≥0∞} {φn : ℕ → ℝ → ℝ≥0∞}
    {C_lvl B_M L_g : ℝ} (_hC : 0 ≤ C_lvl) (hBM : 0 ≤ B_M) (hLg : 0 ≤ L_g)
    (hg_tail : ∀ B ≥ B_M, g B = ENNReal.ofReal C_lvl)
    (hg_lip : ∀ B₁ B₂ : ℝ, 0 ≤ B₁ → B₁ ≤ B₂ →
      g B₂ ≤ g B₁ + ENNReal.ofReal (L_g * (B₂ - B₁)))
    (hV_le : (⨅ B ∈ Set.Ici (0 : ℝ), (g B + φ B)) ≤ ENNReal.ofReal C_lvl)
    (hanti : ∀ n, Antitone (φn n))
    (htend : ∀ B ≥ 0, Tendsto (fun n => φn n B) atTop (𝓝 (φ B))) :
    (⨅ B ∈ Set.Ici (0 : ℝ), (g B + φ B))
      ≤ liminf (fun n => ⨅ B ∈ Set.Ici (0 : ℝ), (g B + φn n B)) atTop := by
  set V := ⨅ B ∈ Set.Ici (0 : ℝ), (g B + φ B)
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  have ha_lt_top : a < ⊤ := lt_of_lt_of_le ha (hV_le.trans ENNReal.ofReal_lt_top.le)
  have hV_lt_top : V < ⊤ := lt_of_le_of_lt hV_le ENNReal.ofReal_lt_top
  set δ : ℝ := (V.toReal - a.toReal) / 2
  have hlt : a.toReal < V.toReal := (ENNReal.toReal_lt_toReal ha_lt_top.ne hV_lt_top.ne).mpr ha
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have haδ_lt_V : a + ENNReal.ofReal δ < V := by
    rw [← ENNReal.ofReal_toReal ha_lt_top.ne, ← ENNReal.ofReal_toReal hV_lt_top.ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr
      (by dsimp only [δ]; linarith)
  -- Choose grid count `N ≥ 1` with `L_g * (B_M / N) ≤ δ`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L_g * B_M / δ)
  set N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set h : ℝ := B_M / (N : ℝ)
  have hh0 : 0 ≤ h := div_nonneg hBM hNpos.le
  have hLgh : L_g * h ≤ δ := by
    have h1 : L_g * B_M / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    have h2 : L_g * B_M < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    dsimp only [h]
    rw [← mul_div_assoc, div_le_iff₀ hNpos]
    linarith
  let pt : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) * h
  have hpt0 : ∀ k, 0 ≤ pt k := fun k => mul_nonneg (Nat.cast_nonneg _) hh0
  have hev_k : ∀ k ∈ Finset.range N, ∀ᶠ n in atTop,
      a + ENNReal.ofReal δ < g (pt k) + φn n (pt k) := fun k _ => by
    have hlim : Tendsto (fun n => g (pt k) + φn n (pt k)) atTop (𝓝 (g (pt k) + φ (pt k))) :=
      tendsto_const_nhds.add (htend (pt k) (hpt0 k))
    have hgt : a + ENNReal.ofReal δ < g (pt k) + φ (pt k) :=
      lt_of_lt_of_le haδ_lt_V (iInf₂_le (pt k) (hpt0 k))
    exact hlim.eventually (Ioi_mem_nhds hgt)
  have hev_all : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N,
      a + ENNReal.ofReal δ < g (pt k) + φn n (pt k) :=
    (Finset.eventually_all (Finset.range N)).mpr hev_k
  have hev_inf : ∀ᶠ n in atTop, a ≤ ⨅ B ∈ Set.Ici (0 : ℝ), (g B + φn n B) := by
    filter_upwards [hev_all] with n hn
    refine le_iInf fun B => le_iInf fun hB => ?_
    by_cases hBM_le : B_M ≤ B
    · rw [hg_tail B hBM_le]
      exact (ha.le.trans hV_le).trans le_self_add
    · have hB_lt : B < B_M := not_le.mp hBM_le
      have hBM_pos : 0 < B_M := lt_of_le_of_lt hB hB_lt
      have hh_pos : 0 < h := div_pos hBM_pos hNpos
      set k := min ⌊B / h⌋₊ (N - 1)
      have hk_lt : k < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
      have hB_le_pt : B ≤ pt k := by
        dsimp only [k, pt]
        rcases le_total ⌊B / h⌋₊ (N - 1) with hle | hge
        · rw [min_eq_left hle]
          have h1 : B / h < (⌊B / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (B / h)
          have h2 := (div_lt_iff₀ hh_pos).mp h1
          push_cast; linarith
        · rw [min_eq_right hge]
          have h1 : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN1
          rw [h1]; dsimp only [h]; rw [mul_div_cancel₀ _ hNpos.ne']; exact hB_lt.le
      have hpt_sub : pt k - B ≤ h := by
        have hk_le : (k : ℝ) ≤ B / h :=
          (by exact_mod_cast min_le_left ⌊B / h⌋₊ (N - 1) : (k : ℝ) ≤ (⌊B / h⌋₊ : ℝ)).trans
            (Nat.floor_le (div_nonneg hB hh_pos.le))
        have h1 : (k : ℝ) * h ≤ B := (le_div_iff₀ hh_pos).mp hk_le
        dsimp only [pt]; push_cast; linarith
      have hstep1 : a + ENNReal.ofReal δ < g (pt k) + φn n (pt k) := hn k (Finset.mem_range.mpr hk_lt)
      have hstep2 : g (pt k) ≤ g B + ENNReal.ofReal δ :=
        (hg_lip B (pt k) hB hB_le_pt).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left hpt_sub hLg).trans hLgh)))
      have hstep3 : φn n (pt k) ≤ φn n B := hanti n hB_le_pt
      have hcomb : a + ENNReal.ofReal δ ≤ (g B + φn n B) + ENNReal.ofReal δ := by
        calc a + ENNReal.ofReal δ ≤ g (pt k) + φn n (pt k) := hstep1.le
          _ ≤ (g B + ENNReal.ofReal δ) + φn n B := add_le_add hstep2 hstep3
          _ = (g B + φn n B) + ENNReal.ofReal δ := by ac_rfl
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev_inf

/-- Any raw disturbance curve integral vanishes as `B → +∞` (since `F` is a
probability measure with finite first moment). -/
private theorem tendsto_lintegral_expTruncate_atTop_zero (m : Told H R)
    {wM wD u lam off : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hlam : 0 ≤ lam) (hoff : 0 ≤ off) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hFmean : Integrable (fun x : ℝ => x) F) :
    Tendsto (fun B : ℝ => ∫⁻ L, expTruncate lam (eventStall m wM wD u B off) L ∂F)
      atTop (𝓝 0) := by
  -- Use `tendsto_lintegral_filter_of_dominated_convergence` with dominating bound
  -- `wD + wM * m.rate * max L 0` (which is `F`-integrable)!
  have hbound : ∀ B : ℝ, 0 ≤ B → ∀ L : ℝ,
      expTruncate lam (eventStall m wM wD u B off) L
        ≤ ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ENNReal.ofReal (max L 0) := by
    intro B hB L
    refine (expTruncate_le_self' hlam (eventStall_mono_L m hwM hwD hu1 B off) L).trans ?_
    unfold eventStall
    have h2 := stallSampleCost_le_linear hwM hwD hu1 (eventExcess m u B off L)
    have hex : max (eventExcess m u B off L) 0 ≤ m.rate * max L 0 := by
      refine max_le ?_ (mul_nonneg m.rate_pos.le (le_max_right L 0))
      unfold eventExcess
      have hfactor : (1 - u) * Real.exp (-m.clockTolerance) ≤ 1 := by
        have he : Real.exp (-m.clockTolerance) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [m.clockTolerance_nonneg])
        calc (1 - u) * Real.exp (-m.clockTolerance)
            ≤ 1 * 1 := mul_le_mul (by linarith) he (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      have hL : (1 - u) * Real.exp (-m.clockTolerance) * L ≤ max L 0 := by
        rcases le_or_gt L 0 with hLn | hLp
        · exact (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (sub_pos.mpr hu1).le (Real.exp_pos _).le) hLn).trans (le_max_right L 0)
        · rw [max_eq_left hLp.le]; nlinarith
      have h3 : 0 ≤ Real.exp m.clockTolerance * B + off := by positivity
      have h4 : 0 < 3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance) := by
        have : 0 < 1 - u := sub_pos.mpr hu1; positivity
      nlinarith [m.rate_pos]
    calc ENNReal.ofReal (stallSampleCost wM wD u (eventExcess m u B off L))
        ≤ ENNReal.ofReal (wD + wM * max (eventExcess m u B off L) 0) := ENNReal.ofReal_le_ofReal h2
      _ ≤ ENNReal.ofReal (wD + wM * (m.rate * max L 0)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ENNReal.ofReal (max L 0) := by
          rw [← mul_assoc,
            ENNReal.ofReal_add hwD (mul_nonneg (mul_nonneg hwM m.rate_pos.le) (le_max_right L 0)),
            ENNReal.ofReal_mul (mul_nonneg hwM m.rate_pos.le)]
  have hdom_fin : ∫⁻ L, (ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ENNReal.ofReal (max L 0)) ∂F ≠ ⊤ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hL_fin : ∫⁻ L, ENNReal.ofReal (max L 0) ∂F < ⊤ := by
      have hle : ∀ L : ℝ, ENNReal.ofReal (max L 0) ≤ ‖L‖ₑ := fun L => by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self L) (abs_nonneg L))
      exact lt_of_le_of_lt (lintegral_mono hle) hFmean.2
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL_fin.ne⟩
  have hpt : ∀ L : ℝ, Tendsto (fun B : ℝ => expTruncate lam (eventStall m wM wD u B off) L) atTop (𝓝 0) := by
    intro L
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max (max L 0) 0)] with B hB
    have hB0 : 0 ≤ B := (le_max_right _ _).trans hB
    have hBL : max L 0 ≤ B := (le_max_left _ _).trans hB
    have hvan : ∀ t ≤ L, eventStall m wM wD u B off t = 0 := fun t ht => by
      unfold eventStall stallSampleCost eventExcess
      have hex : m.rate * ((1 - u) * Real.exp (-m.clockTolerance) * t
            - Real.exp m.clockTolerance * B - off)
          - (3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance)) ≤ 0 := by
        have h1 : (1 - u) * Real.exp (-m.clockTolerance) * t ≤ Real.exp m.clockTolerance * B := by
          have he1 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
            Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])
          have h1u : 1 - u ≤ 1 := by linarith
          have hB1 : t ≤ B := ht.trans ((le_max_left L 0).trans hBL)
          rcases le_or_gt t 0 with htn | htp
          · exact (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (sub_pos.mpr hu1).le (Real.exp_pos _).le) htn).trans
              (mul_nonneg (Real.exp_pos _).le hB0)
          · calc (1 - u) * Real.exp (-m.clockTolerance) * t
                ≤ 1 * Real.exp m.clockTolerance * B :=
                  mul_le_mul (mul_le_mul h1u he1 (Real.exp_pos _).le zero_le_one) hB1 htp.le
                    (by positivity)
              _ = _ := by ring
        have h4 : 0 < 3 * (1 - u) + 2 * Real.exp (2 * m.clockTolerance) := by
          have : 0 < 1 - u := sub_pos.mpr hu1; positivity
        nlinarith [m.rate_pos]
      rw [ite_eq_right (not_lt.mpr hex), ENNReal.ofReal_zero]
    symm
    unfold expTruncate
    split_ifs with hL0
    · rfl
    · rw [hvan L le_rfl, mul_zero, zero_add]
      have hz : ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t))
            * eventStall m wM wD u B off t ∂volume
          = ∫⁻ _ in Set.Ioo 0 L, (0 : ℝ≥0∞) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hvan t ht.2.le, mul_zero]
      rw [hz, lintegral_zero]
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := F) (l := atTop)
    (F := fun B L => expTruncate lam (eventStall m wM wD u B off) L)
    (f := fun _ => (0 : ℝ≥0∞))
    (bound := fun L => ENNReal.ofReal wD + ENNReal.ofReal (wM * m.rate) * ENNReal.ofReal (max L 0))
    (Eventually.of_forall fun B => by
      have hg_meas : Measurable (eventStall m wM wD u B off) :=
        (eventStall_mono_L m hwM hwD hu1 B off).measurable
      have hint_meas : Measurable fun L : ℝ =>
          ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t))
            * eventStall m wM wD u B off t ∂volume :=
        (show Monotone _ from fun L₁ L₂ hL =>
          MeasureTheory.lintegral_mono_set (Set.Ioo_subset_Ioo_right hL)).measurable
      have hbody : Measurable fun L : ℝ =>
          ENNReal.ofReal (Real.exp (-lam * L)) * eventStall m wM wD u B off L
            + ∫⁻ t in Set.Ioo 0 L, ENNReal.ofReal (lam * Real.exp (-lam * t))
              * eventStall m wM wD u B off t ∂volume :=
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul hg_meas).add hint_meas
      exact Measurable.ite (measurableSet_Iic (a := (0 : ℝ))) measurable_const hbody)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB; exact Eventually.of_forall (hbound B hB))
    hdom_fin
    (Eventually.of_forall hpt)
  simpa only [lintegral_zero] using hlim

theorem v3Cont_le_cap [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (r : Fin R) (δ : ℝ) :
    v3Cont m f c wM wD u C_lvl r δ ≤ ENNReal.ofReal C_lvl := by
  have hH_lim : Tendsto (hostDisturbanceRaw m f wM wD u r) atTop (𝓝 0) := by
    unfold hostDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact tendsto_const_nhds
    · simp_rw [ite_eq_right hr]
      have _ := f.hostPauseLength_prob m.sender
      have h1 := tendsto_lintegral_expTruncate_atTop_zero m hwM hwD hu0 hu1 (slowRate_nonneg m f r)
        (hostDriftOffset_nonneg m f hu0 r) (f.hostPauseLength_mean m.sender)
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  have hL_lim : Tendsto (linkSlowDisturbanceRaw m f wM wD u r) atTop (𝓝 0) := by
    unfold linkSlowDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact tendsto_const_nhds
    · simp_rw [ite_eq_right hr]
      have _ := f.linkPauseLength_prob m.sender (m.host r)
      have _ := f.outageLength_prob m.sender (m.host r)
      have h1 := tendsto_lintegral_expTruncate_atTop_zero m hwM hwD hu0 hu1 (slowRate_nonneg m f r)
        le_rfl (f.linkPauseLength_mean m.sender (m.host r))
      have h2 := tendsto_lintegral_expTruncate_atTop_zero m hwM hwD hu0 hu1 (slowRate_nonneg m f r)
        le_rfl (f.outageLength_mean m.sender (m.host r))
      have hm1 := ENNReal.Tendsto.const_mul h1
        (a := ENNReal.ofReal (f.linkPauseRate m.sender (m.host r))) (Or.inr ENNReal.ofReal_ne_top)
      have hm2 := ENNReal.Tendsto.const_mul h2
        (a := ENNReal.ofReal (f.outageRate m.sender (m.host r))) (Or.inr ENNReal.ofReal_ne_top)
      simpa using hm1.add hm2
  have hJ_lim : Tendsto (jitterDisturbanceRaw m f wM wD u r) atTop (𝓝 0) := by
    unfold jitterDisturbanceRaw
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]; exact tendsto_const_nhds
    · simp_rw [ite_eq_right hr]
      have _ := f.jitterLaw_prob m.sender (m.host r)
      have h1 := tendsto_lintegral_expTruncate_atTop_zero m hwM hwD hu0 hu1 (allRate_pos m f r).le
        le_rfl (f.jitterLaw_mean m.sender (m.host r))
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  have hsum : Tendsto (fun B => ENNReal.ofReal C_lvl + hostDisturbanceRaw m f wM wD u r B
        + linkSlowDisturbanceRaw m f wM wD u r B + jitterDisturbanceRaw m f wM wD u r B)
      atTop (𝓝 (ENNReal.ofReal C_lvl)) := by
    have h := (((tendsto_const_nhds (x := ENNReal.ofReal C_lvl)).add hH_lim).add hL_lim).add hJ_lim
    simpa only [add_zero] using h
  refine ge_of_tendsto hsum ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
  refine (iInf₂_le B hB).trans ?_
  gcongr
  exact min_le_right _ _

private theorem capped_level_props (c : Weights) (target : ℝ) {C_lvl δ : ℝ}
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ)) :
    ∃ B_M ≥ 0,
      (∀ B ≥ B_M, ENNReal.ofReal (min (levelPenalty c target δ B) C_lvl) = ENNReal.ofReal C_lvl)
      ∧ (∀ B₁ B₂ : ℝ, 0 ≤ B₁ → B₁ ≤ B₂ →
          ENNReal.ofReal (min (levelPenalty c target δ B₂) C_lvl)
            ≤ ENNReal.ofReal (min (levelPenalty c target δ B₁) C_lvl)
              + ENNReal.ofReal (levelLipBound c C_lvl * (B₂ - B₁))) := by
  refine ⟨levelCutoff c target C_lvl 0 0, levelCutoff_nonneg c target C_lvl 0 0, ?_, ?_⟩
  · intro B hB
    have h1 := le_levelPenalty_of_ge_cutoff c target hC zero_lt_one hδ hpos hB
    have hM : 1 < excessMult 0 0 := one_lt_excessMult 0 zero_lt_one
    rw [min_eq_right (by nlinarith)]
  · intro B₁ B₂ hB₁ h12
    have hB₂ : 0 ≤ B₂ := hB₁.trans h12
    have hlip := abs_min_quad_sub_le c target hC (δ + B₁) (δ + B₂)
    rw [max_eq_left (add_nonneg hδ hB₂), max_eq_left (add_nonneg hδ hB₁),
      show (δ + B₂) - (δ + B₁) = B₂ - B₁ by ring, abs_of_nonneg (sub_nonneg.mpr h12)] at hlip
    rw [← ENNReal.ofReal_add (le_min (levelPenalty_nonneg c target hδ hB₁) hC)
      (mul_nonneg (levelLipBound_nonneg c C_lvl) (sub_nonneg.mpr h12))]
    unfold levelPenalty
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hlip).2])

/-- Convergence of `v1Disc`, `v2Disc`, `v3Disc` from below to `v1Cont`, `v2Cont`, `v3Cont`. -/
theorem liminf_v1Disc_ge [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl δ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) :
    v1Cont m f c wM wD u C_lvl r δ
      ≤ liminf (fun n => v1Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r δ) atTop := by
  obtain ⟨B_M, hBM, htail, hlip⟩ := capped_level_props c m.targetLatency hC hδ hpos
  exact liminf_inf_antitone_ge hC hBM (levelLipBound_nonneg c C_lvl) htail hlip
    ((v1Cont_le_v2Cont m f c wM wD u C_lvl r δ).trans
      ((v2Cont_le_v3Cont m f c wM wD u C_lvl r δ).trans
        (v3Cont_le_cap m f c hwM hwD hu0 hu1 r δ)))
    (fun n => hostCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r)
    (fun B _ => tendsto_hostCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B)

theorem liminf_v2Disc_ge [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl δ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) :
    v2Cont m f c wM wD u C_lvl r δ
      ≤ liminf (fun n => v2Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r δ) atTop := by
  obtain ⟨B_M, hBM, htail, hlip⟩ := capped_level_props c m.targetLatency hC hδ hpos
  have hlim := liminf_inf_antitone_ge
    (φ := fun B => hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B)
    (φn := fun n B => hostCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B
      + linkSlowCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
    hC hBM (levelLipBound_nonneg c C_lvl) htail hlip
    (by
      have heq : (⨅ B ∈ Set.Ici (0 : ℝ),
            (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + (hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B)))
          = v2Cont m f c wM wD u C_lvl r δ := by
        unfold v2Cont; congr 1; funext B; congr 1; funext _; rw [add_assoc]
      rw [heq]
      exact (v2Cont_le_v3Cont m f c wM wD u C_lvl r δ).trans (v3Cont_le_cap m f c hwM hwD hu0 hu1 r δ))
    (fun n B₁ B₂ hB => add_le_add
      (hostCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB)
      (linkSlowCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
    (fun B _ => (tendsto_hostCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B).add
      (tendsto_linkSlowCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B))
  simpa only [v2Cont, v2Disc, add_assoc] using hlim

theorem liminf_v3Disc_ge [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl δ : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hC : 0 ≤ C_lvl) (hδ : 0 ≤ δ) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) :
    v3Cont m f c wM wD u C_lvl r δ
      ≤ liminf (fun n => v3Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r δ) atTop := by
  obtain ⟨B_M, hBM, htail, hlip⟩ := capped_level_props c m.targetLatency hC hδ hpos
  have hlim := liminf_inf_antitone_ge
    (φ := fun B => hostDisturbanceRaw m f wM wD u r B
      + linkSlowDisturbanceRaw m f wM wD u r B + jitterDisturbanceRaw m f wM wD u r B)
    (φn := fun n B => hostCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B
      + linkSlowCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B
      + jitterCurveDisc m f wM wD u (C n) (ℓ n) (M n) r B)
    hC hBM (levelLipBound_nonneg c C_lvl) htail hlip
    (by
      have heq : (⨅ B ∈ Set.Ici (0 : ℝ),
            (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + (hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B
                + jitterDisturbanceRaw m f wM wD u r B)))
          = v3Cont m f c wM wD u C_lvl r δ := by
        unfold v3Cont; congr 1; funext B; congr 1; funext _; ac_rfl
      rw [heq]
      exact v3Cont_le_cap m f c hwM hwD hu0 hu1 r δ)
    (fun n B₁ B₂ hB => add_le_add
      (add_le_add (hostCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB)
        (linkSlowCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
      (jitterCurveDisc_antitone m f hwM hwD hu1 (C n) (ℓ n) (M n) r hB))
    (fun B _ => ((tendsto_hostCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B).add
      (tendsto_linkSlowCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B)).add
      (tendsto_jitterCurveDisc m f hwM hwD hu1 hℓ0 hℓ_lim hRM_lim hC_lim r B))
  simpa only [v3Cont, v3Disc, add_assoc] using hlim

/-- When `v3Uncapped ≤ C_lvl`, the `C_lvl` cap disappears completely from
`v1Cont`, `v2Cont`, and `v3Cont`. -/
theorem v1Cont_eq_v1Uncapped_of_le [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl δ : ℝ} {r : Fin R} (h1 : v1Uncapped m f c wM wD u r δ ≤ ENNReal.ofReal C_lvl) :
    v1Cont m f c wM wD u C_lvl r δ = v1Uncapped m f c wM wD u r δ := by
  apply le_antisymm
  · refine iInf_mono fun B => iInf_mono fun _ => add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl
  · refine le_iInf fun B => le_iInf fun hB => ?_
    rcases le_total (levelPenalty c m.targetLatency δ B) C_lvl with hle | hge
    · rw [min_eq_left hle]; exact iInf₂_le B hB
    · rw [min_eq_right hge]; exact h1.trans le_self_add

theorem v2Cont_eq_v2Uncapped_of_le [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl δ : ℝ} {r : Fin R} (h2 : v2Uncapped m f c wM wD u r δ ≤ ENNReal.ofReal C_lvl) :
    v2Cont m f c wM wD u C_lvl r δ = v2Uncapped m f c wM wD u r δ := by
  apply le_antisymm
  · refine iInf_mono fun B => iInf_mono fun _ =>
      add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl) le_rfl
  · refine le_iInf fun B => le_iInf fun hB => ?_
    rcases le_total (levelPenalty c m.targetLatency δ B) C_lvl with hle | hge
    · rw [min_eq_left hle]; exact iInf₂_le B hB
    · rw [min_eq_right hge]; exact h2.trans (le_self_add.trans le_self_add)

theorem v3Cont_eq_v3Uncapped_of_le [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl δ : ℝ} {r : Fin R} (h3 : v3Uncapped m f c wM wD u r δ ≤ ENNReal.ofReal C_lvl) :
    v3Cont m f c wM wD u C_lvl r δ = v3Uncapped m f c wM wD u r δ := by
  apply le_antisymm
  · refine iInf_mono fun B => iInf_mono fun _ =>
      add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl) le_rfl) le_rfl
  · refine le_iInf fun B => le_iInf fun hB => ?_
    rcases le_total (levelPenalty c m.targetLatency δ B) C_lvl with hle | hge
    · rw [min_eq_left hle]; exact iInf₂_le B hB
    · rw [min_eq_right hge]; exact h3.trans (le_self_add.trans (le_self_add.trans le_self_add))

/-- Borel measurability of `δ ↦ ⨅ B ≥ 0, (ENNReal.ofReal (min (levelPenalty δ B) C_lvl) + φ B)`
for any `φ : ℝ → ℝ≥0∞` (via upper semicontinuity of an infimum of continuous functions!). -/
private theorem measurable_iInf_levelPenalty (c : Weights) (target C_lvl : ℝ) (φ : ℝ → ℝ≥0∞) :
    Measurable fun δ : ℝ =>
      ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c target δ B) C_lvl) + φ B) := by
  have husc : UpperSemicontinuous fun δ : ℝ =>
      ⨅ B ∈ Set.Ici (0 : ℝ), (ENNReal.ofReal (min (levelPenalty c target δ B) C_lvl) + φ B) := by
    refine upperSemicontinuous_iInf fun B => upperSemicontinuous_iInf fun _ => ?_
    refine Continuous.upperSemicontinuous ?_
    unfold levelPenalty
    exact (ENNReal.continuous_ofReal.comp (by fun_prop)).add continuous_const
  exact husc.measurable

theorem measurable_v1Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) :
    Measurable (v1Disc m f c wM wD u C_cap C_lvl ℓ M r) :=
  measurable_iInf_levelPenalty c m.targetLatency C_lvl _

theorem measurable_v2Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) :
    Measurable (v2Disc m f c wM wD u C_cap C_lvl ℓ M r) := by
  have heq : v2Disc m f c wM wD u C_cap C_lvl ℓ M r
      = fun δ => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + (hostCurveDisc m f wM wD u C_cap ℓ M r B + linkSlowCurveDisc m f wM wD u C_cap ℓ M r B)) := by
    funext δ; unfold v2Disc; congr 1; funext B; congr 1; funext _; rw [add_assoc]
  rw [heq]
  exact measurable_iInf_levelPenalty c m.targetLatency C_lvl _

theorem measurable_v3Disc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) :
    Measurable (v3Disc m f c wM wD u C_cap C_lvl ℓ M r) := by
  have heq : v3Disc m f c wM wD u C_cap C_lvl ℓ M r
      = fun δ => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + (hostCurveDisc m f wM wD u C_cap ℓ M r B
              + (linkSlowCurveDisc m f wM wD u C_cap ℓ M r B + jitterCurveDisc m f wM wD u C_cap ℓ M r B))) := by
    funext δ; unfold v3Disc; congr 1; funext B; congr 1; funext _; ac_rfl
  rw [heq]
  exact measurable_iInf_levelPenalty c m.targetLatency C_lvl _

theorem measurable_v1Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) :
    Measurable (v1Cont m f c wM wD u C_lvl r) :=
  measurable_iInf_levelPenalty c m.targetLatency C_lvl _

theorem measurable_v2Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) :
    Measurable (v2Cont m f c wM wD u C_lvl r) := by
  have heq : v2Cont m f c wM wD u C_lvl r
      = fun δ => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + (hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B)) := by
    funext δ; unfold v2Cont; congr 1; funext B; congr 1; funext _; rw [add_assoc]
  rw [heq]
  exact measurable_iInf_levelPenalty c m.targetLatency C_lvl _

theorem measurable_v3Cont [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) :
    Measurable (v3Cont m f c wM wD u C_lvl r) := by
  have heq : v3Cont m f c wM wD u C_lvl r
      = fun δ => ⨅ B ∈ Set.Ici (0 : ℝ),
          (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + (hostDisturbanceRaw m f wM wD u r B
              + (linkSlowDisturbanceRaw m f wM wD u r B + jitterDisturbanceRaw m f wM wD u r B))) := by
    funext δ; unfold v3Cont; congr 1; funext B; congr 1; funext _; ac_rfl
  rw [heq]
  exact measurable_iInf_levelPenalty c m.targetLatency C_lvl _

end Unisono.Spec.StreamingWorld


