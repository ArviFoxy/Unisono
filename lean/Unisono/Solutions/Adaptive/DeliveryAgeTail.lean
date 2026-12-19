/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ForwardDeliveryGaps

/-!
# Capture-Reference Staleness Tails, Ergodic `HasHybridRate` Combinators, and Generic Play Bounds

Continues `ForwardDeliveryTail`:

* **Section 3.4 — Capture-Reference Staleness Tails:** sample-level and frame-level measurable
  dominators (`firstCapBlockGe`, `refAgeDom`, `frameUpperBlock`, `frameAgeSlack`,
  `refAgeFrameDom`, `refAgeFrameDomReal`), and their uniform exponential tails (including
  `ClusteredBurstLaw` links).
* **Section 4 — Shift-Ergodic & `L²`-Ergodic `HasHybridRate` Combinators:** lifts `limsup`
  index-average bounds, `L`-spaced negatively-correlated and independent `[0, 1]` sequences, and
  `shiftNat`-covariant observables into `HasHybridRate` on `accruedFrames` and `accruedOutputs`.
* **Section 5 — Generic Step-Bounded Missed-Sample & Discontinuity Bounds:** pathwise bounds
  (`missedAt_eq_zero_of_step_le`, `discontinuityAt_eq_one_iff_of_step_le`,
  `missedAt_le_of_muted_and_resume`, `sum_missedAt_le_of_muted_and_resume`) for any monotone
  step-bounded playback.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

section DeliveryAgeTailSection

variable {H : Type} {R : ℕ}

/-! ### 3.4 Sample-Level and Frame-Level Capture-Reference Staleness Dominators & Tails -/

/-- First capture block `b` whose first frame's measurable capture time reaches `target`
(or `0` if none exists). Depends solely on the oscillator parts `oscParts H R`. -/
def firstCapBlockGe (m : Told H R) (f : Member m) (target : Time) (d : Draw H R) : ℕ := by
  classical
  let bs := m.devBlockSize none
  exact if h : ∃ b : ℕ, target ≤ d.captureAtM f (b * bs) then Nat.find h else 0

/-- Joint measurability of `firstCapBlockGe` in `(target, d)`. -/
theorem measurable_firstCapBlockGe {α : Type*} [MeasurableSpace α]
    (m : Told H R) (f : Member m) {target : α → Time} {d : α → Draw H R}
    (ht : Measurable target) (hd : Measurable d) :
    Measurable fun a => firstCapBlockGe m f (target a) (d a) := by
  set bs := m.devBlockSize none
  have hcap : ∀ b : ℕ, Measurable fun a => (d a).captureAtM f (b * bs) := fun b =>
    (measurable_captureAtM f (b * bs)).comp hd
  refine measurable_to_countable' fun n => ?_
  have hex_m : MeasurableSet {a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)} := by
    have heq : {a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)}
        = ⋃ b : ℕ, {a | target a ≤ (d a).captureAtM f (b * bs)} := by
      ext a; simp
    rw [heq]
    exact MeasurableSet.iUnion fun b => measurableSet_le ht (hcap b)
  have hpre : (fun a => firstCapBlockGe m f (target a) (d a)) ⁻¹' {n}
      = ({a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)}
          ∩ {a | target a ≤ (d a).captureAtM f (n * bs)}
          ∩ ⋂ k ∈ Finset.range n, {a | ¬ (target a ≤ (d a).captureAtM f (k * bs))})
        ∪ ({a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)}ᶜ ∩ {a | 0 = n}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, firstCapBlockGe]
    by_cases hex : ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)
    · rw [dite_eq_left hex]
      simp only [hex, not_true_eq_false, false_and, or_false, true_and]
      rw [Nat.find_eq_iff]
    · rw [dite_eq_right hex]
      simp [hex]
  rw [hpre]
  refine ((hex_m.inter (measurableSet_le ht (hcap n))).inter
    (Finset.measurableSet_biInter _ fun k _ => (measurableSet_le ht (hcap k)).compl)).union
    (hex_m.compl.inter ?_)
  by_cases hn : 0 = n
  · have : {a : α | 0 = n} = Set.univ := by ext a; simp [hn]
    rw [this]; exact MeasurableSet.univ
  · have : {a : α | 0 = n} = ∅ := by ext a; simp [hn]
    rw [this]; exact MeasurableSet.empty

private theorem drawOfSubsetParts_firstCapBlockGe [DecidableEq H]
    (m : Told H R) (f : Member m) (target : Time) (d : Draw H R) :
    firstCapBlockGe m f target
      (drawOfSubsetParts (oscParts H R)
        fun p => d.part (GenerativeWorld.refOrientation H) p.1)
      = firstCapBlockGe m f target d := by
  have hcap : ∀ b : ℕ,
      (drawOfSubsetParts (oscParts H R)
        fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
          (b * m.devBlockSize none)
      = d.captureAtM f (b * m.devBlockSize none) := fun b =>
    drawOfSubsetParts_captureAtM f Set.Subset.rfl d _
  unfold firstCapBlockGe
  dsimp only
  by_cases hex : ∃ b : ℕ, target ≤ d.captureAtM f (b * m.devBlockSize none)
  · have hex' : ∃ b : ℕ, target ≤
        (drawOfSubsetParts (oscParts H R)
          fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
            (b * m.devBlockSize none) := by
      obtain ⟨b, hb⟩ := hex; exact ⟨b, by rw [hcap b]; exact hb⟩
    rw [dite_eq_left hex', dite_eq_left hex]
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' hex' (by rw [hcap]; exact Nat.find_spec hex)
    · exact Nat.find_min' hex (by rw [← hcap]; exact Nat.find_spec hex')
  · have hex' : ¬ ∃ b : ℕ, target ≤
        (drawOfSubsetParts (oscParts H R)
          fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
            (b * m.devBlockSize none) := by
      rintro ⟨b, hb⟩; rw [hcap b] at hb; exact hex ⟨b, hb⟩
    rw [dite_eq_right hex', dite_eq_right hex]

/-- Deterministic specification of `firstCapBlockGe` on every regular shaped draw. -/
theorem firstCapBlockGe_spec {m : Told H R} {f : Member m} {d : Draw H R}
    (hreg : d.Regular f) (hsh : d.Shaped f) (target : Time) :
    let bs := m.devBlockSize none
    let b₀ := firstCapBlockGe m f target d
    target ≤ d.captureAtM f (b₀ * bs)
      ∧ (1 ≤ b₀ → d.captureAtM f ((b₀ - 1) * bs) < target
          ∧ d.captureAtM f ((b₀ + 1) * bs - 1) < target + 2 * capBlockSpanHi m) := by
  classical
  set bs := m.devBlockSize none
  have hlo_pos : 0 < capBlockSpanLo m := capBlockSpanLo_pos m
  have hex : ∃ b : ℕ, target ≤ d.captureAtM f (b * bs) := by
    obtain ⟨b, hb⟩ := exists_nat_gt ((target - d.captureAtM f 0) / capBlockSpanLo m)
    refine ⟨b, ?_⟩
    have hbb := (captureAtM_block_bounds hreg hsh (Nat.zero_le b)).1
    simp only [Nat.sub_zero, zero_mul] at hbb
    have hmul : target - d.captureAtM f 0 < (b : ℝ) * capBlockSpanLo m :=
      (div_lt_iff₀ hlo_pos).mp hb
    linarith
  have hb₀_eq : firstCapBlockGe m f target d = Nat.find hex := by
    unfold firstCapBlockGe; exact dite_eq_left hex
  dsimp only
  rw [hb₀_eq]
  refine ⟨Nat.find_spec hex, fun hge1 => ?_⟩
  have hprev : d.captureAtM f ((Nat.find hex - 1) * bs) < target :=
    not_le.mp (Nat.find_min hex (by omega))
  refine ⟨hprev, ?_⟩
  have hbs : 1 ≤ bs := m.devBlockSize_pos none
  have hle_idx : (Nat.find hex - 1) * bs ≤ (Nat.find hex + 1) * bs - 1 := by
    have h1 : (Nat.find hex - 1) * bs + 2 * bs = (Nat.find hex + 1) * bs := by
      have : Nat.find hex - 1 + 2 = Nat.find hex + 1 := by omega
      rw [← Nat.add_mul, this]
    omega
  have hdiff_idx : (Nat.find hex + 1) * bs - 1 - (Nat.find hex - 1) * bs ≤ 2 * bs := by
    have h1 : (Nat.find hex - 1) * bs + 2 * bs = (Nat.find hex + 1) * bs := by
      have : Nat.find hex - 1 + 2 = Nat.find hex + 1 := by omega
      rw [← Nat.add_mul, this]
    omega
  have hsub := (captureAt_sub_bounds hreg hsh hle_idx).2
  rw [Draw.captureAtM_eq hreg]
  have hcast : (((Nat.find hex + 1) * bs - 1 - (Nat.find hex - 1) * bs : ℕ) : ℝ)
      ≤ ((2 * bs : ℕ) : ℝ) := by exact_mod_cast hdiff_idx
  have hspan : ((2 * bs : ℕ) : ℝ) / m.rate * Real.exp m.clockTolerance
      = 2 * capBlockSpanHi m := by
    unfold capBlockSpanHi; push_cast; ring
  have hle_hi : d.captureAt f ((Nat.find hex + 1) * bs - 1)
      - d.captureAt f ((Nat.find hex - 1) * bs) ≤ 2 * capBlockSpanHi m := by
    refine hsub.trans ?_
    rw [← hspan]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcast m.rate_pos.le) (Real.exp_pos _).le
  rw [Draw.captureAtM_eq hreg] at hprev
  linarith

/-- Per-block sample-level candidate staleness bound at speaker `r`, output sample `k`,
and capture block `b`. -/
def refAgeCand [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) (b : ℕ) : ℝ :=
  match capBlockDelivAtM m f r Q b d with
  | some t_deliv =>
      if t_deliv < d.outAtM f r k - spkAskGap m r then
        max 0 (d.outAtM f r k - d.captureAtM f (b * m.devBlockSize none))
      else
        max 0 (d.outAtM f r k - d.captureAtM f 0)
  | none => max 0 (d.outAtM f r k - d.captureAtM f 0)

/-- **Draw-level measurable nonneg dominating random variable (`refAgeDom : ℝ`)**
for the sample-level capture-reference staleness `(w.speaker r).out k - w.source.capture rf`. -/
def refAgeDom [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) : ℝ :=
  ⨅ b : ℕ, refAgeCand m f r Q k d b

/-- Nonnegativity of `refAgeCand`. -/
theorem refAgeCand_nonneg [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) (b : ℕ) :
    0 ≤ refAgeCand m f r Q k d b := by
  unfold refAgeCand
  cases capBlockDelivAtM m f r Q b d with
  | none => exact le_max_left 0 _
  | some t_deliv => dsimp only; split_ifs <;> exact le_max_left 0 _

/-- Nonnegativity of `refAgeDom`. -/
theorem refAgeDom_nonneg [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) :
    0 ≤ refAgeDom m f r Q k d :=
  le_ciInf fun b => refAgeCand_nonneg m f r Q k d b

/-- Measurability of `refAgeDom` on `Draw H R` for deterministic `Q : ℕ → ℕ`. -/
theorem measurable_refAgeDom [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) :
    Measurable fun d : Draw H R => refAgeDom m f r Q k d := by
  let _ : MeasurableSpace (Option Time) := RunMeasurable.instMeasurableSpaceOption
  have hout : Measurable fun d : Draw H R => d.outAtM f r k := measurable_outAtM f r k
  have hbase : Measurable fun d : Draw H R => max 0 (d.outAtM f r k - d.captureAtM f 0) :=
    measurable_const.max (hout.sub (measurable_captureAtM f 0))
  refine Measurable.iInf fun b => ?_
  have hcand : Measurable fun d : Draw H R =>
      max 0 (d.outAtM f r k - d.captureAtM f (b * m.devBlockSize none)) :=
    measurable_const.max (hout.sub (measurable_captureAtM f (b * m.devBlockSize none)))
  have heq : (fun d : Draw H R => refAgeCand m f r Q k d b)
      = fun d => (capBlockDelivAtM m f r Q b d).elim
          (max 0 (d.outAtM f r k - d.captureAtM f 0))
          (fun t => if t < d.outAtM f r k - spkAskGap m r then
              max 0 (d.outAtM f r k - d.captureAtM f (b * m.devBlockSize none))
            else max 0 (d.outAtM f r k - d.captureAtM f 0)) := by
    funext d; unfold refAgeCand; cases capBlockDelivAtM m f r Q b d <;> rfl
  rw [heq]
  have hsome : Measurable fun p : Draw H R × Time =>
      if p.2 < p.1.outAtM f r k - spkAskGap m r then
        max 0 (p.1.outAtM f r k - p.1.captureAtM f (b * m.devBlockSize none))
      else max 0 (p.1.outAtM f r k - p.1.captureAtM f 0) :=
    Measurable.ite
      (measurableSet_lt measurable_snd ((hout.comp measurable_fst).sub measurable_const))
      (hcand.comp measurable_fst) (hbase.comp measurable_fst)
  exact RunMeasurable.measurable_option_elim hbase hsome (measurable_capBlockDelivAtM f r Q b)

/-- Deterministic upper capture-block index `b_n` strictly exceeding every reference frame
that can appear when a playback with grid latency bound `maxGridLat` covers frame `n`. -/
def frameUpperBlock (m : Told H R) (maxGridLat : ℝ) (n : ℕ) : ℕ :=
  (n + Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))) / m.devBlockSize none + 1

/-- Deterministic slack added to `forwardDeliveryLag` at `frameUpperBlock m maxGridLat n` to
dominate the capture-reference staleness of every output sample covering frame `n`. -/
def frameAgeSlack (m : Told H R) (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) : ℝ :=
  spkAskGap m r
    + ((Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))
        + 3 * m.devBlockSize none + lookahead.val + 2 : ℕ) : ℝ)
      * (Real.exp m.clockTolerance / m.rate)

/-- Nonnegativity of `frameAgeSlack`. -/
theorem frameAgeSlack_nonneg (m : Told H R) (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) :
    0 ≤ frameAgeSlack m maxGridLat lookahead r := by
  unfold frameAgeSlack
  exact add_nonneg (spkAskGap_nonneg m r)
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le m.rate_pos.le))

/-- **Frame-level measurable `ℝ≥0∞` dominating random variable (`refAgeFrameDom`)**
depending ONLY on `(m, f, maxGridLat, lookahead, r, Q, n, d)` — completely independent of the
covering output sample index `k` and of the playout trajectory `plays`. -/
def refAgeFrameDom [DecidableEq H] (m : Told H R) (f : Member m) (maxGridLat : ℝ) (lookahead : ℕ+)
    (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  forwardDeliveryLag m f r Q (frameUpperBlock m maxGridLat n) d
    + ENNReal.ofReal (frameAgeSlack m maxGridLat lookahead r)

/-- Real-valued version of `refAgeFrameDom` (`refAgeFrameDomReal : ℝ`), nonneg and matching
`refAgeFrameDom` whenever `forwardDeliveryLag ≠ ⊤` (which holds almost surely for all `n`). -/
def refAgeFrameDomReal [DecidableEq H] (m : Told H R) (f : Member m) (maxGridLat : ℝ)
    (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) (d : Draw H R) : ℝ :=
  (forwardDeliveryLag m f r Q (frameUpperBlock m maxGridLat n) d).toReal
    + frameAgeSlack m maxGridLat lookahead r

/-- Nonnegativity of `refAgeFrameDomReal`. -/
theorem refAgeFrameDomReal_nonneg [DecidableEq H] (m : Told H R) (f : Member m)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) (d : Draw H R) :
    0 ≤ refAgeFrameDomReal m f maxGridLat lookahead r Q n d :=
  add_nonneg ENNReal.toReal_nonneg (frameAgeSlack_nonneg m maxGridLat lookahead r)

/-- Measurability of `refAgeFrameDom` on `Draw H R`. -/
theorem measurable_refAgeFrameDom [DecidableEq H] (m : Told H R) (f : Member m)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) :
    Measurable fun d : Draw H R => refAgeFrameDom m f maxGridLat lookahead r Q n d :=
  (measurable_forwardDeliveryLag f r Q (frameUpperBlock m maxGridLat n)).add measurable_const

/-- Measurability of `refAgeFrameDomReal` on `Draw H R`. -/
theorem measurable_refAgeFrameDomReal [DecidableEq H] (m : Told H R) (f : Member m)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) :
    Measurable fun d : Draw H R => refAgeFrameDomReal m f maxGridLat lookahead r Q n d :=
  (ENNReal.measurable_toReal.comp
    (measurable_forwardDeliveryLag f r Q (frameUpperBlock m maxGridLat n))).add measurable_const

/-- **Uniform exponential tail of sample-level `refAgeDom`
(`streaming_refAgeDom_expTail`):**
under `Prior m f P D`, `MemberSubExp`, `MemberStable`, `JitterSubExp`, and capture-device
jitter `SubExpLaw`, for any speaker `r` (colocated or remote) and any predictable strictly
increasing message-index sequence `Q`, there exist `C, α > 0` such that uniformly for ALL
`k : ℕ` and ALL `t : ℝ`,
`P {ω | t < refAgeDom m f r (Q · ω) k (D ω)} ≤ ENNReal.ofReal (C * Real.exp (-α * t))`. -/
theorem streaming_refAgeDom_expTail [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (k : ℕ) (t : ℝ),
        P {ω | t < refAgeDom m f r (fun b => Q b ω) k (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  obtain ⟨C₀, α, hC₀, hα, hfwd⟩ :=
    streaming_forward_delivery_exp_tail_kept hD hsub hst hsubS hstS hsubC hstC hjit hdev r
      hQ hbuf
  set c_shift : ℝ := 2 * capBlockSpanHi m + spkAskGap m r + 1
  have hcs_pos : 0 < c_shift := by
    have h1 := capBlockSpanHi_pos m
    have h2 := spkAskGap_nonneg m r
    linarith
  set C : ℝ := max C₀ 1 * Real.exp (α * c_shift)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)) (Real.exp_pos _)
  refine ⟨C, α, hC_pos, hα, fun k t => ?_⟩
  by_cases ht : t ≤ c_shift
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-α * t) := by
      have hge1 : 1 ≤ max C₀ 1 := le_max_right C₀ 1
      have hexp : 1 ≤ Real.exp (α * c_shift) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      show 1 ≤ max C₀ 1 * Real.exp (α * c_shift) * Real.exp (-α * t)
      rw [mul_assoc]; nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := ENNReal.ofReal_le_ofReal h1
  push Not at ht
  let φ : ((p : oscParts H R) → p.1.Val) → ℕ := fun vv =>
    firstCapBlockGe m f ((drawOfSubsetParts (oscParts H R) vv).outAtM f r k - t)
      (drawOfSubsetParts (oscParts H R) vv)
  have hφ : Measurable φ :=
    measurable_firstCapBlockGe m f
      (((measurable_outAtM f r k).comp (measurable_drawOfSubsetParts _)).sub measurable_const)
      (measurable_drawOfSubsetParts _)
  have hcov : ({ω | t < refAgeDom m f r (fun b => Q b ω) k (D ω)} : Set Ω)
      ≤ᵐ[P] {ω | ENNReal.ofReal (t - c_shift) <
        forwardDeliveryLag m f r (fun b => Q b ω)
          (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)} := by
    filter_upwards [hD.ae_regular] with ω hreg hlt
    have hsh := hD.shaped ω
    set d := D ω
    set bs := m.devBlockSize none
    set target := d.outAtM f r k - t
    have hφ_eq : φ (fun p => d.part (GenerativeWorld.refOrientation H) p.1)
        = firstCapBlockGe m f target d := by
      dsimp only [φ]
      rw [drawOfSubsetParts_outAtM f Set.Subset.rfl d r k]
      exact drawOfSubsetParts_firstCapBlockGe m f target d
    rw [hφ_eq]
    set b₀ := firstCapBlockGe m f target d
    have hspec := firstCapBlockGe_spec hreg hsh target
    have hb₀_pos : 1 ≤ b₀ := by
      by_contra h0
      have hb0 : b₀ = 0 := by omega
      have hcap0 : target ≤ d.captureAtM f 0 := by
        have h1 : target ≤ d.captureAtM f (b₀ * bs) := hspec.1
        rwa [hb0, zero_mul] at h1
      have hdom0 : refAgeDom m f r (fun b => Q b ω) k d
          ≤ refAgeCand m f r (fun b => Q b ω) k d 0 :=
        ciInf_le ⟨0, fun _ ⟨b, hb⟩ => hb ▸ refAgeCand_nonneg m f r (fun b => Q b ω) k d b⟩ 0
      have hcand0 : refAgeCand m f r (fun b => Q b ω) k d 0 ≤ t := by
        unfold refAgeCand
        cases capBlockDelivAtM m f r (fun b => Q b ω) 0 d with
        | none => exact max_le (by linarith) (by linarith)
        | some td =>
            dsimp only
            split_ifs
            · simp only [zero_mul]; exact max_le (by linarith) (by linarith)
            · exact max_le (by linarith) (by linarith)
      linarith
    have hend_lt : d.captureAtM f ((b₀ + 1) * bs - 1) < target + 2 * capBlockSpanHi m :=
      (hspec.2 hb₀_pos).2
    have hlag_ge : ENNReal.ofReal (t - c_shift + 1)
        ≤ forwardDeliveryLag m f r (fun b => Q b ω) b₀ d := by
      unfold forwardDeliveryLag
      refine le_iInf fun ⟨b, hb_ge⟩ => ?_
      cases hcd : capBlockDelivAtM m f r (fun b => Q b ω) b d with
      | none => exact le_top
      | some t_deliv =>
          dsimp only
          have ht_ge : d.outAtM f r k - spkAskGap m r ≤ t_deliv := by
            by_contra hlt_d
            push Not at hlt_d
            have hdom_b : refAgeDom m f r (fun b => Q b ω) k d
                ≤ refAgeCand m f r (fun b => Q b ω) k d b :=
              ciInf_le ⟨0, fun _ ⟨b', hb'⟩ =>
                hb' ▸ refAgeCand_nonneg m f r (fun b => Q b ω) k d b'⟩ b
            have hcap_b : target ≤ d.captureAtM f (b * bs) := by
              have hmono := (captureAtM_block_bounds hreg hsh hb_ge).1
              have hnn : 0 ≤ ((b - b₀ : ℕ) : ℝ) * capBlockSpanLo m :=
                mul_nonneg (Nat.cast_nonneg _) (capBlockSpanLo_pos m).le
              linarith [hspec.1]
            have hcand_b : refAgeCand m f r (fun b => Q b ω) k d b ≤ t := by
              unfold refAgeCand; rw [hcd]; dsimp only
              rw [ite_eq_left hlt_d]
              exact max_le (by linarith) (by linarith)
            linarith
          exact ENNReal.ofReal_le_ofReal (by dsimp only [c_shift, target] at *; linarith)
    have hstrict : ENNReal.ofReal (t - c_shift) < ENNReal.ofReal (t - c_shift + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact lt_of_lt_of_le hstrict hlag_ge
  refine (measure_mono_ae hcov).trans ((hfwd φ hφ (t - c_shift)).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hleC : C₀ ≤ max C₀ 1 := le_max_left C₀ 1
  have hexp : Real.exp (-α * (t - c_shift)) = Real.exp (α * c_shift) * Real.exp (-α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  show C₀ * (Real.exp (α * c_shift) * Real.exp (-α * t))
    ≤ max C₀ 1 * Real.exp (α * c_shift) * Real.exp (-α * t)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hleC (by positivity)

/-- Deterministic-index specialization of `streaming_refAgeDom_expTail`. -/
theorem streaming_refAgeDom_expTail_det [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1))
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (k : ℕ) (t : ℝ),
        P {ω | t < refAgeDom m f r Q k (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeDom_expTail hD hsub hst hsubS hstS hsubC hstC hjit hdev r
    (Q := fun b _ => Q b) (fun _ => KeptNumbers.of_predictable hD.split_swap
      (fun b => isPredictable_const _ _ (Q b)) (fun b _ => hQ_mono b)) hbuf

/-- **Uniform exponential tail of frame-level `refAgeFrameDom`
(`streaming_refAgeFrameDom_expTail`):**
uniform in BOTH frame index `n : ℕ` and threshold `t : ℝ`. -/
theorem streaming_refAgeFrameDom_expTail [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | ENNReal.ofReal t
            < refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  obtain ⟨C₀, α, hC₀, hα, hfwd⟩ :=
    streaming_forward_delivery_exp_tail_kept hD hsub hst hsubS hstS hsubC hstC hjit hdev r
      hQ hbuf
  set s₀ : ℝ := frameAgeSlack m maxGridLat lookahead r
  have hs₀ : 0 ≤ s₀ := frameAgeSlack_nonneg m maxGridLat lookahead r
  set C : ℝ := max C₀ 1 * Real.exp (α * s₀)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)) (Real.exp_pos _)
  refine ⟨C, α, hC_pos, hα, fun n t => ?_⟩
  by_cases ht : t ≤ s₀
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-α * t) := by
      have hge1 : 1 ≤ max C₀ 1 := le_max_right C₀ 1
      have hexp : 1 ≤ Real.exp (α * s₀) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      show 1 ≤ max C₀ 1 * Real.exp (α * s₀) * Real.exp (-α * t)
      rw [mul_assoc]; nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := ENNReal.ofReal_le_ofReal h1
  push Not at ht
  have hsub_ev : {ω | ENNReal.ofReal t
        < refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)}
      ⊆ {ω | ENNReal.ofReal (t - s₀) <
          forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)} := by
    intro ω hω
    change ENNReal.ofReal t < refAgeFrameDom m f maxGridLat lookahead r
      (fun b => Q b ω) n (D ω) at hω
    change ENNReal.ofReal (t - s₀) <
      forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)
    unfold refAgeFrameDom at hω
    have heq : ENNReal.ofReal t = ENNReal.ofReal (t - s₀) + ENNReal.ofReal s₀ := by
      rw [← ENNReal.ofReal_add (by linarith) hs₀]; ring_nf
    rw [heq] at hω
    exact lt_of_add_lt_add_right hω
  refine (measure_mono hsub_ev).trans
    ((hfwd (fun _ => frameUpperBlock m maxGridLat n) measurable_const (t - s₀)).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hleC : C₀ ≤ max C₀ 1 := le_max_left C₀ 1
  have hexp : Real.exp (-α * (t - s₀)) = Real.exp (α * s₀) * Real.exp (-α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  show C₀ * (Real.exp (α * s₀) * Real.exp (-α * t))
    ≤ max C₀ 1 * Real.exp (α * s₀) * Real.exp (-α * t)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hleC (by positivity)

/-- Almost sure finiteness of `forwardDeliveryLag` (and hence `refAgeFrameDom`) simultaneously
for ALL frames `n : ℕ`. -/
theorem streaming_refAgeFrameDom_ae_finite [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤ := by
  obtain ⟨C, α, hC, hα, hfwd⟩ :=
    streaming_forward_delivery_exp_tail_kept hD hsub hst hsubS hstS hsubC hstC hjit hdev r
      hQ hbuf
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hsub_t : ∀ M : ℕ,
      {ω | ¬ forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤}
        ⊆ {ω | ENNReal.ofReal (M : ℝ) <
            forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)} := by
    intro M ω hω
    change ¬ forwardDeliveryLag m f r (fun b => Q b ω)
      (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤ at hω
    change ENNReal.ofReal (M : ℝ) <
      forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)
    push Not at hω
    rw [hω]; exact ENNReal.ofReal_lt_top
  have hle : ∀ M : ℕ,
      P {ω | ¬ forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤}
        ≤ ENNReal.ofReal (C * Real.exp (-α * (M : ℝ))) := fun M =>
    (measure_mono (hsub_t M)).trans
      (hfwd (fun _ => frameUpperBlock m maxGridLat n) measurable_const (M : ℝ))
  have htend : Tendsto (fun M : ℕ => ENNReal.ofReal (C * Real.exp (-α * (M : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => -α * (M : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun M : ℕ => C * Real.exp (-α * (M : ℝ))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp h1).const_mul C
    rw [mul_zero] at h2
    exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h2
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le

/-- Uniform exponential tail for the real-valued `refAgeFrameDomReal : ℝ` (uniform in `n` and `t`).
-/
theorem streaming_refAgeFrameDom_expTail_real [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m f r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | t < refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  obtain ⟨C, α, hC, hα, htail⟩ :=
    streaming_refAgeFrameDom_expTail hD hsub hst hsubS hstS hsubC hstC hjit hdev maxGridLat
      lookahead r hQ hbuf
  have hfin := streaming_refAgeFrameDom_ae_finite hD hsub hst hsubS hstS hsubC hstC hjit hdev
    maxGridLat r hQ hbuf
  refine ⟨max C 1, α, lt_of_lt_of_le zero_lt_one (le_max_right C 1), hα, fun n t => ?_⟩
  by_cases ht : t ≤ 0
  · have h1 : (1 : ℝ) ≤ max C 1 * Real.exp (-α * t) := by
      have hge1 : 1 ≤ max C 1 := le_max_right C 1
      have hexp : 1 ≤ Real.exp (-α * t) := Real.one_le_exp (by nlinarith)
      nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (max C 1 * Real.exp (-α * t)) := ENNReal.ofReal_le_ofReal h1
  push Not at ht
  have hcov : ({ω | t < refAgeFrameDomReal m f maxGridLat lookahead r
        (fun b => Q b ω) n (D ω)} : Set Ω)
      ≤ᵐ[P] {ω | ENNReal.ofReal t
        < refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)} := by
    filter_upwards [hfin] with ω hω hlt
    have heq : refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)
        = ENNReal.ofReal
            (refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)) := by
      unfold refAgeFrameDom refAgeFrameDomReal
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (frameAgeSlack_nonneg m maxGridLat lookahead r),
        ENNReal.ofReal_toReal (hω n)]
    rw [heq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hlt)).mpr hlt
  exact (measure_mono_ae hcov).trans ((htail n t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)))

/-- Deterministic-index specialization of `streaming_refAgeFrameDom_expTail`. -/
theorem streaming_refAgeFrameDom_expTail_det [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1))
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | ENNReal.ofReal t < refAgeFrameDom m f maxGridLat lookahead r Q n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeFrameDom_expTail hD hsub hst hsubS hstS hsubC hstC hjit hdev maxGridLat
    lookahead r (Q := fun b _ => Q b) (fun _ => KeptNumbers.of_predictable hD.split_swap
      (fun b => isPredictable_const _ _ (Q b)) (fun b _ => hQ_mono b)) hbuf

/-- **`ClusteredBurstLaw` specialization of `streaming_refAgeDom_expTail`:**
replaces `f`'s link-pause law by geometric cluster bursts via `Member.withClusteredLinkPause`
and `memberSubExp_withClusteredLinkPause`. -/
theorem streaming_refAgeDom_expTail_clusteredLinkPause [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m (f.withClusteredLinkPause rate hrate b hload) P D)
    {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hb_sub : ∀ i j, SubExpLaw (b i j).measure θ M)
    (hb_stab : ∀ i j, rate i j * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m (f.withClusteredLinkPause rate hrate b hload) r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (k : ℕ) (t : ℝ),
        P {ω | t < refAgeDom m (f.withClusteredLinkPause rate hrate b hload) r
            (fun blk => Q blk ω) k (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeDom_expTail hD
    (memberSubExp_withClusteredLinkPause hsub rate hrate b hload hb_sub)
    ⟨hst.host, hb_stab, hst.outage⟩ hsubS hstS hsubC hstC ⟨hjit.tx, hjit.rx, hjit.link, hjit.pkt⟩
    hdev r hQ hbuf

/-- **`ClusteredBurstLaw` specialization of `streaming_refAgeFrameDom_expTail`.** -/
theorem streaming_refAgeFrameDom_expTail_clusteredLinkPause [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m (f.withClusteredLinkPause rate hrate b hload) P D)
    {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hb_sub : ∀ i j, SubExpLaw (b i j).measure θ M)
    (hb_stab : ∀ i j, rate i j * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ : m.host r ≠ m.sender → KeptNumbers m (f.withClusteredLinkPause rate hrate b hload) r P D Q)
    (hbuf : capBlockSpanHi m + quietJitterBound m θd Md
      ≤ ((m.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo m) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | ENNReal.ofReal t < refAgeFrameDom m (f.withClusteredLinkPause rate hrate b hload)
            maxGridLat lookahead r (fun blk => Q blk ω) n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeFrameDom_expTail hD
    (memberSubExp_withClusteredLinkPause hsub rate hrate b hload hb_sub)
    ⟨hst.host, hb_stab, hst.outage⟩ hsubS hstS hsubC hstC ⟨hjit.tx, hjit.rx, hjit.link, hjit.pkt⟩
    hdev maxGridLat lookahead r hQ hbuf

end DeliveryAgeTailSection

/-! ## Section 4 — Shift-Ergodic & `L²`-Ergodic `HasHybridRate` Combinators -/

section ErgodicHasHybridRate

variable {H : Type} {R : ℕ}

/-- Upper bound on `limsup` scaled by a finite constant `c ≠ ⊤`. -/
private theorem limsup_const_mul_le {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    limsup (fun n : ℕ => c * u n) atTop ≤ c * limsup u atTop := by
  by_cases hc0 : c = 0
  · simp [hc0]
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have htop : limsup u atTop ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top hc0] at hb1; exact not_top_lt hb1
  have hlt_div : limsup u atTop < b / c := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm]
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt_div
  have hca : c * a < b := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm] at ha2
  have hev : ∀ᶠ n in atTop, c * u n ≤ c * a :=
    (eventually_lt_of_limsup_lt ha1).mono fun _ h => mul_le_mul_right h.le c
  have hle : limsup (fun n : ℕ => c * u n) atTop ≤ c * a :=
    limsup_le_of_le (by isBoundedDefault) hev
  exact not_lt_of_ge (hle.trans hca.le) hb2

/-- **Discrete-horizon rate transfer (`limsup_comp_div_nat_le`):**
if `S : ℕ → ℝ≥0∞` is monotone and `K N ≤ C * N + C₀` (with `C ≠ 0, ⊤` and `C₀ ≠ ⊤`),
then `limsup (S (K N) / N) ≤ C * limsup (S n / n)`. -/
theorem limsup_comp_div_nat_le {S : ℕ → ℝ≥0∞} (hS : Monotone S) {K : ℕ → ℕ}
    {C C₀ : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤) (hC₀ : C₀ ≠ ⊤)
    (hK : ∀ N : ℕ, (K N : ℝ≥0∞) ≤ C * (N : ℝ≥0∞) + C₀) :
    limsup (fun N : ℕ => S (K N) / (N : ℝ≥0∞)) atTop
      ≤ C * limsup (fun n : ℕ => S n / (n : ℝ≥0∞)) atTop := by
  let K_real : ℝ → ℕ := fun T => K ⌊T⌋₊
  have hK_real : ∀ T : ℝ, (K_real T : ℝ≥0∞) ≤ C * ENNReal.ofReal T + C₀ := fun T => by
    refine (hK ⌊T⌋₊).trans (add_le_add (mul_le_mul_right ?_ C) le_rfl)
    by_cases hT : 0 ≤ T
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le hT)
    · rw [Nat.floor_of_nonpos (le_of_not_ge hT), Nat.cast_zero]
      exact zero_le
  have hreal := limsup_comp_div_ofReal_le hS hC0 hC hC₀ hK_real
  have hcomp : (fun N : ℕ => S (K N) / (N : ℝ≥0∞))
      = (fun T : ℝ => S (K_real T) / ENNReal.ofReal T) ∘ ((↑) : ℕ → ℝ) := by
    funext N
    simp [K_real, Nat.floor_natCast, ENNReal.ofReal_natCast]
  rw [hcomp]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).limsup_comp_le_limsup).trans hreal

/-- **Frame-cost `HasHybridRate` from expected `limsup` frame average
(`hasHybridRate_frames_of_limsup_avg`):**
lifts any per-frame `AEMeasurable` nonnegative cost whose expected `limsup` index
average is at most `q` to `HasHybridRate` on `accruedFrames` with rate
`ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q`. -/
theorem hasHybridRate_frames_of_limsup_avg [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {cost : Ω → ℕ → ℝ≥0∞} (hcost : ∀ n, AEMeasurable (fun ω => cost ω n) P)
    {q : ℝ≥0∞}
    (hrate : ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, cost ω n) / (N : ℝ≥0∞)) atTop ∂P ≤ q) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (cost ω) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q) := by
  let step : ℝ≥0∞ := ENNReal.ofReal (Real.exp m.clockTolerance / m.rate)
  let K : ℕ → ℕ := fun N => captureIndexCap m f (N : Time)
  let Ad : Unit → Ω → ℕ → ℝ≥0∞ := fun _ ω N =>
    step * ∑ n ∈ Finset.range (K N), cost ω n
  have hAd_m : ∀ j ∈ ({()} : Finset Unit), ∀ N : ℕ, AEMeasurable (fun ω => Ad j ω N) P := by
    intro _ _ N
    exact (Finset.aemeasurable_fun_sum _ fun n _ => hcost n).const_mul step
  have hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedFrames (cost ω) (N : Time)
        ≤ (∑ j ∈ ({()} : Finset Unit), Ad j ω N) + B := by
    filter_upwards [streaming_ae_capture_lt_imp_lt hD hB] with ω hcap
    refine ⟨0, ENNReal.zero_ne_top, fun N => ?_⟩
    rw [Finset.sum_singleton, add_zero]
    unfold World.accruedFrames
    have hpt : ∀ n : ℕ, (if (world ω).source.capture n < (N : Time) then
        cost ω n * ENNReal.ofReal ((world ω).source.capture (n + 1)
          - (world ω).source.capture n) else 0)
        ≤ if n < K N then cost ω n * step else 0 := fun n => by
      by_cases hlt : (world ω).source.capture n < (N : Time)
      · rw [ite_eq_left hlt, ite_eq_left (hcap (N : Time) n hlt)]
        exact mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (streaming_capture_step_le (hB ω) (hD.shaped ω) n)) _
      · rw [ite_eq_right hlt]; exact zero_le
    calc ∑' n, (if (world ω).source.capture n < (N : Time) then
          cost ω n * ENNReal.ofReal ((world ω).source.capture (n + 1)
            - (world ω).source.capture n) else 0)
        ≤ ∑' n, (if n < K N then cost ω n * step else 0) :=
          tsum_le_tsum hpt
      _ = ∑ n ∈ Finset.range (K N), cost ω n * step := by
          rw [tsum_eq_sum (s := Finset.range (K N))]
          · exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
          · intro n hn; exact ite_eq_right (by simpa [Finset.mem_range] using hn)
      _ = Ad () ω N := by
          dsimp only [Ad]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hK_le : ∀ N : ℕ, (K N : ℝ≥0∞)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * (N : ℝ≥0∞)
        + ENNReal.ofReal (captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1) := by
    intro N
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 := captureIndexCap_mul_step_le m f hN
    have hstep_pos : 0 < Real.exp m.clockTolerance / m.rate :=
      div_pos (Real.exp_pos _) m.rate_pos
    have hreal : (K N : ℝ) ≤ m.rate * Real.exp m.clockTolerance * (N : ℝ)
        + (captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hstep_pos.le)
      have hinv : (Real.exp m.clockTolerance / m.rate)⁻¹
          = m.rate * Real.exp (-m.clockTolerance) := by
        rw [inv_div, div_eq_mul_inv, Real.exp_neg]
      have hlhs : (K N : ℝ) * (Real.exp m.clockTolerance / m.rate)
          * (Real.exp m.clockTolerance / m.rate)⁻¹ = (K N : ℝ) :=
        mul_inv_cancel_right₀ hstep_pos.ne' _
      have hrhs : (Real.exp (2 * m.clockTolerance) * (N : ℝ)
          + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
            + Real.exp m.clockTolerance / m.rate))
          * (Real.exp m.clockTolerance / m.rate)⁻¹
          = m.rate * Real.exp m.clockTolerance * (N : ℝ)
            + (captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1) := by
        have hexp2 : Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)
            = Real.exp m.clockTolerance := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp0 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [hinv]
        have hrne : m.rate ≠ 0 := m.rate_pos.ne'
        field_simp [hrne]
        linear_combination (N : ℝ) * m.rate * hexp2 + captureZeroBound m f * m.rate * hexp2 + hexp0
      linarith
    have hnn1 : 0 ≤ m.rate * Real.exp m.clockTolerance * (N : ℝ) := by
      exact mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hN
    have hnn2 : 0 ≤ captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1 := by
      have := captureZeroBound_nonneg m f
      have := m.rate_pos.le
      have := (Real.exp_pos m.clockTolerance).le
      positivity
    rw [← ENNReal.ofReal_natCast (K N), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (mul_nonneg m.rate_pos.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_add hnn1 hnn2]
    exact ENNReal.ofReal_le_ofReal hreal
  have hC0 : ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos m.rate_pos (Real.exp_pos _)
  have hpt_lim : ∀ ω, limsup (fun N : ℕ => Ad () ω N / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
        * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop := by
    intro ω
    have hS : Monotone (fun n : ℕ => ∑ j ∈ Finset.range n, cost ω j) :=
      fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have heq_div : (fun N : ℕ => Ad () ω N / (N : ℝ≥0∞))
        = fun N => step * ((∑ j ∈ Finset.range (K N), cost ω j) / (N : ℝ≥0∞)) := by
      funext N; dsimp only [Ad]; simp only [div_eq_mul_inv, mul_assoc]
    rw [heq_div]
    have hstep_mul : step * ENNReal.ofReal (m.rate * Real.exp m.clockTolerance)
        = ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) := by
      dsimp only [step]
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le m.rate_pos.le)]
      congr 1
      have hexp2 : Real.exp m.clockTolerance * Real.exp m.clockTolerance
          = Real.exp (2 * m.clockTolerance) := by rw [← Real.exp_add, two_mul]
      field_simp [m.rate_pos.ne']; rw [sq]; exact hexp2
    calc limsup (fun N : ℕ => step * ((∑ j ∈ Finset.range (K N), cost ω j) / (N : ℝ≥0∞))) atTop
        ≤ step * limsup (fun N : ℕ => (∑ j ∈ Finset.range (K N), cost ω j) / (N : ℝ≥0∞)) atTop :=
          limsup_const_mul_le ENNReal.ofReal_ne_top
      _ ≤ step * (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance)
            * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop) :=
          mul_le_mul_right (limsup_comp_div_nat_le hS hC0 ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top hK_le) step
      _ = ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
            * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop := by
          rw [← mul_assoc, hstep_mul]
  refine HasHybridRate.of_discrete ({()} : Finset Unit) Ad hAd_m hdom ?_
  rw [Finset.sum_singleton]
  calc ∫⁻ ω, limsup (fun N : ℕ => Ad () ω N / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
          * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_mono hpt_lim
    _ = ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
          * ∫⁻ ω, limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q :=
        mul_le_mul_right hrate _

/-- **Output-cost `HasHybridRate` from expected `limsup` sample average
(`hasHybridRate_outputs_of_limsup_avg`):**
lifts per-speaker `AEMeasurable` nonnegative sample costs whose expected `limsup`
index averages are at most `q r` to `HasHybridRate` on `accruedOutputs`. -/
theorem hasHybridRate_outputs_of_limsup_avg [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {cost : Ω → Fin R → ℕ → ℝ≥0∞} (hcost : ∀ r k, AEMeasurable (fun ω => cost ω r k) P)
    {q : Fin R → ℝ≥0∞}
    (hrate : ∀ r : Fin R, ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ k ∈ Finset.range N, cost ω r k) / (N : ℝ≥0∞)) atTop ∂P ≤ q r) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (cost ω) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q r) := by
  let K : Fin R → ℕ → ℕ := fun r N => outIndexCap m f r (N : Time)
  let Ad : Fin R → Ω → ℕ → ℝ≥0∞ := fun r ω N =>
    (R : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (K r N), cost ω r k
  have hAd_m : ∀ r ∈ (Finset.univ : Finset (Fin R)), ∀ N : ℕ,
      AEMeasurable (fun ω => Ad r ω N) P := fun r _ N =>
    (Finset.aemeasurable_fun_sum _ fun k _ => hcost r k).const_mul _
  have hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedOutputs (cost ω) (N : Time)
        ≤ (∑ r ∈ (Finset.univ : Finset (Fin R)), Ad r ω N) + B := by
    filter_upwards [streaming_ae_out_lt_imp_lt hD hB] with ω hout
    refine ⟨0, ENNReal.zero_ne_top, fun N => ?_⟩
    rw [add_zero]
    unfold World.accruedOutputs
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _
    have hpt : ∀ k : ℕ, (if ((world ω).speaker r).out k < (N : Time) then cost ω r k else 0)
        ≤ if k < K r N then cost ω r k else 0 := fun k => by
      by_cases hlt : ((world ω).speaker r).out k < (N : Time)
      · rw [ite_eq_left hlt, ite_eq_left (hout r (N : Time) k hlt)]
      · rw [ite_eq_right hlt]; exact zero_le
    calc ∑' k, (if ((world ω).speaker r).out k < (N : Time) then cost ω r k else 0)
        ≤ ∑' k, (if k < K r N then cost ω r k else 0) := tsum_le_tsum hpt
      _ = ∑ k ∈ Finset.range (K r N), cost ω r k := by
          rw [tsum_eq_sum (s := Finset.range (K r N))]
          · exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
          · intro k hk; exact ite_eq_right (by simpa [Finset.mem_range] using hk)
  have hC0 : ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos m.rate_pos (Real.exp_pos _)
  refine HasHybridRate.of_discrete (Finset.univ : Finset (Fin R)) Ad hAd_m hdom ?_
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  have hRinv_nt : (R : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hRpos.ne')
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hK_le : ∀ N : ℕ, (K r N : ℝ≥0∞)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * (N : ℝ≥0∞)
        + ENNReal.ofReal (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) := by
    intro N
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hreal := outIndexCap_le m f r hN
    have hnn1 : 0 ≤ m.rate * Real.exp m.clockTolerance * (N : ℝ) :=
      mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hN
    have hnn2 : 0 ≤ outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1 := by
      have := outZeroBound_nonneg m f r
      have := m.rate_pos.le
      have := (Real.exp_pos m.clockTolerance).le
      positivity
    rw [← ENNReal.ofReal_natCast (K r N), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (mul_nonneg m.rate_pos.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_add hnn1 hnn2]
    exact ENNReal.ofReal_le_ofReal hreal
  have hpt_lim : ∀ ω, limsup (fun N : ℕ => Ad r ω N / (N : ℝ≥0∞)) atTop
      ≤ (R : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance)
        * limsup (fun n : ℕ => (∑ k ∈ Finset.range n, cost ω r k) / (n : ℝ≥0∞)) atTop) := by
    intro ω
    have hS : Monotone (fun n : ℕ => ∑ k ∈ Finset.range n, cost ω r k) :=
      fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have heq_div : (fun N : ℕ => Ad r ω N / (N : ℝ≥0∞))
        = fun N => (R : ℝ≥0∞)⁻¹ * ((∑ k ∈ Finset.range (K r N), cost ω r k) / (N : ℝ≥0∞)) := by
      funext N; dsimp only [Ad]; simp only [div_eq_mul_inv, mul_assoc]
    rw [heq_div]
    exact (limsup_const_mul_le hRinv_nt).trans
      (mul_le_mul_right (limsup_comp_div_nat_le hS hC0 ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top hK_le) _)
  calc ∫⁻ ω, limsup (fun N : ℕ => Ad r ω N / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (m.rate * Real.exp m.clockTolerance))
          * limsup (fun n : ℕ => (∑ k ∈ Finset.range n, cost ω r k) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_mono fun ω => by rw [mul_assoc]; exact hpt_lim ω
    _ = ((R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (m.rate * Real.exp m.clockTolerance))
          * ∫⁻ ω, limsup (fun n : ℕ => (∑ k ∈ Finset.range n, cost ω r k) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hRinv_nt ENNReal.ofReal_ne_top)
    _ ≤ (R : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q r) := by
        rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (hrate r) _) _

/-- Uniform-across-speakers specialization of `hasHybridRate_outputs_of_limsup_avg`. -/
theorem hasHybridRate_outputs_of_limsup_avg_uniform [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {cost : Ω → Fin R → ℕ → ℝ≥0∞} (hcost : ∀ r k, AEMeasurable (fun ω => cost ω r k) P)
    {q : ℝ≥0∞}
    (hrate : ∀ r : Fin R, ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ k ∈ Finset.range N, cost ω r k) / (N : ℝ≥0∞)) atTop ∂P ≤ q) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (cost ω) (N : Time))
      (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q) := by
  refine (hasHybridRate_outputs_of_limsup_avg hD hB hcost hrate).mono ?_
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hRpos.ne') (ENNReal.natCast_ne_top R),
      one_mul]

/-- **`L`-spaced nonpositive-covariance strong law with ZERO `(L + 1)`-factor loss
(`ae_limsup_avg_le_of_spaced_cov_nonpos`):**
splits `ℕ` into `d = L + 1` residue classes, applies `ae_limsup_avg_le_of_cov_nonpos`
to each residue class, and recombines via `limsup_comp_div_nat_le` with slope `d⁻¹`. -/
theorem ae_limsup_avg_le_of_spaced_cov_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a + L < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal μ := by
  set d : ℕ := L + 1
  have hd_pos : 0 < d := Nat.succ_pos L
  have hd_ne : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hd_nt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hres : ∀ j : Fin d, ∀ᵐ ω ∂P,
      limsup (fun M : ℕ =>
        (∑ k ∈ Finset.range M, ENNReal.ofReal (X (k * d + j.1) ω)) / (M : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal μ := fun j => by
    have hcov_j : ∀ a b, a < b →
        ∫ ω, (X (a * d + j.1) ω - μ) * (X (b * d + j.1) ω - μ) ∂P ≤ 0 := fun a b hab => by
      refine hcov (a * d + j.1) (b * d + j.1) ?_
      have h1 : a + 1 ≤ b := Nat.add_one_le_iff.mpr hab
      have h2 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d h1
      rw [Nat.add_mul, one_mul] at h2
      omega
    have hae := ae_limsup_avg_le_of_cov_nonpos hμ (fun k => hXm (k * d + j.1))
      (fun k ω => h01 (k * d + j.1) ω) hcov_j
    filter_upwards [hae] with ω hω
    have heq : (fun M : ℕ =>
        (∑ k ∈ Finset.range M, ENNReal.ofReal (X (k * d + j.1) ω)) / (M : ℝ≥0∞))
        = fun M => ENNReal.ofReal ((∑ k ∈ Finset.range M, X (k * d + j.1) ω) / (M : ℝ)) := by
      funext M
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (h01 (k * d + j.1) ω).1]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hM), ENNReal.ofReal_natCast]
    rwa [heq]
  filter_upwards [ae_all_iff.mpr hres] with ω hω
  let K : ℕ → ℕ := fun N => N / d + 1
  have hK_le : ∀ N : ℕ, (K N : ℝ≥0∞) ≤ (d : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) + 1 := fun N => by
    have hdiv : (N / d) * d ≤ N := Nat.div_mul_le_self N d
    have hdiv_e : ((N / d : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hdiv
    have hq : ((N / d : ℕ) : ℝ≥0∞) ≤ (d : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := by
      calc ((N / d : ℕ) : ℝ≥0∞)
          = (d : ℝ≥0∞)⁻¹ * (((N / d : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)) := by
            rw [mul_comm ((N / d : ℕ) : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hd_ne hd_nt,
              one_mul]
        _ ≤ (d : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := mul_le_mul_right hdiv_e _
    change ((N / d + 1 : ℕ) : ℝ≥0∞) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add hq le_rfl
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)
        ≤ ∑ j : Fin d, (∑ k ∈ Finset.range (K N),
            ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞) := fun N => by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    have hinj : ∀ n ∈ Finset.range N,
        (⟨n % d, Nat.mod_lt n hd_pos⟩, n / d)
          ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.range (K N) := fun n hn => by
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
      have hlt : n < N := Finset.mem_range.mp hn
      have hdiv : n / d ≤ N / d := Nat.div_le_div_right hlt.le
      dsimp only [K]; omega
    have hsum_eq : ∑ j : Fin d, ∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)
        = ∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.range (K N),
            ENNReal.ofReal (X (p.2 * d + p.1.1) ω) :=
      (Finset.sum_product _ _ fun p : Fin d × ℕ => ENNReal.ofReal (X (p.2 * d + p.1.1) ω)).symm
    rw [hsum_eq]
    have hle_img : ∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)
        = ∑ p ∈ (Finset.range N).image (fun n => ((⟨n % d, Nat.mod_lt n hd_pos⟩ : Fin d), n / d)),
            ENNReal.ofReal (X (p.2 * d + p.1.1) ω) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hdm := Nat.div_add_mod n d
        rw [Nat.mul_comm] at hdm; rw [hdm]
      · intro a _ b _ heq
        have h1 : a % d = b % d := congrArg (fun p : Fin d × ℕ => p.1.1) heq
        have h2 : a / d = b / d := congrArg Prod.snd heq
        have ha := Nat.div_add_mod a d
        have hb := Nat.div_add_mod b d
        rw [h1, h2] at ha
        exact ha.symm.trans hb
    rw [hle_img]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hinj)
  have hsub_j : ∀ j : Fin d,
      limsup (fun N : ℕ =>
        (∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞)) atTop
        ≤ (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal μ := fun j => by
    have hS : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, ENNReal.ofReal (X (k * d + j.1) ω)) :=
      fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
    exact (limsup_comp_div_nat_le hS (ENNReal.inv_ne_zero.mpr hd_nt)
      (ENNReal.inv_ne_top.mpr hd_ne) ENNReal.one_ne_top hK_le).trans
      (mul_le_mul_right (hω j) _)
  calc limsup (fun N : ℕ => (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => ∑ j : Fin d,
          (∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞)) atTop :=
        limsup_le_limsup (Eventually.of_forall hpart)
    _ ≤ ∑ j : Fin d, limsup (fun N : ℕ =>
          (∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞)) atTop :=
        limsup_finset_sum_le Finset.univ _
    _ ≤ ∑ _j : Fin d, (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal μ :=
        Finset.sum_le_sum fun j _ => hsub_j j
    _ = ENNReal.ofReal μ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hd_ne hd_nt, one_mul]

/-- Expected `limsup` average bound for `L`-spaced nonpositively correlated `[0, 1]` sequences
with ZERO `(L + 1)`-factor loss. -/
theorem lintegral_limsup_avg_le_of_spaced_cov_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a + L < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ENNReal.ofReal μ :=
  (lintegral_mono_ae (ae_limsup_avg_le_of_spaced_cov_nonpos L hμ hXm h01 hcov)).trans
    (by simp [lintegral_const])

/-- **`L`-spaced pairwise-independent `[0, 1]` strong law with potentially unequal means
`E[X n] ≤ μ` and ZERO `(L + 1)`-factor loss (`ae_limsup_avg_le_of_spaced_indep`):**
reduces to `ae_limsup_avg_le_of_spaced_cov_nonpos` via the affine mean-equalizing shift
`Z n ω := (X n ω + (μ - E[X n])) / 2 ∈ [0, 1]`. -/
theorem ae_limsup_avg_le_of_spaced_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ b, ∫ ω, X b ω ∂P ≤ μ)
    (hind : ∀ a b, a + L < b → IndepFun (X a) (X b) P) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal μ := by
  have hint : ∀ b, Integrable (X b) P := fun b =>
    (integrable_const (1 : ℝ)).mono' (hXm b).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (h01 b ω).1]; exact (h01 b ω).2)
  have hmean_nn : ∀ b, 0 ≤ ∫ ω, X b ω ∂P := fun b =>
    integral_nonneg fun ω => (h01 b ω).1
  let Z : ℕ → Ω → ℝ := fun b ω => (X b ω + (μ - ∫ ω', X b ω' ∂P)) / 2
  have hZm : ∀ b, AEMeasurable (Z b) P := fun b =>
    ((hXm b).add aemeasurable_const).div_const 2
  have hZ01 : ∀ b ω, Z b ω ∈ Set.Icc (0 : ℝ) 1 := fun b ω => by
    have h1 := h01 b ω; have h2 := hmean b; have h3 := hmean_nn b
    dsimp only [Z]; constructor <;> linarith [h1.1, h1.2, hμ.1, hμ.2]
  have hZint : ∀ b, Integrable (fun ω => Z b ω - μ / 2) P := fun b =>
    ((hint b).add (integrable_const _)).div_const 2 |>.sub (integrable_const _)
  have hZmean : ∀ b, ∫ ω, (Z b ω - μ / 2) ∂P = 0 := fun b => by
    have heq : (fun ω => Z b ω - μ / 2) = fun ω => (X b ω - ∫ ω', X b ω' ∂P) / 2 := by
      funext ω; dsimp only [Z]; ring
    rw [heq, integral_div, integral_sub (hint b) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, zero_div]
  have hZcov : ∀ a b, a + L < b → ∫ ω, (Z a ω - μ / 2) * (Z b ω - μ / 2) ∂P ≤ 0 := fun a b hab => by
    have hindZ : IndepFun (fun ω => Z a ω - μ / 2) (fun ω => Z b ω - μ / 2) P :=
      (hind a b hab).comp
        (((measurable_id.add measurable_const).div_const 2).sub measurable_const)
        (((measurable_id.add measurable_const).div_const 2).sub measurable_const)
    have hmul := hindZ.integral_mul_eq_mul_integral (hZint a).aestronglyMeasurable
      (hZint b).aestronglyMeasurable
    change ∫ ω, ((fun ω => Z a ω - μ / 2) * fun ω => Z b ω - μ / 2) ω ∂P ≤ 0
    rw [hmul, hZmean a, hZmean b, mul_zero]
  have haeZ := ae_limsup_avg_le_of_spaced_cov_nonpos L
    ⟨by linarith [hμ.1], by linarith [hμ.2]⟩ hZm hZ01 hZcov
  filter_upwards [haeZ] with ω hω
  have hpt : ∀ N : ℕ, (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)
      ≤ 2 * ((∑ n ∈ Finset.range N, ENNReal.ofReal (Z n ω)) / (N : ℝ≥0∞)) := fun N => by
    simp only [div_eq_mul_inv, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hXZ : X n ω ≤ 2 * Z n ω := by
      dsimp only [Z]; linarith [hmean n]
    calc ENNReal.ofReal (X n ω)
        ≤ ENNReal.ofReal (2 * Z n ω) := ENNReal.ofReal_le_ofReal hXZ
      _ = 2 * ENNReal.ofReal (Z n ω) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc limsup (fun N : ℕ => (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => 2 * ((∑ n ∈ Finset.range N, ENNReal.ofReal (Z n ω)) / (N : ℝ≥0∞)))
          atTop := limsup_le_limsup (Eventually.of_forall hpt)
    _ ≤ 2 * limsup (fun N : ℕ =>
          (∑ n ∈ Finset.range N, ENNReal.ofReal (Z n ω)) / (N : ℝ≥0∞)) atTop :=
        limsup_const_mul_le (by simp)
    _ ≤ 2 * ENNReal.ofReal (μ / 2) := mul_le_mul_right hω 2
    _ = ENNReal.ofReal μ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; ring_nf

/-- Expected `limsup` average bound for `L`-spaced pairwise-independent `[0, 1]` sequences. -/
theorem lintegral_limsup_avg_le_of_spaced_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ b, ∫ ω, X b ω ∂P ≤ μ)
    (hind : ∀ a b, a + L < b → IndepFun (X a) (X b) P) :
    ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ENNReal.ofReal μ :=
  (lintegral_mono_ae (ae_limsup_avg_le_of_spaced_indep L hμ hXm h01 hmean hind)).trans
    (by simp [lintegral_const])

/-- Frame-cost `HasHybridRate` combinator from an `L`-spaced nonpositively correlated `[0, 1]`
sequence (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_frames_of_spaced_cov_nonpos [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ n, AEMeasurable (X n) P)
    (h01 : ∀ n ω, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a + L < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => ENNReal.ofReal (X n ω)) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal μ) := by
  have _ := hD.prob
  exact hasHybridRate_frames_of_limsup_avg hD hB
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hXm n))
    (lintegral_limsup_avg_le_of_spaced_cov_nonpos L hμ hXm h01 hcov)

/-- Output-cost `HasHybridRate` combinator from `L`-spaced nonpositively correlated `[0, 1]`
per-speaker sequences (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_outputs_of_spaced_cov_nonpos [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : Fin R → ℕ → Ω → ℝ} {μ : Fin R → ℝ} (L : ℕ)
    (hμ : ∀ r, μ r ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ r k, AEMeasurable (X r k) P)
    (h01 : ∀ r k ω, X r k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ r a b, a + L < b → ∫ ω, (X r a ω - μ r) * (X r b ω - μ r) ∂P ≤ 0) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (fun r k => ENNReal.ofReal (X r k ω)) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal (μ r)) := by
  have _ := hD.prob
  exact hasHybridRate_outputs_of_limsup_avg hD hB
    (fun r k => ENNReal.measurable_ofReal.comp_aemeasurable (hXm r k))
    (fun r => lintegral_limsup_avg_le_of_spaced_cov_nonpos L (hμ r) (hXm r) (h01 r) (hcov r))

/-- Frame-cost `HasHybridRate` combinator from an `L`-spaced pairwise-independent `[0, 1]`
sequence with `E[X n] ≤ μ` (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_frames_of_spaced_indep [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ n, AEMeasurable (X n) P)
    (h01 : ∀ n ω, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ n, ∫ ω, X n ω ∂P ≤ μ)
    (hind : ∀ a b, a + L < b → IndepFun (X a) (X b) P) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => ENNReal.ofReal (X n ω)) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal μ) := by
  have _ := hD.prob
  exact hasHybridRate_frames_of_limsup_avg hD hB
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hXm n))
    (lintegral_limsup_avg_le_of_spaced_indep L hμ hXm h01 hmean hind)

/-- Output-cost `HasHybridRate` combinator from `L`-spaced pairwise-independent `[0, 1]`
per-speaker sequences with `E[X r k] ≤ μ r` (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_outputs_of_spaced_indep [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : Fin R → ℕ → Ω → ℝ} {μ : Fin R → ℝ} (L : ℕ)
    (hμ : ∀ r, μ r ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ r k, AEMeasurable (X r k) P)
    (h01 : ∀ r k ω, X r k ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ r k, ∫ ω, X r k ω ∂P ≤ μ r)
    (hind : ∀ r a b, a + L < b → IndepFun (X r a) (X r b) P) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (fun r k => ENNReal.ofReal (X r k ω)) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal (μ r)) := by
  have _ := hD.prob
  exact hasHybridRate_outputs_of_limsup_avg hD hB
    (fun r k => ENNReal.measurable_ofReal.comp_aemeasurable (hXm r k))
    (fun r => lintegral_limsup_avg_le_of_spaced_indep L (hμ r) (hXm r) (h01 r) (hmean r) (hind r))

/-- Frame-cost `HasHybridRate` combinator from a `shiftNat`-covariant i.i.d. sequence
(via `lintegral_limsup_shiftNat_le`). -/
theorem hasHybridRate_frames_of_shiftNat [DecidableEq H]
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {μ_α : Measure α} [IsProbabilityMeasure μ_α]
    {Z : Ω → ℕ → α} (hZ : HasLaw Z (Measure.infinitePi fun _ : ℕ => μ_α) P)
    {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => g (shiftNat^[n] (Z ω))) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ∫⁻ ω, g (Z ω) ∂P) :=
  hasHybridRate_frames_of_limsup_avg hD hB
    (fun n => (hg.comp (measurable_shiftNat.iterate n)).comp_aemeasurable hZ.aemeasurable)
    (lintegral_limsup_shiftNat_le hZ hg)

/-- Output-cost `HasHybridRate` combinator from per-speaker `shiftNat`-covariant i.i.d.
sequences (via `lintegral_limsup_shiftNat_le`). -/
theorem hasHybridRate_outputs_of_shiftNat [DecidableEq H]
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {μ_α : Fin R → Measure α} [∀ r, IsProbabilityMeasure (μ_α r)]
    {Z : Fin R → Ω → ℕ → α}
    (hZ : ∀ r, HasLaw (Z r) (Measure.infinitePi fun _ : ℕ => μ_α r) P)
    {g : Fin R → (ℕ → α) → ℝ≥0∞} (hg : ∀ r, Measurable (g r)) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (fun r k => g r (shiftNat^[k] (Z r ω))) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ∫⁻ ω, g r (Z r ω) ∂P) :=
  hasHybridRate_outputs_of_limsup_avg hD hB
    (fun r k => ((hg r).comp (measurable_shiftNat.iterate k)).comp_aemeasurable (hZ r).aemeasurable)
    (fun r => lintegral_limsup_shiftNat_le (hZ r) (hg r))

end ErgodicHasHybridRate

/-! ## Section 5 — Generic Step-Bounded Missed-Sample & Discontinuity Bounds -/

section GenericMissedDiscontinuity

variable {H : Type} {R : ℕ}

/-- **Consecutive step continuity and zero missed/discontinuity counts:**
whenever `0 ≤ u < 1`, consecutive non-muted output samples `plays k = some x` and
`plays (k + 1) = some y` satisfying `|y - x - 1| ≤ u` are continuous (`PlaysContinuously`),
incur `missedAt plays (k + 1) = 0`, and incur `discontinuityAt plays k = 0`. -/
theorem missedAt_eq_zero_of_step_le {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    {k : ℕ} {x y : ℝ} (hx : plays k = some x) (hy : plays (k + 1) = some y)
    (hstep : |y - x - 1| ≤ u) :
    PlaysContinuously plays k ∧ missedAt plays (k + 1) = 0 ∧ discontinuityAt plays k = 0 := by
  classical
  have habs := abs_le.mp hstep
  have hcont : PlaysContinuously plays k := ⟨x, y, hx, hy, by linarith, by linarith⟩
  have hdisc : discontinuityAt plays k = 0 := by
    unfold discontinuityAt; rw [ite_eq_right fun h => h.2 hcont]
  have hmiss : missedAt plays (k + 1) = 0 := by
    unfold missedAt; rw [hy]; dsimp only
    have hex : ∃ j < k + 1, (plays j).isSome := ⟨k, Nat.lt_succ_self k, by simp [hx]⟩
    rw [ite_eq_left hex]
    have hfg : Nat.findGreatest (fun j => (plays j).isSome) (k + 1 - 1) = k := by
      rw [Nat.add_sub_cancel]
      exact le_antisymm (Nat.findGreatest_le k)
        (Nat.le_findGreatest (P := fun j => (plays j).isSome) le_rfl (by simp [hx]))
    rw [hfg, hx]; dsimp only
    rw [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, sub_zero]
    have h1 : ⌊y - x - 1⌋ ≤ 0 := by
      have : ⌊y - x - 1⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
      omega
    have h2 : ⌊1 - (y - x)⌋ ≤ 0 := by
      have : ⌊1 - (y - x)⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
      omega
    omega
  exact ⟨hcont, hmiss, hdisc⟩

/-- **Exact characterization of discontinuities under `u < 1` step-bounded playback:**
every discontinuity occurs if and only if sample `k` plays the source and sample `k + 1`
is muted (`plays (k + 1) = none`). -/
theorem discontinuityAt_eq_one_iff_of_step_le {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u) (k : ℕ) :
    (discontinuityAt plays k = 1 ↔ (plays k).isSome ∧ plays (k + 1) = none)
      ∧ discontinuityAt plays k ≤ if plays (k + 1) = none then 1 else 0 := by
  classical
  cases hx : plays k with
  | none =>
      have h0 : discontinuityAt plays k = 0 := by
        unfold discontinuityAt; simp [hx]
      rw [h0]
      exact ⟨by simp, Nat.zero_le _⟩
  | some x =>
      cases hy : plays (k + 1) with
      | none =>
          have hnc : ¬ PlaysContinuously plays k := by
            rintro ⟨_, _, _, hy', _, _⟩; rw [hy] at hy'; cases hy'
          have h1 : discontinuityAt plays k = 1 := by
            unfold discontinuityAt; rw [ite_eq_left ⟨by simp [hx], hnc⟩]
          rw [h1]
          exact ⟨by simp, le_rfl⟩
      | some y =>
          have h0 := (missedAt_eq_zero_of_step_le hu1 hx hy (hstep k x y hx hy)).2.2
          rw [h0]
          exact ⟨by simp, Nat.zero_le _⟩


/-- **Per-sample deterministic bound on `missedAt` in terms of mute and resume events:**
for any monotone playback `plays` with consecutive step bound `u < 1`, if every resume
from previous played sample `(kPrev, x)` to `(k, y)` across a mute gap satisfies
`y - x ≤ (k - kPrev : ℝ) + resumeBound k`, then `missedAt plays k` is bounded by `1` on
muted samples plus `⌊resumeBound k⌋₊ + 1` on resume samples (`k ≥ 1`, `plays (k - 1) = none`). -/
theorem missedAt_le_of_muted_and_resume {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ j k x y, j ≤ k → plays j = some x → plays k = some y → x ≤ y)
    {resumeBound : ℕ → ℝ}
    (hres : ∀ k kPrev x y, kPrev + 1 < k → plays kPrev = some x → plays k = some y →
      plays (k - 1) = none → y - x ≤ ((k - kPrev : ℕ) : ℝ) + resumeBound k) (k : ℕ) :
    missedAt plays k
      ≤ (if plays k = none then 1 else 0)
        + (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
            Nat.floor (resumeBound k) + 1 else 0) := by
  classical
  cases hk : plays k with
  | none =>
      unfold missedAt; rw [hk]; simp
  | some y =>
      by_cases hex : ∃ j < k, (plays j).isSome
      · have hk1 : 1 ≤ k := by obtain ⟨j, hj, _⟩ := hex; omega
        set kPrev := Nat.findGreatest (fun j => (plays j).isSome) (k - 1)
        have hkPrev_le : kPrev ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hkPrev_some : (plays kPrev).isSome := by
          obtain ⟨j, hj, hjs⟩ := hex
          exact Nat.findGreatest_spec (P := fun j => (plays j).isSome) (by omega) hjs
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkPrev_some
        cases hprev : plays (k - 1) with
        | some x' =>
            have hk_eq : k = (k - 1) + 1 := by omega
            have h0 := (missedAt_eq_zero_of_step_le hu1 hprev (hk_eq ▸ hk)
              (hstep (k - 1) x' y hprev (hk_eq ▸ hk))).2.1
            rw [← hk_eq] at h0
            rw [h0]; exact Nat.zero_le _
        | none =>
            have hkPrev_lt : kPrev + 1 < k := by
              have hne : kPrev ≠ k - 1 := fun heq => by
                rw [heq, hprev] at hx; cases hx
              omega
            have hmiss_eq : missedAt plays k
                = (⌊y - x - 1⌋ - ((k - 1 - kPrev : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
              unfold missedAt; rw [hk]; dsimp only
              rw [ite_eq_left hex]
              change (match plays kPrev with
                | some x₀ => (⌊y - x₀ - 1⌋ - ((k - 1 - kPrev : ℕ) : ℤ)).toNat
                    + ⌊1 - (y - x₀)⌋.toNat
                | none => 0) = _
              rw [hx]
            have hxy : x ≤ y := hmono kPrev k x y (by omega) hx hk
            have hback : ⌊1 - (y - x)⌋.toNat ≤ 1 := by
              have hle : ⌊1 - (y - x)⌋ ≤ 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
              omega
            have hjump := hres k kPrev x y hkPrev_lt hx hk hprev
            have hfwd : (⌊y - x - 1⌋ - ((k - 1 - kPrev : ℕ) : ℤ)).toNat
                ≤ Nat.floor (resumeBound k) := by
              have hfl : ⌊y - x - 1⌋
                  ≤ ((k - 1 - kPrev : ℕ) : ℤ) + (Nat.floor (resumeBound k) : ℤ) := by
                refine Int.floor_le_iff.mpr ?_
                have hlt1 : resumeBound k < (Nat.floor (resumeBound k) : ℝ) + 1 :=
                  Nat.lt_floor_add_one (resumeBound k)
                have hcast : ((k - kPrev : ℕ) : ℝ) = ((k - 1 - kPrev : ℕ) : ℝ) + 1 := by
                  have : k - kPrev = (k - 1 - kPrev) + 1 := by omega
                  rw [this]; push_cast; ring
                push_cast; linarith
              omega
            rw [hmiss_eq, ite_eq_right (by simp), zero_add,
              ite_eq_left ⟨hk1, by simp, rfl⟩]
            omega
      · have h0 : missedAt plays k = 0 := by
          unfold missedAt; rw [hk]; dsimp only; rw [ite_eq_right hex]
        rw [h0]; exact Nat.zero_le _

/-- **Prefix-sum bound on `missedAt` for constant resume slack `Δ_res`:**
every resume sample `k ∈ [1, N)` is immediately preceded by a muted sample `k - 1 ∈ [0, N)`,
giving `∑ k < N, missedAt plays k ≤ (⌊Δ_res⌋₊ + 2) * ∑ k < N, (if plays k = none then 1 else 0)`. -/
theorem sum_missedAt_le_of_muted_and_resume {plays : ℕ → Option ℝ} {u Δ_res : ℝ}
    (hu1 : u < 1)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ j k x y, j ≤ k → plays j = some x → plays k = some y → x ≤ y)
    (hres : ∀ k kPrev x y, kPrev + 1 < k → plays kPrev = some x → plays k = some y →
      plays (k - 1) = none → y - x ≤ ((k - kPrev : ℕ) : ℝ) + Δ_res) (N : ℕ) :
    ∑ k ∈ Finset.range N, missedAt plays k
      ≤ (Nat.floor Δ_res + 2) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) := by
  classical
  have hpt : ∀ k ∈ Finset.range N, missedAt plays k
      ≤ (if plays k = none then 1 else 0)
        + (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
            Nat.floor Δ_res + 1 else 0) := fun k _ =>
    missedAt_le_of_muted_and_resume hu1 hstep hmono hres k
  have hsum1 : ∑ k ∈ Finset.range N,
      (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then Nat.floor Δ_res + 1 else 0)
      ≤ (Nat.floor Δ_res + 1) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) := by
    set S := (Finset.range N).filter fun k => 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none
    set M := (Finset.range N).filter fun k => plays k = none
    have hS_sum : ∑ k ∈ Finset.range N,
        (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then Nat.floor Δ_res + 1 else 0)
        = (Nat.floor Δ_res + 1) * S.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hM_sum : ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) = M.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hS_sum, hM_sum]
    refine Nat.mul_le_mul_left _ ?_
    refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hk1, _, hprev⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      exact ⟨by have := Finset.mem_range.mp hkN; omega, hprev⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2.1
      have h2 := (Finset.mem_filter.mp hk₂).2.1
      dsimp only at heq; omega
  calc ∑ k ∈ Finset.range N, missedAt plays k
      ≤ ∑ k ∈ Finset.range N, ((if plays k = none then 1 else 0)
          + (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
              Nat.floor Δ_res + 1 else 0)) := Finset.sum_le_sum hpt
    _ = (∑ k ∈ Finset.range N, (if plays k = none then 1 else 0))
          + (∑ k ∈ Finset.range N,
              (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
                Nat.floor Δ_res + 1 else 0)) := Finset.sum_add_distrib
    _ ≤ (∑ k ∈ Finset.range N, (if plays k = none then 1 else 0))
          + (Nat.floor Δ_res + 1) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) :=
        Nat.add_le_add_left hsum1 _
    _ = (Nat.floor Δ_res + 2) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) := by
        ring


end GenericMissedDiscontinuity

end Unisono.Solutions.Adaptive
