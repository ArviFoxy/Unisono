/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Optimal.ExactLaplacian
public import Unisono.Solutions.Optimal.PingPongClockV2
public import Unisono.Solutions.Optimal.DeviceFilterTailV2
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Solutions.Optimal.CostDecompV2

/-!
# Clock estimates of the adaptive algorithm in the streaming model

How accurate the clock offsets are that the sender of `Unisono.Solutions.Adaptive.Algorithm`
computes from the round-trip times of pings, and what the errors of the estimates of clocks and
devices cost, in every member of the streaming model. Every clock has a rate within
`κ = exp m.clockTolerance - 1` of one; `n` is the number of hosts.

* **Errors of the graph BLUE that do not depend on the weights** (`abs_sub_le_of_flow`,
  `exactGraphBlue_error_le_card`). The graph BLUE is the weighted least-squares estimate of the
  hosts' clock offsets from the measurements of all pairs of hosts; with the inverse variances as
  weights it is the best linear unbiased estimate. If every link's measurement is within `ε` of the
  truth, every host's offset is within `(n - 1) ε`, whatever the ratio of the links' weights.
* **The asymmetry shift** (`measuredShift`). Round-trip times do not show how a link's delay splits
  into its two directions. The weights `1 / R²` of the least round-trip times `R` turn the unknown
  splits into a shift of every host. The shift has mean zero, and the cost of the speakers' shifts
  is at most `(2 kmax + 1) / (2 kmin + 1)` times the risk of the BLUE that is told the shapes of the
  Beta laws of the splits, for shapes in `[kmin, kmax]` (`measuredBlue_shiftCost_le`); with equal
  shapes it is that BLUE (`measuredShift_eq_blueShift`).
* **The graph BLUE of the algorithm** (`blueSolve_offset_error_le`, `blueSolve_slope_error_le`): its
  offsets are the hosts' offsets minus the asymmetry shift, up to a residual of the errors of the
  links' estimates and of the measured round-trip times.
* **The estimate of one link** (`peerEdge_bootstrap_error_le`, `peerEdge_twoWindow_error_le`). An
  exchange is clean when its ping and its pong together take at most `ε` longer than their least
  delays. One clean exchange is enough as long as the older window is empty; a clean exchange in
  each of the two windows gives the two-window estimate.
* **Clean exchanges are not rare** (`streaming_algo_bootstrap_ready_le`,
  `streaming_algo_twoWindow_clock_fail_le`): some ping of the timer grid meets no pause, loss or
  large jitter, except with probability at most `quietTailOn`.
* **From the links to the latency of a speaker** (`GraphRecord.blueSolve_error_le`,
  `offsetFromSender_error_le`, `LinksQuiet.latency_error_le`), **and the whole as one statement**
  (`streaming_algo_est_package`), with the moments that
  `Unisono.Solutions.Optimal.V2.framePerturb_second_moment_le` needs of the errors on rare events
  (`lintegral_framePerturb_le_of_rare`).

What this file does not show:

* That a run of the algorithm keeps the records `RecordedProbes` and `GraphRecord`.
  `Unisono.Solutions.Adaptive.AlgorithmProbeRun` shows when a host pings and that the observations
  it keeps are exchanges of the draw. Missing are that the run handles its events in time, that the
  estimates of other hosts and the sender's sync information arrive within `age` and `τ`, and the
  numbers of the messages: a run numbers a message by how many it has sent on the link before, which
  depends on the network, and the tails are for numbers `qI`, `qJ` that do not.
* A bound of `Δref`, the error of the reference readings of relayed estimates. The relaying host
  moves them to the sender's clock with its own offset from the sender, which comes from earlier
  relayed estimates (`relayed_refTime_error_le`).
* Anything about the devices: they enter through the event `devBad` and the errors `eS`, `eC`
  (`Unisono.Solutions.Adaptive.AlgorithmDeviceFilter`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## Potentials driven by bounded edge errors -/

section CutBound

variable {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]

omit [DecidableEq H] in
/-- If `χ` rises by more than `(|H| - 1) ε` from `a` to `b`, some gap of length `ε` between them
holds no value of `χ`. -/
private theorem exists_gap {χ : H → ℝ} {a b : H} {ε : ℝ} (hε : 0 < ε)
    (hlt : ((Fintype.card H : ℝ) - 1) * ε < χ b - χ a) :
    ∃ c, χ a ≤ c ∧ c < χ b ∧ ∀ v, c < χ v → c + ε < χ v := by
  classical
  by_contra hno
  have hn : 1 ≤ Fintype.card H := Fintype.card_pos_iff.2 ⟨a⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card H = N + 1 := ⟨Fintype.card H - 1, by omega⟩
  have hNr : ((Fintype.card H : ℝ) - 1) = N := by rw [hN]; push_cast; ring
  rw [hNr] at hlt
  have key : ∀ k : Fin N, ∃ v, χ a + (k : ℝ) * ε < χ v ∧ χ v ≤ χ a + (k : ℝ) * ε + ε := by
    intro k
    by_contra hk
    refine hno ⟨χ a + (k : ℝ) * ε, by nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)], ?_, ?_⟩
    · have : (k : ℝ) ≤ N := by exact_mod_cast k.isLt.le
      nlinarith
    · intro v hv
      by_contra hv'
      exact hk ⟨v, hv, not_lt.1 hv'⟩
  choose φ hφ₁ hφ₂ using key
  let g : Option (Option (Fin N)) → H := fun x =>
    match x with
    | none => a
    | some none => b
    | some (some k) => φ k
  have hg : Function.Injective g := by
    have hab : χ a < χ b := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hak : ∀ k, χ a < χ (φ k) := fun k => by
      nlinarith [hφ₁ k, Nat.cast_nonneg (α := ℝ) (k : ℕ)]
    have hkb : ∀ k, χ (φ k) < χ b := fun k => by
      have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      nlinarith [hφ₂ k]
    have hkl : ∀ k l, φ k = φ l → k = l := by
      intro k l h
      have h1 := hφ₁ k; have h2 := hφ₂ k; have h3 := hφ₁ l; have h4 := hφ₂ l
      rw [h] at h1 h2
      have h5 : ((k : ℕ) : ℝ) < (l : ℕ) + 1 := by nlinarith
      have h6 : ((l : ℕ) : ℝ) < (k : ℕ) + 1 := by nlinarith
      have h5' : (k : ℕ) < (l : ℕ) + 1 := by exact_mod_cast h5
      have h6' : (l : ℕ) < (k : ℕ) + 1 := by exact_mod_cast h6
      exact Fin.ext (by omega)
    intro x y hxy
    rcases x with _ | _ | k <;> rcases y with _ | _ | l <;> simp only [g] at hxy
    · rfl
    · exact absurd (congrArg χ hxy) hab.ne
    · exact absurd (congrArg χ hxy) (hak l).ne
    · exact absurd (congrArg χ hxy) hab.ne'
    · rfl
    · exact absurd (congrArg χ hxy) (hkb l).ne'
    · exact absurd (congrArg χ hxy) (hak k).ne'
    · exact absurd (congrArg χ hxy) (hkb k).ne
    · rw [hkl k l hxy]
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  omega

/-- **Range of a potential driven by bounded edge errors** (`abs_sub_le_of_flow`). Let `χ` solve the
normal equations of a graph with weights `w ≥ 0` and edge terms `ρ` at every vertex but `r`, with
`|ρ z| ≤ w z ε` on every edge `z`, and let an edge of positive weight cross every cut of the
vertices. Then any two values of `χ` differ by at most `(n - 1) ε`, for the number `n` of vertices
and whatever the weights: across a larger gap all edge flows would have the same sign. -/
theorem abs_sub_le_of_flow (src tgt : E → H) {w ρ : E → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hcross : ∀ S : Finset H, S.Nonempty → Sᶜ.Nonempty →
      ∃ z, 0 < w z ∧ ((tgt z ∈ S ∧ src z ∉ S) ∨ (src z ∈ S ∧ tgt z ∉ S)))
    (r : H) {ε : ℝ} (hρ : ∀ z, |ρ z| ≤ w z * ε) {χ : H → ℝ}
    (hχ : ∀ v, v ≠ r → lapApply src tgt w χ v
      = (∑ z, if tgt z = v then ρ z else 0) - ∑ z, if src z = v then ρ z else 0) (hε : 0 ≤ ε)
    (u v : H) : |χ u - χ v| ≤ ((Fintype.card H : ℝ) - 1) * ε := by
  classical
  set g : E → ℝ := fun z => w z * (χ (tgt z) - χ (src z)) - ρ z with hg
  set dv : H → ℝ := fun v => (∑ z, if tgt z = v then g z else 0) - ∑ z, if src z = v then g z else 0
    with hdv
  have hdv0 : ∀ v, v ≠ r → dv v = 0 := by
    intro v hv
    have h := hχ v hv
    unfold lapApply at h
    have e : dv v = ((∑ z, if tgt z = v then w z * (χ (tgt z) - χ (src z)) else 0)
        - ∑ z, if src z = v then w z * (χ (tgt z) - χ (src z)) else 0)
        - ((∑ z, if tgt z = v then ρ z else 0) - ∑ z, if src z = v then ρ z else 0) := by
      simp only [hdv, hg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [e, h, sub_self]
  have hcut : ∀ S : Finset H, ∑ v ∈ S, dv v
      = ∑ z, ((if tgt z ∈ S then g z else 0) - if src z ∈ S then g z else 0) := by
    intro S
    simp only [hdv, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq]
  have hdvr : dv r = 0 := by
    have h := hcut Finset.univ
    simp only [Finset.mem_univ, ite_true, sub_self, Finset.sum_const_zero] at h
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun v _ hv => hdv0 v hv] at h
    exact h
  have hall : ∀ v, dv v = 0 := fun v => by
    by_cases hv : v = r
    · rw [hv, hdvr]
    · exact hdv0 v hv
  -- one side
  have hone : ∀ a b : H, χ b - χ a ≤ ((Fintype.card H : ℝ) - 1) * ε := by
    intro a b
    by_contra hlt
    rw [not_le] at hlt
    have hn1 : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
    obtain ⟨ε', hεε', hlt'⟩ : ∃ ε', ε < ε' ∧ ((Fintype.card H : ℝ) - 1) * ε' < χ b - χ a := by
      set n := (Fintype.card H : ℝ) - 1
      set D := χ b - χ a - n * ε
      have hD : 0 < D := by simp only [D]; linarith
      have hn0 : 0 ≤ n := by simp only [n]; linarith
      refine ⟨ε + D / (n + 1), by have := div_pos hD (show 0 < n + 1 by linarith); linarith, ?_⟩
      have : n * (D / (n + 1)) < D := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      simp only [D] at this ⊢
      nlinarith
    obtain ⟨c, hac, hcb, hgap⟩ := exists_gap (hε.trans_lt hεε') hlt'
    set S : Finset H := Finset.univ.filter fun v => c < χ v with hS
    have hmem : ∀ v, v ∈ S ↔ c < χ v := fun v => by simp [hS]
    obtain ⟨z₀, hz₀, hcr⟩ := hcross S ⟨b, (hmem b).2 hcb⟩
      ⟨a, Finset.mem_compl.2 fun h => absurd ((hmem a).1 h) (not_lt.2 hac)⟩
    have hterm : ∀ z, 0 ≤ (if tgt z ∈ S then g z else 0) - (if src z ∈ S then g z else 0) := by
      intro z
      have hρz := abs_le.1 (hρ z)
      by_cases ht : tgt z ∈ S <;> by_cases hs : src z ∈ S
      · simp [ht, hs]
      · have h1 := hgap _ ((hmem _).1 ht)
        have h2 : χ (src z) ≤ c := not_lt.1 fun h => hs ((hmem _).2 h)
        simp only [ht, hs, ite_true, ite_false, sub_zero, hg]
        nlinarith [mul_le_mul_of_nonneg_left (show ε ≤ χ (tgt z) - χ (src z) by linarith) (hw z)]
      · have h1 := hgap _ ((hmem _).1 hs)
        have h2 : χ (tgt z) ≤ c := not_lt.1 fun h => ht ((hmem _).2 h)
        simp only [ht, hs, ite_true, ite_false, zero_sub, hg]
        nlinarith [mul_le_mul_of_nonneg_left (show ε ≤ χ (src z) - χ (tgt z) by linarith) (hw z)]
      · simp [ht, hs]
    have hpos : 0 < (if tgt z₀ ∈ S then g z₀ else 0) - (if src z₀ ∈ S then g z₀ else 0) := by
      have hρz := abs_le.1 (hρ z₀)
      rcases hcr with ⟨ht, hs⟩ | ⟨hs, ht⟩
      · have h1 := hgap _ ((hmem _).1 ht)
        have h2 : χ (src z₀) ≤ c := not_lt.1 fun h => hs ((hmem _).2 h)
        simp only [ht, hs, ite_true, ite_false, sub_zero, hg]
        nlinarith [mul_lt_mul_of_pos_left (show ε < χ (tgt z₀) - χ (src z₀) by linarith) hz₀]
      · have h1 := hgap _ ((hmem _).1 hs)
        have h2 : χ (tgt z₀) ≤ c := not_lt.1 fun h => ht ((hmem _).2 h)
        simp only [ht, hs, ite_true, ite_false, zero_sub, hg]
        nlinarith [mul_lt_mul_of_pos_left (show ε < χ (src z₀) - χ (tgt z₀) by linarith) hz₀]
    have hsum := hcut S
    rw [Finset.sum_eq_zero fun v _ => hall v] at hsum
    have := Finset.sum_pos' (fun z _ => hterm z) ⟨z₀, Finset.mem_univ z₀, hpos⟩
    linarith
  rw [abs_le]
  constructor
  · linarith [hone u v]
  · linarith [hone v u]

end CutBound


/-! ## The asymmetry shift of the measured weights -/

section MeasuredShift

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
/-- Two hosts on different sides of a set are the ends of an edge that crosses it. -/
private theorem edge_crosses {S : Finset H} (hS : S.Nonempty) (hSc : ∃ b, b ∉ S) :
    ∃ z : Edge H, (edgeTgt z ∈ S ∧ edgeSrc z ∉ S) ∨ (edgeSrc z ∈ S ∧ edgeTgt z ∉ S) := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hSc
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  refine ⟨GenerativeWorld.pairOf a b hab, ?_⟩
  unfold edgeTgt edgeSrc
  rcases GenerativeWorld.refOrientation_pairOf a b hab with h | h <;> rw [h]
  · exact Or.inr ⟨ha, hb⟩
  · exact Or.inl ⟨ha, hb⟩

/-- The grounded system of the complete host graph with positive weights has one solution. -/
theorem grounded_existsUnique {w : Edge H → ℝ} (hw : ∀ z, 0 < w z) (r : H) (b : H → ℝ) :
    ∃! θ : H → ℝ, θ r = 0 ∧ ∀ v, v ≠ r → lapApply edgeSrc edgeTgt w θ v = b v := by
  have href : ∀ v, v ≠ r → 0 < refWeight edgeSrc edgeTgt w r v := by
    intro v hv
    obtain ⟨z₀, -, hz₀⟩ := Finset.exists_min_image Finset.univ w
      ⟨GenerativeWorld.pairOf r v hv.symm, Finset.mem_univ _⟩
    exact (hw z₀).trans_le (le_refWeight (fun z => hz₀ z (Finset.mem_univ z))
      (fun z => (hw z).le) hv)
  obtain ⟨ρ, hρ0, hρ1, hdeg, hρ⟩ := exists_contraction_rate edgeSrc edgeTgt w r
    (fun z => (hw z).le) href
  exact existsUnique_grounded edgeSrc edgeTgt w r (fun z => (hw z).le) hρ0 hρ1 hdeg hρ b

omit [Fintype H] [DecidableEq H] in
/-- **The precision weight of an edge at its least round-trip time** (`measuredWeight`):
`(2 * m.edgeShape z + 1) / R²` for the least round-trip time `R` of the edge, matching
`edgeWeight m f z / 4` identically (exact minimum-variance BLUE weights). -/
def measuredWeight (m : Told H R) (f : Member m) (z : Edge H) : ℝ :=
  (2 * m.edgeShape z + 1) / f.roundTrip (edgeSrc z) (edgeTgt z) ^ 2

omit [Fintype H] [DecidableEq H] in
/-- The measured weight of every edge is positive. -/
theorem measuredWeight_pos (m : Told H R) (f : Member m) (z : Edge H) :
    0 < measuredWeight m f z :=
  div_pos (by linarith [m.edgeShape_pos z]) (sq_pos_of_pos (f.roundTrip_pos _ _))

omit [Fintype H] [DecidableEq H] in
/-- The inverse-variance weight of an edge is `4` times its precision-weighted measured weight. -/
theorem edgeWeight_eq_mul_measuredWeight (m : Told H R) (f : Member m) (z : Edge H) :
    edgeWeight m f z = 4 * measuredWeight m f z := by
  unfold edgeWeight splitWeight measuredWeight
  ring

/-- The solution of the grounded system of the host graph with the measured weights. -/
def measuredSolve (m : Told H R) (f : Member m) (b : H → ℝ) : H → ℝ :=
  Classical.choose (grounded_existsUnique (measuredWeight_pos m f) m.sender b).exists

/-- `measuredSolve` solves the grounded system. -/
theorem measuredSolve_spec (m : Told H R) (f : Member m) (b : H → ℝ) :
    measuredSolve m f b m.sender = 0 ∧ ∀ v, v ≠ m.sender →
      lapApply edgeSrc edgeTgt (measuredWeight m f) (measuredSolve m f b) v = b v :=
  Classical.choose_spec (grounded_existsUnique (measuredWeight_pos m f) m.sender b).exists

/-- **The asymmetry shift of the measured-weight BLUE** (`measuredShift`): the weighted
least-squares fit of the host shifts to the asymmetries `edgeMeas f s` of all edges with the
weights `measuredWeight`, the sender's shift fixed at zero. -/
def measuredShift (m : Told H R) (f : Member m) (s : Edge H → ℝ) : H → ℝ :=
  measuredSolve m f (lapRhs edgeSrc edgeTgt (measuredWeight m f) (edgeMeas f s))

/-- The shift of the sender is zero. -/
theorem measuredShift_sender (m : Told H R) (f : Member m) (s : Edge H → ℝ) :
    measuredShift m f s m.sender = 0 :=
  (measuredSolve_spec m f _).1

/-- The shift solves the normal equations of the host graph with the measured weights. -/
theorem measuredShift_normal (m : Told H R) (f : Member m) (s : Edge H → ℝ) {v : H}
    (hv : v ≠ m.sender) :
    lapApply edgeSrc edgeTgt (measuredWeight m f) (measuredShift m f s) v
      = lapRhs edgeSrc edgeTgt (measuredWeight m f) (edgeMeas f s) v :=
  (measuredSolve_spec m f _).2 v hv

/-- The coefficients of the linear functional `γ` of the shift, as a combination of the
asymmetries of the edges. -/
def measuredCoeff (m : Told H R) (f : Member m) (γ : H → ℝ) : Edge H → ℝ :=
  blueCoeff edgeSrc edgeTgt (measuredWeight m f) (measuredSolve m f γ)

/-- A linear functional of the shift is a fixed combination of the asymmetries of the edges. -/
theorem sum_mul_measuredShift (m : Told H R) (f : Member m) (γ : H → ℝ) (s : Edge H → ℝ) :
    ∑ v, γ v * measuredShift m f s v = ∑ z, measuredCoeff m f γ z * edgeMeas f s z :=
  graphBlue_estimate_eq edgeSrc edgeTgt (measuredWeight m f) m.sender
    (measuredSolve_spec m f γ).1 (measuredSolve_spec m f γ).2 (edgeMeas f s)
    (measuredShift_sender m f s) fun _ hv => measuredShift_normal m f s hv

/-- The shift of one host is a fixed combination of the asymmetries of the edges. -/
theorem measuredShift_eq_sum (m : Told H R) (f : Member m) (h : H) (s : Edge H → ℝ) :
    measuredShift m f s h
      = ∑ z, measuredCoeff m f (fun v => if v = h then 1 else 0) z * edgeMeas f s z := by
  rw [← sum_mul_measuredShift]
  simp

/-- The shift of a host is continuous in the splits. -/
theorem continuous_measuredShift (m : Told H R) (f : Member m) (h : H) :
    Continuous fun s => measuredShift m f s h := by
  simp_rw [measuredShift_eq_sum]
  refine continuous_finsetSum _ fun z _ => continuous_const.mul ?_
  unfold edgeMeas
  exact (continuous_const.sub (continuous_apply z)).mul continuous_const

/-- **The asymmetry shift has mean zero** (`integral_measuredShift`) under the split prior. -/
theorem integral_measuredShift (m : Told H R) (f : Member m) (h : H) :
    ∫ s, measuredShift m f s h ∂(splitPrior m) = 0 := by
  simp_rw [measuredShift_eq_sum]
  rw [integral_finsetSum _ fun z _ =>
    ((memLp_edgeMeas m f z).integrable one_le_two).const_mul _]
  simp [integral_const_mul, integral_edgeMeas]

/-- The second moment of a fixed combination of the edge asymmetries. -/
private theorem integral_sq_sum_edgeMeas (m : Told H R) (f : Member m) (a : Edge H → ℝ) :
    Integrable (fun s => (∑ z, a z * edgeMeas f s z) ^ 2) (splitPrior m)
      ∧ ∫ s, (∑ z, a z * edgeMeas f s z) ^ 2 ∂(splitPrior m)
        = linVariance (edgeWeight m f) a := by
  have hY : MemLp (fun s => ∑ z, a z * edgeMeas f s z) 2 (splitPrior m) :=
    memLp_finsetSum _ fun z _ => (memLp_edgeMeas m f z).const_mul (a z)
  refine ⟨hY.integrable_sq, ?_⟩
  have hvar := variance_linEst_eq (edgeWeight m f) (P := splitPrior m) (memLp_edgeMeas m f)
    (fun z z' hzz' => (iIndepFun_edgeMeas m f).indepFun hzz') (variance_edgeMeas m f)
    (fun _ => 0) a
  simp only [zero_add] at hvar
  have hmean : ∫ s, ∑ z, a z * edgeMeas f s z ∂(splitPrior m) = 0 := by
    rw [integral_finsetSum _ fun z _ => ((memLp_edgeMeas m f z).integrable one_le_two).const_mul
      (a z)]
    simp [integral_const_mul, integral_edgeMeas]
  have hsub := variance_eq_sub hY
  rw [hmean, hvar] at hsub
  simp only [Pi.pow_apply] at hsub
  linarith

/-- **Exact minimum-variance equality of `measuredCoeff` (`linVariance_measuredCoeff_eq`):**
because `measuredWeight = edgeWeight / 4`, the precision-weighted BLUE attains the exact
minimum-variance `blueVar m f γ` (factor `1`, zero hybrid shape penalty). -/
theorem linVariance_measuredCoeff_eq (m : Told H R) (f : Member m) (γ : H → ℝ) :
    linVariance (edgeWeight m f) (measuredCoeff m f γ) = blueVar m f γ := by
  have hψ := groundedSolve_spec m f γ
  have hsol : measuredSolve m f γ = fun v => (4 : ℝ) * groundedSolve m f γ v := by
    refine (grounded_existsUnique (measuredWeight_pos m f) m.sender γ).unique
      (measuredSolve_spec m f γ) ⟨by simp [hψ.1], fun v hv => ?_⟩
    have hlap : lapApply edgeSrc edgeTgt (measuredWeight m f)
          (fun u => 4 * groundedSolve m f γ u) v
        = lapApply edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f γ) v := by
      unfold lapApply
      congr 1 <;> refine Finset.sum_congr rfl fun z _ => ?_ <;>
        (rw [edgeWeight_eq_mul_measuredWeight]; split_ifs <;> ring)
    rw [hlap, hψ.2 v hv]
  have hcf : measuredCoeff m f γ = blueCoeff edgeSrc edgeTgt (edgeWeight m f)
      (groundedSolve m f γ) := by
    funext z
    unfold measuredCoeff blueCoeff
    rw [hsol, edgeWeight_eq_mul_measuredWeight]; ring
  rw [hcf, linVariance_blueCoeff edgeSrc edgeTgt (edgeWeight m f) m.sender (edgeWeight_pos m f)
    hψ.1 hψ.2]
  rfl

/-- Legacy compatibility wrapper: since `linVariance_measuredCoeff_eq` achieves exact factor `1`,
it is bounded by any `(2 * kmax + 1) / (2 * kmin + 1) ≥ 1`. -/
theorem linVariance_measuredCoeff_le (m : Told H R) (f : Member m) {kmin kmax : ℝ}
    (hk0 : 0 ≤ kmin) (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax)
    (γ : H → ℝ) :
    linVariance (edgeWeight m f) (measuredCoeff m f γ)
      ≤ (2 * kmax + 1) / (2 * kmin + 1) * blueVar m f γ := by
  rw [linVariance_measuredCoeff_eq]
  have hψ := groundedSolve_spec m f γ
  have hbv_eq : blueVar m f γ = linVariance (edgeWeight m f)
      (blueCoeff edgeSrc edgeTgt (edgeWeight m f) (groundedSolve m f γ)) :=
    (linVariance_blueCoeff edgeSrc edgeTgt (edgeWeight m f) m.sender
      (edgeWeight_pos m f) hψ.1 hψ.2).symm
  by_cases hE : Nonempty (Edge H)
  · obtain ⟨z₀⟩ := hE
    have h1 : (1 : ℝ) ≤ (2 * kmax + 1) / (2 * kmin + 1) := by
      rw [one_le_div (by linarith)]; linarith [(hk z₀).1, (hk z₀).2]
    have hbv : 0 ≤ blueVar m f γ := by
      rw [hbv_eq]
      exact Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (edgeWeight_pos m f z).le
    nlinarith
  · have hb0 : blueVar m f γ = 0 := by
      rw [hbv_eq]
      exact Finset.sum_eq_zero fun z _ => (hE ⟨z⟩).elim
    rw [hb0, mul_zero]

/-- **Exact risk equality of precision-weighted BLUE (`lintegral_shiftCost_measuredShift_eq`):**
attains `blueAsymRisk m f c` identically with factor `1` across wired, Wi-Fi, and hybrid graphs. -/
theorem lintegral_shiftCost_measuredShift_eq (m : Told H R) (f : Member m) (c : Weights)
    (hR : 0 < R) :
    ∫⁻ s, ENNReal.ofReal (Spec.shiftCost c fun r => measuredShift m f s (m.host r))
        ∂(splitPrior m)
      = blueAsymRisk m f c := by
  have hsq : ∀ γ : H → ℝ, ∫⁻ s, ENNReal.ofReal ((∑ v, γ v * measuredShift m f s v) ^ 2)
      ∂(splitPrior m) = ENNReal.ofReal (blueVar m f γ) := fun γ => by
    have h := integral_sq_sum_edgeMeas m f (measuredCoeff m f γ)
    simp_rw [sum_mul_measuredShift]
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall fun s =>
      sq_nonneg _), h.2, linVariance_measuredCoeff_eq]
  have hpt : ∀ s, ENNReal.ofReal (Spec.shiftCost c fun r => measuredShift m f s (m.host r))
      = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostSpread m r v * measuredShift m f s v) ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostIndicator m r v * measuredShift m f s v) ^ 2)) := by
    intro s
    rw [shiftCost_eq_sum_sq m c (measuredShift m f s),
      ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hm : ∀ γ : H → ℝ, Measurable fun s =>
      ENNReal.ofReal ((∑ v, γ v * measuredShift m f s v) ^ 2) := fun γ =>
    ENNReal.measurable_ofReal.comp ((continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_measuredShift m f v)).pow 2).measurable
  have hm' : ∀ r ∈ (Finset.univ : Finset (Fin R)), Measurable fun s =>
      ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostSpread m r v * measuredShift m f s v) ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostIndicator m r v * measuredShift m f s v) ^ 2) := fun r _ =>
    ((hm _).const_mul _).add ((hm _).const_mul _)
  rw [lintegral_congr hpt, lintegral_finsetSum _ hm', blueAsymRisk_eq_sum m f c hR]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lintegral_add_left ((hm _).const_mul _), lintegral_const_mul _ (hm _),
    lintegral_const_mul _ (hm _), hsq, hsq]

/-- **The cost of the asymmetry shift** (`lintegral_shiftCost_measuredShift_le`): if all edge
shapes lie in `[kmin, kmax]`, `kmin ≥ 0`, the mean over the split prior of the cost of the speakers'
shifts is at most `(2 kmax + 1) / (2 kmin + 1)` times `blueAsymRisk`, the risk of the BLUE that is
told the shapes. With equal shapes the factor is one. -/
theorem lintegral_shiftCost_measuredShift_le (m : Told H R) (f : Member m) (c : Weights)
    (hR : 0 < R) {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax) :
    ∫⁻ s, ENNReal.ofReal (Spec.shiftCost c fun r => measuredShift m f s (m.host r))
        ∂(splitPrior m)
      ≤ ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c := by
  have hα : 0 ≤ (2 * kmax + 1) / (2 * kmin + 1) := div_nonneg (by linarith) (by linarith)
  have hm : ∀ γ : H → ℝ, Measurable fun s =>
      ENNReal.ofReal ((∑ v, γ v * measuredShift m f s v) ^ 2) := fun γ =>
    ENNReal.measurable_ofReal.comp ((continuous_finsetSum _ fun v _ =>
      continuous_const.mul (continuous_measuredShift m f v)).pow 2).measurable
  have hsq : ∀ γ : H → ℝ, ∫⁻ s, ENNReal.ofReal ((∑ v, γ v * measuredShift m f s v) ^ 2)
      ∂(splitPrior m)
      ≤ ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * ENNReal.ofReal (blueVar m f γ) := by
    intro γ
    have h := integral_sq_sum_edgeMeas m f (measuredCoeff m f γ)
    simp_rw [sum_mul_measuredShift]
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall fun s =>
      sq_nonneg _), h.2, ← ENNReal.ofReal_mul hα]
    exact ENNReal.ofReal_le_ofReal (linVariance_measuredCoeff_le m f hk0 hk γ)
  have hpt : ∀ s, ENNReal.ofReal (Spec.shiftCost c fun r => measuredShift m f s (m.host r))
      = ∑ r, (ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostSpread m r v * measuredShift m f s v) ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostIndicator m r v * measuredShift m f s v) ^ 2)) := by
    intro s
    rw [shiftCost_eq_sum_sq m c (measuredShift m f s),
      ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have hm' : ∀ r ∈ (Finset.univ : Finset (Fin R)), Measurable fun s =>
      ENNReal.ofReal ((c.sync : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostSpread m r v * measuredShift m f s v) ^ 2)
        + ENNReal.ofReal ((c.tracking : ℝ) / R)
          * ENNReal.ofReal ((∑ v, hostIndicator m r v * measuredShift m f s v) ^ 2) := fun r _ =>
    ((hm _).const_mul _).add ((hm _).const_mul _)
  rw [lintegral_congr hpt, lintegral_finsetSum _ hm', blueAsymRisk_eq_sum m f c hR,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [lintegral_add_left ((hm _).const_mul _), lintegral_const_mul _ (hm _),
    lintegral_const_mul _ (hm _), mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ENNReal.ofReal ((c.sync : ℝ) / R) * (ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1))
          * ENNReal.ofReal (blueVar m f (hostSpread m r))) := by gcongr; exact hsq _
      _ = _ := by ring
  · calc _ ≤ ENNReal.ofReal ((c.tracking : ℝ) / R)
          * (ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1))
            * ENNReal.ofReal (blueVar m f (hostIndicator m r))) := by gcongr; exact hsq _
      _ = _ := by ring

/-- **With equal shapes the measured weights are as good as the true ones**
(`measuredShift_eq_blueShift`): if all edges have the same shape, the shift with the measured
weights is the exact BLUE `blueShift`. -/
theorem measuredShift_eq_blueShift (m : Told H R) (f : Member m) {k : ℝ}
    (_hk : ∀ z : Edge H, m.edgeShape z = k) (s : Edge H → ℝ) :
    measuredShift m f s = blueShift m f s := by
  refine groundedSolve_eq_of (measuredShift_sender m f s) fun v hv => ?_
  have hw : edgeWeight m f = fun z => 4 * measuredWeight m f z := by
    funext z; exact edgeWeight_eq_mul_measuredWeight m f z
  have h := measuredShift_normal m f s hv
  have hL : lapApply edgeSrc edgeTgt (edgeWeight m f) (measuredShift m f s) v
      = 4 * lapApply edgeSrc edgeTgt (measuredWeight m f) (measuredShift m f s) v := by
    rw [hw]; unfold lapApply
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  have hRhs : lapRhs edgeSrc edgeTgt (edgeWeight m f) (edgeMeas f s) v
      = 4 * lapRhs edgeSrc edgeTgt (measuredWeight m f) (edgeMeas f s) v := by
    rw [hw]; unfold lapRhs
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [hL, hRhs, h]

end MeasuredShift

/-! ## The exact graph BLUE on the complete host graph -/

section PairGraph

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The net flow into host `v` of a flow on the edges of the complete graph, as a sum over the
other hosts. -/
private theorem edge_div_eq (F : H → H → ℝ) (hF : ∀ u v, u ≠ v → F u v = -F v u) (v : H) :
    (∑ z : Edge H, if edgeTgt z = v then F (edgeSrc z) (edgeTgt z) else 0)
        - (∑ z : Edge H, if edgeSrc z = v then F (edgeSrc z) (edgeTgt z) else 0)
      = ∑ u ∈ Finset.univ.erase v, F u v := by
  rw [← Finset.sum_sub_distrib, Finset.sum_subtype (p := fun u => u ≠ v) (Finset.univ.erase v)
    (by simp) fun u => F u v]
  symm
  refine Finset.sum_of_injOn (fun u : {u // u ≠ v} => GenerativeWorld.pairOf u.1 v u.2) ?_ ?_ ?_ ?_
  · intro a _ b _ hab
    have h : s(a.1, v) = s(b.1, v) := congrArg Subtype.val hab
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Subtype.ext h1
    · exact absurd h1 a.2
  · intro a _
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro z _ hz
    have hs : edgeSrc z ≠ v := by
      intro hs
      apply hz
      have ht : edgeTgt z ≠ v := fun ht => edgeSrc_ne_edgeTgt z (hs.trans ht.symm)
      refine ⟨⟨edgeTgt z, ht⟩, Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext ?_⟩
      show s(edgeTgt z, v) = z.1
      rw [← mk_edgeSrc_edgeTgt z, hs, Sym2.eq_swap]
    have ht : edgeTgt z ≠ v := by
      intro ht
      apply hz
      refine ⟨⟨edgeSrc z, hs⟩, Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext ?_⟩
      show s(edgeSrc z, v) = z.1
      rw [← mk_edgeSrc_edgeTgt z, ht]
    simp [hs, ht]
  · intro a _
    have ha := a.2
    rcases GenerativeWorld.refOrientation_pairOf a.1 v a.2 with h | h
    · have hs : edgeSrc (GenerativeWorld.pairOf a.1 v a.2) = a.1 := by unfold edgeSrc; rw [h]
      have ht : edgeTgt (GenerativeWorld.pairOf a.1 v a.2) = v := by unfold edgeTgt; rw [h]
      simp [hs, ht, ha]
    · have hs : edgeSrc (GenerativeWorld.pairOf a.1 v a.2) = v := by unfold edgeSrc; rw [h]
      have ht : edgeTgt (GenerativeWorld.pairOf a.1 v a.2) = a.1 := by unfold edgeTgt; rw [h]
      simp only [hs, ht, ha, ite_true, ite_false, zero_sub]
      rw [hF v a.1 (Ne.symm ha), neg_neg]

/-- The net flow into host `v` over ordered pairs is twice that over the edges. -/
private theorem pair_div_eq (F : H → H → ℝ) (hF : ∀ u v, u ≠ v → F u v = -F v u) (v : H) :
    (∑ p : H × H, if p.2 = v then F p.1 p.2 else 0)
        - (∑ p : H × H, if p.1 = v then F p.1 p.2 else 0)
      = 2 * ((∑ z : Edge H, if edgeTgt z = v then F (edgeSrc z) (edgeTgt z) else 0)
        - (∑ z : Edge H, if edgeSrc z = v then F (edgeSrc z) (edgeTgt z) else 0)) := by
  rw [edge_div_eq F hF v, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun a b => if a = v then F a b else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), sub_self, zero_add,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hF v u (Finset.ne_of_mem_erase hu).symm]
  ring

/-- **The exact graph BLUE on the complete host graph, with errors that do not depend on the
weights** (`exactGraphBlue_error_le_card`). Let `exactGraphBlue` fit pairwise measurements `A`
(antisymmetric) with positive symmetric weights `W`. Let every edge `z` measure the difference of
`θ` across it minus `x z` up to `εp`, let `W` be within the relative error `η` of weights `w₀`, let
`|x z| ≤ X`, and let `ψ` be the grounded solution for `x` with the weights `w₀`. Then every host's
estimate is within `(n - 1) (εp + η n X)` of `θ - ψ`, for the number `n` of hosts. The
contraction-rate bound `ExactLaplacian.exactGraphBlue_error_le` grows with the ratio of the weights
instead. -/
theorem exactGraphBlue_error_le_card {nonSender : List H} {r : H}
    (hc : CoversNonSender nonSender r) {W A : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u)
    (hW : ∀ u v, u ≠ v → 0 < W u v) (hA : ∀ u v, u ≠ v → A u v = -A v u)
    {w₀ x : Edge H → ℝ} (hw₀ : ∀ z, 0 < w₀ z) {η εp X : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ z, |W (edgeSrc z) (edgeTgt z) - w₀ z| ≤ η * W (edgeSrc z) (edgeTgt z))
    (hεp : 0 ≤ εp) (hX0 : 0 ≤ X) (hX : ∀ z, |x z| ≤ X) {θ ψ : H → ℝ} (hθr : θ r = 0)
    (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply edgeSrc edgeTgt w₀ ψ v = lapRhs edgeSrc edgeTgt w₀ x v)
    (hy : ∀ z, |A (edgeSrc z) (edgeTgt z) - (θ (edgeTgt z) - θ (edgeSrc z) - x z)| ≤ εp) (u : H) :
    |exactGraphBlue nonSender r W A u - (θ u - ψ u)|
      ≤ ((Fintype.card H : ℝ) - 1) * (εp + η * (Fintype.card H * X)) := by
  set n : ℝ := (Fintype.card H : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]; exact_mod_cast Fintype.card_pos_iff.2 ⟨r⟩
  have hcross : ∀ {w : Edge H → ℝ}, (∀ z, 0 < w z) → ∀ S : Finset H, S.Nonempty → Sᶜ.Nonempty →
      ∃ z, 0 < w z ∧ ((edgeTgt z ∈ S ∧ edgeSrc z ∉ S) ∨ (edgeSrc z ∈ S ∧ edgeTgt z ∉ S)) := by
    intro w hw S hS hSc
    obtain ⟨b, hb⟩ := hSc
    obtain ⟨z, hz⟩ := edge_crosses hS ⟨b, Finset.mem_compl.1 hb⟩
    exact ⟨z, hw z, hz⟩
  -- the solution for `x` with the weights `w₀` fits `x` up to `n X`
  have hψfit : ∀ z, |ψ (edgeTgt z) - ψ (edgeSrc z) - x z| ≤ n * X := by
    intro z
    have h := abs_sub_le_of_flow edgeSrc edgeTgt (w := w₀) (ρ := fun z => w₀ z * x z)
      (fun z => (hw₀ z).le) (hcross hw₀) r (ε := X)
      (fun z => by rw [abs_mul, abs_of_pos (hw₀ z)]
                   exact mul_le_mul_of_nonneg_left (hX z) (hw₀ z).le)
      (χ := ψ) hψ hX0 (edgeTgt z) (edgeSrc z)
    calc |ψ (edgeTgt z) - ψ (edgeSrc z) - x z|
        ≤ |ψ (edgeTgt z) - ψ (edgeSrc z)| + |x z| := abs_sub _ _
      _ ≤ (n - 1) * X + X := add_le_add h (hX z)
      _ = n * X := by ring
  -- the normal equations of the estimate on the edges
  set w' : Edge H → ℝ := fun z => W (edgeSrc z) (edgeTgt z) with hw'
  set y : Edge H → ℝ := fun z => A (edgeSrc z) (edgeTgt z) with hy'
  have hw'pos : ∀ z, 0 < w' z := fun z => hW _ _ (edgeSrc_ne_edgeTgt z)
  have hL : ∀ θ v, lapApply Prod.fst Prod.snd (fun p : H × H => W p.1 p.2) θ v
      = 2 * lapApply edgeSrc edgeTgt w' θ v := fun θ v =>
    pair_div_eq (fun a b => W a b * (θ b - θ a)) (fun a b hab => by
      rw [hWs a b hab]; ring) v
  have hRhs : ∀ v, lapRhs Prod.fst Prod.snd (fun p : H × H => W p.1 p.2)
      (fun p : H × H => A p.1 p.2) v = 2 * lapRhs edgeSrc edgeTgt w' y v := fun v =>
    pair_div_eq (fun a b => W a b * A a b) (fun a b hab => by
      rw [hWs a b hab, hA a b hab]; ring) v
  have hconn : ∀ v : H, Relation.ReflTransGen (fun a b => 0 < W a b ∨ 0 < W b a) r v := by
    intro v
    by_cases hv : r = v
    · rw [hv]
    · exact Relation.ReflTransGen.single (Or.inl (hW r v hv))
  obtain ⟨hφr, hφ⟩ := exactGraphBlue_graph_spec hc (two_ne_zero) (fun a b hab => (hW a b hab).le)
    hconn hL hRhs
  set φ := exactGraphBlue nonSender r W A with hφdef
  have hB0 : 0 ≤ εp + η * (n * X) :=
    add_nonneg hεp (mul_nonneg hη0 (mul_nonneg (by linarith) hX0))
  have h := abs_sub_le_of_flow edgeSrc edgeTgt (w := w')
    (ρ := fun z => w' z * ((y z - (θ (edgeTgt z) - θ (edgeSrc z) - x z))
      + (w' z - w₀ z) / w' z * (ψ (edgeTgt z) - ψ (edgeSrc z) - x z)))
    (fun z => (hw'pos z).le) (hcross hw'pos) r (ε := εp + η * (n * X))
    (fun z => by
      rw [abs_mul, abs_of_pos (hw'pos z)]
      refine mul_le_mul_of_nonneg_left ?_ (hw'pos z).le
      have h1 : |(w' z - w₀ z) / w' z| ≤ η := by
        rw [abs_div, abs_of_pos (hw'pos z), div_le_iff₀ (hw'pos z)]
        exact hη z
      exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
        (add_le_add (hy z) (mul_le_mul h1 (hψfit z) (abs_nonneg _) hη0)))
    (χ := fun v => φ v - θ v + ψ v)
    (fun v hv => Unisono.Solutions.Optimal.V2.lapApply_sub_add_eq edgeSrc edgeTgt
      (fun z => (hw'pos z).ne') (hφ v hv) (hψ v hv)) hB0 u r
  simp only [hφr, hθr, hψr] at h
  calc |φ u - (θ u - ψ u)| = |φ u - θ u + ψ u - (0 - 0 + 0)| := by congr 1; ring
    _ ≤ _ := h

/-- **Slopes of the exact graph BLUE** (`exactGraphBlue_slope_error_le_card`): if every edge
measures the difference of `σ` across it up to `ε`, every host's estimate is within `(n - 1) ε` of
`σ`, for the number `n` of hosts and any positive symmetric weights. -/
theorem exactGraphBlue_slope_error_le_card {nonSender : List H} {r : H}
    (hc : CoversNonSender nonSender r) {W A : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u)
    (hW : ∀ u v, u ≠ v → 0 < W u v) (hA : ∀ u v, u ≠ v → A u v = -A v u) {ε : ℝ} (hε : 0 ≤ ε)
    {σ : H → ℝ} (hσr : σ r = 0)
    (hy : ∀ z : Edge H, |A (edgeSrc z) (edgeTgt z) - (σ (edgeTgt z) - σ (edgeSrc z))| ≤ ε)
    (u : H) :
    |exactGraphBlue nonSender r W A u - σ u| ≤ ((Fintype.card H : ℝ) - 1) * ε := by
  have h := exactGraphBlue_error_le_card hc hWs hW hA
    (w₀ := fun z => W (edgeSrc z) (edgeTgt z)) (x := fun _ => 0) (η := 0) (X := 0) (εp := ε)
    (θ := σ) (ψ := fun _ => 0) (fun z => hW _ _ (edgeSrc_ne_edgeTgt z)) le_rfl
    (fun z => by simp) hε le_rfl (fun z => by simp) hσr rfl
    (fun v _ => by simp [lapApply, lapRhs]) (fun z => by simpa using hy z) u
  simpa using h

end PairGraph

/-! ## The graph BLUE of the algorithm -/

section BlueSolve

variable {H : Type} {R : ℕ} {K : Type}

/-- **A clock graph with one estimate per pair** (`EdgesOk`): no estimate links a host to itself,
and no two estimates of the list link the same two hosts, in either order. `setEdge` and
`freshEdges` keep this. -/
structure EdgesOk (edges : List (H × H × EdgeEst K)) : Prop where
  /-- No estimate links a host to itself. -/
  ne : ∀ x ∈ edges, x.1 ≠ x.2.1
  /-- Two estimates of the list link different pairs of hosts. -/
  once : edges.Pairwise fun x y =>
    ¬ ((x.1 = y.1 ∧ x.2.1 = y.2.1) ∨ (x.1 = y.2.1 ∧ x.2.1 = y.1))

/-- The empty graph has one estimate per pair. -/
theorem EdgesOk.nil : EdgesOk ([] : List (H × H × EdgeEst K)) :=
  ⟨fun _ hx => absurd hx List.not_mem_nil, List.Pairwise.nil⟩

/-- A sublist of a graph with one estimate per pair has one estimate per pair. -/
theorem EdgesOk.sublist {edges edges' : List (H × H × EdgeEst K)} (h : EdgesOk edges)
    (hs : edges'.Sublist edges) : EdgesOk edges' :=
  ⟨fun x hx => h.ne x (hs.subset hx), h.once.sublist hs⟩

/-- Replacing the estimate of a pair keeps one estimate per pair. -/
theorem EdgesOk.setEdge [DecidableEq H] {edges : List (H × H × EdgeEst K)} (h : EdgesOk edges)
    {u v : H} (huv : u ≠ v) (e : EdgeEst K) : EdgesOk (setEdge edges u v e) := by
  unfold Adaptive.setEdge
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.ne x (List.mem_of_mem_filter hx)
    · rw [List.mem_singleton.1 hx]
      exact huv
  · rw [List.pairwise_append]
    refine ⟨h.once.sublist List.filter_sublist, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.1 hy]
    have := (List.mem_filter.1 hx).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    exact this

/-- Reversing an estimate twice gives it back. -/
theorem EdgeEst.reverse_reverse [InvolutiveNeg K] (e : EdgeEst K) : e.reverse.reverse = e := by
  simp [EdgeEst.reverse]

/-- With one estimate per pair, the lookups of a pair in its two orders are each other's
reverse. -/
theorem edgeLookup_swap [DecidableEq H] [InvolutiveNeg K] {edges : List (H × H × EdgeEst K)}
    (h : EdgesOk edges) {u v : H} (huv : u ≠ v) :
    edgeLookup edges v u = (edgeLookup edges u v).map EdgeEst.reverse := by
  have hsymm : Std.Symm fun x y : H × H × EdgeEst K =>
      ¬ ((x.1 = y.1 ∧ x.2.1 = y.2.1) ∨ (x.1 = y.2.1 ∧ x.2.1 = y.1)) := by
    refine ⟨fun x y hxy hyx => hxy ?_⟩
    rcases hyx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  unfold edgeLookup
  cases h₁ : edges.find? fun e => decide (e.1 = u ∧ e.2.1 = v) with
  | none =>
    cases h₂ : edges.find? fun e => decide (e.1 = v ∧ e.2.1 = u) with
    | none => rfl
    | some e => simp [EdgeEst.reverse_reverse]
  | some e =>
    cases h₂ : edges.find? fun e => decide (e.1 = v ∧ e.2.1 = u) with
    | none => rfl
    | some e' =>
      exfalso
      have hm := List.mem_of_find?_eq_some h₁
      have hm' := List.mem_of_find?_eq_some h₂
      have he := List.find?_some h₁
      have he' := List.find?_some h₂
      simp only [decide_eq_true_eq] at he he'
      have hne : e ≠ e' := fun hee => huv (by rw [← he.1, hee, he'.1])
      exact h.once.forall hm hm' hne (Or.inr ⟨by rw [he.1, he'.2], by rw [he.2, he'.1]⟩)

/-- The estimate that `setEdge` stores is the one that the lookup finds. -/
theorem setEdge_lookup_self [DecidableEq H] [Neg K] (edges : List (H × H × EdgeEst K))
    (u v : H) (e : EdgeEst K) : edgeLookup (setEdge edges u v e) u v = some e := by
  unfold edgeLookup Adaptive.setEdge
  have h : ((edges.filter fun x =>
      !decide ((x.1 = u ∧ x.2.1 = v) ∨ (x.1 = v ∧ x.2.1 = u))) ++ [(u, v, e)]).find?
        (fun e => decide (e.1 = u ∧ e.2.1 = v)) = some (u, v, e) := by
    rw [List.find?_append]
    have hnone : (edges.filter fun x =>
        !decide ((x.1 = u ∧ x.2.1 = v) ∨ (x.1 = v ∧ x.2.1 = u))).find?
          (fun e => decide (e.1 = u ∧ e.2.1 = v)) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := (List.mem_filter.1 hx).2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_or] at this
      simpa using this.1
    rw [hnone]
    simp
  rw [h]

variable [DecidableEq H]

/-- The remote hosts of the algorithm are the hosts other than the sender, each once. -/
theorem remotes_coversNonSender {m : Told H R} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    CoversNonSender (ToldConfig.ofTold m).remotes m.sender where
  nodup := (List.nodup_dedup _).filter _
  sender_not_mem := fun h => by
    have := (List.mem_filter.1 h).2
    simp [ToldConfig.ofTold] at this
  mem_of_ne := fun h hne => by
    refine List.mem_filter.2 ⟨List.mem_dedup.2 ?_, decide_eq_true hne⟩
    rcases hex h with rfl | ⟨r, rfl⟩
    · exact absurd rfl hne
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)

variable [Fintype H]

omit [Fintype H] in
/-- The asymmetry of an edge, in the order of the edge, is its asymmetry measurement. -/
theorem asymOffset_leastDelay_edge {m : Told H R} {f : Member m} {d : Draw H R}
    (hswap : ∀ i j, d.split i j + d.split j i = 1) (z : Edge H) :
    asymOffset (Draw.leastDelay d f (edgeSrc z) (edgeTgt z))
        (Draw.leastDelay d f (edgeTgt z) (edgeSrc z)) = edgeMeas f d.edgeSplits z := by
  have h := hswap (edgeSrc z) (edgeTgt z)
  unfold asymOffset Draw.leastDelay edgeMeas
  rw [f.roundTrip_symm (edgeTgt z) (edgeSrc z),
    show d.split (edgeTgt z) (edgeSrc z) = 1 - d.split (edgeSrc z) (edgeTgt z) by linarith,
    show d.edgeSplits z = d.split (edgeSrc z) (edgeTgt z) from rfl]
  ring

/-- The measured weight of a round-trip time within the relative error `ζ` of the least one is
within the relative error `2 ζ + ζ²` of the measured weight of the least one. -/
theorem abs_measuredEdgeWeight_sub_le {floor rtt Rt ζ : ℝ} (hfl0 : 0 < floor) (hfl : floor ≤ rtt)
    (hR : 0 < Rt) (hζ0 : 0 ≤ ζ) (hlo : (1 - ζ) * Rt ≤ rtt) (hhi : rtt ≤ (1 + ζ) * Rt) :
    |measuredEdgeWeight floor rtt - 1 / Rt ^ 2|
      ≤ (2 * ζ + ζ ^ 2) * measuredEdgeWeight floor rtt := by
  have hrtt : 0 < rtt := hfl0.trans_le hfl
  rw [measuredEdgeWeight_eq_inv_sq hfl]
  have hR2 : 0 < Rt ^ 2 := sq_pos_of_pos hR
  have hr2 : 0 < rtt ^ 2 := sq_pos_of_pos hrtt
  have hup : rtt ^ 2 ≤ (1 + ζ) ^ 2 * Rt ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hrtt.le hhi 2
  have hdown : (1 - (2 * ζ + ζ ^ 2)) * Rt ^ 2 ≤ rtt ^ 2 := by
    by_cases h1 : 0 ≤ 1 - ζ
    · have : (1 - ζ) ^ 2 * Rt ^ 2 ≤ rtt ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg h1 hR.le) hlo 2
      nlinarith
    · nlinarith [sq_nonneg ζ]
  have e : 1 / rtt ^ 2 - 1 / Rt ^ 2 = (1 - rtt ^ 2 / Rt ^ 2) * (1 / rtt ^ 2) := by
    field_simp
  have hq1 : rtt ^ 2 / Rt ^ 2 ≤ (1 + ζ) ^ 2 := (div_le_iff₀ hR2).2 hup
  have hq2 : 1 - (2 * ζ + ζ ^ 2) ≤ rtt ^ 2 / Rt ^ 2 := (le_div_iff₀ hR2).2 hdown
  rw [e, abs_mul, abs_of_pos (one_div_pos.2 hr2)]
  refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.2 hr2).le
  rw [abs_le]
  constructor <;> nlinarith

/-- **Offset error of the algorithm's graph BLUE** (`blueSolve_offset_error_le`). Let the clock
graph have one estimate per pair (`EdgesOk`) and a fresh estimate of every pair. Let every
estimate, carried to the sender's reading `now`, be within `εp` of the difference
`θ v - θ u` of the hosts' offsets minus the asymmetry of the pair's least delays; let its least
measured round-trip time be at least the floor and within the relative error `ζ` of the pair's
least round-trip time; and let half of every round-trip time be at most `X`. Then every host's
offset of `blueSolve` is within `(n - 1) (εp + (2 ζ + ζ²) n X)` of `θ` minus the asymmetry shift
`measuredShift`, for the number `n` of hosts. The weights read only measured round-trip times. -/
theorem blueSolve_offset_error_le {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R}
    (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hmem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1) (p : ProtocolParams ℝ)
    (hfl : 0 < p.rttFloor) {edges : List (H × H × EdgeEst ℝ)} (hok : EdgesOk edges) {now : ℝ}
    {θ : H → ℝ} (hθ : θ m.sender = 0) {εp ζ X : ℝ} (hεp : 0 ≤ εp) (hζ : 0 ≤ ζ)
    (hX : ∀ u v, f.roundTrip u v / 2 ≤ X)
    (hedge : ∀ u v, u ≠ v → ∃ e, edgeLookup (freshEdges p.adaptTime now edges) u v = some e
      ∧ |e.offsetAt now - (θ v - θ u
          - asymOffset (Draw.leastDelay d f u v) (Draw.leastDelay d f v u))| ≤ εp
      ∧ p.rttFloor ≤ e.minRtt ∧ (1 - ζ) * f.roundTrip u v ≤ e.minRtt
      ∧ e.minRtt ≤ (1 + ζ) * f.roundTrip u v) (h : H) :
    |(blueSolve (ToldConfig.ofTold m) p edges now h).1 - (θ h - measuredShift m f d.edgeSplits h)|
      ≤ ((Fintype.card H : ℝ) - 1) * (εp + (2 * ζ + ζ ^ 2) * (Fintype.card H * X)) := by
  set active := freshEdges p.adaptTime now edges with hactive
  have hok' : EdgesOk active := hok.sublist List.filter_sublist
  have hswapL : ∀ {u v : H}, u ≠ v → edgeLookup active v u
      = (edgeLookup active u v).map EdgeEst.reverse := fun huv => edgeLookup_swap hok' huv
  have hX0 : 0 ≤ X := by
    have := (f.roundTrip_pos m.sender m.sender).le
    linarith [hX m.sender m.sender]
  unfold blueSolve
  dsimp only
  refine exactGraphBlue_error_le_card (remotes_coversNonSender hex) ?_ ?_ ?_
    (w₀ := measuredWeight m f) (x := edgeMeas f d.edgeSplits) (measuredWeight_pos m f)
    (by positivity) ?_ hεp hX0 ?_ hθ (measuredShift_sender m f _)
    (fun v hv => measuredShift_normal m f _ hv) ?_ h
  · intro u v huv
    obtain ⟨e, he, -⟩ := hedge u v huv
    rw [ite_eq_right huv, ite_eq_right huv.symm, ← hactive, hswapL huv, he]
    simp only [Option.map_some, Option.getD_some, EdgeEst.reverse, ToldConfig.ofTold,
      m.pairShape_symm u v]
  · intro u v huv
    obtain ⟨e, he, -⟩ := hedge u v huv
    rw [ite_eq_right huv, ← hactive, he]
    simp only [Option.map_some, Option.getD_some, ToldConfig.ofTold]
    exact mul_pos (by linarith [m.pairShape_pos u v]) (measuredEdgeWeight_pos hfl _)
  · intro u v huv
    obtain ⟨e, he, -⟩ := hedge u v huv
    rw [← hactive, hswapL huv, he]
    simp only [Option.map_some, Option.getD_some, EdgeEst.offsetAt, EdgeEst.reverse]
    ring
  · intro z
    have huv := edgeSrc_ne_edgeTgt z
    obtain ⟨e, he, -, h1, h2, h3⟩ := hedge _ _ huv
    rw [ite_eq_right huv, ← hactive, he]
    simp only [Option.map_some, Option.getD_some, ToldConfig.ofTold, measuredWeight]
    have hsh : m.pairShape (edgeSrc z) (edgeTgt z) = m.edgeShape z := by
      unfold Told.edgeShape; rw [← (GenerativeWorld.refOrientation H z).2]; rfl
    have hpos : 0 < 2 * m.edgeShape z + 1 := by linarith [m.edgeShape_pos z]
    rw [hsh, show (2 * m.edgeShape z + 1) / f.roundTrip (edgeSrc z) (edgeTgt z) ^ 2
        = (2 * m.edgeShape z + 1) * (1 / f.roundTrip (edgeSrc z) (edgeTgt z) ^ 2) by ring,
      ← mul_sub, abs_mul, abs_of_pos hpos, ← mul_assoc, mul_comm (2 * ζ + ζ ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_measuredEdgeWeight_sub_le hfl h1 (f.roundTrip_pos _ _) hζ h2 h3) hpos.le
  · intro z
    have hR := f.roundTrip_pos (edgeSrc z) (edgeTgt z)
    have hs := hmem (edgeSrc z) (edgeTgt z)
    rw [edgeMeas, show d.edgeSplits z = d.split (edgeSrc z) (edgeTgt z) from rfl, abs_mul,
      abs_of_pos hR]
    have : |1 / 2 - d.split (edgeSrc z) (edgeTgt z)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    nlinarith [hX (edgeSrc z) (edgeTgt z)]
  · intro z
    obtain ⟨e, he, h1, -⟩ := hedge _ _ (edgeSrc_ne_edgeTgt z)
    rw [← hactive, he]
    simp only [Option.map_some, Option.getD_some]
    rw [← asymOffset_leastDelay_edge hswap z]
    exact h1

/-- **Slope error of the algorithm's graph BLUE** (`blueSolve_slope_error_le`): if every pair has a
fresh estimate whose slope is within `ε` of the difference `σ v - σ u`, every host's slope of
`blueSolve` is within `(n - 1) ε` of `σ`, for the number `n` of hosts. -/
theorem blueSolve_slope_error_le {m : Told H R}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (p : ProtocolParams ℝ)
    (hfl : 0 < p.rttFloor) {edges : List (H × H × EdgeEst ℝ)} (hok : EdgesOk edges) {now : ℝ}
    {σ : H → ℝ} (hσ : σ m.sender = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hedge : ∀ u v, u ≠ v → ∃ e, edgeLookup (freshEdges p.adaptTime now edges) u v = some e
      ∧ |e.slope - (σ v - σ u)| ≤ ε) (h : H) :
    |(blueSolve (ToldConfig.ofTold m) p edges now h).2 - σ h|
      ≤ ((Fintype.card H : ℝ) - 1) * ε := by
  set active := freshEdges p.adaptTime now edges with hactive
  have hok' : EdgesOk active := hok.sublist List.filter_sublist
  unfold blueSolve
  dsimp only
  refine exactGraphBlue_slope_error_le_card (remotes_coversNonSender hex) ?_ ?_ ?_ hε hσ ?_ h
  · intro u v huv
    obtain ⟨e, he, -⟩ := hedge u v huv
    rw [ite_eq_right huv, ite_eq_right huv.symm, ← hactive, edgeLookup_swap hok' huv, he]
    simp only [Option.map_some, Option.getD_some, EdgeEst.reverse, ToldConfig.ofTold,
      m.pairShape_symm u v]
  · intro u v huv
    obtain ⟨e, he, -⟩ := hedge u v huv
    rw [ite_eq_right huv, ← hactive, he]
    simp only [Option.map_some, Option.getD_some, ToldConfig.ofTold]
    exact mul_pos (by linarith [m.pairShape_pos u v]) (measuredEdgeWeight_pos hfl _)
  · intro u v huv
    obtain ⟨e, he, -⟩ := hedge u v huv
    rw [← hactive, edgeLookup_swap hok' huv, he]
    simp [EdgeEst.reverse]
  · intro z
    obtain ⟨e, he, h1⟩ := hedge _ _ (edgeSrc_ne_edgeTgt z)
    rw [← hactive, he]
    simpa using h1

end BlueSolve

/-! ## The risk of the asymmetry shift -/

section MeasuredRisk

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}

/-- The two definitions of the cost of a shift agree. -/
theorem shiftCost_eq (c : Weights) (x : Fin R → ℝ) :
    Unisono.Solutions.Optimal.V2.shiftCost c x = Spec.shiftCost c x := by
  unfold Unisono.Solutions.Optimal.V2.shiftCost Spec.shiftCost Unisono.Solutions.Optimal.V2.varFin
    Unisono.Solutions.Optimal.V2.meanFin Spec.varFin Spec.meanFin
  simp only [div_eq_inv_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The cost of the speakers' asymmetry shifts is integrable under the split prior. -/
theorem integrable_shiftCost_measuredShift (m : Told H R) (f : Member m) (c : Weights) :
    Integrable (fun s => Spec.shiftCost c fun r => measuredShift m f s (m.host r))
      (splitPrior m) := by
  simp_rw [fun s => shiftCost_eq_sum_sq m c (measuredShift m f s), sum_mul_measuredShift]
  exact integrable_finsetSum _ fun r _ =>
    ((integral_sq_sum_edgeMeas m f _).1.const_mul _).add
      ((integral_sq_sum_edgeMeas m f _).1.const_mul _)

/-- The shift of a host is at most `(n - 1) X` when half of every round-trip time is at most `X`,
for the number `n` of hosts. -/
theorem abs_measuredShift_le (m : Told H R) (f : Member m) {X : ℝ}
    (hX : ∀ u v, f.roundTrip u v / 2 ≤ X) {s : Edge H → ℝ} (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1)
    (h : H) : |measuredShift m f s h| ≤ ((Fintype.card H : ℝ) - 1) * X := by
  have hX0 : 0 ≤ X := by
    have := (f.roundTrip_pos m.sender m.sender).le
    linarith [hX m.sender m.sender]
  have hmeas : ∀ z : Edge H, |edgeMeas f s z| ≤ X := by
    intro z
    have hR := f.roundTrip_pos (edgeSrc z) (edgeTgt z)
    have hz := hs z
    rw [edgeMeas, abs_mul, abs_of_pos hR]
    have : |1 / 2 - s z| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    nlinarith [hX (edgeSrc z) (edgeTgt z)]
  have hd := abs_sub_le_of_flow edgeSrc edgeTgt (w := measuredWeight m f)
    (ρ := fun z => measuredWeight m f z * edgeMeas f s z) (fun z => (measuredWeight_pos m f z).le)
    (fun S hS hSc => by
      obtain ⟨b, hb⟩ := hSc
      obtain ⟨z, hz⟩ := edge_crosses hS ⟨b, Finset.mem_compl.1 hb⟩
      exact ⟨z, measuredWeight_pos m f z, hz⟩) m.sender (ε := X)
    (fun z => by
      rw [abs_mul, abs_of_pos (measuredWeight_pos m f z)]
      exact mul_le_mul_of_nonneg_left (hmeas z) (measuredWeight_pos m f z).le)
    (χ := measuredShift m f s) (fun v hv => measuredShift_normal m f s hv) hX0 h m.sender
  rwa [measuredShift_sender, sub_zero] at hd

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- The splits of a random draw are measurable and have the split prior as their law. -/
private theorem edgeSplits_law (hD : Prior m f P D) :
    AEMeasurable (fun ω => (D ω).edgeSplits) P
      ∧ P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
  let o := GenerativeWorld.refOrientation H
  have hprob : IsProbabilityMeasure P := hD.prob
  have hX : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
    measurable_edgeSplits.comp_aemeasurable hD.aemeasurable
  have hind : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
    (hD.independent o).precomp fun _ _ h => by injection h
  have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
    fun z => (Measure.isProbabilityMeasure_map_iff (hX.eval z)).mpr hprob
  refine ⟨hX, ?_⟩
  rw [hind.map_fun_eq_infinitePi_map₀ hX, Measure.infinitePi_eq_pi]
  congr 1
  funext z
  have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
    z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
  rw [m.edgeShape_orient o z]
  exact (hD.split_law _ _ hne).map_eq

/-- **The clock offsets of the measured-weight graph BLUE: an unbiased shift and a small residual**
(`measuredBlue_shiftCost_le`). Let `δ ω h` be the asymmetry shift `measuredShift` of host `h` for
the splits of the draw of outcome `ω`, and let all edge shapes lie in `[kmin, kmax]`, `0 ≤ kmin`.
* Every host's shift is integrable with mean zero, and the cost of the speakers' shifts is
  integrable.
* The mean of that cost is at most `(2 kmax + 1) / (2 kmin + 1)` times `blueAsymRisk`, the risk of
  the BLUE that is told the shapes. For equal shapes the factor is one.
* In every outcome, if the sender's graph `edges` has a fresh estimate of every pair that is within
  `εp` of the difference of the hosts' offsets `θ` minus the asymmetry of the pair's least delays,
  and whose measured round-trip time is at least the floor and between `1 - ζ` and `1 + ζ` times the
  least round-trip time, the offsets of `blueSolve` are within `(n - 1) (εp + (2 ζ + ζ²) n X)` of
  `θ - δ ω`, for `n` hosts and `X` at least half of every round-trip time. -/
theorem measuredBlue_shiftCost_le (hD : Prior m f P D) (c : Weights) (hR : 0 < R)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {kmin kmax : ℝ} (hk0 : 0 ≤ kmin)
    (hk : ∀ z : Edge H, kmin ≤ m.edgeShape z ∧ m.edgeShape z ≤ kmax) (hkk : kmin ≤ kmax) :
    (∀ h, Integrable (fun ω => measuredShift m f (D ω).edgeSplits h) P
        ∧ ∫ ω, measuredShift m f (D ω).edgeSplits h ∂P = 0)
      ∧ Integrable (fun ω =>
          Spec.shiftCost c fun r => measuredShift m f (D ω).edgeSplits (m.host r)) P
      ∧ ∫⁻ ω, ENNReal.ofReal
            (Spec.shiftCost c fun r => measuredShift m f (D ω).edgeSplits (m.host r)) ∂P
          ≤ ENNReal.ofReal ((2 * kmax + 1) / (2 * kmin + 1)) * blueAsymRisk m f c
      ∧ ∀ ω (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) (θ : H → ℝ)
          (εp ζ X : ℝ), 0 < p.rttFloor → EdgesOk edges → θ m.sender = 0 → 0 ≤ εp → 0 ≤ ζ →
          (∀ u v, f.roundTrip u v / 2 ≤ X) →
          (∀ u v, u ≠ v → ∃ e, edgeLookup (freshEdges p.adaptTime now edges) u v = some e
            ∧ |e.offsetAt now - (θ v - θ u
                - asymOffset (Draw.leastDelay (D ω) f u v) (Draw.leastDelay (D ω) f v u))| ≤ εp
            ∧ p.rttFloor ≤ e.minRtt ∧ (1 - ζ) * f.roundTrip u v ≤ e.minRtt
            ∧ e.minRtt ≤ (1 + ζ) * f.roundTrip u v) →
          ∀ h, |(blueSolve (ToldConfig.ofTold m) p edges now h).1
              - (θ h - measuredShift m f (D ω).edgeSplits h)|
            ≤ ((Fintype.card H : ℝ) - 1) * (εp + (2 * ζ + ζ ^ 2) * (Fintype.card H * X)) := by
  obtain ⟨hX, hlaw⟩ := edgeSplits_law hD
  have hcont : ∀ h, Integrable (fun s => measuredShift m f s h) (splitPrior m) := by
    intro h
    simp_rw [measuredShift_eq_sum]
    exact integrable_finsetSum _ fun z _ =>
      ((memLp_edgeMeas m f z).integrable one_le_two).const_mul _
  have hshiftm : Measurable fun s : Edge H → ℝ =>
      Spec.shiftCost c fun r => measuredShift m f s (m.host r) := by
    simp_rw [fun s => shiftCost_eq_sum_sq m c (measuredShift m f s)]
    have hm : ∀ γ : H → ℝ, Measurable fun s => (∑ v, γ v * measuredShift m f s v) ^ 2 := fun γ =>
      ((continuous_finsetSum _ fun v _ =>
        continuous_const.mul (continuous_measuredShift m f v)).pow 2).measurable
    exact Finset.measurable_sum _ fun r _ => ((hm _).const_mul _).add ((hm _).const_mul _)
  refine ⟨fun h => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (integrable_map_measure (by rw [hlaw]; exact (hcont h).aestronglyMeasurable) hX).1
      (by rw [hlaw]; exact hcont h)
  · rw [← integral_map hX (f := fun s => measuredShift m f s h)
      (by rw [hlaw]; exact (hcont h).aestronglyMeasurable), hlaw, integral_measuredShift]
  · exact (integrable_map_measure
      (by rw [hlaw]; exact (integrable_shiftCost_measuredShift m f c).aestronglyMeasurable) hX).1
      (by rw [hlaw]; exact integrable_shiftCost_measuredShift m f c)
  · rw [← lintegral_map' (f := fun s => ENNReal.ofReal
      (Spec.shiftCost c fun r => measuredShift m f s (m.host r)))
      (ENNReal.measurable_ofReal.comp hshiftm).aemeasurable hX, hlaw]
    exact lintegral_shiftCost_measuredShift_le m f c hR hk0 hk hkk
  · intro ω p edges now θ εp ζ X hfl hok hθ hεp hζ hX hedge h
    exact blueSolve_offset_error_le hex (hD.split_swap ω) (hD.split_mem ω) p hfl hok hθ hεp hζ hX
      hedge h

end MeasuredRisk

/-! ## The estimate of one link -/

section PeerEdge

/-- **One valid exchange is enough** (`peerEdge_isSome`): as soon as one observation has valid
reply lag and positive RTT, the peer estimate exists. -/
theorem peerEdge_isSome {K : Type} [Field K] [LinearOrder K] (p : ProtocolParams K) (now : K)
    {xs : List (EdgeObs K)} {x : EdgeObs K} (hx : x ∈ xs)
    (hv : 0 ≤ x.replyLag ∧ x.replyLag ≤ p.maxReplyLag ∧ 0 < x.rtt) :
    ∃ e, peerEdge p now xs = some e := by
  exact Option.isSome_iff_exists.1 (oneWayMinEst_isSome hx hv)

variable {Ci Cj : Clock} {ρi ρj : ℝ → ℝ} {κ L : ℝ}

/-- The error of the least measured round-trip time of a window against the least round-trip time
`Rt`, when the window holds an exchange of total excess delay at most `ε`. -/
def minRttErr (κ Rt ε maxLag : ℝ) : ℝ := κ * Rt + (1 + κ) * ε + 2 * κ * (maxLag / (1 - κ))

/-- The measured round-trip time of the selected observation of a window that holds a clean
exchange. -/
theorem selectMinRtt_rtt_mem (hi : RateBounds Ci ρi κ L) (hj : RateBounds Cj ρj κ L) (hκ : κ < 1)
    {w : List ProbeExchange} {bF bB ε maxLag : ℝ}
    (hleast : ∀ x ∈ w, bF ≤ x.fwd ∧ bB ≤ x.bwd) (hbF : 0 ≤ bF) (hbB : 0 ≤ bB) (hε : 0 ≤ ε)
    (hclean : ∃ c ∈ w, (c.fwd - bF) + (c.bwd - bB) ≤ ε
      ∧ replyLagValid maxLag (probeToEdgeObs Ci Cj c) = true)
    {xs : EdgeObs ℝ}
    (hsel : selectMinRtt maxLag (w.map (probeToEdgeObs Ci Cj)) = some xs) :
    |xs.rtt - (bF + bB)| ≤ minRttErr κ (bF + bB) ε maxLag := by
  have hκ0 := hi.kappa_nonneg
  have hu : 0 < 1 - κ := by linarith
  obtain ⟨hxs, hok, hmin⟩ := selectMinRtt_spec (Option.mem_def.2 hsel)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxs
  obtain ⟨c, hc, hcε, hcok⟩ := hclean
  have hle := hmin _ (List.mem_map.2 ⟨c, hc, rfl⟩) hcok
  have hok' : 0 ≤ (y.pingPong Ci Cj).replyLag ∧ (y.pingPong Ci Cj).replyLag ≤ maxLag := by
    simpa [replyLagValid, probeToEdgeObs, EdgeObs.replyLag, ProbeExchange.pingPong,
      PingPongSample.replyLag] using hok
  have hcok' : 0 ≤ (c.pingPong Ci Cj).replyLag ∧ (c.pingPong Ci Cj).replyLag ≤ maxLag := by
    simpa [replyLagValid, probeToEdgeObs, EdgeObs.replyLag, ProbeExchange.pingPong,
      PingPongSample.replyLag] using hcok
  have hyl := hleast y hy
  have hcl := hleast c hc
  have hholdy := hold_nonneg_of_replyLag hok'.1
  have hholdc := hold_nonneg_of_replyLag hcok'.1
  have hHy : y.sendJ - (y.sendI + y.fwd) ≤ maxLag / (1 - κ) := by
    rw [le_div_iff₀ hu]; nlinarith [(replyLag_mem (Ci := Ci) hj hholdy).1, hok'.2]
  have hHc : c.sendJ - (c.sendI + c.fwd) ≤ maxLag / (1 - κ) := by
    rw [le_div_iff₀ hu]; nlinarith [(replyLag_mem (Ci := Ci) hj hholdc).1, hcok'.2]
  have hmy : (1 - κ) * (y.fwd + y.bwd) - 2 * κ * (y.sendJ - (y.sendI + y.fwd))
      ≤ (probeToEdgeObs Ci Cj y).rtt :=
    (measRtt_mem hi hj (by linarith) (by linarith) hholdy).1
  have hmc : (probeToEdgeObs Ci Cj c).rtt
      ≤ (1 + κ) * (c.fwd + c.bwd) + 2 * κ * (c.sendJ - (c.sendI + c.fwd)) :=
    (measRtt_mem hi hj (by linarith) (by linarith) hholdc).2
  have h1 := mul_le_mul_of_nonneg_left hHy hκ0
  have h2 := mul_le_mul_of_nonneg_left hHc hκ0
  have h3 : (1 + κ) * (c.fwd + c.bwd) ≤ (1 + κ) * (bF + bB + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (1 - κ) * (bF + bB) ≤ (1 - κ) * (y.fwd + y.bwd) :=
    mul_le_mul_of_nonneg_left (by linarith) hu.le
  have h5 : 0 ≤ (1 + κ) * ε := mul_nonneg (by linarith) hε
  rw [minRttErr, abs_le]
  constructor <;> linarith

/-- The relative rate of two clocks whose rates are within `κ` of one: at most
`2 κ / (1 - κ)`. -/
def relRateBound (κ : ℝ) : ℝ := 2 * κ / (1 - κ)

/-- **1-RTT bootstrap readiness** (`peerEdge_bootstrap_ready`).
When `0 < p.rttFloor` and at least one exchange has valid reply lag and positive RTT, `peerEdge`
produces a ready zero-slope estimate with positive `minRtt`. -/
theorem peerEdge_bootstrap_ready {p : ProtocolParams ℝ} (hfl : 0 < p.rttFloor)
    {w : List ProbeExchange} {t₀ : ℝ}
    (hvalid : ∃ c ∈ w, 0 ≤ (probeToEdgeObs Ci Cj c).replyLag
      ∧ (probeToEdgeObs Ci Cj c).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs Ci Cj c).rtt) :
    ∃ e, peerEdge p (Ci.read t₀) (w.map (probeToEdgeObs Ci Cj)) = some e
      ∧ e.slope = 0 ∧ 0 < e.minRtt := by
  obtain ⟨c, hc, hr1, hr2, hr3⟩ := hvalid
  obtain ⟨e, he⟩ := peerEdge_isSome p (Ci.read t₀)
    (List.mem_map_of_mem (f := probeToEdgeObs Ci Cj) hc) ⟨hr1, hr2, hr3⟩
  have ⟨hs, hp⟩ := oneWayMinEst_slope_and_minRtt_pos hfl he
  exact ⟨e, he, hs, hp⟩

end PeerEdge

/-! ## Probes on the timer grid -/

section ProbeWindows

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **What the run records of the probes of host `i` to host `j`** (`RecordedProbes`). Host `i`
pings `j` whenever its clock `Ci` reads a multiple `n * tick` of the timer period, numbering the
ping and its pong as messages `qI n` and `qJ n`. The list `w` records the exchanges that `i` knows
at true time `t₀`: each is a ping-pong exchange of the draw (with any message numbers), complete by
`t₀` and sent within the last `27 adaptTime / 25` of `i`'s clock; and every exchange of a tick of
the last `adaptTime` whose two messages are delivered and whose pong `i` has handled by `t₀` is in
the list. -/
structure RecordedProbes (d : Draw H R) (f : Member m) (Ci : Clock) (i j : H)
    (p : ProtocolParams ℝ) (qI qJ : ℤ → ℕ) (t₀ : ℝ) (w : List ProbeExchange) : Prop where
  /-- Every recorded exchange is one of the draw. -/
  sound : ∀ x ∈ w, ∃ s q q', x = Draw.pingPongExchange d f i j s q q'
  /-- Every recorded exchange is complete by `t₀`. -/
  done : ∀ x ∈ w, x.sendJ + x.bwd ≤ t₀
  /-- Every recorded exchange was sent within about the last `adaptTime`. -/
  recent : ∀ x ∈ w, Ci.read t₀ - 27 / 25 * p.adaptTime ≤ Ci.read x.sendI
  /-- Every delivered and handled exchange of the timer ticks of the window is recorded. -/
  complete : ∀ n : ℤ, Ci.read t₀ - p.adaptTime ≤ n * p.tick →
    ¬ d.lost f i j (tickTime Ci (n * p.tick)) (qI n) →
    ¬ d.lost f j i (d.observed f i j (tickTime Ci (n * p.tick)) (qI n)) (qJ n) →
    d.observed f j i (d.observed f i j (tickTime Ci (n * p.tick)) (qI n)) (qJ n) ≤ t₀ →
    Draw.pingPongExchange d f i j (tickTime Ci (n * p.tick)) (qI n) (qJ n) ∈ w

/-- **A quiet tick in a stretch of probes** (`QuietTick`): among the ticks of host `i`'s probe grid,
some tick at true time `s`, with `a + Δ ≤ s` and `s + T ≤ a + 2 K Δ`, starts an interval
`[s, s + T]` that is quiet for its exchange with `j` (`Draw.QuietExchange`). -/
def QuietTick (d : Draw H R) (Ci : Clock) (i j : H) (tick : ℝ) (qI qJ : ℤ → ℕ) (a Δ T ε : ℝ)
    (K : ℕ) : Prop :=
  ∃ k : ℤ, a + Δ ≤ tickTime Ci (k * tick) ∧ tickTime Ci (k * tick) + T ≤ a + 2 * K * Δ
    ∧ Draw.QuietExchange d i j (tickTime Ci (k * tick)) T ε (qI k) (qJ k)

/-- **A quiet interval of length `T` covers an exchange of `i` and `j`** (`PairFits`): `T` is at
least the round-trip time plus the excess delay `ε`, and long enough that both messages access the
channel within the interval. -/
def PairFits (f : Member m) (i j : H) (ε T : ℝ) : Prop :=
  f.roundTrip i j + ε ≤ T ∧ f.roundTrip i m.sender ≤ T
    ∧ f.roundTrip i j + ε / 2 + f.roundTrip j m.sender ≤ T

/-- **A world of the streaming model** (`ShapedWorld`): its devices are built from a draw that is
shaped and whose splits of the two directions of a link are complementary and in `(0, 1)`. Every
outcome of a prior gives one (`ShapedWorld.of_prior`). -/
structure ShapedWorld (m : Told H R) (f : Member m) (d : Draw H R) (w : World H R) : Prop where
  /-- The devices of the world are built from the draw. -/
  devices : Devices m f d w
  /-- The draw is shaped. -/
  shaped : d.Shaped f
  /-- The splits of the two directions are complementary. -/
  swap : ∀ i j, d.split i j + d.split j i = 1
  /-- The splits are in `(0, 1)`. -/
  mem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1

/-- Every outcome of a prior gives a world of the streaming model. -/
theorem ShapedWorld.of_prior {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (ω : Ω) :
    ShapedWorld m f (D ω) (Wd ω) :=
  ⟨hW ω, hD.shaped ω, hD.split_swap ω, hD.split_mem ω⟩

variable {w : World H R}

private theorem ShapedWorld.leastDelay_le (hS : ShapedWorld m f d w) (i j : H) :
    Draw.leastDelay d f i j ≤ f.roundTrip i j := by
  have h := hS.mem i j
  unfold Draw.leastDelay
  nlinarith [f.roundTrip_pos i j, h.2]

private theorem ShapedWorld.leastDelay_add (hS : ShapedWorld m f d w) (i j : H) :
    Draw.leastDelay d f i j + Draw.leastDelay d f j i = f.roundTrip i j := by
  unfold Draw.leastDelay
  rw [f.roundTrip_symm j i, ← add_mul, hS.swap, one_mul]

/-- A quiet tick that ends by `t₀` gives every record a clean, valid exchange with positive RTT. -/
private theorem RecordedProbes.quiet_mem (hS : ShapedWorld m f d w) {Ci Cj : Clock} {i j : H}
    {p : ProtocolParams ℝ} (hlag : 0 ≤ p.maxReplyLag) {qI qJ : ℤ → ℕ} {t₀ T ε : ℝ}
    {ws : List ProbeExchange} (hw : RecordedProbes d f Ci i j p qI qJ t₀ ws) (hε : 0 ≤ ε)
    (hT : PairFits f i j ε T) {n : ℤ} (hn : Ci.read t₀ - p.adaptTime ≤ n * p.tick)
    (hend : tickTime Ci (n * p.tick) + T ≤ t₀)
    (hq : Draw.QuietExchange d i j (tickTime Ci (n * p.tick)) T ε (qI n) (qJ n)) :
    ∃ c ∈ ws, c.sendI = tickTime Ci (n * p.tick)
      ∧ (c.fwd - Draw.leastDelay d f i j) + (c.bwd - Draw.leastDelay d f j i) ≤ ε
      ∧ 0 ≤ (probeToEdgeObs Ci Cj c).replyLag
      ∧ (probeToEdgeObs Ci Cj c).replyLag ≤ p.maxReplyLag
      ∧ 0 < (probeToEdgeObs Ci Cj c).rtt := by
  have hd := hS.shaped
  have hadd := hS.leastDelay_add i j
  obtain ⟨hl₁, hl₂, hobs, hfin, hexc⟩ := Draw.pingPongExchange_clean_of_quiet hd hε
    (by linarith [hT.1]) ⟨(hS.leastDelay_le i m.sender).trans hT.2.1,
      by linarith [hS.leastDelay_le i j, hS.leastDelay_le j m.sender, hT.2.2]⟩ hq
  set s := tickTime Ci (n * p.tick) with hs
  have hleast := Draw.pingPongExchange_least hd i j s (qI n) (qJ n)
  have hreach : d.reaches f j i (d.observed f i j s (qI n)) (qJ n)
      = (Draw.pingPongExchange d f i j s (qI n) (qJ n)).sendJ
        + (Draw.pingPongExchange d f i j s (qI n) (qJ n)).bwd := by
    simp only [Draw.pingPongExchange]; ring
  have hsendJ : (Draw.pingPongExchange d f i j s (qI n) (qJ n)).sendJ
      = s + (Draw.pingPongExchange d f i j s (qI n) (qJ n)).fwd := by
    simp only [Draw.pingPongExchange, hobs]; ring
  have hge : s ≤ d.reaches f j i (d.observed f i j s (qI n)) (qJ n) := by
    rw [hreach, hsendJ]
    linarith [hleast.1, hleast.2, Draw.leastDelay_nonneg hd i j, Draw.leastDelay_nonneg hd j i]
  have hhandled : d.observed f j i (d.observed f i j s (qI n)) (qJ n) ≤ t₀ := by
    have hq0 := (hq.pause _ hge (by rw [hreach]; exact hfin)).1
    rw [Draw.observed, hq0, add_zero, hreach]
    linarith
  have hzero : (probeToEdgeObs Ci Cj (Draw.pingPongExchange d f i j s (qI n) (qJ n))).replyLag
      = 0 := by
    simp only [probeToEdgeObs, EdgeObs.replyLag, Draw.pingPongExchange, hobs, add_sub_cancel,
      sub_self]
  refine ⟨_, hw.complete n hn hl₁ hl₂ hhandled, rfl, hexc, by rw [hzero], by rw [hzero]; exact hlag,
    ?_⟩
  have hlt : s < (Draw.pingPongExchange d f i j s (qI n) (qJ n)).sendJ
      + (Draw.pingPongExchange d f i j s (qI n) (qJ n)).bwd := by
    linarith [hsendJ, hleast.1, hleast.2, hadd, f.roundTrip_pos i j]
  have hgt : Ci.read s < Ci.read ((Draw.pingPongExchange d f i j s (qI n) (qJ n)).sendJ
      + (Draw.pingPongExchange d f i j s (qI n) (qJ n)).bwd) := Ci.strictMono hlt
  show 0 < (Ci.read ((Draw.pingPongExchange d f i j s (qI n) (qJ n)).sendJ
      + (Draw.pingPongExchange d f i j s (qI n) (qJ n)).bwd) - Ci.read s)
    - (probeToEdgeObs Ci Cj (Draw.pingPongExchange d f i j s (qI n) (qJ n))).replyLag
  rw [hzero, sub_zero]
  linarith

/-- **One clean exchange gives immediate 1-RTT bootstrap readiness**
(`RecordedProbes.bootstrap_ready`). -/
theorem RecordedProbes.bootstrap_ready (hS : ShapedWorld m f d w)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {i j : H} {p : ProtocolParams ℝ}
    (hlag : 0 ≤ p.maxReplyLag) (hfl : 0 < p.rttFloor) (hA : 0 ≤ p.adaptTime) {qI qJ : ℤ → ℕ}
    {a Δ T ε t₀ : ℝ} {K : ℕ}
    (hε : 0 ≤ ε) (hT : PairFits f i j ε T) (hend : a + 2 * K * Δ ≤ t₀)
    (hwin : (1 + (Real.exp m.clockTolerance - 1)) * (t₀ - (a + Δ)) ≤ p.adaptTime / 3)
    (hq : QuietTick d (w.clock i) i j p.tick qI qJ a Δ T ε K) {ws : List ProbeExchange}
    (hw : RecordedProbes d f (w.clock i) i j p qI qJ t₀ ws) :
    ∃ e, peerEdge p ((w.clock i).read t₀) (ws.map (probeToEdgeObs (w.clock i) (w.clock j))) = some e
      ∧ e.slope = 0 ∧ 0 < e.minRtt := by
  have hd := hS.shaped
  have hi := Draw.hostRateBounds hS.devices hd i
  set κ := Real.exp m.clockTolerance - 1 with hκdef
  obtain ⟨k, h1, h2, hqk⟩ := hq
  have hread := read_tickTime hi hκ ((k : ℝ) * p.tick)
  have hT0 : 0 ≤ T := by linarith [hT.1, f.roundTrip_pos i j]
  have hs : tickTime (w.clock i) (k * p.tick) ≤ t₀ := by linarith
  have hage : (w.clock i).read t₀ - p.adaptTime / 3 ≤ k * p.tick := by
    have h3 := (hi.read_sub_mem hs).2
    rw [hread] at h3
    have h4 : (1 + κ) * (t₀ - tickTime (w.clock i) (k * p.tick)) ≤ (1 + κ) * (t₀ - (a + Δ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hi.kappa_nonneg])
    linarith
  obtain ⟨c, hc, -, -, hr1, hr2, hr3⟩ := hw.quiet_mem (Cj := w.clock j) hS hlag hε hT
    (by linarith) (by linarith) hqk
  exact peerEdge_bootstrap_ready hfl ⟨c, hc, hr1, hr2, hr3⟩

end ProbeWindows

section ProbeTails

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R} {Wd : Ω → World H R} {θ M : ℝ} (hD : Prior m f P D)
  (hpart_meas : ∀ o p, AEMeasurable (fun ω => (D ω).part o p) P)
  (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
  (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
  (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
  (hW : ∀ ω, Devices m f (D ω) (Wd ω))
include hD hpart_meas hsub hst hsubS hstS hsubC hstC hW

/-- **Some tick of a stretch of the probe grid is quiet** (`streaming_no_quiet_tick_le`). Host `i`
pings `j` whenever its clock reads a multiple of `tick`. Over `K` slots of length `2 Δ` from `a`,
some tick is quiet for `T = Δ - tick / (1 - κ)` (`QuietTick`), for `κ = exp m.clockTolerance - 1`,
except with probability at most `quietTailOn`. The tick times are a function of `i`'s clock alone;
`qI` and `qJ` number the messages of the ticks. -/
theorem streaming_no_quiet_tick_le (hκ : Real.exp m.clockTolerance - 1 < 1) {i j : H} (hij : i ≠ j)
    {qI qJ : ℤ → ℕ} (hqI : Function.Injective qI) (hqJ : Function.Injective qJ) {tick : ℝ}
    (htick : 0 < tick) (a : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : tick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (2 * Δ)) (ε : ℝ) (K n r : ℕ)
    {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1) :
    P {ω | ¬ QuietTick (D ω) ((Wd ω).clock i) i j tick qI qJ a Δ
        (Δ - tick / (1 - (Real.exp m.clockTolerance - 1))) ε K}
      ≤ quietTailOn f i j θ M β S Δ ε K n r redraw := by
  set κ := Real.exp m.clockTolerance - 1 with hκdef
  refine (measure_mono ?_).trans (streaming_no_quiet_clockSched_tail_le hD hpart_meas hsub hst hsubS
    hstS hsubC hstC hW hκ hij hqI hqJ 0 htick a (T := Δ - tick / (1 - κ)) hΔ hgap ε K n r hβ hnK
    hlev1)
  intro ω hω k hk
  apply hω
  have hd := hD.shaped ω
  have hC := Draw.hostRateBounds (hW ω) hd i
  have hread : ∀ A, clockReadingOf f i ((D ω).offset i, (D ω).logRate i, (D ω).wander i) A
      = ((Wd ω).clock i).read A := fun A => by rw [clockReadingOf_eq hd i A, (hW ω).clock i A]
  set A := a + 2 * k * Δ + Δ with hA
  set nk := ⌈(((Wd ω).clock i).read A - 0) / tick⌉ with hnk
  have htk : tickAfter f i 0 tick A ((D ω).offset i, (D ω).logRate i, (D ω).wander i) = nk := by
    simp only [tickAfter, hread, hnk]
  obtain ⟨hτ₁, hτ₂⟩ := tickTime_mem (c₀ := 0) hC hκ (A := A) htick
  rw [← hnk, zero_add] at hτ₁ hτ₂
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hkK : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
  have hle : tickTime ((Wd ω).clock i) (nk * tick) + (Δ - tick / (1 - κ))
      ≤ a + 2 * k * Δ + 2 * Δ := by
    simp only [hA] at hτ₂
    linarith
  refine ⟨nk, ?_, ?_, ?_⟩
  · have : a + Δ ≤ A := by simp only [hA]; nlinarith
    linarith
  · nlinarith
  · have h := hk (tickTime ((Wd ω).clock i) (nk * tick)) hτ₁ hle
    rwa [htk] at h

omit hsub hst hsubS hstS hsubC hstC hpart_meas hW [MeasurableSpace Ω] hD in
/-- The tick period fits into a slot when a quiet interval covers an exchange. -/
private theorem tick_le_of_fits (hκ : Real.exp m.clockTolerance - 1 < 1) {i j : H} {tick Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hfit : PairFits f i j ε (Δ - tick / (1 - (Real.exp m.clockTolerance - 1)))) :
    tick ≤ (1 - (Real.exp m.clockTolerance - 1)) * (2 * Δ) := by
  have hu : 0 < 1 - (Real.exp m.clockTolerance - 1) := by linarith
  have h1 : tick / (1 - (Real.exp m.clockTolerance - 1)) ≤ Δ := by
    linarith [hfit.1, f.roundTrip_pos i j]
  rw [div_le_iff₀ hu] at h1
  nlinarith [mul_pos hu hΔ]

/-- **The first estimate of a link is ready soon** (`streaming_algo_bootstrap_ready_le`): except
with probability at most `quietTailOn`, every record of the probes at `t₀` within the last
`2 * adaptTime / 3` produces a ready 1-RTT bootstrap estimate (`e.slope = 0`, `0 < e.minRtt`). -/
theorem streaming_algo_bootstrap_ready_le (hκ : Real.exp m.clockTolerance - 1 < 1) {i j : H}
    (hij : i ≠ j) {qI qJ : ℤ → ℕ} (hqI : Function.Injective qI) (hqJ : Function.Injective qJ)
    {p : ProtocolParams ℝ} (htick : 0 < p.tick) (hlag : 0 ≤ p.maxReplyLag)
    (hfl : 0 < p.rttFloor) (hA : 0 ≤ p.adaptTime) (a : ℝ) {Δ ε t₀ : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hfit : PairFits f i j ε (Δ - p.tick / (1 - (Real.exp m.clockTolerance - 1)))) (K n r : ℕ)
    {β S : ℝ} (hβ : 0 ≤ β) (hnK : n * Δ + 9 * (β + S) ≤ K * Δ) {redraw : Fin 6 → Bool}
    (hlev1 : ∀ c, redraw c = false → pairLevelLaw f i j c (Set.Iic (ε / 8)) = 1)
    (hend : a + 2 * K * Δ ≤ t₀)
    (hwin : (1 + (Real.exp m.clockTolerance - 1)) * (t₀ - (a + Δ)) ≤ p.adaptTime / 3) :
    P {ω | ¬ ∀ ws, RecordedProbes (D ω) f ((Wd ω).clock i) i j p qI qJ t₀ ws →
        (∀ x ∈ ws, ((Wd ω).clock i).read t₀ - 2 * p.adaptTime / 3
          ≤ ((Wd ω).clock i).read x.sendI) →
        ∃ e, peerEdge p (((Wd ω).clock i).read t₀)
              (ws.map (probeToEdgeObs ((Wd ω).clock i) ((Wd ω).clock j))) = some e
          ∧ e.slope = 0 ∧ 0 < e.minRtt}
      ≤ quietTailOn f i j θ M β S Δ ε K n r redraw := by
  refine (measure_mono ?_).trans (streaming_no_quiet_tick_le hD hpart_meas hsub hst hsubS hstS hsubC
    hstC hW hκ hij hqI hqJ htick a hΔ (tick_le_of_fits hκ hΔ hε hfit) ε K n r hβ hnK hlev1)
  intro ω hω hq
  exact hω fun ws hw _ => hw.bootstrap_ready (.of_prior hD hW ω) hκ hlag hfl hA hε hfit hend hwin
    hq

end ProbeTails

/-! ## The clock graph of the sender and the offset of a host -/

section GraphEstimate

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- Dropping stale estimates keeps every lookup that is fresh. -/
theorem edgeLookup_freshEdges [DecidableEq H] {edges : List (H × H × EdgeEst ℝ)}
    (hok : EdgesOk edges) {A now : ℝ} {u v : H} {e : EdgeEst ℝ}
    (he : edgeLookup edges u v = some e) (hfresh : now - e.refTime ≤ A) :
    edgeLookup (freshEdges A now edges) u v = some e := by
  have huniq : ∀ {a b : H} {x : H × H × EdgeEst ℝ},
      edges.find? (fun e => decide (e.1 = a ∧ e.2.1 = b)) = some x → now - x.2.2.refTime ≤ A →
      (freshEdges A now edges).find? (fun e => decide (e.1 = a ∧ e.2.1 = b)) = some x := by
    intro a b x hx hA
    have hxm := List.mem_of_find?_eq_some hx
    have hxp : x.1 = a ∧ x.2.1 = b := by simpa using List.find?_some hx
    have hsome : ((freshEdges A now edges).find?
        (fun e => decide (e.1 = a ∧ e.2.1 = b))).isSome := List.find?_isSome.2
      ⟨x, List.mem_filter.2 ⟨hxm, decide_eq_true hA⟩, decide_eq_true hxp⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    have hym := List.mem_of_mem_filter (List.mem_of_find?_eq_some hy)
    have hyp : y.1 = a ∧ y.2.1 = b := by simpa using List.find?_some hy
    rw [hy]
    by_contra hne
    have hne' : x ≠ y := fun h => hne (by rw [h])
    have hsymm : Std.Symm fun x y : H × H × EdgeEst ℝ =>
        ¬ ((x.1 = y.1 ∧ x.2.1 = y.2.1) ∨ (x.1 = y.2.1 ∧ x.2.1 = y.1)) :=
      ⟨fun x y hxy hyx => hxy (hyx.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
        fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)⟩
    exact hok.once.forall hxm hym hne'
      (Or.inl ⟨hxp.1.trans hyp.1.symm, hxp.2.trans hyp.2.symm⟩)
  unfold edgeLookup at he ⊢
  cases h₁ : edges.find? fun e => decide (e.1 = u ∧ e.2.1 = v) with
  | some x =>
    rw [h₁] at he
    have hx : x.2.2 = e := Option.some.inj he
    rw [huniq h₁ (by rw [hx]; exact hfresh)]
    exact he
  | none =>
    rw [h₁] at he
    dsimp only at he
    have hnone : (freshEdges A now edges).find? (fun e => decide (e.1 = u ∧ e.2.1 = v)) = none := by
      rw [List.find?_eq_none] at h₁ ⊢
      exact fun x hx => h₁ x (List.mem_of_mem_filter hx)
    rw [hnone]
    dsimp only
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 he
    rw [huniq hx (by rw [← hxe] at hfresh; exact hfresh), Option.map_some, hxe]

/-- **The reference reading of a relayed estimate** (`relayed_refTime_error_le`). A host that
estimates its offset from the sender as `o`, within `E` of the truth at some time `t`, relays the
reading `τ` as `τ - o`. The sender's and the host's clocks then agree on the age of the reading at
`t₀` up to `E` plus the relative-rate bound times the sender's time from `t` to `t₀`. -/
theorem relayed_refTime_error_le {Cs Ci : Clock} {ρs ρi : ℝ → ℝ} {κ L : ℝ}
    (hs : RateBounds Cs ρs κ L) (hi : RateBounds Ci ρi κ L) (hκ : κ < 1) {τ o E t t₀ : ℝ}
    (ho : |o - (Ci.read t - Cs.read t)| ≤ E) :
    |(Cs.read t₀ - (τ - o)) - (Ci.read t₀ - τ)|
      ≤ E + relRateBound κ * |Cs.read t₀ - Cs.read t| := by
  have h := abs_offset_sub_le_of_relRate hs.hasDerivAt hi.hasDerivAt
    (relRate_of_rateBounds hs hi hκ) t₀ t
  rw [abs_sub_comm] at h
  have e : (Cs.read t₀ - (τ - o)) - (Ci.read t₀ - τ) = (o - (Ci.read t - Cs.read t))
      + ((Ci.read t - Cs.read t) - (Ci.read t₀ - Cs.read t₀)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ho h)

/-- The error of the offset from the sender that a host computes at a reading within `e` of the
true one, when the sender's estimate for it is at most `τ` old. -/
def syncErr (κ : ℝ) (n : ℕ) (εg σ X τ e : ℝ) : ℝ :=
  εg + relRateBound κ * τ
    + ((n : ℝ) - 1) * σ * (τ + relRateBound κ * τ + εg + ((n : ℝ) - 1) * X + e)

/-- The offset of the sender's host from itself is zero. -/
theorem offsetFromSender_sender [DecidableEq H] (st : HostState H R ℝ) (x : ℝ) :
    offsetFromSender (ToldConfig.ofTold m) m.sender st x = 0 :=
  ite_eq_left rfl

/-- **The offset that a host computes from the sender's estimate** (`offsetFromSender_error_le`).
Let the sender's estimate for host `h` refer to the sender's reading of `t₀`, with an offset within
`εg` of `C_h - C_s` minus the shift `δ` and a slope of at most `(n - 1) σ`, and let
`|δ| ≤ (n - 1) X`. At a later time `t`, at most `τ` of the sender's clock on, the offset that the
host computes at a reading within `e` of its own is within `syncErr` of `C_h - C_s - δ`. -/
theorem offsetFromSender_error_le [DecidableEq H] {Cs Ch : Clock} {ρs ρh : ℝ → ℝ} {κ L : ℝ}
    (hs : RateBounds Cs ρs κ L) (hh : RateBounds Ch ρh κ L) (hκ : κ < 1) {h : H}
    (hne : h ≠ m.sender) {st : HostState H R ℝ} {s : SyncInfo R ℝ} (hsync : st.sync = some s)
    {t₀ t δ εg σ X τ e x : ℝ} {n : ℕ} (href : s.refTime = Cs.read t₀)
    (hoff : |s.off - (Ch.read t₀ - Cs.read t₀ - δ)| ≤ εg)
    (hslope : |s.slope| ≤ ((n : ℝ) - 1) * σ) (hδ : |δ| ≤ ((n : ℝ) - 1) * X) (ht : t₀ ≤ t)
    (hage : Cs.read t - Cs.read t₀ ≤ τ) (hx : |x - Ch.read t| ≤ e) :
    |offsetFromSender (ToldConfig.ofTold m) h st x - (Ch.read t - Cs.read t - δ)|
      ≤ syncErr κ n εg σ X τ e := by
  have hv : offsetFromSender (ToldConfig.ofTold m) h st x
      = s.off + s.slope * ((x - s.off) - s.refTime) := by
    unfold offsetFromSender
    rw [ite_eq_right (show h ≠ (ToldConfig.ofTold m).sender from hne), hsync]
  have hκ0 := hs.kappa_nonneg
  have hrel0 : 0 ≤ relRateBound κ := div_nonneg (by linarith) (by linarith)
  have hC : Cs.read t₀ ≤ Cs.read t := Cs.strictMono.monotone ht
  have hd := abs_offset_sub_le_of_relRate hs.hasDerivAt hh.hasDerivAt
    (relRate_of_rateBounds hs hh hκ) t t₀
  rw [abs_of_nonneg (sub_nonneg.2 hC)] at hd
  have hd' : |(Ch.read t - Cs.read t) - (Ch.read t₀ - Cs.read t₀)| ≤ relRateBound κ * τ :=
    hd.trans (mul_le_mul_of_nonneg_left hage hrel0)
  have harg : |(x - s.off) - s.refTime|
      ≤ τ + relRateBound κ * τ + εg + ((n : ℝ) - 1) * X + e := by
    have e1 : (x - s.off) - s.refTime = (x - Ch.read t)
        + (Cs.read t - Cs.read t₀) + ((Ch.read t - Cs.read t) - (Ch.read t₀ - Cs.read t₀))
        - (s.off - (Ch.read t₀ - Cs.read t₀ - δ)) + δ := by rw [href]; ring
    rw [e1, abs_le]
    have h1 := abs_le.1 hx
    have h2 := abs_le.1 hd'
    have h3 := abs_le.1 hoff
    have h4 := abs_le.1 hδ
    constructor <;> linarith
  have hmul : |s.slope * ((x - s.off) - s.refTime)|
      ≤ ((n : ℝ) - 1) * σ * (τ + relRateBound κ * τ + εg + ((n : ℝ) - 1) * X + e) := by
    rw [abs_mul]
    exact mul_le_mul hslope harg (abs_nonneg _) ((abs_nonneg _).trans hslope)
  rw [hv]
  have e2 : s.off + s.slope * ((x - s.off) - s.refTime) - (Ch.read t - Cs.read t - δ)
      = (s.off - (Ch.read t₀ - Cs.read t₀ - δ))
        - ((Ch.read t - Cs.read t) - (Ch.read t₀ - Cs.read t₀))
        + s.slope * ((x - s.off) - s.refTime) := by ring
  rw [e2]
  unfold syncErr
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hoff hd')) hmul)

end GraphEstimate

/-! ## The estimates as one package -/

section EstimatePackage

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m}

/-- The error of the play latency that a host computes from estimates (`estErr`): the error `eS` of
its reading of the output instant, the error of its offset from the sender, and the error `eC` of
the sender's reading of the capture instant. -/
def estErr (κ : ℝ) (n : ℕ) (εg σ X τ eS eC : ℝ) : ℝ := eS + syncErr κ n εg σ X τ eS + eC

/-- **A bounded error on a rare event** (`exists_rare_bound`): for an event `B` of probability at
most `p`, some integrable function is `M` on `B`, lies in `[0, M]`, and has first and second moments
at most `p M` and `p M²`. It serves as `η_age` in `framePerturb_second_moment_le`. -/
theorem exists_rare_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {B : Set Ω} {p M : ℝ} (hp : 0 ≤ p) (hM : 0 ≤ M) (hB : P B ≤ ENNReal.ofReal p) :
    ∃ η : Ω → ℝ, (∀ ω, 0 ≤ η ω ∧ η ω ≤ M) ∧ (∀ ω ∈ B, η ω = M) ∧ Integrable η P
      ∧ Integrable (fun ω => η ω ^ 2) P ∧ ∫ ω, η ω ∂P ≤ p * M ∧ ∫ ω, η ω ^ 2 ∂P ≤ p * M ^ 2 := by
  set B' := toMeasurable P B with hB'
  have hmeas : MeasurableSet B' := measurableSet_toMeasurable P B
  have hreal : P.real B' ≤ p := by
    rw [measureReal_def, hB', measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hp hB
  have hind : ∀ c : ℝ, Integrable (B'.indicator fun _ => c) P
      ∧ ∫ ω, B'.indicator (fun _ => c) ω ∂P = P.real B' * c := fun c =>
    ⟨(integrable_const c).indicator hmeas, by
      rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul]⟩
  have hsq : (fun ω => B'.indicator (fun _ => M) ω ^ 2) = B'.indicator fun _ => M ^ 2 := by
    funext ω
    by_cases hω : ω ∈ B' <;> simp [hω]
  refine ⟨B'.indicator fun _ => M, fun ω => ?_, fun ω hω => ?_, (hind M).1, ?_, ?_, ?_⟩
  · by_cases hω : ω ∈ B' <;> simp [hω, hM]
  · exact Set.indicator_of_mem (subset_toMeasurable P B hω) _
  · rw [hsq]; exact (hind _).1
  · rw [(hind M).2]; exact mul_le_mul_of_nonneg_right hreal hM
  · rw [hsq, (hind _).2]; exact mul_le_mul_of_nonneg_right hreal (sq_nonneg M)

/-- **The cost of rare large deviations** (`lintegral_framePerturb_le_of_rare`). If the deviations
`η` of frame `n` from the levels are at most `ηb` outside an event `B` of probability at most `p`,
and at most `ηb + M` always, the mean of the cost `framePerturb` that they add is at most that of
`framePerturb_second_moment_le` with `p M` and `p M²` for the moments of the excess. -/
theorem lintegral_framePerturb_le_of_rare {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hR : 0 < R) (c : Weights) (Ltgt : ℝ) (L : Ω → Fin R → ℝ)
    (η : Ω → Fin R → ℕ → ℝ) (n : ℕ) {ε α ηb p M : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hL : ∀ ω r, 0 ≤ L ω r) (hηb : 0 ≤ ηb) (hp : 0 ≤ p) (hM : 0 ≤ M) {B : Set Ω}
    (hB : P B ≤ ENNReal.ofReal p) (hgood : ∀ ω ∉ B, ∀ r, |η ω r n| ≤ ηb)
    (hbad : ∀ ω r, |η ω r n| ≤ ηb + M)
    (hobj : Integrable (fun ω => coupledObj R c Ltgt (fun _ _ => 0) (L ω)) P) :
    ∫⁻ ω, ENNReal.ofReal (framePerturb c (L ω) Ltgt (η ω) n) ∂P
      ≤ ENNReal.ofReal (ε * (∫ ω, coupledObj R c Ltgt (fun _ _ => 0) (L ω) ∂P)
        + (c.latency : ℝ) * (ηb + p * M)
        + (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * ((1 + α) * ηb ^ 2 + (1 + α⁻¹) * (p * M ^ 2))) := by
  obtain ⟨g, hg0, hgB, hgi, hg2, hg1m, hg2m⟩ := exists_rare_bound P hp hM hB
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hmean : ∀ x : ℝ, (R : ℝ)⁻¹ * ∑ _r : Fin R, x = x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hRr.ne', one_mul]
  refine (lintegral_framePerturb_second_moment_le P hR c Ltgt L η n hε hα hL hηb
    (fun ω _ => g ω) (fun ω _ => (hg0 ω).1) (fun ω r => ?_) hobj (fun _ => hgi)
    fun _ => hg2).trans (ENNReal.ofReal_le_ofReal ?_)
  · by_cases hω : ω ∈ B
    · rw [hgB ω hω]; exact hbad ω r
    · linarith [hgood ω hω r, (hg0 ω).1]
  · rw [hmean, hmean]
    have h1 : (c.latency : ℝ) * (ηb + ∫ ω, g ω ∂P) ≤ (c.latency : ℝ) * (ηb + p * M) :=
      mul_le_mul_of_nonneg_left (by linarith) c.latency.coe_nonneg
    have h2 : (1 + α⁻¹) * ∫ ω, g ω ^ 2 ∂P ≤ (1 + α⁻¹) * (p * M ^ 2) :=
      mul_le_mul_of_nonneg_left hg2m (by positivity)
    have h3 : (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * ((1 + α) * ηb ^ 2 + (1 + α⁻¹) * ∫ ω, g ω ^ 2 ∂P)
        ≤ (1 + ε⁻¹) * (2 * (c.sync : ℝ) + (c.tracking : ℝ))
          * ((1 + α) * ηb ^ 2 + (1 + α⁻¹) * (p * M ^ 2)) := by
      have := c.sync.coe_nonneg
      have := c.tracking.coe_nonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end EstimatePackage

end Unisono.Solutions.Adaptive
