/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmDeviceCalm

/-!
# The clock estimates of the adaptive algorithm, pair by pair

`GraphRecord.blueSolve_error_le` of `Unisono.Solutions.Adaptive.AlgorithmClockAndDevice` bounds the
errors of the graph BLUE by one bound `ε` for the measurements of all pairs of hosts and one bound
`ζ` for the relative errors of all least round-trip times, and asks for a floor of the round-trip
times below all measured ones. So the errors of a slow link count for hosts that a fast link joins,
and the weights of the links add errors of their own. This file keeps the errors of the pairs apart.

* **Fits on the complete graph** (`PairFit`): the graph BLUE is the least-squares fit of host
  offsets to the measurements of the pairs (`exactGraphBlue_pairFit`). The fit of errors of the
  pairs differs between any two hosts by at most the sum of their sizes, for any weights
  (`PairFit.abs_sub_le`). On three hosts it is exact (`PairFit.sub_eq_triangle`): between `u` and
  `v` it takes the share `1 - l` of the pair's own error and the share `l` of what comes over the
  third host, where `l` is the pair's share of the sum of the squared round-trip times
  (`triangleShare`).
* **The algorithm's solver** (`AllFresh.blueSolve_pairFit`). Against the asymmetry shift with its
  own weights (`ownShift`) only the errors of the measurements count, with no condition on the floor
  (`AllFresh.blueSolve_ownShift_error_le`). Against the fixed shift `measuredShift` the errors of
  the weights count too: by `2 ζ + ζ²` of each pair for a floor below the least round-trip times
  (`AllFresh.blueSolve_pair_error_le`), and on three hosts only by the change of the share `l`, at
  most one, times half of the sum of the round trips (`AllFresh.blueSolve_triangle_error_le`).
* **The target of a sample** (`askedTarget_error_le_of_offset`): from the error of the offset of the
  speaker's own host.

In a deployment whose speakers share a link with a round trip of 1 ms and whose sender is behind
links of 8 ms, the pair of the speakers has the share `1 / 129`: hardly any of the errors of the
slow links reaches the synchronization.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open Unisono.Solutions.Optimal.ExactLaplacian hiding abs_grounded_le lapApply_sub_add_eq
open MeasureTheory

/-! ## Fits on the complete graph of the hosts -/

section EdgeErrors

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Range of a potential driven by edge errors of different sizes** (`abs_sub_le_sum_of_flow`).
Let `χ` solve the normal equations of a graph with weights `w ≥ 0` and edge terms `ρ` at every
vertex but `r`, with `|ρ z| ≤ w z b z` on every edge `z`, and let an edge of positive weight cross
every cut of the vertices. Then any two values of `χ` differ by at most the sum of all `b z`,
whatever the weights. A value between them that lies in no gap of `χ` across an edge with a gap of
at most `b z` would separate the vertices by flows of one sign. -/
theorem abs_sub_le_sum_of_flow (src tgt : E → V) {w ρ b : E → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hcross : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ z, 0 < w z ∧ ((tgt z ∈ S ∧ src z ∉ S) ∨ (src z ∈ S ∧ tgt z ∉ S)))
    (r : V) (hb : ∀ z, 0 ≤ b z) (hρ : ∀ z, |ρ z| ≤ w z * b z) {χ : V → ℝ}
    (hχ : ∀ v, v ≠ r → lapApply src tgt w χ v
      = (∑ z, if tgt z = v then ρ z else 0) - ∑ z, if src z = v then ρ z else 0)
    (u v : V) : |χ u - χ v| ≤ ∑ z, b z := by
  classical
  set g : E → ℝ := fun z => w z * (χ (tgt z) - χ (src z)) - ρ z with hg
  set dv : V → ℝ := fun v => (∑ z, if tgt z = v then g z else 0) - ∑ z, if src z = v then g z else 0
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
  have hcut : ∀ S : Finset V, ∑ v ∈ S, dv v
      = ∑ z, ((if tgt z ∈ S then g z else 0) - if src z ∈ S then g z else 0) := by
    intro S
    simp only [hdv, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_ite_eq]
  have hall : ∀ v, dv v = 0 := fun v => by
    by_cases hv : v = r
    · have h := hcut Finset.univ
      simp only [Finset.mem_univ, ite_true, sub_self, Finset.sum_const_zero] at h
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) fun v _ hv => hdv0 v hv] at h
      rw [hv, h]
    · exact hdv0 v hv
  have hone : ∀ a e : V, χ e - χ a ≤ ∑ z, b z := by
    intro a e
    by_contra hlt
    rw [not_le] at hlt
    -- a value between them in no small gap
    set I : E → Set ℝ := fun z => if |χ (tgt z) - χ (src z)| ≤ b z then
      Set.Ico (min (χ (tgt z)) (χ (src z))) (max (χ (tgt z)) (χ (src z))) else ∅ with hI
    have hvol : volume (⋃ z, I z) ≤ ENNReal.ofReal (∑ z, b z) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hb z]
      refine Finset.sum_le_sum fun z _ => ?_
      simp only [hI]
      split_ifs with h
      · rw [Real.volume_Ico, max_sub_min_eq_abs']
        exact ENNReal.ofReal_le_ofReal h
      · simp
    obtain ⟨c, hcI, hcU⟩ : ∃ c ∈ Set.Ico (χ a) (χ e), c ∉ ⋃ z, I z := by
      by_contra hno
      push Not at hno
      have h1 : volume (Set.Ico (χ a) (χ e)) ≤ volume (⋃ z, I z) := measure_mono hno
      rw [Real.volume_Ico] at h1
      have h2 := h1.trans hvol
      rw [ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun z _ => hb z)] at h2
      linarith
    have hgap : ∀ z, c ∈ Set.Ico (min (χ (tgt z)) (χ (src z))) (max (χ (tgt z)) (χ (src z))) →
        b z < |χ (tgt z) - χ (src z)| := fun z hz => by
      by_contra hle
      exact hcU (Set.mem_iUnion.2 ⟨z, by simp only [hI, not_lt.1 hle, ite_true]; exact hz⟩)
    set S : Finset V := Finset.univ.filter fun v => c < χ v with hS
    have hmem : ∀ v, v ∈ S ↔ c < χ v := fun v => by simp [hS]
    obtain ⟨z₀, hz₀, hcr⟩ := hcross S ⟨e, (hmem e).2 hcI.2⟩
      ⟨a, Finset.mem_compl.2 fun h => absurd ((hmem a).1 h) (not_lt.2 hcI.1)⟩
    have hterm : ∀ z, 0 ≤ (if tgt z ∈ S then g z else 0) - (if src z ∈ S then g z else 0)
        ∧ (0 < w z → ((tgt z ∈ S ∧ src z ∉ S) ∨ (src z ∈ S ∧ tgt z ∉ S)) →
          0 < (if tgt z ∈ S then g z else 0) - (if src z ∈ S then g z else 0)) := by
      intro z
      have hρz := abs_le.1 (hρ z)
      by_cases ht : tgt z ∈ S <;> by_cases hs : src z ∈ S
      · simp [ht, hs]
      · have h1 := (hmem _).1 ht
        have h2 : χ (src z) ≤ c := not_lt.1 fun h => hs ((hmem _).2 h)
        have h3 := hgap z ⟨(min_le_right _ _).trans h2, h1.trans_le (le_max_left _ _)⟩
        rw [abs_of_pos (by linarith)] at h3
        simp only [ht, hs, ite_true, ite_false, sub_zero, hg]
        have h4 := mul_le_mul_of_nonneg_left h3.le (hw z)
        exact ⟨by linarith, fun hwz _ => by linarith [mul_lt_mul_of_pos_left h3 hwz]⟩
      · have h1 := (hmem _).1 hs
        have h2 : χ (tgt z) ≤ c := not_lt.1 fun h => ht ((hmem _).2 h)
        have h3 := hgap z ⟨(min_le_left _ _).trans h2, h1.trans_le (le_max_right _ _)⟩
        rw [abs_of_neg (by linarith)] at h3
        simp only [ht, hs, ite_true, ite_false, zero_sub, hg]
        have h4 := mul_le_mul_of_nonneg_left h3.le (hw z)
        exact ⟨by linarith, fun hwz _ => by linarith [mul_lt_mul_of_pos_left h3 hwz]⟩
      · simp [ht, hs]
    have hsum := hcut S
    rw [Finset.sum_eq_zero fun v _ => hall v] at hsum
    have := Finset.sum_pos' (fun z _ => (hterm z).1) ⟨z₀, Finset.mem_univ z₀, (hterm z₀).2 hz₀ hcr⟩
    linarith
  rw [abs_le]
  constructor
  · linarith [hone u v]
  · linarith [hone v u]

end EdgeErrors

section PairFlows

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
    rcases Sym2.eq_iff.1 (show s(a.1, v) = s(b.1, v) from congrArg Subtype.val hab) with ⟨h, -⟩ | h
    · exact Subtype.ext h
    · exact absurd h.1 a.2
  · exact fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)
  · intro z _ hz
    have hs : edgeSrc z ≠ v := fun hs => hz (by
      have ht : edgeTgt z ≠ v := fun ht => edgeSrc_ne_edgeTgt z (hs.trans ht.symm)
      refine ⟨⟨edgeTgt z, ht⟩, Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext ?_⟩
      show s(edgeTgt z, v) = z.1
      rw [← mk_edgeSrc_edgeTgt z, hs, Sym2.eq_swap])
    have ht : edgeTgt z ≠ v := fun ht => hz (by
      refine ⟨⟨edgeSrc z, hs⟩, Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext ?_⟩
      show s(edgeSrc z, v) = z.1
      rw [← mk_edgeSrc_edgeTgt z, ht])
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

/-- **The equations of a fit on the complete graph** (`PairFit W χ e r`): at every host `v` but `r`,
the residuals `χ v - χ u - e u v` of the pairs with the other hosts `u`, weighted by `W`, sum to
zero: the normal equations of the weighted least-squares fit of the differences of `χ` to `e`. -/
def PairFit (W : H → H → ℝ) (χ : H → ℝ) (e : H → H → ℝ) (r : H) : Prop :=
  ∀ v, v ≠ r → ∑ u ∈ Finset.univ.erase v, W u v * (χ v - χ u - e u v) = 0

/-- **The share of a pair in a triangle** (`triangleShare`): `1 / W u v` over the sum of `1 / W`
over the three pairs of the hosts `u`, `v`, `s`. -/
def triangleShare (W : H → H → ℝ) (u v s : H) : ℝ :=
  1 / W u v / (1 / W u v + 1 / W u s + 1 / W v s)

/-- `PairFit` as normal equations on the edges. -/
private theorem pairFit_iff_lap {W : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u) {χ : H → ℝ}
    {e : H → H → ℝ} (he : ∀ u v, u ≠ v → e u v = -e v u) {r : H} :
    PairFit W χ e r ↔ ∀ v, v ≠ r →
      lapApply edgeSrc edgeTgt (fun z => W (edgeSrc z) (edgeTgt z)) χ v
        = lapRhs edgeSrc edgeTgt (fun z => W (edgeSrc z) (edgeTgt z))
          (fun z => e (edgeSrc z) (edgeTgt z)) v := by
  refine forall₂_congr fun v _ => ?_
  have h1 := edge_div_eq (fun u v => W u v * (χ v - χ u)) (fun u v huv => by
    rw [hWs u v huv]; ring) v
  have h2 := edge_div_eq (fun u v => W u v * e u v) (fun u v huv => by
    rw [hWs u v huv, he u v huv]; ring) v
  have h3 : lapApply edgeSrc edgeTgt (fun z => W (edgeSrc z) (edgeTgt z)) χ v
      = ∑ u ∈ Finset.univ.erase v, W u v * (χ v - χ u) := h1
  have h4 : lapRhs edgeSrc edgeTgt (fun z => W (edgeSrc z) (edgeTgt z))
      (fun z => e (edgeSrc z) (edgeTgt z)) v = ∑ u ∈ Finset.univ.erase v, W u v * e u v := h2
  rw [h3, h4, ← sub_eq_zero (a := ∑ u ∈ Finset.univ.erase v, W u v * (χ v - χ u)),
    ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- **The exact graph BLUE solves the equations of the fit** (`exactGraphBlue_pairFit`). -/
theorem exactGraphBlue_pairFit {nonSender : List H} {r : H} (hc : CoversNonSender nonSender r)
    {W : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u) (hW : ∀ u v, u ≠ v → 0 < W u v)
    {A : H → H → ℝ} (hA : ∀ u v, u ≠ v → A u v = -A v u) :
    exactGraphBlue nonSender r W A r = 0 ∧ PairFit W (exactGraphBlue nonSender r W A) A r := by
  obtain ⟨h0, h⟩ := exactGraphBlue_spec hc (fun a b hab => (hW a b hab).le)
    (fun v => by
      by_cases hv : r = v
      · rw [hv]
      · exact Relation.ReflTransGen.single (Or.inl (hW r v hv))) A
  set φ := exactGraphBlue nonSender r W A with hφ
  have hpair : ∀ (F : H → H → ℝ), (∀ u v, u ≠ v → F u v = -F v u) → ∀ v,
      (∑ p : H × H, if p.2 = v then F p.1 p.2 else 0)
        - (∑ p : H × H, if p.1 = v then F p.1 p.2 else 0)
      = 2 * ∑ u ∈ Finset.univ.erase v, F u v := fun F hF v => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun a b => if a = v then F a b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), sub_self,
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hF v u (Finset.ne_of_mem_erase hu).symm]
    ring
  refine ⟨h0, fun v hv => ?_⟩
  have h1 := hpair (fun u v => W u v * (φ v - φ u)) (fun u v huv => by rw [hWs u v huv]; ring) v
  have h2 := hpair (fun u v => W u v * A u v) (fun u v huv => by
    rw [hWs u v huv, hA u v huv]; ring) v
  have h3 : 2 * ∑ u ∈ Finset.univ.erase v, W u v * (φ v - φ u)
      = 2 * ∑ u ∈ Finset.univ.erase v, W u v * A u v := by
    rw [← h1, ← h2]
    exact h v hv
  have h4 := mul_left_cancel₀ (two_ne_zero) h3
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h4
  simpa only [mul_sub] using h4

/-- **The fit of small differences is small, for any weights** (`PairFit.abs_sub_le`): any two
values of the fit of `e` differ by at most the sum over the edges of the sizes `b` of `e`. -/
theorem PairFit.abs_sub_le {W : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u)
    (hW : ∀ u v, u ≠ v → 0 < W u v) {χ : H → ℝ} {e b : H → H → ℝ}
    (he : ∀ u v, u ≠ v → e u v = -e v u) {r : H} (h : PairFit W χ e r)
    (hb : ∀ u v, u ≠ v → |e u v| ≤ b u v) (u v : H) :
    |χ u - χ v| ≤ ∑ z : Edge H, b (edgeSrc z) (edgeTgt z) := by
  have hpos : ∀ z : Edge H, 0 < W (edgeSrc z) (edgeTgt z) := fun z => hW _ _ (edgeSrc_ne_edgeTgt z)
  refine abs_sub_le_sum_of_flow edgeSrc edgeTgt (w := fun z => W (edgeSrc z) (edgeTgt z))
    (ρ := fun z => W (edgeSrc z) (edgeTgt z) * e (edgeSrc z) (edgeTgt z))
    (fun z => (hpos z).le) (fun S hS hSc => ?_) r
    (fun z => (abs_nonneg _).trans (hb _ _ (edgeSrc_ne_edgeTgt z)))
    (fun z => by
      rw [abs_mul, abs_of_pos (hpos z)]
      exact mul_le_mul_of_nonneg_left (hb _ _ (edgeSrc_ne_edgeTgt z)) (hpos z).le)
    ((pairFit_iff_lap hWs he).1 h) u v
  obtain ⟨a, ha⟩ := hS
  obtain ⟨c, hc⟩ := hSc
  have hac : a ≠ c := fun h => Finset.mem_compl.1 hc (h ▸ ha)
  refine ⟨GenerativeWorld.pairOf a c hac, hpos _, ?_⟩
  unfold edgeTgt edgeSrc
  rcases GenerativeWorld.refOrientation_pairOf a c hac with h' | h' <;> rw [h']
  · exact Or.inr ⟨ha, Finset.mem_compl.1 hc⟩
  · exact Or.inl ⟨ha, Finset.mem_compl.1 hc⟩

/-- **The fit on three hosts** (`PairFit.sub_eq_triangle`): across the pair `u`, `v` the fit takes
the share `1 - l` of what `e` says on the pair itself and the share `l` of what it says along the
way over the third host, where `l` is the share of `1 / W u v` in the sum of `1 / W` over the three
pairs: the share of its squared round-trip time, if the weights are their inverses. -/
theorem PairFit.sub_eq_triangle {W : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u)
    (hW : ∀ u v, u ≠ v → 0 < W u v) {χ : H → ℝ} {e : H → H → ℝ}
    (he : ∀ u v, u ≠ v → e u v = -e v u) {r : H} (h : PairFit W χ e r) {u v s : H} (huv : u ≠ v)
    (hus : u ≠ s) (hvs : v ≠ s) (hall : ∀ x, x = u ∨ x = v ∨ x = s) :
    χ u - χ v = (1 - triangleShare W u v s) * e v u - triangleShare W u v s * (e s v + e u s) := by
  have hsum : ∀ x y z : H, x ≠ y → x ≠ z → y ≠ z → (∀ t, t = x ∨ t = y ∨ t = z) →
      ∀ F : H → ℝ, ∑ t ∈ Finset.univ.erase z, F t = F x + F y := by
    intro x y z hxy hxz hyz hcov F
    have : Finset.univ.erase z = ({x, y} : Finset H) := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ht
        rcases hcov t with h | h | h
        exacts [Or.inl h, Or.inr h, absurd h ht]
      · rintro (rfl | rfl)
        exacts [hxz, hyz]
    rw [this, Finset.sum_pair hxy]
  have ha := hW u v huv
  have hbp := hW u s hus
  have hcp := hW v s hvs
  unfold triangleShare
  set a := W u v with hadef
  set p := W u s with hpdef
  set q := W v s with hqdef
  have hD : 0 < 1 / a + 1 / p + 1 / q := by positivity
  -- the flows around the triangle are equal
  have hflow : a * (χ u - χ v - e v u) = q * (χ v - χ s - e s v)
      ∧ a * (χ u - χ v - e v u) = p * (χ s - χ u - e u s) := by
    have e1 : ∀ x y z : H, x ≠ y → x ≠ z → y ≠ z → (∀ t, t = x ∨ t = y ∨ t = z) → z ≠ r →
        W x z * (χ z - χ x - e x z) + W y z * (χ z - χ y - e y z) = 0 := fun x y z hxy hxz hyz hcov
      hz => by rw [← hsum x y z hxy hxz hyz hcov fun t => W t z * (χ z - χ t - e t z)]; exact h z hz
    have hU : u ≠ r → a * (χ u - χ v - e v u) + p * (χ u - χ s - e s u) = 0 := fun hur => by
      have := e1 v s u hvs huv.symm hus.symm
        (fun t => (hall t).elim (fun h => .inr (.inr h)) (·.elim .inl (.inr ∘ .inl))) hur
      rwa [hWs v u huv.symm, hWs s u hus.symm] at this
    have hV : v ≠ r → a * (χ v - χ u - e u v) + q * (χ v - χ s - e s v) = 0 := fun hvr => by
      have := e1 u s v hus huv hvs.symm
        (fun t => (hall t).elim .inl (·.elim (fun h => .inr (.inr h)) (.inr ∘ .inl))) hvr
      rwa [hWs s v hvs.symm] at this
    have hS : s ≠ r → p * (χ s - χ u - e u s) + q * (χ s - χ v - e v s) = 0 := fun hsr =>
      e1 u v s huv hus hvs hall hsr
    have n1 := he u v huv
    have n2 := he u s hus
    have n3 := he v s hvs
    rcases eq_or_ne u r with rfl | hur
    · have h2 := hV huv.symm
      have h3 := hS hus.symm
      rw [n1] at h2
      rw [n2] at h3 ⊢
      rw [n3] at h3
      constructor <;> nlinarith
    · rcases eq_or_ne v r with rfl | hvr
      · have h1 := hU huv
        have h3 := hS hvs.symm
        rw [n3] at h3
        rw [n2] at h3 ⊢
        constructor <;> nlinarith
      · have h1 := hU hur
        have h2 := hV hvr
        rw [n1] at h2
        rw [n2]
        constructor <;> nlinarith
  set G := a * (χ u - χ v - e v u) with hG
  have h1 : χ u - χ v = e v u + G / a := by rw [hG, mul_div_cancel_left₀ _ ha.ne']; ring
  have h2 : χ v - χ s = e s v + G / q := by
    rw [hflow.1, mul_div_cancel_left₀ _ hcp.ne']; ring
  have h3 : χ s - χ u = e u s + G / p := by
    rw [hflow.2, mul_div_cancel_left₀ _ hbp.ne']; ring
  have hGa : G / a = -(1 / a / (1 / a + 1 / p + 1 / q) * (e v u + e s v + e u s)) := by
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hD.ne']
    have e1 : G * (1 / a + 1 / p + 1 / q) = G / a + G / p + G / q := by ring
    have e2 : G / a * (1 / a + 1 / p + 1 / q) = 1 / a * (G * (1 / a + 1 / p + 1 / q)) := by ring
    rw [e2, e1, show G / a + G / p + G / q = -(e v u + e s v + e u s) by linarith]
    ring
  rw [h1, hGa]
  ring

omit [Fintype H] [DecidableEq H] in
/-- The share of a pair is in `(0, 1)`. -/
theorem triangleShare_mem {W : H → H → ℝ} (hW : ∀ u v, u ≠ v → 0 < W u v) {u v s : H}
    (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) :
    0 < triangleShare W u v s ∧ triangleShare W u v s < 1 := by
  have h1 : 0 < 1 / W u v := one_div_pos.2 (hW u v huv)
  have h2 : 0 < 1 / W u s := one_div_pos.2 (hW u s hus)
  have h3 : 0 < 1 / W v s := one_div_pos.2 (hW v s hvs)
  unfold triangleShare
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- **The fit of small differences on three hosts** (`PairFit.abs_sub_le_triangle`): across a pair
it is at most `1 - l` of the size `b` of `e` on the pair plus `l` of its size on the others. A pair
with a short round trip is hardly affected by the others. -/
theorem PairFit.abs_sub_le_triangle {W : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u)
    (hW : ∀ u v, u ≠ v → 0 < W u v) {χ : H → ℝ} {e b : H → H → ℝ}
    (he : ∀ u v, u ≠ v → e u v = -e v u) {r : H} (h : PairFit W χ e r) {u v s : H} (huv : u ≠ v)
    (hus : u ≠ s) (hvs : v ≠ s) (hall : ∀ x, x = u ∨ x = v ∨ x = s)
    (hb : ∀ u v, u ≠ v → |e u v| ≤ b u v) :
    |χ u - χ v| ≤ (1 - triangleShare W u v s) * b u v
      + triangleShare W u v s * (b u s + b v s) := by
  obtain ⟨hl0, hl1⟩ := triangleShare_mem hW huv hus hvs
  have b1 : |e v u| ≤ b u v := by rw [he v u huv.symm, abs_neg]; exact hb u v huv
  have b2 : |e s v| ≤ b v s := by rw [he s v hvs.symm, abs_neg]; exact hb v s hvs
  rw [h.sub_eq_triangle hWs hW he huv hus hvs hall]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left b1 (by linarith)
  · rw [abs_mul, abs_of_pos hl0]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hb u s hus])) hl0.le

/-- **Fits of the same differences with different weights** (`PairFit.sub_sub_triangle`) differ on
three hosts by the difference of the shares of the pair times the sum of the differences around the
triangle. -/
theorem PairFit.sub_sub_triangle {W W₀ : H → H → ℝ} (hWs : ∀ u v, u ≠ v → W u v = W v u)
    (hW : ∀ u v, u ≠ v → 0 < W u v) (hWs₀ : ∀ u v, u ≠ v → W₀ u v = W₀ v u)
    (hW₀ : ∀ u v, u ≠ v → 0 < W₀ u v) {ψ ψ₀ : H → ℝ} {x : H → H → ℝ}
    (hx : ∀ u v, u ≠ v → x u v = -x v u) {r : H} (h : PairFit W ψ x r) (h₀ : PairFit W₀ ψ₀ x r)
    {u v s : H} (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) (hall : ∀ x, x = u ∨ x = v ∨ x = s) :
    (ψ u - ψ v) - (ψ₀ u - ψ₀ v)
      = -((triangleShare W u v s - triangleShare W₀ u v s) * (x v u + x s v + x u s)) := by
  rw [h.sub_eq_triangle hWs hW hx huv hus hvs hall,
    h₀.sub_eq_triangle hWs₀ hW₀ hx huv hus hvs hall]
  ring

/-- **Fits of the same differences with different weights** (`PairFit.sub_fit`): the difference of
the fits with the weights `W` and `W₀` is the fit with the weights `W` of the residuals of the
other, times the relative differences of the weights. -/
theorem PairFit.sub_fit {W W₀ : H → H → ℝ} (hW : ∀ u v, u ≠ v → 0 < W u v) {ψ ψ₀ : H → ℝ}
    {x : H → H → ℝ} {r : H} (h : PairFit W ψ x r) (h₀ : PairFit W₀ ψ₀ x r) :
    PairFit W (fun v => ψ v - ψ₀ v)
      (fun u v => (W₀ u v - W u v) / W u v * (ψ₀ v - ψ₀ u - x u v)) r := by
  intro v hv
  have h1 := h v hv
  have h2 := h₀ v hv
  rw [← sub_eq_zero.2 (h1.trans h2.symm), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hne := (hW u v (Finset.ne_of_mem_erase hu)).ne'
  field_simp
  ring

/-- **The error of a fit** (`PairFit.err`): if the differences `A` are those of `θ` minus `x` plus
`ν`, the fit of `A` minus `θ` plus the fit of `x` is the fit of `ν`. -/
theorem PairFit.err {W : H → H → ℝ} {φ ψ : H → ℝ} {A x : H → H → ℝ} {r : H} (h : PairFit W φ A r)
    (hx : PairFit W ψ x r) (θ : H → ℝ) :
    PairFit W (fun v => φ v - (θ v - ψ v)) (fun u v => A u v - (θ v - θ u - x u v)) r := by
  intro v hv
  have h1 := congrArg₂ (· + ·) (h v hv) (hx v hv)
  simp only [add_zero, ← Finset.sum_add_distrib] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun u _ => by ring

end PairFlows

/-! ## The graph BLUE of the algorithm, with an error of each pair -/

section PairBlue

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}

/-- The precision weight of a pair of hosts in the graph BLUE of the algorithm. -/
def blueWeight (m : Told H R) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ)
    (u v : H) : ℝ :=
  if u = v then 0 else ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
    (2 * m.pairShape u v + 1) * measuredEdgeWeight p.rttFloor e.minRtt).getD 0

/-- The measurement of a pair of hosts in the graph BLUE of the algorithm. -/
def blueOffset (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) (u v : H) : ℝ :=
  ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e => e.offsetAt now).getD 0

/-- The measured slope of a pair of hosts in the graph BLUE of the algorithm. -/
def blueSlope (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) (u v : H) : ℝ :=
  ((edgeLookup (freshEdges p.adaptTime now edges) u v).map EdgeEst.slope).getD 0

/-- The asymmetry of the least delays of a pair of hosts. -/
def pairAsym (f : Member m) (d : Draw H R) (u v : H) : ℝ :=
  asymOffset (Draw.leastDelay d f u v) (Draw.leastDelay d f v u)

omit [DecidableEq H] in
/-- The asymmetry of a pair is at most half of its round trip. -/
theorem abs_pairAsym_le (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hmem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1) (u v : H) :
    |pairAsym f d u v| ≤ f.roundTrip u v / 2 := by
  have hR := f.roundTrip_pos u v
  have h1 := hmem u v
  have e : pairAsym f d u v = (1 / 2 - d.split u v) * f.roundTrip u v := by
    unfold pairAsym asymOffset Draw.leastDelay
    rw [f.roundTrip_symm v u, show d.split v u = 1 - d.split u v by linarith [hswap u v]]
    ring
  rw [e, abs_mul, abs_of_pos hR]
  have : |1 / 2 - d.split u v| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  nlinarith

/-- **All pairs of a clock graph have fresh estimates** (`AllFresh`). -/
def AllFresh (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) : Prop :=
  EdgesOk edges ∧ ∀ u v, u ≠ v → ∃ e, edgeLookup (freshEdges p.adaptTime now edges) u v = some e

variable {p : ProtocolParams ℝ} {edges : List (H × H × EdgeEst ℝ)} {now : ℝ}

/-- The weights of a graph of fresh estimates are positive and symmetric, and its measurements are
antisymmetric. -/
theorem AllFresh.blue (h : AllFresh p edges now) (hfl : 0 < p.rttFloor) :
    (∀ u v, u ≠ v → blueWeight m p edges now u v = blueWeight m p edges now v u)
      ∧ (∀ u v, u ≠ v → 0 < blueWeight m p edges now u v)
      ∧ (∀ u v, u ≠ v → blueOffset p edges now u v = -blueOffset p edges now v u)
      ∧ ∀ u v, u ≠ v → blueSlope p edges now u v = -blueSlope p edges now v u := by
  have hok : EdgesOk (freshEdges p.adaptTime now edges) := h.1.sublist List.filter_sublist
  refine ⟨fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_, fun u v huv => ?_⟩ <;>
    obtain ⟨e, he⟩ := h.2 u v huv
  · unfold blueWeight
    rw [ite_eq_right huv, ite_eq_right huv.symm, edgeLookup_swap hok huv, he]
    simp only [Option.map_some, Option.getD_some, EdgeEst.reverse, m.pairShape_symm u v]
  · unfold blueWeight
    rw [ite_eq_right huv, he]
    exact mul_pos (by linarith [m.pairShape_pos u v]) (measuredEdgeWeight_pos hfl _)
  · unfold blueOffset
    rw [edgeLookup_swap hok huv, he]
    simp only [Option.map_some, Option.getD_some, EdgeEst.offsetAt, EdgeEst.reverse]
    ring
  · unfold blueSlope
    rw [edgeLookup_swap hok huv, he]
    simp [EdgeEst.reverse]

variable [Fintype H]

/-- **The offsets and the slopes of the algorithm are fits** to the measurements of the pairs. -/
theorem AllFresh.blueSolve_pairFit (h : AllFresh p edges now) (hfl : 0 < p.rttFloor)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    PairFit (blueWeight m p edges now) (fun v => (blueSolve (ToldConfig.ofTold m) p edges now v).1)
        (blueOffset p edges now) m.sender
      ∧ PairFit (blueWeight m p edges now)
        (fun v => (blueSolve (ToldConfig.ofTold m) p edges now v).2) (blueSlope p edges now)
          m.sender := by
  obtain ⟨h1, h2, h3, h4⟩ := h.blue (m := m) hfl
  have hc := remotes_coversNonSender hex
  exact ⟨(exactGraphBlue_pairFit hc h1 h2 h3).2, (exactGraphBlue_pairFit hc h1 h2 h4).2⟩

/-- **The asymmetry shift with the algorithm's own weights** (`ownShift`): what the graph BLUE of
the algorithm makes of the asymmetries of the pairs. -/
def ownShift (m : Told H R) (f : Member m) (d : Draw H R) (p : ProtocolParams ℝ)
    (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) : H → ℝ :=
  exactGraphBlue (ToldConfig.ofTold m).remotes m.sender (blueWeight m p edges now) (pairAsym f d)

omit [DecidableEq H] [Fintype H] in
/-- The asymmetry of a pair is antisymmetric. -/
theorem pairAsym_swap (u v : H) : pairAsym f d u v = -pairAsym f d v u := by
  unfold pairAsym asymOffset
  ring

/-- The shift with the algorithm's own weights is the fit to the asymmetries. -/
theorem AllFresh.ownShift_pairFit (h : AllFresh p edges now) (hfl : 0 < p.rttFloor)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    PairFit (blueWeight m p edges now) (ownShift m f d p edges now) (pairAsym f d) m.sender := by
  obtain ⟨h1, h2, -⟩ := h.blue (m := m) hfl
  exact (exactGraphBlue_pairFit (remotes_coversNonSender hex) h1 h2
    fun u v _ => pairAsym_swap u v).2

omit [DecidableEq H] [Fintype H] in
/-- The precision weights `(2 * pairShape + 1) / roundTrip²` of the pairs. -/
private theorem rttWeight_symm (m : Told H R) (f : Member m) (u v : H) :
    (2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2
      = (2 * m.pairShape v u + 1) / f.roundTrip v u ^ 2 := by
  rw [m.pairShape_symm, f.roundTrip_symm]

/-- The shift with the true round-trip times is the fit to the asymmetries with their weights. -/
theorem measuredShift_pairFit (hswap : ∀ i j, d.split i j + d.split j i = 1) :
    PairFit (fun u v => (2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2)
      (measuredShift m f d.edgeSplits) (pairAsym f d) m.sender := by
  rw [pairFit_iff_lap (fun u v _ => rttWeight_symm m f u v) fun u v _ => pairAsym_swap u v]
  intro v hv
  have h := measuredShift_normal m f d.edgeSplits hv
  have ew : (fun z : Edge H => (2 * m.pairShape (edgeSrc z) (edgeTgt z) + 1)
        / f.roundTrip (edgeSrc z) (edgeTgt z) ^ 2) = measuredWeight m f := by
    funext z; unfold measuredWeight Told.edgeShape
    rw [← (GenerativeWorld.refOrientation H z).2]; rfl
  have e : (fun z => pairAsym f d (edgeSrc z) (edgeTgt z)) = edgeMeas f d.edgeSplits := by
    funext z
    exact asymOffset_leastDelay_edge hswap z
  rw [ew, e]
  exact h

/-- **The error of the graph BLUE against the shift with its own weights**
(`AllFresh.blueSolve_ownShift_error_le`): any two hosts' offsets differ from `θ` minus `ownShift` by
at most the sum of the errors `ε` of the pairs, for any number of hosts. The errors of the weights
do not enter, nor does the floor of the round-trip times. -/
theorem AllFresh.blueSolve_ownShift_error_le (h : AllFresh p edges now) (hfl : 0 < p.rttFloor)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {θ : H → ℝ} {ε : H → H → ℝ}
    (hε : ∀ u v, u ≠ v → |blueOffset p edges now u v - (θ v - θ u - pairAsym f d u v)| ≤ ε u v)
    (u v : H) :
    |((blueSolve (ToldConfig.ofTold m) p edges now u).1 - (θ u - ownShift m f d p edges now u))
        - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
          - (θ v - ownShift m f d p edges now v))|
      ≤ ∑ z : Edge H, ε (edgeSrc z) (edgeTgt z) := by
  obtain ⟨h1, h2, h3, -⟩ := h.blue (m := m) hfl
  exact ((h.blueSolve_pairFit hfl hex).1.err (h.ownShift_pairFit hfl hex) θ).abs_sub_le h1 h2
    (fun u v huv => by
      have := h3 u v huv
      have := pairAsym_swap (f := f) (d := d) u v
      linarith) hε u v

/-- **The error of the graph BLUE on three hosts, with an error of each pair**
(`AllFresh.blueSolve_triangle_error_le`). -/
theorem AllFresh.blueSolve_triangle_error_le (h : AllFresh p edges now) (hfl : 0 < p.rttFloor)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hmem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1) {θ : H → ℝ} {ε : H → H → ℝ}
    (hε : ∀ u v, u ≠ v → |blueOffset p edges now u v - (θ v - θ u - pairAsym f d u v)| ≤ ε u v)
    {u v s : H} (huv : u ≠ v) (hus : u ≠ s) (hvs : v ≠ s) (hall : ∀ x, x = u ∨ x = v ∨ x = s)
    {l l₀ : ℝ} (hl : l = triangleShare (blueWeight m p edges now) u v s)
    (hl₀ : l₀ = triangleShare (fun u v => (2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2) u v s) :
    |((blueSolve (ToldConfig.ofTold m) p edges now u).1
          - (θ u - measuredShift m f d.edgeSplits u))
        - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
          - (θ v - measuredShift m f d.edgeSplits v))|
      ≤ ((1 - l) * ε u v + l * (ε u s + ε v s))
        + |l - l₀| * ((f.roundTrip u v + f.roundTrip u s + f.roundTrip v s) / 2) := by
  obtain ⟨h1, h2, h3, -⟩ := h.blue (m := m) hfl
  have hfit := (h.blueSolve_pairFit hfl hex).1
  have hown := h.ownShift_pairFit (f := f) (d := d) hfl hex
  have hRpos : ∀ u v : H, u ≠ v → 0 < (2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2 :=
    fun u v _ => div_pos (by linarith [m.pairShape_pos u v]) (sq_pos_of_pos (f.roundTrip_pos u v))
  have e1 := (hfit.err hown θ).abs_sub_le_triangle h1 h2 (fun u v huv => by
    have := h3 u v huv
    have := pairAsym_swap (f := f) (d := d) u v
    linarith) huv hus hvs hall hε
  have e2 := hown.sub_sub_triangle h1 h2 (fun u v _ => rttWeight_symm m f u v) hRpos
    (fun u v _ => pairAsym_swap u v) (measuredShift_pairFit hswap) huv hus hvs hall
  rw [← hl] at e1 e2
  rw [← hl₀] at e2
  have e3 : |pairAsym f d v u + pairAsym f d s v + pairAsym f d u s|
      ≤ (f.roundTrip u v + f.roundTrip u s + f.roundTrip v s) / 2 := by
    have b1 := abs_pairAsym_le (f := f) hswap hmem v u
    have b2 := abs_pairAsym_le (f := f) hswap hmem s v
    have b3 := abs_pairAsym_le (f := f) hswap hmem u s
    rw [f.roundTrip_symm v u] at b1
    rw [f.roundTrip_symm s v] at b2
    exact (abs_add_three _ _ _).trans (by linarith)
  have e4 : ((blueSolve (ToldConfig.ofTold m) p edges now u).1
        - (θ u - measuredShift m f d.edgeSplits u))
      - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
        - (θ v - measuredShift m f d.edgeSplits v))
      = (((blueSolve (ToldConfig.ofTold m) p edges now u).1 - (θ u - ownShift m f d p edges now u))
        - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
          - (θ v - ownShift m f d p edges now v)))
        - ((ownShift m f d p edges now u - ownShift m f d p edges now v)
          - (measuredShift m f d.edgeSplits u - measuredShift m f d.edgeSplits v)) := by ring
  rw [e4, e2]
  refine (abs_sub _ _).trans (add_le_add e1 ?_)
  rw [abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

/-- **The error of the graph BLUE with an error of each pair, for any number of hosts**
(`AllFresh.blueSolve_pair_error_le`): any two hosts' offsets differ from `θ` minus the asymmetry
shift by at most the sum over the pairs of their errors `ε` and of `2 ζ + ζ²` times half of their
round trip plus half of the sum of all round trips, where the least measured round trip of a pair is
within the relative error `ζ` of the true one, and the true ones are at least the floor. -/
theorem AllFresh.blueSolve_pair_error_le (h : AllFresh p edges now) (hfl : 0 < p.rttFloor)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hswap : ∀ i j, d.split i j + d.split j i = 1)
    (hmem : ∀ i j, d.split i j ∈ Set.Ioo (0 : ℝ) 1) {θ : H → ℝ} {ε ζ : H → H → ℝ}
    (hε : ∀ u v, u ≠ v → |blueOffset p edges now u v - (θ v - θ u - pairAsym f d u v)| ≤ ε u v)
    (hflR : ∀ u v, u ≠ v → p.rttFloor ≤ f.roundTrip u v) (hζ0 : ∀ u v, 0 ≤ ζ u v)
    (hζ : ∀ u v, u ≠ v → ∀ e, edgeLookup (freshEdges p.adaptTime now edges) u v = some e →
      |e.minRtt - f.roundTrip u v| ≤ ζ u v * f.roundTrip u v) (u v : H) :
    |((blueSolve (ToldConfig.ofTold m) p edges now u).1
          - (θ u - measuredShift m f d.edgeSplits u))
        - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
          - (θ v - measuredShift m f d.edgeSplits v))|
      ≤ (∑ z : Edge H, ε (edgeSrc z) (edgeTgt z))
        + ∑ z : Edge H, (2 * ζ (edgeSrc z) (edgeTgt z) + ζ (edgeSrc z) (edgeTgt z) ^ 2)
          * (f.roundTrip (edgeSrc z) (edgeTgt z) / 2
            + ∑ z : Edge H, f.roundTrip (edgeSrc z) (edgeTgt z) / 2) := by
  obtain ⟨h1, h2, h3, -⟩ := h.blue (m := m) hfl
  have hfit := (h.blueSolve_pairFit hfl hex).1
  have hown := h.ownShift_pairFit (f := f) (d := d) hfl hex
  have hmeas := measuredShift_pairFit (m := m) (f := f) hswap
  have hRpos : ∀ u v : H, u ≠ v → 0 < (2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2 :=
    fun u v _ => div_pos (by linarith [m.pairShape_pos u v]) (sq_pos_of_pos (f.roundTrip_pos u v))
  have e1 := (hfit.err hown θ).abs_sub_le h1 h2 (fun u v huv => by
    have := h3 u v huv
    have := pairAsym_swap (f := f) (d := d) u v
    linarith) hε u v
  have hres := hmeas.abs_sub_le (fun u v _ => rttWeight_symm m f u v) hRpos
    (fun u v _ => pairAsym_swap u v) (b := fun u v => f.roundTrip u v / 2)
    fun u v _ => abs_pairAsym_le hswap hmem u v
  have hw : ∀ u v, u ≠ v → |((2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2
      - blueWeight m p edges now u v)
      / blueWeight m p edges now u v| ≤ 2 * ζ u v + ζ u v ^ 2 := by
    intro u v huv
    obtain ⟨e, he⟩ := h.2 u v huv
    have hW := h2 u v huv
    have hshpos : 0 < 2 * m.pairShape u v + 1 := by linarith [m.pairShape_pos u v]
    have hWe : blueWeight m p edges now u v
        = (2 * m.pairShape u v + 1) * measuredEdgeWeight p.rttFloor (max p.rttFloor e.minRtt)
        := by
      unfold blueWeight measuredEdgeWeight
      rw [ite_eq_right huv, he]
      simp
    have hz := abs_le.1 (hζ u v huv e he)
    have hR := f.roundTrip_pos u v
    have hz0 := mul_nonneg (hζ0 u v) hR.le
    have hmax : |max p.rttFloor e.minRtt - f.roundTrip u v| ≤ ζ u v * f.roundTrip u v := by
      rw [abs_le]
      constructor
      · linarith [le_max_right p.rttFloor e.minRtt]
      · linarith [max_le (hflR u v huv |>.trans (le_add_of_nonneg_right hz0))
          (by linarith : e.minRtt ≤ f.roundTrip u v + ζ u v * f.roundTrip u v)]
    have hm := abs_le.1 hmax
    have hbase := abs_measuredEdgeWeight_sub_le hfl (le_max_left _ e.minRtt) hR (hζ0 u v)
      (by linarith) (by linarith)
    rw [abs_div, abs_of_pos hW, div_le_iff₀ hW, hWe,
      show (2 * m.pairShape u v + 1) / f.roundTrip u v ^ 2
        = (2 * m.pairShape u v + 1) * (1 / f.roundTrip u v ^ 2) by ring,
      ← mul_sub, abs_mul, abs_of_pos hshpos, abs_sub_comm,
      ← mul_assoc, mul_comm (2 * ζ u v + ζ u v ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hbase hshpos.le
  have e2 := (hown.sub_fit h2 hmeas).abs_sub_le h1 h2 (b := fun u v => (2 * ζ u v + ζ u v ^ 2)
      * (f.roundTrip u v / 2 + ∑ z : Edge H, f.roundTrip (edgeSrc z) (edgeTgt z) / 2))
    (fun u v huv => by
      rw [h1 u v huv, rttWeight_symm m f u v, pairAsym_swap u v]
      ring)
    (fun u v huv => by
      rw [abs_mul]
      refine mul_le_mul (hw u v huv) ?_ (abs_nonneg _) (by have := hζ0 u v; positivity)
      rw [add_comm]
      exact (abs_sub _ _).trans (add_le_add (hres v u) (abs_pairAsym_le hswap hmem u v))) u v
  have e4 : ((blueSolve (ToldConfig.ofTold m) p edges now u).1
        - (θ u - measuredShift m f d.edgeSplits u))
      - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
        - (θ v - measuredShift m f d.edgeSplits v))
      = (((blueSolve (ToldConfig.ofTold m) p edges now u).1 - (θ u - ownShift m f d p edges now u))
        - ((blueSolve (ToldConfig.ofTold m) p edges now v).1
          - (θ v - ownShift m f d p edges now v)))
        - ((ownShift m f d p edges now u - measuredShift m f d.edgeSplits u)
          - (ownShift m f d p edges now v - measuredShift m f d.edgeSplits v)) := by ring
  rw [e4]
  exact (abs_sub _ _).trans (add_le_add e1 e2)

end PairBlue

/-! ## The target of a sample from the offset of its own host -/

section TargetOfOffset

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
  {w : World H R} {p : ProtocolParams ℝ} {la : ℕ+}

/-- **The target position of a sample from the error of its own host's offset**
(`askedTarget_error_le_of_offset`): as `LinksQuiet.askedTarget_error_le`, but for sync information
whose offset is within `εg` of the host's offset from the sender minus `δ`, and whose slope is at
most `σ`, whatever the links of the other hosts. The shift `δ` is the host's asymmetry shift
(`measuredShift`, or `ownShift` with the algorithm's own weights), at most `X`, and zero at the
sender; the position `x` has the latency of the level `Le` minus `δ`, and lies within `Ξ` of the
reference frame. -/
theorem askedTarget_error_le_of_offset (hw : Devices m f d w) (hS : d.Shaped f) (hd : d.Regular f)
    (hκ1 : Real.exp m.clockTolerance - 1 < 1) {r : Fin R} {n b k ref : ℕ}
    {eO eC εg σ X τ Δa Ξ Le δ x refRead tgt t₀ : ℝ} (hb : 1 ≤ b)
    (hn : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).askedNext r = b)
    (hk : k ∈ (w.speaker r).block b) (horig : SpeakerOrigin m w p.devWin r eO b)
    (hsync : m.host r ≠ m.sender → ∃ s,
      (hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n).sync = some s
      ∧ s.refTime = (w.clock m.sender).read t₀
      ∧ |s.off - ((w.clock (m.host r)).read t₀ - (w.clock m.sender).read t₀ - δ)| ≤ εg
      ∧ |s.slope| ≤ σ)
    (hδ0 : m.host r = m.sender → δ = 0) (hεg : 0 ≤ εg) (hσ : 0 ≤ σ) (hX : |δ| ≤ X)
    (hcapRef : (hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n).capRef
      = some (ref, refRead, tgt))
    (hcap : |refRead - (w.clock m.sender).read (w.source.capture ref)| ≤ eC)
    (hlev : (hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n).levels r = Le)
    (ht : t₀ ≤ (w.speaker r).out k)
    (hage : (w.clock m.sender).read ((w.speaker r).out k) - (w.clock m.sender).read t₀ ≤ τ)
    (href : |(w.speaker r).out k - w.source.capture ref| ≤ Δa) (hxr : |x - (ref : ℝ)| ≤ Ξ)
    (hx : w.captured x = (w.speaker r).out k - (Le - δ)) :
    |stepAskedTargetAt (ToldConfig.ofTold m) p w la r n b k - x|
      ≤ m.rate * (estErr (Real.exp m.clockTolerance - 1) 2 εg σ X τ
          (eO + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) 2) eC)
        + m.rate * (Real.exp m.clockTolerance - 1) * Δa
        + (Real.exp m.clockTolerance - 1) * Ξ := by
  have hκ0 : 0 ≤ Real.exp m.clockTolerance - 1 := by
    linarith [Real.add_one_le_exp m.clockTolerance, m.clockTolerance_nonneg]
  obtain ⟨o, ho, hoerr⟩ := horig
  obtain ⟨hk1, hk2⟩ := (mem_block_iff (w.speaker r) b k).1 hk
  set st := hostStateAt (ToldConfig.ofTold m) p w la (w.host r) n with hst
  set eS := eO + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) 2 with heS
  have hs := Draw.hostRateBounds hw hS m.sender
  have hh := Draw.hostRateBounds hw hS (m.host r)
  have hout := outRead_error_le hw hS hκ1 r hk1 hk2 hoerr
  have heS0 : 0 ≤ eS := (abs_nonneg _).trans hout
  have hτ : 0 ≤ τ := by linarith [(w.clock m.sender).strictMono.monotone ht]
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hX
  have hrel0 : 0 ≤ relRateBound (Real.exp m.clockTolerance - 1) :=
    div_nonneg (by linarith) (by linarith)
  set outRead := o + (k : ℝ) / (ToldConfig.ofTold m).rate with houtRead
  have hoffs : |offsetFromSender (ToldConfig.ofTold m) (m.host r) st outRead
      - ((w.clock (m.host r)).read ((w.speaker r).out k)
        - (w.clock m.sender).read ((w.speaker r).out k) - δ)|
      ≤ syncErr (Real.exp m.clockTolerance - 1) 2 εg σ X τ eS := by
    by_cases hh' : m.host r = m.sender
    · rw [hδ0 hh', hh', offsetFromSender_sender, sub_self, sub_zero, sub_zero, abs_zero]
      unfold syncErr
      norm_num
      positivity
    · obtain ⟨s, hst', hrefT, h1, h2⟩ := hsync hh'
      refine offsetFromSender_error_le hs hh hκ1 hh' hst' hrefT h1 ?_ ?_ ht hage hout
      · norm_num
        exact h2
      · norm_num
        exact hX
  have hmain := askedTarget_sub_trueTarget_le hw hd p st
    ((w.clock (w.host r)).read ((w.speaker r).asked b)) r ((w.speaker r).block b)
    ((w.speaker r).reported b) k (δ_r := -δ) hcapRef hlev (by rw [hx]; ring)
  dsimp only at hmain
  have horigin := askedOrigin_eq (p := p) (la := la) hw r n hb hn ho
  dsimp only at horigin
  rw [← hst] at horigin
  rw [horigin] at hmain
  refine hmain.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ m.rate_pos.le)
    (mul_le_mul_of_nonneg_left href (mul_nonneg m.rate_pos.le hκ0)))
    (mul_le_mul_of_nonneg_left hxr hκ0))
  have e1 : |outRead - offsetFromSender (ToldConfig.ofTold m) (w.host r) st outRead
      - ((w.clock w.sender).read ((w.speaker r).out k) - -δ)|
      ≤ eS + syncErr (Real.exp m.clockTolerance - 1) 2 εg σ X τ eS := by
    rw [hw.host_eq, hw.sender_eq]
    have e : outRead - offsetFromSender (ToldConfig.ofTold m) (m.host r) st outRead
        - ((w.clock m.sender).read ((w.speaker r).out k) - -δ)
        = (outRead - (w.clock (m.host r)).read ((w.speaker r).out k))
          - (offsetFromSender (ToldConfig.ofTold m) (m.host r) st outRead
            - ((w.clock (m.host r)).read ((w.speaker r).out k)
              - (w.clock m.sender).read ((w.speaker r).out k) - δ)) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add hout hoffs)
  have e2 : |refRead - (w.clock w.sender).read (w.source.capture ref)| ≤ eC := by
    rw [hw.sender_eq]
    exact hcap
  unfold estErr
  exact add_le_add e1 e2

end TargetOfOffset

end Unisono.Solutions.Adaptive
