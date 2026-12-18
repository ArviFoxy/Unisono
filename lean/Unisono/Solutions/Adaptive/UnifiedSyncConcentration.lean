/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightCausal
public import Unisono.Solutions.Adaptive.UnifiedRenewalCox
public import Unisono.Solutions.Adaptive.UnifiedFullPriorTail
public import Unisono.Solutions.Adaptive.UnifiedTransportBound
public import Unisono.Solutions.Adaptive.UnifiedBoundKernel

/-!
# Sync Concentration, Deterministic `syncErrGate`, Zero-Drop Control & Median Device Filter

Establishes the four clock-synchronization and device-timestamp building blocks for
`unifiedTightSolution` on `UnifiedWorld` (100% parametric in all deployment parameters, all 6
objective weights `c : Weights`, and all `knobs : TightKnobs ℝ`; zero hardcoded magic constants):

1. **Section 1 (`MedianConcentration`):** `mergeSortK` sortedness and permutation invariants,
   strict-majority deterministic median error bound `medianK_abs_sub_le_of_majority`, and
   exponential Chernoff rejection of i.i.d. `devOutU` outliers across `2 * devWinHalf + 1` blocks.
2. **Section 2 (`ZeroDropControl`):** deterministic zero-drop theorem for `.ping` and `.pong`
   emitted by `stepTimer` under `gateOutbound` whenever `2 < tp.pingMsgs`, derived from
   `unifiedTightSolution_timerEvents_pairwise` and `tightParams_tick_eq_of_gt_two`.
3. **Section 3 (`DeterministicSyncGateInv`):** exact algebraic synced-clock identity
   `syncedOut - r_s(t) = (e_dev + e_slope + e_off) / (1 + s)` and the inductive run invariant
   `TightSyncInv` proving that every played sample of `unifiedTightSolution` satisfies the
   deterministic `syncErrGate` bound (`c.sync * syncErrGate^2 ≤ c.missed * dep.rate / 4`),
   preventing any `c.sync / c.missed` blowup on rare bad events across the entire weight orthant.
4. **Section 4 (`OneWayMinConcentration`):** exact `1 / N` tail and `2 s² / N²` second-moment
   concentration of the minimum of `N` independent `unitExp` / `pktJitter` probes, exponential
   half-window `allBusy` Cox queue concentration via `UnifiedRenewalCox`, exact probe-pair offset
   error decomposition into gauge asymmetry + queue/jitter excess, and closed-form `hyperMeasure`
   integration of squared gauge asymmetry.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (isTimerEvent)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Spec.GenerativeWorld (Tame backlog isBacklog_backlog pairOf)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Merge-Sort Correctness & Device-Timestamp Median Concentration -/

section MedianConcentration

theorem mergeSortedK_perm (xs ys : List ℝ) :
    (mergeSortedK xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeSortedK]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [mergeSortedK]
      | cons y ys ihy =>
          unfold mergeSortedK
          split_ifs
          · exact (ihx (y :: ys)).cons x
          · exact ((ihy.cons y).trans
              (List.perm_middle.symm.trans (List.Perm.refl _)))

theorem mergeSortedK_sorted {xs ys : List ℝ} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) :
    (mergeSortedK xs ys).Pairwise (· ≤ ·) := by
  induction xs generalizing ys with
  | nil => simpa [mergeSortedK] using hy
  | cons x xs ihx =>
      induction ys with
      | nil => simpa [mergeSortedK] using hx
      | cons y ys ihy =>
          unfold mergeSortedK
          rw [List.pairwise_cons] at hx hy
          split_ifs with hxy
          · have hle : x ≤ y := of_decide_eq_true hxy
            rw [List.pairwise_cons]
            refine ⟨?_, ihx hx.2 (List.pairwise_cons.mpr hy)⟩
            intro z hz
            rw [mergeSortedK_mem] at hz
            rcases hz with hzx | hzy
            · exact hx.1 z hzx
            · rcases List.mem_cons.mp hzy with rfl | hzy'
              · exact hle
              · exact hle.trans (hy.1 z hzy')
          · have hlt : y ≤ x := le_of_not_ge (fun h => hxy (decide_eq_true h))
            rw [List.pairwise_cons]
            refine ⟨?_, ihy hy.2⟩
            intro z hz
            rw [mergeSortedK_mem] at hz
            rcases hz with hzx | hzy
            · rcases List.mem_cons.mp hzx with rfl | hzx'
              · exact hlt
              · exact hlt.trans (hx.1 z hzx')
            · exact hy.1 z hzy

theorem mergeSortK_perm (fuel : ℕ) (xs : List ℝ) :
    (mergeSortK fuel xs).Perm xs := by
  induction fuel generalizing xs with
  | zero => simp [mergeSortK]
  | succ fuel ih =>
      unfold mergeSortK
      split_ifs with h
      · exact List.Perm.refl _
      · refine ((mergeSortedK_perm _ _).trans ((ih _).append (ih _))).trans ?_
        rw [List.take_append_drop]

theorem mergeSortK_sorted {fuel : ℕ} {xs : List ℝ} (hf : xs.length ≤ fuel) :
    (mergeSortK fuel xs).Pairwise (· ≤ ·) := by
  induction fuel generalizing xs with
  | zero =>
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf)
      subst hnil; simp [mergeSortK]
  | succ fuel ih =>
      unfold mergeSortK
      split_ifs with h
      · cases xs with
        | nil => simp
        | cons a tl =>
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
            subst htl; simp
      · have hgt : 2 ≤ xs.length := by omega
        have ht : (xs.take (xs.length / 2)).length ≤ fuel := by
          rw [List.length_take]; omega
        have hd : (xs.drop (xs.length / 2)).length ≤ fuel := by
          rw [List.length_drop]; omega
        exact mergeSortedK_sorted (ih ht) (ih hd)

private theorem pairwise_le_getElem {s : List ℝ} (hs : s.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < s.length) :
    s[i]'(lt_of_le_of_lt hij hj) ≤ s[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hs i j (lt_of_lt_of_le hlt hj.le) hj hlt

private theorem filter_length_le_of_forall_ge {s : List ℝ} {p : ℝ → Bool} {m : ℕ}
    (hm : m ≤ s.length) (h : ∀ i (hi : i < s.length), m ≤ i → p s[i] = false) :
    (s.filter p).length ≤ m := by
  have htake : s.filter p = (s.take m).filter p := by
    have hsp : s = s.take m ++ s.drop m := (List.take_append_drop m s).symm
    conv_lhs => rw [hsp]
    rw [List.filter_append]
    have hdrop : (s.drop m).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hlen : m + j < s.length := by rw [List.length_drop] at hj; omega
      have hget : (s.drop m)[j]'hj = s[m + j]'hlen := List.getElem_drop
      rw [hget]
      simp [h (m + j) hlen (Nat.le_add_right m j)]
    rw [hdrop, List.append_nil]
  rw [htake]
  exact (List.length_filter_le p (s.take m)).trans (by rw [List.length_take]; omega)

private theorem filter_length_le_of_forall_lt {s : List ℝ} {p : ℝ → Bool} {m : ℕ}
    (hm : m ≤ s.length) (h : ∀ i (hi : i < s.length), i < m → p s[i] = false) :
    (s.filter p).length ≤ s.length - m := by
  have hdrop : s.filter p = (s.drop m).filter p := by
    have hsp : s = s.take m ++ s.drop m := (List.take_append_drop m s).symm
    conv_lhs => rw [hsp]
    rw [List.filter_append]
    have htake : (s.take m).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hjm : j < m := by rw [List.length_take] at hj; omega
      have hjl : j < s.length := lt_of_lt_of_le hjm hm
      have hget : (s.take m)[j]'hj = s[j]'hjl := List.getElem_take
      rw [hget]
      simp [h j hjl hjm]
    rw [htake, List.nil_append]
  rw [hdrop]
  exact (List.length_filter_le p (s.drop m)).trans (by rw [List.length_drop])

/-- If strictly more than `xs.length / 2` elements of `xs` satisfy `z ≤ U`, then `medianK xs ≤ U`.
-/
theorem medianK_le_of_count_le (xs : List ℝ) (U : ℝ)
    (hcnt : xs.length / 2 < (xs.filter fun z => decide (z ≤ U)).length) :
    medianK xs ≤ U := by
  set s := mergeSortK xs.length xs
  have hperm : s.Perm xs := mergeSortK_perm xs.length xs
  have hlen : s.length = xs.length := hperm.length_eq
  have hsort : s.Pairwise (· ≤ ·) := mergeSortK_sorted le_rfl
  have hpos : 0 < s.length := by
    have h1 : (xs.filter fun z => decide (z ≤ U)).length ≤ xs.length := List.length_filter_le _ _
    omega
  have hne : s.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hpos)
  have hmid_lt : s.length / 2 < s.length := Nat.div_lt_self hpos (by omega)
  have hmed : medianK xs = s[s.length / 2]'hmid_lt := by
    unfold medianK
    dsimp only
    change (if s.isEmpty = true then s0 else s.getD (s.length / 2) s0) = _
    rw [hne]
    simp [List.getD, hmid_lt]
  rw [hmed]
  by_contra hgt
  push Not at hgt
  have hall : ∀ i (hi : i < s.length), s.length / 2 ≤ i → decide (s[i] ≤ U) = false := by
    intro i hi hge
    have hle : s[s.length / 2]'hmid_lt ≤ s[i]'hi := pairwise_le_getElem hsort hge hi
    exact decide_eq_false (not_le.mpr (lt_of_lt_of_le hgt hle))
  have hle_cnt : (s.filter fun z => decide (z ≤ U)).length ≤ s.length / 2 :=
    filter_length_le_of_forall_ge hmid_lt.le hall
  have hcnt_eq : (s.filter fun z => decide (z ≤ U)).length
      = (xs.filter fun z => decide (z ≤ U)).length := (hperm.filter _).length_eq
  omega

/-- If strictly more than `xs.length / 2` elements of `xs` satisfy `L ≤ z` (equivalently
`xs.length - xs.length / 2 ≤ count`, or for odd length `xs.length / 2 < count`), then
`L ≤ medianK xs`. -/
theorem le_medianK_of_count_ge (xs : List ℝ) (L : ℝ)
    (hcnt : xs.length - xs.length / 2 ≤ (xs.filter fun z => decide (L ≤ z)).length)
    (hne_xs : xs ≠ []) :
    L ≤ medianK xs := by
  set s := mergeSortK xs.length xs
  have hperm : s.Perm xs := mergeSortK_perm xs.length xs
  have hlen : s.length = xs.length := hperm.length_eq
  have hsort : s.Pairwise (· ≤ ·) := mergeSortK_sorted le_rfl
  have hpos : 0 < s.length := by rw [hlen]; exact List.length_pos_of_ne_nil hne_xs
  have hne : s.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hpos)
  have hmid_lt : s.length / 2 < s.length := Nat.div_lt_self hpos (by omega)
  have hmed : medianK xs = s[s.length / 2]'hmid_lt := by
    unfold medianK
    dsimp only
    change (if s.isEmpty = true then s0 else s.getD (s.length / 2) s0) = _
    rw [hne]
    simp [List.getD, hmid_lt]
  rw [hmed]
  by_contra hlt
  push Not at hlt
  have hall : ∀ i (hi : i < s.length), i < s.length / 2 + 1 → decide (L ≤ s[i]) = false := by
    intro i hi hle1
    have hle : s[i]'hi ≤ s[s.length / 2]'hmid_lt :=
      pairwise_le_getElem hsort (by omega) hmid_lt
    exact decide_eq_false (not_le.mpr (lt_of_le_of_lt hle hlt))
  have hle_cnt : (s.filter fun z => decide (L ≤ z)).length ≤ s.length - (s.length / 2 + 1) :=
    filter_length_le_of_forall_lt (by omega) hall
  have hcnt_eq : (s.filter fun z => decide (L ≤ z)).length
      = (xs.filter fun z => decide (L ≤ z)).length := (hperm.filter _).length_eq
  omega

/-- **Strict-majority deterministic median concentration (`medianK_abs_sub_le_of_majority`):**
if a nonempty list `xs` has strictly more than `xs.length / 2` elements within `δ` of `μ`
(for odd length `2m + 1`, this is `m + 1` elements), then `|medianK xs - μ| ≤ δ`. -/
theorem medianK_abs_sub_le_of_majority {xs : List ℝ} (hne : xs ≠ []) (μ δ : ℝ)
    (hcnt : xs.length / 2 < (xs.filter fun z => decide (|z - μ| ≤ δ)).length) :
    |medianK xs - μ| ≤ δ := by
  have hfilter_mono : ∀ (zs : List ℝ) (p q : ℝ → Bool), (∀ z, p z = true → q z = true) →
      (zs.filter p).length ≤ (zs.filter q).length := by
    intro zs p q hpq
    induction zs with
    | nil => simp
    | cons a tl ih =>
        simp only [List.filter_cons]
        cases hpa : p a with
        | false =>
            cases hqa : q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        | true =>
            have hqa : q a = true := hpq a hpa
            simp only [hqa, ↓reduceIte, List.length_cons]
            omega
  have h1 : (xs.filter fun z => decide (|z - μ| ≤ δ)).length
      ≤ (xs.filter fun z => decide (z ≤ μ + δ)).length :=
    hfilter_mono xs _ _ fun z hz => decide_eq_true (by have := (abs_le.mp (of_decide_eq_true hz)).2; linarith)
  have h2 : (xs.filter fun z => decide (|z - μ| ≤ δ)).length
      ≤ (xs.filter fun z => decide (μ - δ ≤ z)).length :=
    hfilter_mono xs _ _ fun z hz => decide_eq_true (by have := (abs_le.mp (of_decide_eq_true hz)).1; linarith)
  have hhi : medianK xs ≤ μ + δ := medianK_le_of_count_le xs (μ + δ) (lt_of_lt_of_le hcnt h1)
  have hlo : μ - δ ≤ medianK xs := le_medianK_of_count_ge xs (μ - δ) (by omega) hne
  rw [abs_le]; constructor <;> linarith

/-- **Exponential Chernoff rejection of device timestamp outliers across `2 * m + 1` blocks:**
under `dynMeasure`, the probability that at least `m + 1` of the `2 * m + 1` consecutive blocks
`b0, ..., b0 + 2m` suffer a `devOutU` outlier (with per-block probability `≤ pOut`) decays
exponentially in `m + 1`. -/
theorem devOutlier_median_fail_prob_le (x : Option (Fin R)) (b0 m : ℕ)
    {pOut t : ℝ} (hp0 : 0 ≤ pOut) (ht : 0 < t) :
    dynMeasure (H := H) (R := R)
      {ω | ((m + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (2 * m + 1),
        ({ω' : DynSpace H R | ω' (DynCoord.devOutU x (b0 + i)) < pOut}).indicator
          (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal (Real.exp
          (((2 * m + 1 : ℕ) : ℝ) * Real.log (1 + pOut * (Real.exp t - 1))
            - t * ((m + 1 : ℕ) : ℝ))) := by
  let A : ℕ → Set (DynSpace H R) := fun i => {ω | ω (DynCoord.devOutU x (b0 + i)) < pOut}
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_lt (measurable_pi_apply (DynCoord.devOutU x (b0 + i))) measurable_const
  have hinj : Function.Injective (fun i : ℕ => (DynCoord.devOutU (H := H) x (b0 + i))) := by
    intro a b hab
    injection hab with _ hadd
    omega
  have hind_raw : iIndepFun (fun (i : ℕ) (ω : DynSpace H R) => ω (.devOutU x (b0 + i)))
      dynMeasure :=
    (iIndepFun_dynCoords_fp (H := H) (R := R)).precomp hinj
  have hind : iIndepFun (fun i ω => (A i).indicator (fun _ => (1 : ℝ)) ω) dynMeasure := by
    have hcomp := hind_raw.comp
      (fun _ (u : ℝ) => ({v : ℝ | v < pOut}).indicator (fun _ => (1 : ℝ)) u)
      (fun _ => measurable_const.indicator (measurableSet_lt measurable_id measurable_const))
    have heq : (fun i => (fun u : ℝ => ({v : ℝ | v < pOut}).indicator (fun _ => (1 : ℝ)) u)
          ∘ fun ω : DynSpace H R => ω (DynCoord.devOutU x (b0 + i)))
        = (fun i ω => (A i).indicator (fun _ => (1 : ℝ)) ω) := by
      funext i ω; simp only [Function.comp_apply]
      by_cases h : ω (DynCoord.devOutU x (b0 + i)) < pOut <;> simp [A, h]
    rwa [heq] at hcomp
  have hprob : ∀ i ∈ Finset.range (2 * m + 1), dynMeasure (A i) ≤ ENNReal.ofReal pOut := by
    intro i _
    have hL := hasLaw_dynCoord_fp (H := H) (R := R) (DynCoord.devOutU x (b0 + i))
    have hset : A i = (fun ω : DynSpace H R => ω (DynCoord.devOutU x (b0 + i))) ⁻¹' Set.Iio pOut := rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable hL.aemeasurable measurableSet_Iio, hL.map_eq]
    change unitUniform (Set.Iio pOut) ≤ ENNReal.ofReal pOut
    unfold unitUniform
    rw [ProbabilityTheory.cond_apply measurableSet_Ioo, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul]
    have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio pOut ⊆ Set.Icc (0 : ℝ) pOut := fun u hu =>
      ⟨hu.1.1.le, le_of_lt hu.2⟩
    calc volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio pOut)
        ≤ volume (Set.Icc (0 : ℝ) pOut) := measure_mono hsub
      _ = ENNReal.ofReal pOut := by rw [Real.volume_Icc, sub_zero]
  simpa only [Finset.card_range] using
    finset_bernoulli_chernoff_le (Finset.range (2 * m + 1)) A hAm hind hp0 ht hprob

end MedianConcentration

/-! ## Section 2: Deterministic Zero-Drop Control Plane (`ping` / `pong`) -/

section ZeroDropControl

variable [DecidableEq H]

private theorem pairwise_spacing_length_le {δ W : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : W ≤ (m : ℝ) * δ) (l : List ℝ)
    (hpw : l.Pairwise fun a b => a + δ ≤ b)
    (hwin : ∀ x ∈ l, 0 < x ∧ x < W) :
    l.length ≤ m := by
  cases l with
  | nil => exact Nat.zero_le m
  | cons a tl =>
      have hlast : ∀ (init : ℝ) (xs : List ℝ),
          (init :: xs).Pairwise (fun u v => u + δ ≤ v) →
          (∀ x ∈ init :: xs, 0 < x ∧ x < W) →
          init + (xs.length : ℝ) * δ < W := by
        intro init xs
        induction xs generalizing init with
        | nil =>
            intro _ hw
            have := (hw init (List.mem_cons_self ..)).2
            simpa using this
        | cons b rest ih =>
            intro hp hw
            rw [List.pairwise_cons] at hp
            have hab : init + δ ≤ b := hp.1 b (List.mem_cons_self ..)
            have hrec := ih b hp.2 (fun x hx => hw x (List.mem_cons_of_mem init hx))
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
      have h1 := hlast a tl hpw hwin
      have ha0 : 0 < a := (hwin a (List.mem_cons_self ..)).1
      have hlt : (tl.length : ℝ) * δ < (m : ℝ) * δ := by linarith
      have hnat : (tl.length : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right hlt hδ.le
      have hlt_n : tl.length < m := by exact_mod_cast hnat
      simp only [List.length_cons]
      omega

/-- Any list of timestamps strictly inside `(now - physRateBoundK, now)` with pairwise spacing
`≥ physRateBoundK / (mCap - 2)` (for `2 < mCap`) has `length + 1 ≤ mCap`. -/
theorem recent_ctrl_length_succ_le {mCap : ℕ} (hm : 2 < mCap) (now : ℝ)
    (xs : List (ℝ × ℕ))
    (hpw : xs.Pairwise fun a b =>
      a.1 + (physRateBoundK : ℝ) / ((mCap - 2 : ℕ) : ℝ) ≤ b.1)
    (hlt : ∀ x ∈ xs, x.1 < now) :
    (xs.filter fun y => AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1 ≤ mCap := by
  set δ : ℝ := (physRateBoundK : ℝ) / ((mCap - 2 : ℕ) : ℝ)
  have hm2 : (0 : ℝ) < ((mCap - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < mCap - 2 by omega)
  have hpr : (0 : ℝ) < (physRateBoundK : ℝ) := by rw [physRateBoundK_real]; norm_num
  have hδ : 0 < δ := div_pos hpr hm2
  set fl := xs.filter fun y => AlgScalar.lt (sSub now physRateBoundK) y.1
  have hpw_f : fl.Pairwise fun a b => a.1 + δ ≤ b.1 := hpw.filter _
  let shifted : List ℝ := fl.map fun y => y.1 - (now - (physRateBoundK : ℝ))
  have hpw_s : shifted.Pairwise fun a b => a + δ ≤ b := by
    rw [List.pairwise_map]
    exact hpw_f.imp fun {a b} hab => by linarith
  have hwin : ∀ z ∈ shifted, 0 < z ∧ z < (physRateBoundK : ℝ) := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [List.mem_filter] at hy
    have hgt : now - (physRateBoundK : ℝ) < y.1 := of_decide_eq_true hy.2
    have hlt' : y.1 < now := hlt y hy.1
    constructor <;> linarith
  have hmul : (physRateBoundK : ℝ) ≤ ((mCap - 2 : ℕ) : ℝ) * δ := by
    unfold δ
    rw [mul_div_cancel₀ _ hm2.ne']
  have hle : shifted.length ≤ mCap - 2 := pairwise_spacing_length_le hδ hmul shifted hpw_s hwin
  have hlen : shifted.length = fl.length := List.length_map _
  omega

private def gateStep (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :
    List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)) :=
  let (dst, msg, sym?) := c
  let ln := laneOfMsg msg sym?
  let (mCap, fCap) := laneBudget p ln
  let fCost := if sym?.isSome then capBlock else 0
  let recent := (assocGet acc.1 (ln, dst) []).filter fun x =>
    AlgScalar.lt (sSub now physRateBoundK) x.1
  let usedF := recent.foldl (fun s x => s + x.2) 0
  if recent.length + 1 ≤ mCap && usedF + fCost ≤ fCap then
    (assocSet acc.1 (ln, dst) (recent ++ [(now, fCost)]), c :: acc.2)
  else acc

private theorem gateStep_foldl_log_eq_of_none (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (ln : AlgLane) (dst : H) (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (hxs : ∀ x ∈ xs, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (ln, dst)) :
    assocGet (xs.foldl (gateStep p capBlock now) acc).1 (ln, dst) [] = assocGet acc.1 (ln, dst) [] := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [List.foldl_cons]
      rw [ih _ (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      have hne := hxs x (List.mem_cons_self ..)
      dsimp only [gateStep]
      split_ifs <;> first | exact assocGet_assocSet_ne _ hne _ _ | rfl

private theorem gateStep_foldl_mem_snd (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (c : H × AlgMsg H R ℝ × Option (ℕ × ℕ)) (xs : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (acc : List ((AlgLane × H) × List (ℝ × ℕ)) × List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    (h : c ∈ acc.2) :
    c ∈ (xs.foldl (gateStep p capBlock now) acc).2 := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih =>
      dsimp only [List.foldl_cons]
      refine ih _ ?_
      dsimp only [gateStep]
      split_ifs <;> first | exact List.mem_cons_of_mem x h | exact h

/-- Single-step admission lemma for `gateOutbound`: if `cands = pre ++ (dst, msg, none) :: post`
where no earlier candidate in `pre` targets `(laneOfMsg msg none, dst)`, all prior log entries
for `(laneOfMsg msg none, dst)` carry frame cost `0`, and `recent.length + 1 ≤ mCap`, then
`(dst, msg, none)` is deterministically admitted in `(gateOutbound ...).2`. -/
theorem gateOutbound_admits_split (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (pre post : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ)))
    {dst : H} {msg : AlgMsg H R ℝ}
    (hpre : ∀ x ∈ pre, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (laneOfMsg msg none, dst))
    (hzero : ∀ y ∈ assocGet log (laneOfMsg msg none, dst) [], y.2 = 0)
    (hcap : ((assocGet log (laneOfMsg msg none, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
      ≤ (laneBudget p (laneOfMsg msg none)).1) :
    (dst, msg, none) ∈ (gateOutbound p capBlock now log (pre ++ (dst, msg, none) :: post)).2 := by
  set ln := laneOfMsg msg none
  change (dst, msg, none) ∈ ((pre ++ (dst, msg, none) :: post).foldl
    (gateStep p capBlock now) (log, [])).2.reverse
  rw [List.mem_reverse, List.foldl_append, List.foldl_cons]
  set acc1 := pre.foldl (gateStep p capBlock now) (log, [])
  have hlog1 : assocGet acc1.1 (ln, dst) [] = assocGet log (ln, dst) [] :=
    gateStep_foldl_log_eq_of_none p capBlock now ln dst pre (log, []) hpre
  refine gateStep_foldl_mem_snd p capBlock now (dst, msg, none) post _ ?_
  dsimp only [gateStep]
  have hf0 : ((assocGet acc1.1 (ln, dst) []).filter fun y =>
      AlgScalar.lt (sSub now physRateBoundK) y.1).foldl (fun s y => s + y.2) 0 = 0 := by
    have hfl : ∀ (zs : List (ℝ × ℕ)), (∀ y ∈ zs, y.2 = 0) →
        zs.foldl (fun s y => s + y.2) 0 = 0 := by
      intro zs hzs
      induction zs with
      | nil => rfl
      | cons z zs ihz =>
          simp only [List.foldl_cons, hzs z (List.mem_cons_self ..), add_zero]
          exact ihz fun y hy => hzs y (List.mem_cons_of_mem z hy)
    exact hfl _ fun y hy => hzero y (hlog1 ▸ List.mem_of_mem_filter hy)
  have hcond : (decide (((assocGet acc1.1 (ln, dst) []).filter fun (y : ℝ × ℕ) =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1 ≤ (laneBudget p ln).1)
      && decide (((assocGet acc1.1 (ln, dst) []).filter fun (y : ℝ × ℕ) =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).foldl (fun s (y : ℝ × ℕ) => s + y.2) 0 + 0
        ≤ (laneBudget p ln).2)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hf0, add_zero, hlog1]
    exact ⟨hcap, Nat.zero_le _⟩
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [show laneOfMsg msg none = ln from rfl]
  simp only [hcond, ↓reduceIte]
  exact List.mem_cons_self ..

/-- If no candidate in `cands` targets `(ln, dst)`, `gateOutbound` leaves `assocGet log (ln, dst)`
completely untouched. -/
theorem gateOutbound_log_eq_of_none (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) (ln : AlgLane) (dst : H)
    (hnone : ∀ x ∈ cands, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (ln, dst)) :
    assocGet (gateOutbound p capBlock now log cands).1 (ln, dst) []
      = assocGet log (ln, dst) [] :=
  gateStep_foldl_log_eq_of_none p capBlock now ln dst cands (log, []) hnone

/-- If `cands` has at most one candidate targeting `(ln, dst)` and every such candidate has
`sym? = none`, then `gateOutbound` either leaves `assocGet log (ln, dst)` unchanged or updates it
to `recent ++ [(now, 0)]`. -/
theorem gateOutbound_ctrl_log_cases (p : DerivedParams ℝ) (capBlock : ℕ) (now : ℝ)
    (log : List ((AlgLane × H) × List (ℝ × ℕ)))
    (cands : List (H × AlgMsg H R ℝ × Option (ℕ × ℕ))) (ln : AlgLane) (dst : H)
    (hcnt : (cands.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length ≤ 1)
    (hnone : ∀ x ∈ cands, (laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst) → x.2.2 = none) :
    let old := assocGet log (ln, dst) []
    let recent := old.filter fun y => AlgScalar.lt (sSub now physRateBoundK) y.1
    assocGet (gateOutbound p capBlock now log cands).1 (ln, dst) [] = old
      ∨ assocGet (gateOutbound p capBlock now log cands).1 (ln, dst) []
          = recent ++ [(now, 0)] := by
  intro old recent
  by_cases hem : (cands.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))) = []
  · left
    refine gateOutbound_log_eq_of_none p capBlock now log cands ln dst fun x hx heq => ?_
    have hm : x ∈ cands.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst)) :=
      List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
    rw [hem] at hm; cases hm
  · obtain ⟨c, hc_mem⟩ := List.exists_mem_of_ne_nil _ hem
    rw [List.mem_filter] at hc_mem
    have hc_eq : (laneOfMsg c.2.1 c.2.2, c.1) = (ln, dst) := of_decide_eq_true hc_mem.2
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hc_mem.1
    have hfl_len : (pre.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length
        + (post.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length = 0 := by
      simp only [List.filter_append, List.filter_cons, decide_eq_true hc_eq, ↓reduceIte,
        List.length_append, List.length_cons] at hcnt
      omega
    have hpre : ∀ x ∈ pre, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (ln, dst) := fun x hx heq => by
      have hm : x ∈ pre.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
      have hpos := List.length_pos_of_mem hm
      omega
    have hpost : ∀ x ∈ post, (laneOfMsg x.2.1 x.2.2, x.1) ≠ (ln, dst) := fun x hx heq => by
      have hm : x ∈ post.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst)) :=
        List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
      have hpos := List.length_pos_of_mem hm
      omega
    have hc_sym : c.2.2 = none := hnone c (by simp) hc_eq
    change assocGet ((pre ++ c :: post).foldl (gateStep p capBlock now) (log, [])).1 (ln, dst) [] = old ∨
      assocGet ((pre ++ c :: post).foldl (gateStep p capBlock now) (log, [])).1 (ln, dst) []
        = recent ++ [(now, 0)]
    rw [List.foldl_append, List.foldl_cons,
      gateStep_foldl_log_eq_of_none p capBlock now ln dst post _ hpost]
    have hlog1 : assocGet (pre.foldl (gateStep p capBlock now) (log, [])).1 (ln, dst) [] = old :=
      gateStep_foldl_log_eq_of_none p capBlock now ln dst pre (log, []) hpre
    dsimp only [gateStep]
    have hln_eq : laneOfMsg c.2.1 none = ln := hc_sym ▸ congrArg Prod.fst hc_eq
    have hdst_eq : c.1 = dst := congrArg Prod.snd hc_eq
    rw [hc_sym]
    dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hln_eq, hdst_eq, hlog1]
    set cond :=
      (decide ((old.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1).length + 1
          ≤ (laneBudget p ln).1)
        && decide ((old.filter fun x => AlgScalar.lt (sSub now physRateBoundK) x.1).foldl
          (fun s x => s + x.2) 0 + 0 ≤ (laneBudget p ln).2))
    by_cases hcond : cond = true
    · right
      change assocGet (if cond = true
          then (assocSet (pre.foldl (gateStep p capBlock now) (log, [])).1 (ln, dst)
              (recent ++ [(now, 0)]), c :: (pre.foldl (gateStep p capBlock now) (log, [])).2)
          else pre.foldl (gateStep p capBlock now) (log, [])).1 (ln, dst) [] = recent ++ [(now, 0)]
      simp only [hcond, ↓reduceIte]
      exact assocGet_assocSet_self (α := AlgLane × H) _ _ _ _
    · left
      change assocGet (if cond = true
          then (assocSet (pre.foldl (gateStep p capBlock now) (log, [])).1 (ln, dst)
              (recent ++ [(now, 0)]), c :: (pre.foldl (gateStep p capBlock now) (log, [])).2)
          else pre.foldl (gateStep p capBlock now) (log, [])).1 (ln, dst) [] = old
      simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
      exact hlog1

private theorem eraseDups_nodup (xs : List H) : xs.eraseDups.Nodup := by
  have hloop : ∀ (us vs : List H), vs.Nodup → (List.eraseDupsBy.loop (· == ·) us vs).Nodup := by
    intro us
    induction us with
    | nil => intro vs hvs; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hvs
    | cons a us ih =>
        intro vs hvs
        simp only [List.eraseDupsBy.loop]
        cases hmem : vs.any (fun x2 => a == x2) with
        | true => exact ih vs hvs
        | false =>
            refine ih (a :: vs) (List.nodup_cons.mpr ⟨?_, hvs⟩)
            intro ha
            have ht : (vs.any fun x2 => a == x2) = true :=
              List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
            rw [ht] at hmem; cases hmem
  exact hloop xs [] List.nodup_nil

private theorem peers_nodup (cfg : AlgConfig H R ℝ) (h : H) : (cfg.peers h).Nodup := by
  unfold AlgConfig.peers AlgConfig.hosts
  exact List.Nodup.filter _ (eraseDups_nodup _)

private theorem stepHanded_audio_mem (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (frames : List (ℕ × ℝ)) (rep : ℝ)
    {a : H × AlgMsg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (stepHanded cfg p h st now frames rep).audio) :
    ∃ seq first capR tgt info, a.2.1 = AlgMsg.audio seq first capR tgt true info := by
  unfold stepHanded at ha; dsimp only at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨dst, _, ha⟩ := ha
  by_cases hl : frames.isEmpty = true
  · simp only [hl, ↓reduceIte] at ha; cases ha
  · simp only [Bool.eq_false_iff.mpr hl, Bool.false_eq_true, ↓reduceIte] at ha
    rcases List.mem_cons.mp ha with rfl | hpar
    · exact ⟨_, _, _, _, _, rfl⟩
    · cases hslot : pacedParitySlot p.fecK (min p.fecParities (assocGet st.fecPar dst 0))
          st.capCount with
      | none => simp [hslot] at hpar
      | some j =>
          simp only [hslot] at hpar
          by_cases hok : ((List.range p.fecK).all fun m =>
              st.cache.any fun e => e.1 == (st.capCount / p.fecK - 1) * p.fecK + m) = true
          · simp only [hok, ↓reduceIte, List.mem_singleton] at hpar
            subst hpar; exact ⟨_, _, _, _, _, rfl⟩
          · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at hpar
            cases hpar

private theorem stepHost_nonTimer_no_ping_pong (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (h : H) (st : AlgState H R ℝ) (e : AlgEvent H R ℝ)
    (hnt : (match e.obs with | .timer => true | _ => false) = false)
    {ln : AlgLane} (hln : ln = .ping ∨ ln = .pong) (dst : H) :
    assocGet (stepHost cfg p h st e).1.log (ln, dst) [] = assocGet st.log (ln, dst) [] := by
  rcases e with ⟨now, obs⟩
  cases obs with
  | timer => simp at hnt
  | handed frames rep =>
      unfold stepHost; dsimp only
      refine gateOutbound_log_eq_of_none p cfg.capBlock now _ _ ln dst fun x hx heq => ?_
      rw [List.mem_append] at hx
      rcases hx with ha | hc
      · rw [List.mem_map] at ha
        obtain ⟨a, ha_mem, rfl⟩ := ha
        by_cases hs : h = cfg.sender
        · simp only [hs, ↓reduceIte] at ha_mem
          obtain ⟨seq, first, capR, tgt, info, hmsg⟩ :=
            stepHanded_audio_mem cfg p cfg.sender st now frames rep ha_mem
          have hln' : laneOfMsg a.2.1 (some a.2.2) = .audioFresh := by rw [hmsg]; rfl
          have h1 : laneOfMsg a.2.1 (some a.2.2) = ln := congrArg Prod.fst heq
          rcases hln with rfl | rfl <;> rw [hln'] at h1 <;> cases h1
        · simp [hs] at ha_mem
      · simp [stepHanded] at hc
  | asked r outs rep =>
      unfold stepHost; dsimp only [stepAsked]
      refine gateOutbound_log_eq_of_none p cfg.capBlock now _ _ ln dst fun x hx => by simp at hx
  | received origin contents brought stamp =>
      unfold stepHost; dsimp only
      have hlog_st : (stepReceived cfg p h st now origin contents brought stamp).state.log
          = st.log := by
        cases contents with
        | ping _ => simp only [stepReceived]; split_ifs <;> rfl
        | pong _ _ _ =>
            simp only [stepReceived]
            by_cases hs : h = cfg.sender
            · simp only [hs, ↓reduceIte]
              cases (updatePeerSync p.knobs p.syncSlopeCap now _ _ _ stamp
                (assocGet st.peerSync origin PeerSyncState.empty)).2 <;> rfl
            · simp only [hs, ↓reduceIte]; split_ifs <;> rfl
        | sync _ => simp only [stepReceived, applySync]; split_ifs <;> rfl
        | audio _ _ _ _ _ _ =>
            simp only [stepReceived, receiveAudio, applySync]; split_ifs <;> rfl
        | feedback _ _ _ =>
            simp only [stepReceived, receiveFeedback]; split_ifs <;> rfl
      rw [← hlog_st]
      refine gateOutbound_log_eq_of_none p cfg.capBlock now _ _ ln dst fun x hx heq => ?_
      rw [List.mem_append] at hx
      rcases hx with ha | hc
      · rw [List.mem_map] at ha
        obtain ⟨a, ha_mem, rfl⟩ := ha
        by_cases hs : h = cfg.sender
        · subst hs
          simp only [↓reduceIte] at ha_mem
          cases contents with
          | ping _ => simp only [stepReceived] at ha_mem; cases ha_mem
          | pong _ _ _ =>
              unfold stepReceived at ha_mem; dsimp only at ha_mem
              simp only [↓reduceIte] at ha_mem
              cases hupd : (updatePeerSync p.knobs p.syncSlopeCap now _ _ _ stamp
                (assocGet st.peerSync origin PeerSyncState.empty)).2 <;>
                rw [hupd] at ha_mem <;> cases ha_mem
          | sync _ => simp only [stepReceived] at ha_mem; cases ha_mem
          | audio _ _ _ _ _ _ =>
              unfold stepReceived at ha_mem; dsimp only at ha_mem
              simp only [decide_true, Bool.true_or, ↓reduceIte] at ha_mem
              cases ha_mem
          | feedback fbEp miss stats =>
              simp only [stepReceived, ↓reduceIte] at ha_mem
              obtain ⟨_, e, _, inf, hmsg⟩ :=
                receiveFeedback_snd_mem cfg p origin
                  { st with held := addHeldFrames cfg.capBlock p.cacheCap st.held brought }
                  now fbEp miss stats ha_mem
              have hln' : laneOfMsg a.2.1 (some a.2.2) = .audioRetx := by rw [hmsg]; rfl
              have h1 : laneOfMsg a.2.1 (some a.2.2) = ln := congrArg Prod.fst heq
              rcases hln with rfl | rfl <;> rw [hln'] at h1 <;> cases h1
        · simp [hs] at ha_mem
      · rw [List.mem_map] at hc
        obtain ⟨c, hc_mem, rfl⟩ := hc
        have hln_eq : laneOfMsg c.2 none = ln := congrArg Prod.fst heq
        cases contents with
        | ping _ => simp only [stepReceived] at hc_mem; cases hc_mem
        | pong _ _ _ =>
            unfold stepReceived at hc_mem; dsimp only at hc_mem
            by_cases hs : h = cfg.sender
            · subst hs; simp only [↓reduceIte] at hc_mem
              cases hupd : (updatePeerSync p.knobs p.syncSlopeCap now _ _ _ stamp
                (assocGet st.peerSync origin PeerSyncState.empty)).2 with
              | none => rw [hupd] at hc_mem; cases hc_mem
              | some e =>
                  rw [hupd] at hc_mem; dsimp only at hc_mem
                  by_cases hwk : (!(lookupEdge st.edges origin).isSome) = true
                  · simp only [hwk, ↓reduceIte, List.mem_map] at hc_mem
                    obtain ⟨d, _, hcd⟩ := hc_mem
                    have h2 : c.2 = AlgMsg.sync _ := (congrArg Prod.snd hcd).symm
                    rw [h2] at hln_eq; rcases hln with rfl | rfl <;> cases hln_eq
                  · simp only [hwk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc_mem
                    have h2 : c.2 = AlgMsg.sync _ := congrArg Prod.snd hc_mem
                    rw [h2] at hln_eq; rcases hln with rfl | rfl <;> cases hln_eq
            · simp only [hs, ↓reduceIte] at hc_mem
              cases hc_mem
        | sync _ => simp only [stepReceived] at hc_mem; cases hc_mem
        | audio seq first capR tgt fr info =>
            unfold stepReceived at hc_mem; dsimp only at hc_mem
            by_cases hb : (decide (h = cfg.sender) || decide (origin ≠ cfg.sender)) = true
            · simp only [hb, ↓reduceIte] at hc_mem; cases hc_mem
            · have hbf : (decide (h = cfg.sender) || decide (origin ≠ cfg.sender)) = false :=
                Bool.eq_false_iff.mpr hb
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hc_mem
              have hfb : ∀ {stA : AlgState H R ℝ} {m : H × AlgMsg H R ℝ},
                  m ∈ (receiveAudio cfg p h stA now seq first capR tgt brought).2 →
                  ∃ ep ms stats, m.2 = AlgMsg.feedback ep ms stats := by
                intro stA m hm
                unfold receiveAudio at hm; dsimp only at hm
                split_ifs at hm <;> first
                  | (rw [List.mem_singleton] at hm; exact ⟨_, _, _, congrArg Prod.snd hm⟩)
                  | cases hm
              obtain ⟨_, _, _, h2⟩ := hfb hc_mem
              rw [h2] at hln_eq; rcases hln with rfl | rfl <;> cases hln_eq
        | feedback _ _ _ =>
            unfold stepReceived at hc_mem; dsimp only at hc_mem
            by_cases hs : h = cfg.sender <;> simp only [hs, ↓reduceIte] at hc_mem <;> cases hc_mem

private theorem nodup_length_filter_eq_le {α : Type*} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) (a : α) :
    (xs.filter fun x => decide (x = a)).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      by_cases hxa : x = a
      · subst hxa
        simp only [decide_true, ↓reduceIte, List.length_cons]
        have hnil : (xs.filter fun y => decide (y = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq]
          intro heq
          exact hnd.1 (heq ▸ hy)
        rw [hnil]; simp
      · simp only [decide_eq_false hxa, Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2

private theorem stepTimer_ctrl_count_le_one (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) {ln : AlgLane} (hln : ln = .ping ∨ ln = .pong) (dst : H) :
    let o := stepTimer cfg p h st now
    let cands := (if h = cfg.sender then o.audio else []).map (fun a => (a.1, a.2.1, some a.2.2))
      ++ o.ctrl.map fun c => (c.1, c.2, none)
    (cands.filter fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length ≤ 1
      ∧ ∀ x ∈ cands, (laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst) → x.2.2 = none := by
  intro o cands
  have ho_audio : o.audio = [] := by unfold o stepTimer; dsimp only; split_ifs <;> rfl
  have hcands_eq : cands = o.ctrl.map fun c => (c.1, c.2, none) := by
    dsimp only [cands]; rw [ho_audio]; split_ifs <;> simp
  rw [hcands_eq]
  refine ⟨?_, fun x hx _ => ?_⟩
  · have hnodup : (cfg.peers h).Nodup := peers_nodup cfg h
    have hfilter_map_le : ∀ (l : List H) (f : H → AlgMsg H R ℝ), l.Nodup →
        ((l.map fun d => (d, f d, (none : Option (ℕ × ℕ)))).filter
          fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length ≤ 1 := by
      intro l f hl
      have hsub : ((l.map fun d => (d, f d, (none : Option (ℕ × ℕ)))).filter
          fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length
          ≤ (l.filter fun d => decide (d = dst)).length := by
        clear hl
        induction l with
        | nil => simp
        | cons d ds ih =>
            simp only [List.map_cons, List.filter_cons]
            by_cases hd : d = dst
            · subst hd; simp only [decide_true, ↓reduceIte, List.length_cons]
              cases hdec : decide ((laneOfMsg (f d) none, d) = (ln, d))
              · simp only [Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte, List.length_cons]; omega
            · have hf : decide ((laneOfMsg (f d) none, d) = (ln, dst)) = false :=
                decide_eq_false fun heq => hd (congrArg Prod.snd heq)
              simp only [hf, decide_eq_false hd, Bool.false_eq_true, ↓reduceIte]
              exact ih
      exact hsub.trans (nodup_length_filter_eq_le hl dst)
    have hfilter_fmap_le : ∀ (l : List H) (f : H → Option (H × AlgMsg H R ℝ)), l.Nodup →
        (∀ d x, f d = some x → x.1 = d) →
        (((l.filterMap f).map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
          fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length ≤ 1 := by
      intro l f hl hf
      have hsub : (((l.filterMap f).map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
          fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length
          ≤ (l.filter fun d => decide (d = dst)).length := by
        clear hl
        induction l with
        | nil => simp
        | cons d ds ih =>
            simp only [List.filterMap_cons, List.filter_cons]
            cases hfd : f d with
            | none =>
                cases hdec : decide (d = dst)
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
                · simp only [↓reduceIte, List.length_cons]; omega
            | some x =>
                have hx1 := hf d x hfd
                simp only [List.map_cons, List.filter_cons]
                by_cases hd : d = dst
                · subst hd; simp only [decide_true, ↓reduceIte, List.length_cons]
                  cases hdec : decide ((laneOfMsg x.2 none, x.1) = (ln, d))
                  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  · simp only [↓reduceIte, List.length_cons]; omega
                · have hfl : decide ((laneOfMsg x.2 none, x.1) = (ln, dst)) = false :=
                    decide_eq_false fun heq => hd (hx1 ▸ congrArg Prod.snd heq)
                  simp only [hfl, decide_eq_false hd, Bool.false_eq_true, ↓reduceIte]
                  exact ih
      exact hsub.trans (nodup_length_filter_eq_le hl dst)
    have hzero_other : ∀ (xs : List (H × AlgMsg H R ℝ)),
        (∀ c ∈ xs, laneOfMsg c.2 none ≠ ln) →
        ((xs.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
          fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length = 0 := by
      intro xs hxs
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      simp only [decide_eq_true_eq]
      intro heq
      exact hxs c hc (congrArg Prod.fst heq)
    unfold o stepTimer; dsimp only
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte, List.map_append, List.filter_append, List.length_append]
      have hsync_zero : ∀ (f : H → AlgSyncInfo R ℝ),
          (((cfg.remotes.map fun d => (d, AlgMsg.sync (f d))).map
              fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (ln, dst))).length = 0 :=
        fun f => hzero_other _ fun c hc => by
          rw [List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc
          rcases hln with rfl | rfl <;> simp [laneOfMsg]
      rw [hsync_zero]
      rcases hln with rfl | rfl
      · have h3 := hzero_other ((cfg.peers cfg.sender).filterMap fun d =>
            (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now))
          (fun c hc => by
            rw [List.mem_filterMap] at hc; obtain ⟨d, _, hd⟩ := hc
            cases hp : assocGet st.pend d none <;> simp [hp] at hd
            subst hd; simp [laneOfMsg])
        have h1 := hfilter_map_le (cfg.peers cfg.sender) (fun _ => AlgMsg.ping now) (hs ▸ hnodup)
        simp only [List.map_map, Function.comp_def] at h1 ⊢
        omega
      · have h1 := hzero_other ((cfg.peers cfg.sender).map fun d => (d, AlgMsg.ping now))
          (fun c hc => by rw [List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; simp [laneOfMsg])
        have h3 := hfilter_fmap_le (cfg.peers cfg.sender)
          (fun d => (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now)) (hs ▸ hnodup)
          (fun d x hx => by cases hp : assocGet st.pend d none <;> simp [hp] at hx; subst hx; rfl)
        omega
    · simp only [hs, ↓reduceIte, List.map_append, List.filter_append, List.length_append]
      let fbList : List (H × AlgMsg H R ℝ) :=
        if !((cfg.speakersOn h).any fun r =>
            0 < (assocGet st.curRoundStats r (AlgSpeakerStats.empty p.knobs.latGrid)).total)
            && st.missing.isEmpty then []
        else [(cfg.sender, AlgMsg.feedback st.epochId st.missing
          ((cfg.speakersOn h).map fun r =>
            (r, assocGet st.curRoundStats r (AlgSpeakerStats.empty p.knobs.latGrid))))]
      have hfb_other : ∀ c ∈ fbList, laneOfMsg c.2 none ≠ ln := by
        intro c hc
        dsimp only [fbList] at hc
        split_ifs at hc
        · cases hc
        · simp only [List.mem_singleton] at hc; subst hc
          rcases hln with rfl | rfl <;> simp [laneOfMsg]
      have h2 := hzero_other fbList hfb_other
      rcases hln with rfl | rfl
      · have h3 := hzero_other ((cfg.peers h).filterMap fun d =>
            (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now))
          (fun c hc => by
            rw [List.mem_filterMap] at hc; obtain ⟨d, _, hd⟩ := hc
            cases hp : assocGet st.pend d none <;> simp [hp] at hd
            subst hd; simp [laneOfMsg])
        have h1 := hfilter_map_le (cfg.peers h) (fun _ => AlgMsg.ping now) hnodup
        simp only [List.map_map] at h1 ⊢
        change (((cfg.peers h).map fun d => (d, AlgMsg.ping now, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (AlgLane.ping, dst))).length
          + ((fbList.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (AlgLane.ping, dst))).length
          + ((((cfg.peers h).filterMap fun d =>
              (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now)).map
              fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (AlgLane.ping, dst))).length ≤ 1
        omega
      · have h1 := hzero_other ((cfg.peers h).map fun d => (d, AlgMsg.ping now))
          (fun c hc => by rw [List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; simp [laneOfMsg])
        have h3 := hfilter_fmap_le (cfg.peers h)
          (fun d => (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now)) hnodup
          (fun d x hx => by cases hp : assocGet st.pend d none <;> simp [hp] at hx; subst hx; rfl)
        change ((((cfg.peers h).map fun d => (d, AlgMsg.ping now)).map
            fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (AlgLane.pong, dst))).length
          + ((fbList.map fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (AlgLane.pong, dst))).length
          + ((((cfg.peers h).filterMap fun d =>
              (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now)).map
              fun c => (c.1, c.2, (none : Option (ℕ × ℕ)))).filter
            fun x => decide ((laneOfMsg x.2.1 x.2.2, x.1) = (AlgLane.pong, dst))).length ≤ 1
        omega
  · rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl

/-- **Control-plane log spacing invariant (`runTightHost_ctrl_log_inv`):**
over ANY host view whose timer events are pairwise spaced by at least `tp.tick`, the `.ping` and
`.pong` rate-limiter logs of `runTightHost` carry frame cost `0`, are pairwise spaced by at least
`tp.tick`, and contain only readings of timer events in `view`. -/
theorem runTightHost_ctrl_log_inv (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (view : List (Event H R (AlgMsg H R ℝ × CodedSend)))
    (hpw : (view.filter isTimerEvent).Pairwise fun a b => a.reading + tp.tick ≤ b.reading)
    {ln : AlgLane} (hln : ln = .ping ∨ ln = .pong) (dst : H) :
    let log := assocGet (runTightHost cfg tp h (view.map toAlgEvent)).log (ln, dst) []
    (∀ y ∈ log, y.2 = 0)
      ∧ log.Pairwise (fun a b => a.1 + tp.tick ≤ b.1)
      ∧ ∀ y ∈ log, ∃ ev ∈ view, isTimerEvent ev = true ∧ ev.reading = y.1 := by
  induction view using List.reverseRecOn with
  | nil =>
      refine ⟨fun _ h => by simp [runTightHost, runHostStep, AlgState.init, assocGet] at h,
        by simp [runTightHost, runHostStep, AlgState.init, assocGet],
        fun _ h => by simp [runTightHost, runHostStep, AlgState.init, assocGet] at h⟩
  | append_singleton xs ev ih =>
      have hpw_xs : (xs.filter isTimerEvent).Pairwise fun a b => a.reading + tp.tick ≤ b.reading := by
        rw [List.filter_append] at hpw
        exact (List.pairwise_append.mp hpw).1
      obtain ⟨h0_xs, hpw_log, hmem_xs⟩ := ih hpw_xs
      rw [List.map_append, List.map_singleton, runTightHost_concat]
      set st0 := runTightHost cfg tp h (xs.map toAlgEvent)
      cases hTev : isTimerEvent ev with
      | false =>
          have hnt : (match (toAlgEvent ev).obs with | .timer => true | _ => false) = false := by
            rcases ev with ⟨r, obs⟩; cases obs <;> simp [isTimerEvent, toAlgEvent, toAlgObs] at hTev ⊢
          have heq := stepHost_nonTimer_no_ping_pong cfg tp h st0 (toAlgEvent ev) hnt hln dst
          rw [heq]
          exact ⟨h0_xs, hpw_log, fun y hy => by
            obtain ⟨e', he', hT', hr'⟩ := hmem_xs y hy
            exact ⟨e', List.mem_append_left _ he', hT', hr'⟩⟩
      | true =>
          have hobs_t : (toAlgEvent ev).obs = .timer := by
            rcases ev with ⟨r, obs⟩; cases obs <;> simp [isTimerEvent, toAlgEvent, toAlgObs] at hTev ⊢
          have hall_lt : ∀ y ∈ assocGet st0.log (ln, dst) [], y.1 + tp.tick ≤ ev.reading := by
            intro y hy
            obtain ⟨e', he', hT', hr'⟩ := hmem_xs y hy
            rw [List.filter_append, List.filter_cons, hTev] at hpw
            have hrel := (List.pairwise_append.mp hpw).2.2 e' (List.mem_filter.mpr ⟨he', hT'⟩)
              ev (List.mem_cons_self ..)
            rwa [hr'] at hrel
          have hst_log : (stepTimer cfg tp h st0 ev.reading).state.log = st0.log := by
            unfold stepTimer; dsimp only; split_ifs <;> rfl
          obtain ⟨hcnt, hnone⟩ := stepTimer_ctrl_count_le_one cfg tp h st0 ev.reading hln dst
          have hcases : assocGet (stepHost cfg tp h st0 (toAlgEvent ev)).1.log (ln, dst) []
                = assocGet st0.log (ln, dst) []
              ∨ assocGet (stepHost cfg tp h st0 (toAlgEvent ev)).1.log (ln, dst) []
                = ((assocGet st0.log (ln, dst) []).filter fun y =>
                    AlgScalar.lt (sSub ev.reading physRateBoundK) y.1) ++ [(ev.reading, 0)] := by
            have hev_eq : toAlgEvent ev = ⟨ev.reading, .timer⟩ := by
              cases ev; dsimp only [toAlgEvent] at hobs_t ⊢; rw [hobs_t]
            rw [hev_eq]
            unfold stepHost; dsimp only; rw [hst_log]
            exact gateOutbound_ctrl_log_cases tp cfg.capBlock ev.reading st0.log _ ln dst
              hcnt hnone
          rcases hcases with hsame | hupd
          · rw [hsame]
            exact ⟨h0_xs, hpw_log, fun y hy => by
              obtain ⟨e', he', hT', hr'⟩ := hmem_xs y hy
              exact ⟨e', List.mem_append_left _ he', hT', hr'⟩⟩
          · rw [hupd]
            refine ⟨?_, ?_, ?_⟩
            · intro y hy
              rw [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy1 | rfl
              · exact h0_xs y (List.mem_of_mem_filter hy1)
              · rfl
            · rw [List.pairwise_append]
              refine ⟨hpw_log.filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
              rw [List.mem_singleton] at hb; subst hb
              exact hall_lt a (List.mem_of_mem_filter ha)
            · intro y hy
              rw [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy1 | rfl
              · obtain ⟨e', he', hT', hr'⟩ := hmem_xs y (List.mem_of_mem_filter hy1)
                exact ⟨e', List.mem_append_left _ he', hT', hr'⟩
              · exact ⟨ev, List.mem_append_right _ (List.mem_cons_self ..), hTev, rfl⟩

/-- **Deterministic zero-drop `.ping` transmission (`unifiedTightSolution_timer_ping_noDrop`):**
whenever `2 < tp.pingMsgs` and a `.timer` event fires on host `h` at step `n`, every peer
`dst ∈ cfg.peers h` receives a `.ping now` emission with ZERO rate-limiter drop. -/
theorem unifiedTightSolution_timer_ping_noDrop (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (w : World H R) (la : ℕ+) {h : H} {n : ℕ} {q : ℕ} {tm : Timer H}
    (hgt : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs)
    (htm : ((unifiedTightSolution dep lookahead c knobs).states w la n).timers[q]? = some tm)
    (hh : tm.host = h) {dst : H} (hdst : dst ∈ (AlgConfig.ofDeployment dep).peers h) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let now := (w.clock h).read tm.time
    let st := tightHostStateAt dep lookahead c knobs w la h n
    (dst, AlgMsg.ping now, none) ∈ (stepHost cfg tp h st ⟨now, .timer⟩).2.sends := by
  intro cfg tp now st
  let σ := unifiedTightSolution dep lookahead c knobs
  have htick_pos : 0 < tp.tick := tightParams_tick_pos dep lookahead c hk.syncUpdatePeriod_pos
  have htick_eq := tightParams_tick_eq_of_gt_two dep lookahead c knobs hgt
  have hinv := tTimerInv_run dep lookahead c hk.syncUpdatePeriod_pos w la h n
  have hlog_inv := runTightHost_ctrl_log_inv cfg tp h ((σ.states w la n).views h)
    hinv.2.1 (Or.inl rfl) dst
  obtain ⟨h0, hpw, hmem⟩ := hlog_inv
  have hlt : ∀ y ∈ assocGet st.log (AlgLane.ping, dst) [], y.1 < now := by
    intro y hy
    obtain ⟨ev, hev, hTev, hry⟩ := hmem y hy
    have hgap := (hinv.1 tm (List.mem_of_getElem? htm) hh).2 ev hev hTev
    linarith
  have hpw' : (assocGet st.log (AlgLane.ping, dst) []).Pairwise fun a b =>
      a.1 + (physRateBoundK : ℝ) / ((tp.pingMsgs - 2 : ℕ) : ℝ) ≤ b.1 := by
    rwa [← htick_eq]
  have hcap : ((assocGet st.log (AlgLane.ping, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
      ≤ (laneBudget tp .ping).1 :=
    recent_ctrl_length_succ_le hgt now _ hpw' hlt
  have hnd : (cfg.peers h).Nodup := peers_nodup cfg h
  obtain ⟨preH, postH, hsplitH⟩ := List.append_of_mem hdst
  have hdst_not_pre : dst ∉ preH := by
    rw [hsplitH, List.nodup_append] at hnd
    intro hm; exact hnd.2.2 dst hm dst (List.mem_cons_self ..) rfl
  have hst_log : (stepTimer cfg tp h st now).state.log = st.log := by
    unfold stepTimer; dsimp only; split_ifs <;> rfl
  have ho_audio : (stepTimer cfg tp h st now).audio = [] := by
    unfold stepTimer; dsimp only; split_ifs <;> rfl
  unfold stepHost; dsimp only; rw [hst_log, ho_audio]
  have hnil_a : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
      (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
  rw [hnil_a, List.nil_append]
  have hctrl_split : ∃ tail, (stepTimer cfg tp h st now).ctrl
      = ((cfg.peers h).map fun d => (d, AlgMsg.ping now)) ++ tail := by
    unfold stepTimer; dsimp only
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]; exact ⟨_, List.append_assoc _ _ _⟩
    · simp only [hs, ↓reduceIte]; exact ⟨_, List.append_assoc _ _ _⟩
  obtain ⟨tail, htail⟩ := hctrl_split
  rw [htail, hsplitH]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  have hcap' : ((assocGet st.log (laneOfMsg (AlgMsg.ping (H := H) (R := R) now) none, dst)
        []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
      ≤ (laneBudget tp (laneOfMsg (AlgMsg.ping (H := H) (R := R) now) none)).1 := hcap
  refine gateOutbound_admits_split tp cfg.capBlock now st.log
    ((preH.map fun d => (d, AlgMsg.ping now)).map fun c => (c.1, c.2, none))
    ((postH.map fun d => (d, AlgMsg.ping now)).map (fun c => (c.1, c.2, none))
      ++ tail.map fun c => (c.1, c.2, none))
    (fun x hx heq => ?_) h0 hcap'
  simp only [List.map_map, List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  have hd_eq : d = dst := congrArg Prod.snd heq
  exact hdst_not_pre (hd_eq ▸ hd)

/-- **Deterministic zero-drop `.pong` transmission (`unifiedTightSolution_timer_pong_noDrop`):**
whenever `2 < tp.pingMsgs` and a `.timer` event fires on host `h` at step `n`, every pending ping
`(t1, t2)` from `dst ∈ cfg.peers h` emits `(dst, AlgMsg.pong t1 t2 now, none)` with ZERO drop. -/
theorem unifiedTightSolution_timer_pong_noDrop (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (w : World H R) (la : ℕ+) {h : H} {n : ℕ} {q : ℕ} {tm : Timer H}
    (hgt : 2 < (tightParamsOfDeployment dep lookahead c knobs).pingMsgs)
    (htm : ((unifiedTightSolution dep lookahead c knobs).states w la n).timers[q]? = some tm)
    (hh : tm.host = h) {dst : H} (hdst : dst ∈ (AlgConfig.ofDeployment dep).peers h)
    {t1 t2 : ℝ}
    (hpend : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend dst none
      = some (t1, t2)) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let now := (w.clock h).read tm.time
    let st := tightHostStateAt dep lookahead c knobs w la h n
    (dst, AlgMsg.pong t1 t2 now, none) ∈ (stepHost cfg tp h st ⟨now, .timer⟩).2.sends := by
  intro cfg tp now st
  let σ := unifiedTightSolution dep lookahead c knobs
  have htick_pos : 0 < tp.tick := tightParams_tick_pos dep lookahead c hk.syncUpdatePeriod_pos
  have htick_eq := tightParams_tick_eq_of_gt_two dep lookahead c knobs hgt
  have hpong_eq : tp.pongMsgs = tp.pingMsgs := rfl
  have hinv := tTimerInv_run dep lookahead c hk.syncUpdatePeriod_pos w la h n
  have hlog_inv := runTightHost_ctrl_log_inv cfg tp h ((σ.states w la n).views h)
    hinv.2.1 (Or.inr rfl) dst
  obtain ⟨h0, hpw, hmem⟩ := hlog_inv
  have hlt : ∀ y ∈ assocGet st.log (AlgLane.pong, dst) [], y.1 < now := by
    intro y hy
    obtain ⟨ev, hev, hTev, hry⟩ := hmem y hy
    have hgap := (hinv.1 tm (List.mem_of_getElem? htm) hh).2 ev hev hTev
    linarith
  have hpw' : (assocGet st.log (AlgLane.pong, dst) []).Pairwise fun a b =>
      a.1 + (physRateBoundK : ℝ) / ((tp.pongMsgs - 2 : ℕ) : ℝ) ≤ b.1 := by
    rw [hpong_eq, ← htick_eq]; exact hpw
  have hgt_pong : 2 < tp.pongMsgs := hpong_eq.symm ▸ hgt
  have hcap : ((assocGet st.log (AlgLane.pong, dst) []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
      ≤ (laneBudget tp .pong).1 :=
    recent_ctrl_length_succ_le hgt_pong now _ hpw' hlt
  have hnd : (cfg.peers h).Nodup := peers_nodup cfg h
  obtain ⟨preH, postH, hsplitH⟩ := List.append_of_mem hdst
  have hdst_not_pre : dst ∉ preH := by
    rw [hsplitH, List.nodup_append] at hnd
    intro hm; exact hnd.2.2 dst hm dst (List.mem_cons_self ..) rfl
  have hst_log : (stepTimer cfg tp h st now).state.log = st.log := by
    unfold stepTimer; dsimp only; split_ifs <;> rfl
  have ho_audio : (stepTimer cfg tp h st now).audio = [] := by
    unfold stepTimer; dsimp only; split_ifs <;> rfl
  unfold stepHost; dsimp only; rw [hst_log, ho_audio]
  have hnil_a : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
      (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
  rw [hnil_a, List.nil_append]
  let fPong : H → Option (H × AlgMsg H R ℝ) := fun d =>
    (assocGet st.pend d none).map fun x => (d, AlgMsg.pong x.1 x.2 now)
  have hctrl_split : ∃ mid, (∀ c ∈ mid, laneOfMsg c.2 none ≠ .pong)
      ∧ (stepTimer cfg tp h st now).ctrl = mid ++ (cfg.peers h).filterMap fPong := by
    unfold stepTimer; dsimp only
    by_cases hs : h = cfg.sender
    · simp only [hs, ↓reduceIte]
      refine ⟨((cfg.peers cfg.sender).map fun d => (d, AlgMsg.ping now))
          ++ (cfg.remotes.map fun d => (d, AlgMsg.sync _)), ?_, rfl⟩
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · rw [List.mem_map] at hc1; obtain ⟨_, _, rfl⟩ := hc1; simp [laneOfMsg]
      · rw [List.mem_map] at hc2; obtain ⟨_, _, rfl⟩ := hc2; simp [laneOfMsg]
    · simp only [hs, ↓reduceIte]
      refine ⟨((cfg.peers h).map fun d => (d, AlgMsg.ping now))
          ++ (if !((cfg.speakersOn h).any fun r =>
              0 < (assocGet st.curRoundStats r (AlgSpeakerStats.empty tp.knobs.latGrid)).total)
              && st.missing.isEmpty then []
            else [(cfg.sender, AlgMsg.feedback st.epochId st.missing
              ((cfg.speakersOn h).map fun r =>
                (r, assocGet st.curRoundStats r (AlgSpeakerStats.empty tp.knobs.latGrid))))]), ?_, rfl⟩
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hc1 | hc2
      · rw [List.mem_map] at hc1; obtain ⟨_, _, rfl⟩ := hc1; simp [laneOfMsg]
      · split_ifs at hc2
        · cases hc2
        · simp only [List.mem_singleton] at hc2; subst hc2; simp [laneOfMsg]
  obtain ⟨mid, hmid, hctrl_eq⟩ := hctrl_split
  rw [hctrl_eq, hsplitH, List.filterMap_append, List.filterMap_cons]
  have hf_dst : fPong dst = some (dst, AlgMsg.pong t1 t2 now) := by
    dsimp only [fPong]; rw [hpend]; rfl
  rw [hf_dst]; dsimp only
  rw [← List.append_assoc, List.map_append, List.map_cons]
  have h0' : ∀ y ∈ assocGet st.log (laneOfMsg (AlgMsg.pong (H := H) (R := R) t1 t2 now) none, dst) [],
      y.2 = 0 := h0
  have hcap' : ((assocGet st.log (laneOfMsg (AlgMsg.pong (H := H) (R := R) t1 t2 now) none, dst)
        []).filter fun y =>
        AlgScalar.lt (sSub now physRateBoundK) y.1).length + 1
      ≤ (laneBudget tp (laneOfMsg (AlgMsg.pong (H := H) (R := R) t1 t2 now) none)).1 := hcap
  refine gateOutbound_admits_split tp cfg.capBlock now st.log
    ((mid ++ preH.filterMap fPong).map fun c => (c.1, c.2, none))
    ((postH.filterMap fPong).map fun c => (c.1, c.2, none))
    (fun x hx heq => ?_) h0' hcap'
  rw [List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  rw [List.mem_append] at hc
  rcases hc with hc1 | hc2
  · exact hmid c hc1 (congrArg Prod.fst heq)
  · rw [List.mem_filterMap] at hc2
    obtain ⟨d, hd, hfd⟩ := hc2
    dsimp only [fPong] at hfd
    cases hp : assocGet st.pend d none with
    | none => simp [hp] at hfd
    | some xy =>
        simp only [hp, Option.map_some, Option.some.injEq] at hfd
        subst hfd
        have hd_eq : d = dst := congrArg Prod.snd heq
        exact hdst_not_pre (hd_eq ▸ hd)

end ZeroDropControl

/-! ## Section 3: Deterministic `syncErrGate` Invariant & Synced-Clock Identity -/

section DeterministicSyncGateInv

variable [DecidableEq H]

/-- Exact symbolic relative clock skew slope upper bound `exp (2 κ) - 1`. -/
def tightSkewSlope : ℝ := Real.exp (2 * maxClockLogRate) - 1

theorem tightSkewSlope_pos : 0 < tightSkewSlope := by
  unfold tightSkewSlope
  have hpos : (0 : ℝ) < 2 * maxClockLogRate := by unfold maxClockLogRate; norm_num
  linarith [Real.add_one_lt_exp hpos.ne']

theorem maxRelSkewK_real : (maxRelSkewK : ℝ) = 1 / 1000 := by
  change ((1 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) = 1 / 1000; norm_num

theorem clampSkewK_abs_le (s : ℝ) : |clampSkewK s| ≤ 1 / 1000 := by
  unfold clampSkewK
  change |max (- (maxRelSkewK : ℝ)) (min (maxRelSkewK : ℝ) s)| ≤ 1 / 1000
  rw [maxRelSkewK_real, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampSymK_abs_le {cap : ℝ} (hcap : 0 ≤ cap) (s : ℝ) : |clampSymK cap s| ≤ cap := by
  unfold clampSymK
  change |max (-cap) (min cap s)| ≤ cap
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampSkewK_eq_self_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 1000) : clampSkewK s = s := by
  unfold clampSkewK
  change max (-(maxRelSkewK : ℝ)) (min (maxRelSkewK : ℝ) s) = s
  rw [maxRelSkewK_real]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  rw [min_eq_right hhi, max_eq_right hlo]

/-- Helper: `|clampLogRate x| ≤ |x|` for every `x : ℝ`. -/
theorem abs_clampLogRate_le_abs (x : ℝ) : |clampLogRate x| ≤ |x| := by
  unfold clampLogRate
  have hpos : 0 < maxClockLogRate := by unfold maxClockLogRate; norm_num
  have htanh_nonneg : ∀ y : ℝ, 0 ≤ y → Real.tanh y ≤ y := fun y hy => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hden : 0 < (Real.exp y + Real.exp (-y)) / 2 := by positivity
    rw [div_le_iff₀ hden]
    let f : ℝ → ℝ := fun z => z * (Real.exp z + Real.exp (-z)) - (Real.exp z - Real.exp (-z))
    have hderiv : ∀ z : ℝ, HasDerivAt f (z * (Real.exp z - Real.exp (-z))) z := fun z => by
      have he1 := Real.hasDerivAt_exp z
      have he2 : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-z)) z := by
        have hcomp := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
        simpa [Function.comp_def] using hcomp
      have h1 := (hasDerivAt_id z).mul (he1.add he2)
      have h2 := he1.sub he2
      refine (h1.sub h2).congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hderiv z).continuousAt.continuousWithinAt)
        (fun z _ => (hderiv z).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [interior_Ici] at hz
          rw [(hderiv z).deriv]
          have hge : Real.exp (-z) ≤ Real.exp z :=
            Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hz])
          exact mul_nonneg (Set.mem_Ioi.mp hz).le (sub_nonneg.mpr hge))
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : 0 ≤ f y := by
      rw [← hf0]; exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    dsimp only [f] at hfy; linarith
  have htanh : ∀ y : ℝ, |Real.tanh y| ≤ |y| := fun y => by
    rcases le_total 0 y with hy | hy
    · have h0 : 0 ≤ Real.tanh y := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
          (by norm_num)) (by positivity)
      rw [abs_of_nonneg h0, abs_of_nonneg hy]
      exact htanh_nonneg y hy
    · have h0 : Real.tanh y ≤ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        exact div_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
            (by norm_num)) (by positivity)
      rw [abs_of_nonpos h0, abs_of_nonpos hy, ← Real.tanh_neg]
      exact htanh_nonneg (-y) (by linarith)
  rw [abs_mul, abs_of_pos hpos]
  calc maxClockLogRate * |Real.tanh (x / maxClockLogRate)|
      ≤ maxClockLogRate * |x / maxClockLogRate| := mul_le_mul_of_nonneg_left (htanh _) hpos.le
    _ = |x| := by rw [abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']

/-- Time-independent per-host oscillator log-rate envelope (bounds `|hostLogRateAt h t|` for all
`t : Time` simultaneously, with RMS `33.7 ppm` under `unifiedMeasure`). -/
def hostClockRateEnv (p : UnifiedSpace H R) (h : H) : ℝ :=
  |PathSample.hostSkewScale (extractHyper p.1) h * (extractDyn p.2) (.hostLogRateG h)|
    + PathSample.hostWanderAmp (extractHyper p.1) h 0
    + PathSample.hostWanderAmp (extractHyper p.1) h 1

omit [DecidableEq H] in
theorem hostClockRateEnv_nonneg (p : UnifiedSpace H R) (h : H) : 0 ≤ hostClockRateEnv p h := by
  unfold hostClockRateEnv
  have h0 : 0 < PathSample.hostWanderAmp (extractHyper p.1) h 0 := PathSample.logNorm_pos _ _ _
  have h1 : 0 < PathSample.hostWanderAmp (extractHyper p.1) h 1 := PathSample.logNorm_pos _ _ _
  linarith [abs_nonneg (PathSample.hostSkewScale (extractHyper p.1) h * (extractDyn p.2) (.hostLogRateG h))]

/-- Time-independent pairwise relative clock-skew envelope `κ_pair(p, h) ≤ tightSkewSlope`
(RMS `≈ 67.5 ppm`, 15× tighter than the worst-case `1000 ppm` oscillator clamp!). -/
def hostPairClockRate (dep : Deployment H R) (p : UnifiedSpace H R) (h : H) : ℝ :=
  min tightSkewSlope
    (Real.exp (2 * maxClockLogRate) * (hostClockRateEnv p h + hostClockRateEnv p dep.sender))

omit [DecidableEq H] in
theorem hostPairClockRate_nonneg (dep : Deployment H R) (p : UnifiedSpace H R) (h : H) :
    0 ≤ hostPairClockRate dep p h :=
  le_min tightSkewSlope_pos.le
    (mul_nonneg (Real.exp_pos _).le (add_nonneg (hostClockRateEnv_nonneg p h)
      (hostClockRateEnv_nonneg p dep.sender)))

omit [DecidableEq H] in
theorem hostPairClockRate_le_tightSkewSlope (dep : Deployment H R) (p : UnifiedSpace H R) (h : H) :
    hostPairClockRate dep p h ≤ tightSkewSlope :=
  min_le_left _ _

omit [DecidableEq H] in
theorem abs_hostLogRateAt_le_env (p : UnifiedSpace H R) (h : H) (t : Time) :
    |PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h t|
      ≤ min maxClockLogRate (hostClockRateEnv p h) := by
  refine le_min (PathSample.abs_hostLogRateAt_le _ _ h t) ?_
  unfold PathSample.hostLogRateAt
  refine (abs_clampLogRate_le_abs _).trans ?_
  unfold PathSample.rawHostLogRateAt hostClockRateEnv
  rw [Fin.sum_univ_two]
  have hamp0 : 0 < PathSample.hostWanderAmp (extractHyper p.1) h 0 := PathSample.logNorm_pos _ _ _
  have htime0 : 0 < PathSample.hostWanderTime (extractHyper p.1) h 0 := PathSample.logNorm_pos _ _ _
  have hamp1 : 0 < PathSample.hostWanderAmp (extractHyper p.1) h 1 := PathSample.logNorm_pos _ _ _
  have htime1 : 0 < PathSample.hostWanderTime (extractHyper p.1) h 1 := PathSample.logNorm_pos _ _ _
  have hb0 := abs_scaledBand_le hamp0.le htime0 ((extractDyn p.2) (.hostWanderGP h 0)) t
  have hb1 := abs_scaledBand_le hamp1.le htime1 ((extractDyn p.2) (.hostWanderGP h 1)) t
  have h1 := abs_add_le
    (PathSample.hostSkewScale (extractHyper p.1) h * (extractDyn p.2) (.hostLogRateG h))
    (scaledBand (PathSample.hostWanderAmp (extractHyper p.1) h 0)
        (PathSample.hostWanderTime (extractHyper p.1) h 0) ((extractDyn p.2) (.hostWanderGP h 0)) t
      + scaledBand (PathSample.hostWanderAmp (extractHyper p.1) h 1)
        (PathSample.hostWanderTime (extractHyper p.1) h 1) ((extractDyn p.2) (.hostWanderGP h 1)) t)
  have h2 := abs_add_le
    (scaledBand (PathSample.hostWanderAmp (extractHyper p.1) h 0)
        (PathSample.hostWanderTime (extractHyper p.1) h 0) ((extractDyn p.2) (.hostWanderGP h 0)) t)
    (scaledBand (PathSample.hostWanderAmp (extractHyper p.1) h 1)
        (PathSample.hostWanderTime (extractHyper p.1) h 1) ((extractDyn p.2) (.hostWanderGP h 1)) t)
  linarith

theorem one_add_clampSkewK_ge (s : ℝ) : (999 / 1000 : ℝ) ≤ 1 + clampSkewK s := by
  have h := (abs_le.mp (clampSkewK_abs_le s)).1
  linarith

theorem one_add_clampSkewK_pos (s : ℝ) : 0 < 1 + clampSkewK s := by
  linarith [one_add_clampSkewK_ge s]

/-- **Exact zero-approximation synced-clock algebraic identity (`syncedOut_sub_senderRead_eq`):**
for ANY estimated output reading `outEst`, true output reading `r_h_out`, true sender reading
`r_s_out`, reference readings `(r_s_ref, r_h_ref)` at `t_ref`, offset estimate `offNow`, and
clamped slope `s = clampSkewK slope`:
`syncedOut - r_s_out = ((outEst - r_h_out) + ((r_h_out - r_h_ref) - (1 + s) * (r_s_out - r_s_ref))
  + ((r_h_ref - r_s_ref) - offNow)) / (1 + s)`. -/
theorem syncedOut_sub_senderRead_eq (outEst r_h_out r_s_out r_s_ref r_h_ref offNow slope : ℝ) :
    let s := clampSkewK slope
    let syncedOut := r_s_ref + (1 / (1 + s)) * (outEst - offNow - r_s_ref)
    syncedOut - r_s_out
      = ((outEst - r_h_out)
          + ((r_h_out - r_h_ref) - (1 + s) * (r_s_out - r_s_ref))
          + ((r_h_ref - r_s_ref) - offNow)) / (1 + s) := by
  intro s syncedOut
  have hpos : (1 + s) ≠ 0 := (one_add_clampSkewK_pos slope).ne'
  dsimp only [syncedOut]
  field_simp [hpos]
  ring

/-- True host-clock offset drift between any two true times `t₁, t₂` bounded by
`tightSkewSlope * |r_s(t₂) - r_s(t₁)|`. -/
theorem unifiedWorld_clockOffset_sub_abs_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (h : H) (t₁ t₂ : Time) :
    let rs := ((unifiedWorld dep p).clock dep.sender).read
    let rh := ((unifiedWorld dep p).clock h).read
    |(rh t₂ - rs t₂) - (rh t₁ - rs t₁)| ≤ tightSkewSlope * |rs t₂ - rs t₁| := by
  intro rs rh
  have hcase : ∀ a b : Time, a ≤ b →
      |(rh b - rs b) - (rh a - rs a)| ≤ tightSkewSlope * (rs b - rs a) := by
    intro a b hab
    obtain ⟨hs_lo, hs_hi⟩ := unifiedWorld_clock_sub_bounds dep p dep.sender hab
    obtain ⟨hh_lo, hh_hi⟩ := unifiedWorld_clock_sub_bounds dep p h hab
    have hdt : 0 ≤ b - a := sub_nonneg.mpr hab
    have he1 : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hdt_le : b - a ≤ Real.exp maxClockLogRate * (rs b - rs a) := by
      have h1 := mul_le_mul_of_nonneg_left hs_lo (Real.exp_pos maxClockLogRate).le
      rw [← mul_assoc, he1, one_mul] at h1; exact h1
    have hhi_rh : rh b - rh a ≤ Real.exp (2 * maxClockLogRate) * (rs b - rs a) := by
      have h1 := mul_le_mul_of_nonneg_left hdt_le (Real.exp_pos maxClockLogRate).le
      have hexp : Real.exp maxClockLogRate * (Real.exp maxClockLogRate * (rs b - rs a))
          = Real.exp (2 * maxClockLogRate) * (rs b - rs a) := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]
      linarith
    have hlo_rh : Real.exp (-2 * maxClockLogRate) * (rs b - rs a) ≤ rh b - rh a := by
      have h1 := mul_le_mul_of_nonneg_left hs_hi (Real.exp_pos (-maxClockLogRate)).le
      have he2 : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
        rw [← Real.exp_add]; simp
      have hdt_ge : Real.exp (-maxClockLogRate) * (rs b - rs a) ≤ b - a := by
        rw [← mul_assoc, he2, one_mul] at h1; exact h1
      have h2 := mul_le_mul_of_nonneg_left hdt_ge (Real.exp_pos (-maxClockLogRate)).le
      have hexp : Real.exp (-maxClockLogRate) * (Real.exp (-maxClockLogRate) * (rs b - rs a))
          = Real.exp (-2 * maxClockLogRate) * (rs b - rs a) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith
    have hexp_symm : 1 - Real.exp (-2 * maxClockLogRate) ≤ Real.exp (2 * maxClockLogRate) - 1 := by
      have hpos : (0 : ℝ) < Real.exp (2 * maxClockLogRate) := Real.exp_pos _
      have hsq : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) ^ 2 := sq_nonneg _
      have hmul : Real.exp (2 * maxClockLogRate) * Real.exp (-2 * maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hrs_nn : 0 ≤ rs b - rs a := sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone hab)
    rw [abs_le]
    unfold tightSkewSlope
    constructor
    · nlinarith
    · nlinarith
  rcases le_total t₁ t₂ with h12 | h21
  · have hrs_nn : 0 ≤ rs t₂ - rs t₁ :=
      sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone h12)
    rw [abs_of_nonneg hrs_nn]
    exact hcase t₁ t₂ h12
  · have hrs_nn : 0 ≤ rs t₁ - rs t₂ :=
      sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone h21)
    have habs1 : |(rh t₂ - rs t₂) - (rh t₁ - rs t₁)| = |(rh t₁ - rs t₁) - (rh t₂ - rs t₂)| :=
      abs_sub_comm _ _
    have habs2 : |rs t₂ - rs t₁| = rs t₁ - rs t₂ := by
      rw [abs_sub_comm, abs_of_nonneg hrs_nn]
    rw [habs1, habs2]
    exact hcase t₂ t₁ h21

/-- Sharp time-independent pairwise clock-offset drift bound:
`|(rh t₂ - rs t₂) - (rh t₁ - rs t₁)| ≤ hostPairClockRate dep p h * |rs t₂ - rs t₁|`
for EVERY `t₁, t₂ : Time` (including random algorithm-chosen times!). -/
theorem unifiedWorld_clockOffset_sub_abs_le_pair (dep : Deployment H R) (p : UnifiedSpace H R)
    (h : H) (t₁ t₂ : Time) :
    let rs := ((unifiedWorld dep p).clock dep.sender).read
    let rh := ((unifiedWorld dep p).clock h).read
    |(rh t₂ - rs t₂) - (rh t₁ - rs t₁)| ≤ hostPairClockRate dep p h * |rs t₂ - rs t₁| := by
  intro rs rh
  have hworst := unifiedWorld_clockOffset_sub_abs_le dep p h t₁ t₂
  unfold hostPairClockRate
  rw [min_mul_of_nonneg _ _ (abs_nonneg _)]
  refine le_min hworst ?_
  have hcase : ∀ a b : Time, a ≤ b →
      |(rh b - rs b) - (rh a - rs a)|
        ≤ Real.exp (2 * maxClockLogRate) * (hostClockRateEnv p h + hostClockRateEnv p dep.sender)
            * (rs b - rs a) := by
    intro a b hab
    set ηh := min maxClockLogRate (hostClockRateEnv p h)
    set ηs := min maxClockLogRate (hostClockRateEnv p dep.sender)
    have hηh_nn : 0 ≤ ηh :=
      le_min (by unfold maxClockLogRate; norm_num) (hostClockRateEnv_nonneg p h)
    have hηs_nn : 0 ≤ ηs :=
      le_min (by unfold maxClockLogRate; norm_num) (hostClockRateEnv_nonneg p dep.sender)
    have hηh_le : ηh ≤ maxClockLogRate := min_le_left _ _
    have hηs_le : ηs ≤ maxClockLogRate := min_le_left _ _
    have hbh : Real.exp (-ηh) * (b - a) ≤ rh b - rh a ∧ rh b - rh a ≤ Real.exp ηh * (b - a) := by
      have hsub := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) h)
        (abs_hostLogRateAt_le_env p h) hab
      have heq : rh b - rh a
          = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) b
            - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) h) a := by
        change (PathSample.hostOffsetScale (extractHyper p.1) h * (extractDyn p.2) (.hostOffsetG h)
            + clockAdvance _ b)
          - (PathSample.hostOffsetScale (extractHyper p.1) h * (extractDyn p.2) (.hostOffsetG h)
            + clockAdvance _ a) = _
        ring
      rw [heq]; exact hsub
    have hbs : Real.exp (-ηs) * (b - a) ≤ rs b - rs a ∧ rs b - rs a ≤ Real.exp ηs * (b - a) := by
      have hsub := Unisono.Spec.StreamingWorld.clockAdvance_sub_bounds
        (PathSample.continuous_hostLogRateAt _ _ (extractRegular p.1 p.2) dep.sender)
        (abs_hostLogRateAt_le_env p dep.sender) hab
      have heq : rs b - rs a
          = clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender) b
            - clockAdvance (PathSample.hostLogRateAt (extractHyper p.1) (extractDyn p.2) dep.sender) a := by
        change (PathSample.hostOffsetScale (extractHyper p.1) dep.sender
              * (extractDyn p.2) (.hostOffsetG dep.sender) + clockAdvance _ b)
          - (PathSample.hostOffsetScale (extractHyper p.1) dep.sender
              * (extractDyn p.2) (.hostOffsetG dep.sender) + clockAdvance _ a) = _
        ring
      rw [heq]; exact hsub
    have hexp_diff : ∀ x y : ℝ, 0 ≤ x → x ≤ maxClockLogRate → 0 ≤ y →
        Real.exp x - Real.exp (-y) ≤ Real.exp maxClockLogRate * (x + y) := by
      intro x y hx hxM hy
      have h1 : 1 - Real.exp (-(x + y)) ≤ x + y := by
        linarith [Real.add_one_le_exp (-(x + y))]
      have h2 : Real.exp x - Real.exp (-y) = Real.exp x * (1 - Real.exp (-(x + y))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [h2]
      calc Real.exp x * (1 - Real.exp (-(x + y)))
          ≤ Real.exp x * (x + y) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Real.exp maxClockLogRate * (x + y) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxM) (add_nonneg hx hy)
    have hdt_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    have hd1 := hexp_diff ηh ηs hηh_nn hηh_le hηs_nn
    have hd2 := hexp_diff ηs ηh hηs_nn hηs_le hηh_nn
    have hdt_le : b - a ≤ Real.exp maxClockLogRate * (rs b - rs a) := by
      have h1 := (unifiedWorld_clock_sub_bounds dep p dep.sender hab).1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos maxClockLogRate).le
      have he1 : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
        rw [← Real.exp_add]; simp
      rw [← mul_assoc, he1, one_mul] at h2
      exact h2
    have habs_dt : |(rh b - rs b) - (rh a - rs a)|
        ≤ Real.exp maxClockLogRate * (ηh + ηs) * (b - a) := by
      rw [abs_le]
      constructor
      · have : -(Real.exp ηs - Real.exp (-ηh)) * (b - a) ≤ (rh b - rs b) - (rh a - rs a) := by
          nlinarith [hbh.1, hbs.2]
        nlinarith [hd2, hdt_nn]
      · have : (rh b - rs b) - (rh a - rs a) ≤ (Real.exp ηh - Real.exp (-ηs)) * (b - a) := by
          nlinarith [hbh.2, hbs.1]
        nlinarith [hd1, hdt_nn]
    have hsum_le : ηh + ηs ≤ hostClockRateEnv p h + hostClockRateEnv p dep.sender :=
      add_le_add (min_le_right _ _) (min_le_right _ _)
    have hrs_nn : 0 ≤ rs b - rs a :=
      sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone hab)
    calc |(rh b - rs b) - (rh a - rs a)|
        ≤ Real.exp maxClockLogRate * (ηh + ηs) * (b - a) := habs_dt
      _ ≤ Real.exp maxClockLogRate * (ηh + ηs) * (Real.exp maxClockLogRate * (rs b - rs a)) :=
          mul_le_mul_of_nonneg_left hdt_le (mul_nonneg (Real.exp_pos _).le (add_nonneg hηh_nn hηs_nn))
      _ = Real.exp (2 * maxClockLogRate) * (ηh + ηs) * (rs b - rs a) := by
          have hexp : Real.exp maxClockLogRate * Real.exp maxClockLogRate
              = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add, two_mul]
          rw [← hexp]; ring
      _ ≤ Real.exp (2 * maxClockLogRate) * (hostClockRateEnv p h + hostClockRateEnv p dep.sender)
            * (rs b - rs a) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) hrs_nn
  rcases le_total t₁ t₂ with h12 | h21
  · have hrs_nn : 0 ≤ rs t₂ - rs t₁ :=
      sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone h12)
    rw [abs_of_nonneg hrs_nn]
    exact hcase t₁ t₂ h12
  · have hrs_nn : 0 ≤ rs t₁ - rs t₂ :=
      sub_nonneg.mpr (((unifiedWorld dep p).clock dep.sender).strictMono.monotone h21)
    rw [abs_sub_comm (rh t₂ - rs t₂), abs_sub_comm (rs t₂), abs_of_nonneg hrs_nn]
    exact hcase t₂ t₁ h21

omit [DecidableEq H] in
/-- **Key deterministic `syncErrGate` energy identity (`tightParams_syncErrGate_sq_mul_le`):**
for EVERY `c : Weights` with `0 < c.sync + c.tracking` and `0 < c.missed`, the derived Bayes
mute-vs-play uncertainty gate satisfies
`(c.sync + c.tracking) * (tp.syncErrGate) ^ 2 ≤ c.missed * dep.rate / 4`!
This eliminates any `(c.sync + c.tracking) / c.missed` blowup on rare bad events across the
entire weight orthant. -/
theorem tightParams_syncErrGate_sq_mul_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (hpos : 0 < (c.sync : ℝ) + (c.tracking : ℝ)) (hcm : 0 < c.missed) :
    ((c.sync : ℝ) + (c.tracking : ℝ))
        * ((tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2
      ≤ (c.missed : ℝ) * dep.rate / 4 := by
  have hcmR : (0 : ℝ) < (c.missed : ℝ) := NNReal.coe_pos.mpr hcm
  have hgate_le : (tightParamsOfDeployment dep lookahead c knobs).syncErrGate
      ≤ (1 / 2) * Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ))) := by
    unfold tightParamsOfDeployment deriveParams AlgConfig.ofDeployment EvalWeights.ofWeights
    dsimp only
    have h1 : AlgScalar.lt (s0 : ℝ) ((c.sync : ℝ) + (c.tracking : ℝ)) = true := decide_eq_true hpos
    have h2 : AlgScalar.lt (s0 : ℝ) (c.missed : ℝ) = true := decide_eq_true hcmR
    change (if AlgScalar.lt (s0 : ℝ) ((c.sync : ℝ) + (c.tracking : ℝ))
        && AlgScalar.lt (s0 : ℝ) (c.missed : ℝ) then _ else _) ≤ _
    simp only [h1, h2, Bool.and_self, ↓reduceIte]
    have hq12 : (sQ 1 2 : ℝ) = 1 / 2 := by
      change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2; norm_num
    change min knobs.maxLat
      ((sQ 1 2 : ℝ) * Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ)))) ≤ _
    rw [hq12]
    exact min_le_right _ _
  have hgate_nn : 0 ≤ (tightParamsOfDeployment dep lookahead c knobs).syncErrGate := by
    unfold tightParamsOfDeployment deriveParams AlgConfig.ofDeployment EvalWeights.ofWeights
    dsimp only
    have h1 : AlgScalar.lt (s0 : ℝ) ((c.sync : ℝ) + (c.tracking : ℝ)) = true := decide_eq_true hpos
    have h2 : AlgScalar.lt (s0 : ℝ) (c.missed : ℝ) = true := decide_eq_true hcmR
    change 0 ≤ (if AlgScalar.lt (s0 : ℝ) ((c.sync : ℝ) + (c.tracking : ℝ))
        && AlgScalar.lt (s0 : ℝ) (c.missed : ℝ) then _ else _)
    simp only [h1, h2, Bool.and_self, ↓reduceIte]
    have hq12 : (sQ 1 2 : ℝ) = 1 / 2 := by
      change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2; norm_num
    change 0 ≤ min knobs.maxLat
      ((sQ 1 2 : ℝ) * Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ))))
    rw [hq12]
    exact le_min hk.maxLat_pos.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hsq : ((tightParamsOfDeployment dep lookahead c knobs).syncErrGate) ^ 2
      ≤ ((1 / 2) * Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ hgate_nn hgate_le 2
  have hq : ((1 / 2) * Real.sqrt ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ)))) ^ 2
      = ((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ))) / 4 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hcmR.le dep.rate_pos.le) hpos.le)]
    ring
  rw [hq] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq hpos.le
  have hcancel : ((c.sync : ℝ) + (c.tracking : ℝ))
        * (((c.missed : ℝ) * dep.rate / ((c.sync : ℝ) + (c.tracking : ℝ))) / 4)
      = (c.missed : ℝ) * dep.rate / 4 := by
    field_simp [hpos.ne']
  rwa [hcancel] at hmul

private theorem foldl_sMax_le_of_mem {α : Type*} (f : α → ℝ) (l : List α) (init : ℝ)
    {a : α} (ha : a ∈ l) : f a ≤ l.foldl (fun acc x => sMax acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | htl
      · have hge : ∀ (xs : List α) (acc : ℝ), acc ≤ xs.foldl (fun b x => sMax b (f x)) acc := by
          intro xs; induction xs with
          | nil => intro acc; exact le_rfl
          | cons y ys ihy =>
              intro acc; simp only [List.foldl_cons]
              exact (le_max_left acc (f y)).trans (ihy _)
        exact (le_max_right init (f a)).trans (hge tl _)
      · exact ih _ htl

private theorem foldl_sMax_nonneg {α : Type*} (f : α → ℝ) (l : List α) {init : ℝ}
    (h0 : 0 ≤ init) : 0 ≤ l.foldl (fun acc x => sMax acc (f x)) init := by
  induction l generalizing init with
  | nil => exact h0
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      exact ih (h0.trans (le_max_left _ _))

omit [DecidableEq H] in
theorem tightParams_fenceAge_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 < (tightParamsOfDeployment dep lookahead c knobs).fenceAge := by
  unfold tightParamsOfDeployment deriveParams; dsimp only
  change 0 < min knobs.syncWin
    (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * knobs.syncUpdatePeriod
      + ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * knobs.maxLat)
  exact lt_min hk.syncWin_pos (by linarith [hk.syncUpdatePeriod_pos, hk.maxLat_pos])

omit [DecidableEq H] in
theorem tightParams_fenceAge_le_syncWin (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) :
    (tightParamsOfDeployment dep lookahead c knobs).fenceAge ≤ knobs.syncWin := by
  unfold tightParamsOfDeployment deriveParams; dsimp only
  exact min_le_left _ _

omit [DecidableEq H] in
theorem tightParams_pongRttCap_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 < (tightParamsOfDeployment dep lookahead c knobs).pongRttCap := by
  unfold tightParamsOfDeployment deriveParams; dsimp only
  have hpr : (0 : ℝ) < (physRateBoundK : ℝ) := by rw [physRateBoundK_real]; norm_num
  change 0 < min (knobs.syncWin * (physRateBoundK : ℝ))
    ((((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * knobs.maxLat) * (physRateBoundK : ℝ))
  exact lt_min (mul_pos hk.syncWin_pos hpr)
    (mul_pos (by linarith [hk.maxLat_pos]) hpr)

omit [DecidableEq H] in
theorem tightParams_syncErrGate_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 ≤ (tightParamsOfDeployment dep lookahead c knobs).syncErrGate := by
  unfold tightParamsOfDeployment deriveParams; dsimp only
  change 0 ≤ if _ then min knobs.maxLat _ else knobs.maxLat
  split_ifs
  · exact le_min hk.maxLat_pos.le
      (mul_nonneg (by change (0 : ℝ) ≤ ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ); norm_num)
        (Real.sqrt_nonneg _))
  · exact hk.maxLat_pos.le

omit [DecidableEq H] in
theorem tightParams_syncSlopeCap_nonneg (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 ≤ (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap := by
  have hgate := tightParams_syncErrGate_nonneg dep lookahead c hk
  have hf := (tightParams_fenceAge_pos dep lookahead c hk).le
  have hp := (tightParams_pongRttCap_pos dep lookahead c hk).le
  unfold tightParamsOfDeployment deriveParams at hgate hf hp ⊢; dsimp only at hgate hf hp ⊢
  refine le_min (by rw [maxRelSkewK_real]; norm_num) ?_
  refine div_nonneg hgate ?_
  have hq8 : ((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 8 := by norm_num
  have hq32 : ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
  have hq2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  have hml := foldl_sMax_nonneg (fun r : Fin R => (AlgConfig.ofDeployment dep).speakerLead r)
    (List.finRange R) (le_refl (0 : ℝ))
  have hmo := foldl_sMax_nonneg (fun r : Fin R => (AlgConfig.ofDeployment dep).outBlockDur r)
    (List.finRange R) (le_refl (0 : ℝ))
  have hmk : (maxClockLogRateK : ℝ) = maxClockLogRate := by
    unfold maxClockLogRateK maxClockLogRate
    change ((5 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) = 5 / 10000; norm_num
  have hwin := hk.syncWin_pos.le
  have hexp := (Real.exp_pos (2 * maxClockLogRate)).le
  change 0 ≤ (((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))
    * ((((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin + ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * _)
      + Real.exp (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * (maxClockLogRateK : ℝ)) * ((_ + _) + (_ + _)))
  rw [hq8, hq32, hq2, hmk]
  exact mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hwin) (mul_nonneg (by norm_num) hf))
      (mul_nonneg hexp (add_nonneg (add_nonneg hml hmo) (add_nonneg hf hp))))

omit [DecidableEq H] in
theorem tightParams_syncSlopeCap_le_maxRelSkew (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) :
    (tightParamsOfDeployment dep lookahead c knobs).syncSlopeCap ≤ 1 / 1000 := by
  unfold tightParamsOfDeployment deriveParams; dsimp only
  calc min (maxRelSkewK : ℝ) _ ≤ (maxRelSkewK : ℝ) := min_le_left _ _
    _ = 1 / 1000 := maxRelSkewK_real

omit [DecidableEq H] in
/-- **Deterministic sync-slope cap lever-arm identity (`tightParams_syncSlopeCap_mul_totalArm_le`):**
for EVERY deployment `dep`, ALL 6 weights `c : Weights`, EVERY `knobs`, and EVERY speaker `r`,
the total slope-cap contribution across `GoodEdgeEst`, `syncInfoFor`, and `e_slope` is bounded
deterministically by `tp.syncErrGate / 8`! -/
theorem tightParams_syncSlopeCap_mul_totalArm_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (r : Fin R) :
    let tp := tightParamsOfDeployment dep lookahead c knobs
    tp.syncSlopeCap
      * ((3 / 2) * knobs.syncWin + 2 * tp.fenceAge
          + Real.exp (2 * maxClockLogRate)
              * (dep.speakerLead r + (AlgConfig.ofDeployment dep).outBlockDur r
                  + tp.fenceAge + tp.pongRttCap))
      ≤ tp.syncErrGate / 8 := by
  intro tp
  have hgate := tightParams_syncErrGate_nonneg dep lookahead c hk
  have hf := tightParams_fenceAge_pos dep lookahead c hk
  have hp := tightParams_pongRttCap_pos dep lookahead c hk
  have hmem : r ∈ List.finRange R := List.mem_finRange r
  have hlead_le : dep.speakerLead r
      ≤ (List.finRange R).foldl (fun acc r' => sMax acc ((AlgConfig.ofDeployment dep).speakerLead r')) s0 :=
    foldl_sMax_le_of_mem (fun r' => (AlgConfig.ofDeployment dep).speakerLead r') _ s0 hmem
  have hout_le : (AlgConfig.ofDeployment dep).outBlockDur r
      ≤ (List.finRange R).foldl (fun acc r' => sMax acc ((AlgConfig.ofDeployment dep).outBlockDur r')) s0 :=
    foldl_sMax_le_of_mem (fun r' => (AlgConfig.ofDeployment dep).outBlockDur r') _ s0 hmem
  set maxLead := (List.finRange R).foldl
    (fun acc r' => sMax acc ((AlgConfig.ofDeployment dep).speakerLead r')) s0
  set maxOut := (List.finRange R).foldl
    (fun acc r' => sMax acc ((AlgConfig.ofDeployment dep).outBlockDur r')) s0
  set armAll : ℝ := ((3 / 2) * knobs.syncWin + 2 * tp.fenceAge)
    + Real.exp (2 * maxClockLogRate) * ((maxLead + maxOut) + (tp.fenceAge + tp.pongRttCap))
  have harm_pos : 0 < armAll := by
    have hml := foldl_sMax_nonneg (fun r' : Fin R => (AlgConfig.ofDeployment dep).speakerLead r')
      (List.finRange R) (le_refl (0 : ℝ))
    have hmo := foldl_sMax_nonneg (fun r' : Fin R => (AlgConfig.ofDeployment dep).outBlockDur r')
      (List.finRange R) (le_refl (0 : ℝ))
    have hwin := hk.syncWin_pos
    have hexp := Real.exp_pos (2 * maxClockLogRate)
    have h1 : 0 < (3 / 2 : ℝ) * knobs.syncWin + 2 * tp.fenceAge := by linarith
    have h2 : 0 ≤ Real.exp (2 * maxClockLogRate) * ((maxLead + maxOut) + (tp.fenceAge + tp.pongRttCap)) :=
      mul_nonneg hexp.le (add_nonneg (add_nonneg hml hmo) (add_nonneg hf.le hp.le))
    dsimp only [armAll]; linarith
  have hcap_le : tp.syncSlopeCap ≤ tp.syncErrGate / (8 * armAll) := by
    have hq8 : ((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 8 := by norm_num
    have hq32 : ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
    have hq2 : ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
    have hmk : (maxClockLogRateK : ℝ) = maxClockLogRate := by
      unfold maxClockLogRateK maxClockLogRate
      change ((5 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) = 5 / 10000; norm_num
    have heq : tp.syncSlopeCap = min (maxRelSkewK : ℝ) (tp.syncErrGate / (8 * armAll)) := by
      unfold tp tightParamsOfDeployment deriveParams
      dsimp only
      change min (maxRelSkewK : ℝ) (_ / ((((8 : ℤ) : ℝ) / ((1 : ℕ) : ℝ))
        * ((((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin + ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * _)
          + Real.exp (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * (maxClockLogRateK : ℝ))
              * ((maxLead + maxOut) + (_ + _))))) = _
      rw [hq8, hq32, hq2, hmk]; rfl
    rw [heq]; exact min_le_right _ _
  have harm_le : (3 / 2) * knobs.syncWin + 2 * tp.fenceAge
      + Real.exp (2 * maxClockLogRate)
          * (dep.speakerLead r + (AlgConfig.ofDeployment dep).outBlockDur r
              + tp.fenceAge + tp.pongRttCap) ≤ armAll := by
    have hexp := (Real.exp_pos (2 * maxClockLogRate)).le
    dsimp only [armAll]
    nlinarith
  have hcap_nn := tightParams_syncSlopeCap_nonneg dep lookahead c hk
  calc tp.syncSlopeCap * _
      ≤ tp.syncSlopeCap * armAll := mul_le_mul_of_nonneg_left harm_le hcap_nn
    _ ≤ (tp.syncErrGate / (8 * armAll)) * armAll :=
        mul_le_mul_of_nonneg_right hcap_le harm_pos.le
    _ = tp.syncErrGate / 8 := by field_simp [harm_pos.ne']

theorem baseRtt_symm_sc (θ : HyperPaths H R) (i j : H) :
    PathSample.baseRtt θ i j = PathSample.baseRtt θ j i := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    rw [dite_eq_right h, dite_eq_right hji]; dsimp only
    have hz : GenerativeWorld.pairOf i j h = GenerativeWorld.pairOf j i hji :=
      Subtype.ext Sym2.eq_swap
    rw [hz]; simp only [PathSample.xiPairNet, max_comm]

theorem baseSplit_add_symm_sc (θ : HyperPaths H R) (ω : DynPaths H R) (i j : H) :
    PathSample.baseSplit θ ω i j + PathSample.baseSplit θ ω j i = 1 :=
  PathSample.baseSplit_symm_add θ ω i j

theorem baseRtt_pos_sc (θ : HyperPaths H R) (i j : H) : 0 < PathSample.baseRtt θ i j := by
  unfold PathSample.baseRtt
  by_cases h : i = j
  · rw [dite_eq_left h]; norm_num
  · rw [dite_eq_right h]; exact PathSample.logNorm_pos _ _ _

theorem s_add_baseSplit_mul_baseRtt_le_reaches (θ : HyperPaths H R) (ω : DynPaths H R)
    (dep : Deployment H R) (i j : H) (s : Time) (q : ℕ) :
    s + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
      ≤ PathSample.reaches θ ω dep i j s q := by
  have hrxj := PathSample.rxJitter_nonneg θ ω j (PathSample.arrivesAtRx θ ω dep i j s q)
  set lv := s + GenerativeWorld.backlog (PathSample.hostPaused θ ω i) s
  set rel := lv + GenerativeWorld.backlog (PathSample.linkPaused θ ω i j) lv
  set hol := rel + GenerativeWorld.backlog (PathSample.macHolPaused θ ω i j) rel
  set tx := hol + PathSample.beaconWait θ ω i j hol
  set ct := lv + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender
  set sb := GenerativeWorld.backlog (PathSample.mediumStorm θ ω i) lv
  set chb := GenerativeWorld.backlog (PathSample.channelStorm θ ω) ct
  have h1 : 0 ≤ GenerativeWorld.backlog (PathSample.hostPaused θ ω i) s :=
    StreamingWorld.backlog_nonneg _ _
  have h2 : 0 ≤ GenerativeWorld.backlog (PathSample.linkPaused θ ω i j) lv :=
    StreamingWorld.backlog_nonneg _ _
  have hhol : 0 ≤ GenerativeWorld.backlog (PathSample.macHolPaused θ ω i j) rel :=
    StreamingWorld.backlog_nonneg _ _
  have hbc : 0 ≤ PathSample.beaconWait θ ω i j hol := PathSample.beaconWait_nonneg θ ω i j hol
  have h3 : 0 ≤ PathSample.stormCouplingAt θ i lv * sb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (StreamingWorld.backlog_nonneg _ _)
  have h4 : 0 ≤ PathSample.channelCouplingAt θ i j rel ct * chb :=
    mul_nonneg (mul_nonneg (sigmoid_pos _).le (Real.exp_pos _).le) (StreamingWorld.backlog_nonneg _ _)
  have h5 : 0 ≤ PathSample.txJitter θ ω i lv := PathSample.txJitter_nonneg θ ω i lv
  have h7 : 0 ≤ PathSample.dynBaseDelay θ ω i j rel ct :=
    PathSample.dynBaseDelay_nonneg θ ω i j rel ct
  have hmac : 0 ≤ PathSample.macRetryDelay θ ω i j rel ct sb chb q :=
    PathSample.macRetryDelay_nonneg θ ω i j rel ct sb chb q
  have hsc1 : 0 ≤ if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hsc2 : 0 ≤ if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0 := by
    split_ifs
    · exact mul_nonneg (PathSample.logNorm_pos _ _ _).le (Real.exp_pos _).le
    · exact le_rfl
  have h8 : 0 ≤ (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
      + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
      * PathSample.ownJitter θ ω i j rel :=
    mul_nonneg (by linarith) (PathSample.ownJitter_nonneg θ ω i j rel)
  have h9 : 0 ≤ PathSample.pktJitter θ ω i j rel q := PathSample.pktJitter_nonneg θ ω i j rel q
  have htxN : 0 ≤ PathSample.txNicBase θ ω i := by
    unfold PathSample.txNicBase PathSample.hostNicScale
    exact mul_nonneg (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le) (sigmoid_pos _).le
  have hrxN : 0 ≤ PathSample.rxNicBase θ ω j := by
    unfold PathSample.rxNicBase PathSample.hostNicScale
    exact mul_nonneg (mul_nonneg (by norm_num) (PathSample.logNorm_pos _ _ _).le)
      (sigmoid_pos _).le
  have harr : PathSample.arrivesAtRx θ ω dep i j s q
      = tx + PathSample.txNicBase θ ω i + PathSample.stormCouplingAt θ i lv * sb
          + PathSample.channelCouplingAt θ i j rel ct * chb + PathSample.txJitter θ ω i lv
          + PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j
          + PathSample.dynBaseDelay θ ω i j rel ct
          + PathSample.macRetryDelay θ ω i j rel ct sb chb q
          + (1 + (if 0 < sb then PathSample.stormJitterFactorAt θ i lv else 0)
              + (if 0 < chb then PathSample.channelJitterFactorAt θ i j rel ct else 0))
              * PathSample.ownJitter θ ω i j rel
          + PathSample.pktJitter θ ω i j rel q := rfl
  have hreach : PathSample.reaches θ ω dep i j s q
      = PathSample.arrivesAtRx θ ω dep i j s q + PathSample.rxNicBase θ ω j
          + PathSample.rxJitter θ ω j (PathSample.arrivesAtRx θ ω dep i j s q) := rfl
  linarith

/-- Causal validity of a single `HalfSyncWin` accumulated on `dep.sender` for remote host `peer`. -/
def GoodHalfWin (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (peer : H) (hw : HalfSyncWin ℝ) : Prop :=
  hw.hasObs = true →
    hw.minF + hw.minB ≤ hw.minRtt
    ∧ 0 ≤ hw.minRtt ∧ hw.minRtt ≤ 2 * knobs.maxLat
    ∧ (∃ s₁ a₂ : Time,
        s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
            * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂
        ∧ ((unifiedWorld dep p).clock dep.sender).read s₁ = hw.tMinF
        ∧ ((unifiedWorld dep p).clock peer).read a₂
            - ((unifiedWorld dep p).clock dep.sender).read s₁ = hw.minF)
    ∧ (∃ s₃ a₄ : Time,
        s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
            * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄
        ∧ ((unifiedWorld dep p).clock dep.sender).read a₄ = hw.tMinB
        ∧ ((unifiedWorld dep p).clock dep.sender).read a₄
            - ((unifiedWorld dep p).clock peer).read s₃ = hw.minB)

/-- **Deterministic base-split-aware offset-error bound on any `GoodHalfWin`
(`goodHalfWin_off_err_le`):** separates the irreducible static propagation asymmetry
`|(baseSplit - 1/2) * baseRtt|` from the excess RTT `max 0 (minRtt - exp(-κ) * baseRtt) / 2`! -/
theorem goodHalfWin_off_err_le (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (peer : H) {hw : HalfSyncWin ℝ}
    (hg : GoodHalfWin dep p knobs peer hw) (hobs : hw.hasObs = true) :
    let rs := ((unifiedWorld dep p).clock dep.sender).read
    let rh := ((unifiedWorld dep p).clock peer).read
    let sp := PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
    let bRtt := PathSample.baseRtt (extractHyper p.1) dep.sender peer
    ∃ s₁ a₄ : Time,
      rs s₁ = hw.tMinF ∧ rs a₄ = hw.tMinB
      ∧ |(hw.minF - hw.minB) / 2 - ((rh s₁ - rs s₁) + (rh a₄ - rs a₄)) / 2|
          ≤ |(sp - 1 / 2) * bRtt|
            + max 0 (hw.minRtt - Real.exp (-maxClockLogRate) * bRtt) / 2
            + (1 / 2) * hostPairClockRate dep p peer * |hw.tMinF - hw.tMinB| := by
  intro rs rh sp bRtt
  obtain ⟨hsum, _, _, ⟨s₁, a₂, h12, ht1, hminF⟩, ⟨s₃, a₄, h34, ht4, hminB⟩⟩ := hg hobs
  refine ⟨s₁, a₄, ht1, ht4, ?_⟩
  set DF := rh a₂ - rh s₁
  set DB := rh a₄ - rh s₃
  have hb_pos : 0 < bRtt := baseRtt_pos_sc (extractHyper p.1) dep.sender peer
  have hsp_pos : 0 < sp := PathSample.baseSplit_pos _ _ dep.sender peer
  have hsp_lt1 : sp < 1 := PathSample.baseSplit_lt_one _ _ dep.sender peer
  have hsp_sym : PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender = 1 - sp := by
    have h := baseSplit_add_symm_sc (extractHyper p.1) (extractDyn p.2) dep.sender peer
    linarith
  have hbr_sym : PathSample.baseRtt (extractHyper p.1) peer dep.sender = bRtt :=
    baseRtt_symm_sc (extractHyper p.1) peer dep.sender
  have hs12 : s₁ ≤ a₂ := by nlinarith
  have hs34 : s₃ ≤ a₄ := by rw [hsp_sym, hbr_sym] at h34; nlinarith
  have hDF_ge : Real.exp (-maxClockLogRate) * (sp * bRtt) ≤ DF := by
    have hlo := (unifiedWorld_clock_sub_bounds dep p peer hs12).1
    have hm : Real.exp (-maxClockLogRate) * (sp * bRtt) ≤ Real.exp (-maxClockLogRate) * (a₂ - s₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    exact hm.trans hlo
  have hDB_ge : Real.exp (-maxClockLogRate) * ((1 - sp) * bRtt) ≤ DB := by
    have hlo := (unifiedWorld_clock_sub_bounds dep p peer hs34).1
    rw [hsp_sym, hbr_sym] at h34
    have hm : Real.exp (-maxClockLogRate) * ((1 - sp) * bRtt) ≤ Real.exp (-maxClockLogRate) * (a₄ - s₃) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    exact hm.trans hlo
  set eM : ℝ := Real.exp (-maxClockLogRate)
  set dF : ℝ := DF - eM * (sp * bRtt)
  set dB : ℝ := DB - eM * ((1 - sp) * bRtt)
  have hdF : 0 ≤ dF := sub_nonneg.mpr hDF_ge
  have hdB : 0 ≤ dB := sub_nonneg.mpr hDB_ge
  have hF_eq : hw.minF = (rh s₁ - rs s₁) + DF := by dsimp only [DF]; linarith
  have hB_eq : hw.minB = -(rh a₄ - rs a₄) + DB := by dsimp only [DB]; linarith
  have hdiff_eq : (hw.minF - hw.minB) / 2 - ((rh s₁ - rs s₁) + (rh a₄ - rs a₄)) / 2
      = eM * ((sp - 1 / 2) * bRtt) + (dF - dB) / 2 := by dsimp only [dF, dB]; linarith
  have hsum_eq : dF + dB = hw.minF + hw.minB - eM * bRtt - ((rh s₁ - rs s₁) - (rh a₄ - rs a₄)) := by
    dsimp only [dF, dB]; linarith
  have hskew := unifiedWorld_clockOffset_sub_abs_le_pair dep p peer a₄ s₁
  have hskew' : |(rh s₁ - rs s₁) - (rh a₄ - rs a₄)|
      ≤ hostPairClockRate dep p peer * |hw.tMinF - hw.tMinB| := by
    simpa [rs, rh, ht1, ht4] using hskew
  have heM_le1 : eM ≤ 1 := Real.exp_le_one_iff.mpr (by unfold maxClockLogRate; norm_num)
  have heM_pos : 0 < eM := Real.exp_pos _
  have htri : |eM * ((sp - 1 / 2) * bRtt) + (dF - dB) / 2|
      ≤ eM * |(sp - 1 / 2) * bRtt| + |dF - dB| / 2 := by
    have h1 := abs_add_le (eM * ((sp - 1 / 2) * bRtt)) ((dF - dB) / 2)
    rw [abs_mul, abs_of_pos heM_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hdFB : |dF - dB| ≤ dF + dB := by rw [abs_le]; constructor <;> linarith
  have h1 : dF + dB ≤ max 0 (hw.minRtt - eM * bRtt) + |(rh s₁ - rs s₁) - (rh a₄ - rs a₄)| := by
    have hlo := (abs_le.mp (le_refl |(rh s₁ - rs s₁) - (rh a₄ - rs a₄)|)).1
    have hmax : hw.minRtt - eM * bRtt ≤ max 0 (hw.minRtt - eM * bRtt) := le_max_right _ _
    linarith
  have hasym : eM * |(sp - 1 / 2) * bRtt| ≤ |(sp - 1 / 2) * bRtt| :=
    mul_le_of_le_one_left (abs_nonneg _) heM_le1
  rw [hdiff_eq]; linarith

/-- Causal validity of an `AlgEdgeEst` stored at `dep.sender` for remote host `peer`. -/
def GoodEdgeEst (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (slopeCap : ℝ) (peer : H) (e : AlgEdgeEst ℝ) : Prop :=
  |e.slope| ≤ slopeCap
  ∧ 0 ≤ e.minRtt
  ∧ ∃ t_e : Time,
      ((unifiedWorld dep p).clock dep.sender).read t_e = e.refTime
      ∧ |(((unifiedWorld dep p).clock peer).read t_e
            - ((unifiedWorld dep p).clock dep.sender).read t_e) - e.off|
          ≤ |(PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer - 1 / 2)
              * PathSample.baseRtt (extractHyper p.1) dep.sender peer|
            + max 0 (e.minRtt - Real.exp (-maxClockLogRate)
                * PathSample.baseRtt (extractHyper p.1) dep.sender peer) / 2
            + (9 / 4) * hostPairClockRate dep p peer * knobs.syncWin
            + (3 / 2) * slopeCap * knobs.syncWin

theorem splitVarianceCap_real (a : ℝ) :
    splitVarianceCap a = (1 - 1 / Real.sqrt (1 + a * a / 2)) / 4 := by
  unfold splitVarianceCap
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num,
      show (sQ 4 1 : ℝ) = 4 by change ((4 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 4; norm_num]
  rfl

private theorem splitVarianceCap_one_pos : 0 < splitVarianceCap (1 : ℝ) := by
  rw [splitVarianceCap_real]
  have h : 1 < Real.sqrt (1 + 1 * 1 / 2) := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  exact div_pos (sub_pos.mpr ((div_lt_one (by linarith only [h])).mpr h)) (by norm_num)

private theorem admissionRadius_real (R : ℕ) (rate maxLat : ℝ) (w : EvalWeights ℝ) :
    admissionRadius R rate maxLat w =
      if 0 < staticPrice R w ∧ 0 < w.missed then
        min maxLat (Real.sqrt (w.missed * rate / (staticPrice R w * splitVarianceCap 1)) / 2)
      else maxLat := by
  unfold admissionRadius
  have lt (a : ℝ) : AlgScalar.lt s0 a = true ↔ 0 < a :=
    ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
  simp only [Bool.and_eq_true, lt]
  rw [show (sQ 2 1 : ℝ) = 2 by change ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 2; norm_num]
  rfl

omit [DecidableEq H] in
theorem tightParams_syncBudget_pos (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) :
    0 < (tightParamsOfDeployment dep lookahead c knobs).syncBudget := by
  change 0 < admissionRadius R dep.rate knobs.maxLat (EvalWeights.ofWeights c)
  rw [admissionRadius_real]
  split
  · next h =>
      exact lt_min hk.maxLat_pos (div_pos (Real.sqrt_pos.mpr
        (div_pos (mul_pos h.2 dep.rate_pos) (mul_pos h.1 splitVarianceCap_one_pos))) (by norm_num))
  · exact hk.maxLat_pos

omit [DecidableEq H] in
/-- The static price of the admitted RTT proxy is at most the price of
losing one stream. Actual propagation is bounded using the prior separately. -/
theorem tightParams_syncBudget_rms_sq_mul_le (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (hcm : 0 < c.missed) :
    staticPrice R (EvalWeights.ofWeights c) * splitVarianceCap (1 : ℝ) *
      (2 * (tightParamsOfDeployment dep lookahead c knobs).syncBudget) ^ 2 ≤
      (c.missed : ℝ) * dep.rate := by
  let w := EvalWeights.ofWeights c
  have hm : 0 < w.missed := hcm
  by_cases ha : 0 < staticPrice R w
  · have hcost := mul_pos ha splitVarianceCap_one_pos
    have hpos := tightParams_syncBudget_pos dep lookahead c hk
    change 0 < admissionRadius R dep.rate knobs.maxLat w at hpos
    change staticPrice R w * splitVarianceCap (1 : ℝ) *
      (2 * admissionRadius R dep.rate knobs.maxLat w) ^ 2 ≤ w.missed * dep.rate
    rw [admissionRadius_real, ite_eq_left ⟨ha, hm⟩] at hpos ⊢
    rw [mul_comm, ← le_div_iff₀ hcost, ← Real.le_sqrt (by positivity)
      (div_pos (mul_pos hm dep.rate_pos) hcost).le, mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact min_le_right _ _
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) splitVarianceCap_one_pos.le)
      (sq_nonneg _)).trans (mul_pos hm dep.rate_pos).le

/-- The sender compares the observed half RTT plus extrapolation movement
with its error budget. Dropping the latter gives a necessary RTT condition. -/
theorem rtt_le_of_sync_radius {rtt movement budget : ℝ}
    (h : AlgScalar.le (sAdd (sMul (sQ 1 2) rtt) (AlgScalar.abs movement)) budget = true) :
    rtt ≤ 2 * budget := by
  have hr : ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * rtt + |movement| ≤ budget :=
    of_decide_eq_true h
  norm_num at hr
  linarith only [hr, abs_nonneg movement]

/-- Causal validity of an `AlgSyncInfo` (in flight or stored at remote host `peer ≠ dep.sender`). -/
def GoodSyncInfo (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (peer : H) (info : AlgSyncInfo R ℝ) : Prop :=
  info.ready = true →
    let tp := tightParamsOfDeployment dep lookahead c knobs
    |info.slope| ≤ tp.syncSlopeCap
    ∧ ∃ t_i : Time,
        ((unifiedWorld dep p).clock dep.sender).read t_i = info.refTime
        ∧ ∃ rtt : ℝ, 0 ≤ rtt ∧ rtt ≤ 2 * tp.syncBudget
          ∧ |(((unifiedWorld dep p).clock peer).read t_i
                - ((unifiedWorld dep p).clock dep.sender).read t_i) - info.off|
              ≤ |(PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer - 1 / 2)
                  * PathSample.baseRtt (extractHyper p.1) dep.sender peer|
                + max 0 (rtt - Real.exp (-maxClockLogRate)
                    * PathSample.baseRtt (extractHyper p.1) dep.sender peer) / 2
                + hostPairClockRate dep p peer * ((9 / 4) * knobs.syncWin + tp.fenceAge)
                + tp.syncSlopeCap * ((3 / 2) * knobs.syncWin + tp.fenceAge)

private theorem goodEdgeEst_of_active (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (slopeCap : ℝ) (hcap : 0 ≤ slopeCap) (peer : H)
    {now : ℝ} {tNow : Time}
    (hnow : ((unifiedWorld dep p).clock dep.sender).read tNow = now)
    (act : HalfSyncWin ℝ) (sl : ℝ)
    (hga : GoodHalfWin dep p knobs peer act) (haobs : act.hasObs = true)
    (hf_le : act.tMinF ≤ now) (hf_age : now - act.tMinF ≤ (3 / 2) * knobs.syncWin)
    (hb_le : act.tMinB ≤ now) (hb_age : now - act.tMinB ≤ (3 / 2) * knobs.syncWin)
    (hsl : |sl| ≤ slopeCap) :
    GoodEdgeEst dep p knobs slopeCap peer
      ⟨(act.minF - act.minB) / 2 + sl * (now - (act.tMinF + act.tMinB) / 2),
       sl, now, max knobs.rttFloor act.minRtt⟩ := by
  obtain ⟨_, hr0, _, _, _⟩ := hga haobs
  obtain ⟨s1', a4', hs1', ha4', hoff_err⟩ := goodHalfWin_off_err_le dep p knobs peer hga haobs
  refine ⟨hsl, le_trans hr0 (le_max_right _ _), tNow, hnow, ?_⟩
  set rs := ((unifiedWorld dep p).clock dep.sender).read
  set rh := ((unifiedWorld dep p).clock peer).read
  set κp := hostPairClockRate dep p peer
  have hκp_nn : 0 ≤ κp := hostPairClockRate_nonneg dep p peer
  have hskew1 : |(rh tNow - rs tNow) - (rh s1' - rs s1')| ≤ κp * (now - act.tMinF) := by
    have h := unifiedWorld_clockOffset_sub_abs_le_pair dep p peer s1' tNow
    dsimp only at h
    change |(rh tNow - rs tNow) - (rh s1' - rs s1')| ≤ κp * |rs tNow - rs s1'| at h
    have hdiff : |rs tNow - rs s1'| = now - act.tMinF := by
      rw [hnow, hs1', abs_of_nonneg (sub_nonneg.mpr hf_le)]
    rwa [hdiff] at h
  have hskew4 : |(rh tNow - rs tNow) - (rh a4' - rs a4')| ≤ κp * (now - act.tMinB) := by
    have h := unifiedWorld_clockOffset_sub_abs_le_pair dep p peer a4' tNow
    dsimp only at h
    change |(rh tNow - rs tNow) - (rh a4' - rs a4')| ≤ κp * |rs tNow - rs a4'| at h
    have hdiff : |rs tNow - rs a4'| = now - act.tMinB := by
      rw [hnow, ha4', abs_of_nonneg (sub_nonneg.mpr hb_le)]
    rwa [hdiff] at h
  have hgap_fb : |act.tMinF - act.tMinB| ≤ (3 / 2) * knobs.syncWin := by
    rw [abs_le]; constructor <;> linarith
  have htcur_age : |now - (act.tMinF + act.tMinB) / 2| ≤ (3 / 2) * knobs.syncWin := by
    rw [abs_le]; constructor <;> linarith
  have hsl_mul : |sl * (now - (act.tMinF + act.tMinB) / 2)|
      ≤ (3 / 2) * slopeCap * knobs.syncWin := by
    rw [abs_mul]
    calc |sl| * |now - (act.tMinF + act.tMinB) / 2|
        ≤ slopeCap * ((3 / 2) * knobs.syncWin) :=
          mul_le_mul hsl htcur_age (abs_nonneg _) hcap
      _ = (3 / 2) * slopeCap * knobs.syncWin := by ring
  have htri : (rh tNow - rs tNow)
        - ((act.minF - act.minB) / 2 + sl * (now - (act.tMinF + act.tMinB) / 2))
      = (((rh tNow - rs tNow) - (rh s1' - rs s1'))
          + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2
        - ((act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2)
        - sl * (now - (act.tMinF + act.tMinB) / 2) := by ring
  have hmid_abs : |(((rh tNow - rs tNow) - (rh s1' - rs s1'))
        + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2|
      ≤ (3 / 2) * κp * knobs.syncWin := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := abs_add_le ((rh tNow - rs tNow) - (rh s1' - rs s1'))
      ((rh tNow - rs tNow) - (rh a4' - rs a4'))
    nlinarith
  have htri2 : |(rh tNow - rs tNow)
        - ((act.minF - act.minB) / 2 + sl * (now - (act.tMinF + act.tMinB) / 2))|
      ≤ |(((rh tNow - rs tNow) - (rh s1' - rs s1'))
          + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2|
        + |(act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2|
        + |sl * (now - (act.tMinF + act.tMinB) / 2)| := by
    rw [htri]
    calc |((((rh tNow - rs tNow) - (rh s1' - rs s1'))
              + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2
            - ((act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2))
          - sl * (now - (act.tMinF + act.tMinB) / 2)|
        ≤ |(((rh tNow - rs tNow) - (rh s1' - rs s1'))
              + ((rh tNow - rs tNow) - (rh a4' - rs a4'))) / 2
            - ((act.minF - act.minB) / 2 - ((rh s1' - rs s1') + (rh a4' - rs a4')) / 2)|
          + |sl * (now - (act.tMinF + act.tMinB) / 2)| := abs_sub _ _
      _ ≤ _ := add_le_add_left (abs_sub _ _) _
  have hrtt_le : max 0 (act.minRtt - Real.exp (-maxClockLogRate)
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer)
      ≤ max 0 (max knobs.rttFloor act.minRtt - Real.exp (-maxClockLogRate)
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer) :=
    max_le_max_left 0 (sub_le_sub_right (le_max_right _ _) _)
  nlinarith

private theorem goodEdgeEst_of_triple (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (slopeCap : ℝ) (hcap : 0 ≤ slopeCap) (peer : H)
    {now : ℝ} {tNow : Time}
    (hnow : ((unifiedWorld dep p).clock dep.sender).read tNow = now)
    (p2 p1 c1 freshW : HalfSyncWin ℝ)
    (hp1g : GoodHalfWin dep p knobs peer p1)
    (hc1g : GoodHalfWin dep p knobs peer c1)
    (hfg : GoodHalfWin dep p knobs peer freshW)
    (hfobs : freshW.hasObs = true)
    (hff1 : freshW.tMinF ≤ now) (hff2 : now - freshW.tMinF ≤ (3 / 2) * knobs.syncWin)
    (hfb1 : freshW.tMinB ≤ now) (hfb2 : now - freshW.tMinB ≤ (3 / 2) * knobs.syncWin) :
    let ageCap := sMul (sQ 3 2) knobs.syncWin
    let p1Fresh := p1.hasObs
      && AlgScalar.le p1.tMinF now && AlgScalar.le (sSub now p1.tMinF) ageCap
      && AlgScalar.le p1.tMinB now && AlgScalar.le (sSub now p1.tMinB) ageCap
    let useP12 := p1Fresh && p2.hasObs
    let c1Fresh := c1.hasObs
      && AlgScalar.le c1.tMinF now && AlgScalar.le (sSub now c1.tMinF) ageCap
      && AlgScalar.le c1.tMinB now && AlgScalar.le (sSub now c1.tMinB) ageCap
    let active := if useP12 then p1 else if c1Fresh then c1 else freshW
    let older := if useP12 then p2 else if p1Fresh then p1 else HalfSyncWin.empty
    let offCur := sMul (sQ 1 2) (sSub active.minF active.minB)
    let tCur := sMul (sQ 1 2) (sAdd active.tMinF active.tMinB)
    let slope :=
      if older.hasObs then
        let offPrev := sMul (sQ 1 2) (sSub older.minF older.minB)
        let tPrev := sMul (sQ 1 2) (sAdd older.tMinF older.tMinB)
        let dt := sSub tCur tPrev
        let minSpan := sMul (sQ 1 4) knobs.syncWin
        if AlgScalar.le minSpan dt then clampSymK slopeCap (sDiv (sSub offCur offPrev) dt) else s0
      else s0
    GoodEdgeEst dep p knobs slopeCap peer
      ⟨sAdd offCur (sMul slope (sSub now tCur)), slope, now, sMax knobs.rttFloor active.minRtt⟩ := by
  intro ageCap p1Fresh useP12 c1Fresh active older offCur tCur slope
  have hact_props : GoodHalfWin dep p knobs peer active ∧ active.hasObs = true
      ∧ active.tMinF ≤ now ∧ now - active.tMinF ≤ (3 / 2) * knobs.syncWin
      ∧ active.tMinB ≤ now ∧ now - active.tMinB ≤ (3 / 2) * knobs.syncWin := by
    dsimp only [active]
    by_cases hu : useP12 = true
    · simp only [hu, ↓reduceIte]
      dsimp only [useP12, p1Fresh] at hu
      simp only [Bool.and_eq_true] at hu
      obtain ⟨⟨⟨⟨⟨hobs, hf1⟩, hf2⟩, hb1⟩, hb2⟩, _⟩ := hu
      have hf1' : p1.tMinF ≤ now := of_decide_eq_true hf1
      have hb1' : p1.tMinB ≤ now := of_decide_eq_true hb1
      have hf2' : now - p1.tMinF ≤ (3 / 2) * knobs.syncWin := by
        have h : now - p1.tMinF ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
          of_decide_eq_true hf2
        linarith
      have hb2' : now - p1.tMinB ≤ (3 / 2) * knobs.syncWin := by
        have h : now - p1.tMinB ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
          of_decide_eq_true hb2
        linarith
      exact ⟨hp1g, hobs, hf1', hf2', hb1', hb2'⟩
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hc1f : c1Fresh = true
      · simp only [hc1f, ↓reduceIte]
        dsimp only [c1Fresh] at hc1f
        simp only [Bool.and_eq_true] at hc1f
        obtain ⟨⟨⟨⟨hobs, hf1⟩, hf2⟩, hb1⟩, hb2⟩ := hc1f
        have hf1' : c1.tMinF ≤ now := of_decide_eq_true hf1
        have hb1' : c1.tMinB ≤ now := of_decide_eq_true hb1
        have hf2' : now - c1.tMinF ≤ (3 / 2) * knobs.syncWin := by
          have h : now - c1.tMinF ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
            of_decide_eq_true hf2
          linarith
        have hb2' : now - c1.tMinB ≤ (3 / 2) * knobs.syncWin := by
          have h : now - c1.tMinB ≤ ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * knobs.syncWin :=
            of_decide_eq_true hb2
          linarith
        exact ⟨hc1g, hobs, hf1', hf2', hb1', hb2'⟩
      · simp only [Bool.eq_false_iff.mpr hc1f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hfg, hfobs, hff1, hff2, hfb1, hfb2⟩
  obtain ⟨hga, haobs, hf1, hf2, hb1, hb2⟩ := hact_props
  have hsl : |slope| ≤ slopeCap := by
    dsimp only [slope]
    split_ifs
    · exact clampSymK_abs_le hcap _
    · change |(0 : ℝ)| ≤ slopeCap; simpa only [abs_zero] using hcap
    · change |(0 : ℝ)| ≤ slopeCap; simpa only [abs_zero] using hcap
  have hoff_eq : sAdd offCur (sMul slope (sSub now tCur))
      = (active.minF - active.minB) / 2 + slope * (now - (active.tMinF + active.tMinB) / 2) := by
    dsimp only [offCur, tCur]
    change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * (active.minF - active.minB)
        + slope * (now - ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * (active.tMinF + active.tMinB)) = _
    ring
  have hmax_eq : sMax knobs.rttFloor active.minRtt = max knobs.rttFloor active.minRtt := rfl
  rw [hoff_eq, hmax_eq]
  exact goodEdgeEst_of_active dep p knobs slopeCap hcap peer hnow active slope hga haobs hf1 hf2
    hb1 hb2 hsl

/-- Helper: `updatePeerSync` preserves `GoodHalfWin` and emits a `GoodEdgeEst` whenever given a
causally valid 4-timestamp pong exchange `(s₁ < a₂, s₃ < a₄, a₄ ≤ t_now)`. -/
theorem updatePeerSync_good (dep : Deployment H R) (p : UnifiedSpace H R)
    {knobs : TightKnobs ℝ} (slopeCap : ℝ) (hcap : 0 ≤ slopeCap) (peer : H)
    {now t1 t2 t3 t4 : ℝ} {s₁ a₂ s₃ a₄ tNow : Time}
    (h12 : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂)
    (h34 : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄)
    (ht1 : ((unifiedWorld dep p).clock dep.sender).read s₁ = t1)
    (ht2 : ((unifiedWorld dep p).clock peer).read a₂ = t2)
    (ht3 : ((unifiedWorld dep p).clock peer).read s₃ = t3)
    (ht4 : ((unifiedWorld dep p).clock dep.sender).read a₄ = t4)
    (hnow : ((unifiedWorld dep p).clock dep.sender).read tNow = now)
    {ps : PeerSyncState ℝ}
    (hp2 : GoodHalfWin dep p knobs peer ps.prev2)
    (hp1 : GoodHalfWin dep p knobs peer ps.prev1)
    (hc : GoodHalfWin dep p knobs peer ps.cur) :
    let res := updatePeerSync knobs slopeCap now t1 t2 t3 t4 ps
    GoodHalfWin dep p knobs peer res.1.prev2
      ∧ GoodHalfWin dep p knobs peer res.1.prev1
      ∧ GoodHalfWin dep p knobs peer res.1.cur
      ∧ (∀ e, res.2 = some e → GoodEdgeEst dep p knobs slopeCap peer e ∧ e.refTime = now) := by
  unfold updatePeerSync
  dsimp only
  set replyLag : ℝ := sSub t3 t2
  set fwd : ℝ := sSub t2 t1
  set bwd : ℝ := sSub t4 t3
  set rtt : ℝ := sAdd fwd bwd
  set maxRtt : ℝ := sMul (sQ 2 1) knobs.maxLat
  have hfwd_eq : fwd = t2 - t1 := rfl
  have hbwd_eq : bwd = t4 - t3 := rfl
  have hrtt_eq : rtt = fwd + bwd := rfl
  by_cases hbad : (AlgScalar.lt replyLag s0 || AlgScalar.lt knobs.maxReplyLag replyLag
      || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
      || AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1)
      || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt) = true
  · simp only [hbad, ↓reduceIte]
    exact ⟨hp2, hp1, hc, fun _ h => by cases h⟩
  · have hbf : (AlgScalar.lt replyLag s0 || AlgScalar.lt knobs.maxReplyLag replyLag
        || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
        || AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1)
        || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt) = false := Bool.eq_false_iff.mpr hbad
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff] at hbf
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, ht14'⟩, ht4now'⟩, hnow_t1'⟩, hrtt0'⟩, hrttMax'⟩ := hbf
    have ht14 : t1 ≤ t4 := not_lt.mp fun h => by
      have : AlgScalar.lt t4 t1 = true := decide_eq_true h; rw [this] at ht14'; cases ht14'
    have ht4now : t4 ≤ now := not_lt.mp fun h => by
      have : AlgScalar.lt now t4 = true := decide_eq_true h; rw [this] at ht4now'; cases ht4now'
    have hnow_t1 : now - t1 ≤ (1 / 4) * knobs.syncWin := by
      have h1 : now - t1 ≤ ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) * knobs.syncWin := not_lt.mp fun h => by
        have : AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1) = true := decide_eq_true h
        rw [this] at hnow_t1'; cases hnow_t1'
      norm_num at h1; linarith
    have hrtt0 : 0 ≤ rtt := not_lt.mp fun h => by
      have : AlgScalar.lt rtt (s0 : ℝ) = true := decide_eq_true h
      rw [this] at hrtt0'; cases hrtt0'
    have hrttMax : rtt ≤ 2 * knobs.maxLat := by
      have h1 : rtt ≤ ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) * knobs.maxLat := not_lt.mp fun h => by
        have : AlgScalar.lt maxRtt rtt = true := decide_eq_true h
        rw [this] at hrttMax'; cases hrttMax'
      norm_num at h1; linarith
    set freshW : HalfSyncWin ℝ :=
      { hasObs := true, winStart := now, minF := fwd, tMinF := t1,
        minB := bwd, tMinB := t4, minRtt := rtt }
    have hfresh_good : GoodHalfWin dep p knobs peer freshW := fun _ =>
      ⟨hrtt_eq.symm.le, hrtt0, hrttMax,
        ⟨s₁, a₂, h12, ht1, by dsimp only [freshW]; rw [hfwd_eq, ht2, ht1]⟩,
        ⟨s₃, a₄, h34, ht4, by dsimp only [freshW]; rw [hbwd_eq, ht4, ht3]⟩⟩
    have hff1 : freshW.tMinF ≤ now := ht14.trans ht4now
    have hff2 : now - freshW.tMinF ≤ (3 / 2) * knobs.syncWin := by
      change now - t1 ≤ _; linarith
    have hfb1 : freshW.tMinB ≤ now := ht4now
    have hfb2 : now - freshW.tMinB ≤ (3 / 2) * knobs.syncWin := by
      change now - t4 ≤ _; linarith
    by_cases hrot : (!ps.cur.hasObs
        || AlgScalar.le (sAdd ps.cur.winStart (sMul (sQ 1 2) knobs.syncWin)) now) = true
    · simp only [hrot, ↓reduceIte]
      refine ⟨hp1, hc, hfresh_good, fun e he => ?_⟩
      injection he with heq; subst heq
      exact ⟨goodEdgeEst_of_triple dep p knobs slopeCap hcap peer hnow ps.prev1 ps.cur freshW freshW
        hc hfresh_good hfresh_good rfl hff1 hff2 hfb1 hfb2, rfl⟩
    · have hrf : (!ps.cur.hasObs
          || AlgScalar.le (sAdd ps.cur.winStart (sMul (sQ 1 2) knobs.syncWin)) now) = false :=
        Bool.eq_false_iff.mpr hrot
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.or_eq_false_iff] at hrf
      have hcur_obs : ps.cur.hasObs = true := by cases h : ps.cur.hasObs <;> simp_all
      set c := ps.cur
      set fp : ℝ × ℝ := if AlgScalar.lt fwd c.minF then (fwd, t1) else (c.minF, c.tMinF)
      set bp : ℝ × ℝ := if AlgScalar.lt bwd c.minB then (bwd, t4) else (c.minB, c.tMinB)
      set nr : ℝ := sMin c.minRtt rtt
      set c1 : HalfSyncWin ℝ :=
        { c with minF := fp.1, tMinF := fp.2, minB := bp.1, tMinB := bp.2, minRtt := nr }
      have hc1_good : GoodHalfWin dep p knobs peer c1 := fun _ => by
        obtain ⟨hsum, hr0, hrM, hF, hB⟩ := hc hcur_obs
        have hnf_le : fp.1 ≤ c.minF ∧ fp.1 ≤ fwd := by
          dsimp only [fp]; split_ifs with h
          · exact ⟨(of_decide_eq_true h).le, le_rfl⟩
          · exact ⟨le_rfl, not_lt.mp fun hlt => h (decide_eq_true hlt)⟩
        have hnb_le : bp.1 ≤ c.minB ∧ bp.1 ≤ bwd := by
          dsimp only [bp]; split_ifs with h
          · exact ⟨(of_decide_eq_true h).le, le_rfl⟩
          · exact ⟨le_rfl, not_lt.mp fun hlt => h (decide_eq_true hlt)⟩
        have hnr_eq : nr = min c.minRtt rtt := rfl
        dsimp only [c1]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hnr_eq]; exact le_min (by linarith) (by linarith)
        · rw [hnr_eq]; exact le_min hr0 hrtt0
        · rw [hnr_eq]; exact (min_le_right _ _).trans hrttMax
        · dsimp only [fp]; split_ifs
          · exact ⟨s₁, a₂, h12, ht1, by rw [hfwd_eq, ht2, ht1]⟩
          · exact hF
        · dsimp only [bp]; split_ifs
          · exact ⟨s₃, a₄, h34, ht4, by rw [hbwd_eq, ht4, ht3]⟩
          · exact hB
      refine ⟨hp2, hp1, hc1_good, fun e he => ?_⟩
      injection he with heq; subst heq
      exact ⟨goodEdgeEst_of_triple dep p knobs slopeCap hcap peer hnow ps.prev2 ps.prev1 c1 freshW
        hp1 hc1_good hfresh_good rfl hff1 hff2 hfb1 hfb2, rfl⟩

end DeterministicSyncGateInv

/-! ## Section 4: One-Way-Minimum Exponential & Half-Window Cox Concentration -/

section OneWayMinConcentration

/-- Exact survival probability of the minimum of `N` independent `unitExp` random variables:
`P (∀ i : Fin N, t < max 0 (X i ω)) = ofReal (exp (-N * t))` for all `t ≥ 0`. -/
theorem iIndep_unitExp_min_tail_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) unitExp P)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | ∀ i : Fin N, t < max 0 (X i ω)}
      = ENNReal.ofReal (Real.exp (-(N : ℝ) * t)) := by
  have hset : {ω | ∀ i : Fin N, t < max 0 (X i ω)}
      = ⋂ i ∈ (Finset.univ : Finset (Fin N)), (X i) ⁻¹' Set.Ioi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_imp_iff, Set.mem_preimage,
      Set.mem_Ioi]
    constructor
    · intro h i
      have hi := h i
      have hpos : 0 < X i ω := by
        by_contra hle; push Not at hle; rw [max_eq_left hle] at hi; linarith
      rwa [max_eq_right hpos.le] at hi
    · intro h i
      exact lt_of_lt_of_le (h i) (le_max_right _ _)
  rw [hset]
  have hinter := hind.measure_inter_preimage_eq_mul (S := Finset.univ)
    (sets := fun _ => Set.Ioi t) (fun _ _ => measurableSet_Ioi)
  rw [hinter]
  have hterm : ∀ i : Fin N, P ((X i) ⁻¹' Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
    intro i
    rw [← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable measurableSet_Ioi,
      (hlaw i).map_eq]
    exact unitExp_Ioi ht
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  congr 2; ring

private theorem measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable fun ω => S.inf' hS fun i => f i ω := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha ih =>
      by_cases hSe : S = ∅
      · subst hSe
        simpa using hf a (Finset.mem_insert_self a ∅)
      · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
        have heq : (fun ω => (insert a S).inf' hS fun i => f i ω)
            = fun ω => min (f a ω) (S.inf' hSne fun i => f i ω) := funext fun ω => by
          rw [Finset.inf'_insert]
        rw [heq]
        exact (hf a (Finset.mem_insert_self a S)).min
          (ih hSne fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Exact second-moment concentration of the minimum of `N ≥ 1` independent `unitExp` random
variables scaled by `s ≥ 0`:
`∫⁻ ω, ofReal ((s * min_i max 0 (X i ω)) ^ 2) ∂P ≤ ofReal (2 * s ^ 2 / N ^ 2)`. -/
theorem iIndep_unitExp_min_sq_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) unitExp P)
    (s : ℝ) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let mFn : Ω → ℝ := fun ω => Finset.univ.inf' hne fun i => max 0 (X i ω)
    ∫⁻ ω, ENNReal.ofReal ((s * mFn ω) ^ 2) ∂P
      ≤ ENNReal.ofReal (2 * s ^ 2 / (N : ℝ) ^ 2) := by
  intro hne mFn
  have hm_mFn : Measurable mFn :=
    measurable_finset_inf' Finset.univ hne (fun i ω => max 0 (X i ω))
      fun i _ => measurable_const.max (hm i)
  have hnn : 0 ≤ᵐ[P] mFn := Eventually.of_forall fun ω =>
    Finset.le_inf' hne _ fun i _ => le_max_left 0 (X i ω)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hscale : (fun ω => ENNReal.ofReal ((s * mFn ω) ^ 2))
      = fun ω => ENNReal.ofReal (s ^ 2) * ENNReal.ofReal ((mFn ω) ^ 2) := funext fun ω => by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
  rw [hscale, lintegral_const_mul _ (hm_mFn.pow_const 2).ennreal_ofReal]
  have hsq : (fun ω => ENNReal.ofReal ((mFn ω) ^ 2))
      = fun ω => ENNReal.ofReal (∫ u in (0 : ℝ)..mFn ω, 2 * u) := funext fun ω => by
    rw [intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  rw [hsq, lintegral_comp_eq_lintegral_meas_lt_mul (g := fun u => 2 * u) P hnn hm_mFn.aemeasurable
    (fun t _ => (continuous_const.mul continuous_id' : Continuous fun u : ℝ => 2 * u)
      |>.intervalIntegrable 0 t)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => by
      have hu' : (0 : ℝ) < u := hu; linarith))]
  have htail : ∀ u ∈ Set.Ioi (0 : ℝ),
      P {ω | u < mFn ω} * ENNReal.ofReal (2 * u)
        = ENNReal.ofReal (2 * (u * Real.exp (-(N : ℝ) * u))) := by
    intro u hu
    have hu' : (0 : ℝ) < u := hu
    have hset : {ω | u < mFn ω} = {ω | ∀ i : Fin N, u < max 0 (X i ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mFn, Finset.lt_inf'_iff, Finset.mem_univ, true_implies]
    rw [hset, iIndep_unitExp_min_tail_eq hind hlaw hu'.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring
  have hint_g : IntegrableOn (fun u : ℝ => u * Real.exp (-(N : ℝ) * u)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := (N : ℝ))
        (by norm_num) one_pos hNpos
  have hint : IntegrableOn (fun u : ℝ => 2 * (u * Real.exp (-(N : ℝ) * u))) (Set.Ioi 0) :=
    hint_g.const_mul 2
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ => 2 * (u * Real.exp (-(N : ℝ) * u)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu =>
      mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hu) (Real.exp_pos _).le))
  have hval : ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(N : ℝ) * u) = 1 / (N : ℝ) ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hNpos
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [e, Real.rpow_one, Real.rpow_two, Real.Gamma_two, mul_one, one_div_pow] at h
    simpa only [neg_mul] using h
  have hle : ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | u < mFn ω} * ENNReal.ofReal (2 * u)
      = ENNReal.ofReal (2 / (N : ℝ) ^ 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi htail,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn', integral_const_mul, hval]
    congr 1; ring
  rw [hle, ← ENNReal.ofReal_mul (sq_nonneg s)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

/-- Exact `1 / N` exponential tail of the minimum of `N` distinct-sequence `pktJitter` probes on
`UnifiedWorld` under `dynMeasure`. -/
theorem unified_pktJitter_min_tail_le (θ : HyperPaths H R) (i j : H) (t : Time)
    {N : ℕ} (qs : Fin N → ℕ) (hinj : Function.Injective qs)
    {x : ℝ} (hx : 0 ≤ x) :
    dynMeasure (H := H) (R := R)
      {ω | ∀ k : Fin N, x < PathSample.pktJitter θ (extractDyn ω) i j t (qs k)}
      = ENNReal.ofReal (Real.exp (-(N : ℝ) * x / pktJitterScale θ i j t)) := by
  set sc := pktJitterScale θ i j t
  have hsc : 0 < sc := pktJitterScale_pos θ i j t
  have hcoord_inj : Function.Injective (fun k : Fin N =>
      (DynCoord.pktJitExp (H := H) (R := R) i j (qs k))) := by
    intro a b hab
    injection hab with _ _ hq
    exact hinj hq
  have hind : iIndepFun (fun (k : Fin N) (ω : DynSpace H R) => ω (DynCoord.pktJitExp i j (qs k)))
      dynMeasure :=
    (iIndepFun_dynCoords_fp (H := H) (R := R)).precomp hcoord_inj
  have hlaw : ∀ k : Fin N, HasLaw (fun ω : DynSpace H R => ω (DynCoord.pktJitExp i j (qs k)))
      unitExp dynMeasure := fun k => hasLaw_dynCoord_fp (DynCoord.pktJitExp i j (qs k))
  have hset : {ω : DynSpace H R | ∀ k : Fin N,
        x < PathSample.pktJitter θ (extractDyn ω) i j t (qs k)}
      = {ω : DynSpace H R | ∀ k : Fin N,
        x / sc < max 0 (ω (DynCoord.pktJitExp i j (qs k)))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' fun k => ?_
    change x < sc * max 0 (ω (DynCoord.pktJitExp i j (qs k)))
      ↔ x / sc < max 0 (ω (DynCoord.pktJitExp i j (qs k)))
    rw [div_lt_iff₀ hsc, mul_comm]
  rw [hset, iIndep_unitExp_min_tail_eq hind hlaw (div_nonneg hx hsc.le)]
  congr 2; ring

/-- **Deterministic all-busy interval lemma (`backlog_pos_on_Icc_imp_work_ge`):**
if a tame, monotone cumulative-work process `X` has strictly positive queue `backlog X u > 0`
at every point `u ∈ [a, b]` (`a ≤ b`), then `backlog X a + (X b - X a) ≥ b - a`! -/
theorem backlog_pos_on_Icc_imp_work_ge {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    {a b : Time} (hab : a ≤ b) (hpos : ∀ u ∈ Set.Icc a b, 0 < backlog X u) :
    b - a ≤ backlog X a + (X b - X a) := by
  by_contra hlt
  push Not at hlt
  let f : Time → ℝ := fun u => a + backlog X a + (X u - X a)
  have hf_mono : Monotone f := fun u v huv => by dsimp only [f]; linarith [hXm huv]
  let S : Set Time := {u ∈ Set.Icc a b | f u ≤ u}
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, by dsimp only [f]; linarith⟩
  have hS_ne : S.Nonempty := ⟨b, hbS⟩
  have hS_bdd : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  set ustar : Time := sInf S
  have ha_le : a ≤ ustar := le_csInf hS_ne fun u hu => hu.1.1
  have hu_le_b : ustar ≤ b := csInf_le hS_bdd hbS
  have hf_ustar : f ustar ≤ ustar :=
    le_csInf hS_ne fun u hu => (hf_mono (csInf_le hS_bdd hu)).trans hu.2
  have hbk_le : backlog X ustar ≤ 0 := by
    refine (isBacklog_backlog hXt hXm ustar).2 ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s a with hsa | has
    · have h1 : X a - X s - (a - s) ≤ backlog X a :=
        (isBacklog_backlog hXt hXm a).1 ⟨s, hsa, rfl⟩
      dsimp only [f] at hf_ustar
      linarith
    · rcases eq_or_lt_of_le hs with rfl | hsu
      · linarith
      · have hs_not : s ∉ S := fun hm => not_lt_of_ge (csInf_le hS_bdd hm) hsu
        have hlt_fs : s < f s := by
          by_contra hle
          push Not at hle
          exact hs_not ⟨⟨has, hsu.le.trans hu_le_b⟩, hle⟩
        dsimp only [f] at hf_ustar hlt_fs
        linarith
  linarith [hpos ustar ⟨ha_le, hu_le_b⟩]

/-- Discrete-grid all-busy lemma: if `t : Fin (n + 1) → Time` is monotone and at every step `k`
either `t k.succ - t k.castSucc < backlog X (t k.castSucc)` or `X (t k.succ) = X (t k.castSucc)`
with `0 < backlog X (t k.succ)`, then `backlog X (t (Fin.last n)) + (t (Fin.last n) - t 0)
≤ backlog X (t 0) + (X (t (Fin.last n)) - X (t 0))`. In particular, if every grid point has
`δ < backlog X (t k)` and step spacing `t k.succ - t k.castSucc ≤ δ`, then
`t (Fin.last n) - t 0 ≤ backlog X (t 0) + (X (t (Fin.last n)) - X (t 0))`! -/
theorem backlog_gt_grid_imp_work_ge {X : Time → ℝ} (hXt : Tame X) (hXm : Monotone X)
    {n : ℕ} {t : Fin (n + 1) → Time} {δ : ℝ}
    (hstep : ∀ k : Fin n, t k.succ - t k.castSucc ≤ δ)
    (hgt : ∀ k : Fin (n + 1), δ < backlog X (t k)) :
    t (Fin.last n) - t 0 ≤ backlog X (t 0) + (X (t (Fin.last n)) - X (t 0)) := by
  let idle : Time → ℝ := fun u => backlog X u + u - X u
  have hidle_step : ∀ k : Fin n, idle (t k.succ) ≤ idle (t k.castSucc) := by
    intro k
    have hB0 := isBacklog_backlog hXt hXm (t k.castSucc)
    have hB1 := isBacklog_backlog hXt hXm (t k.succ)
    have hlt : t k.succ - t k.castSucc < backlog X (t k.castSucc) :=
      lt_of_le_of_lt (hstep k) (hgt k.castSucc)
    suffices h : backlog X (t k.succ)
        ≤ backlog X (t k.castSucc) + (X (t k.succ) - X (t k.castSucc))
          - (t k.succ - t k.castSucc) by
      dsimp only [idle]; linarith
    refine hB1.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s (t k.castSucc) with hsa | has
    · have h1 : X (t k.castSucc) - X s - (t k.castSucc - s) ≤ backlog X (t k.castSucc) :=
        hB0.1 ⟨s, hsa, rfl⟩
      linarith
    · have h1 : X (t k.castSucc) ≤ X s := hXm has
      linarith
  have hchain : ∀ m : ℕ, (hm : m ≤ n) → idle (t ⟨m, Nat.lt_succ_of_le hm⟩) ≤ idle (t 0) := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
        intro hm
        have h1 := hidle_step ⟨m, hm⟩
        have h2 := ih (Nat.le_of_succ_le hm)
        exact h1.trans h2
  have hlast : idle (t (Fin.last n)) ≤ idle (t 0) := hchain n le_rfl
  have hbn : 0 ≤ backlog X (t (Fin.last n)) :=
    (isBacklog_backlog hXt hXm (t (Fin.last n))).nonneg
  dsimp only [idle] at hlast
  linarith

/-- **Closed-form squared gauge-asymmetry moment under `dynMeasure`
(`unified_gaugeAsym_sq_lintegral_le`):**
for any fixed hyperparameters `θ` and distinct hosts `s ≠ h`, the irreducible static propagation
and NIC asymmetry `unifiedGaugeAsym θ ω s h` has exact `dynMeasure` second moment at most
`3 * ((splitSpread θ s h * baseRtt θ s h / 4) ^ 2 + (hostNicScale θ s / 16) ^ 2 + (hostNicScale θ h / 16) ^ 2)`. -/
def unifiedGaugeAsym [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R) (s h : H) : ℝ :=
  (PathSample.baseSplit θ ω s h - 1 / 2) * PathSample.baseRtt θ s h
    + (PathSample.txNicBase θ ω s - PathSample.rxNicBase θ ω s) / 2
    - (PathSample.txNicBase θ ω h - PathSample.rxNicBase θ ω h) / 2

private theorem abs_sigmoid_sub_half_le (x : ℝ) : |sigmoid x - 1 / 2| ≤ |x| / 4 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u => sigmoid u - 1 / 2) (sigmoid t * (1 - sigmoid t)) t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℝ) + Real.exp (-u)) (0 + Real.exp (-t) * (-1)) t :=
      (hasDerivAt_const t (1 : ℝ)).add hexp
    have hne : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
    have hinv : HasDerivAt (fun u : ℝ => (1 : ℝ) / (1 + Real.exp (-u)))
        ((0 * (1 + Real.exp (-t)) - 1 * (0 + Real.exp (-t) * (-1))) / (1 + Real.exp (-t)) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div h1 hne
    have hsub : HasDerivAt (fun u : ℝ => sigmoid u - 1 / 2)
        ((0 * (1 + Real.exp (-t)) - 1 * (0 + Real.exp (-t) * (-1))) / (1 + Real.exp (-t)) ^ 2 - 0) t := by
      have h0 := hinv.sub (hasDerivAt_const t (1 / 2 : ℝ))
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun u => by unfold sigmoid; simp [one_div])
    refine hsub.congr_deriv ?_
    unfold sigmoid
    field_simp [hne]
    ring
  have hbound : ∀ t : ℝ, ‖sigmoid t * (1 - sigmoid t)‖ ≤ 1 / 4 := fun t => by
    have h0 := sigmoid_pos t
    have h1 := sigmoid_lt_one t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0.le (by linarith))]
    nlinarith [sq_nonneg (sigmoid t - 1 / 2)]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbound t) convex_univ (Set.mem_univ 0)
    (Set.mem_univ x)
  have hs0 : sigmoid 0 = 1 / 2 := by unfold sigmoid; norm_num
  simpa [hs0, Real.norm_eq_abs, mul_comm, div_eq_mul_inv] using hmv

theorem unified_gaugeAsym_abs_le [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    {s h : H} (hne : s ≠ h) :
    |unifiedGaugeAsym θ ω s h|
      ≤ (PathSample.splitSpread θ s h * PathSample.baseRtt θ s h / 4)
          * |ω (DynCoord.pairSplitG (pairOf s h hne))|
        + (PathSample.hostNicScale θ s / 16) * |ω (DynCoord.hostNicSplitG s)|
        + (PathSample.hostNicScale θ h / 16) * |ω (DynCoord.hostNicSplitG h)| := by
  unfold unifiedGaugeAsym
  have hsp : |(PathSample.baseSplit θ ω s h - 1 / 2) * PathSample.baseRtt θ s h|
      ≤ (PathSample.splitSpread θ s h * PathSample.baseRtt θ s h / 4)
          * |ω (DynCoord.pairSplitG (pairOf s h hne))| := by
    rw [abs_mul, abs_of_pos (PathSample.baseRtt_pos θ s h)]
    unfold PathSample.baseSplit
    rw [dite_eq_right hne]; dsimp only
    have hsig : ∀ η : ℝ, |sigmoid η - 1 / 2| ≤ |η| / 4 := abs_sigmoid_sub_half_le
    have hneg : ∀ η : ℝ, |sigmoid (-η) - 1 / 2| ≤ |η| / 4 := fun η => by
      simpa [abs_neg] using abs_sigmoid_sub_half_le (-η)
    have h1 : |(if (GenerativeWorld.refOrientation H (pairOf s h hne)).1 = (s, h)
          then sigmoid (PathSample.splitSpread θ s h * ω (DynCoord.pairSplitG (pairOf s h hne)))
          else sigmoid (-(PathSample.splitSpread θ s h * ω (DynCoord.pairSplitG (pairOf s h hne)))))
          - 1 / 2|
        ≤ |PathSample.splitSpread θ s h * ω (DynCoord.pairSplitG (pairOf s h hne))| / 4 := by
      split_ifs
      · exact hsig _
      · exact hneg _
    rw [abs_mul, abs_of_pos (PathSample.splitSpread_pos θ s h)] at h1
    nlinarith [PathSample.baseRtt_pos θ s h]
  have hnic : ∀ u : H, |(PathSample.txNicBase θ ω u - PathSample.rxNicBase θ ω u) / 2|
      ≤ (PathSample.hostNicScale θ u / 16) * |ω (DynCoord.hostNicSplitG u)| := fun u => by
    unfold PathSample.txNicBase PathSample.rxNicBase
    have hsum := sigmoid_add_neg ((1 / 2) * ω (DynCoord.hostNicSplitG u))
    have hrew : ((1 / 2) * PathSample.hostNicScale θ u * sigmoid ((1 / 2) * ω (DynCoord.hostNicSplitG u))
          - (1 / 2) * PathSample.hostNicScale θ u * sigmoid (-(1 / 2) * ω (DynCoord.hostNicSplitG u))) / 2
        = (1 / 2) * PathSample.hostNicScale θ u
            * (sigmoid ((1 / 2) * ω (DynCoord.hostNicSplitG u)) - 1 / 2) := by
      have hn : -(1 / 2) * ω (DynCoord.hostNicSplitG u) = -((1 / 2) * ω (DynCoord.hostNicSplitG u)) := by ring
      rw [hn]
      have hneg_sig : sigmoid (-((1 / 2) * ω (DynCoord.hostNicSplitG u)))
          = 1 - sigmoid ((1 / 2) * ω (DynCoord.hostNicSplitG u)) := by linarith
      rw [hneg_sig]; ring
    have hnic_pos : 0 < PathSample.hostNicScale θ u := PathSample.logNorm_pos _ _ _
    rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos hnic_pos]
    have hs := abs_sigmoid_sub_half_le ((1 / 2) * ω (DynCoord.hostNicSplitG u))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hs
    nlinarith
  calc |(PathSample.baseSplit θ ω s h - 1 / 2) * PathSample.baseRtt θ s h
          + (PathSample.txNicBase θ ω s - PathSample.rxNicBase θ ω s) / 2
          - (PathSample.txNicBase θ ω h - PathSample.rxNicBase θ ω h) / 2|
      ≤ |(PathSample.baseSplit θ ω s h - 1 / 2) * PathSample.baseRtt θ s h
          + (PathSample.txNicBase θ ω s - PathSample.rxNicBase θ ω s) / 2|
        + |(PathSample.txNicBase θ ω h - PathSample.rxNicBase θ ω h) / 2| := abs_sub _ _
    _ ≤ |(PathSample.baseSplit θ ω s h - 1 / 2) * PathSample.baseRtt θ s h|
        + |(PathSample.txNicBase θ ω s - PathSample.rxNicBase θ ω s) / 2|
        + |(PathSample.txNicBase θ ω h - PathSample.rxNicBase θ ω h) / 2| :=
          add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := add_le_add (add_le_add hsp (hnic s)) (hnic h)

theorem unified_gaugeAsym_sq_lintegral_le [DecidableEq H] (θ : HyperPaths H R)
    {s h : H} (hne : s ≠ h) :
    ∫⁻ ω, ENNReal.ofReal ((unifiedGaugeAsym θ (extractDyn ω) s h) ^ 2)
        ∂(dynMeasure (H := H) (R := R))
      ≤ ENNReal.ofReal (3 * ((PathSample.splitSpread θ s h * PathSample.baseRtt θ s h / 4) ^ 2
          + (PathSample.hostNicScale θ s / 16) ^ 2 + (PathSample.hostNicScale θ h / 16) ^ 2)) := by
  let a : ℝ := PathSample.splitSpread θ s h * PathSample.baseRtt θ s h / 4
  let b : ℝ := PathSample.hostNicScale θ s / 16
  let c : ℝ := PathSample.hostNicScale θ h / 16
  let g1 : DynSpace H R → ℝ := fun ω => ω (DynCoord.pairSplitG (pairOf s h hne))
  let g2 : DynSpace H R → ℝ := fun ω => ω (DynCoord.hostNicSplitG s)
  let g3 : DynSpace H R → ℝ := fun ω => ω (DynCoord.hostNicSplitG h)
  have hpt : ∀ ω : DynSpace H R,
      ENNReal.ofReal ((unifiedGaugeAsym θ (extractDyn ω) s h) ^ 2)
        ≤ ENNReal.ofReal (3 * a ^ 2) * ENNReal.ofReal ((g1 ω) ^ 2)
          + ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal ((g2 ω) ^ 2)
          + ENNReal.ofReal (3 * c ^ 2) * ENNReal.ofReal ((g3 ω) ^ 2) := fun ω => by
    have habs := unified_gaugeAsym_abs_le θ (extractDyn ω) hne
    have hsq1 : (unifiedGaugeAsym θ (extractDyn ω) s h) ^ 2
        ≤ (a * |g1 ω| + b * |g2 ω| + c * |g3 ω|) ^ 2 := by
      rw [← sq_abs (unifiedGaugeAsym θ (extractDyn ω) s h)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs : (a * |g1 ω| + b * |g2 ω| + c * |g3 ω|) ^ 2
        ≤ 3 * a ^ 2 * (g1 ω) ^ 2 + 3 * b ^ 2 * (g2 ω) ^ 2 + 3 * c ^ 2 * (g3 ω) ^ 2 := by
      have h1 : 0 ≤ (a * |g1 ω| - b * |g2 ω|) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (b * |g2 ω| - c * |g3 ω|) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (c * |g3 ω| - a * |g1 ω|) ^ 2 := sq_nonneg _
      have hs1 : |g1 ω| ^ 2 = (g1 ω) ^ 2 := sq_abs _
      have hs2 : |g2 ω| ^ 2 = (g2 ω) ^ 2 := sq_abs _
      have hs3 : |g3 ω| ^ 2 = (g3 ω) ^ 2 := sq_abs _
      nlinarith
    have hsum := hsq1.trans hcs
    calc ENNReal.ofReal ((unifiedGaugeAsym θ (extractDyn ω) s h) ^ 2)
        ≤ ENNReal.ofReal ((3 * a ^ 2) * (g1 ω) ^ 2 + (3 * b ^ 2) * (g2 ω) ^ 2
            + (3 * c ^ 2) * (g3 ω) ^ 2) := ENNReal.ofReal_le_ofReal hsum
      _ = ENNReal.ofReal ((3 * a ^ 2) * (g1 ω) ^ 2) + ENNReal.ofReal ((3 * b ^ 2) * (g2 ω) ^ 2)
            + ENNReal.ofReal ((3 * c ^ 2) * (g3 ω) ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (3 * a ^ 2) * ENNReal.ofReal ((g1 ω) ^ 2)
            + ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal ((g2 ω) ^ 2)
            + ENNReal.ofReal (3 * c ^ 2) * ENNReal.ofReal ((g3 ω) ^ 2) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg a)),
            ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg b)),
            ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg c))]
  have hstd : ∀ (f : DynSpace H R → ℝ), Measurable f →
      HasLaw f (gaussianReal 0 1) (dynMeasure (H := H) (R := R)) →
      ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂(dynMeasure (H := H) (R := R)) = 1 := by
    intro f hfm hfl
    have hmap : ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂(dynMeasure (H := H) (R := R))
        = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) := by
      rw [← hfl.map_eq, lintegral_map (by fun_prop) hfm]
    rw [hmap]
    have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal 2 (μ := (0 : ℝ)) (v := 1)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg x)]
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral (by fun_prop : AEMeasurable id (gaussianReal 0 1))] at hvar
    simp only [integral_id_gaussianReal, id_eq, sub_zero, NNReal.coe_one] at hvar
    rw [hvar, ENNReal.ofReal_one]
  have hm1 : Measurable fun ω : DynSpace H R => ENNReal.ofReal ((g1 ω) ^ 2) :=
    ((measurable_pi_apply _).pow_const 2).ennreal_ofReal
  have hm2 : Measurable fun ω : DynSpace H R => ENNReal.ofReal ((g2 ω) ^ 2) :=
    ((measurable_pi_apply _).pow_const 2).ennreal_ofReal
  have hm3 : Measurable fun ω : DynSpace H R => ENNReal.ofReal ((g3 ω) ^ 2) :=
    ((measurable_pi_apply _).pow_const 2).ennreal_ofReal
  refine (lintegral_mono hpt).trans ?_
  have hadd1 := lintegral_add_left (μ := dynMeasure (H := H) (R := R))
    (f := fun ω => ENNReal.ofReal (3 * a ^ 2) * ENNReal.ofReal ((g1 ω) ^ 2)
      + ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal ((g2 ω) ^ 2))
    (g := fun ω => ENNReal.ofReal (3 * c ^ 2) * ENNReal.ofReal ((g3 ω) ^ 2))
    ((hm1.const_mul _).add (hm2.const_mul _))
  have hadd2 := lintegral_add_left (μ := dynMeasure (H := H) (R := R))
    (f := fun ω => ENNReal.ofReal (3 * a ^ 2) * ENNReal.ofReal ((g1 ω) ^ 2))
    (g := fun ω => ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal ((g2 ω) ^ 2))
    (hm1.const_mul _)
  change (∫⁻ ω, (ENNReal.ofReal (3 * a ^ 2) * ENNReal.ofReal ((g1 ω) ^ 2)
      + ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal ((g2 ω) ^ 2))
    + ENNReal.ofReal (3 * c ^ 2) * ENNReal.ofReal ((g3 ω) ^ 2) ∂dynMeasure) ≤ _
  rw [hadd1, hadd2,
    lintegral_const_mul _ hm1, lintegral_const_mul _ hm2, lintegral_const_mul _ hm3,
    hstd g1 (measurable_pi_apply _) (hasLaw_dynCoord_fp _),
    hstd g2 (measurable_pi_apply _) (hasLaw_dynCoord_fp _),
    hstd g3 (measurable_pi_apply _) (hasLaw_dynCoord_fp _),
    mul_one, mul_one, mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [a, b, c]; ring))

end OneWayMinConcentration

end Unisono.Solutions.Tight
