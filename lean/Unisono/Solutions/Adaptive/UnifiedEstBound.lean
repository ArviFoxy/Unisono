/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedAlgorithm
public import Unisono.Solutions.Optimal.ExactLaplacian

/-!
# Deterministic estimation error bounds for `UnifiedAlgorithm`

Proves sharp, self-contained accuracy guarantees for the three upgraded blind estimators of
`UnifiedAlgorithm` (zero leaked environment parameters):

1. **Order-statistics majority median lemma (`medianOf_mem_Icc_of_majority`):** if strictly more
   than half of a nonempty list lies in `[lo, hi]`, then `medianOf l ∈ [lo, hi]`.
2. **Drift-compensated joint slope + one-way-minimum edge estimator (`driftCompOneWayEst_error`):**
   for any relative clock skew `δ ∈ [-maxRelSkew, +maxRelSkew]`, parametric `slopeGridHalf : ℕ+`
   (half-step `Δ_s = maxRelSkew / (2 * slopeGridHalf)`), and regularization `0 ≤ α < 1 / 2`,
   maximizing `f(s) + b(s) - α W |s|` yields exact symbolic bounds:
   - relative slope error
     `|s* - δ| ≤ ((2 + α) / (1 / 2 - α)) * Δ_s + (2 / (1 / 2 - α)) * (ε_j + ε_w) / W`,
   - unbiased offset error (up to irreducible propagation asymmetry `(d_f0 - d_b0) / 2`)
     `≤ ((2 + α) / (1 / 2 - α)) * Δ_s * W + (2 / (1 / 2 - α) + 1 / 2) * (ε_j + ε_w)`,
   - non-collapsing positive RTT error
     `≤ (1 / (1 - 2 * α)) * ((2 + α) * Δ_s * W + 2 * (ε_j + ε_w))`.
3. **Pause-gated outlier-resistant device oscillator filter (`deviceFilter_error_of_acc`,
   `deviceFilterWithSlow_error`):** parametric in `slowMinAnchors` and `cbJitterTol`.
4. **Pure blind measured-RTT Graph-BLUE stability:** connects `blindBlueSolve` directly to
   `ExactLaplacian.exactGraphBlue` with positive measured-RTT edge weights.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Solutions.Adaptive Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Optimal.ExactLaplacian

/-! ## Section 1: Majority order-statistics lemma for `medianOf` -/

private theorem sortList_perm {K : Type} [LinearOrder K] (l : List K) :
    (sortList l).Perm l := by
  rw [sortList_eq]
  exact List.perm_insertionSort (· ≤ ·) l

private theorem sortList_sorted {K : Type} [LinearOrder K] (l : List K) :
    (sortList l).Pairwise (· ≤ ·) := by
  rw [sortList_eq]
  exact List.pairwise_insertionSort (· ≤ ·) l

/-- If strictly more than `l.length / 2` elements of `l` satisfy `x ≤ hi`, then `medianOf l ≤ hi`.
-/
theorem medianOf_le_of_majority {K : Type} [LinearOrder K] [Zero K] {l : List K} {hi : K}
    (hne : l ≠ []) (hmaj : l.length / 2 < (l.filter fun x => decide (x ≤ hi)).length) :
    medianOf l ≤ hi := by
  set s := sortList l
  have hperm : s.Perm l := sortList_perm l
  have hlen : s.length = l.length := hperm.length_eq
  have hsort : s.Pairwise (· ≤ ·) := sortList_sorted l
  have hidx : l.length / 2 < s.length := by
    rw [hlen]; exact Nat.div_lt_self (List.length_pos_iff.mpr hne) (by omega)
  have hmed : medianOf l = s[l.length / 2]'hidx := by
    unfold medianOf
    change s.getD (l.length / 2) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  rw [hmed]
  by_contra hgt
  have hlt : hi < s[l.length / 2]'hidx := not_le.mp hgt
  have hcnt_eq : (s.filter fun x => decide (x ≤ hi)).length
      = (l.filter fun x => decide (x ≤ hi)).length := (hperm.filter _).length_eq
  have htake : (s.filter fun x => decide (x ≤ hi)).length ≤ l.length / 2 := by
    have hsplit : s = s.take (l.length / 2) ++ s.drop (l.length / 2) :=
      (List.take_append_drop _ _).symm
    have hdrop_nil : (s.drop (l.length / 2)).filter (fun x => decide (x ≤ hi)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun y hy => ?_
      simp only [decide_eq_true_eq, not_le]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_drop]
      have hmid_le : s[l.length / 2]'hidx ≤ s[l.length / 2 + j]'(by
          rw [List.length_drop] at hj; omega) := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort (l.length / 2) (l.length / 2 + j) hidx
            (by rw [List.length_drop] at hj; omega) (by omega)
      exact lt_of_lt_of_le hlt hmid_le
    calc (s.filter fun x => decide (x ≤ hi)).length
        = ((s.take (l.length / 2) ++ s.drop (l.length / 2)).filter
            fun x => decide (x ≤ hi)).length := by
            conv_lhs => rw [hsplit]
      _ = ((s.take (l.length / 2)).filter fun x => decide (x ≤ hi)).length := by
            rw [List.filter_append, hdrop_nil, List.append_nil]
      _ ≤ (s.take (l.length / 2)).length := List.length_filter_le _ _
      _ ≤ l.length / 2 := List.length_take_le _ _
  omega

/-- If strictly more than `l.length / 2` elements of `l` satisfy `lo ≤ x`, then `lo ≤ medianOf l`.
-/
theorem le_medianOf_of_majority {K : Type} [LinearOrder K] [Zero K] {l : List K} {lo : K}
    (hne : l ≠ []) (hmaj : l.length / 2 < (l.filter fun x => decide (lo ≤ x)).length) :
    lo ≤ medianOf l := by
  set s := sortList l
  have hperm : s.Perm l := sortList_perm l
  have hlen : s.length = l.length := hperm.length_eq
  have hsort : s.Pairwise (· ≤ ·) := sortList_sorted l
  have hidx : l.length / 2 < s.length := by
    rw [hlen]; exact Nat.div_lt_self (List.length_pos_iff.mpr hne) (by omega)
  have hmed : medianOf l = s[l.length / 2]'hidx := by
    unfold medianOf
    change s.getD (l.length / 2) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  rw [hmed]
  by_contra hlt'
  have hlt : s[l.length / 2]'hidx < lo := not_le.mp hlt'
  have hcnt_eq : (s.filter fun x => decide (lo ≤ x)).length
      = (l.filter fun x => decide (lo ≤ x)).length := (hperm.filter _).length_eq
  have htake_nil : (s.take (l.length / 2 + 1)).filter (fun x => decide (lo ≤ x)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun y hy => ?_
    simp only [decide_eq_true_eq, not_le]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_take]
    have hj_le : j ≤ l.length / 2 := by
      have h1 := List.length_take_le (l.length / 2 + 1) s
      omega
    have hle : s[j]'(by omega) ≤ s[l.length / 2]'hidx := by
      rcases eq_or_lt_of_le hj_le with rfl | hjlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort j (l.length / 2) (by omega) hidx hjlt
    exact lt_of_le_of_lt hle hlt
  have hsplit : s = s.take (l.length / 2 + 1) ++ s.drop (l.length / 2 + 1) :=
    (List.take_append_drop _ _).symm
  have hcnt_le : (s.filter fun x => decide (lo ≤ x)).length ≤ s.length - (l.length / 2 + 1) := by
    calc (s.filter fun x => decide (lo ≤ x)).length
        = ((s.take (l.length / 2 + 1) ++ s.drop (l.length / 2 + 1)).filter
            fun x => decide (lo ≤ x)).length := by conv_lhs => rw [hsplit]
      _ = ((s.drop (l.length / 2 + 1)).filter fun x => decide (lo ≤ x)).length := by
            rw [List.filter_append, htake_nil, List.nil_append]
      _ ≤ (s.drop (l.length / 2 + 1)).length := List.length_filter_le _ _
      _ = s.length - (l.length / 2 + 1) := List.length_drop
  omega

/-- **Order-statistics majority interval lemma (`medianOf_mem_Icc_of_majority`):** if strictly more
than half of `l` lies in `[lo, hi]`, then `medianOf l ∈ [lo, hi]`. -/
theorem medianOf_mem_Icc_of_majority {K : Type} [LinearOrder K] [Zero K] {l : List K} {lo hi : K}
    (hne : l ≠ []) (hmaj : l.length / 2 < (l.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length) :
    lo ≤ medianOf l ∧ medianOf l ≤ hi := by
  have h1 : (l.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length
      ≤ (l.filter fun x => decide (lo ≤ x)).length :=
    (List.monotone_filter_right l fun x hx => by
      simp only [decide_eq_true_eq] at hx ⊢; exact hx.1).length_le
  have h2 : (l.filter fun x => decide (lo ≤ x ∧ x ≤ hi)).length
      ≤ (l.filter fun x => decide (x ≤ hi)).length :=
    (List.monotone_filter_right l fun x hx => by
      simp only [decide_eq_true_eq] at hx ⊢; exact hx.2).length_le
  exact ⟨le_medianOf_of_majority hne (lt_of_lt_of_le hmaj h1),
    medianOf_le_of_majority hne (lt_of_lt_of_le hmaj h2)⟩

/-! ## Section 2: Drift-compensated joint slope + one-way-minimum edge estimator -/

/-- Every true relative clock skew `δ ∈ [-maxRelSkew, +maxRelSkew]` lies within
`maxRelSkew / (2 * slopeGridHalf)` of a grid point in `slopeGrid slopeGridHalf`. -/
theorem exists_slopeGrid_close (slopeGridHalf : ℕ+) {δ : ℝ} (hδ : |δ| ≤ maxRelSkew) :
    ∃ s ∈ slopeGrid (K := ℝ) slopeGridHalf,
      |s - δ| ≤ maxRelSkew / (2 * ((slopeGridHalf : ℕ) : ℝ)) := by
  set M : ℕ := (slopeGridHalf : ℕ)
  have hM_pos : 0 < M := slopeGridHalf.pos
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hmax_pos : (0 : ℝ) < maxRelSkew := by unfold maxRelSkew; norm_num
  set k : ℤ := ⌊(M : ℝ) * (δ / maxRelSkew) + 1 / 2⌋
  have hratio_lo : (-1 : ℝ) ≤ δ / maxRelSkew := by
    rw [le_div_iff₀ hmax_pos]; linarith [(abs_le.mp hδ).1]
  have hratio_hi : δ / maxRelSkew ≤ 1 := by
    rw [div_le_iff₀ hmax_pos]; linarith [(abs_le.mp hδ).2]
  have hlo : -((M : ℤ)) ≤ k := by
    have h1 : ((-(M : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) * (δ / maxRelSkew) + 1 / 2 := by
      push_cast; nlinarith
    exact Int.le_floor.mpr h1
  have hhi : k ≤ (M : ℤ) := by
    have h1 : (M : ℝ) * (δ / maxRelSkew) + 1 / 2 < (((M : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; nlinarith
    have h2 : k < (M : ℤ) + 1 := Int.floor_lt.mpr h1
    omega
  set i : ℕ := (k + (M : ℤ)).toNat
  have hi_lt : i < 2 * M + 1 := by omega
  have hi_eq : ((i : ℤ) - (M : ℤ) : ℤ) = k := by omega
  refine ⟨maxRelSkew * (((i : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ), ?_, ?_⟩
  · simp only [slopeGrid, List.mem_map, List.mem_range, List.bind_eq_flatMap, List.mem_flatMap,
      pure, List.mem_singleton]
    exact ⟨(i : ℤ), ⟨i, hi_lt, rfl⟩, rfl⟩
  · rw [hi_eq]
    have hfl1 : (k : ℝ) ≤ (M : ℝ) * (δ / maxRelSkew) + 1 / 2 := Int.floor_le _
    have hfl2 : (M : ℝ) * (δ / maxRelSkew) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : maxRelSkew * (k : ℝ) / (M : ℝ) - δ
        = (maxRelSkew / (M : ℝ)) * ((k : ℝ) - (M : ℝ) * (δ / maxRelSkew)) := by
      field_simp [hMR_pos.ne', hmax_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (div_pos hmax_pos hMR_pos)]
    have hhalf : |(k : ℝ) - (M : ℝ) * (δ / maxRelSkew)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc (maxRelSkew / (M : ℝ)) * |(k : ℝ) - (M : ℝ) * (δ / maxRelSkew)|
        ≤ (maxRelSkew / (M : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hhalf (div_pos hmax_pos hMR_pos).le
      _ = maxRelSkew / (2 * (M : ℝ)) := by ring

private theorem bestSlopeCand_spec {cands : List (ℝ × ℝ × ℝ)} {b : ℝ × ℝ × ℝ}
    (hb : bestSlopeCand cands = some b) :
    b ∈ cands ∧ ∀ c ∈ cands, c.1 ≤ b.1 := by
  cases cands with
  | nil => simp [bestSlopeCand] at hb
  | cons x xs =>
      simp only [bestSlopeCand, Option.some.injEq] at hb
      have key : ∀ (l : List (ℝ × ℝ × ℝ)) (acc : ℝ × ℝ × ℝ),
          let r := l.foldl (fun best cur => if best.1 < cur.1 then cur else best) acc
          (r = acc ∨ r ∈ l) ∧ acc.1 ≤ r.1 ∧ ∀ c ∈ l, c.1 ≤ r.1 := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨Or.inl rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
        | cons y ys ih =>
            intro acc
            dsimp only [List.foldl_cons]
            set acc' := if acc.1 < y.1 then y else acc
            obtain ⟨hmem, hacc', hall⟩ := ih acc'
            have hle_acc : acc.1 ≤ acc'.1 := by
              dsimp only [acc']; split_ifs with h <;> linarith
            have hle_y : y.1 ≤ acc'.1 := by
              dsimp only [acc']; split_ifs with h <;> linarith
            refine ⟨?_, hle_acc.trans hacc', fun c hc => ?_⟩
            · rcases hmem with h | h
              · rw [h]; dsimp only [acc']; split_ifs
                · exact Or.inr List.mem_cons_self
                · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp hc with rfl | hcy
              · exact hle_y.trans hacc'
              · exact hall c hcy
      obtain ⟨hmem, hx, hxs⟩ := key xs x
      rw [hb] at hmem hx hxs
      refine ⟨?_, fun c hc => ?_⟩
      · rcases hmem with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hx
        · exact hxs c hc'

private theorem bestSlopeCandPen_spec {pen : ℝ} {xs : List (ℝ × ℝ × ℝ)} {b : ℝ × ℝ × ℝ}
    (hb : bestSlopeCandPen pen xs = some b) :
    b ∈ xs ∧ ∀ c ∈ xs, slopeCandScore pen c ≤ slopeCandScore pen b := by
  cases xs with
  | nil => simp [bestSlopeCandPen] at hb
  | cons x xs =>
      simp only [bestSlopeCandPen, Option.some.injEq] at hb
      have key : ∀ (l : List (ℝ × ℝ × ℝ)) (acc : ℝ × ℝ × ℝ),
          let r := l.foldl (fun best cur =>
            if slopeCandScore pen best < slopeCandScore pen cur then cur else best) acc
          (r = acc ∨ r ∈ l) ∧ slopeCandScore pen acc ≤ slopeCandScore pen r
            ∧ ∀ c ∈ l, slopeCandScore pen c ≤ slopeCandScore pen r := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨Or.inl rfl, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
        | cons y ys ih =>
            intro acc
            dsimp only [List.foldl_cons]
            set acc' := if slopeCandScore pen acc < slopeCandScore pen y then y else acc
            obtain ⟨hmem, hacc', hall⟩ := ih acc'
            have hle_acc : slopeCandScore pen acc ≤ slopeCandScore pen acc' := by
              dsimp only [acc']; split_ifs with h <;> linarith
            have hle_y : slopeCandScore pen y ≤ slopeCandScore pen acc' := by
              dsimp only [acc']; split_ifs with h <;> linarith
            refine ⟨?_, hle_acc.trans hacc', fun c hc => ?_⟩
            · rcases hmem with h | h
              · rw [h]; dsimp only [acc']; split_ifs
                · exact Or.inr List.mem_cons_self
                · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp hc with rfl | hcy
              · exact hle_y.trans hacc'
              · exact hall c hcy
      obtain ⟨hmem, hx, hxs⟩ := key xs x
      rw [hb] at hmem hx hxs
      refine ⟨?_, fun c hc => ?_⟩
      · rcases hmem with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hx
        · exact hxs c hc'

private theorem evalSlopeCand_spec {now s : ℝ} {recent : List (EdgeObs ℝ)}
    {rttEst offEst sEst : ℝ} (he : evalSlopeCand now recent s = some (rttEst, offEst, sEst)) :
    sEst = s ∧ ∃ fN bN, fN ∈ recent ∧ bN ∈ recent ∧ fN.sendTime ≤ now ∧ bN.recvTime ≤ now
      ∧ (∀ x ∈ recent, compFwdDelay now s fN ≤ compFwdDelay now s x)
      ∧ (∀ x ∈ recent, compBwdDelay now s bN ≤ compBwdDelay now s x)
      ∧ rttEst = compFwdDelay now s fN + compBwdDelay now s bN
      ∧ offEst = (compFwdDelay now s fN - compBwdDelay now s bN) / 2 := by
  unfold evalSlopeCand at he
  cases hf : recent.argmin (compFwdDelay now s) with
  | none => simp [hf] at he
  | some fN =>
      cases hb : recent.argmin (compBwdDelay now s) with
      | none => simp [hf, hb] at he
      | some bN =>
          dsimp only at he
          rw [hf, hb] at he
          dsimp only at he
          split_ifs at he with hle
          injection he with he'
          have h1 : rttEst = compFwdDelay now s fN + compBwdDelay now s bN :=
            (congrArg Prod.fst he').symm
          have h2 : offEst = (compFwdDelay now s fN - compBwdDelay now s bN) / 2 :=
            (congrArg (fun p => p.2.1) he').symm
          have h3 : sEst = s := (congrArg (fun p => p.2.2) he').symm
          exact ⟨h3, fN, bN, (List.argmin_eq_some_iff.mp hf).1,
            (List.argmin_eq_some_iff.mp hb).1, hle.1, hle.2,
            (List.argmin_eq_some_iff.mp hf).2.1, (List.argmin_eq_some_iff.mp hb).2.1, h1, h2⟩

private theorem evalSlopeCand_isSome {now s : ℝ} {recent : List (EdgeObs ℝ)}
    (hne : recent ≠ []) (hle : ∀ x ∈ recent, x.sendTime ≤ now ∧ x.recvTime ≤ now) :
    ∃ rttEst offEst, evalSlopeCand now recent s = some (rttEst, offEst, s) := by
  unfold evalSlopeCand
  cases hf : recent.argmin (compFwdDelay now s) with
  | none => exact absurd (List.argmin_eq_none.mp hf) hne
  | some fN =>
      cases hb : recent.argmin (compBwdDelay now s) with
      | none => exact absurd (List.argmin_eq_none.mp hb) hne
      | some bN =>
          have h1 := (hle fN (List.argmin_mem hf)).1
          have h2 := (hle bN (List.argmin_mem hb)).2
          simp [h1, h2]

/-- **Parametric deterministic accuracy of `driftCompOneWayEst` (`driftCompOneWayEst_error`):**
for arbitrary `slopeGridHalf knotEnds : ℕ+` and regularization `0 ≤ slopePenFrac < 1 / 2`, when the
recent window `[now - W, now]` contains at least two valid probes, all probe timestamps stay in
`[now - W, now]`, true offset is `off₀` with relative skew `δ ∈ [-maxRelSkew, +maxRelSkew]` and
wander error `≤ ε_w`, and quiet forward/backward probes (jitter `≤ ε_j`) appear in both the first
quarter `[now - W, now - 3 W / 4]` and last quarter `[now - W / 4, now]` of the window,
`driftCompOneWayEst` returns `some e` with exact symbolic error bounds in
`Δ_s = maxRelSkew / (2 * slopeGridHalf)`, `α = slopePenFrac`, `W`, `ε_j`, and `ε_w`. -/
theorem driftCompOneWayEst_error {slopeGridHalf knotEnds : ℕ+}
    {slopePenFrac maxReplyLag rttFloor now tCut W off₀ δ d_f0 d_b0 ε_j ε_w : ℝ}
    {xs : List (EdgeObs ℝ)}
    (hα0 : 0 ≤ slopePenFrac) (hα_lt : slopePenFrac < 1 / 2)
    (hW : W = now - tCut) (hWpos : 0 < W) (hδ : |δ| ≤ maxRelSkew)
    (hεj : 0 ≤ ε_j) (hεw : 0 ≤ ε_w)
    (hrecent_len : 2 ≤ ((validExchanges maxReplyLag xs).filter
      fun x => decide (tCut ≤ x.sendTime)).length)
    (hrecent_time : ∀ x ∈ (validExchanges maxReplyLag xs).filter
      fun x => decide (tCut ≤ x.sendTime),
      tCut ≤ x.sendTime ∧ x.sendTime ≤ now ∧ tCut ≤ x.recvTime ∧ x.recvTime ≤ now)
    (hlower : ∀ x ∈ (validExchanges maxReplyLag xs).filter
      fun x => decide (tCut ≤ x.sendTime),
      off₀ + δ * (x.sendTime - now) + d_f0 - ε_w ≤ x.replyRecvTime - x.sendTime
      ∧ -off₀ - δ * (x.recvTime - now) + d_b0 - ε_w ≤ x.recvTime - x.replySendTime)
    (hquietFL : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      x.sendTime ≤ now - 3 * W / 4
      ∧ x.replyRecvTime - x.sendTime ≤ off₀ + δ * (x.sendTime - now) + d_f0 + ε_j)
    (hquietFR : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      now - W / 4 ≤ x.sendTime
      ∧ x.replyRecvTime - x.sendTime ≤ off₀ + δ * (x.sendTime - now) + d_f0 + ε_j)
    (hquietBL : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      x.recvTime ≤ now - 3 * W / 4
      ∧ x.recvTime - x.replySendTime ≤ -off₀ - δ * (x.recvTime - now) + d_b0 + ε_j)
    (hquietBR : ∃ x ∈ (validExchanges maxReplyLag xs).filter fun x => decide (tCut ≤ x.sendTime),
      now - W / 4 ≤ x.recvTime
      ∧ x.recvTime - x.replySendTime ≤ -off₀ - δ * (x.recvTime - now) + d_b0 + ε_j) :
    let Δ_s := maxRelSkew / (2 * ((slopeGridHalf : ℕ) : ℝ))
    let β := 1 / 2 - slopePenFrac
    ∃ e, driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag rttFloor now tCut xs
        = some e
      ∧ e.refTime = now
      ∧ |e.slope - δ|
          ≤ ((2 + slopePenFrac) / β) * Δ_s + (2 / β) * (ε_j + ε_w) / W
      ∧ |e.off - (off₀ + (d_f0 - d_b0) / 2)|
          ≤ ((2 + slopePenFrac) / β) * Δ_s * W + (2 / β + 1 / 2) * (ε_j + ε_w)
      ∧ (rttFloor ≤ d_f0 + d_b0
            - (1 / (1 - 2 * slopePenFrac)) * ((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w)) →
          |e.minRtt - (d_f0 + d_b0)|
            ≤ (1 / (1 - 2 * slopePenFrac)) * ((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w)))
    := by
  intro Δ_s β
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have h12α_pos : 0 < 1 - 2 * slopePenFrac := by linarith
  have hΔ_nn : 0 ≤ Δ_s := by
    dsimp only [Δ_s]; unfold maxRelSkew; positivity
  set valid := validExchanges maxReplyLag xs
  set recent := valid.filter fun x => decide (tCut ≤ x.sendTime)
  have hrecent_ne : recent ≠ [] := by
    intro h; rw [h] at hrecent_len; simp at hrecent_len
  have hvalid_ne : valid ≠ [] := by
    intro h; apply hrecent_ne; simp [recent, h]
  obtain ⟨s₀, hs₀_mem, hs₀_close⟩ := exists_slopeGrid_close slopeGridHalf hδ
  have hle_now : ∀ x ∈ recent, x.sendTime ≤ now ∧ x.recvTime ≤ now :=
    fun x hx => ⟨(hrecent_time x hx).2.1, (hrecent_time x hx).2.2.2⟩
  obtain ⟨rtt₀, off₀', hcand₀⟩ := evalSlopeCand_isSome (s := s₀) hrecent_ne hle_now
  set allSlopes : List ℝ := slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds recent
  have hmem₀ : (rtt₀, off₀', s₀) ∈ allSlopes.filterMap (evalSlopeCand now recent) :=
    List.mem_filterMap.mpr ⟨s₀, List.mem_append_left _ hs₀_mem, hcand₀⟩
  have hcands_ne : allSlopes.filterMap (evalSlopeCand now recent) ≠ [] :=
    List.ne_nil_of_mem hmem₀
  set pen : ℝ := slopePenFrac * max 0 (now - tCut)
  have hpen_eq : pen = slopePenFrac * W := by
    dsimp only [pen]; rw [← hW, max_eq_right hWpos.le]
  cases hbest_v : valid.argmin EdgeObs.rtt with
  | none => exact absurd (List.argmin_eq_none.mp hbest_v) hvalid_ne
  | some best =>
      cases hrec_match : recent with
      | nil => exact absurd hrec_match hrecent_ne
      | cons r₁ rest =>
          cases rest with
          | nil => rw [hrec_match] at hrecent_len; simp at hrecent_len
          | cons r₂ rest2 =>
              cases hbc : bestSlopeCandPen pen
                  (allSlopes.filterMap (evalSlopeCand now recent)) with
              | none =>
                  cases hcm : allSlopes.filterMap (evalSlopeCand now recent) with
                  | nil => exact absurd hcm hcands_ne
                  | cons _ _ => rw [hcm] at hbc; simp [bestSlopeCandPen] at hbc
              | some b =>
                  rcases b with ⟨rttStar, offStar, sStar⟩
                  have hret : driftCompOneWayEst slopeGridHalf knotEnds slopePenFrac maxReplyLag
                      rttFloor now tCut xs = some ⟨offStar, sStar, now, max rttFloor rttStar⟩ := by
                    unfold driftCompOneWayEst
                    dsimp only
                    rw [show validExchanges maxReplyLag xs = valid from rfl, hbest_v]
                    dsimp only
                    rw [show valid.filter (fun x => decide (tCut ≤ x.sendTime)) = recent from rfl,
                      hrec_match]
                    dsimp only
                    rw [← hrec_match]
                    rw [show bestSlopeCandPen (slopePenFrac * max 0 (now - tCut))
                        (List.filterMap (evalSlopeCand now recent)
                          (slopeGrid slopeGridHalf ++ pairSlopeKnots knotEnds recent))
                      = some (rttStar, offStar, sStar) from hbc]
                  obtain ⟨hstar_mem, hstar_max⟩ := bestSlopeCandPen_spec hbc
                  obtain ⟨s', -, hcandStar⟩ := List.mem_filterMap.mp hstar_mem
                  obtain ⟨rfl, fN, bN, hfN, hbN, -, -, hfN_min, hbN_min, hrttStar, hoffStar⟩ :=
                    evalSlopeCand_spec hcandStar
                  obtain ⟨-, f₀, b₀, hf₀, hb₀, -, -, -, -, hrtt₀, -⟩ := evalSlopeCand_spec hcand₀
                  have hscore_ge : slopeCandScore pen (rtt₀, off₀', s₀)
                      ≤ slopeCandScore pen (rttStar, offStar, sStar) :=
                    hstar_max (rtt₀, off₀', s₀) hmem₀
                  have hscore_abs : ∀ r o s : ℝ, slopeCandScore pen (r, o, s) = r - pen * |s| := by
                    intro r o s; unfold slopeCandScore; dsimp only
                    by_cases h0 : 0 ≤ s
                    · simp only [h0, ↓reduceIte, abs_of_nonneg h0]
                    · simp only [h0, ↓reduceIte, abs_of_neg (not_le.mp h0)]
                  rw [hscore_abs, hscore_abs, hpen_eq] at hscore_ge
                  have htri : |s₀| - |sStar| ≤ |sStar - δ| + |s₀ - δ| := by
                    have h1 : |s₀| - |sStar| ≤ |s₀ - sStar| := abs_sub_abs_le_abs_sub s₀ sStar
                    have h2 : |s₀ - sStar| ≤ |sStar - δ| + |s₀ - δ| := by
                      have hrew : s₀ - sStar = (s₀ - δ) - (sStar - δ) := by ring
                      rw [hrew]; linarith [abs_sub (s₀ - δ) (sStar - δ)]
                    linarith
                  have hrtt_ge : rtt₀ - slopePenFrac * W * (|sStar - δ| + Δ_s) ≤ rttStar := by
                    have hαW : 0 ≤ slopePenFrac * W := mul_nonneg hα0 hWpos.le
                    nlinarith [hscore_ge, htri, hs₀_close, hαW]
                  -- Step 1: Lower bound `rtt₀ ≥ d_f0 + d_b0 - 2 * Δ_s * W - 2 * ε_w`.
                  have hf₀_lo : off₀ + d_f0 - Δ_s * W - ε_w ≤ compFwdDelay now s₀ f₀ := by
                    have h1 := (hlower f₀ hf₀).1
                    have ht := hrecent_time f₀ hf₀
                    have habs : |(δ - s₀) * (f₀.sendTime - now)| ≤ Δ_s * W := by
                      rw [abs_mul, abs_sub_comm]
                      have hdt : |f₀.sendTime - now| ≤ W := by
                        rw [abs_le]; constructor <;> linarith
                      exact mul_le_mul hs₀_close hdt (abs_nonneg _) hΔ_nn
                    have hlow := (abs_le.mp habs).1
                    unfold compFwdDelay; linarith
                  have hb₀_lo : -off₀ + d_b0 - Δ_s * W - ε_w ≤ compBwdDelay now s₀ b₀ := by
                    have h1 := (hlower b₀ hb₀).2
                    have ht := hrecent_time b₀ hb₀
                    have habs : |(δ - s₀) * (b₀.recvTime - now)| ≤ Δ_s * W := by
                      rw [abs_mul, abs_sub_comm]
                      have hdt : |b₀.recvTime - now| ≤ W := by
                        rw [abs_le]; constructor <;> linarith
                      exact mul_le_mul hs₀_close hdt (abs_nonneg _) hΔ_nn
                    have hhi := (abs_le.mp habs).2
                    unfold compBwdDelay; linarith
                  have hrtt₀_lo : d_f0 + d_b0 - 2 * Δ_s * W - 2 * ε_w ≤ rtt₀ := by linarith
                  -- Step 2: Upper bound `rttStar ≤ d_f0 + d_b0 - (W / 2) * |sStar - δ| + 2 * ε_j`.
                  obtain ⟨xFL, hxFL, hxFL_t, hxFL_q⟩ := hquietFL
                  obtain ⟨xFR, hxFR, hxFR_t, hxFR_q⟩ := hquietFR
                  obtain ⟨xBL, hxBL, hxBL_t, hxBL_q⟩ := hquietBL
                  obtain ⟨xBR, hxBR, hxBR_t, hxBR_q⟩ := hquietBR
                  have hf_xFL : compFwdDelay now sStar fN
                      ≤ off₀ + (δ - sStar) * (xFL.sendTime - now) + d_f0 + ε_j := by
                    have h1 := hfN_min xFL hxFL
                    unfold compFwdDelay at h1 ⊢; linarith
                  have hf_xFR : compFwdDelay now sStar fN
                      ≤ off₀ + (δ - sStar) * (xFR.sendTime - now) + d_f0 + ε_j := by
                    have h1 := hfN_min xFR hxFR
                    unfold compFwdDelay at h1 ⊢; linarith
                  have hb_xBL : compBwdDelay now sStar bN
                      ≤ -off₀ - (δ - sStar) * (xBL.recvTime - now) + d_b0 + ε_j := by
                    have h1 := hbN_min xBL hxBL
                    unfold compBwdDelay at h1 ⊢; linarith
                  have hb_xBR : compBwdDelay now sStar bN
                      ≤ -off₀ - (δ - sStar) * (xBR.recvTime - now) + d_b0 + ε_j := by
                    have h1 := hbN_min xBR hxBR
                    unfold compBwdDelay at h1 ⊢; linarith
                  have hrttStar_hi : rttStar ≤ d_f0 + d_b0 - (W / 2) * |sStar - δ| + 2 * ε_j := by
                    rcases le_total sStar δ with hle_s | hle_s
                    · have habs : |sStar - δ| = δ - sStar := by
                        rw [abs_of_nonpos (by linarith)]; ring
                      rw [habs]
                      have hdiff : 0 ≤ δ - sStar := by linarith
                      have ht1 : xFL.sendTime - now ≤ -(3 * W / 4) := by linarith
                      have ht2 : -(W / 4) ≤ xBR.recvTime - now := by linarith
                      have hmul : (δ - sStar) * (xFL.sendTime - now)
                          - (δ - sStar) * (xBR.recvTime - now) ≤ -(W / 2) * (δ - sStar) := by
                        nlinarith
                      linarith
                    · have habs : |sStar - δ| = sStar - δ := abs_of_nonneg (by linarith)
                      rw [habs]
                      have hdiff : 0 ≤ sStar - δ := by linarith
                      have ht1 : -(W / 4) ≤ xFR.sendTime - now := by linarith
                      have ht2 : xBL.recvTime - now ≤ -(3 * W / 4) := by linarith
                      have hmul : (δ - sStar) * (xFR.sendTime - now)
                          - (δ - sStar) * (xBL.recvTime - now) ≤ -(W / 2) * (sStar - δ) := by
                        nlinarith
                      linarith
                  -- Step 3: Deduce exact symbolic slope, offset, and RTT bounds!
                  have hβW : β * (|sStar - δ| * W)
                      ≤ (2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w) := by
                    dsimp only [β]; linarith
                  have hslope_mul : |sStar - δ| * W
                      ≤ ((2 + slopePenFrac) / β) * Δ_s * W + (2 / β) * (ε_j + ε_w) := by
                    have hdiv := (le_div_iff₀' hβ_pos).mpr hβW
                    calc |sStar - δ| * W
                        ≤ ((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w)) / β := hdiv
                      _ = ((2 + slopePenFrac) / β) * Δ_s * W + (2 / β) * (ε_j + ε_w) := by
                          field_simp [hβ_pos.ne']
                  have hslope : |sStar - δ|
                      ≤ ((2 + slopePenFrac) / β) * Δ_s + (2 / β) * (ε_j + ε_w) / W := by
                    have hdiv := (le_div_iff₀ hWpos).mpr hslope_mul
                    calc |sStar - δ|
                        ≤ (((2 + slopePenFrac) / β) * Δ_s * W + (2 / β) * (ε_j + ε_w)) / W := hdiv
                      _ = ((2 + slopePenFrac) / β) * Δ_s + (2 / β) * (ε_j + ε_w) / W := by
                          field_simp [hWpos.ne']
                  set rttErr : ℝ :=
                    (1 / (1 - 2 * slopePenFrac)) * ((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w))
                  have hrttStar_lo : d_f0 + d_b0 - rttErr ≤ rttStar := by
                    have hmul_α : slopePenFrac * (|sStar - δ| * W)
                        ≤ slopePenFrac * (((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w)) / β) :=
                      mul_le_mul_of_nonneg_left ((le_div_iff₀' hβ_pos).mpr hβW) hα0
                    have hid : ((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w))
                        + slopePenFrac * (((2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w)) / β)
                        = rttErr := by
                      dsimp only [rttErr, β]
                      field_simp [hβ_pos.ne', h12α_pos.ne']; ring
                    linarith
                  -- Lower and upper bounds on `fN` and `bN` at `sStar`:
                  have hfStar_lo : off₀ + d_f0 - |sStar - δ| * W - ε_w
                      ≤ compFwdDelay now sStar fN := by
                    have h1 := (hlower fN hfN).1
                    have ht := hrecent_time fN hfN
                    have hdt : |fN.sendTime - now| ≤ W := by
                      rw [abs_le]; constructor <;> linarith
                    have habs : |(δ - sStar) * (fN.sendTime - now)| ≤ |sStar - δ| * W := by
                      rw [abs_mul, abs_sub_comm]
                      exact mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                    have hlow := (abs_le.mp habs).1
                    unfold compFwdDelay; linarith
                  have hbStar_lo : -off₀ + d_b0 - |sStar - δ| * W - ε_w
                      ≤ compBwdDelay now sStar bN := by
                    have h1 := (hlower bN hbN).2
                    have ht := hrecent_time bN hbN
                    have hdt : |bN.recvTime - now| ≤ W := by
                      rw [abs_le]; constructor <;> linarith
                    have habs : |(δ - sStar) * (bN.recvTime - now)| ≤ |sStar - δ| * W := by
                      rw [abs_mul, abs_sub_comm]
                      exact mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                    have hhi := (abs_le.mp habs).2
                    unfold compBwdDelay; linarith
                  have hfStar_hi : compFwdDelay now sStar fN
                      ≤ off₀ + d_f0 + |sStar - δ| * W + ε_j := by
                    have ht := hrecent_time xFR hxFR
                    have hdt : |xFR.sendTime - now| ≤ W := by
                      rw [abs_le]; constructor <;> linarith
                    have habs : |(δ - sStar) * (xFR.sendTime - now)| ≤ |sStar - δ| * W := by
                      rw [abs_mul, abs_sub_comm]
                      exact mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                    have hhi := (abs_le.mp habs).2
                    linarith
                  have hbStar_hi : compBwdDelay now sStar bN
                      ≤ -off₀ + d_b0 + |sStar - δ| * W + ε_j := by
                    have ht := hrecent_time xBR hxBR
                    have hdt : |xBR.recvTime - now| ≤ W := by
                      rw [abs_le]; constructor <;> linarith
                    have habs : |(δ - sStar) * (xBR.recvTime - now)| ≤ |sStar - δ| * W := by
                      rw [abs_mul, abs_sub_comm]
                      exact mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                    have hlo := (abs_le.mp habs).1
                    linarith
                  have hoff : |offStar - (off₀ + (d_f0 - d_b0) / 2)|
                      ≤ ((2 + slopePenFrac) / β) * Δ_s * W + (2 / β + 1 / 2) * (ε_j + ε_w) := by
                    rw [hoffStar, abs_le]
                    constructor <;> linarith
                  refine ⟨⟨offStar, sStar, now, max rttFloor rttStar⟩, hret, rfl, hslope, hoff,
                    fun hrttF => ?_⟩
                  have hmax_eq : max rttFloor rttStar = rttStar := max_eq_right (by linarith)
                  rw [hmax_eq, abs_le]
                  have hnn : 0 ≤ (W / 2) * |sStar - δ| := by positivity
                  have h1_le_inv : (1 : ℝ) ≤ 1 / (1 - 2 * slopePenFrac) := by
                    rw [le_div_iff₀ h12α_pos]; linarith
                  have h2ej_le : 2 * ε_j ≤ rttErr := by
                    have hbase : 2 * ε_j ≤ (2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w) := by
                      have : 0 ≤ (2 + slopePenFrac) * Δ_s * W := by positivity
                      linarith
                    have hmul := mul_le_mul_of_nonneg_right h1_le_inv
                      (show 0 ≤ (2 + slopePenFrac) * Δ_s * W + 2 * (ε_j + ε_w) by positivity)
                    dsimp only [rttErr]; linarith
                  constructor <;> linarith

/-! ## Section 3: Audio-device oscillator skew + origin filter accuracy -/

/-- Clamping to `[-maxRelSkew, maxRelSkew]` cannot move away from any true skew
`δ ∈ [-maxRelSkew, maxRelSkew]`. -/
theorem abs_clampSkew_sub_le {δ s : ℝ} (hδ : |δ| ≤ maxRelSkew) :
    |clampSkew s - δ| ≤ |s - δ| := by
  unfold clampSkew
  obtain ⟨hlo, hhi⟩ := abs_le.mp hδ
  rw [abs_le]
  rcases le_total s (-maxRelSkew) with h1 | h1
  · have hmin : min maxRelSkew s = s := min_eq_right (by unfold maxRelSkew at *; linarith)
    rw [hmin, max_eq_left h1]
    have hab : |s - δ| = δ - s := by rw [abs_of_nonpos (by linarith)]; ring
    rw [hab]; constructor <;> linarith
  · rcases le_total s maxRelSkew with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
      exact abs_le.mp le_rfl
    · rw [min_eq_left h2, max_eq_right (by unfold maxRelSkew at *; linarith)]
      have hab : |s - δ| = s - δ := abs_of_nonneg (by linarith)
      rw [hab]; constructor <;> linarith

/-- **Sharp deterministic accuracy of `deviceFilter` (`deviceFilter_error_of_acc`):**
on an accepted window `acc` of `m ≥ 2` strictly increasing `(block, residual)` entries spanning at
most `span` blocks with half-window separation `≥ gapMin > 0`, if strictly fewer than `m / 4`
blocks are gross outliers and every clean block has residual error `≤ ε_r` around the true linear
device-vs-host trajectory `orig_true + δ_dev * ((b - bRef) * D)` (`|δ_dev| ≤ maxRelSkew`), then:
1. `|devSlope - δ_dev| ≤ 2 * ε_r / (gapMin * D)`, and
2. `|origin - orig_true| ≤ (1 + 2 * span / gapMin) * ε_r`. -/
theorem deviceFilter_error_of_acc {D orig_true δ_dev ε_r : ℝ} {gapMin span : ℕ}
    {acc : List (ℕ × ℝ)} {bRef : ℕ}
    (hD : 0 < D) (hgap : 0 < gapMin) (hε : 0 ≤ ε_r) (hδ : |δ_dev| ≤ maxRelSkew)
    (hlen : 2 ≤ acc.length)
    (hsep : ∀ p ∈ (acc.take (acc.length / 2)).zip (acc.drop (acc.length - acc.length / 2)),
      p.1.1 + gapMin ≤ p.2.1)
    (hspan : ∀ x ∈ acc, |((x.1 : ℝ) - (bRef : ℝ))| ≤ (span : ℝ))
    (hout : (acc.filter fun x =>
      !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r)).length
      < (acc.length / 2) / 2 + 1 ∧
      2 * (acc.filter fun x =>
        !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r)).length
        < acc.length / 2) :
    let slopes := halfWindowSlopes D acc
    let slope := if slopes.isEmpty then 0 else medianOf slopes
    let origs := acc.map fun (b, r) => r - slope * (((b : ℝ) - (bRef : ℝ)) * D)
    |slope - δ_dev| ≤ 2 * ε_r / ((gapMin : ℝ) * D)
      ∧ |medianOf origs - orig_true| ≤ (1 + 2 * (span : ℝ) / (gapMin : ℝ)) * ε_r := by
  intro slopes slope origs
  set half := acc.length / 2
  set left := acc.take half
  set right := acc.drop (acc.length - half)
  set pairs := left.zip right
  have hhalf_pos : 0 < half := by omega
  have hleft_len : left.length = half := List.length_take_of_le (Nat.div_le_self _ _)
  have hright_len : right.length = half := by
    rw [List.length_drop]; omega
  have hpairs_len : pairs.length = half := by
    rw [List.length_zip, hleft_len, hright_len, min_self]
  set bad : ℕ × ℝ → Bool := fun x =>
    !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r)
  -- Every pair in `pairs` has `p.1.1 < p.2.1`, so `slopes` has exact length `half`.
  have hslopes_eq : slopes = pairs.map fun p =>
      clampSkew ((p.2.2 - p.1.2) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)) := by
    unfold slopes halfWindowSlopes
    change pairs.filterMap (fun p =>
      if p.1.1 < p.2.1 then some (clampSkew ((p.2.2 - p.1.2) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)))
      else none) = _
    have haux : ∀ (l : List ((ℕ × ℝ) × (ℕ × ℝ))), (∀ p ∈ l, p.1.1 + gapMin ≤ p.2.1) →
        l.filterMap (fun p =>
          if p.1.1 < p.2.1 then
            some (clampSkew ((p.2.2 - p.1.2) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)))
          else none)
        = l.map fun p => clampSkew ((p.2.2 - p.1.2) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p ps ih =>
          intro hsp
          have hp : p.1.1 < p.2.1 := by have := hsp p List.mem_cons_self; omega
          simp only [List.filterMap_cons, hp, ↓reduceIte, List.map_cons]
          congr 1
          exact ih fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    exact haux pairs hsep
  have hslopes_len : slopes.length = half := by rw [hslopes_eq, List.length_map, hpairs_len]
  have hslopes_ne : slopes ≠ [] := by
    intro h; rw [h, List.length_nil] at hslopes_len; omega
  have hslope_eq : slope = medianOf slopes := by
    dsimp only [slope]
    cases hemp : slopes.isEmpty with
    | true => exact absurd (List.isEmpty_iff.mp hemp) hslopes_ne
    | false => rfl
  -- Count bad pairs: each bad pair has `bad p.1 = true ∨ bad p.2 = true`, bounded by total bads!
  have hdisj_bad :
      (left.filter bad).length + (right.filter bad).length ≤ (acc.filter bad).length := by
    have h1 : acc = acc.take half ++ (acc.drop half).take (acc.length - 2 * half) ++ right := by
      have ha : acc = acc.take (acc.length - half) ++ acc.drop (acc.length - half) :=
        (List.take_append_drop _ _).symm
      have hb : acc.take (acc.length - half)
          = acc.take half ++ (acc.drop half).take (acc.length - 2 * half) := by
        have hle : half ≤ acc.length - half := by omega
        have hsub : acc.length - half = half + (acc.length - 2 * half) := by omega
        rw [hsub, List.take_add]
      rw [← hb]; exact ha
    calc (left.filter bad).length + (right.filter bad).length
        ≤ (left.filter bad).length
          + (((acc.drop half).take (acc.length - 2 * half)).filter bad).length
          + (right.filter bad).length := by omega
      _ = ((left ++ (acc.drop half).take (acc.length - 2 * half) ++ right).filter bad).length := by
            simp only [List.filter_append, List.length_append]
      _ = (acc.filter bad).length := by rw [← h1]
  have hpair_bad_le : ∀ (l₁ l₂ : List (ℕ × ℝ)), l₁.length = l₂.length →
      ((l₁.zip l₂).filter fun p => bad p.1 || bad p.2).length
        ≤ (l₁.filter bad).length + (l₂.filter bad).length := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ h; cases l₂ <;> simp at h ⊢
    | cons a as ih =>
        intro l₂ h
        cases l₂ with
        | nil => simp at h
        | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at h
            have hih := ih bs h
            simp only [List.zip_cons_cons, List.filter_cons]
            cases ba : bad a <;> cases bb : bad b <;> simp at hih ⊢ <;> omega
  have hbad_pairs : (pairs.filter fun p => bad p.1 || bad p.2).length ≤ (acc.filter bad).length :=
    (hpair_bad_le left right (by rw [hleft_len, hright_len])).trans hdisj_bad
  have hclean_pairs : half / 2 < (pairs.filter fun p => !bad p.1 && !bad p.2).length := by
    have hpart : (pairs.filter fun p => !bad p.1 && !bad p.2).length
        + (pairs.filter fun p => bad p.1 || bad p.2).length = pairs.length := by
      have : ∀ (l : List ((ℕ × ℝ) × (ℕ × ℝ))),
          (l.filter fun p => !bad p.1 && !bad p.2).length
            + (l.filter fun p => bad p.1 || bad p.2).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons p ps ih =>
            simp only [List.filter_cons, List.length_cons]
            cases bad p.1 <;> cases bad p.2 <;> simp <;> omega
      exact this pairs
    have hout2 := hout.2
    omega
  -- Every clean pair lands inside `[δ_dev - errS, δ_dev + errS]`.
  have hflt_le : ∀ {α : Type} (l : List α) (p q : α → Bool),
      (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro α l p q h
    induction l with
    | nil => exact le_rfl
    | cons a as ih =>
        have hih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        simp only [List.filter_cons]
        cases hp : p a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q a <;> simp <;> omega
        · have hq := h a List.mem_cons_self hp
          simp only [hq, ↓reduceIte, List.length_cons]
          omega
  set errS : ℝ := 2 * ε_r / ((gapMin : ℝ) * D)
  have hgood_slopes : slopes.length / 2
      < (slopes.filter fun s => decide (δ_dev - errS ≤ s ∧ s ≤ δ_dev + errS)).length := by
    rw [hslopes_len, hslopes_eq, List.filter_map, List.length_map]
    refine lt_of_lt_of_le hclean_pairs (hflt_le pairs _ _ fun p hp hclean => ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Function.comp_apply, decide_eq_true_eq]
      at hclean ⊢
    have hc1 : |p.1.2 - (orig_true + δ_dev * (((p.1.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r := by
      have := hclean.1; simp only [bad, Bool.not_eq_false', decide_eq_true_eq] at this; exact this
    have hc2 : |p.2.2 - (orig_true + δ_dev * (((p.2.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r := by
      have := hclean.2; simp only [bad, Bool.not_eq_false', decide_eq_true_eq] at this; exact this
    have hsep_p : p.1.1 + gapMin ≤ p.2.1 := hsep p hp
    have hdb_ge : (gapMin : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ) := by
      exact_mod_cast (show gapMin ≤ p.2.1 - p.1.1 by omega)
    have hdb_pos : (0 : ℝ) < ((p.2.1 - p.1.1 : ℕ) : ℝ) * D :=
      mul_pos (lt_of_lt_of_le (by exact_mod_cast hgap) hdb_ge) hD
    have hcast : ((p.2.1 - p.1.1 : ℕ) : ℝ) = (p.2.1 : ℝ) - (p.1.1 : ℝ) :=
      Nat.cast_sub (by omega)
    have hraw_err : |(p.2.2 - p.1.2) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D) - δ_dev| ≤ errS := by
      have hnum : |(p.2.2 - p.1.2) - δ_dev * (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)| ≤ 2 * ε_r := by
        have hrew : (p.2.2 - p.1.2) - δ_dev * (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)
            = (p.2.2 - (orig_true + δ_dev * (((p.2.1 : ℝ) - (bRef : ℝ)) * D)))
              - (p.1.2 - (orig_true + δ_dev * (((p.1.1 : ℝ) - (bRef : ℝ)) * D))) := by
          rw [hcast]; ring
        rw [hrew]
        exact (abs_sub _ _).trans (by linarith)
      have hdiv_eq : (p.2.2 - p.1.2) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D) - δ_dev
          = ((p.2.2 - p.1.2) - δ_dev * (((p.2.1 - p.1.1 : ℕ) : ℝ) * D))
            / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D) := by
        symm
        rw [sub_div, mul_div_cancel_right₀ _ hdb_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hdb_pos]
      calc |(p.2.2 - p.1.2) - δ_dev * (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)|
            / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D)
          ≤ (2 * ε_r) / (((p.2.1 - p.1.1 : ℕ) : ℝ) * D) :=
            div_le_div_of_nonneg_right hnum hdb_pos.le
        _ ≤ (2 * ε_r) / ((gapMin : ℝ) * D) :=
            div_le_div_of_nonneg_left (by linarith) (mul_pos (by exact_mod_cast hgap) hD)
              (mul_le_mul_of_nonneg_right hdb_ge hD.le)
    have hclamp := (abs_clampSkew_sub_le hδ).trans hraw_err
    exact ⟨by linarith [(abs_le.mp hclamp).1], by linarith [(abs_le.mp hclamp).2]⟩
  have hslope_bound : |slope - δ_dev| ≤ errS := by
    rw [hslope_eq]
    have hmem := medianOf_mem_Icc_of_majority hslopes_ne hgood_slopes
    rw [abs_le]; constructor <;> linarith
  -- Step 2: Drift-compensated median origin error bound!
  set errO : ℝ := (1 + 2 * (span : ℝ) / (gapMin : ℝ)) * ε_r
  have hacc_ne : acc ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have horigs_ne : origs ≠ [] := by simp [origs, hacc_ne]
  have hclean_acc : acc.length / 2 < (acc.filter fun x => !bad x).length := by
    have hpart : (acc.filter fun x => !bad x).length + (acc.filter bad).length = acc.length := by
      have : ∀ (l : List (ℕ × ℝ)),
          (l.filter fun x => !bad x).length + (l.filter bad).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.filter_cons, List.length_cons]
            cases bad x <;> simp <;> omega
      exact this acc
    have hout2 := hout.2
    omega
  have hgood_origs : origs.length / 2
      < (origs.filter fun o => decide (orig_true - errO ≤ o ∧ o ≤ orig_true + errO)).length := by
    dsimp only [origs]
    rw [List.length_map, List.filter_map, List.length_map]
    refine lt_of_lt_of_le hclean_acc (hflt_le acc _ _ fun x hx hclean => ?_)
    simp only [Bool.not_eq_true', Function.comp_apply, decide_eq_true_eq] at hclean ⊢
    have hcx : |x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r := by
      simp only [bad, Bool.not_eq_false', decide_eq_true_eq] at hclean; exact hclean
    have hsp := hspan x hx
    have hrew : x.2 - slope * (((x.1 : ℝ) - (bRef : ℝ)) * D) - orig_true
        = (x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D)))
          - (slope - δ_dev) * (((x.1 : ℝ) - (bRef : ℝ)) * D) := by ring
    have hterm : |(slope - δ_dev) * (((x.1 : ℝ) - (bRef : ℝ)) * D)|
        ≤ (2 * (span : ℝ) / (gapMin : ℝ)) * ε_r := by
      rw [abs_mul, abs_mul, abs_of_pos hD]
      have hmul : |slope - δ_dev| * (|((x.1 : ℝ) - (bRef : ℝ))| * D)
          ≤ errS * ((span : ℝ) * D) :=
        mul_le_mul hslope_bound (mul_le_mul_of_nonneg_right hsp hD.le)
          (mul_nonneg (abs_nonneg _) hD.le) (by positivity)
      have hsimp : errS * ((span : ℝ) * D) = (2 * (span : ℝ) / (gapMin : ℝ)) * ε_r := by
        dsimp only [errS]
        have hgp : (gapMin : ℝ) ≠ 0 := by exact_mod_cast hgap.ne'
        field_simp [hgp, hD.ne']
      linarith
    have htot : |x.2 - slope * (((x.1 : ℝ) - (bRef : ℝ)) * D) - orig_true| ≤ errO := by
      rw [hrew]
      have hsub := (abs_sub _ _).trans (add_le_add hcx hterm)
      have herrO : errO = ε_r + (2 * (span : ℝ) / (gapMin : ℝ)) * ε_r := by dsimp only [errO]; ring
      linarith
    exact ⟨by linarith [(abs_le.mp htot).1], by linarith [(abs_le.mp htot).2]⟩
  have horig_bound : |medianOf origs - orig_true| ≤ errO := by
    have hmem := medianOf_mem_Icc_of_majority horigs_ne hgood_origs
    rw [abs_le]; constructor <;> linarith
  exact ⟨hslope_bound, horig_bound⟩

/-- **Persistent-excursion resistance of `devSafeReport` (`devSafeReport_mem_anchor_Icc`):**
for every `cbJitterTol ≥ 0` and `biasTol ≥ 0`, `devSafeReport` ALWAYS stays inside the host-anchor
band `[now + refOff - max cbJitterTol biasTol, now + refOff + biasTol]`, and whenever `adjRep` lies
outside that band, it returns `now + refOff` verbatim. -/
theorem devSafeReport_mem_anchor_Icc {cbJitterTol biasTol refOff now adjRep : ℝ}
    (hcb : 0 ≤ cbJitterTol) (htol : 0 ≤ biasTol) :
    let anchor := now + refOff
    let loTol := max cbJitterTol biasTol
    let safe := devSafeReport cbJitterTol biasTol refOff now adjRep
    anchor - loTol ≤ safe ∧ safe ≤ anchor + biasTol
      ∧ ((adjRep < anchor - loTol ∨ anchor + biasTol < adjRep) → safe = anchor) := by
  intro anchor loTol safe
  have hlo_nn : 0 ≤ loTol := le_trans hcb (le_max_left _ _)
  unfold safe devSafeReport
  dsimp only [anchor, loTol]
  split_ifs with h
  · exact ⟨h.1, h.2, fun hout => by rcases hout with hlt | hgt <;> linarith⟩
  · exact ⟨by linarith, by linarith, fun _ => rfl⟩

/-- **Long-horizon strided `deviceFilterWithSlow` accuracy (`deviceFilterWithSlow_error`):**
once the strided `slowRing` holds `≥ slowMinAnchors` (`≥ 2`) anchors with half-window separation
`≥ gapSlow > 0` and `< 1/4` outliers with clean error `≤ ε_s`, `deviceFilterWithSlow` achieves
long-horizon slope accuracy `≤ 2 * ε_s / (gapSlow * D)` and origin accuracy
`≤ ε_r + 2 * (span / gapSlow) * ε_s` over the short `win` accepted window `acc`. -/
theorem deviceFilterWithSlow_error {slowMinAnchors : ℕ+} {D orig_true δ_dev ε_s ε_r : ℝ}
    {gapSlow span : ℕ} {acc nextSlow : List (ℕ × ℝ)} {bRef : ℕ}
    (hD : 0 < D) (hgap : 0 < gapSlow) (hεs : 0 ≤ ε_s)
    (hδ : |δ_dev| ≤ maxRelSkew)
    (hslowMin : 2 ≤ (slowMinAnchors : ℕ))
    (hslowLen : (slowMinAnchors : ℕ) ≤ nextSlow.length)
    (hslowSep : ∀ p ∈ (nextSlow.take (nextSlow.length / 2)).zip
        (nextSlow.drop (nextSlow.length - nextSlow.length / 2)),
      p.1.1 + gapSlow ≤ p.2.1)
    (hslowOut :
      (nextSlow.filter fun x =>
        !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_s)).length
        < (nextSlow.length / 2) / 2 + 1
      ∧ 2 * (nextSlow.filter fun x =>
          !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_s)).length
          < nextSlow.length / 2)
    (hacc_ne : acc ≠ [])
    (haccSpan : ∀ x ∈ acc, |((x.1 : ℝ) - (bRef : ℝ))| ≤ (span : ℝ))
    (haccOut :
      2 * (acc.filter fun x =>
        !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r)).length
        < acc.length) :
    let slopeSrc := if (slowMinAnchors : ℕ) ≤ nextSlow.length then nextSlow else acc
    let slopes := halfWindowSlopes D slopeSrc
    let slope := if slopes.isEmpty then 0 else medianOf slopes
    let origs := acc.map fun (b, r) => r - slope * (((b : ℝ) - (bRef : ℝ)) * D)
    |slope - δ_dev| ≤ 2 * ε_s / ((gapSlow : ℝ) * D)
      ∧ |medianOf origs - orig_true| ≤ ε_r + 2 * ((span : ℝ) / (gapSlow : ℝ)) * ε_s := by
  intro slopeSrc slopes slope origs
  have hsrc : slopeSrc = nextSlow := by simp only [slopeSrc, hslowLen, ↓reduceIte]
  have hslow_span : ∃ sp : ℕ, ∀ x ∈ nextSlow, |((x.1 : ℝ) - (bRef : ℝ))| ≤ (sp : ℝ) := by
    refine ⟨nextSlow.foldl (fun m x => max m (x.1 + bRef)) 0, ?_⟩
    have hge : ∀ (l : List (ℕ × ℝ)) (a : ℕ) (x : ℕ × ℝ),
        x ∈ l → x.1 + bRef ≤ l.foldl (fun m y => max m (y.1 + bRef)) a := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
          intro a x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · have hmono : ∀ (zs : List (ℕ × ℝ)) (c : ℕ),
                c ≤ zs.foldl (fun m z => max m (z.1 + bRef)) c := by
              intro zs
              induction zs with
              | nil => intro c; exact le_rfl
              | cons z zs' ihz =>
                  intro c; exact (le_max_left c _).trans (ihz _)
            exact (le_max_right a _).trans (hmono ys _)
          · exact ih _ x hmem
    intro x hx
    have hle : x.1 + bRef ≤ nextSlow.foldl (fun m y => max m (y.1 + bRef)) 0 := hge nextSlow 0 x hx
    have hR : (x.1 : ℝ) + (bRef : ℝ)
        ≤ ((nextSlow.foldl (fun m y => max m (y.1 + bRef)) 0 : ℕ) : ℝ) := by
      have hcast : ((x.1 + bRef : ℕ) : ℝ)
          ≤ ((nextSlow.foldl (fun m y => max m (y.1 + bRef)) 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      simpa [Nat.cast_add] using hcast
    rw [abs_le]
    constructor <;>
      linarith [Nat.cast_nonneg (α := ℝ) x.1, Nat.cast_nonneg (α := ℝ) bRef]
  obtain ⟨sp, hsp⟩ := hslow_span
  have hslope_bound : |slope - δ_dev| ≤ 2 * ε_s / ((gapSlow : ℝ) * D) := by
    have hbase := (deviceFilter_error_of_acc hD hgap hεs hδ (by omega) hslowSep hsp hslowOut).1
    simpa only [slope, slopes, hsrc] using hbase
  set errS : ℝ := 2 * ε_s / ((gapSlow : ℝ) * D)
  set errO : ℝ := ε_r + 2 * ((span : ℝ) / (gapSlow : ℝ)) * ε_s
  set badA : ℕ × ℝ → Bool := fun x =>
    !decide (|x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r)
  have horigs_ne : origs ≠ [] := fun h => hacc_ne (List.map_eq_nil_iff.mp h)
  have hflt_le : ∀ (l : List (ℕ × ℝ)) (p q : ℕ × ℝ → Bool),
      (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro l p q hpq
    induction l with
    | nil => simp
    | cons x xs ih =>
        have hih := ih fun y hy => hpq y (List.mem_cons_of_mem _ hy)
        simp only [List.filter_cons]
        cases hp : p x
        · cases q x <;> simp <;> omega
        · rw [hpq x List.mem_cons_self hp]; simp; omega
  have hgood_origs :
      origs.length / 2
        < (origs.filter fun o => decide (orig_true - errO ≤ o ∧ o ≤ orig_true + errO)).length := by
    have hacc_clean :
        acc.length / 2 < (acc.filter fun x => !badA x).length := by
      have hpart : ∀ (l : List (ℕ × ℝ)),
          (l.filter fun x => !badA x).length + (l.filter badA).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.filter_cons, List.length_cons]
            cases badA x <;> simp <;> omega
      have := hpart acc
      omega
    rw [show origs.length = acc.length from List.length_map ..]
    refine lt_of_lt_of_le hacc_clean ?_
    dsimp only [origs]
    rw [List.filter_map, List.length_map]
    refine hflt_le acc _ _ fun x hx hclean => ?_
    have hcx : |x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D))| ≤ ε_r := by
      simpa [badA] using hclean
    have hsp' := haccSpan x hx
    simp only [Function.comp_def, decide_eq_true_eq]
    have hrew : x.2 - slope * (((x.1 : ℝ) - (bRef : ℝ)) * D) - orig_true
        = (x.2 - (orig_true + δ_dev * (((x.1 : ℝ) - (bRef : ℝ)) * D)))
          - (slope - δ_dev) * (((x.1 : ℝ) - (bRef : ℝ)) * D) := by ring
    have hterm : |(slope - δ_dev) * (((x.1 : ℝ) - (bRef : ℝ)) * D)|
        ≤ 2 * ((span : ℝ) / (gapSlow : ℝ)) * ε_s := by
      rw [abs_mul, abs_mul, abs_of_pos hD]
      have hmul : |slope - δ_dev| * (|((x.1 : ℝ) - (bRef : ℝ))| * D)
          ≤ errS * ((span : ℝ) * D) :=
        mul_le_mul hslope_bound (mul_le_mul_of_nonneg_right hsp' hD.le)
          (mul_nonneg (abs_nonneg _) hD.le) (by positivity)
      have hsimp : errS * ((span : ℝ) * D) = 2 * ((span : ℝ) / (gapSlow : ℝ)) * ε_s := by
        dsimp only [errS]
        have hgp : (gapSlow : ℝ) ≠ 0 := by exact_mod_cast hgap.ne'
        field_simp [hgp, hD.ne']
      linarith
    have htot : |x.2 - slope * (((x.1 : ℝ) - (bRef : ℝ)) * D) - orig_true| ≤ errO := by
      rw [hrew]
      have hsub := (abs_sub _ _).trans (add_le_add hcx hterm)
      dsimp only [errO]; linarith
    exact ⟨by linarith [(abs_le.mp htot).1], by linarith [(abs_le.mp htot).2]⟩
  have horig_bound : |medianOf origs - orig_true| ≤ errO := by
    have hmem := medianOf_mem_Icc_of_majority horigs_ne hgood_origs
    rw [abs_le]; constructor <;> linarith
  exact ⟨hslope_bound, horig_bound⟩

/-! ## Section 4: Pure blind measured-RTT Graph-BLUE stability -/

/-- The offset component of `blindBlueSolve` is literally `exactGraphBlue` with pure measured-RTT
edge weights `1 / (max rttFloor minRtt)²` (zero leaked environment parameters). -/
theorem blindBlueSolve_fst_eq {H : Type} {R : ℕ} [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (h : H) :
    (blindBlueSolve cfg p edges now h).1 =
      exactGraphBlue cfg.remotes cfg.sender
        (fun u v => if u = v then 0 else
          ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
            measuredEdgeWeight p.rttFloor e.minRtt).getD 0)
        (fun u v => ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
          e.offsetAt now).getD 0) h :=
  rfl

/-- The slope component of `blindBlueSolve` is literally `exactGraphBlue` with the same pure
measured-RTT edge weights applied to pairwise slope estimates `EdgeEst.slope`. -/
theorem blindBlueSolve_snd_eq {H : Type} {R : ℕ} [DecidableEq H]
    (cfg : UnifiedConfig H R ℝ) (p : ProtocolParams ℝ) (edges : List (H × H × EdgeEst ℝ))
    (now : ℝ) (h : H) :
    (blindBlueSolve cfg p edges now h).2 =
      exactGraphBlue cfg.remotes cfg.sender
        (fun u v => if u = v then 0 else
          ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
            measuredEdgeWeight p.rttFloor e.minRtt).getD 0)
        (fun u v => ((edgeLookup (freshEdges p.adaptTime now edges) u v).map
          EdgeEst.slope).getD 0) h :=
  rfl

/-- Every non-diagonal edge weight built by `blindBlueSolve` is nonnegative whenever
`0 < p.rttFloor`. -/
theorem blindBlueSolve_weight_nonneg {H : Type} [DecidableEq H] (p : ProtocolParams ℝ)
    (edges : List (H × H × EdgeEst ℝ)) (now : ℝ) (hrtt : 0 < p.rttFloor) (u v : H) :
    0 ≤ (if u = v then 0 else
      ((edgeLookup (freshEdges p.adaptTime now edges) u v).map fun e =>
        measuredEdgeWeight p.rttFloor e.minRtt).getD 0) := by
  split_ifs
  · exact le_rfl
  · cases edgeLookup (freshEdges p.adaptTime now edges) u v with
    | none => exact le_rfl
    | some e => exact (measuredEdgeWeight_pos hrtt e.minRtt).le

end Unisono.Solutions.Adaptive.Unified
