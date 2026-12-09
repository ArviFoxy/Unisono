/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedClosedLoopPlayout
public import Unisono.Solutions.Adaptive.UnifiedEstRun

/-!
# Arbitrary-Finite-`H` Graph-BLUE Cut-Set Bound, Control-Plane Liveness, and Tube Sufficiency

Provides the deterministic graph-estimation, control-plane liveness, and block-level counting
lemmas that discharge all closed-loop playout hypotheses of `UnifiedClosedLoopPlayout` on arbitrary
finite multi-host deployments `Deployment H R`:

1. **Pigeonhole Cut-Set Maximum Principle for `exactGraphBlue` & `blindBlueSolve` (`Section 1`):**
   - `exactGraphBlue_cut_bound`: for ANY finite `[Fintype H] [DecidableEq H]`, ANY nonnegative edge
     weights `w ≥ 0` connecting all hosts to `sender`, and ANY edge measurements within `ε` of a
     reference potential `θ` (`θ sender = 0`), every node error satisfies
     `|exactGraphBlue ... v - θ v| ≤ (|H| - 1) * ε` (zero weight-ratio or `1 / rttFloor²` blowup,
     zero `|H| ≤ 3` cap, zero `AntisymmEdges` requirement).
   - `blindBlueSolve_offset_err_le_general` and `blindBlueSolve_slope_err_le_general`: immediate
     corollaries for `blindBlueSolve` on arbitrary finite `H`.
   - `unifiedOffsetFromSender_err_le`: symbolic extrapolation error bound for
     `unifiedOffsetFromSender` in terms of `ε_off`, `ε_sl`, staleness `Δt`, and `hostWanderLip`.
2. **Zero-hypothesis control-plane monotonicity & liveness (`Section 2`):**
   - `unifiedHostStateAt_capRef_mono`, `unifiedHostStateAt_rxMax_mono`,
     `unifiedHostStateAt_pongFence_mono`, `unifiedHostStateAt_pongFence_of_pong_arrival`, and
     `unifiedHostStateAt_capRef_fresh_of_audio_max`: unconditional run-level monotonicity and
     zero-reordering-assumption `capRef` freshness from a single fenced audio arrival.
3. **Symbolic `TubeOk` sufficiency & per-block bad-entry counting (`Section 3`):**
   - `unifiedAskedGuard_true_of_tube`: proves `unifiedAskedGuard ... x = true` for all
     `|x - X| ≤ R_tube` from `st.ready`, fresh `st.capRef`, age bounds, and delivered blocks.
   - `blockPred_bad_and_entry_le`: for any block-level predicate `GoodBlk (k / B_s)`, bounds
     `Nbad ≤ B_s * NbadBlk` and `NbadEntry ≤ NbadBlk`.
   - `unifiedRawTarget_err_le_of_est` and `unifiedTube_capTime_lt`: gauge-shifted target error
     and capture-time bounds cancelling static propagation asymmetry `A_h` identically.
4. **Clamped block-target mute bound (`Section 4`):**
   - `unifiedClampBlockTarget_bounds` and `gapRun_clamped_mute_count_le`: handles
     `unifiedClampBlockTarget` for arbitrary symbolic `clampDur` with explicit `B_s`, `cap`,
     `R_tube`, `E_est`, `u`, `δ_X`, `M_bad`, `α`, and `β`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.StreamingWorld (clockAdvance_sub_bounds clockAdvance_tendsto_atTop_of_bdd
  clockAdvance_tendsto_atBot_of_bdd)
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.ExactLaplacian (EdgeObs exactGraphBlue exactGraphBlue_spec
  CoversNonSender measuredEdgeWeight measuredEdgeWeight_pos)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-! ## Section 1: Pigeonhole Cut-Set Maximum Principle for `exactGraphBlue` & `blindBlueSolve` -/

section ExactGraphBlueCutBound

variable [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
private theorem sum_skew_self {S : Finset H} {f : H → H → ℝ} (hskew : ∀ u v, f v u = -f u v) :
    ∑ v ∈ S, ∑ u ∈ S, f v u = 0 := by
  have h1 : ∑ v ∈ S, ∑ u ∈ S, f v u = -(∑ v ∈ S, ∑ u ∈ S, f v u) := by
    calc ∑ v ∈ S, ∑ u ∈ S, f v u
        = ∑ u ∈ S, ∑ v ∈ S, f v u := Finset.sum_comm
      _ = ∑ u ∈ S, ∑ v ∈ S, -f u v := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hskew u v
      _ = -(∑ u ∈ S, ∑ v ∈ S, f u v) := by simp only [Finset.sum_neg_distrib]
  linarith

omit [Fintype H] [DecidableEq H] in
private theorem exists_cut_edge_of_reflTransGen {R_rel : H → H → Prop} {S : Finset H} {s t : H}
    (hpath : Relation.ReflTransGen R_rel s t) (hs : s ∉ S) (ht : t ∈ S) :
    ∃ u ∉ S, ∃ v ∈ S, R_rel u v := by
  induction hpath with
  | refl => exact absurd ht hs
  | @tail b c _ hstep ih =>
      by_cases hb : b ∈ S
      · exact ih hb
      · exact ⟨b, hb, c, ht, hstep⟩

private theorem lapApply_sub_eq_lapRhs_err (w a : H → H → ℝ) (φ θ : H → ℝ) (v : H)
    (heq : lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) φ v
      = lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (fun e : H × H => a e.1 e.2) v) :
    ∑ u : H, (w u v + w v u) * ((φ v - θ v) - (φ u - θ u))
      = ∑ u : H, (w u v * (a u v - (θ v - θ u)) - w v u * (a v u - (θ u - θ v))) := by
  have hlap : lapApply Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) φ v
      = ∑ u : H, (w u v + w v u) * (φ v - φ u) := by
    unfold lapApply; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun x y => if x = v then w x y * (φ y - φ x) else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs : lapRhs Prod.fst Prod.snd (fun e : H × H => w e.1 e.2) (fun e : H × H => a e.1 e.2) v
      = ∑ u : H, (w u v * a u v - w v u * a v u) := by
    unfold lapRhs; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun x y => if x = v then w x y * a x y else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_sub_distrib]
  rw [hlap, hrhs] at heq
  have hdiff : ∑ u : H, ((w u v + w v u) * (φ v - φ u) - (w u v * a u v - w v u * a v u)) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hrew : ∑ u : H, ((w u v + w v u) * ((φ v - θ v) - (φ u - θ u))
        - (w u v * (a u v - (θ v - θ u)) - w v u * (a v u - (θ u - θ v)))) = 0 := by
    refine (Finset.sum_congr rfl fun u _ => ?_).trans hdiff
    ring
  rw [Finset.sum_sub_distrib] at hrew
  linarith

private theorem lap_cut_upper_bound {sender : H} {w e : H → H → ℝ} {χ : H → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hχ0 : χ sender = 0)
    (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (he_bd : ∀ u v, u ≠ v → 0 < w u v → |e u v| ≤ ε)
    (heq : ∀ v : H, v ≠ sender →
      ∑ u : H, (w u v + w v u) * (χ v - χ u) = ∑ u : H, (w u v * e u v - w v u * e v u)) :
    ∀ v : H, χ v ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * ε := by
  intro v₀
  by_contra hgt
  push Not at hgt
  set M : ℝ := χ v₀
  have hM_pos : 0 < M := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hε0) hgt
  set V : Finset ℝ := (Finset.univ.image χ).filter fun y => 0 ≤ y ∧ y ≤ M
  have h0_mem : (0 : ℝ) ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨sender, Finset.mem_univ _, hχ0⟩, le_rfl, hM_pos.le⟩
  have hM_mem : M ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨v₀, Finset.mem_univ _, rfl⟩, hM_pos.le, le_rfl⟩
  have hV_card_le : V.card ≤ Fintype.card H :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  set L : List ℝ := V.sort (· ≤ ·)
  have hL_len : L.length = V.card := Finset.length_sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ V := fun x => Finset.mem_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort V (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup V (· ≤ ·)
  have hL_strict : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h => by
        have := (List.Nodup.getElem_inj_iff hL_nodup).mp h; omega
      exact lt_of_le_of_ne hle hne
  have hL_ge2 : 2 ≤ L.length := by
    have h2 : ({(0 : ℝ), M} : Finset ℝ) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact h0_mem; exact hM_mem
    have hcard2 : ({(0 : ℝ), M} : Finset ℝ).card = 2 := Finset.card_pair hM_pos.ne
    have := Finset.card_le_card h2; omega
  have hL_first : L[0]'(by omega) = 0 := by
    have hm := (hL_mem (L[0]'(by omega))).mp (List.getElem_mem _)
    have hge0 : (0 : ℝ) ≤ L[0]'(by omega) := (Finset.mem_filter.mp hm).2.1
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp ((hL_mem 0).mpr h0_mem)
    have hle0 : L[0]'(by omega) ≤ 0 := by
      rcases Nat.eq_zero_or_pos idx with rfl | hpos
      · exact hval.le
      · exact (hL_strict 0 idx (by omega) hidx hpos).le.trans hval.le
    linarith
  have hL_last : L[L.length - 1]'(by omega) = M := by
    have hm := (hL_mem (L[L.length - 1]'(by omega))).mp (List.getElem_mem _)
    have hleM : L[L.length - 1]'(by omega) ≤ M := (Finset.mem_filter.mp hm).2.2
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp ((hL_mem M).mpr hM_mem)
    have hgeM : M ≤ L[L.length - 1]'(by omega) := by
      rcases eq_or_lt_of_le (show idx ≤ L.length - 1 by omega) with heq | hlt
      · subst heq; exact hval.ge
      · exact hval.ge.trans (hL_strict idx (L.length - 1) hidx (by omega) hlt).le
    linarith
  have hex_gap : ∃ i : ℕ, ∃ hi : i + 1 < L.length, ε < L[i + 1]'hi - L[i]'(by omega) := by
    by_contra hall; push Not at hall
    let f : ℕ → ℝ := fun k => if hk : k < L.length then L[k]'hk else 0
    have htel : ∑ k ∈ Finset.range (L.length - 1), (f (k + 1) - f k)
        = f (L.length - 1) - f 0 := Finset.sum_range_sub f (L.length - 1)
    have hf0 : f 0 = 0 := by dsimp only [f]; rw [dite_eq_left (by omega : 0 < L.length), hL_first]
    have hfl : f (L.length - 1) = M := by
      dsimp only [f]; rw [dite_eq_left (by omega : L.length - 1 < L.length), hL_last]
    have hsum_le : ∑ k ∈ Finset.range (L.length - 1), (f (k + 1) - f k)
        ≤ ((L.length - 1 : ℕ) : ℝ) * ε := by
      calc ∑ k ∈ Finset.range (L.length - 1), (f (k + 1) - f k)
          ≤ ∑ _k ∈ Finset.range (L.length - 1), ε := Finset.sum_le_sum fun k hk => by
              have hkr := Finset.mem_range.mp hk
              dsimp only [f]
              rw [dite_eq_left (by omega : k + 1 < L.length),
                dite_eq_left (by omega : k < L.length)]
              exact hall k (by omega)
        _ = ((L.length - 1 : ℕ) : ℝ) * ε := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlen_le : ((L.length - 1 : ℕ) : ℝ) ≤ ((Fintype.card H - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show L.length - 1 ≤ Fintype.card H - 1 by omega)
    have hmul_le := mul_le_mul_of_nonneg_right hlen_le hε0
    linarith
  obtain ⟨i, hi, hgap⟩ := hex_gap
  set a_val : ℝ := L[i]'(by omega)
  set b_val : ℝ := L[i + 1]'hi
  have ha_mem : a_val ∈ V := (hL_mem _).mp (List.getElem_mem _)
  have hb_mem : b_val ∈ V := (hL_mem _).mp (List.getElem_mem _)
  have ha_ge0 : 0 ≤ a_val := (Finset.mem_filter.mp ha_mem).2.1
  have hb_leM : b_val ≤ M := (Finset.mem_filter.mp hb_mem).2.2
  have hab_lt : a_val < b_val := hL_strict i (i + 1) (by omega) hi (by omega)
  have hno_between : ∀ u : H, ¬ (a_val < χ u ∧ χ u < b_val) := fun u ⟨h1, h2⟩ => by
    have huV : χ u ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, by linarith, by linarith⟩
    obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp ((hL_mem _).mpr huV)
    rcases lt_or_ge j (i + 1) with hlt | hge
    · rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hji
      · linarith
      · have := hL_strict j i hj (by omega) hji; linarith
    · rcases eq_or_lt_of_le hge with rfl | hgt'
      · linarith
      · have := hL_strict (i + 1) j hi hj hgt'; linarith
  set S : Finset H := Finset.univ.filter fun v => b_val ≤ χ v
  have hv0_in : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_leM⟩
  have hs_out : sender ∉ S := fun hs => by
    have := (Finset.mem_filter.mp hs).2; linarith
  have hcut_gap : ∀ v ∈ S, ∀ u ∉ S, ε < χ v - χ u := fun v hv u hu => by
    have hv_ge : b_val ≤ χ v := (Finset.mem_filter.mp hv).2
    have hu_lt : χ u < b_val :=
      not_le.mp fun hle => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hu_le : χ u ≤ a_val := not_lt.mp fun hgt' => hno_between u ⟨hgt', hu_lt⟩
    linarith
  have hsum_eq : ∑ v ∈ S, ∑ u : H, (w u v + w v u) * (χ v - χ u)
      = ∑ v ∈ S, ∑ u : H, (w u v * e u v - w v u * e v u) :=
    Finset.sum_congr rfl fun v hv => heq v fun hvs => hs_out (hvs ▸ hv)
  have hsplit_lhs : ∑ v ∈ S, ∑ u : H, (w u v + w v u) * (χ v - χ u)
      = ∑ v ∈ S, ∑ u ∈ Sᶜ, (w u v + w v u) * (χ v - χ u) := by
    have h1 : ∀ v ∈ S, ∑ u : H, (w u v + w v u) * (χ v - χ u)
        = (∑ u ∈ S, (w u v + w v u) * (χ v - χ u))
          + (∑ u ∈ Sᶜ, (w u v + w v u) * (χ v - χ u)) := fun v _ =>
      (Finset.sum_add_sum_compl S _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      sum_skew_self (S := S) (f := fun v u => (w u v + w v u) * (χ v - χ u))
        (fun u v => by ring), zero_add]
  have hsplit_rhs : ∑ v ∈ S, ∑ u : H, (w u v * e u v - w v u * e v u)
      = ∑ v ∈ S, ∑ u ∈ Sᶜ, (w u v * e u v - w v u * e v u) := by
    have h1 : ∀ v ∈ S, ∑ u : H, (w u v * e u v - w v u * e v u)
        = (∑ u ∈ S, (w u v * e u v - w v u * e v u))
          + (∑ u ∈ Sᶜ, (w u v * e u v - w v u * e v u)) := fun v _ =>
      (Finset.sum_add_sum_compl S _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      sum_skew_self (S := S) (f := fun v u => w u v * e u v - w v u * e v u)
        (fun u v => by ring), zero_add]
  rw [hsplit_lhs, hsplit_rhs] at hsum_eq
  have hterm_le : ∀ v ∈ S, ∀ u ∈ Sᶜ,
      w u v * e u v - w v u * e v u ≤ (w u v + w v u) * (χ v - χ u) := fun v hv u hu => by
    have hu' : u ∉ S := Finset.mem_compl.mp hu
    have hne : u ≠ v := fun h => hu' (h ▸ hv)
    have hcg := hcut_gap v hv u hu'
    have h1 : w u v * e u v ≤ w u v * (χ v - χ u) := by
      rcases eq_or_lt_of_le (hw0 u v hne) with h0 | hp
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left ((abs_le.mp (he_bd u v hne hp)).2.trans hcg.le) hp.le
    have h2 : -(w v u * e v u) ≤ w v u * (χ v - χ u) := by
      rcases eq_or_lt_of_le (hw0 v u hne.symm) with h0 | hp
      · rw [← h0, zero_mul, zero_mul, neg_zero]
      · have := (abs_le.mp (he_bd v u hne.symm hp)).1
        nlinarith
    linarith
  obtain ⟨u₀, hu₀_out, v₁, hv₁_in, hpos_edge⟩ :=
    exists_cut_edge_of_reflTransGen (hconn v₀) hs_out hv0_in
  have hu₀_compl : u₀ ∈ Sᶜ := Finset.mem_compl.mpr hu₀_out
  have hne0 : u₀ ≠ v₁ := fun h => hu₀_out (h ▸ hv₁_in)
  have hstrict_pair : w u₀ v₁ * e u₀ v₁ - w v₁ u₀ * e v₁ u₀
      < (w u₀ v₁ + w v₁ u₀) * (χ v₁ - χ u₀) := by
    have hcg := hcut_gap v₁ hv₁_in u₀ hu₀_out
    rcases hpos_edge with hp | hp
    · have h1 : w u₀ v₁ * e u₀ v₁ < w u₀ v₁ * (χ v₁ - χ u₀) :=
        mul_lt_mul_of_pos_left ((abs_le.mp (he_bd u₀ v₁ hne0 hp)).2.trans_lt hcg) hp
      have h2 : -(w v₁ u₀ * e v₁ u₀) ≤ w v₁ u₀ * (χ v₁ - χ u₀) := by
        rcases eq_or_lt_of_le (hw0 v₁ u₀ hne0.symm) with h0 | hp'
        · rw [← h0, zero_mul, zero_mul, neg_zero]
        · have := (abs_le.mp (he_bd v₁ u₀ hne0.symm hp')).1; nlinarith
      linarith
    · have h1 : w u₀ v₁ * e u₀ v₁ ≤ w u₀ v₁ * (χ v₁ - χ u₀) := by
        rcases eq_or_lt_of_le (hw0 u₀ v₁ hne0) with h0 | hp'
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left ((abs_le.mp (he_bd u₀ v₁ hne0 hp')).2.trans hcg.le) hp'.le
      have h2 : -(w v₁ u₀ * e v₁ u₀) < w v₁ u₀ * (χ v₁ - χ u₀) := by
        have := (abs_le.mp (he_bd v₁ u₀ hne0.symm hp)).1; nlinarith
      linarith
  have hstrict_inner : ∑ u ∈ Sᶜ, (w u v₁ * e u v₁ - w v₁ u * e v₁ u)
      < ∑ u ∈ Sᶜ, (w u v₁ + w v₁ u) * (χ v₁ - χ u) :=
    Finset.sum_lt_sum (fun u hu => hterm_le v₁ hv₁_in u hu) ⟨u₀, hu₀_compl, hstrict_pair⟩
  have hstrict_outer : ∑ v ∈ S, ∑ u ∈ Sᶜ, (w u v * e u v - w v u * e v u)
      < ∑ v ∈ S, ∑ u ∈ Sᶜ, (w u v + w v u) * (χ v - χ u) :=
    Finset.sum_lt_sum (fun v hv => Finset.sum_le_sum fun u hu => hterm_le v hv u hu)
      ⟨v₁, hv₁_in, hstrict_inner⟩
  linarith

/-- **Pigeonhole Cut-Set Maximum Principle for `exactGraphBlue` (`exactGraphBlue_cut_bound`):**
for ANY finite host type `H`, ANY nonnegative edge weights `w ≥ 0` connecting every host to
`sender`, and ANY reference potential `θ` (`θ sender = 0`), if every active off-diagonal edge
`0 < w u v` satisfies `|a u v - (θ v - θ u)| ≤ ε`, then EVERY host `v : H` satisfies
`|exactGraphBlue nonSender sender w a v - θ v| ≤ (Fintype.card H - 1) * ε` (independent of all
weight ratios, `rttFloor`, or graph size). -/
theorem exactGraphBlue_cut_bound {nonSender : List H} {sender : H}
    (hc : CoversNonSender nonSender sender) {w a : H → H → ℝ} {θ : H → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hθ0 : θ sender = 0)
    (hw0 : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hconn : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) sender v)
    (hε : ∀ u v, u ≠ v → 0 < w u v → |a u v - (θ v - θ u)| ≤ ε) :
    ∀ v : H, |exactGraphBlue nonSender sender w a v - θ v|
      ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * ε := by
  obtain ⟨hφ0, hφ_eq⟩ := exactGraphBlue_spec hc hw0 hconn a
  set φ := exactGraphBlue nonSender sender w a
  set χ : H → ℝ := fun v => φ v - θ v
  set e : H → H → ℝ := fun u v => a u v - (θ v - θ u)
  have hχ0 : χ sender = 0 := by dsimp only [χ]; rw [hφ0, hθ0, sub_zero]
  have hbal : ∀ v : H, v ≠ sender →
      ∑ u : H, (w u v + w v u) * (χ v - χ u) = ∑ u : H, (w u v * e u v - w v u * e v u) :=
    fun v hv => lapApply_sub_eq_lapRhs_err w a φ θ v (hφ_eq v hv)
  have hub : ∀ v : H, χ v ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * ε :=
    lap_cut_upper_bound hε0 hχ0 hw0 hconn hε hbal
  have hlb : ∀ v : H, -χ v ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * ε :=
    lap_cut_upper_bound (χ := fun v => -χ v) (e := fun u v => -e u v) hε0
      (by simp [hχ0]) hw0 hconn
      (fun u v hne hp => by rw [abs_neg]; exact hε u v hne hp)
      (fun v hv => by
        have h := congrArg Neg.neg (hbal v hv)
        simp only [← Finset.sum_neg_distrib] at h
        refine (Finset.sum_congr rfl fun u _ => by ring).trans (h.trans
          (Finset.sum_congr rfl fun u _ => by ring)))
  intro v
  rw [abs_le]
  exact ⟨by linarith [hlb v], hub v⟩

/-- **Arbitrary-finite-`H` Graph-BLUE offset error bound (`blindBlueSolve_offset_err_le_general`):**
on ANY finite deployment `dep : Deployment H R` with `0 < p.rttFloor`, whenever the fresh edge
graph connects every host to `dep.sender` and every fresh edge `(u, v, e)` satisfies
`|e.offsetAt now - (θ v - θ u)| ≤ ε` (for any reference potential `θ` with `θ dep.sender = 0`),
every host satisfies `|(blindBlueSolve ... h).1 - θ h| ≤ (Fintype.card H - 1) * ε`. -/
theorem blindBlueSolve_offset_err_le_general (dep : Deployment H R) (p : ProtocolParams ℝ)
    (hrtt : 0 < p.rttFloor) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ)
    {θ : H → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hθ0 : θ dep.sender = 0)
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ ((edgeLookup (freshEdges p.adaptTime now edges) u v).isSome
        ∨ (edgeLookup (freshEdges p.adaptTime now edges) v u).isSome)) dep.sender v)
    (hε : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.offsetAt now - (θ v - θ u)| ≤ ε) :
    ∀ h : H, |(blindBlueSolve (UnifiedConfig.ofDeployment dep) p edges now h).1 - θ h|
      ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * ε := by
  set cfg := UnifiedConfig.ofDeployment dep
  set act := freshEdges p.adaptTime now edges
  set w : H → H → ℝ := fun u v =>
    if u = v then 0
    else ((edgeLookup act u v).map fun e => measuredEdgeWeight p.rttFloor e.minRtt).getD 0
  set a : H → H → ℝ := fun u v => ((edgeLookup act u v).map fun e => e.offsetAt now).getD 0
  have hcov : CoversNonSender cfg.remotes cfg.sender := coversNonSender_of_deployment dep
  have hw0 : ∀ u v, u ≠ v → 0 ≤ w u v := fun u v _ =>
    blindBlueSolve_weight_nonneg p edges now hrtt u v
  have hw_pos_of_some : ∀ u v, u ≠ v → (edgeLookup act u v).isSome = true → 0 < w u v :=
    fun u v hne hs => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
      dsimp only [w]; rw [ite_eq_right hne, he]
      exact measuredEdgeWeight_pos hrtt e.minRtt
  have hconn_w : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) cfg.sender v :=
    fun v => Relation.ReflTransGen.mono (fun u₁ v₁ (h : u₁ ≠ v₁ ∧ _) =>
      h.2.elim (fun h1 => Or.inl (hw_pos_of_some u₁ v₁ h.1 h1))
        (fun h2 => Or.inr (hw_pos_of_some v₁ u₁ h.1.symm h2))) cfg.sender v (hconn v)
  have ha_err : ∀ u v, u ≠ v → 0 < w u v → |a u v - (θ v - θ u)| ≤ ε := fun u v hne hwp => by
    dsimp only [w] at hwp; rw [ite_eq_right hne] at hwp
    dsimp only [a]; unfold edgeLookup at hwp ⊢
    cases hf1 : act.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
    | some x =>
        have hmem := List.mem_of_find?_eq_some hf1
        have hp := List.find?_some hf1; simp only [decide_eq_true_eq] at hp
        change |x.2.2.offsetAt now - (θ v - θ u)| ≤ ε
        rw [← hp.1, ← hp.2]; exact hε x.1 x.2.1 x.2.2 hmem (by rw [hp.1, hp.2]; exact hne)
    | none =>
        rw [hf1] at hwp
        cases hf2 : act.find? (fun x => decide (x.1 = v ∧ x.2.1 = u)) with
        | some x =>
            have hmem := List.mem_of_find?_eq_some hf2
            have hp := List.find?_some hf2; simp only [decide_eq_true_eq] at hp
            change |x.2.2.reverse.offsetAt now - (θ v - θ u)| ≤ ε
            have hrev : x.2.2.reverse.offsetAt now = -x.2.2.offsetAt now := by
              unfold EdgeEst.reverse EdgeEst.offsetAt; ring
            rw [hrev, show -x.2.2.offsetAt now - (θ v - θ u)
                = -(x.2.2.offsetAt now - (θ u - θ v)) by ring, abs_neg]
            rw [← hp.1, ← hp.2]; exact hε x.1 x.2.1 x.2.2 hmem (by rw [hp.1, hp.2]; exact hne.symm)
        | none => rw [hf2] at hwp; simp at hwp
  intro h
  rw [blindBlueSolve_fst_eq]
  exact exactGraphBlue_cut_bound hcov hε0 hθ0 hw0 hconn_w ha_err h

/-- **Arbitrary-finite-`H` Graph-BLUE slope error bound (`blindBlueSolve_slope_err_le_general`):**
exact counterpart of `blindBlueSolve_offset_err_le_general` for the slope component
`(blindBlueSolve ... h).2`. -/
theorem blindBlueSolve_slope_err_le_general (dep : Deployment H R) (p : ProtocolParams ℝ)
    (hrtt : 0 < p.rttFloor) (edges : List (H × H × EdgeEst ℝ)) (now : ℝ)
    {θ : H → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hθ0 : θ dep.sender = 0)
    (hconn : ∀ v : H, Relation.ReflTransGen
      (fun u v => u ≠ v ∧ ((edgeLookup (freshEdges p.adaptTime now edges) u v).isSome
        ∨ (edgeLookup (freshEdges p.adaptTime now edges) v u).isSome)) dep.sender v)
    (hε : ∀ u v e, (u, v, e) ∈ freshEdges p.adaptTime now edges → u ≠ v →
      |e.slope - (θ v - θ u)| ≤ ε) :
    ∀ h : H, |(blindBlueSolve (UnifiedConfig.ofDeployment dep) p edges now h).2 - θ h|
      ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * ε := by
  set cfg := UnifiedConfig.ofDeployment dep
  set act := freshEdges p.adaptTime now edges
  set w : H → H → ℝ := fun u v =>
    if u = v then 0
    else ((edgeLookup act u v).map fun e => measuredEdgeWeight p.rttFloor e.minRtt).getD 0
  set a : H → H → ℝ := fun u v => ((edgeLookup act u v).map EdgeEst.slope).getD 0
  have hcov : CoversNonSender cfg.remotes cfg.sender := coversNonSender_of_deployment dep
  have hw0 : ∀ u v, u ≠ v → 0 ≤ w u v := fun u v _ =>
    blindBlueSolve_weight_nonneg p edges now hrtt u v
  have hw_pos_of_some : ∀ u v, u ≠ v → (edgeLookup act u v).isSome = true → 0 < w u v :=
    fun u v hne hs => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
      dsimp only [w]; rw [ite_eq_right hne, he]
      exact measuredEdgeWeight_pos hrtt e.minRtt
  have hconn_w : ∀ v : H, Relation.ReflTransGen (fun u v => 0 < w u v ∨ 0 < w v u) cfg.sender v :=
    fun v => Relation.ReflTransGen.mono (fun u₁ v₁ (h : u₁ ≠ v₁ ∧ _) =>
      h.2.elim (fun h1 => Or.inl (hw_pos_of_some u₁ v₁ h.1 h1))
        (fun h2 => Or.inr (hw_pos_of_some v₁ u₁ h.1.symm h2))) cfg.sender v (hconn v)
  have ha_err : ∀ u v, u ≠ v → 0 < w u v → |a u v - (θ v - θ u)| ≤ ε := fun u v hne hwp => by
    dsimp only [w] at hwp; rw [ite_eq_right hne] at hwp
    dsimp only [a]; unfold edgeLookup at hwp ⊢
    cases hf1 : act.find? (fun x => decide (x.1 = u ∧ x.2.1 = v)) with
    | some x =>
        have hmem := List.mem_of_find?_eq_some hf1
        have hp := List.find?_some hf1; simp only [decide_eq_true_eq] at hp
        change |x.2.2.slope - (θ v - θ u)| ≤ ε
        rw [← hp.1, ← hp.2]; exact hε x.1 x.2.1 x.2.2 hmem (by rw [hp.1, hp.2]; exact hne)
    | none =>
        rw [hf1] at hwp
        cases hf2 : act.find? (fun x => decide (x.1 = v ∧ x.2.1 = u)) with
        | some x =>
            have hmem := List.mem_of_find?_eq_some hf2
            have hp := List.find?_some hf2; simp only [decide_eq_true_eq] at hp
            change |x.2.2.reverse.slope - (θ v - θ u)| ≤ ε
            have hrev : x.2.2.reverse.slope = -x.2.2.slope := rfl
            rw [hrev, show -x.2.2.slope - (θ v - θ u)
                = -(x.2.2.slope - (θ u - θ v)) by ring, abs_neg]
            rw [← hp.1, ← hp.2]; exact hε x.1 x.2.1 x.2.2 hmem (by rw [hp.1, hp.2]; exact hne.symm)
        | none => rw [hf2] at hwp; simp at hwp
  intro h
  rw [blindBlueSolve_snd_eq]
  exact exactGraphBlue_cut_bound hcov hε0 hθ0 hw0 hconn_w ha_err h

omit [Fintype H] in
/-- **Symbolic clock-offset extrapolation error (`unifiedOffsetFromSender_err_le_general`):**
bounds `|unifiedOffsetFromSender cfg h st t - off_true|` for a remote host `h ≠ cfg.sender`
holding `st.sync = some info`, with physical reference slope `|sl_ref| ≤ 2 * maxRelSkew`,
offset error `|info.off - off_ref| ≤ ε_off`, slope error `|info.slope - sl_ref| ≤ ε_sl`,
reading error `|t - c_h| ≤ ε_read`, and clock-wander linearization
`|off_true - (off_ref + sl_ref * (c_s - info.refTime))| ≤ ε_w` (where `c_h - c_s = off_true`). -/
theorem unifiedOffsetFromSender_err_le_general (cfg : UnifiedConfig H R ℝ) {h : H}
    (hh : h ≠ cfg.sender) (st : UnifiedState H R ℝ) {info : SyncInfo R ℝ}
    (hsync : st.sync = some info)
    {t c_h c_s off_true off_ref sl_ref ε_off ε_sl ε_read ε_w Δs : ℝ}
    (hsl_ref_bd : |sl_ref| ≤ 2 * maxRelSkew)
    (hrel : c_h - c_s = off_true)
    (hoff : |info.off - off_ref| ≤ ε_off)
    (hsl : |info.slope - sl_ref| ≤ ε_sl)
    (hread : |t - c_h| ≤ ε_read)
    (hdt : |c_s - info.refTime| ≤ Δs)
    (hw : |off_true - (off_ref + sl_ref * (c_s - info.refTime))| ≤ ε_w) :
    |unifiedOffsetFromSender cfg h st t - off_true|
      ≤ (1 / (1 - 2 * maxRelSkew))
          * (ε_off + ε_w + (2 * maxRelSkew) * ε_read + ε_sl * Δs) := by
  unfold unifiedOffsetFromSender
  rw [ite_eq_right hh, hsync]; dsimp only
  set s := max (-(2 * maxRelSkew)) (min (2 * maxRelSkew) info.slope)
  have hs_le : |s| ≤ 2 * maxRelSkew := by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by unfold maxRelSkew; norm_num) (min_le_left _ _)⟩
  have hS0 : (0 : ℝ) ≤ 2 * maxRelSkew := by unfold maxRelSkew; norm_num
  have hden_ge : 1 - 2 * maxRelSkew ≤ 1 + s := by linarith [(abs_le.mp hs_le).1]
  have hden_pos : 0 < 1 + s := by unfold maxRelSkew at hden_ge; linarith
  have hs_sub : |s - sl_ref| ≤ ε_sl := by
    have hrb := abs_le.mp hsl_ref_bd
    have hcl : |s - sl_ref| ≤ |info.slope - sl_ref| := by
      dsimp only [s]
      by_cases hhi : 2 * maxRelSkew ≤ info.slope
      · rw [min_eq_left hhi, max_eq_right (by unfold maxRelSkew; norm_num)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right (le_of_not_ge hhi)]
        by_cases hlo : info.slope ≤ -(2 * maxRelSkew)
        · rw [max_eq_left hlo, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_right (le_of_not_ge hlo)]
    exact hcl.trans hsl
  have hnum : (info.off + s * (t - info.off - info.refTime) / (1 + s)) - off_true
      = ((info.off - off_ref)
          - (off_true - (off_ref + sl_ref * (c_s - info.refTime)))
          + s * (t - c_h)
          + (s - sl_ref) * (c_s - info.refTime)) / (1 + s) := by
    field_simp [hden_pos.ne']
    have : c_h = c_s + off_true := by linarith
    rw [this]; ring
  rw [hnum, abs_div, abs_of_pos hden_pos, one_div_mul_eq_div]
  have htri : |(info.off - off_ref)
        - (off_true - (off_ref + sl_ref * (c_s - info.refTime)))
        + s * (t - c_h)
        + (s - sl_ref) * (c_s - info.refTime)|
      ≤ ε_off + ε_w + (2 * maxRelSkew) * ε_read + ε_sl * Δs := by
    have h1 := abs_add_le
      ((info.off - off_ref) - (off_true - (off_ref + sl_ref * (c_s - info.refTime)))
        + s * (t - c_h))
      ((s - sl_ref) * (c_s - info.refTime))
    have h2 := abs_add_le
      ((info.off - off_ref) - (off_true - (off_ref + sl_ref * (c_s - info.refTime))))
      (s * (t - c_h))
    have h3 := abs_sub (info.off - off_ref) (off_true - (off_ref + sl_ref * (c_s - info.refTime)))
    have h4 : |s * (t - c_h)| ≤ (2 * maxRelSkew) * ε_read := by
      rw [abs_mul]; exact mul_le_mul hs_le hread (abs_nonneg _) hS0
    have h5 : |(s - sl_ref) * (c_s - info.refTime)| ≤ ε_sl * Δs := by
      rw [abs_mul]; exact mul_le_mul hs_sub hdt (abs_nonneg _) ((abs_nonneg _).trans hs_sub)
    linarith
  have hnum_nn : 0 ≤ ε_off + ε_w + (2 * maxRelSkew) * ε_read + ε_sl * Δs :=
    (abs_nonneg _).trans htri
  exact (div_le_div_of_nonneg_right htri hden_pos.le).trans
    (div_le_div_of_nonneg_left hnum_nn (by unfold maxRelSkew; norm_num) hden_ge)

end ExactGraphBlueCutBound

/-! ## Section 2: Zero-hypothesis control-plane monotonicity & `capRef` liveness -/

section ControlPlaneLiveness

variable [DecidableEq H]

private theorem runUnifiedHostStep_append_liv (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (vs : List (HostEvent H R ℝ)) (e : HostEvent H R ℝ) :
    runUnifiedHostStep Nat.floor Int.floor cfg up h (vs ++ [e])
      = unifiedStepHost Nat.floor Int.floor cfg up h
          (runUnifiedHostStep Nat.floor Int.floor cfg up h vs).1 e := by
  unfold runUnifiedHostStep; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem unifiedHostStateAt_succ_cases_liv (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (m : ℕ) :
    unifiedHostStateAt dep lookahead c u knobs w la h (m + 1)
      = unifiedHostStateAt dep lookahead c u knobs w la h m
    ∨ ∃ obs, unifiedHostStateAt dep lookahead c u knobs w la h (m + 1)
      = (unifiedStepHost Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h
          (unifiedHostStateAt dep lookahead c u knobs w la h m)
          (toHostEvent ⟨(w.clock h).read
            ((unifiedSolution dep lookahead c u knobs).eventTime w la m), obs⟩)).1 := by
  obtain ⟨h₀, obs, hv, -, -⟩ :=
    states_succ_cases (unifiedSolution dep lookahead c u knobs) w la m
  by_cases hh : h = h₀
  · subst hh; refine Or.inr ⟨obs, ?_⟩; unfold unifiedHostStateAt
    rw [hv, Function.update_self, List.map_append, List.map_singleton,
      runUnifiedHostStep_append_liv]
  · exact Or.inl (by unfold unifiedHostStateAt; rw [hv, Function.update_of_ne hh])

private theorem arrival_step_views_self_liv {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {n q : ℕ} {m : InFlight H (Msg × CodedSend)}
    (he : earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
      = some (.arrival q))
    (hq : (σ.states w la n).inFlight[q]? = some m) :
    (σ.states w la (n + 1)).views m.destination
      = (σ.states w la n).views m.destination ++ [⟨(w.clock m.destination).read m.arrival,
          .received m.origin m.contents ((σ.states w la n).brought m)
            ((w.clock m.destination).read m.reached)⟩] := by
  have hfl : ∀ (held : Finset ℕ) (l : List (H × (Msg × CodedSend))) (s : CodedState H R Msg),
      (l.foldl (fun s' x => s'.send w m.destination m.arrival x.1 x.2.1 (x.2.2.authorize held))
        s).views = s.views := by
    intro held l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro s; rw [List.foldl_cons, ih]; unfold CodedState.send
        cases w.network.deliver m.destination a.1 m.arrival (s.sentCount m.destination a.1) <;> rfl
  change ((σ.states w la n).step σ w la).views m.destination = _
  unfold CodedState.step; rw [he]; dsimp only; rw [hq]; dsimp only [CodedState.handle]
  unfold CodedState.sendAll; rw [hfl]; simp [CodedState.observe]

private theorem unifiedStepHost_fields_mono (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ) :
    let st' := (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1
    ((st'.capRef = st.capRef ∧ st'.capRefRx = st.capRefRx)
        ∨ (st'.capRef.isSome = true ∧ st'.capRefRx = ev.reading))
      ∧ (st'.pongFence = st.pongFence ∨ ∃ t1 t3, st'.pongFence = some (t1, t3, ev.reading))
      ∧ (∀ m, st.rxMax = some m → ∃ m', st'.rxMax = some m' ∧ m ≤ m') := by
  rcases ev with ⟨now, obs⟩
  dsimp only
  unfold unifiedStepHost
  dsimp only
  set s0 := if st.ticking then st else { st with epochStart := now }
  have hs0 : s0.capRef = st.capRef ∧ s0.capRefRx = st.capRefRx
      ∧ s0.pongFence = st.pongFence ∧ s0.rxMax = st.rxMax := by
    dsimp only [s0]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  suffices hgoal :
      let res := match obs with
        | .handed frames reported => unifiedStepHanded cfg up h s0 now frames reported
        | .asked r outputs reported => unifiedStepAsked Nat.floor cfg up h s0 now r outputs reported
        | .received origin contents brought stamp =>
            unifiedStepReceived cfg up h s0 now origin contents brought stamp
        | .timer => unifiedStepTimer cfg up h s0 now
      ((res.state.capRef = s0.capRef ∧ res.state.capRefRx = s0.capRefRx)
          ∨ (res.state.capRef.isSome = true ∧ res.state.capRefRx = now))
        ∧ (res.state.pongFence = s0.pongFence ∨ ∃ t1 t3, res.state.pongFence = some (t1, t3, now))
        ∧ (∀ m, s0.rxMax = some m → ∃ m', res.state.rxMax = some m' ∧ m ≤ m') by
    cases obs <;> dsimp only at hgoal ⊢ <;>
      exact ⟨hgoal.1.imp (fun h => ⟨h.1.trans hs0.1, h.2.trans hs0.2.1⟩) id,
        hgoal.2.1.imp (fun h => h.trans hs0.2.2.1) id,
        fun m hm => hgoal.2.2 m (hs0.2.2.2.trans hm)⟩
  cases obs with
  | handed frames reported =>
      dsimp only; unfold unifiedStepHanded; dsimp only
      refine ⟨?_, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
      split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  | asked r outputs reported =>
      exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
  | timer =>
      dsimp only; unfold unifiedStepTimer; dsimp only
      split_ifs <;> exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
  | received origin contents brought stamp =>
      dsimp only; unfold unifiedStepReceived; dsimp only
      cases contents with
      | ping _ =>
          dsimp only
          split_ifs <;> exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
      | pong t1 t2 t3 =>
          dsimp only; unfold unifiedReceivePong; dsimp only
          by_cases hh : h = cfg.sender
          · simp only [hh, ↓reduceIte]
            cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base now _ <;>
              exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
          · simp only [hh, ↓reduceIte]; split_ifs
            · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨t1, t3, rfl⟩, fun m hm => ⟨m, hm, le_rfl⟩⟩
            · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
      | edgeReport _ _ =>
          dsimp only
          split_ifs <;> exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
      | sync info =>
          dsimp only; split_ifs
          · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
          · unfold unifiedApplySync; dsimp only
            split_ifs <;> exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
      | audio seq first capRead tgtLat fresh info =>
          dsimp only; split_ifs
          · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
          · have happ_same : ∀ (s1 : UnifiedState H R ℝ),
                (unifiedApplySync up.knobs.latGrid s1 info).capRef = s1.capRef
                ∧ (unifiedApplySync up.knobs.latGrid s1 info).capRefRx = s1.capRefRx
                ∧ (unifiedApplySync up.knobs.latGrid s1 info).pongFence = s1.pongFence
                ∧ (unifiedApplySync up.knobs.latGrid s1 info).rxMax = s1.rxMax := fun s1 => by
              unfold unifiedApplySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
            have h1 := happ_same { s0 with held := addHeld up.base.cacheCap s0.held brought }
            unfold unifiedReceiveAudio; dsimp only
            refine ⟨?_, Or.inl h1.2.2.1, fun m hm => ?_⟩
            · split_ifs
              · exact Or.inr ⟨rfl, rfl⟩
              · exact Or.inl ⟨h1.1, h1.2.1⟩
            · have hrx : (unifiedApplySync up.knobs.latGrid
                  { s0 with held := addHeld up.base.cacheCap s0.held brought } info).rxMax
                  = some m := h1.2.2.2.trans hm
              rw [hrx]; exact ⟨_, rfl, le_max_right _ _⟩
      | feedback _ _ _ =>
          dsimp only; split_ifs
          · unfold unifiedReceiveFeedback; dsimp only
            exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩
          · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl, fun m hm => ⟨m, hm, le_rfl⟩⟩

private theorem runUnifiedHostStep_time_le_of_sorted (cfg : UnifiedConfig H R ℝ)
    (up : UnifiedParams ℝ) (h : H) :
    ∀ (evs : List (HostEvent H R ℝ)) (t : ℝ),
      (∀ e ∈ evs, e.reading ≤ t) →
        ((runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1.capRef.isSome = true →
          (runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1.capRefRx ≤ t)
        ∧ (∀ t1 t3 t4, (runUnifiedHostStep Nat.floor Int.floor cfg up h evs).1.pongFence
            = some (t1, t3, t4) → t4 ≤ t) := by
  intro evs
  induction evs using List.reverseRecOn with
  | nil =>
      intro t _
      exact ⟨fun h => by simp [runUnifiedHostStep, UnifiedState.init] at h,
        fun _ _ _ h => by simp [runUnifiedHostStep, UnifiedState.init] at h⟩
  | append_singleton xs x ih =>
      intro t hle
      have hx_le_t : x.reading ≤ t := hle x (List.mem_append_right _ (List.mem_singleton_self x))
      have hih_t := ih t fun e he => hle e (List.mem_append_left _ he)
      rw [runUnifiedHostStep_append_liv]
      obtain ⟨hcr, hpf, _⟩ := unifiedStepHost_fields_mono cfg up h
        (runUnifiedHostStep Nat.floor Int.floor cfg up h xs).1 x
      refine ⟨fun hs => ?_, fun t1 t3 t4 hf => ?_⟩
      · rcases hcr with ⟨hc1, hc2⟩ | ⟨_, hc2⟩
        · rw [hc2]; exact hih_t.1 (hc1 ▸ hs)
        · rw [hc2]; exact hx_le_t
      · rcases hpf with hp1 | ⟨a, b, hp2⟩
        · exact hih_t.2 t1 t3 t4 (hp1 ▸ hf)
        · rw [hp2] at hf; injection hf with hf'; cases hf'; exact hx_le_t

private theorem unified_views_time_le_eventTime (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n : ℕ) :
    ∀ e ∈ (((unifiedSolution dep lookahead c u knobs).states w la n).views h).map toHostEvent,
      e.reading ≤ (w.clock h).read
        ((unifiedSolution dep lookahead c u knobs).eventTime w la n) := by
  set σ := unifiedSolution dep lookahead c u knobs
  induction n with
  | zero => intro e he; simp [CodedSolution.states, CodedState.start, State.start] at he
  | succ m ih =>
      intro e he
      obtain ⟨h₀, obs, hv, -, -⟩ := states_succ_cases σ w la m
      have hmono : (w.clock h).read (σ.eventTime w la m)
          ≤ (w.clock h).read (σ.eventTime w la (m + 1)) :=
        (w.clock h).strictMono.monotone (σ.eventTime_mono w la (Nat.le_succ m))
      rw [hv] at he
      by_cases hh : h = h₀
      · subst hh; rw [Function.update_self, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton] at he
        rcases he with hm | rfl
        · exact (ih e hm).trans hmono
        · exact hmono
      · rw [Function.update_of_ne hh] at he; exact (ih e he).trans hmono

/-- **Run-level `capRef` persistence and `capRefRx` monotonicity
(`unifiedHostStateAt_capRef_mono`):**
once `st.capRef` is populated at step `n₁`, it remains populated at every step `n₂ ≥ n₁` and its
host-clock receipt timestamp `st.capRefRx` never moves backward. -/
theorem unifiedHostStateAt_capRef_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    (stAt n₁).capRef.isSome = true →
      (stAt n₂).capRef.isSome = true ∧ (stAt n₁).capRefRx ≤ (stAt n₂).capRefRx := by
  intro stAt hsome
  induction n₂, hle using Nat.le_induction with
  | base => exact ⟨hsome, le_rfl⟩
  | succ m _ ih =>
      obtain ⟨hsm, hrxm⟩ := ih
      rcases unifiedHostStateAt_succ_cases_liv dep lookahead c u knobs w la h m with
        heq | ⟨obs, heq⟩
      · dsimp only [stAt] at hsm hrxm ⊢; rw [heq]; exact ⟨hsm, hrxm⟩
      · have hbd := runUnifiedHostStep_time_le_of_sorted (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h
          ((((unifiedSolution dep lookahead c u knobs).states w la m).views h).map toHostEvent)
          ((w.clock h).read ((unifiedSolution dep lookahead c u knobs).eventTime w la m))
          (unified_views_time_le_eventTime dep lookahead c u knobs w la h m)
        have hstep := (unifiedStepHost_fields_mono (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h (stAt m)
          (toHostEvent ⟨(w.clock h).read
            ((unifiedSolution dep lookahead c u knobs).eventTime w la m), obs⟩)).1
        dsimp only [stAt] at hsm hrxm hstep ⊢
        rw [heq]
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hsm, h2 ▸ hrxm⟩
        · exact ⟨h1, hrxm.trans (h2 ▸ hbd.1 hsm)⟩

/-- **Run-level `pongFence` persistence and monotonicity (`unifiedHostStateAt_pongFence_mono`):**
once `st.pongFence = some (t1, t3, t4)` at step `n₁`, it remains `some` at every `n₂ ≥ n₁` with
`t4 ≤ t4'`. -/
theorem unifiedHostStateAt_pongFence_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) {t1 t3 t4 : ℝ} :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    (stAt n₁).pongFence = some (t1, t3, t4) →
      ∃ t1' t3' t4', (stAt n₂).pongFence = some (t1', t3', t4') ∧ t4 ≤ t4' := by
  intro stAt hpf
  induction n₂, hle using Nat.le_induction with
  | base => exact ⟨t1, t3, t4, hpf, le_rfl⟩
  | succ m _ ih =>
      obtain ⟨t1', t3', t4', hpfm, ht4⟩ := ih
      rcases unifiedHostStateAt_succ_cases_liv dep lookahead c u knobs w la h m with
        heq | ⟨obs, heq⟩
      · dsimp only [stAt] at hpfm ⊢; rw [heq]; exact ⟨t1', t3', t4', hpfm, ht4⟩
      · have hbd := runUnifiedHostStep_time_le_of_sorted (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h
          ((((unifiedSolution dep lookahead c u knobs).states w la m).views h).map toHostEvent)
          ((w.clock h).read ((unifiedSolution dep lookahead c u knobs).eventTime w la m))
          (unified_views_time_le_eventTime dep lookahead c u knobs w la h m)
        have hstep := (unifiedStepHost_fields_mono (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h (stAt m)
          (toHostEvent ⟨(w.clock h).read
            ((unifiedSolution dep lookahead c u knobs).eventTime w la m), obs⟩)).2.1
        dsimp only [stAt] at hpfm hstep ⊢
        rw [heq]
        rcases hstep with hp | ⟨a, b, hp⟩
        · exact ⟨t1', t3', t4', hp ▸ hpfm, ht4⟩
        · exact ⟨a, b, _, hp, ht4.trans (hbd.2 t1' t3' t4' hpfm)⟩

/-- **Run-level `rxMax` monotonicity (`unifiedHostStateAt_rxMax_mono`):**
`st.rxMax` is monotonically non-decreasing across all steps of any run. -/
theorem unifiedHostStateAt_rxMax_mono (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) {n₁ n₂ m₁ : ℕ}
    (hle : n₁ ≤ n₂) :
    let stAt := unifiedHostStateAt dep lookahead c u knobs w la h
    (stAt n₁).rxMax = some m₁ → ∃ m₂, (stAt n₂).rxMax = some m₂ ∧ m₁ ≤ m₂ := by
  intro stAt hm₁
  induction n₂, hle using Nat.le_induction with
  | base => exact ⟨m₁, hm₁, le_rfl⟩
  | succ k _ ih =>
      obtain ⟨mk, hmk, hle_k⟩ := ih
      rcases unifiedHostStateAt_succ_cases_liv dep lookahead c u knobs w la h k with
        heq | ⟨obs, heq⟩
      · dsimp only [stAt] at hmk ⊢; rw [heq]; exact ⟨mk, hmk, hle_k⟩
      · obtain ⟨mk', hmk', hle'⟩ := (unifiedStepHost_fields_mono (UnifiedConfig.ofDeployment dep)
          (paramsOfDeployment dep lookahead c u knobs) h (stAt k) _).2.2 mk hmk
        dsimp only [stAt] at hmk' ⊢; rw [heq]; exact ⟨mk', hmk', hle_k.trans hle'⟩

/-- **Pong-fence installation (`unifiedHostStateAt_pongFence_of_pong_arrival`):**
when remote host `h ≠ dep.sender` receives a `.pong` from `dep.sender` whose RTT fits inside
`(2 * up.base.maxLat + knobs.ageSlack) * physRateBound`, `st.pongFence` is populated with
`t4 ≥ now(n)` at every subsequent step `n' ≥ n + 1`. -/
theorem unifiedHostStateAt_pongFence_of_pong_arrival (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    {h : H} (hh : h ≠ dep.sender) {n q : ℕ} {m : InFlight H (Msg H R ℝ × CodedSend)}
    {t1 t2 t3 : ℝ} :
    let σ := unifiedSolution dep lookahead c u knobs
    let up := paramsOfDeployment dep lookahead c u knobs
    let cs := σ.states w la n
    let now := (w.clock h).read m.arrival
    earliest (cs.toState.key w) cs.toState.due = some (.arrival q) →
      cs.inFlight[q]? = some m → m.origin = dep.sender → m.destination = h →
      m.contents.1 = .pong t1 t2 t3 →
      now - t1 ≤ (2 * up.base.maxLat + knobs.ageSlack) * physRateBound →
      ∀ {n' : ℕ}, n + 1 ≤ n' →
        ∃ t1' t3' t4',
          (unifiedHostStateAt dep lookahead c u knobs w la h n').pongFence = some (t1', t3', t4')
            ∧ now ≤ t4' := by
  intro σ up cs now he hq horig hdst hmsg hrtt n' hn'
  have hpf1 : (unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)).pongFence
      = some (t1, t3, now) := by
    have hv := hdst ▸ arrival_step_views_self_liv σ w la he hq
    unfold unifiedHostStateAt
    rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_liv]
    unfold unifiedStepHost toHostEvent toObs
    simp only [hmsg, horig, unifiedStepReceived, unifiedReceivePong,
      show h ≠ (UnifiedConfig.ofDeployment dep).sender from hh, ↓reduceIte]
    have hcond : dep.sender = (UnifiedConfig.ofDeployment dep).sender
        ∧ now - t1
            ≤ (2 * (paramsOfDeployment dep lookahead c u knobs).base.maxLat
                + (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack) * physRateBound :=
      ⟨rfl, hrtt⟩
    rw [ite_eq_left hcond]
  exact unifiedHostStateAt_pongFence_mono dep lookahead c u knobs w la h hn' hpf1

/-- **Zero-reordering `capRef` freshness from a single fenced audio arrival
(`unifiedHostStateAt_capRef_fresh_of_audio`):** whenever remote host `h ≠ dep.sender` receives an
`.audio seq ...` from `dep.sender` at step `n` with `st.rxMax.all (· ≤ seq)` and fresh `pongFence`
within `fenceCap`, `st.capRef` is populated and `now(n) ≤ st.capRefRx` for all `n' ≥ n + 1`. -/
theorem unifiedHostStateAt_capRef_fresh_of_audio (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+)
    {h : H} (hh : h ≠ dep.sender) {n q seq first : ℕ}
    {m : InFlight H (Msg H R ℝ × CodedSend)} {capRead tgtLat t1 t3 t4 : ℝ} {fresh : Bool}
    {info : SyncInfo R ℝ} :
    let σ := unifiedSolution dep lookahead c u knobs
    let cfg := UnifiedConfig.ofDeployment dep
    let up := paramsOfDeployment dep lookahead c u knobs
    let cs := σ.states w la n
    let st := unifiedHostStateAt dep lookahead c u knobs w la h n
    let now := (w.clock h).read m.arrival
    let fenceCap := (2 * up.base.maxLat + 2 * cfg.capBufDur + 2 * up.base.tick
      + 2 * knobs.ageSlack) * physRateBound
    earliest (cs.toState.key w) cs.toState.due = some (.arrival q) →
      cs.inFlight[q]? = some m → m.origin = dep.sender → m.destination = h →
      m.contents.1 = .audio seq first capRead tgtLat fresh info →
      st.pongFence = some (t1, t3, t4) →
      st.rxMax.all (· ≤ seq) = true →
      now - t4 ≤ fenceCap → t3 - capRead ≤ fenceCap →
      ∀ {n' : ℕ}, n + 1 ≤ n' →
        (unifiedHostStateAt dep lookahead c u knobs w la h n').capRef.isSome = true
          ∧ now ≤ (unifiedHostStateAt dep lookahead c u knobs w la h n').capRefRx := by
  intro σ cfg up cs st now fenceCap he hq horig hdst hmsg hpf hseq hc1 hc2 n' hn'
  have h1 : (unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)).capRef
        = some (first, capRead, tgtLat)
      ∧ (unifiedHostStateAt dep lookahead c u knobs w la h (n + 1)).capRefRx = now := by
    have hv := hdst ▸ arrival_step_views_self_liv σ w la he hq
    unfold unifiedHostStateAt
    rw [hv, List.map_append, List.map_singleton, runUnifiedHostStep_append_liv]
    unfold unifiedStepHost toHostEvent toObs
    have hcond : ¬ (h = (UnifiedConfig.ofDeployment dep).sender
        ∨ dep.sender ≠ (UnifiedConfig.ofDeployment dep).sender) :=
      fun hc => hc.elim hh (· rfl)
    simp only [hmsg, horig, unifiedStepReceived, hcond, ↓reduceIte]
    have h0_pf : ∀ s : UnifiedState H R ℝ, s.pongFence = some (t1, t3, t4) →
        (unifiedApplySync (paramsOfDeployment dep lookahead c u knobs).knobs.latGrid
            s info).pongFence = some (t1, t3, t4) := fun s hs => by
      unfold unifiedApplySync; dsimp only; split_ifs <;> exact hs
    have h0_rx : ∀ s : UnifiedState H R ℝ, s.rxMax.all (· ≤ seq) = true →
        (unifiedApplySync (paramsOfDeployment dep lookahead c u knobs).knobs.latGrid
            s info).rxMax.all (· ≤ seq) = true := fun s hs => by
      unfold unifiedApplySync; dsimp only; split_ifs <;> exact hs
    set s0 := if (unifiedHostStateAt dep lookahead c u knobs w la h n).ticking
      then unifiedHostStateAt dep lookahead c u knobs w la h n
      else { unifiedHostStateAt dep lookahead c u knobs w la h n with epochStart := now }
    have hs0_pf : s0.pongFence = some (t1, t3, t4) := by
      dsimp only [s0]; split_ifs <;> exact hpf
    have hs0_rx : s0.rxMax.all (· ≤ seq) = true := by
      dsimp only [s0]; split_ifs <;> exact hseq
    exact unifiedReceiveAudio_updates_capRef_of_pongFence cfg knobs up.base h _ now seq first
      capRead tgtLat _ t1 t3 t4 (h0_pf _ hs0_pf) (h0_rx _ hs0_rx) hc1 hc2
  have hmono := unifiedHostStateAt_capRef_mono dep lookahead c u knobs w la h hn'
    (by rw [h1.1]; rfl)
  exact ⟨hmono.1, h1.2 ▸ hmono.2⟩

private theorem unifiedStepHost_rxMax_le (cfg : UnifiedConfig H R ℝ) (up : UnifiedParams ℝ)
    (h : H) (st : UnifiedState H R ℝ) (ev : HostEvent H R ℝ) (M : ℕ)
    (hpre : st.rxMax.all (· ≤ M) = true)
    (hev : ∀ origin seq first capRead tgtLat fresh info brought stamp,
      ev.obs = .received origin (.audio seq first capRead tgtLat fresh info) brought stamp →
        origin = cfg.sender → h ≠ cfg.sender →
          seq ≤ M ∧ ∀ j ∈ brought, j / cfg.capBlock ≤ M) :
    (unifiedStepHost Nat.floor Int.floor cfg up h st ev).1.rxMax.all (· ≤ M) = true := by
  rcases ev with ⟨now, obs⟩
  unfold unifiedStepHost; dsimp only
  set s0 := if st.ticking then st else { st with epochStart := now }
  have hs0 : s0.rxMax.all (· ≤ M) = true := by dsimp only [s0]; split_ifs <;> exact hpre
  cases obs with
  | handed frames reported =>
      dsimp only; unfold unifiedStepHanded; dsimp only; exact hs0
  | asked r outputs reported => exact hs0
  | timer => dsimp only; unfold unifiedStepTimer; dsimp only; split_ifs <;> exact hs0
  | received origin contents brought stamp =>
      dsimp only; unfold unifiedStepReceived; dsimp only
      cases contents with
      | ping _ => dsimp only; split_ifs <;> exact hs0
      | pong _ _ _ =>
          dsimp only; unfold unifiedReceivePong; dsimp only
          by_cases hh : h = cfg.sender
          · simp only [hh, ↓reduceIte]
            cases unifiedPeerEdge up.knobs.slopeGridHalf up.knobs.knotEnds up.knobs.slopePenFrac
              up.base now _ <;> exact hs0
          · simp only [hh, ↓reduceIte]; split_ifs <;> exact hs0
      | edgeReport _ _ => dsimp only; split_ifs <;> exact hs0
      | sync info =>
          dsimp only; split_ifs
          · exact hs0
          · unfold unifiedApplySync; dsimp only; split_ifs <;> exact hs0
      | audio seq first capRead tgtLat fresh info =>
          dsimp only; split_ifs with hc
          · exact hs0
          · push Not at hc
            obtain ⟨hseq, hbr⟩ := hev origin seq first capRead tgtLat fresh info brought stamp
              rfl hc.2 hc.1
            have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ M → (∀ x ∈ l, x ≤ M) →
                l.foldl max acc ≤ M := fun l => by
              induction l with
              | nil => intro acc ha _; exact ha
              | cons a tl ih =>
                  intro acc ha hall
                  exact ih _ (max_le ha (hall a (List.mem_cons_self ..)))
                    fun x hx => hall x (List.mem_cons_of_mem a hx)
            have hmax : (brought.map fun n => n / cfg.capBlock).dedup.foldl max seq ≤ M := by
              refine hfold _ _ hseq fun x hx => ?_
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
              exact hbr j hj
            have happ : ∀ s1 : UnifiedState H R ℝ, s1.rxMax.all (· ≤ M) = true →
                (unifiedApplySync up.knobs.latGrid s1 info).rxMax.all (· ≤ M) = true :=
              fun s1 hs1 => by unfold unifiedApplySync; dsimp only; split_ifs <;> exact hs1
            have h1 := happ { s0 with held := addHeld up.base.cacheCap s0.held brought } hs0
            unfold unifiedReceiveAudio; dsimp only
            cases hrx : (unifiedApplySync up.knobs.latGrid
                { s0 with held := addHeld up.base.cacheCap s0.held brought } info).rxMax with
            | none => simp only [Option.all_some, Option.getD_none, decide_eq_true_eq]
                      exact max_le hmax hmax
            | some m =>
                rw [hrx] at h1; simp only [Option.all_some, decide_eq_true_eq] at h1 ⊢
                exact max_le hmax h1
      | feedback _ _ _ =>
          dsimp only; split_ifs
          · unfold unifiedReceiveFeedback; dsimp only; exact hs0
          · exact hs0

/-- **Zero-reordering `rxMax` upper bound (`unifiedHostStateAt_rxMax_le_of_all_audio_le`):**
if every `.audio seq ...` event received by `h ≠ dep.sender` from `dep.sender` in `views h` at step
`n` has `seq ≤ M` and every delivered frame `j ∈ brought` satisfies `j / dep.devBlockSize none ≤ M`,
then `(stAt n).rxMax.all (· ≤ M) = true` — requiring zero FIFO delivery. -/
theorem unifiedHostStateAt_rxMax_le_of_all_audio_le (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (u : ℝ) (knobs : UnifiedKnobs ℝ) (w : World H R) (la : ℕ+) (h : H) (n M : ℕ)
    (hbound : ∀ e ∈ ((unifiedSolution dep lookahead c u knobs).states w la n).views h,
      ∀ seq first capRead tgtLat fresh info cs brought stamp,
        e.observation = .received dep.sender
          (Msg.audio seq first capRead tgtLat fresh info, cs) brought stamp →
            seq ≤ M ∧ ∀ j ∈ brought, j / dep.devBlockSize none ≤ M) :
    (unifiedHostStateAt dep lookahead c u knobs w la h n).rxMax.all (· ≤ M) = true := by
  unfold unifiedHostStateAt
  have hcb : (UnifiedConfig.ofDeployment dep).capBlock = dep.devBlockSize none :=
    Nat.max_eq_right (dep.devBlockSize_pos none)
  suffices haux : ∀ (evs : List (HostEvent H R ℝ)),
      (∀ e ∈ evs, ∀ origin seq first capRead tgtLat fresh info brought stamp,
        e.obs = .received origin (.audio seq first capRead tgtLat fresh info) brought stamp →
          origin = (UnifiedConfig.ofDeployment dep).sender →
          h ≠ (UnifiedConfig.ofDeployment dep).sender →
            seq ≤ M ∧ ∀ j ∈ brought, j / (UnifiedConfig.ofDeployment dep).capBlock ≤ M) →
      (runUnifiedHostStep Nat.floor Int.floor (UnifiedConfig.ofDeployment dep)
        (paramsOfDeployment dep lookahead c u knobs) h evs).1.rxMax.all (· ≤ M) = true by
    refine haux _ fun e he origin seq first capRead tgtLat fresh info brought stamp hobs ho _ => ?_
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he
    cases hobs_ev : ev.observation with
    | handed _ _ => simp [toHostEvent, toObs, hobs_ev] at hobs
    | asked _ _ _ => simp [toHostEvent, toObs, hobs_ev] at hobs
    | timer => simp [toHostEvent, toObs, hobs_ev] at hobs
    | received orig contents br stp =>
        simp only [toHostEvent, toObs, hobs_ev, Obs.received.injEq] at hobs
        obtain ⟨rfl, hc, rfl, rfl⟩ := hobs
        have hho : orig = dep.sender := ho
        subst hho
        rcases contents with ⟨msg, cs⟩
        dsimp only at hc; subst hc
        obtain ⟨hs, hb⟩ := hbound ev hev seq first capRead tgtLat fresh info cs br stp hobs_ev
        refine ⟨hs, fun j hj => ?_⟩
        rw [hcb]; exact hb j ((Finset.mem_sort _).mp hj)
  intro evs
  induction evs using List.reverseRecOn with
  | nil => intro _; simp [runUnifiedHostStep, UnifiedState.init]
  | append_singleton xs x ih =>
      intro hall
      rw [runUnifiedHostStep_append_liv]
      refine unifiedStepHost_rxMax_le _ _ h _ x M
        (ih fun e he => hall e (List.mem_append_left _ he))
        (hall x (List.mem_append_right _ (List.mem_singleton_self x)))

end ControlPlaneLiveness

/-! ## Section 3: Symbolic `TubeOk` sufficiency & per-block bad-entry counting -/

section TubeSufficiencyAndBlockCount

variable [DecidableEq H]

/-- **Symbolic `TubeOk` sufficiency (`unifiedAskedGuard_true_of_tube`):**
proves `∀ x, |x - X| ≤ R_tube → unifiedAskedGuard ... st now x = true` whenever `st.ready = true`,
`st.capRef = some (ref, refRead, tgtLat)` is fresh within `(maxLat + ageSlack) * physRateBound`,
`[X - R_tube, X + R_tube]` is nonnegative and age-bounded around `ref`, and every capture block
covering `[⌊X - R_tube⌋, ⌊X + R_tube⌋ + lookahead)` lies in `InHeld st.held`. -/
theorem unifiedAskedGuard_true_of_tube (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (u : ℝ) (knobs : UnifiedKnobs ℝ) (h : H) (st : UnifiedState H R ℝ) {now X R_tube : ℝ}
    {ref : ℕ} {refRead tgtLat : ℝ}
    (hready : st.ready = true)
    (hcapRef : st.capRef = some (ref, refRead, tgtLat))
    (hfresh : now - st.capRefRx
      ≤ ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack) * physRateBound)
    (hnn : 0 ≤ X - R_tube)
    (hage_lo : (ref : ℝ)
      ≤ (X - R_tube) + ((paramsOfDeployment dep lookahead c u knobs).base.maxLat + knobs.ageSlack)
          * dep.rate)
    (hage_hi : X + R_tube ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ))
    (hheld : ∀ j : ℕ, X - R_tube - (lookahead : ℕ) < (j : ℝ) →
      (j : ℝ) < X + R_tube + (lookahead : ℕ) → InHeld st.held j) :
    ∀ x : ℝ, |x - X| ≤ R_tube →
      unifiedAskedGuard dep lookahead c u knobs h st now x = true := by
  intro x hx
  have hx_lo : X - R_tube ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_hi : x ≤ X + R_tube := by linarith [(abs_le.mp hx).2]
  have hx_nn : 0 ≤ x := le_trans hnn hx_lo
  have hcp : candPlayable Nat.floor (paramsOfDeployment dep lookahead c u knobs).base.lookahead
      st.held x = true := by
    refine (candPlayable_eq_true_iff lookahead st.held x).mpr ⟨hx_nn, fun j hj => ?_⟩
    exact hheld j (by linarith [(abs_lt.mp hj).1]) (by linarith [(abs_lt.mp hj).2])
  have hage : unifiedAgeBounded (UnifiedConfig.ofDeployment dep).rate
      (UnifiedConfig.ofDeployment dep).capBlock
      (paramsOfDeployment dep lookahead c u knobs).base.lookahead
      (paramsOfDeployment dep lookahead c u knobs).base.maxLat
      (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack st.capRef x = true := by
    unfold unifiedAgeBounded
    rw [hcapRef, show (UnifiedConfig.ofDeployment dep).capBlock = dep.devBlockSize none from
      Nat.max_eq_right (dep.devBlockSize_pos none)]
    change decide ((ref : ℝ) ≤ x + ((paramsOfDeployment dep lookahead c u knobs).base.maxLat
      + knobs.ageSlack) * dep.rate
      ∧ x ≤ (ref : ℝ) + (dep.devBlockSize none : ℝ) + (lookahead : ℕ)) = true
    exact decide_eq_true ⟨by linarith, by linarith⟩
  have hfr' : decide (now - st.capRefRx
      ≤ ((paramsOfDeployment dep lookahead c u knobs).base.maxLat
        + (paramsOfDeployment dep lookahead c u knobs).knobs.ageSlack) * physRateBound) = true :=
    decide_eq_true hfresh
  unfold unifiedAskedGuard
  simp only [hready, Bool.or_true, hcp, hage, hfr', Bool.and_true]

open Classical in
/-- **Per-block bad-sample and bad-entry counting (`blockPred_bad_and_entry_le`):**
for ANY block size `0 < B_s` and ANY block-level predicate `GoodBlk : ℕ → Prop` lifted to samples
via `Good k := GoodBlk (k / B_s)`:
1. Total bad samples in `Finset.range K` is at most `B_s * NbadBlk`.
2. Total bad entries (`¬ Good j ∧ (j = 0 ∨ Good (j - 1))`) in `Finset.range K` is at most
   `NbadBlk` (at most ONE entry per bad playback block!). -/
theorem blockPred_bad_and_entry_le {B_s : ℕ} (hBs : 0 < B_s) (GoodBlk : ℕ → Prop) (K : ℕ) :
    let Good := fun k => GoodBlk (k / B_s)
    let NbadBlk := ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).card
    ((Finset.range K).filter fun k => ¬ Good k).card ≤ B_s * NbadBlk
      ∧ ((Finset.range K).filter fun j => ¬ Good j ∧ (j = 0 ∨ Good (j - 1))).card ≤ NbadBlk := by
  intro Good NbadBlk
  constructor
  · have hsub : ((Finset.range K).filter fun k => ¬ Good k)
        ⊆ (((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).biUnion
            fun b => Finset.Ico (b * B_s) ((b + 1) * B_s)) := by
      intro k hk
      obtain ⟨hkr, hng⟩ := Finset.mem_filter.mp hk
      have hk_lt := Finset.mem_range.mp hkr
      rw [Finset.mem_biUnion]
      refine ⟨k / B_s, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk_lt.le)), hng⟩,
        Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
      · exact Nat.div_mul_le_self k B_s
      · rw [Nat.add_mul, one_mul]
        have h1 := Nat.div_add_mod k B_s; have h2 := Nat.mod_lt k hBs
        rw [Nat.mul_comm] at h1; omega
    calc ((Finset.range K).filter fun k => ¬ Good k).card
        ≤ (((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).biUnion
            fun b => Finset.Ico (b * B_s) ((b + 1) * B_s)).card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ (Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b,
            (Finset.Ico (b * B_s) ((b + 1) * B_s)).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ (Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b, B_s := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      _ = B_s * NbadBlk := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · refine Finset.card_le_card_of_injOn (fun j => j / B_s) (fun j hj => ?_)
        (fun a ha b hb heq => ?_)
    · obtain ⟨hjr, hng, _⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hjr).le), hng⟩
    · have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      have hstart : ∀ j, ¬ Good j → (j = 0 ∨ Good (j - 1)) → j = (j / B_s) * B_s :=
        fun j hng hor => by
          rcases hor with rfl | hgprev
          · simp
          · by_contra hne
            have hle : (j / B_s) * B_s ≤ j := Nat.div_mul_le_self j B_s
            have hlt : (j / B_s) * B_s < j := lt_of_le_of_ne hle (Ne.symm hne)
            have hdiv : (j - 1) / B_s = j / B_s := by
              have h1 := Nat.div_add_mod j B_s
              have h2 := Nat.mod_lt j hBs
              have hmod_pos : 0 < j % B_s := by rw [Nat.mul_comm] at h1; omega
              have hsub : j - 1 = (j % B_s - 1) + B_s * (j / B_s) := by omega
              rw [hsub, Nat.add_mul_div_left _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
            exact hng (by dsimp only [Good] at hgprev ⊢; rwa [hdiv] at hgprev)
      have ha_eq := hstart a ha'.2.1 ha'.2.2
      have hb_eq := hstart b hb'.2.1 hb'.2.2
      dsimp only at heq
      rw [ha_eq, hb_eq, heq]

omit [DecidableEq H] in
/-- **Gauge-shifted raw target error bound (`unifiedRawTarget_err_le_of_est`):**
absorbing any static propagation asymmetry gauge shift `A_h : ℝ` into the physical capture-frame
reference trajectory `X := dep.rate * devReading θ ω dep none (t_out - (lvl_X + A_h))`, the raw
target frame `(ref : ℝ) + (outRead - offEst - refRead - lvl_alg) * dep.rate` matches `X` within the
exact symbolic sum of device-filter, non-asymmetry clock-offset, level-difference, and oscillator
rate errors — with `+A_h` and `-A_h` cancelling identically! -/
theorem unifiedRawTarget_err_le_of_est (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) (r : Fin R)
    (ref : ℕ) (t_out outRead offEst refRead lvl_alg lvl_X A_h : ℝ)
    {ε_spk ε_clk ε_cap : ℝ}
    (hspk : |outRead - PathSample.hostReading θ ω (dep.host r) t_out| ≤ ε_spk)
    (hclk : |offEst - (PathSample.hostReading θ ω (dep.host r) t_out
        - PathSample.hostReading θ ω dep.sender t_out + A_h)| ≤ ε_clk)
    (hcap : |refRead - PathSample.hostReading θ ω dep.sender (PathSample.captureAt θ ω dep ref)|
        ≤ ε_cap) :
    let t_ref := PathSample.captureAt θ ω dep ref
    let t_tgt := t_out - (lvl_X + A_h)
    let rawTgt := (ref : ℝ) + (outRead - offEst - refRead - lvl_alg) * dep.rate
    let X := dep.rate * PathSample.devReading θ ω dep none t_tgt
    |rawTgt - X| / dep.rate
      ≤ ε_spk + ε_clk + ε_cap + |lvl_alg - lvl_X|
        + (Real.exp maxClockLogRate - 1) * (|t_out - t_ref| + |t_tgt - t_ref|) := by
  intro t_ref t_tgt rawTgt X
  have hrate : 0 < dep.rate := dep.rate_pos
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
  have hch := PathSample.continuous_hostLogRateAt θ ω hreg dep.sender
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
  have hbh := PathSample.abs_hostLogRateAt_le θ ω dep.sender
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
    clockAdvance_surjective hcd
      (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  have href_eq : PathSample.devReading θ ω dep none t_ref = (ref : ℝ) / dep.rate := by
    dsimp only [t_ref]
    unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
  have hca_lip : ∀ {ρ : Time → ℝ} (_ : Continuous ρ) (_ : ∀ t, |ρ t| ≤ maxClockLogRate)
      (a b : Time), |clockAdvance ρ a - clockAdvance ρ b - (a - b)|
        ≤ (Real.exp maxClockLogRate - 1) * |a - b| := fun {ρ} hc hb a b => by
    have hlo_exp : 1 - Real.exp (-maxClockLogRate) ≤ Real.exp maxClockLogRate - 1 := by
      have h1 := Real.add_one_le_exp (-maxClockLogRate)
      have h2 := Real.add_one_le_exp maxClockLogRate
      linarith
    rcases le_total b a with hle | hle
    · have hsb := clockAdvance_sub_bounds hc hb hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_le.mpr ⟨by nlinarith [hsb.1, hlo_exp], by nlinarith [hsb.2]⟩
    · have hsb := clockAdvance_sub_bounds hc hb hle
      rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_le.mpr ⟨by nlinarith [hsb.2], by nlinarith [hsb.1, hlo_exp]⟩
  have hdev_err : |(PathSample.devReading θ ω dep none t_tgt - (ref : ℝ) / dep.rate)
      - (t_tgt - t_ref)| ≤ (Real.exp maxClockLogRate - 1) * |t_tgt - t_ref| := by
    rw [← href_eq]; exact hca_lip hcd hbd t_tgt t_ref
  have hhost_err : |(PathSample.hostReading θ ω dep.sender t_out
        - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref)|
      ≤ (Real.exp maxClockLogRate - 1) * |t_out - t_ref| := by
    have hsub : PathSample.hostReading θ ω dep.sender t_out
          - PathSample.hostReading θ ω dep.sender t_ref
        = clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t_out
          - clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t_ref := by
      unfold PathSample.hostReading; ring
    rw [hsub]; exact hca_lip hch hbh t_out t_ref
  have hdiff : (rawTgt - X) / dep.rate
      = (outRead - PathSample.hostReading θ ω (dep.host r) t_out)
        - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
            - PathSample.hostReading θ ω dep.sender t_out + A_h))
        - (refRead - PathSample.hostReading θ ω dep.sender t_ref)
        - (lvl_alg - lvl_X)
        + ((PathSample.hostReading θ ω dep.sender t_out
            - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref))
        - ((PathSample.devReading θ ω dep none t_tgt - (ref : ℝ) / dep.rate)
            - (t_tgt - t_ref)) := by
    dsimp only [rawTgt, X, t_tgt]
    field_simp [hrate.ne']
    ring
  have habs_div : |rawTgt - X| / dep.rate = |(rawTgt - X) / dep.rate| := by
    rw [abs_div, abs_of_pos hrate]
  rw [habs_div, hdiff]
  have h1 := abs_sub_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h))
      - (refRead - PathSample.hostReading θ ω dep.sender t_ref)
      - (lvl_alg - lvl_X)
      + ((PathSample.hostReading θ ω dep.sender t_out
          - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref)))
    0 ((PathSample.devReading θ ω dep none t_tgt - (ref : ℝ) / dep.rate) - (t_tgt - t_ref))
  have h2 := abs_add_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h))
      - (refRead - PathSample.hostReading θ ω dep.sender t_ref)
      - (lvl_alg - lvl_X))
    ((PathSample.hostReading θ ω dep.sender t_out
        - PathSample.hostReading θ ω dep.sender t_ref) - (t_out - t_ref))
  have h3 := abs_sub_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h))
      - (refRead - PathSample.hostReading θ ω dep.sender t_ref))
    0 (lvl_alg - lvl_X)
  have h4 := abs_sub_le
    ((outRead - PathSample.hostReading θ ω (dep.host r) t_out)
      - (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
          - PathSample.hostReading θ ω dep.sender t_out + A_h)))
    0 (refRead - PathSample.hostReading θ ω dep.sender t_ref)
  have h5 := abs_sub_le
    (outRead - PathSample.hostReading θ ω (dep.host r) t_out)
    0 (offEst - (PathSample.hostReading θ ω (dep.host r) t_out
        - PathSample.hostReading θ ω dep.sender t_out + A_h))
  simp only [sub_zero, zero_sub, abs_neg] at h1 h3 h4 h5
  nlinarith only [h1, h2, h3, h4, h5, hspk, hclk, hcap, hhost_err, hdev_err]

omit [DecidableEq H] in
/-- **Gauge-shifted tube capture-time bound (`unifiedTube_capTime_lt`):**
any capture frame `j` with `(j : ℝ) < X + Δ` (where `X = dep.rate * devReading θ ω dep none
(t_out - (lvl_X + A_h))` and `0 ≤ Δ`) is captured strictly before
`t_out - (lvl_X + A_h) + Real.exp maxClockLogRate * (Δ / dep.rate)`. When combined with forward
link delay `d_fwd = baseRtt / 2 + A_h + nonBaseDelay`, the static asymmetry `A_h` cancels
identically! -/
theorem unifiedTube_capTime_lt (θ : HyperPaths H R) (ω : DynPaths H R)
    (hreg : PathsRegular θ ω) (dep : Deployment H R) {t_out lvl_X A_h Δ : ℝ} (hΔ : 0 ≤ Δ)
    {j : ℕ}
    (hj : (j : ℝ) < dep.rate * PathSample.devReading θ ω dep none (t_out - (lvl_X + A_h)) + Δ) :
    PathSample.captureAt θ ω dep j
      < t_out - (lvl_X + A_h) + Real.exp maxClockLogRate * (Δ / dep.rate) := by
  set t_tgt := t_out - (lvl_X + A_h)
  set t_j := PathSample.captureAt θ ω dep j
  have hrate : 0 < dep.rate := dep.rate_pos
  have hcd := PathSample.continuous_devLogRateAt θ ω hreg dep none
  have hbd := PathSample.abs_devLogRateAt_le θ ω dep none
  have hsurj : Function.Surjective (clockAdvance (PathSample.devLogRateAt θ ω dep none)) :=
    clockAdvance_surjective hcd
      (clockAdvance_tendsto_atTop_of_bdd hcd hbd)
      (clockAdvance_tendsto_atBot_of_bdd hcd hbd)
  have hdev_j : PathSample.devReading θ ω dep none t_j = (j : ℝ) / dep.rate := by
    dsimp only [t_j]
    unfold PathSample.devReading PathSample.captureAt PathSample.devTimeOf
    rw [clockAdvance_clockAdvanceTime hsurj, clockAdvance_zero, zero_add]
  by_cases hlt : t_j < t_tgt
  · have hpos : 0 ≤ Real.exp maxClockLogRate * (Δ / dep.rate) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg hΔ hrate.le)
    linarith
  · push Not at hlt
    have hsb := (clockAdvance_sub_bounds hcd hbd hlt).1
    have hdiff : PathSample.devReading θ ω dep none t_j - PathSample.devReading θ ω dep none t_tgt
        < Δ / dep.rate := by
      rw [hdev_j]
      have hdiv := (div_lt_div_iff_of_pos_right hrate).mpr hj
      rw [add_div, mul_div_cancel_left₀ _ hrate.ne'] at hdiv
      linarith
    have hlow : Real.exp (-maxClockLogRate) * (t_j - t_tgt) < Δ / dep.rate := by
      unfold PathSample.devReading at hdiff; linarith
    have hmul := mul_lt_mul_of_pos_left hlow (Real.exp_pos maxClockLogRate)
    have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, hexp, one_mul] at hmul
    linarith

end TubeSufficiencyAndBlockCount

/-! ## Section 4: Clamped block-target mute bound (`unifiedClampBlockTarget`) -/

section ClampedBlockMuteBound

open Classical
variable [DecidableEq H]

/-- **Algebraic properties of `unifiedClampBlockTarget` (`unifiedClampBlockTarget_bounds`):**
given block start `first`, previous state `last`, raw target `rawTgt`, and clamp radius
`cap = clampDur * rate` satisfying `B_s ≤ cap` and `2 * E_est + B_s * δ_X ≤ cap`:
1. If `last = none`: `tgt k = rawTgt k`.
2. If `last = some (kLast, xLast)` and `xLast ≤ x'`:
   `tgt k ≤ max (x' + 1 + u) (X k + E_est)` (upper bound, independent of `notTooOld` and distance!).
3. If `last = some (kLast, xLast)` and `first ≠ kLast + 1`: `X k - E_est ≤ tgt k`.
4. If `last = some (kLast, xLast)` and `first = kLast + 1`:
   `min (xLast + 1 + ((k - first : ℕ) : ℝ) + cap) (X k - E_est) ≤ tgt k`. -/
theorem unifiedClampBlockTarget_bounds {rate u maxLat ageSlack clampDur E_est δ_X : ℝ}
    {B_s first k : ℕ} {capRef : Option (ℕ × ℝ × ℝ)} {last : Option (ℕ × ℝ)}
    {rawTgt X : ℕ → ℝ}
    (hu0 : 0 ≤ u) (hδ0 : 0 ≤ δ_X)
    (hk_lo : first ≤ k) (hk_hi : k - first < B_s)
    (hcap_Bs : (B_s : ℝ) ≤ clampDur * rate)
    (hcap_E : 2 * E_est + (B_s : ℝ) * δ_X ≤ clampDur * rate)
    (hraw_f : 0 ≤ rawTgt first ∧ |rawTgt first - X first| ≤ E_est)
    (hraw_k : 0 ≤ rawTgt k ∧ |rawTgt k - X k| ≤ E_est)
    (hX_span : |X k - X first - ((k - first : ℕ) : ℝ)| ≤ ((k - first : ℕ) : ℝ) * δ_X) :
    let cap := clampDur * rate
    let tgt := unifiedClampBlockTarget rate u maxLat ageSlack clampDur capRef last first rawTgt k
    (last = none → tgt = rawTgt k)
    ∧ (∀ kLast xLast x', last = some (kLast, xLast) → xLast ≤ x' →
        tgt ≤ max (x' + 1 + u) (X k + E_est))
    ∧ (∀ kLast xLast, last = some (kLast, xLast) → first ≠ kLast + 1 → X k - E_est ≤ tgt)
    ∧ (∀ kLast xLast, last = some (kLast, xLast) → first = kLast + 1 →
        min (xLast + 1 + ((k - first : ℕ) : ℝ) + cap) (X k - E_est) ≤ tgt) := by
  intro cap tgt
  have hk_cast : (k : ℝ) - (first : ℝ) = ((k - first : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_lo]
  have hk_le_Bs : ((k - first : ℕ) : ℝ) ≤ (B_s : ℝ) := by exact_mod_cast hk_hi.le
  have hraw_diff : |rawTgt k - (rawTgt first + ((k - first : ℕ) : ℝ))| ≤ cap := by
    have h1 := abs_le.mp hraw_k.2
    have h2 := abs_le.mp hraw_f.2
    have h3 := abs_le.mp hX_span
    have h4 : ((k - first : ℕ) : ℝ) * δ_X ≤ (B_s : ℝ) * δ_X :=
      mul_le_mul_of_nonneg_right hk_le_Bs hδ0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hraw_k_hi : rawTgt k ≤ X k + E_est := by linarith [(abs_le.mp hraw_k.2).2]
  have hraw_k_lo : X k - E_est ≤ rawTgt k := by linarith [(abs_le.mp hraw_k.2).1]
  have hcap_nn : 0 ≤ cap := le_trans (Nat.cast_nonneg B_s) hcap_Bs
  have hclamp_self : ∀ pred, |rawTgt k - pred| ≤ cap →
      max (pred - cap) (min (pred + cap) (rawTgt k)) = rawTgt k := fun pred h => by
    have ha := abs_le.mp h
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hclamp_ge_raw : ∀ anchor, rawTgt first ≤ anchor →
      rawTgt k ≤ max (anchor + ((k - first : ℕ) : ℝ) - cap)
        (min (anchor + ((k - first : ℕ) : ℝ) + cap) (rawTgt k)) := fun anchor ha => by
    have hd := (abs_le.mp hraw_diff).2
    rw [min_eq_right (by linarith)]
    exact le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnone
    dsimp only [tgt]; unfold unifiedClampBlockTarget; rw [hnone]; dsimp only
    rw [hk_cast, max_eq_right hraw_f.1]
    exact hclamp_self _ hraw_diff
  · intro kLast xLast x' hsome hle
    dsimp only [tgt]; unfold unifiedClampBlockTarget; rw [hsome]; dsimp only
    rw [hk_cast]
    have hmin_le : ∀ p, min (p + cap) (rawTgt k) ≤ X k + E_est :=
      fun p => (min_le_right _ _).trans hraw_k_hi
    split_ifs
    · exact max_le (le_trans (by linarith) (le_max_left _ _))
        ((hmin_le _).trans (le_max_right _ _))
    · rw [max_eq_right hraw_f.1]
      rcases le_total (xLast + 1 + u) (rawTgt first) with hlr | hlr
      · rw [max_eq_right hlr, hclamp_self _ hraw_diff]
        exact hraw_k_hi.trans (le_max_right _ _)
      · rw [max_eq_left hlr]
        exact max_le (le_trans (by linarith) (le_max_left _ _))
          ((hmin_le _).trans (le_max_right _ _))
  · intro kLast xLast hsome hne
    dsimp only [tgt]; unfold unifiedClampBlockTarget; rw [hsome]; dsimp only
    rw [hk_cast, ite_eq_right (fun hc => hne hc.1), max_eq_right hraw_f.1]
    exact hraw_k_lo.trans (hclamp_ge_raw _ (le_max_right _ _))
  · intro kLast xLast hsome _
    dsimp only [tgt]; unfold unifiedClampBlockTarget; rw [hsome]; dsimp only
    rw [hk_cast]
    split_ifs
    · exact le_trans (min_le_min_left _ hraw_k_lo) (le_max_right _ _)
    · rw [max_eq_right hraw_f.1]
      exact (min_le_right _ _).trans (hraw_k_lo.trans (hclamp_ge_raw _ (le_max_right _ _)))

private def grMuted (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : Prop :=
  (A k).1 ≠ some (k, (A k).2.1)

private def grXLast (X : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (k : ℕ) : ℝ :=
  match (A k).1 with | none => X k | some (_, x) => x

private def grCand (h g u : ℝ) (tgt : ℕ → ℝ) (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) : ℕ → ℝ
  | 0 => max 0 (tgt 0)
  | j + 1 => (gapCand h g u (tgt (j + 1)) (j + 1) (A j)).1

private theorem grCand_succ (h g u : ℝ) (tgt : ℕ → ℝ)
    (A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)) (j : ℕ) :
    grCand h g u tgt A (j + 1) = (gapCand h g u (tgt (j + 1)) (j + 1) (A j)).1 := rfl

private theorem gapRun_muted_pos_eq {h g u : ℝ} {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ}
    {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)} (hr : GapRun h g u G tgt A) (k : ℕ)
    (hmut : grMuted A (k + 1)) : (A (k + 1)).1 = (A k).1 := by
  have hst := hr.succ k; unfold gapStep at hst; split_ifs at hst
  · exfalso; apply hmut; rw [hst]
  · rw [hst]

private theorem gapRun_cand_step_of_some {h g u : ℝ} (hu : 0 ≤ u)
    {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (_hr : GapRun h g u G tgt A) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    |grCand h g u tgt A (k + 1) - x - 1| ≤ u := by
  rw [grCand_succ]; unfold gapCand; rw [hk]; dsimp only
  rw [ite_eq_left rfl]
  unfold Unisono.Solutions.Optimal.V2.playStep Unisono.Solutions.Optimal.V2.clampPace; dsimp only
  rw [show x + 1 + max (-u) (min u ((A k).2.2 + (h * (tgt (k + 1) - x) - g * (A k).2.2))) - x - 1
      = max (-u) (min u ((A k).2.2 + (h * (tgt (k + 1) - x) - g * (A k).2.2))) by ring]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem gapRun_xlast_of_played {h g u : ℝ} (hu : 0 ≤ u)
    {G : ℕ → ℝ → Bool} {tgt : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × (ℝ × ℝ)}
    (hr : GapRun h g u G tgt A) {k : ℕ} {x : ℝ} (hk : (A k).1 = some (k, x)) :
    (A k).2.1 = x := (hr.inv hu k k x hk).2.1

private theorem gapRun_clamped_step_Ldef {h g u E_est δ_X M_bad : ℝ} {G : ℕ → ℝ → Bool}
    {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_bad)
    (hr : GapRun h g u G tgt A)
    (EstOk : ℕ → Prop)
    (hEst_none : ∀ k, EstOk k → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hBadPos : ∀ k, ¬ EstOk k → ∀ x, (A k).1 = some (k, x) → |x - X k| ≤ M_bad)
    (k : ℕ) :
    let Ldef := fun m => max 0 (X m - grXLast X A m)
    Ldef (k + 1) - Ldef k
      ≤ (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
        + (if grMuted A (k + 1) then 1 + δ_X else 0)
        + (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0)
        + (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) then M_bad else 0) := by
  intro Ldef
  have hju_nn : 0 ≤ max 0 ((X (k + 1) - X k) - (1 + δ_X)) := le_max_left _ _
  have hf_nn : 0 ≤ (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0) := by
    split_ifs <;> linarith
  have hb_nn : 0 ≤ (if ¬ EstOk (k + 1) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
      then M_bad else 0) := by split_ifs <;> linarith
  have hX_ub : X (k + 1) - X k ≤ 1 + δ_X + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
    linarith [le_max_right (0 : ℝ) ((X (k + 1) - X k) - (1 + δ_X))]
  have hLk_nn : 0 ≤ Ldef k := le_max_left _ _
  have hLk_ge : X k - grXLast X A k ≤ Ldef k := le_max_right _ _
  by_cases hmk1 : grMuted A (k + 1)
  · rw [ite_eq_left hmk1]
    cases hAk : (A k).1 with
    | none =>
        have hA1n : (A (k + 1)).1 = none := (gapRun_muted_pos_eq hr k hmk1).trans hAk
        have hLk1 : Ldef (k + 1) = 0 := by dsimp only [Ldef, grXLast]; rw [hA1n]; simp
        rw [hAk] at hf_nn; linarith
    | some px =>
        have hx_eq : grXLast X A (k + 1) = grXLast X A k := by
          unfold grXLast; rw [gapRun_muted_pos_eq hr k hmk1, hAk]
        have hLk1 : Ldef (k + 1)
            ≤ Ldef k + (1 + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
          dsimp only [Ldef]; rw [hx_eq]; exact max_le (by linarith) (by linarith)
        rw [hAk] at hf_nn; linarith
  · rw [ite_eq_right hmk1]
    have hA1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1) := by
      dsimp only [grMuted] at hmk1; push Not at hmk1; exact hmk1
    have hx1 : grXLast X A (k + 1) = (A (k + 1)).2.1 := by unfold grXLast; rw [hA1]
    have hcand1 : (A (k + 1)).2.1 = grCand h g u tgt A (k + 1) := by
      have hst := hr.succ k; unfold gapStep at hst
      split_ifs at hst
      · rw [hst]; rfl
      · exfalso; rw [hst] at hA1
        have := (hr.inv hu0 k (k + 1) (A k).2.1 hA1).1; omega
    cases hAk : (A k).1 with
    | none =>
        have hmk : grMuted A k := by unfold grMuted; rw [hAk]; simp
        rw [ite_eq_left ⟨rfl, hmk1⟩]
        by_cases hEk1 : EstOk (k + 1)
        · have he := hEst_none (k + 1) hEk1 (by simpa using hAk)
          have hLk1 : Ldef (k + 1) ≤ E_est := by
            dsimp only [Ldef]; rw [hx1, hcand1, grCand_succ]; unfold gapCand; rw [hAk]
            rw [max_eq_right he.1]
            exact max_le hE0 (by linarith [(abs_le.mp he.2).1])
          linarith
        · have hbp := (abs_le.mp (hBadPos (k + 1) hEk1 (A (k + 1)).2.1 hA1)).1
          have hLk1 : Ldef (k + 1) ≤ M_bad := by
            dsimp only [Ldef]; rw [hx1]; exact max_le hM0 (by linarith)
          rw [ite_eq_left ⟨hEk1, hmk, hmk1⟩]; linarith
    | some px =>
        rcases px with ⟨k', x'⟩
        rw [ite_eq_right (by simp)]
        have hxk : grXLast X A k = x' := by unfold grXLast; rw [hAk]
        have hx_adv : x' + 1 - u ≤ (A (k + 1)).2.1 := by
          by_cases hcont : k' = k
          · rw [hcont] at hAk
            have := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAk)).1; linarith
          · rw [hcand1, grCand_succ]; unfold gapCand; rw [hAk]; dsimp only
            rw [ite_eq_right (by omega : k + 1 ≠ k' + 1)]
            exact le_trans (by linarith) (le_max_left _ _)
        have hLk1 : Ldef (k + 1)
            ≤ Ldef k + (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X)) := by
          dsimp only [Ldef]; rw [hx1]; exact max_le (by linarith) (by linarith)
        linarith

private theorem sum_disjoint_drop_le {K : ℕ} (f s : ℕ → ℝ) (hf_nn : 0 ≤ f K)
    (hs_nn : ∀ t < K, 0 ≤ s t) (hstep : ∀ t < K, f (t + 1) - f t ≤ s t)
    {M : ℕ} (a b : Fin M → ℕ)
    (hab : ∀ i, a i ≤ b i) (hbK : ∀ i, b i ≤ K)
    (hord : ∀ i j : Fin M, i < j → b i ≤ a j) :
    ∑ i : Fin M, (f (a i) - f (b i)) ≤ f 0 + ∑ t ∈ Finset.range K, s t := by
  have htel : ∀ p q, p ≤ q → f p - f q = ∑ t ∈ Finset.Ico p q, (f t - f (t + 1)) := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ← ih]; ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
      (fun i => Finset.Ico (a i) (b i)) := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t hti htj
    have hi := Finset.mem_Ico.mp hti; have hj := Finset.mem_Ico.mp htj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hord i j hlt; omega
    · have := hord j i hlt; omega
  let U := Finset.univ.biUnion fun i : Fin M => Finset.Ico (a i) (b i)
  have hU_sub : U ⊆ Finset.range K := by
    intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (hbK i))
  have hsum_U : ∑ i : Fin M, (f (a i) - f (b i))
      = ∑ t ∈ U, (f t - f (t + 1)) := by
    rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ => htel (a i) (b i) (hab i)
  have hfull : f 0 - f K = ∑ t ∈ Finset.range K, (f t - f (t + 1)) := by
    simpa [Nat.Ico_zero_eq_range] using htel 0 K (Nat.zero_le K)
  have hsplit := Finset.sum_sdiff hU_sub (f := fun t => f t - f (t + 1))
  have hcomp : ∑ t ∈ Finset.range K \ U, (f (t + 1) - f t)
      ≤ ∑ t ∈ Finset.range K, s t := by
    calc ∑ t ∈ Finset.range K \ U, (f (t + 1) - f t)
        ≤ ∑ t ∈ Finset.range K \ U, s t :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1)
      _ ≤ ∑ t ∈ Finset.range K, s t :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun t ht _ => hs_nn t (Finset.mem_range.mp ht)
  have hneg : ∑ t ∈ Finset.range K \ U, (f t - f (t + 1))
      = - ∑ t ∈ Finset.range K \ U, (f (t + 1) - f t) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
  linarith

private theorem gapRun_clamped_Bclamp_card_le {h g u E_est δ_X M_bad cap : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hBs : 0 < B_s) (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_bad)
    (hcap_pos : 0 < cap - 2 * E_est - (B_s : ℝ) * (1 + u + δ_X))
    (hr : GapRun h g u G tgt A)
    (EstBlk : ℕ → Prop)
    (hEst_none : ∀ k, EstBlk (k / B_s) → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hEst_unclamp : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      ((k / B_s) = 0 ∨ grMuted A ((k / B_s) * B_s - 1)) → X k - E_est ≤ tgt k)
    (hEst_mid : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      0 < k / B_s → ¬ grMuted A ((k / B_s) * B_s - 1) →
      min ((A ((k / B_s) * B_s - 1)).2.1 + 1 + ((k - (k / B_s) * B_s : ℕ) : ℝ) + cap)
        (X k - E_est) ≤ tgt k)
    (hBadPos : ∀ k, ¬ EstBlk (k / B_s) → ∀ x, (A k).1 = some (k, x) → |x - X k| ≤ M_bad)
    (K : ℕ) :
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let JumpBlk := fun b => ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), Jump j
    let capEff := cap - E_est - (B_s : ℝ) * (1 + u + δ_X)
    let B_clamp := (Finset.range (K / B_s + 1)).filter fun b =>
      EstBlk b ∧ ¬ JumpBlk b ∧ 0 < b ∧ ¬ grMuted A (b * B_s - 1)
        ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), grMuted A k)
        ∧ capEff < X (b * B_s - 1) - (A (b * B_s - 1)).2.1
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card
    let Njump := ((Finset.range (K + B_s)).filter Jump).card
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    let Nmut := ((Finset.range K).filter (grMuted A)).card
    let L0 := max 0 (X 0 - grXLast X A 0)
    (capEff - E_est) * ((B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ))
      ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ)
        + E_est + M_bad * (NbadEstRes : ℝ) := by
  intro Jump JumpBlk capEff B_clamp NbadEstRes Njump sumJumpUp Nmut L0
  have hB_spec : ∀ {b}, b ∈ B_clamp →
      b ∈ Finset.range (K / B_s + 1) ∧ EstBlk b ∧ ¬ JumpBlk b ∧ 0 < b
        ∧ ¬ grMuted A (b * B_s - 1)
        ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), grMuted A k)
        ∧ capEff < X (b * B_s - 1) - (A (b * B_s - 1)).2.1 := fun hb => by
    simpa only [B_clamp, Finset.mem_filter] using hb
  set Ldef := fun m => max 0 (X m - grXLast X A m)
  set s := fun k => (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
    + (if grMuted A (k + 1) then 1 + δ_X else 0)
    + (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0)
    + (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) then M_bad else 0)
  have hs_nn : ∀ t < K, 0 ≤ s t := fun t _ => by
    dsimp only [s]
    have h1 : 0 ≤ max 0 ((X (t + 1) - X t) - (1 + δ_X)) := le_max_left _ _
    have h2 : 0 ≤ (if grMuted A (t + 1) then 1 + δ_X else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if (A t).1 = none ∧ ¬ grMuted A (t + 1) then E_est else 0) := by
      split_ifs <;> linarith
    have h4 : 0 ≤ (if ¬ EstBlk ((t + 1) / B_s) ∧ grMuted A t ∧ ¬ grMuted A (t + 1)
        then M_bad else 0) := by split_ifs <;> linarith
    linarith
  have hstep : ∀ t < K, Ldef (t + 1) - Ldef t ≤ s t := fun t _ =>
    gapRun_clamped_step_Ldef hu0 hE0 hδ0 hM0 hr (fun k => EstBlk (k / B_s)) hEst_none hBadPos t
  have hsum_s : ∑ t ∈ Finset.range K, s t
      ≤ (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ)
        + E_est + M_bad * (NbadEstRes : ℝ) := by
    have hfirst_le : ((Finset.range K).filter fun k => (A k).1 = none ∧ ¬ grMuted A (k + 1)).card
        ≤ 1 := by
      have hmono : ∀ a b, a ≤ b → (A a).1 ≠ none → (A b).1 ≠ none := by
        intro a b hab hne
        induction b, hab using Nat.le_induction with
        | base => exact hne
        | succ m _ ih =>
            by_cases hm1 : grMuted A (m + 1)
            · rwa [gapRun_muted_pos_eq hr m hm1]
            · intro hnone; exact hm1 (by unfold grMuted; rw [hnone]; simp)
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hne1 : (A (a + 1)).1 ≠ none := by
          have := ha'.2.2; dsimp only [grMuted] at this; push Not at this; rw [this]; simp
        exact hmono (a + 1) b (by omega) hne1 hb'.2.1
      · have hne1 : (A (b + 1)).1 ≠ none := by
          have := hb'.2.2; dsimp only [grMuted] at this; push Not at this; rw [this]; simp
        exact hmono (b + 1) a (by omega) hne1 ha'.2.1
    have hmut_sum : ∑ t ∈ Finset.range K, (if grMuted A (t + 1) then 1 + δ_X else 0)
        ≤ (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hsub : ((Finset.range K).filter fun t => grMuted A (t + 1))
          ⊆ ((Finset.range K).filter fun t => t + 1 < K ∧ grMuted A (t + 1)) ∪ {K - 1} := by
        intro t ht; rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        have ht' := Finset.mem_filter.mp ht; have htr := Finset.mem_range.mp ht'.1
        by_cases hlt : t + 1 < K
        · exact Or.inl ⟨ht'.1, hlt, ht'.2⟩
        · exact Or.inr (by omega)
      have hinj : ((Finset.range K).filter fun t => t + 1 < K ∧ grMuted A (t + 1)).card ≤ Nmut :=
        Finset.card_le_card_of_injOn (fun t => t + 1) (fun t ht => by
          have ht' := Finset.mem_filter.mp ht
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht'.2.1, ht'.2.2⟩))
          (fun _ _ _ _ h => by dsimp only at h; omega)
      have hc : ((Finset.range K).filter fun t => grMuted A (t + 1)).card ≤ Nmut + 1 := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          ((Finset.range K).filter fun t => t + 1 < K ∧ grMuted A (t + 1)) {K - 1}
        simp only [Finset.card_singleton] at h2
        omega
      exact_mod_cast hc
    have hfp_sum : ∑ t ∈ Finset.range K, (if (A t).1 = none ∧ ¬ grMuted A (t + 1) then E_est else 0)
        ≤ E_est := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      have h1 : (((Finset.range K).filter fun t =>
          (A t).1 = none ∧ ¬ grMuted A (t + 1)).card : ℝ) ≤ 1 := by exact_mod_cast hfirst_le
      nlinarith only [h1, hE0]
    have hbr_sum : ∑ t ∈ Finset.range K,
        (if ¬ EstBlk ((t + 1) / B_s) ∧ grMuted A t ∧ ¬ grMuted A (t + 1) then M_bad else 0)
        = M_bad * (NbadEstRes : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    dsimp only [s]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hbr_sum]
    have hmul : (K : ℝ) * (u + δ_X) = (u + δ_X) * (K : ℝ) := mul_comm _ _
    linarith [hmut_sum, hfp_sum]
  by_cases hM_le : B_clamp.card ≤ 1
  · have h1 : (B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ) ≤ 0 := by
      have hc : (B_clamp.card : ℝ) ≤ 1 := by exact_mod_cast hM_le
      have h2 : (0 : ℝ) ≤ NbadEstRes := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ Njump := Nat.cast_nonneg _
      linarith
    have hlhs : (capEff - E_est)
        * ((B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by dsimp only [capEff]; linarith) h1
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range K, s t :=
      Finset.sum_nonneg fun t ht => hs_nn t (Finset.mem_range.mp ht)
    have hL0_nn : 0 ≤ L0 := le_max_left _ _
    linarith [hsum_s]
  · set M := B_clamp.card - 1
    set bs : Fin B_clamp.card ≃o B_clamp := B_clamp.orderIsoOfFin rfl
    have hM_lt : ∀ i : Fin M, i.1 + 1 < B_clamp.card := fun i => by omega
    let bAt : Fin M → ℕ := fun i => (bs ⟨i.1, by omega⟩).1
    let bNext : Fin M → ℕ := fun i => (bs ⟨i.1 + 1, hM_lt i⟩).1
    have hb_mem : ∀ i : Fin M, bAt i ∈ B_clamp := fun i => (bs ⟨i.1, by omega⟩).2
    have hbNext_mem : ∀ i : Fin M, bNext i ∈ B_clamp := fun i => (bs ⟨i.1 + 1, hM_lt i⟩).2
    have hb_lt_next : ∀ i : Fin M, bAt i < bNext i := fun i =>
      bs.strictMono (show (⟨i.1, by omega⟩ : Fin B_clamp.card) < ⟨i.1 + 1, hM_lt i⟩ from
        Nat.lt_succ_self i.1)
    have hb_mono : ∀ i j : Fin M, i < j → bNext i ≤ bAt j := fun i j hij => by
      have hle : (⟨i.1 + 1, hM_lt i⟩ : Fin B_clamp.card) ≤ ⟨j.1, by omega⟩ := by
        change i.1 + 1 ≤ j.1; omega
      exact bs.monotone hle
    have hex_k : ∀ i : Fin M, ∃ k ∈ Finset.Ico (bAt i * B_s) (min K ((bAt i + 1) * B_s)),
        grMuted A k := fun i => (hB_spec (hb_mem i)).2.2.2.2.2.1
    have hbNext_play : ∀ i : Fin M, ¬ grMuted A (bNext i * B_s - 1) := fun i =>
      (hB_spec (hbNext_mem i)).2.2.2.2.1
    have hbNext_pos : ∀ i : Fin M, 0 < bNext i := fun i =>
      (hB_spec (hbNext_mem i)).2.2.2.1
    have hbNext_ltK : ∀ i : Fin M, bNext i * B_s - 1 < K := fun i => by
      obtain ⟨k', hk', _⟩ := (hB_spec (hbNext_mem i)).2.2.2.2.2.1
      have h1 := (Finset.mem_Ico.mp hk').1
      have h2 := (Finset.mem_Ico.mp hk').2
      have h3 : k' < K := lt_of_lt_of_le h2 (min_le_left _ _)
      have h4 : 0 < bNext i * B_s := Nat.mul_pos (hbNext_pos i) hBs
      omega
    -- Pick minimum muted `kMin i` in block `bAt i`, then minimum played `mMin i > kMin i`.
    let kMin : Fin M → ℕ := fun i => Nat.find (hex_k i)
    have hkMin_spec : ∀ i : Fin M,
        kMin i ∈ Finset.Ico (bAt i * B_s) (min K ((bAt i + 1) * B_s)) ∧ grMuted A (kMin i) :=
      fun i => Nat.find_spec (hex_k i)
    have hex_m' : ∀ i : Fin M, ∃ m, kMin i < m ∧ m ≤ bNext i * B_s - 1 ∧ ¬ grMuted A m := by
      intro i
      have hk_hi : kMin i < (bAt i + 1) * B_s :=
        lt_of_lt_of_le (Finset.mem_Ico.mp (hkMin_spec i).1).2 (min_le_right _ _)
      have hbn : (bAt i + 1) * B_s ≤ bNext i * B_s := Nat.mul_le_mul_right B_s (hb_lt_next i)
      have hne : kMin i ≠ bNext i * B_s - 1 := fun heq => hbNext_play i (heq ▸ (hkMin_spec i).2)
      exact ⟨bNext i * B_s - 1, by omega, le_rfl, hbNext_play i⟩
    let mMin : Fin M → ℕ := fun i => Nat.find (hex_m' i)
    have hmMin_spec : ∀ i : Fin M,
        kMin i < mMin i ∧ mMin i ≤ bNext i * B_s - 1 ∧ ¬ grMuted A (mMin i) :=
      fun i => Nat.find_spec (hex_m' i)
    have hmMin_prev_muted : ∀ i : Fin M, grMuted A (mMin i - 1) := fun i => by
      by_cases heq : mMin i - 1 = kMin i
      · exact heq ▸ (hkMin_spec i).2
      · by_contra hnm
        have hlt1 : mMin i - 1 < mMin i := by have := (hmMin_spec i).1; omega
        have hgt : kMin i < mMin i - 1 := by have := (hmMin_spec i).1; omega
        have hle : mMin i - 1 ≤ bNext i * B_s - 1 := by have := (hmMin_spec i).2.1; omega
        exact Nat.find_min (hex_m' i) hlt1 ⟨hgt, hle, hnm⟩
    have hmMin_all_muted : ∀ i : Fin M, ∀ j, kMin i ≤ j → j < mMin i → grMuted A j := by
      intro i j hj1 hj2
      by_cases heq : j = kMin i
      · exact heq ▸ (hkMin_spec i).2
      · by_contra hnm
        have hle : j ≤ bNext i * B_s - 1 := by have := (hmMin_spec i).2.1; omega
        exact Nat.find_min (hex_m' i) hj2 ⟨by omega, hle, hnm⟩
    -- Define good indices `Igood ⊆ Finset.univ` where `EstBlk (mMin i / B_s)`,
    -- `¬ JumpBlk (mMin i / B_s)`, and `¬ Jump (bAt i * B_s - 1)`.
    let Igood : Finset (Fin M) := Finset.univ.filter fun i =>
      EstBlk (mMin i / B_s) ∧ ¬ JumpBlk (mMin i / B_s) ∧ ¬ Jump (bAt i * B_s - 1)
    -- Every `i ∉ Igood` maps injectively into `NbadEstRes` or twice into `Njump`.
    have hbad_card : (Finset.univ \ Igood).card ≤ NbadEstRes + 2 * Njump := by
      have hsub : Finset.univ \ Igood
          ⊆ ((Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s))
            ∪ (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s)))
            ∪ (Finset.univ.filter fun i : Fin M => Jump (bAt i * B_s - 1)) := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_union, Igood] at hi ⊢
        tauto
      have hm_strict : StrictMono mMin := fun i j hij => by
        have h1 := (hmMin_spec i).2.1
        have h2 := hb_mono i j hij
        have h3 := (Finset.mem_Ico.mp (hkMin_spec j).1).1
        have h4 := (hmMin_spec j).1
        have h5 : bNext i * B_s ≤ bAt j * B_s := Nat.mul_le_mul_right B_s h2
        omega
      have hblk_strict : StrictMono (fun i : Fin M => mMin i / B_s) := fun i j hij => by
        have h1 : mMin i < bNext i * B_s := by
          have := (hmMin_spec i).2.1; have := Nat.mul_pos (hbNext_pos i) hBs; omega
        have h2 : mMin i / B_s < bNext i := (Nat.div_lt_iff_lt_mul hBs).mpr h1
        have h3 : bNext i ≤ bAt j := hb_mono i j hij
        have h4 : bAt j * B_s ≤ mMin j := by
          have := (Finset.mem_Ico.mp (hkMin_spec j).1).1; have := (hmMin_spec j).1; omega
        have h5 : bAt j ≤ mMin j / B_s := (Nat.le_div_iff_mul_le hBs).mpr h4
        dsimp only; omega
      have h1_le : (Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s)).card
          ≤ NbadEstRes := by
        refine Finset.card_le_card_of_injOn (fun i => mMin i - 1) (fun i hi => ?_)
          (fun i _ j _ heq => ?_)
        · have hi' := (Finset.mem_filter.mp hi).2
          have hm_pos : 0 < mMin i := by have := (hmMin_spec i).1; omega
          have hm_lt : mMin i - 1 < K := by
            have := (hmMin_spec i).2.1; have := hbNext_ltK i; omega
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          refine ⟨hm_lt, ?_, hmMin_prev_muted i, ?_⟩
          · rwa [Nat.sub_add_cancel hm_pos]
          · rw [Nat.sub_add_cancel hm_pos]; exact (hmMin_spec i).2.2
        · have hi_pos : 0 < mMin i := by have := (hmMin_spec i).1; omega
          have hj_pos : 0 < mMin j := by have := (hmMin_spec j).1; omega
          dsimp only at heq
          exact hm_strict.injective (by omega)
      have h2_le : (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s)).card ≤ Njump := by
        have hpick : ∀ i : Fin M, JumpBlk (mMin i / B_s) →
            ∃ j ∈ Finset.Ico ((mMin i / B_s) * B_s) (((mMin i / B_s) + 1) * B_s), Jump j :=
          fun _ h => h
        let pick : Fin M → ℕ := fun i =>
          if h : JumpBlk (mMin i / B_s) then Classical.choose (hpick i h) else 0
        refine Finset.card_le_card_of_injOn pick (fun i hi => ?_) (fun i hi j hj heq => ?_)
        · have hi' := (Finset.mem_filter.mp hi).2
          have hp := Classical.choose_spec (hpick i hi')
          have hmem : pick i ∈ Finset.Ico ((mMin i / B_s) * B_s) (((mMin i / B_s) + 1) * B_s) := by
            dsimp only [pick]; rw [dite_eq_left hi']; exact hp.1
          have hjp : Jump (pick i) := by dsimp only [pick]; rw [dite_eq_left hi']; exact hp.2
          have hltK : pick i < K + B_s := by
            have hhi := (Finset.mem_Ico.mp hmem).2
            have hmK : mMin i < K := lt_of_le_of_lt (hmMin_spec i).2.1 (hbNext_ltK i)
            have hdiv : (mMin i / B_s) * B_s ≤ mMin i := Nat.div_mul_le_self _ _
            rw [Nat.add_mul, one_mul] at hhi; omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hjp⟩)
        · have hi' := (Finset.mem_filter.mp hi).2; have hj' := (Finset.mem_filter.mp hj).2
          have hpi := (Classical.choose_spec (hpick i hi')).1
          have hpj := (Classical.choose_spec (hpick j hj')).1
          have hmi : pick i ∈ Finset.Ico ((mMin i / B_s) * B_s) (((mMin i / B_s) + 1) * B_s) := by
            dsimp only [pick]; rw [dite_eq_left hi']; exact hpi
          have hmj : pick j ∈ Finset.Ico ((mMin j / B_s) * B_s) (((mMin j / B_s) + 1) * B_s) := by
            dsimp only [pick]; rw [dite_eq_left hj']; exact hpj
          have hdi : pick i / B_s = mMin i / B_s := by
            have hlo := (Finset.mem_Ico.mp hmi).1; have hhi := (Finset.mem_Ico.mp hmi).2
            rw [Nat.add_mul, one_mul] at hhi
            have : pick i = (pick i - (mMin i / B_s) * B_s) + (mMin i / B_s) * B_s := by omega
            rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
          have hdj : pick j / B_s = mMin j / B_s := by
            have hlo := (Finset.mem_Ico.mp hmj).1; have hhi := (Finset.mem_Ico.mp hmj).2
            rw [Nat.add_mul, one_mul] at hhi
            have : pick j = (pick j - (mMin j / B_s) * B_s) + (mMin j / B_s) * B_s := by omega
            rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
          exact hblk_strict.injective (by rw [← hdi, ← hdj, heq])
      have h3_le : (Finset.univ.filter fun i : Fin M => Jump (bAt i * B_s - 1)).card ≤ Njump := by
        refine Finset.card_le_card_of_injOn (fun i => bAt i * B_s - 1) (fun i hi => ?_)
          (fun i _ j _ heq => ?_)
        · have hi' := (Finset.mem_filter.mp hi).2
          have hpos : 0 < bAt i * B_s := Nat.mul_pos (hB_spec (hb_mem i)).2.2.2.1 hBs
          have hltK : bAt i * B_s - 1 < K + B_s := by
            have hk1 := (Finset.mem_Ico.mp (hkMin_spec i).1).1
            have hk2 := lt_of_lt_of_le (Finset.mem_Ico.mp (hkMin_spec i).1).2 (min_le_left _ _)
            omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hi'⟩)
        · have hpi : 0 < bAt i * B_s := Nat.mul_pos (hB_spec (hb_mem i)).2.2.2.1 hBs
          have hpj : 0 < bAt j * B_s := Nat.mul_pos (hB_spec (hb_mem j)).2.2.2.1 hBs
          dsimp only at heq
          have hmul_eq : bAt i * B_s = bAt j * B_s := by omega
          have hbi_eq : bAt i = bAt j := Nat.eq_of_mul_eq_mul_right hBs hmul_eq
          have hsub_eq : (bs ⟨i.1, by omega⟩ : ℕ) = (bs ⟨j.1, by omega⟩ : ℕ) := hbi_eq
          have := bs.injective (Subtype.ext hsub_eq)
          exact Fin.ext (by simpa using congrArg Fin.val this)
      have hu1 := Finset.card_union_le
        ((Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s))
          ∪ (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s)))
        (Finset.univ.filter fun i : Fin M => Jump (bAt i * B_s - 1))
      have hu2 := Finset.card_union_le
        (Finset.univ.filter fun i : Fin M => ¬ EstBlk (mMin i / B_s))
        (Finset.univ.filter fun i : Fin M => JumpBlk (mMin i / B_s))
      have hcard := (Finset.card_le_card hsub).trans (hu1.trans (Nat.add_le_add hu2 le_rfl))
      omega
    -- On every `i ∈ Igood`, `Ldef (bAt i * B_s - 1) - Ldef (mMin i) ≥ capEff - E_est`!
    have hdrop : ∀ i ∈ Igood, capEff - E_est ≤ Ldef (bAt i * B_s - 1) - Ldef (mMin i) := by
      intro i hi
      obtain ⟨_, hEm, hJm, hJprev⟩ := Finset.mem_filter.mp hi
      have hbi := hB_spec (hb_mem i)
      have hbi_pos : 0 < bAt i := hbi.2.2.2.1
      have hbi_play : ¬ grMuted A (bAt i * B_s - 1) := hbi.2.2.2.2.1
      have hbi_big : capEff < X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1 := hbi.2.2.2.2.2.2
      have hbi_noJ : ¬ JumpBlk (bAt i) := hbi.2.2.1
      have hL_start : Ldef (bAt i * B_s - 1) = X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1 := by
        have hA0 : (A (bAt i * B_s - 1)).1
            = some (bAt i * B_s - 1, (A (bAt i * B_s - 1)).2.1) := by
          dsimp only [grMuted] at hbi_play; push Not at hbi_play; exact hbi_play
        dsimp only [Ldef, grXLast]; rw [hA0]
        exact max_eq_right (by dsimp only [capEff] at hbi_big ⊢; linarith)
      have hm_pos : 0 < mMin i := by have := (hmMin_spec i).1; omega
      have hAm : (A (mMin i)).1 = some (mMin i, (A (mMin i)).2.1) := by
        have := (hmMin_spec i).2.2; dsimp only [grMuted] at this; push Not at this; exact this
      have hxm : grXLast X A (mMin i) = (A (mMin i)).2.1 := by unfold grXLast; rw [hAm]
      have hcand_m : (A (mMin i)).2.1 = grCand h g u tgt A (mMin i) := by
        have hst := hr.succ (mMin i - 1); rw [Nat.sub_add_cancel hm_pos] at hst
        unfold gapStep at hst; split_ifs at hst
        · have hsucc : grCand h g u tgt A (mMin i)
              = (gapCand h g u (tgt (mMin i)) (mMin i) (A (mMin i - 1))).1 := by
            have := grCand_succ h g u tgt A (mMin i - 1)
            rwa [Nat.sub_add_cancel hm_pos] at this
          rw [hst, hsucc]
        · exfalso; rw [hst] at hAm
          have := (hr.inv hu0 (mMin i - 1) (mMin i) (A (mMin i - 1)).2.1 hAm).1; omega
      have hxm_ge_tgt : tgt (mMin i) ≤ (A (mMin i)).2.1 := by
        rw [hcand_m]
        have hsucc : grCand h g u tgt A (mMin i)
            = (gapCand h g u (tgt (mMin i)) (mMin i) (A (mMin i - 1))).1 := by
          have := grCand_succ h g u tgt A (mMin i - 1)
          rwa [Nat.sub_add_cancel hm_pos] at this
        rw [hsucc]; unfold gapCand
        cases hprev : (A (mMin i - 1)).1 with
        | none => exact le_max_right _ _
        | some px =>
            rcases px with ⟨k', x'⟩
            have hne : mMin i ≠ k' + 1 := fun heq => by
              have hpm := hmMin_prev_muted i
              have hk' : k' = mMin i - 1 := by omega
              subst hk'
              exact hpm (by rw [hprev, gapRun_xlast_of_played hu0 hr hprev])
            dsimp only; rw [ite_eq_right hne]
            exact (le_max_right _ _).trans (le_max_right _ _)
      have hnoJ_m : ∀ j ∈ Finset.Ico ((mMin i / B_s) * B_s) (((mMin i / B_s) + 1) * B_s),
          |X (j + 1) - X j - 1| ≤ δ_X := fun j hj => by
        by_contra hlt; push Not at hlt; exact hJm ⟨j, hj, hlt⟩
      by_cases hsame : mMin i / B_s = bAt i
      · have hmid := hEst_mid (mMin i) hEm hnoJ_m (hsame.symm ▸ hbi_pos) (hsame.symm ▸ hbi_play)
        rw [hsame] at hmid
        rcases le_total ((A (bAt i * B_s - 1)).2.1 + 1 + ((mMin i - bAt i * B_s : ℕ) : ℝ) + cap)
            (X (mMin i) - E_est) with hmin | hmin
        · rw [min_eq_left hmin] at hmid
          have hxm_ge : (A (bAt i * B_s - 1)).2.1 + 1 + ((mMin i - bAt i * B_s : ℕ) : ℝ) + cap
              ≤ (A (mMin i)).2.1 := le_trans hmid hxm_ge_tgt
          have hX_blk : X (mMin i) - X (bAt i * B_s)
              ≤ ((mMin i - bAt i * B_s : ℕ) : ℝ) * (1 + δ_X) := by
            have hlo : bAt i * B_s ≤ mMin i := by
              have := (Finset.mem_Ico.mp (hkMin_spec i).1).1; have := (hmMin_spec i).1; omega
            have hhi : mMin i < (bAt i + 1) * B_s := by
              have h1 := Nat.div_add_mod (mMin i) B_s; have h2 := Nat.mod_lt (mMin i) hBs
              rw [hsame, Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
            have hsum_X : X (mMin i) - X (bAt i * B_s)
                = ∑ j ∈ Finset.Ico (bAt i * B_s) (mMin i), (X (j + 1) - X j) := by
              suffices htel : ∀ a b, a ≤ b →
                  X b - X a = ∑ j ∈ Finset.Ico a b, (X (j + 1) - X j) from htel _ _ hlo
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => simp
              | succ r hr_le ih => rw [Finset.sum_Ico_succ_top hr_le, ← ih]; ring
            rw [hsum_X]
            calc ∑ j ∈ Finset.Ico (bAt i * B_s) (mMin i), (X (j + 1) - X j)
                ≤ ∑ _j ∈ Finset.Ico (bAt i * B_s) (mMin i), (1 + δ_X) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj_in : j ∈ Finset.Ico (bAt i * B_s) ((bAt i + 1) * B_s) :=
                    Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                      lt_trans (Finset.mem_Ico.mp hj).2 hhi⟩
                  have hjj := hnoJ_m j (by rwa [hsame])
                  linarith [(abs_le.mp hjj).2]
              _ = ((mMin i - bAt i * B_s : ℕ) : ℝ) * (1 + δ_X) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hmd_le : ((mMin i - bAt i * B_s : ℕ) : ℝ) ≤ (B_s : ℝ) := by
            have h1 := Nat.div_add_mod (mMin i) B_s; have h2 := Nat.mod_lt (mMin i) hBs
            rw [hsame, Nat.mul_comm] at h1
            have : mMin i - bAt i * B_s < B_s := by omega
            exact_mod_cast this.le
          have hmd_lt : mMin i - bAt i * B_s + 1 ≤ B_s := by
            have h1 := Nat.div_add_mod (mMin i) B_s; have h2 := Nat.mod_lt (mMin i) hBs
            rw [hsame, Nat.mul_comm] at h1; omega
          have hmd_le : ((mMin i - bAt i * B_s : ℕ) : ℝ) + 1 ≤ (B_s : ℝ) := by
            exact_mod_cast hmd_lt
          have hprev_step : X (bAt i * B_s) - X (bAt i * B_s - 1) ≤ 1 + δ_X := by
            dsimp only [Jump] at hJprev; push Not at hJprev
            have hpos : 0 < bAt i * B_s := Nat.mul_pos hbi_pos hBs
            rw [Nat.sub_add_cancel hpos] at hJprev
            linarith [(abs_le.mp hJprev).2]
          have hLm_le : Ldef (mMin i) ≤ max 0 (X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1
              - (cap - (B_s : ℝ) * δ_X)) := by
            dsimp only [Ldef]; rw [hxm]
            refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
            nlinarith only [hxm_ge, hX_blk, hprev_step, hmd_le, hδ0]
          rcases le_total (X (bAt i * B_s - 1) - (A (bAt i * B_s - 1)).2.1
              - (cap - (B_s : ℝ) * δ_X)) 0 with hneg | hpos'
          · rw [max_eq_left hneg] at hLm_le
            have hLnn : 0 ≤ Ldef (mMin i) := le_max_left _ _
            dsimp only [capEff] at hbi_big ⊢; linarith
          · rw [max_eq_right hpos'] at hLm_le
            have hBs_nn : (0 : ℝ) ≤ (B_s : ℝ) := Nat.cast_nonneg B_s
            dsimp only [capEff]; nlinarith only [hL_start, hLm_le, hE0, hu0, hBs_nn]
        · rw [min_eq_right hmin] at hmid
          have hLm : Ldef (mMin i) ≤ E_est := by
            dsimp only [Ldef]; rw [hxm]; exact max_le hE0 (by linarith)
          linarith
      · -- `mMin i` is in a later block `b' > bAt i`, so `(mMin i / B_s) * B_s - 1` is MUTED!
        have hb'_gt : bAt i < mMin i / B_s := by
          have h1 : bAt i * B_s ≤ mMin i := by
            have := (Finset.mem_Ico.mp (hkMin_spec i).1).1; have := (hmMin_spec i).1; omega
          have h2 : bAt i ≤ mMin i / B_s := (Nat.le_div_iff_mul_le hBs).mpr h1
          omega
        have hprev_blk_mut : grMuted A ((mMin i / B_s) * B_s - 1) := by
          refine hmMin_all_muted i ((mMin i / B_s) * B_s - 1) ?_ ?_
          · have hk_hi : kMin i < (bAt i + 1) * B_s :=
              lt_of_lt_of_le (Finset.mem_Ico.mp (hkMin_spec i).1).2 (min_le_right _ _)
            have hle : (bAt i + 1) * B_s ≤ (mMin i / B_s) * B_s :=
              Nat.mul_le_mul_right B_s hb'_gt
            omega
          · have h1 : (mMin i / B_s) * B_s ≤ mMin i := Nat.div_mul_le_self _ _
            have h2 : 0 < (mMin i / B_s) * B_s := Nat.mul_pos (by omega) hBs
            omega
        have hun := hEst_unclamp (mMin i) hEm hnoJ_m (Or.inr hprev_blk_mut)
        have hLm : Ldef (mMin i) ≤ E_est := by
          dsimp only [Ldef]; rw [hxm]; exact max_le hE0 (by linarith)
        linarith
    -- Sum `hdrop` over `Igood` using `sum_disjoint_drop_le`.
    set ig : Fin Igood.card ≃o Igood := Igood.orderIsoOfFin rfl
    have hdisj_sum := sum_disjoint_drop_le Ldef s (le_max_left _ _) hs_nn hstep
      (fun j : Fin Igood.card => bAt (ig j).1 * B_s - 1)
      (fun j : Fin Igood.card => mMin (ig j).1)
      (fun j => by
        have h1 := (Finset.mem_Ico.mp (hkMin_spec (ig j).1).1).1
        have h2 := (hmMin_spec (ig j).1).1; omega)
      (fun j => le_of_lt (lt_of_le_of_lt (hmMin_spec (ig j).1).2.1 (hbNext_ltK (ig j).1)))
      (fun j₁ j₂ hlt => by
        have hi : (ig j₁).1 < (ig j₂).1 := ig.strictMono hlt
        have h1 := (hmMin_spec (ig j₁).1).2.1
        have h2 := hb_mono (ig j₁).1 (ig j₂).1 hi
        have h3 : bNext (ig j₁).1 * B_s ≤ bAt (ig j₂).1 * B_s := Nat.mul_le_mul_right B_s h2
        omega)
    have hlow_sum : (Igood.card : ℝ) * (capEff - E_est)
        ≤ ∑ j : Fin Igood.card, (Ldef (bAt (ig j).1 * B_s - 1) - Ldef (mMin (ig j).1)) := by
      calc (Igood.card : ℝ) * (capEff - E_est)
          = ∑ _j : Fin Igood.card, (capEff - E_est) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin Igood.card, (Ldef (bAt (ig j).1 * B_s - 1) - Ldef (mMin (ig j).1)) :=
              Finset.sum_le_sum fun j _ => hdrop (ig j).1 (ig j).2
    have hcard_split : M ≤ Igood.card + (Finset.univ \ Igood).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Igood)
      simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
    have hIgood_ge : (B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ)
        ≤ (Igood.card : ℝ) := by
      have hM_eq : M + 1 = B_clamp.card := by omega
      have hnat : B_clamp.card ≤ Igood.card + 1 + NbadEstRes + 2 * Njump := by omega
      have hcast : (B_clamp.card : ℝ) ≤ (Igood.card : ℝ) + 1 + (NbadEstRes : ℝ)
          + 2 * (Njump : ℝ) := by exact_mod_cast hnat
      linarith
    have hmul_le : (capEff - E_est)
        * ((B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ))
        ≤ (Igood.card : ℝ) * (capEff - E_est) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hIgood_ge (by dsimp only [capEff]; linarith)
    linarith [hmul_le, hlow_sum, hdisj_sum, hsum_s]

private theorem gapRun_clamped_Dhi_bound_le {h g u E_est R_tube δ_X M_bad : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hu0 : 0 ≤ u) (_hE0 : 0 ≤ E_est) (_hδ0 : 0 ≤ δ_X) (_hδ1 : δ_X < 1) (hM0 : 0 ≤ M_bad)
    (hR : E_est + 1 + u < R_tube)
    (hr : GapRun h g u G tgt A)
    (EstBlk : ℕ → Prop) (Mhi : Finset ℕ) (K : ℕ)
    (hMhi_sub : Mhi ⊆ Finset.range K)
    (hMhi_gt : ∀ k ∈ Mhi, 0 < k ∧ grMuted A k
      ∧ (A (k - 1)).1 ≠ none ∧ X k + R_tube < grXLast X A (k - 1) + 1 + u)
    (hX_nn : ∀ k, EstBlk (k / B_s) → 0 ≤ X k + E_est)
    (hEst_upper : ∀ k, EstBlk (k / B_s) →
      ∀ k' x', (A (k - 1)).1 = some (k', x') → tgt k ≤ max (x' + 1 + u) (X k + E_est))
    (hEst_none : ∀ k, EstBlk (k / B_s) → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hBadPos : ∀ k, ¬ EstBlk (k / B_s) → ∀ x, (A k).1 = some (k, x) → |x - X k| ≤ M_bad) :
    let D0 := max 0 (grXLast X A 0 + (1 + u) - (X 0 + R_tube))
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    (1 - δ_X) * (Mhi.card : ℝ)
      ≤ D0 + (u + δ_X) * (K : ℝ) + sumJumpDown + M_bad * (NbadEstRes : ℝ) := by
  intro D0 NbadEstRes sumJumpDown
  set D := fun k => max 0 (grXLast X A k + (1 + u) - (X k + R_tube))
  have hstep : ∀ k ∈ Finset.range K,
      (if k + 1 ∈ Mhi then 1 - δ_X else 0)
        ≤ D k - D (k + 1) + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k))
          + (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
              then M_bad else 0) := by
    intro k _
    have hjd_nn : 0 ≤ max 0 ((1 - δ_X) - (X (k + 1) - X k)) := le_max_left _ _
    have hbe_nn : 0 ≤ (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
        then M_bad else 0) := by split_ifs <;> linarith
    have hDk_ge0 : 0 ≤ D k := le_max_left _ _
    have hDk_ge1 : grXLast X A k + (1 + u) - (X k + R_tube) ≤ D k := le_max_right _ _
    have hX_lb : 1 - δ_X - max 0 ((1 - δ_X) - (X (k + 1) - X k)) ≤ X (k + 1) - X k := by
      linarith [le_max_right (0 : ℝ) ((1 - δ_X) - (X (k + 1) - X k))]
    by_cases hmk1 : grMuted A (k + 1)
    · cases hAk : (A k).1 with
      | none =>
          have hA1n : (A (k + 1)).1 = none := (gapRun_muted_pos_eq hr k hmk1).trans hAk
          have hnot_hi : k + 1 ∉ Mhi := fun hh => (hMhi_gt (k + 1) hh).2.2.1 (by simpa using hAk)
          rw [ite_eq_right hnot_hi]
          have hDk_eq : D k = 0 := by
            dsimp only [D, grXLast]; rw [hAk]; exact max_eq_left (by linarith)
          have hDk1_eq : D (k + 1) = 0 := by
            dsimp only [D, grXLast]; rw [hA1n]; exact max_eq_left (by linarith)
          linarith
      | some px =>
          have hx_eq : grXLast X A (k + 1) = grXLast X A k := by
            unfold grXLast; rw [gapRun_muted_pos_eq hr k hmk1, hAk]
          by_cases hhi1 : k + 1 ∈ Mhi
          · rw [ite_eq_left hhi1]
            have hgt := (hMhi_gt (k + 1) hhi1).2.2.2
            rw [Nat.add_sub_cancel] at hgt
            have hDk1 : D (k + 1) = grXLast X A k + (1 + u) - (X (k + 1) + R_tube) := by
              dsimp only [D]; rw [hx_eq]; exact max_eq_right (by linarith)
            rw [hDk1]; linarith
          · rw [ite_eq_right hhi1]
            have hDk1_le : D (k + 1) ≤ D k + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
              dsimp only [D]; rw [hx_eq]; exact max_le (by linarith) (by linarith)
            linarith
    · have hnot_hi : k + 1 ∉ Mhi := fun hh => hmk1 (hMhi_gt (k + 1) hh).2.1
      rw [ite_eq_right hnot_hi]
      have hA1 : (A (k + 1)).1 = some (k + 1, (A (k + 1)).2.1) := by
        dsimp only [grMuted] at hmk1; push Not at hmk1; exact hmk1
      have hx1 : grXLast X A (k + 1) = (A (k + 1)).2.1 := by unfold grXLast; rw [hA1]
      have hcand1 : (A (k + 1)).2.1 = grCand h g u tgt A (k + 1) := by
        have hst := hr.succ k; unfold gapStep at hst; split_ifs at hst
        · rw [hst]; rfl
        · exfalso; rw [hst] at hA1
          have := (hr.inv hu0 k (k + 1) (A k).2.1 hA1).1; omega
      by_cases hmk : grMuted A k
      · by_cases hle_x : (A (k + 1)).2.1 ≤ grXLast X A k + 1 + u
        · have hDk1_le : D (k + 1)
              ≤ D k + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
            dsimp only [D]; rw [hx1]; exact max_le (by linarith) (by linarith)
          linarith
        · push Not at hle_x
          have hA1_eq : (A (k + 1)).2.1 = max 0 (tgt (k + 1)) := by
            rw [hcand1, grCand_succ]; unfold gapCand
            cases hAk : (A k).1 with
            | none => rfl
            | some px =>
                rcases px with ⟨k', x'⟩
                have hne : k + 1 ≠ k' + 1 := fun he => hmk (by
                  have : k' = k := by omega
                  subst this; rw [hAk, gapRun_xlast_of_played hu0 hr hAk])
                dsimp only; rw [ite_eq_right hne]
                have hx' : grXLast X A k = x' := by unfold grXLast; rw [hAk]
                rw [hcand1, grCand_succ] at hle_x; unfold gapCand at hle_x
                rw [hAk] at hle_x; dsimp only at hle_x; rw [ite_eq_right hne] at hle_x
                rw [hx'] at hle_x
                by_contra hne_max
                have hlt : max 0 (tgt (k + 1)) ≤ x' + 1 + u := by
                  by_contra hgt; push Not at hgt
                  exact hne_max (max_eq_right hgt.le)
                rw [max_eq_left hlt] at hle_x; linarith
          by_cases hEk1 : EstBlk ((k + 1) / B_s)
          · have ht_le : max 0 (tgt (k + 1)) ≤ X (k + 1) + E_est := by
              cases hAk : (A k).1 with
              | none =>
                  have he := hEst_none (k + 1) hEk1 (by simpa using hAk)
                  rw [max_eq_right he.1]; linarith [(abs_le.mp he.2).2]
              | some px =>
                  rcases px with ⟨k', x'⟩
                  have hx' : grXLast X A k = x' := by unfold grXLast; rw [hAk]
                  have hup := hEst_upper (k + 1) hEk1 k' x' (by simpa using hAk)
                  have hlt : x' + 1 + u < max 0 (tgt (k + 1)) := by
                    rw [← hx', ← hA1_eq]; exact hle_x
                  rcases le_total 0 (tgt (k + 1)) with h0 | h0
                  · rw [max_eq_right h0] at hlt ⊢
                    rcases le_total (x' + 1 + u) (X (k + 1) + E_est) with hmx | hmx
                    · rwa [max_eq_right hmx] at hup
                    · rw [max_eq_left hmx] at hup; linarith
                  · rw [max_eq_left h0]
                    exact hX_nn (k + 1) hEk1
            have hDk1_eq : D (k + 1) = 0 := by
              dsimp only [D]; rw [hx1, hA1_eq]; exact max_eq_left (by linarith)
            linarith
          · rw [ite_eq_left ⟨hEk1, hmk, hmk1⟩]
            have hbp := (abs_le.mp (hBadPos (k + 1) hEk1 (A (k + 1)).2.1 hA1)).2
            have hDk1_le : D (k + 1) ≤ M_bad := by
              dsimp only [D]; rw [hx1]; exact max_le hM0 (by linarith)
            linarith
      · have hAk : (A k).1 = some (k, (A k).2.1) := by
          dsimp only [grMuted] at hmk; push Not at hmk; exact hmk
        have hxk : grXLast X A k = (A k).2.1 := by unfold grXLast; rw [hAk]
        have hstep := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAk)).2
        have hDk1_le : D (k + 1) ≤ D k + (u + δ_X) + max 0 ((1 - δ_X) - (X (k + 1) - X k)) := by
          dsimp only [D]; rw [hx1, hcand1]; exact max_le (by linarith) (by linarith)
        linarith
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ k ∈ Finset.range K, (D k - D (k + 1)) = D 0 - D K := by
    have := Finset.sum_range_sub (fun k => -D k) K; simp only [neg_sub_neg] at this; exact this
  have hDK_nn : 0 ≤ D K := le_max_left _ _
  have hMhi_sum : ∑ k ∈ Finset.range K, (if k + 1 ∈ Mhi then 1 - δ_X else 0)
      = (Mhi.card : ℝ) * (1 - δ_X) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    congr 1; exact_mod_cast (by
      have hbi : ((Finset.range K).filter fun k => k + 1 ∈ Mhi).card = Mhi.card := by
        refine Finset.card_bij (fun k _ => k + 1)
          (fun k hk => (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => by omega)
          (fun m hm => ?_)
        have hm_pos := (hMhi_gt m hm).1
        have hm_lt := Finset.mem_range.mp (hMhi_sub hm)
        exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rwa [Nat.sub_add_cancel hm_pos]⟩, Nat.sub_add_cancel hm_pos⟩
      exact hbi)
  have hber_sum : ∑ k ∈ Finset.range K,
      (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) then M_bad else 0)
      = M_bad * (NbadEstRes : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [hMhi_sum, htel, hber_sum] at hsum
  have h1 : (K : ℝ) * (u + δ_X) = (u + δ_X) * (K : ℝ) := mul_comm _ _
  have h2 : (Mhi.card : ℝ) * (1 - δ_X) = (1 - δ_X) * (Mhi.card : ℝ) := mul_comm _ _
  linarith

private theorem gapRun_clamped_NbadBlk_le {B_s : ℕ} (hBs : 0 < B_s) {δ_X : ℝ} {X : ℕ → ℝ}
    (GoodBlk : ℕ → Prop) (K : ℕ) :
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let JumpBlk := fun b => ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), Jump j
    let JumpEnter := fun b => 0 < b ∧ Jump (b * B_s - 1)
    let GoodBlk' := fun b => GoodBlk b ∧ ¬ JumpBlk b ∧ ¬ JumpEnter b
    let NbadBlk := ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).card
    let Njump := ((Finset.range (K + B_s)).filter Jump).card
    ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card ≤ NbadBlk + 2 * Njump := by
  intro Jump JumpBlk JumpEnter GoodBlk' NbadBlk Njump
  have hsub : ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b)
      ⊆ (((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b)
        ∪ ((Finset.range (K / B_s + 1)).filter JumpBlk))
        ∪ ((Finset.range (K / B_s + 1)).filter JumpEnter) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_union, GoodBlk'] at hb ⊢; tauto
  have hjb_le : ((Finset.range (K / B_s + 1)).filter JumpBlk).card ≤ Njump := by
    let pick : ℕ → ℕ := fun b =>
      if h : JumpBlk b then Classical.choose h else 0
    refine Finset.card_le_card_of_injOn pick (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ heq => ?_)
    · have hb' := Finset.mem_filter.mp hb
      have hp := Classical.choose_spec hb'.2
      have hmem : pick b ∈ Finset.Ico (b * B_s) ((b + 1) * B_s) := by
        dsimp only [pick]; rw [dite_eq_left hb'.2]; exact hp.1
      have hjp : Jump (pick b) := by dsimp only [pick]; rw [dite_eq_left hb'.2]; exact hp.2
      have hb_le : b ≤ K / B_s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'.1)
      have hltK : pick b < K + B_s := by
        have hhi := (Finset.mem_Ico.mp hmem).2
        have hdm : (K / B_s) * B_s ≤ K := Nat.div_mul_le_self K B_s
        have hbm : b * B_s ≤ (K / B_s) * B_s := Nat.mul_le_mul_right B_s hb_le
        rw [Nat.add_mul, one_mul] at hhi; omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hjp⟩)
    · have hb₁' := (Finset.mem_filter.mp hb₁).2; have hb₂' := (Finset.mem_filter.mp hb₂).2
      have hm₁ : pick b₁ ∈ Finset.Ico (b₁ * B_s) ((b₁ + 1) * B_s) := by
        dsimp only [pick]; rw [dite_eq_left hb₁']; exact (Classical.choose_spec hb₁').1
      have hm₂ : pick b₂ ∈ Finset.Ico (b₂ * B_s) ((b₂ + 1) * B_s) := by
        dsimp only [pick]; rw [dite_eq_left hb₂']; exact (Classical.choose_spec hb₂').1
      have hd₁ : pick b₁ / B_s = b₁ := by
        have hlo := (Finset.mem_Ico.mp hm₁).1; have hhi := (Finset.mem_Ico.mp hm₁).2
        rw [Nat.add_mul, one_mul] at hhi
        have : pick b₁ = (pick b₁ - b₁ * B_s) + b₁ * B_s := by omega
        rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
      have hd₂ : pick b₂ / B_s = b₂ := by
        have hlo := (Finset.mem_Ico.mp hm₂).1; have hhi := (Finset.mem_Ico.mp hm₂).2
        rw [Nat.add_mul, one_mul] at hhi
        have : pick b₂ = (pick b₂ - b₂ * B_s) + b₂ * B_s := by omega
        rw [this, Nat.add_mul_div_right _ _ hBs, Nat.div_eq_of_lt (by omega), zero_add]
      rw [← hd₁, ← hd₂, heq]
  have hje_le : ((Finset.range (K / B_s + 1)).filter JumpEnter).card ≤ Njump := by
    refine Finset.card_le_card_of_injOn (fun b => b * B_s - 1) (fun b hb => ?_)
      (fun b₁ hb₁ b₂ hb₂ heq => ?_)
    · have hb' := Finset.mem_filter.mp hb
      have hb_le : b ≤ K / B_s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'.1)
      have hdm : (K / B_s) * B_s ≤ K := Nat.div_mul_le_self K B_s
      have hbm : b * B_s ≤ (K / B_s) * B_s := Nat.mul_le_mul_right B_s hb_le
      have hpos : 0 < b * B_s := Nat.mul_pos hb'.2.1 hBs
      have hlt_kb : b * B_s - 1 < K + B_s := by have := le_trans hbm hdm; omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_kb, hb'.2.2⟩)
    · have hb₁' := (Finset.mem_filter.mp hb₁).2.1; have hb₂' := (Finset.mem_filter.mp hb₂).2.1
      have hp₁ : 0 < b₁ * B_s := Nat.mul_pos hb₁' hBs
      have hp₂ : 0 < b₂ * B_s := Nat.mul_pos hb₂' hBs
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right hBs (by omega)
  have hu1 := Finset.card_union_le
    (((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b)
      ∪ ((Finset.range (K / B_s + 1)).filter JumpBlk))
    ((Finset.range (K / B_s + 1)).filter JumpEnter)
  have hu2 := Finset.card_union_le
    ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b)
    ((Finset.range (K / B_s + 1)).filter JumpBlk)
  have hc := (Finset.card_le_card hsub).trans (hu1.trans (Nat.add_le_add hu2 le_rfl))
  omega

private theorem gapRun_clamped_Mlo_bound_le {h g u E_est R_tube δ_X M_bad : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hM0 : 0 ≤ M_bad)
    (hr : GapRun h g u G tgt A)
    (EstBlk : ℕ → Prop) (Mlo' : Finset ℕ) (K : ℕ)
    (hMlo'_sub : Mlo' ⊆ Finset.range K)
    (hMlo'_drop : ∀ k ∈ Mlo',
      R_tube - E_est - 1 - u
        ≤ max 0 (X k - grXLast X A k) - max 0 (X (k + 1) - grXLast X A (k + 1)))
    (hEst_none : ∀ k, EstBlk (k / B_s) → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hBadPos : ∀ k, ¬ EstBlk (k / B_s) → ∀ x, (A k).1 = some (k, x) → |x - X k| ≤ M_bad) :
    let L0 := max 0 (X 0 - grXLast X A 0)
    let Nmut := ((Finset.range K).filter (grMuted A)).card
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    (R_tube - E_est - 1 - u) * (Mlo'.card : ℝ)
      ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ)
        + E_est + M_bad * (NbadEstRes : ℝ) := by
  intro L0 Nmut NbadEstRes sumJumpUp
  set Ldef := fun m => max 0 (X m - grXLast X A m)
  have hstep : ∀ k ∈ Finset.range K,
      (if k ∈ Mlo' then R_tube - E_est - 1 - u else 0)
        ≤ Ldef k - Ldef (k + 1) + (u + δ_X) + max 0 ((X (k + 1) - X k) - (1 + δ_X))
          + (if grMuted A (k + 1) then 1 + δ_X else 0)
          + (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0)
          + (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
              then M_bad else 0) := by
    intro k _
    by_cases hmlo : k ∈ Mlo'
    · rw [ite_eq_left hmlo]
      have hd := hMlo'_drop k hmlo
      have h1 : 0 ≤ max 0 ((X (k + 1) - X k) - (1 + δ_X)) := le_max_left _ _
      have h2 : 0 ≤ (if grMuted A (k + 1) then 1 + δ_X else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0) := by
        split_ifs <;> linarith
      have h4 : 0 ≤ (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)
          then M_bad else 0) := by split_ifs <;> linarith
      dsimp only [Ldef]; linarith
    · rw [ite_eq_right hmlo]
      have hst := gapRun_clamped_step_Ldef hu0 hE0 hδ0 hM0 hr (fun k => EstBlk (k / B_s))
        hEst_none hBadPos k
      dsimp only at hst; linarith
  have hL_sum := Finset.sum_le_sum hstep
  have hMlo'_sum : ∑ k ∈ Finset.range K, (if k ∈ Mlo' then R_tube - E_est - 1 - u else 0)
      = (Mlo'.card : ℝ) * (R_tube - E_est - 1 - u) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hMlo'_sub]
  have hL_tel : ∑ k ∈ Finset.range K, (Ldef k - Ldef (k + 1)) = Ldef 0 - Ldef K := by
    have := Finset.sum_range_sub (fun k => -Ldef k) K; simp only [neg_sub_neg] at this; exact this
  have hLK_nn : 0 ≤ Ldef K := le_max_left _ _
  have hmut_sum : ∑ k ∈ Finset.range K, (if grMuted A (k + 1) then 1 + δ_X else 0)
      ≤ (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hsub : ((Finset.range K).filter fun t => grMuted A (t + 1))
        ⊆ ((Finset.range K).filter fun t => t + 1 < K ∧ grMuted A (t + 1)) ∪ {K - 1} := by
      intro t ht; rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      have ht' := Finset.mem_filter.mp ht; have htr := Finset.mem_range.mp ht'.1
      by_cases hlt : t + 1 < K
      · exact Or.inl ⟨ht'.1, hlt, ht'.2⟩
      · exact Or.inr (by omega)
    have hinj : ((Finset.range K).filter fun t => t + 1 < K ∧ grMuted A (t + 1)).card ≤ Nmut :=
      Finset.card_le_card_of_injOn (fun t => t + 1) (fun t ht => by
        have ht' := Finset.mem_filter.mp ht
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht'.2.1, ht'.2.2⟩))
        (fun _ _ _ _ h => by dsimp only at h; omega)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((Finset.range K).filter fun t => t + 1 < K ∧ grMuted A (t + 1)) {K - 1}
    simp only [Finset.card_singleton] at h2
    exact_mod_cast
      (show ((Finset.range K).filter fun t => grMuted A (t + 1)).card ≤ Nmut + 1 by omega)
  have hfp_sum : ∑ k ∈ Finset.range K, (if (A k).1 = none ∧ ¬ grMuted A (k + 1) then E_est else 0)
      ≤ E_est := by
    have hfirst_le : ((Finset.range K).filter fun k => (A k).1 = none ∧ ¬ grMuted A (k + 1)).card
        ≤ 1 := by
      have hmono : ∀ a b, a ≤ b → (A a).1 ≠ none → (A b).1 ≠ none := by
        intro a b hab hne
        induction b, hab using Nat.le_induction with
        | base => exact hne
        | succ m _ ih =>
            by_cases hm1 : grMuted A (m + 1)
            · rwa [gapRun_muted_pos_eq hr m hm1]
            · intro hnone; exact hm1 (by unfold grMuted; rw [hnone]; simp)
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hne1 : (A (a + 1)).1 ≠ none := by
          have := ha'.2.2; dsimp only [grMuted] at this; push Not at this; rw [this]; simp
        exact hmono (a + 1) b (by omega) hne1 hb'.2.1
      · have hne1 : (A (b + 1)).1 ≠ none := by
          have := hb'.2.2; dsimp only [grMuted] at this; push Not at this; rw [this]; simp
        exact hmono (b + 1) a (by omega) hne1 ha'.2.1
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
    have h1 : (((Finset.range K).filter fun k =>
        (A k).1 = none ∧ ¬ grMuted A (k + 1)).card : ℝ) ≤ 1 := by exact_mod_cast hfirst_le
    nlinarith only [h1, hE0]
  have hbr_sum : ∑ k ∈ Finset.range K,
      (if ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1) then M_bad else 0)
      = M_bad * (NbadEstRes : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hL_sum
  rw [hMlo'_sum, hL_tel, hbr_sum] at hL_sum
  have h1 : (K : ℝ) * (u + δ_X) = (u + δ_X) * (K : ℝ) := mul_comm _ _
  have h2 : (Mlo'.card : ℝ) * (R_tube - E_est - 1 - u)
      = (R_tube - E_est - 1 - u) * (Mlo'.card : ℝ) := mul_comm _ _
  have hL0_eq : Ldef 0 = L0 := rfl
  linarith [hL_sum, hmut_sum, hfp_sum]

private theorem clamped_mute_combine {Bs Nmut NbadBlk Njump NbadEstRes Mlo Mhi Bclamp
    D0 L0 u δ_X K sumJD sumJU E_est M_bad α β : ℝ}
    (h1mαβ : 0 < 1 - (α + β)) (hαβ_pos : 0 < α + β)
    (hpart : Nmut ≤ (Bs + 1) * (NbadBlk + 2 * Njump) + Bs * Bclamp + Mlo + Mhi + 2)
    (hMhi : Mhi ≤ (D0 + (u + δ_X) * K + sumJD + M_bad * NbadEstRes) / (1 - δ_X))
    (hMlo : Mlo ≤ α * ((L0 + (u + δ_X) * K + sumJU + E_est + M_bad * NbadEstRes) + Nmut + 1))
    (hBc : Bs * Bclamp ≤ Bs * (1 + NbadEstRes + 2 * Njump)
        + β * ((L0 + (u + δ_X) * K + sumJU + E_est + M_bad * NbadEstRes) + Nmut + 1)) :
    Nmut ≤ (1 / (1 - (α + β)))
      * ((Bs + 1) * NbadBlk + (4 * Bs + 2) * Njump + Bs * NbadEstRes + Bs + 2 + α + β
        + (D0 + (u + δ_X) * K + sumJD + M_bad * NbadEstRes) / (1 - δ_X)
        + (α + β) * (L0 + (u + δ_X) * K + sumJU + E_est + M_bad * NbadEstRes)) := by
  have hcomb : (1 - (α + β)) * Nmut
      ≤ (Bs + 1) * NbadBlk + (4 * Bs + 2) * Njump + Bs * NbadEstRes + Bs + 2 + α + β
        + (D0 + (u + δ_X) * K + sumJD + M_bad * NbadEstRes) / (1 - δ_X)
        + (α + β) * (L0 + (u + δ_X) * K + sumJU + E_est + M_bad * NbadEstRes) := by
    have _ := hαβ_pos
    nlinarith only [hpart, hMhi, hMlo, hBc]
  have h1a := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one h1mαβ.le)
  rw [← mul_assoc, one_div_mul_cancel h1mαβ.ne', one_mul] at h1a
  exact h1a

/-- **Clamped block-target mute-count bound (`gapRun_clamped_mute_count_le`):**
generalizes `gapRun_mute_count_le` to ANY block-clamped target `tgt` (specifically
`unifiedClampBlockTarget` with ANY symbolic `clampDur` satisfying
`cap = clampDur * rate > 2 * E_est + B_s * (1 + u + δ_X)`).
Every parameter (`B_s`, `cap`, `R_tube`, `E_est`, `u`, `δ_X`, `M_bad`, `α`, `β`) appears
explicitly and symbolically — zero hardcoded constants! -/
theorem gapRun_clamped_mute_count_le {h g u E_est R_tube δ_X M_bad cap α β : ℝ} {B_s : ℕ}
    {G : ℕ → ℝ → Bool} {tgt X : ℕ → ℝ} {A : ℕ → Option (ℕ × ℝ) × ℝ × ℝ}
    (hBs : 0 < B_s) (hu0 : 0 ≤ u) (hE0 : 0 ≤ E_est) (hδ0 : 0 ≤ δ_X) (hδ1 : δ_X < 1)
    (hM0 : 0 ≤ M_bad) (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ1 : α + β < 1)
    (hR_lo : E_est + 2 * (1 + u) + δ_X < R_tube)
    (hR_ge : 1 + δ_X ≤ α * (R_tube - E_est - 1 - u))
    (hcap_pos : 0 < cap - 2 * E_est - (B_s : ℝ) * (1 + u + δ_X))
    (hcap_ge : (B_s : ℝ) * (1 + δ_X) ≤ β * (cap - 2 * E_est - (B_s : ℝ) * (1 + u + δ_X)))
    (hr : GapRun h g u G tgt A)
    (EstBlk TubeBlk : ℕ → Prop)
    (hX_nn : ∀ k, EstBlk (k / B_s) → 0 ≤ X k + E_est)
    (hEst_none : ∀ k, EstBlk (k / B_s) → (A (k - 1)).1 = none → 0 ≤ tgt k ∧ |tgt k - X k| ≤ E_est)
    (hEst_upper : ∀ k, EstBlk (k / B_s) →
      ∀ k' x', (A (k - 1)).1 = some (k', x') → tgt k ≤ max (x' + 1 + u) (X k + E_est))
    (hEst_unclamp : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      ((k / B_s) = 0 ∨ (A ((k / B_s) * B_s - 1)).1
          ≠ some ((k / B_s) * B_s - 1, (A ((k / B_s) * B_s - 1)).2.1)) →
      X k - E_est ≤ tgt k)
    (hEst_mid : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      0 < k / B_s →
      (A ((k / B_s) * B_s - 1)).1 = some ((k / B_s) * B_s - 1, (A ((k / B_s) * B_s - 1)).2.1) →
      min ((A ((k / B_s) * B_s - 1)).2.1 + 1 + ((k - (k / B_s) * B_s : ℕ) : ℝ) + cap)
        (X k - E_est) ≤ tgt k)
    (hTube : ∀ k, TubeBlk (k / B_s) → ∀ x, |x - X k| ≤ R_tube → G k x = true)
    (hBadPos : ∀ k, ¬ EstBlk (k / B_s) → ∀ x, (A k).1 = some (k, x) → |x - X k| ≤ M_bad)
    (K : ℕ) :
    let GoodBlk := fun b => EstBlk b ∧ TubeBlk b
    let muted := fun k => (A k).1 ≠ some (k, (A k).2.1)
    let Jump := fun k => δ_X < |X (k + 1) - X k - 1|
    let NbadBlk := ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk b).card
    let NbadEstRes := ((Finset.range K).filter fun k =>
      ¬ EstBlk ((k + 1) / B_s) ∧ muted k ∧ ¬ muted (k + 1)).card
    let Njump := ((Finset.range (K + B_s)).filter Jump).card
    let sumJumpDown := ∑ k ∈ Finset.range K, max 0 ((1 - δ_X) - (X (k + 1) - X k))
    let sumJumpUp := ∑ k ∈ Finset.range K, max 0 ((X (k + 1) - X k) - (1 + δ_X))
    let x0 := match (A 0).1 with | none => X 0 | some (_, x) => x
    let D0 := max 0 (x0 + (1 + u) - (X 0 + R_tube))
    let L0 := max 0 (X 0 - x0)
    let Nmut := ((Finset.range K).filter muted).card
    (Nmut : ℝ)
      ≤ (1 / (1 - (α + β)))
        * ((((B_s + 1 : ℕ) : ℝ) * (NbadBlk : ℝ))
          + (((4 * B_s + 2 : ℕ) : ℝ)) * (Njump : ℝ)
          + (B_s : ℝ) * (NbadEstRes : ℝ) + (B_s : ℝ) + 2 + α + β
          + (D0 + (u + δ_X) * (K : ℝ) + sumJumpDown + M_bad * (NbadEstRes : ℝ)) / (1 - δ_X)
          + (α + β) * (L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + E_est
              + M_bad * (NbadEstRes : ℝ))) := by
  intro GoodBlk muted Jump NbadBlk NbadEstRes Njump sumJumpDown sumJumpUp x0 D0 L0 Nmut
  have hNmut_eq : ((Finset.range K).filter (grMuted A)).card = Nmut := by
    dsimp only [Nmut]; congr 1; ext k; simp [Finset.mem_filter, grMuted, muted]
  have hNber_eq : ((Finset.range K).filter fun k =>
      ¬ EstBlk ((k + 1) / B_s) ∧ grMuted A k ∧ ¬ grMuted A (k + 1)).card = NbadEstRes := by
    dsimp only [NbadEstRes]; congr 1; ext k; simp [Finset.mem_filter, grMuted, muted]
  have hEst_mid' : ∀ k, EstBlk (k / B_s) →
      (∀ j ∈ Finset.Ico ((k / B_s) * B_s) (((k / B_s) + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X) →
      0 < k / B_s → ¬ grMuted A ((k / B_s) * B_s - 1) →
      min ((A ((k / B_s) * B_s - 1)).2.1 + 1 + ((k - (k / B_s) * B_s : ℕ) : ℝ) + cap)
        (X k - E_est) ≤ tgt k := fun k h1 h2 h3 h4 =>
    hEst_mid k h1 h2 h3 (by dsimp only [grMuted] at h4; push Not at h4; exact h4)
  let JumpBlk := fun b => ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), Jump j
  let JumpEnter := fun b => 0 < b ∧ Jump (b * B_s - 1)
  let GoodBlk' := fun b => GoodBlk b ∧ ¬ JumpBlk b ∧ ¬ JumpEnter b
  let Good' := fun k => GoodBlk' (k / B_s)
  let capEff := cap - E_est - (B_s : ℝ) * (1 + u + δ_X)
  let B_clamp := (Finset.range (K / B_s + 1)).filter fun b =>
    EstBlk b ∧ ¬ JumpBlk b ∧ 0 < b ∧ ¬ grMuted A (b * B_s - 1)
      ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), grMuted A k)
      ∧ capEff < X (b * B_s - 1) - (A (b * B_s - 1)).2.1
  let Mlo := (Finset.range K).filter fun k =>
    0 < k ∧ Good' k ∧ (k / B_s) ∉ B_clamp ∧ grMuted A k ∧ ¬ grMuted A (k - 1)
      ∧ grCand h g u tgt A k < X k - R_tube
  let Mhi := (Finset.range K).filter fun k =>
    0 < k ∧ Good' k ∧ (k / B_s) ∉ B_clamp ∧ grMuted A k
      ∧ ¬ (¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube)
  let Mlo' := Mlo.filter fun k => k + 1 < K ∧ Good' (k + 1)
  -- Helper: on any block `b` with `GoodBlk' b`, `b ∉ B_clamp`, containing a muted `k < K`,
  -- every sample `m` in block `b` satisfies `X m - E_est ≤ tgt m`!
  have hEst_lo_of_not_Bclamp : ∀ {b k m : ℕ}, k < K → b = k / B_s → m / B_s = b →
      GoodBlk' b → b ∉ B_clamp → grMuted A k → X m - E_est ≤ tgt m := by
    intro b k m hk hbk hmb hgb hnb hmk
    have hnoJ : ∀ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), |X (j + 1) - X j - 1| ≤ δ_X := by
      intro j hj; by_contra hlt; push Not at hlt; exact hgb.2.1 ⟨j, hj, hlt⟩
    by_cases hb0 : b = 0
    · exact hEst_unclamp m (hmb.symm ▸ hgb.1.1) (hmb.symm ▸ hnoJ) (Or.inl (hmb.trans hb0))
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
      by_cases hprev : grMuted A (b * B_s - 1)
      · exact hEst_unclamp m (hmb.symm ▸ hgb.1.1) (hmb.symm ▸ hnoJ)
          (Or.inr (by rw [hmb]; exact hprev))
      · have hle_cap : X (b * B_s - 1) - (A (b * B_s - 1)).2.1 ≤ capEff := by
          by_contra hgt; push Not at hgt
          apply hnb
          have hb_rg : b ∈ Finset.range (K / B_s + 1) := by
            rw [Finset.mem_range, hbk]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.le)
          have hk_ico : k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)) := by
            rw [Finset.mem_Ico]; refine ⟨by rw [hbk]; exact Nat.div_mul_le_self k B_s, lt_min hk ?_⟩
            have h1 := Nat.div_add_mod k B_s; have h2 := Nat.mod_lt k hBs
            rw [← hbk, Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
          simp only [B_clamp, Finset.mem_filter]
          exact ⟨hb_rg, hgb.1.1, hgb.2.1, hb_pos, hprev, ⟨k, hk_ico, hmk⟩, hgt⟩
        have hmid := hEst_mid' m (hmb.symm ▸ hgb.1.1) (hmb.symm ▸ hnoJ)
          (hmb.symm ▸ hb_pos) (by rw [hmb]; exact hprev)
        rw [hmb] at hmid
        have hm_lo : b * B_s ≤ m := by rw [← hmb]; exact Nat.div_mul_le_self m B_s
        have hm_hi : m < (b + 1) * B_s := by
          have h1 := Nat.div_add_mod m B_s; have h2 := Nat.mod_lt m hBs
          rw [hmb, Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
        have hX_blk : X m - X (b * B_s) ≤ ((m - b * B_s : ℕ) : ℝ) * (1 + δ_X) := by
          suffices htel : ∀ a c, a ≤ c → X c - X a = ∑ j ∈ Finset.Ico a c, (X (j + 1) - X j) by
            rw [htel _ _ hm_lo]
            calc ∑ j ∈ Finset.Ico (b * B_s) m, (X (j + 1) - X j)
                ≤ ∑ _j ∈ Finset.Ico (b * B_s) m, (1 + δ_X) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj' := hnoJ j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                    lt_trans (Finset.mem_Ico.mp hj).2 hm_hi⟩)
                  linarith [(abs_le.mp hj').2]
              _ = ((m - b * B_s : ℕ) : ℝ) * (1 + δ_X) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          intro a c hac
          induction c, hac using Nat.le_induction with
          | base => simp
          | succ r hr_le ih => rw [Finset.sum_Ico_succ_top hr_le, ← ih]; ring
        have hX_ent : X (b * B_s) - X (b * B_s - 1) ≤ 1 + δ_X := by
          have hne : ¬ Jump (b * B_s - 1) := fun hj => hgb.2.2 ⟨hb_pos, hj⟩
          dsimp only [Jump] at hne; push Not at hne
          rw [Nat.sub_add_cancel (Nat.mul_pos hb_pos hBs)] at hne
          linarith [(abs_le.mp hne).2]
        have hm_sub_le : ((m - b * B_s : ℕ) : ℝ) + 1 ≤ (B_s : ℝ) := by
          have : m - b * B_s + 1 ≤ B_s := by rw [Nat.add_mul, one_mul] at hm_hi; omega
          exact_mod_cast this
        have hBs_nn : (0 : ℝ) ≤ (B_s : ℝ) := Nat.cast_nonneg B_s
        have hmin_ge : X m - E_est ≤ (A (b * B_s - 1)).2.1 + 1 + ((m - b * B_s : ℕ) : ℝ) + cap := by
          dsimp only [capEff] at hle_cap
          nlinarith only [hle_cap, hX_blk, hX_ent, hm_sub_le, hδ0, hu0, hE0, hBs_nn]
        rw [min_eq_right hmin_ge] at hmid
        exact hmid
  -- 1. Count bad blocks `NbadBlk' ≤ NbadBlk + 2 * Njump` and apply `blockPred_bad_and_entry_le`.
  have hNbadBlk'_le : ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card
      ≤ NbadBlk + 2 * Njump := by
    have h := gapRun_clamped_NbadBlk_le (δ_X := δ_X) (X := X) hBs GoodBlk K
    dsimp only at h
    convert h using 1
    · congr 1; ext b; simp [GoodBlk', JumpBlk, JumpEnter, Jump]
    · dsimp only [NbadBlk, Njump]
      congr 1; congr 1; ext b; simp
  obtain ⟨hNbad_le, hNbadEnt_le⟩ := blockPred_bad_and_entry_le hBs GoodBlk' K
  -- 2. Partition all muted samples in `Finset.range K`.
  have hMclamp_le : ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp).card
      ≤ B_s * B_clamp.card := by
    have hsub : ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)
        ⊆ B_clamp.biUnion fun b => Finset.Ico (b * B_s) ((b + 1) * B_s) := by
      intro k hk; obtain ⟨_, hkb⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_biUnion]
      refine ⟨k / B_s, hkb, Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self k B_s, ?_⟩⟩
      have h1 := Nat.div_add_mod k B_s; have h2 := Nat.mod_lt k hBs
      rw [Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
    calc ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp).card
        ≤ (B_clamp.biUnion fun b => Finset.Ico (b * B_s) ((b + 1) * B_s)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B_clamp, (Finset.Ico (b * B_s) ((b + 1) * B_s)).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ B_clamp, B_s := Finset.sum_congr rfl fun b _ => by
            rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      _ = B_s * B_clamp.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hpart : Nmut ≤ 1 + ((Finset.range K).filter fun k => ¬ Good' k).card
      + B_s * B_clamp.card + Mlo.card + Mhi.card := by
    have hsub : (Finset.range K).filter (grMuted A)
        ⊆ (({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
          ∪ ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)) ∪ Mlo ∪ Mhi := by
      intro k hk; obtain ⟨hkr, hmk⟩ := Finset.mem_filter.mp hk
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Mlo, Mhi]
      by_cases h0 : k = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
      · by_cases hg : Good' k
        · by_cases hbc : (k / B_s) ∈ B_clamp
          · exact Or.inl (Or.inl (Or.inr ⟨hkr, hbc⟩))
          · by_cases hlo : ¬ grMuted A (k - 1) ∧ grCand h g u tgt A k < X k - R_tube
            · exact Or.inl (Or.inr ⟨hkr, Nat.pos_of_ne_zero h0, hg, hbc, hmk, hlo.1, hlo.2⟩)
            · exact Or.inr ⟨hkr, Nat.pos_of_ne_zero h0, hg, hbc, hmk, hlo⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hkr, hg⟩)))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
        ∪ ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)) ∪ Mlo) Mhi
    have h3 := Finset.card_union_le
      (({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
        ∪ ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)) Mlo
    have h4 := Finset.card_union_le
      ({0} ∪ ((Finset.range K).filter fun k => ¬ Good' k))
      ((Finset.range K).filter fun k => (k / B_s) ∈ B_clamp)
    have h5 := Finset.card_union_le ({0} : Finset ℕ) ((Finset.range K).filter fun k => ¬ Good' k)
    simp only [Finset.card_singleton] at h5; rw [← hNmut_eq]; omega
  -- 3. `Mlo.card ≤ Mlo'.card + NbadEntry' + 1`.
  have hMlo_split : Mlo.card
      ≤ Mlo'.card
        + ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card + 1 := by
    have hsub : Mlo ⊆ Mlo'
        ∪ ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1))
        ∪ {K - 1} := by
      intro k hk; have hk' := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hk'.1
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Mlo']
      by_cases hlt : k + 1 < K
      · by_cases hg1 : Good' (k + 1)
        · exact Or.inl (Or.inl ⟨hk, hlt, hg1⟩)
        · exact Or.inl (Or.inr ⟨hk'.1, hlt, hk'.2.2.1, hg1⟩)
      · exact Or.inr (by omega)
    have hinj : ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1)).card
        ≤ ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card :=
      Finset.card_le_card_of_injOn (fun k => k + 1) (fun k hk => by
        have hk' := Finset.mem_filter.mp hk
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'.2.1,
          hk'.2.2.2, Or.inr (by simpa using hk'.2.2.1)⟩))
        (fun _ _ _ _ h => by dsimp only at h; omega)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (Mlo' ∪ ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1))) {K - 1}
    have h3 := Finset.card_union_le Mlo'
      ((Finset.range K).filter fun k => k + 1 < K ∧ Good' k ∧ ¬ Good' (k + 1))
    simp only [Finset.card_singleton] at h2; omega
  -- 4. Verify `hMhi_gt` for every `k ∈ Mhi` and bound `Mhi.card` via `gapRun_clamped_Dhi_bound_le`.
  have hMhi_gt : ∀ k ∈ Mhi, 0 < k ∧ grMuted A k
      ∧ (A (k - 1)).1 ≠ none ∧ X k + R_tube < grXLast X A (k - 1) + 1 + u := by
    intro k hk
    obtain ⟨hkr, hk_pos, hgk, hnbc, hmk, hnot_lo⟩ := Finset.mem_filter.mp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hfar : R_tube < |grCand h g u tgt A (j + 1) - X (j + 1)| := by
      by_contra hle; push Not at hle
      have hg := hTube (j + 1) hgk.1.2 _ hle
      have hst := hr.succ j; unfold gapStep at hst; rw [← grCand_succ, ite_eq_left hg] at hst
      exact hmk (by rw [hst]; rfl)
    have hlo_tgt : X (j + 1) - E_est ≤ tgt (j + 1) :=
      hEst_lo_of_not_Bclamp (Finset.mem_range.mp hkr) rfl rfl hgk hnbc hmk
    cases hAj : (A j).1 with
    | none =>
        exfalso
        have he := hEst_none (j + 1) hgk.1.1 (by simpa using hAj)
        have hc : grCand h g u tgt A (j + 1) = tgt (j + 1) := by
          rw [grCand_succ]; unfold gapCand; rw [hAj]; exact max_eq_right he.1
        rw [hc] at hfar; linarith [he.2]
    | some px =>
        rcases px with ⟨k', x'⟩
        have hne_none : (A (j + 1 - 1)).1 ≠ none := by simp [hAj]
        have hx' : grXLast X A (j + 1 - 1) = x' := by unfold grXLast; simp [hAj]
        refine ⟨hk_pos, hmk, hne_none, ?_⟩
        rw [hx']
        by_cases hcont : k' = j
        · rcases hcont with rfl
          have hnm_j : ¬ grMuted A (k' + 1 - 1) := by
            simpa [grMuted, hAj] using (gapRun_xlast_of_played hu0 hr hAj).symm
          have hge_lo : X (k' + 1) - R_tube ≤ grCand h g u tgt A (k' + 1) := by
            by_contra hlt; push Not at hlt; exact hnot_lo ⟨hnm_j, hlt⟩
          have hgt_hi : X (k' + 1) + R_tube < grCand h g u tgt A (k' + 1) := by
            have := lt_abs.mp hfar; rcases this with h1 | h1 <;> linarith
          have hstep := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAj)).2
          linarith
        · have hc : grCand h g u tgt A (j + 1) = max (x' + 1 + u) (max 0 (tgt (j + 1))) := by
            rw [grCand_succ]; unfold gapCand; rw [hAj]; dsimp only
            rw [ite_eq_right (by omega : j + 1 ≠ k' + 1)]
          have hup := hEst_upper (j + 1) hgk.1.1 k' x' (by simpa using hAj)
          have hc_ge : X (j + 1) - E_est ≤ grCand h g u tgt A (j + 1) := by
            rw [hc]; exact hlo_tgt.trans ((le_max_right _ _).trans (le_max_right _ _))
          have hgt_hi : X (j + 1) + R_tube < grCand h g u tgt A (j + 1) := by
            have := lt_abs.mp hfar; rcases this with h1 | h1 <;> linarith
          by_contra hle; push Not at hle
          have h0_le : 0 ≤ X (j + 1) + R_tube := by have := hX_nn (j + 1) hgk.1.1; linarith
          have ht_le : tgt (j + 1) ≤ X (j + 1) + R_tube :=
            hup.trans (max_le hle (by linarith))
          have hc_le : grCand h g u tgt A (j + 1) ≤ X (j + 1) + R_tube := by
            rw [hc]; exact max_le hle (max_le h0_le ht_le)
          linarith
  have hD := gapRun_clamped_Dhi_bound_le hu0 hE0 hδ0 hδ1 hM0 (by linarith) hr EstBlk Mhi K
    (Finset.filter_subset _ _) hMhi_gt hX_nn hEst_upper hEst_none hBadPos
  -- 5. Bound `Mlo'.card` via `gapRun_clamped_Mlo_bound_le`.
  have hMlo'_drop : ∀ k ∈ Mlo',
      R_tube - E_est - 1 - u
        ≤ max 0 (X k - grXLast X A k) - max 0 (X (k + 1) - grXLast X A (k + 1)) := by
    intro k hmlo
    obtain ⟨hk_lo, _, hgk1⟩ := Finset.mem_filter.mp hmlo
    obtain ⟨hkr, hk_pos, hgk, hnbc, hmk, hnm_prev, hcand_lo⟩ := Finset.mem_filter.mp hk_lo
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hAj : (A j).1 = some (j, (A j).2.1) := by
      dsimp only [grMuted] at hnm_prev; push Not at hnm_prev; exact hnm_prev
    have hmut_step := gapRun_muted_pos_eq hr j hmk
    have hxL : grXLast X A (j + 1) = (A j).2.1 := by unfold grXLast; rw [hmut_step, hAj]
    have hstep_j := (abs_le.mp (gapRun_cand_step_of_some hu0 hr hAj)).1
    have hLdef_k : R_tube - 1 - u ≤ max 0 (X (j + 1) - grXLast X A (j + 1)) := by
      rw [hxL]; exact le_trans (by linarith) (le_max_right _ _)
    have hX_step : 1 - δ_X ≤ X (j + 2) - X (j + 1) := by
      have hnj : ¬ Jump (j + 1) := by
        intro hj_bad
        have hmem : j + 1 ∈ Finset.Ico (((j + 1) / B_s) * B_s) ((((j + 1) / B_s) + 1) * B_s) := by
          rw [Finset.mem_Ico]; refine ⟨Nat.div_mul_le_self _ _, ?_⟩
          have h1 := Nat.div_add_mod (j + 1) B_s; have h2 := Nat.mod_lt (j + 1) hBs
          rw [Nat.mul_comm] at h1; rw [Nat.add_mul, one_mul]; omega
        exact hgk.2.1 ⟨j + 1, hmem, hj_bad⟩
      dsimp only [Jump] at hnj; push Not at hnj; linarith [(abs_le.mp hnj).1]
    have htgt2_lo : X (j + 2) - E_est ≤ tgt (j + 2) := by
      by_cases hsame : (j + 2) / B_s = (j + 1) / B_s
      · exact hEst_lo_of_not_Bclamp (Finset.mem_range.mp hkr) rfl hsame hgk hnbc hmk
      · have hdiv_eq : (j + 2) / B_s * B_s = j + 2 := by
          have hle := Nat.div_mul_le_self (j + 2) B_s
          have h1 := Nat.div_add_mod (j + 1) B_s; have h2 := Nat.mod_lt (j + 1) hBs
          have hle1 := Nat.div_le_div_right (c := B_s) (show j + 1 ≤ j + 2 by omega)
          have hgt : (j + 1) / B_s + 1 ≤ (j + 2) / B_s := by omega
          have hm1 : ((j + 1) / B_s + 1) * B_s ≤ (j + 2) / B_s * B_s := Nat.mul_le_mul_right B_s hgt
          rw [Nat.add_mul, one_mul] at hm1; rw [Nat.mul_comm] at h1; omega
        have hnoJ2 : ∀ t ∈ Finset.Ico (((j + 2) / B_s) * B_s) ((((j + 2) / B_s) + 1) * B_s),
            |X (t + 1) - X t - 1| ≤ δ_X := fun t ht => by
          by_contra hlt; push Not at hlt; exact hgk1.2.1 ⟨t, ht, hlt⟩
        exact hEst_unclamp (j + 2) hgk1.1.1 hnoJ2
          (Or.inr (by rw [hdiv_eq]; simpa [grMuted] using hmk))
    have htgt2_hi : tgt (j + 2) ≤ max ((A j).2.1 + 1 + u) (X (j + 2) + E_est) :=
      hEst_upper (j + 2) hgk1.1.1 j (A j).2.1 (by simpa [hmut_step] using hAj)
    have htgt2_hi' : tgt (j + 2) ≤ X (j + 2) + E_est := by
      rw [max_eq_right (by linarith)] at htgt2_hi; exact htgt2_hi
    have hm0_abs : |max 0 (tgt (j + 2)) - X (j + 2)| ≤ E_est := by
      have hXnn2 := hX_nn (j + 2) hgk1.1.1
      rcases le_total 0 (tgt (j + 2)) with h0 | h0
      · rw [max_eq_right h0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [max_eq_left h0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcand2 : (gapCand h g u (tgt (j + 2)) (j + 2) (A (j + 1))).1 = max 0 (tgt (j + 2)) := by
      unfold gapCand; rw [hmut_step, hAj]; dsimp only
      rw [ite_eq_right (by omega : j + 2 ≠ j + 1)]
      have hlt_x : (A j).2.1 + 1 + u ≤ max 0 (tgt (j + 2)) := by
        have := (abs_le.mp hm0_abs).1; linarith
      exact max_eq_right hlt_x
    have hgd2 : G (j + 2) (gapCand h g u (tgt (j + 2)) (j + 2) (A (j + 1))).1 = true := by
      rw [hcand2]; exact hTube (j + 2) hgk1.1.2 _ (hm0_abs.trans (by linarith))
    have hA2 : (A (j + 2)).1 = some (j + 2, max 0 (tgt (j + 2))) := by
      have hst := hr.succ (j + 1); unfold gapStep at hst; rw [ite_eq_left hgd2] at hst
      rw [hst, hcand2]
    have hLdef_k1 : max 0 (X (j + 2) - grXLast X A (j + 2)) ≤ E_est := by
      dsimp only [grXLast]; rw [hA2]
      exact max_le hE0 (by linarith [(abs_le.mp hm0_abs).1])
    linarith
  set Lsup := L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + (1 + δ_X) * ((Nmut + 1 : ℕ) : ℝ)
    + E_est + M_bad * (NbadEstRes : ℝ)
  have hL_Mlo' : (R_tube - E_est - 1 - u) * (Mlo'.card : ℝ) ≤ Lsup := by
    have h := gapRun_clamped_Mlo_bound_le hu0 hE0 hδ0 hM0 hr EstBlk Mlo' K
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hMlo'_drop hEst_none hBadPos
    dsimp only at h
    rw [hNmut_eq, hNber_eq] at h
    exact h
  -- 6. Bound `B_clamp.card` via `gapRun_clamped_Bclamp_card_le`.
  have hBc := gapRun_clamped_Bclamp_card_le hBs hu0 hE0 hδ0 hM0 hcap_pos hr EstBlk
    hEst_none hEst_unclamp hEst_mid' hBadPos K
  -- 7. Combine `hpart`, `hMlo_split`, `hD`, `hL_Mlo'`, and `hBc` algebraically!
  have hL_pos : 0 < R_tube - E_est - 1 - u := by linarith
  have h1mδ : 0 < 1 - δ_X := by linarith
  have h1mαβ : 0 < 1 - (α + β) := by linarith
  have hMhi_le : (Mhi.card : ℝ)
      ≤ (D0 + (u + δ_X) * (K : ℝ) + sumJumpDown + M_bad * (NbadEstRes : ℝ)) / (1 - δ_X) := by
    dsimp only at hD; rw [hNber_eq] at hD
    have hD0_eq : max 0 (grXLast X A 0 + (1 + u) - (X 0 + R_tube)) = D0 := rfl
    rw [hD0_eq] at hD
    rw [le_div_iff₀ h1mδ]; linarith
  have hMlo'_le : (Mlo'.card : ℝ) ≤ α * (Lsup / (1 + δ_X)) := by
    have h1pδ : 0 < 1 + δ_X := by linarith
    have hLsup_nn : 0 ≤ Lsup := by
      have h0 : 0 ≤ L0 := le_max_left _ _
      have h1 : 0 ≤ sumJumpUp := Finset.sum_nonneg fun _ _ => le_max_left _ _
      have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (Nmut + 1 : ℕ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ NbadEstRes := Nat.cast_nonneg _
      nlinarith only [h0, h1, h2, h3, h4, hu0, hδ0, hE0, hM0]
    have hdiv : (Mlo'.card : ℝ) ≤ Lsup / (R_tube - E_est - 1 - u) := by
      rw [le_div_iff₀ hL_pos]; linarith
    have hfrac : 1 / (R_tube - E_est - 1 - u) ≤ α / (1 + δ_X) := by
      rw [div_le_div_iff₀ hL_pos h1pδ]; linarith
    calc (Mlo'.card : ℝ) ≤ Lsup * (1 / (R_tube - E_est - 1 - u)) := by rwa [mul_one_div]
      _ ≤ Lsup * (α / (1 + δ_X)) := mul_le_mul_of_nonneg_left hfrac hLsup_nn
      _ = α * (Lsup / (1 + δ_X)) := by ring
  have hBc_le : (B_s : ℝ) * (B_clamp.card : ℝ)
      ≤ (B_s : ℝ) * (1 + (NbadEstRes : ℝ) + 2 * (Njump : ℝ)) + β * (Lsup / (1 + δ_X)) := by
    have h1pδ : 0 < 1 + δ_X := by linarith
    have hcapE_pos : 0 < capEff - E_est := by dsimp only [capEff]; linarith
    have hLsup_nn : 0 ≤ Lsup := by
      have h0 : 0 ≤ L0 := le_max_left _ _
      have h1 : 0 ≤ sumJumpUp := Finset.sum_nonneg fun _ _ => le_max_left _ _
      have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (Nmut + 1 : ℕ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ NbadEstRes := Nat.cast_nonneg _
      nlinarith only [h0, h1, h2, h3, h4, hu0, hδ0, hE0, hM0]
    have hdiv : (B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ)
        ≤ Lsup / (capEff - E_est) := by
      have hBc' : (capEff - E_est)
          * ((B_clamp.card : ℝ) - 1 - (NbadEstRes : ℝ) - 2 * (Njump : ℝ)) ≤ Lsup := by
        dsimp only at hBc
        have hbc_e : B_clamp.card = ({b ∈ Finset.range (K / B_s + 1) |
            EstBlk b ∧ (¬ ∃ j ∈ Finset.Ico (b * B_s) ((b + 1) * B_s), δ_X < |X (j + 1) - X j - 1|)
              ∧ 0 < b ∧ ¬ grMuted A (b * B_s - 1)
              ∧ (∃ k ∈ Finset.Ico (b * B_s) (min K ((b + 1) * B_s)), grMuted A k)
              ∧ cap - E_est - ↑B_s * (1 + u + δ_X)
                < X (b * B_s - 1) - (A (b * B_s - 1)).2.1}).card := by
          dsimp only [B_clamp]; congr 1; ext b; simp [JumpBlk, Jump, capEff]
        have hj_e : Njump = ({k ∈ Finset.range (K + B_s) | δ_X < |X (k + 1) - X k - 1|}).card := rfl
        rw [hbc_e, ← hNber_eq, hj_e]
        dsimp only [Lsup, L0, x0, sumJumpUp, capEff]
        rw [← hNmut_eq, ← hNber_eq]
        unfold grXLast at hBc
        convert hBc
        cases (A 0).1 <;> rfl
      rw [le_div_iff₀ hcapE_pos]
      linarith only [hBc']
    have hBs_nn : (0 : ℝ) ≤ (B_s : ℝ) := Nat.cast_nonneg B_s
    have hmul := mul_le_mul_of_nonneg_left hdiv hBs_nn
    have hfrac : (B_s : ℝ) / (capEff - E_est) ≤ β / (1 + δ_X) := by
      rw [div_le_div_iff₀ hcapE_pos h1pδ]; dsimp only [capEff]; linarith
    have h2 : (B_s : ℝ) * (Lsup / (capEff - E_est)) ≤ β * (Lsup / (1 + δ_X)) := by
      calc (B_s : ℝ) * (Lsup / (capEff - E_est))
          = Lsup * ((B_s : ℝ) / (capEff - E_est)) := by ring
        _ ≤ Lsup * (β / (1 + δ_X)) := mul_le_mul_of_nonneg_left hfrac hLsup_nn
        _ = β * (Lsup / (1 + δ_X)) := by ring
    linarith
  have hLsup_div : Lsup / (1 + δ_X)
      ≤ (L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + E_est + M_bad * (NbadEstRes : ℝ))
        + (Nmut : ℝ) + 1 := by
    have h1pδ : 0 < 1 + δ_X := by linarith
    have hLbase_nn : 0 ≤ L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + E_est
        + M_bad * (NbadEstRes : ℝ) := by
      have h0 : 0 ≤ L0 := le_max_left _ _
      have h1 : 0 ≤ sumJumpUp := Finset.sum_nonneg fun _ _ => le_max_left _ _
      have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ NbadEstRes := Nat.cast_nonneg _
      nlinarith only [h0, h1, h2, h4, hu0, hδ0, hE0, hM0]
    rw [div_le_iff₀ h1pδ]
    dsimp only [Lsup]
    have hcast : ((Nmut + 1 : ℕ) : ℝ) = (Nmut : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith only [hLbase_nn, hδ0]
  have hpart_r : (Nmut : ℝ)
      ≤ (((B_s : ℝ) + 1) * ((NbadBlk : ℝ) + 2 * (Njump : ℝ)))
        + (B_s : ℝ) * (B_clamp.card : ℝ) + (Mlo'.card : ℝ) + (Mhi.card : ℝ) + 2 := by
    have hnat : Nmut ≤ (B_s + 1) * (NbadBlk + 2 * Njump)
        + B_s * B_clamp.card + Mlo'.card + Mhi.card + 2 := by
      have h1 : ((Finset.range K).filter fun k => ¬ Good' k).card
          ≤ B_s * (NbadBlk + 2 * Njump) := by
        have ha : ((Finset.range K).filter fun k => ¬ Good' k).card
            ≤ B_s * ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card := by
          convert hNbad_le using 1
          · congr 1; ext k; simp [Good']
          · congr 2; ext b; simp
        exact ha.trans (Nat.mul_le_mul_left B_s hNbadBlk'_le)
      have h2 : ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card
          ≤ NbadBlk + 2 * Njump := by
        have ha : ((Finset.range K).filter fun j => ¬ Good' j ∧ (j = 0 ∨ Good' (j - 1))).card
            ≤ ((Finset.range (K / B_s + 1)).filter fun b => ¬ GoodBlk' b).card := by
          convert hNbadEnt_le using 1
          · congr 1; ext j; simp [Good']
          · congr 1; ext b; simp
        exact ha.trans hNbadBlk'_le
      have h3 : B_s * (NbadBlk + 2 * Njump) + (NbadBlk + 2 * Njump)
          = (B_s + 1) * (NbadBlk + 2 * Njump) := by ring
      omega
    have hcast_r : (Nmut : ℝ)
        ≤ (((B_s + 1) * (NbadBlk + 2 * Njump) + B_s * B_clamp.card
            + Mlo'.card + Mhi.card + 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast_r; linarith only [hcast_r]
  have hMlo'_le2 := hMlo'_le.trans (mul_le_mul_of_nonneg_left hLsup_div hα0.le)
  have hBc_le2 : (B_s : ℝ) * (B_clamp.card : ℝ)
      ≤ (B_s : ℝ) * (1 + (NbadEstRes : ℝ) + 2 * (Njump : ℝ))
        + β * ((L0 + (u + δ_X) * (K : ℝ) + sumJumpUp + E_est + M_bad * (NbadEstRes : ℝ))
          + (Nmut : ℝ) + 1) :=
    hBc_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLsup_div hβ0.le))
  have hfin := clamped_mute_combine h1mαβ (by linarith) hpart_r hMhi_le hMlo'_le2 hBc_le2
  have hc1 : (((B_s + 1 : ℕ) : ℝ)) = (B_s : ℝ) + 1 := by push_cast; ring
  have hc2 : (((4 * B_s + 2 : ℕ) : ℝ)) = 4 * (B_s : ℝ) + 2 := by push_cast; ring
  rw [hc1, hc2]; exact hfin

end ClampedBlockMuteBound

end Unisono.Solutions.Adaptive.Unified
