/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.LoadPrefactorTails
public import Unisono.Solutions.Regimes
public import Unisono.Solutions.Adaptive.RegimeFloors
public import Unisono.Solutions.Optimal.FastArqBounds
public import Unisono.Solutions.Optimal.PolynomialBufferOpt

/-!
# Sharpened Load-Prefactor Evaluation & 12-Row Regime Certificates

This module combines the load-prefactor delay tails and sharp busy-period machinery of
`LoadPrefactorTails` with four further sharpenings to prove tight `norm_num`-certified upper
bounds on `coupledObj` across all 12 `(regime, weights)` rows of `Regimes` on the 3-segment
piecewise latency grid (`gridSteps = 120`, `maxLat = 5`):

1. **Abel Summation-by-Parts Convolution & 4-Regime Product-MGF Jitter:**
   - `abelConvAt` and `measure_add_gt_le_abel` / `measure_add_scaled_backlogM_gt_le_abel`
     replace the un-telescoped staircase sum with exact Abel summation-by-parts over disjoint
     slices, converging monotonically as the grid refines while using only antitone upper bounds.
   - `measure_inter_abelRel_le` applies the same Abel identity to atom-at-0 release-backlog
     conditioning for arbitrary measurable events.
   - `fourJitterMgfBound` and `measure_fourJitterSum_gt_le` bound the sum of all four jitters
     (`txJitter`, `jScale * ownJitter`, `pktJitter`, `rxJitter`) by a single conditional-MGF
     Chernoff product in each of the four `(mediumStorm, channelStorm)` regimes.
2. **Closed-Form Cramér Busy-Period Survival (`epBusyCramer`):**
   - `measure_two_backlogM_pos_le_posBusy` and `measure_three_backlogM_pos_le_posBusy` retain
     `0 < backlogM (X ω) t₀` inside the busy-period survival event and allow an independent
     total span `s₁₂` (avoiding double-subtraction of release backlogs).
   - `measure_pos_backlog_add_inc_gt_le` bounds `P(0 < V t ∧ s < V t + (X (t + s) - X t))` in
     closed form via `measure_backlogM_gt_le_of_load` and `pauseLaw_lintegral_exp_le`, lifting to
     `epTwiceCramer`, `epThreeCramer`, `lossTwiceCramer`, and `lossThreeCramer`.
3. **Exact `K = 1, 2, 3` `(4 + 2, 4)` MDS-FEC + ARQ Joint Loss+Delay Bounds:**
   - `fecArq_block_miss_le_three` expands all 8 subsets of `{0, 1, 2}` directly, eliminating the
     unmultiplied `P(T₀ ∩ T₂)` term.
   - `measure_loss_inter_obs_le` and `measure_two_loss_inter_obs_le` split `EpisodeLoss` into
     `outage ∪ (storm ∩ burst)` using `(outage, stormLoss) ⊥ obsParts`.
   - `streaming_fecArq_joint_miss_le_K1`, `_K2`, and `_K3` specialize to `EvalLinkSchedule`.
4. **3-Segment Piecewise Grid (`maxLat = 5`) & 12-Row Certified Bounds:**
   - `piecewiseGrid5` implements the 3-segment piecewise monotone grid on `[0, 5]`.
   - Per-speaker miss certificates and 12 `coupledObj` certificates for all 6 regimes under both
     `lowLatencyWeights` and `lipSyncWeights`, with explicit comparisons to `RegimeFloors`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes Unisono.Solutions.Optimal.V2
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

/-! ## Section 1A — Abel Summation-by-Parts Convolution & Release Staircases -/

section AbelStaircase

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For `t ⊆ s` with `NullMeasurableSet t P` and `P t ≠ ⊤`, `(P (s \ t)).toReal = (P s).toReal - (P t).toReal`. -/
private theorem toReal_measure_diff_eq [IsProbabilityMeasure P] {s t : Set Ω} (hst : t ⊆ s)
    (ht : NullMeasurableSet t P) : (P (s \ t)).toReal = (P s).toReal - (P t).toReal := by
  have hun : s \ t ∪ t = s := Set.sdiff_union_of_subset hst
  have hadd : P (s \ t) + P t = P s := by
    rw [← measure_union₀ (μ := P) ht Set.disjoint_sdiff_left.aedisjoint, hun]
  have h1 := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h1
  linarith

/-- Abel summation-by-parts algebraic identity for a telescoping sum against any sequence `f`. -/
private theorem abel_telescope_eq {M : ℕ} (Gtot : ℝ) (G f : Fin (M + 1) → ℝ) (fTop : ℝ) :
    (Gtot - G 0) * f 0
      + (∑ k : Fin M, (G k.castSucc - G k.succ) * f k.succ)
      + G (Fin.last M) * fTop
      = Gtot * f 0
        + (∑ k : Fin M, G k.castSucc * (f k.succ - f k.castSucc))
        + G (Fin.last M) * (fTop - f (Fin.last M)) := by
  induction M generalizing fTop with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.last_zero]
    ring
  | succ m ih =>
    let G' : Fin (m + 1) → ℝ := fun k => G k.castSucc
    let f' : Fin (m + 1) → ℝ := fun k => f k.castSucc
    have hstep := ih G' f' (f (Fin.last (m + 1)))
    have hlast : G' (Fin.last m) = G (Fin.last m).castSucc := rfl
    have hflast : f' (Fin.last m) = f (Fin.last m).castSucc := rfl
    have h0G : G' 0 = G 0 := rfl
    have h0f : f' 0 = f 0 := rfl
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [h0G, h0f, hlast, hflast] at hstep
    have hcast : ∀ k : Fin m, (G' k.castSucc - G' k.succ) * f' k.succ
        = (G k.castSucc.castSucc - G k.succ.castSucc) * f k.succ.castSucc := fun _ => rfl
    have hcast2 : ∀ k : Fin m, G' k.castSucc * (f' k.succ - f' k.castSucc)
        = G k.castSucc.castSucc * (f k.succ.castSucc - f k.castSucc.castSucc) := fun _ => rfl
    simp_rw [hcast, hcast2] at hstep
    have hlm : Fin.last m.succ = Fin.last (m + 1) := rfl
    rw [hlm]
    linarith

/-- Uniform-grid Abel convolution step `abelConvAt u v n` bounding `P(n * h < U + V)` from
antitone upper bounds `u` on `P(k * h < U)` and `v` on `P(k * h < V)` (`0 ≤ v k ≤ 1`). -/
def abelConvAt {M : ℕ} (u v : Fin (M + 1) → ℝ) (n : Fin (M + 1)) : ℝ :=
  if hn : n.val = 0 then min 1 (v 0 + u 0 * (1 - v 0))
  else
    min 1 (v n
      + (∑ k : Fin n.val,
          u ⟨k.val, by omega⟩ * (v ⟨n.val - 1 - k.val, by omega⟩ - v ⟨n.val - k.val, by omega⟩))
      + u n * (1 - v 0))

theorem abelConvAt_nonneg {M : ℕ} {u v : Fin (M + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (hvA : Antitone v)
    (n : Fin (M + 1)) : 0 ≤ abelConvAt u v n := by
  unfold abelConvAt
  split_ifs with hn
  · exact le_min zero_le_one (add_nonneg (hv0 0) (mul_nonneg (hu 0) (sub_nonneg.2 (hv1 0))))
  · refine le_min zero_le_one (add_nonneg (add_nonneg (hv0 n) (Finset.sum_nonneg fun k _ => ?_))
      (mul_nonneg (hu n) (sub_nonneg.2 (hv1 0))))
    exact mul_nonneg (hu _) (sub_nonneg.2 (hvA (show (⟨n.val - 1 - k.val, by omega⟩ : Fin (M + 1))
      ≤ ⟨n.val - k.val, by omega⟩ from Fin.mk_le_mk.mpr (by omega))))

theorem abelConvAt_le_one {M : ℕ} (u v : Fin (M + 1) → ℝ) (n : Fin (M + 1)) :
    abelConvAt u v n ≤ 1 := by
  unfold abelConvAt; split_ifs <;> exact min_le_left _ _

/-- **Uniform-grid Abel summation-by-parts convolution bound** (`measure_add_gt_le_abel`):
for any `U, V : Ω → ℝ` with uniform grid `k ↦ k * h` (`0 ≤ h`) and antitone upper bounds
`u` on `P(k * h < U)` and `v` on `P(k * h < V)` (`0 ≤ v k ≤ 1`), if `{U ∈ A} ∩ {j * h < V}`
factors by `v j` on `Set.Iic 0` and each slice `Set.Ioc (k * h) ((k + 1) * h)`, then
`P(n * h < U + V) ≤ ofReal (abelConvAt u v n)` for every `n : Fin (M + 1)`. -/
theorem measure_add_gt_le_abel [IsProbabilityMeasure P] {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {U V : Ω → ℝ} (hUm : AEMeasurable U P) {u v : Fin (M + 1) → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (hvA : Antitone v)
    (hU : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < U ω} ≤ ENNReal.ofReal (u k))
    (hIic : ∀ n : Fin (M + 1),
      P ({ω | U ω ∈ Set.Iic (0 : ℝ)} ∩ {ω | (n.val : ℝ) * h < V ω})
        ≤ P {ω | U ω ∈ Set.Iic (0 : ℝ)} * ENNReal.ofReal (v n))
    (hIoc : ∀ (k j : Fin (M + 1)), k.val < M →
      P ({ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
          ∩ {ω | (j.val : ℝ) * h < V ω})
        ≤ P {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
          * ENNReal.ofReal (v j))
    (n : Fin (M + 1)) :
    P {ω | (n.val : ℝ) * h < U ω + V ω} ≤ ENNReal.ofReal (abelConvAt u v n) := by
  have hle_one : P {ω | (n.val : ℝ) * h < U ω + V ω} ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact prob_le_one
  have htoR_iff : ∀ r : ℝ, 0 ≤ r →
      (P {ω | (n.val : ℝ) * h < U ω + V ω}).toReal ≤ r →
      P {ω | (n.val : ℝ) * h < U ω + V ω} ≤ ENNReal.ofReal r := fun r hr hle => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hle
  let F : Fin (M + 1) → ℝ := fun k => (P {ω | (k.val : ℝ) * h < U ω}).toReal
  have hF_le : ∀ k : Fin (M + 1), F k ≤ u k := fun k =>
    ENNReal.toReal_le_of_le_ofReal (hu0 k) (hU k)
  have hIic_eq : (P {ω | U ω ∈ Set.Iic (0 : ℝ)}).toReal = 1 - F 0 := by
    have hcompl : {ω | U ω ∈ Set.Iic (0 : ℝ)} = {ω | (0 : ℝ) < U ω}ᶜ := by
      ext ω; simp [Set.mem_Iic, not_lt]
    have hm : NullMeasurableSet {ω | (0 : ℝ) < U ω} P :=
      hUm.nullMeasurableSet_preimage measurableSet_Ioi
    have hsum := measure_add_measure_compl₀ (μ := P) hm
    rw [measure_univ] at hsum
    have h1 : (P {ω | (0 : ℝ) < U ω}).toReal + (P {ω | (0 : ℝ) < U ω}ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), hsum, ENNReal.toReal_one]
    have hF0 : F 0 = (P {ω | (0 : ℝ) < U ω}).toReal := by simp [F]
    rw [hcompl]; linarith
  have hIoc_eq : ∀ (k : Fin (M + 1)) (hk : k.val < M),
      (P {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}).toReal
        = F k - F ⟨k.val + 1, by omega⟩ := fun k hk => by
    have hsub : {ω | (((k.val + 1 : ℕ) : ℝ) * h) < U ω} ⊆ {ω | (k.val : ℝ) * h < U ω} := by
      intro ω hω
      change (((k.val + 1 : ℕ) : ℝ) * h) < U ω at hω
      change (k.val : ℝ) * h < U ω
      push_cast at hω; nlinarith
    have hdiff : {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
        = {ω | (k.val : ℝ) * h < U ω} \ {ω | (((k.val + 1 : ℕ) : ℝ) * h) < U ω} := by
      ext ω; simp [Set.mem_Ioc, not_lt]
    have hm : NullMeasurableSet {ω | (((k.val + 1 : ℕ) : ℝ) * h) < U ω} P :=
      hUm.nullMeasurableSet_preimage measurableSet_Ioi
    rw [hdiff, toReal_measure_diff_eq hsub hm]
  unfold abelConvAt
  split_ifs with hn
  · rw [ENNReal.ofReal_min]
    refine le_min hle_one (htoR_iff _ (add_nonneg (hv0 0) (mul_nonneg (hu0 0)
      (sub_nonneg.2 (hv1 0)))) ?_)
    have hcov : {ω | (n.val : ℝ) * h < U ω + V ω}
        ⊆ ({ω | U ω ∈ Set.Iic (0 : ℝ)} ∩ {ω | ((0 : Fin (M + 1)).val : ℝ) * h < V ω})
          ∪ {ω | ((0 : Fin (M + 1)).val : ℝ) * h < U ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hn, Nat.cast_zero, zero_mul] at hω
      by_cases h0 : U ω ≤ 0
      · exact Or.inl ⟨h0, by simp only [Set.mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, zero_mul]; linarith⟩
      · exact Or.inr (by simp only [Set.mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, zero_mul]; linarith)
    have hle := (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add (hIic 0) le_rfl))
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (measure_ne_top P _)
      ENNReal.ofReal_ne_top, measure_ne_top P _⟩) hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top)
        (measure_ne_top P _),
      ENNReal.toReal_mul, hIic_eq, ENNReal.toReal_ofReal (hv0 0)] at hto
    have hF0 : (P {ω | ((0 : Fin (M + 1)).val : ℝ) * h < U ω}).toReal = F 0 := rfl
    rw [hF0] at hto
    have h1v : 0 ≤ 1 - v 0 := sub_nonneg.2 (hv1 0)
    nlinarith [hF_le 0]
  · have hn_lt : n.val < M + 1 := n.isLt
    rw [ENNReal.ofReal_min]
    refine le_min hle_one (htoR_iff _ ?_ ?_)
    · refine add_nonneg (add_nonneg (hv0 n) (Finset.sum_nonneg fun k _ => ?_))
        (mul_nonneg (hu0 n) (sub_nonneg.2 (hv1 0)))
      exact mul_nonneg (hu0 _) (sub_nonneg.2 (hvA (Fin.mk_le_mk.mpr (by omega))))
    · have hcov : {ω | (n.val : ℝ) * h < U ω + V ω}
          ⊆ ({ω | U ω ∈ Set.Iic (0 : ℝ)} ∩ {ω | (n.val : ℝ) * h < V ω})
            ∪ (⋃ k : Fin n.val,
                {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
                  ∩ {ω | ((n.val - 1 - k.val : ℕ) : ℝ) * h < V ω})
            ∪ {ω | (n.val : ℝ) * h < U ω} := by
        intro ω hω
        change (n.val : ℝ) * h < U ω + V ω at hω
        by_cases h0 : U ω ≤ 0
        · exact Or.inl (Or.inl ⟨h0, by change (n.val : ℝ) * h < V ω; linarith⟩)
        · push Not at h0
          by_cases htop : (n.val : ℝ) * h < U ω
          · exact Or.inr htop
          · push Not at htop
            have hhh : 0 < h := by
              by_contra hle0; push Not at hle0
              have heq0 : h = 0 := le_antisymm hle0 hh
              rw [heq0, mul_zero] at htop; linarith
            let S : Finset (Fin n.val) :=
              Finset.univ.filter fun k => U ω ≤ ((k.val + 1 : ℕ) : ℝ) * h
            have hSne : S.Nonempty := by
              refine ⟨⟨n.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have : (n.val - 1 + 1 : ℕ) = n.val := by omega
              rw [this]; exact htop
            let k0 : Fin n.val := S.min' hSne
            have hk0_le : U ω ≤ ((k0.val + 1 : ℕ) : ℝ) * h :=
              (Finset.mem_filter.mp (S.min'_mem hSne)).2
            have hk0_gt : (k0.val : ℝ) * h < U ω := by
              rcases Nat.eq_zero_or_pos k0.val with hk0 | hk0
              · rw [hk0, Nat.cast_zero, zero_mul]; exact h0
              · by_contra hle; push Not at hle
                let kp : Fin n.val := ⟨k0.val - 1, by omega⟩
                have hmem : kp ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have : (kp.val + 1 : ℕ) = k0.val := by dsimp [kp]; omega
                  rw [this]; exact hle⟩
                have hmin := S.min'_le kp hmem
                change k0.val ≤ k0.val - 1 at hmin; omega
            refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k0, ⟨hk0_gt, hk0_le⟩, ?_⟩))
            change ((n.val - 1 - k0.val : ℕ) : ℝ) * h < V ω
            have hadd : ((n.val - 1 - k0.val : ℕ) : ℝ) + ((k0.val + 1 : ℕ) : ℝ) = (n.val : ℝ) := by
              exact_mod_cast (show (n.val - 1 - k0.val) + (k0.val + 1) = n.val by omega)
            nlinarith
      have hsum_le : P (⋃ k : Fin n.val,
            {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
              ∩ {ω | ((n.val - 1 - k.val : ℕ) : ℝ) * h < V ω})
          ≤ ∑ k : Fin n.val,
              P {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
                * ENNReal.ofReal (v ⟨n.val - 1 - k.val, by omega⟩) :=
        (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun k _ => by
            have hk_lt : k.val < M := by have := k.isLt; omega
            exact hIoc ⟨k.val, by omega⟩ ⟨n.val - 1 - k.val, by omega⟩ hk_lt)
      have htot := (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (hIic n) hsum_le)) le_rfl))
      have hfin_sum : (∑ k : Fin n.val,
            P {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
              * ENNReal.ofReal (v ⟨n.val - 1 - k.val, by omega⟩)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (measure_ne_top P _)
          ENNReal.ofReal_ne_top
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top, hfin_sum⟩,
        measure_ne_top P _⟩) htot
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (measure_ne_top P _)
            ENNReal.ofReal_ne_top, hfin_sum⟩) (measure_ne_top P _),
        ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top) hfin_sum,
        ENNReal.toReal_mul, hIic_eq, ENNReal.toReal_ofReal (hv0 n),
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top P _)
          ENNReal.ofReal_ne_top)] at hto
      have hsumR : ∑ k : Fin n.val,
            (P {ω | U ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
              * ENNReal.ofReal (v ⟨n.val - 1 - k.val, by omega⟩)).toReal
          = ∑ k : Fin n.val,
              (F ⟨k.val, by omega⟩ - F ⟨k.val + 1, by omega⟩)
                * v ⟨n.val - 1 - k.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_lt : k.val < M := by have := k.isLt; omega
        rw [ENNReal.toReal_mul, hIoc_eq ⟨k.val, by omega⟩ hk_lt,
          ENNReal.toReal_ofReal (hv0 _)]
      rw [hsumR] at hto
      let Gn : Fin (n.val + 1) → ℝ := fun k => F ⟨k.val, by omega⟩
      let fn : Fin (n.val + 1) → ℝ := fun k => v ⟨n.val - k.val, by omega⟩
      have htel := abel_telescope_eq (M := n.val) 1 Gn fn 1
      have hGn0 : Gn 0 = F 0 := rfl
      have hGnL : Gn (Fin.last n.val) = F n := rfl
      have hfn0 : fn 0 = v n := rfl
      have hfnL : fn (Fin.last n.val) = v 0 := by
        dsimp [fn]; congr 1; exact Fin.ext (Nat.sub_self n.val)
      rw [hGn0, hGnL, hfn0, hfnL] at htel
      have hFn : (P {ω | (n.val : ℝ) * h < U ω}).toReal = F n := rfl
      rw [hFn] at hto
      have hlhs_eq : (1 - F 0) * v n
            + (∑ k : Fin n.val, (F ⟨k.val, by omega⟩ - F ⟨k.val + 1, by omega⟩)
                * v ⟨n.val - 1 - k.val, by omega⟩)
            + F n
          = (1 - F 0) * v n
            + (∑ k : Fin n.val, (Gn k.castSucc - Gn k.succ) * fn k.succ)
            + F n * 1 := by
        rw [mul_one]; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [Gn, fn]; congr 2; exact Fin.ext (by dsimp; omega)
      rw [hlhs_eq, htel, one_mul] at hto
      refine hto.trans (add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)) ?_)
      · dsimp [Gn, fn]
        have hidx : (⟨n.val - (k.val + 1), by omega⟩ : Fin (M + 1))
            = ⟨n.val - 1 - k.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        have hdiff_nn : 0 ≤ v ⟨n.val - 1 - k.val, by omega⟩ - v ⟨n.val - k.val, by omega⟩ :=
          sub_nonneg.2 (hvA (Fin.mk_le_mk.mpr (by omega)))
        exact mul_le_mul_of_nonneg_right (hF_le _) hdiff_nn
      · exact mul_le_mul_of_nonneg_right (hF_le n) (sub_nonneg.2 (hv1 0))

/-- **Abel convolution step for a causally independent scaled episode backlog**
`U + c * backlogM (X ω) (τ ω)` on a uniform grid `k ↦ k * h` (`0 ≤ h`, `0 ≤ c`). -/
theorem measure_add_scaled_backlogM_gt_le_abel [IsProbabilityMeasure P] {M : ℕ} {h c : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {U : Ω → ℝ} {τ : Ω → Time} (hU_aem : AEMeasurable U P) (hτ_aem : AEMeasurable τ P)
    (hind : IndepFun (fun ω => (U ω, τ ω)) X P)
    {u v : Fin (M + 1) → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1)
    (hvA : Antitone v)
    (hU : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < U ω} ≤ ENNReal.ofReal (u k))
    (hV : ∀ k : Fin (M + 1), scaledLonger c e E ((k.val : ℝ) * h) ≤ v k)
    (n : Fin (M + 1)) :
    P {ω | (n.val : ℝ) * h < U ω + c * backlogM (X ω) (τ ω)}
      ≤ ENNReal.ofReal (abelConvAt u v n) := by
  have hfac : ∀ {A : Set ℝ} (hA : MeasurableSet A) (j : Fin (M + 1)),
      P ({ω | U ω ∈ A} ∩ {ω | (j.val : ℝ) * h < c * backlogM (X ω) (τ ω)})
        ≤ P {ω | U ω ∈ A} * ENNReal.ofReal (v j) := fun {A} hA j => by
    have hj_nn : 0 ≤ (j.val : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hempty : {ω | U ω ∈ A} ∩ {ω | (j.val : ℝ) * h < 0 * backlogM (X ω) (τ ω)} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, zero_mul, Set.mem_empty_iff_false,
          iff_false, not_and, not_lt]; intro _; exact hj_nn
      rw [hempty, measure_empty]; exact zero_le
    · have heq : {ω | (j.val : ℝ) * h < c * backlogM (X ω) (τ ω)}
          = {ω | (j.val : ℝ) * h / c < backlogM (X ω) (τ ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [div_lt_iff₀' hc_pos]
      rw [heq, measure_inter_backlogM_gt_eq hX hXm hU_aem hτ_aem hind hA]
      refine mul_le_mul' le_rfl ?_
      have hsc : P {ω | (j.val : ℝ) * h / c < backlogM (X ω) 0}
          ≤ ENNReal.ofReal (scaledLonger c e E ((j.val : ℝ) * h)) := by
        unfold scaledLonger; rw [ite_eq_left hc_pos, ENNReal.ofReal_min]
        refine le_min ?_ (hv.measure_gt_le hE hX 0 (div_nonneg hj_nn hc_pos.le))
        exact (measure_mono fun ω hω => lt_of_le_of_lt (div_nonneg hj_nn hc_pos.le) hω).trans
          (hv.measure_pos_le hX 0)
      exact hsc.trans (ENNReal.ofReal_le_ofReal (hV j))
  exact measure_add_gt_le_abel hh hU_aem hu0 hv0 hv1 hvA hU
    (fun j => hfac measurableSet_Iic j) (fun k j _ => hfac measurableSet_Ioc j) n

/-- Atom-at-0 Abel release-backlog bound on `P(B ∩ E)` for a nondecreasing conditional bound
`f : Fin (M + 1) → ℝ` (`f 0 ≤ f 1 ≤ ... ≤ f M ≤ fTop`) and release-tail bounds `r`. -/
def abelRelBound {M : ℕ} (pE : ℝ) (r f : Fin (M + 1) → ℝ) (fTop : ℝ) : ℝ :=
  pE * f 0
    + (∑ k : Fin M, min pE (r k.castSucc) * (f k.succ - f k.castSucc))
    + min pE (r (Fin.last M)) * (fTop - f (Fin.last M))

theorem abelRelBound_nonneg {M : ℕ} {pE : ℝ} {r f : Fin (M + 1) → ℝ} {fTop : ℝ}
    (hpE : 0 ≤ pE) (hr0 : ∀ k, 0 ≤ r k) (hf0 : 0 ≤ f 0) (hfM : Monotone f)
    (hfTop : f (Fin.last M) ≤ fTop) : 0 ≤ abelRelBound pE r f fTop := by
  unfold abelRelBound
  refine add_nonneg (add_nonneg (mul_nonneg hpE hf0) (Finset.sum_nonneg fun k _ => ?_)) ?_
  · exact mul_nonneg (le_min hpE (hr0 _)) (sub_nonneg.2 (hfM (Fin.castSucc_le_succ k)))
  · exact mul_nonneg (le_min hpE (hr0 _)) (sub_nonneg.2 hfTop)

/-- **Master atom-at-0 Abel release-staircase bound** (`measure_inter_abelRel_le`):
partitions `E` by `R ≤ 0`, `k * h < R ≤ (k + 1) * h` (`k : Fin M`), and `M * h < R`, combining
conditional bounds `P(B ∩ E ∩ slice) ≤ P(E ∩ slice) * ofReal (f ...)` via Abel summation. -/
theorem measure_inter_abelRel_le [IsProbabilityMeasure P] {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {B E : Set Ω} {R : Ω → ℝ} (hRm : AEMeasurable R P) (hEm : NullMeasurableSet E P)
    {pE : ℝ} {r f : Fin (M + 1) → ℝ} {fTop : ℝ}
    (hpE : 0 ≤ pE) (hr0 : ∀ k, 0 ≤ r k) (hf0 : 0 ≤ f 0) (hfM : Monotone f)
    (hfTop : f (Fin.last M) ≤ fTop)
    (hPE : P E ≤ ENNReal.ofReal pE)
    (hR : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < R ω} ≤ ENNReal.ofReal (r k))
    (hInit : P (B ∩ (E ∩ {ω | R ω ∈ Set.Iic (0 : ℝ)}))
      ≤ P (E ∩ {ω | R ω ∈ Set.Iic (0 : ℝ)}) * ENNReal.ofReal (f 0))
    (hSlice : ∀ k : Fin M,
      P (B ∩ (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}))
        ≤ P (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)})
          * ENNReal.ofReal (f k.succ))
    (hTail : P (B ∩ (E ∩ {ω | (M : ℝ) * h < R ω}))
      ≤ P (E ∩ {ω | (M : ℝ) * h < R ω}) * ENNReal.ofReal fTop) :
    P (B ∩ E) ≤ ENNReal.ofReal (abelRelBound pE r f fTop) := by
  have hcov : B ∩ E
      ⊆ (B ∩ (E ∩ {ω | R ω ∈ Set.Iic (0 : ℝ)}))
        ∪ (⋃ k : Fin M,
            B ∩ (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}))
        ∪ (B ∩ (E ∩ {ω | (M : ℝ) * h < R ω})) := by
    rintro ω ⟨hB, hE⟩
    by_cases h0 : R ω ≤ 0
    · exact Or.inl (Or.inl ⟨hB, hE, h0⟩)
    · push Not at h0
      by_cases htop : (M : ℝ) * h < R ω
      · exact Or.inr ⟨hB, hE, htop⟩
      · push Not at htop
        have hMpos : 0 < M := by
          by_contra hle; push Not at hle
          rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero, zero_mul] at htop; linarith
        have hhh : 0 < h := by
          by_contra hle; push Not at hle
          rw [le_antisymm hle hh, mul_zero] at htop; linarith
        let S : Finset (Fin M) :=
          Finset.univ.filter fun k => R ω ≤ ((k.val + 1 : ℕ) : ℝ) * h
        have hSne : S.Nonempty := by
          refine ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have : (M - 1 + 1 : ℕ) = M := by omega
          rw [this]; exact htop
        let k0 : Fin M := S.min' hSne
        have hk0_le : R ω ≤ ((k0.val + 1 : ℕ) : ℝ) * h :=
          (Finset.mem_filter.mp (S.min'_mem hSne)).2
        have hk0_gt : (k0.val : ℝ) * h < R ω := by
          rcases Nat.eq_zero_or_pos k0.val with hk0 | hk0
          · rw [hk0, Nat.cast_zero, zero_mul]; exact h0
          · by_contra hle; push Not at hle
            let kp : Fin M := ⟨k0.val - 1, by omega⟩
            have hmem : kp ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : (kp.val + 1 : ℕ) = k0.val := by dsimp [kp]; omega
              rw [this]; exact hle⟩
            have hmin := S.min'_le kp hmem
            change k0.val ≤ k0.val - 1 at hmin; omega
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k0, hB, hE, hk0_gt, hk0_le⟩))
  have hsum_le : P (⋃ k : Fin M,
        B ∩ (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}))
      ≤ ∑ k : Fin M,
          P (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)})
            * ENNReal.ofReal (f k.succ) :=
    (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => hSlice k)
  have htot := (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hInit hsum_le)) hTail))
  have hfin_sum : (∑ k : Fin M,
        P (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)})
          * ENNReal.ofReal (f k.succ)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top, hfin_sum⟩,
    ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top⟩) htot
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (measure_ne_top P _)
        ENNReal.ofReal_ne_top, hfin_sum⟩)
        (ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top) hfin_sum,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hf0,
    ENNReal.toReal_ofReal (hf0.trans ((hfM (Fin.zero_le _)).trans hfTop)),
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top P _)
      ENNReal.ofReal_ne_top)] at hto
  let Gtot : ℝ := (P E).toReal
  let G : Fin (M + 1) → ℝ := fun k => (P (E ∩ {ω | (k.val : ℝ) * h < R ω})).toReal
  have hGtot_le : Gtot ≤ pE := ENNReal.toReal_le_of_le_ofReal hpE hPE
  have hG_le : ∀ k : Fin (M + 1), G k ≤ min pE (r k) := fun k =>
    le_min ((ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_left)).trans
      hGtot_le)
      ((ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_right)).trans
        (ENNReal.toReal_le_of_le_ofReal (hr0 k) (hR k)))
  have hInit_eq : (P (E ∩ {ω | R ω ∈ Set.Iic (0 : ℝ)})).toReal = Gtot - G 0 := by
    have hdiff : E ∩ {ω | R ω ∈ Set.Iic (0 : ℝ)} = E \ (E ∩ {ω | (0 : ℝ) < R ω}) := by
      ext ω; simp [Set.mem_Iic, not_lt]
    have hm : NullMeasurableSet (E ∩ {ω | (0 : ℝ) < R ω}) P :=
      hEm.inter (hRm.nullMeasurableSet_preimage measurableSet_Ioi)
    rw [hdiff, toReal_measure_diff_eq Set.inter_subset_left hm]
    simp [Gtot, G]
  have hSlice_eq : ∀ k : Fin M,
      (P (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)})).toReal
        = G k.castSucc - G k.succ := fun k => by
    have hsub : E ∩ {ω | (((k.val + 1 : ℕ) : ℝ) * h) < R ω}
        ⊆ E ∩ {ω | (k.val : ℝ) * h < R ω} := fun ω ⟨hE, hR⟩ => by
      change (((k.val + 1 : ℕ) : ℝ) * h) < R ω at hR
      push_cast at hR; exact ⟨hE, by change (k.val : ℝ) * h < R ω; nlinarith⟩
    have hdiff : E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)}
        = (E ∩ {ω | (k.val : ℝ) * h < R ω}) \ (E ∩ {ω | (((k.val + 1 : ℕ) : ℝ) * h) < R ω}) := by
      ext ω; simp [Set.mem_Ioc, not_lt]; tauto
    have hm : NullMeasurableSet (E ∩ {ω | (((k.val + 1 : ℕ) : ℝ) * h) < R ω}) P :=
      hEm.inter (hRm.nullMeasurableSet_preimage measurableSet_Ioi)
    rw [hdiff, toReal_measure_diff_eq hsub hm]
    rfl
  have hsumR : ∑ k : Fin M,
        (P (E ∩ {ω | R ω ∈ Set.Ioc ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h)})
          * ENNReal.ofReal (f k.succ)).toReal
      = ∑ k : Fin M, (G k.castSucc - G k.succ) * f k.succ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.toReal_mul, hSlice_eq k, ENNReal.toReal_ofReal (hf0.trans (hfM (Fin.zero_le _)))]
  have hGL : (P (E ∩ {ω | (M : ℝ) * h < R ω})).toReal = G (Fin.last M) := rfl
  rw [hInit_eq, hsumR, hGL, abel_telescope_eq] at hto
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal (hto.trans ?_)
  unfold abelRelBound
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hGtot_le hf0)
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hG_le k.castSucc)
      (sub_nonneg.2 (hfM (Fin.castSucc_le_succ k)))))
    (mul_le_mul_of_nonneg_right (hG_le (Fin.last M)) (sub_nonneg.2 hfTop))

end AbelStaircase

/-! ## Section 1B — 4-Regime Product-MGF Jitter & Abel Observed-Delay Bound -/

section ProductMgfAndAbelDelay

variable {Ω H : Type} [MeasurableSpace Ω] {R : ℕ}

/-- **Conditional exponential MGF step for a `redrawn` jitter process**:
when `level` has i.i.d. `ℤ`-indexed law `μ` (`SubExpLaw μ θ M`) and is independent of
`(g, count, τ)` (with right-continuous `count`), multiplying `g` by `exp (θ * redrawn count level τ)`
scales the Lebesgue integral by at most `M`. -/
private theorem lintegral_mul_exp_redrawn_le {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {θ M : ℝ} (hμ : SubExpLaw μ θ M)
    {g : Ω → ℝ≥0∞} (hg : AEMeasurable g P)
    {count : Ω → Time → ℝ} {level : Ω → ℤ → ℝ} {τ : Ω → Time}
    (hcount : AEMeasurable count P) (hτ : AEMeasurable τ P)
    (hright : ∀ ω t, ContinuousWithinAt (count ω) (Set.Ici t) t)
    (hlevel : HasLaw level (Measure.infinitePi fun _ : ℤ => μ) P)
    (hind : IndepFun (fun ω => (g ω, count ω, τ ω)) level P) :
    ∫⁻ ω, g ω * ENNReal.ofReal (Real.exp (θ * redrawn (count ω) (level ω) (τ ω))) ∂P
      ≤ (∫⁻ ω, g ω ∂P) * ENNReal.ofReal M := by
  let φ : (Time → ℝ) × Time → ℤ := fun q => ⌊valueAfter q.1 q.2⌋
  have hφ_m : Measurable φ :=
    Int.measurable_floor.comp (measurable_valueAfter_comp measurable_fst measurable_snd)
  let N0 : Ω → ℤ := fun ω => φ (count ω, τ ω)
  have hN0_eq : ∀ ω, redrawn (count ω) (level ω) (τ ω) = level ω (N0 ω) := fun ω => by
    unfold redrawn; dsimp only [N0, φ]; rw [valueAfter_eq (hright ω (τ ω))]
  have hN0_aem : AEMeasurable N0 P := hφ_m.comp_aemeasurable (hcount.prodMk hτ)
  have hdisj : Pairwise fun m n : ℤ => Disjoint (N0 ⁻¹' {m}) (N0 ⁻¹' {n}) := fun m n hmn =>
    Set.disjoint_left.mpr fun ω hm hn =>
      hmn ((Set.mem_singleton_iff.mp hm).symm.trans (Set.mem_singleton_iff.mp hn))
  have hNm : ∀ n : ℤ, NullMeasurableSet (N0 ⁻¹' {n}) P := fun n =>
    hN0_aem.nullMeasurableSet_preimage (measurableSet_singleton n)
  have huniv : (⋃ n : ℤ, N0 ⁻¹' {n}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]; exact ⟨N0 ω, rfl⟩
  have hsplit : ∀ f : Ω → ℝ≥0∞,
      ∫⁻ ω, f ω ∂P = ∑' n : ℤ, ∫⁻ ω in N0 ⁻¹' {n}, f ω ∂P := fun f => by
    rw [← lintegral_iUnion₀ hNm (fun m n hmn => (hdisj hmn).aedisjoint), huniv,
      Measure.restrict_univ]
  rw [hsplit, hsplit g, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  have hcongr : ∫⁻ ω in N0 ⁻¹' {n},
        g ω * ENNReal.ofReal (Real.exp (θ * redrawn (count ω) (level ω) (τ ω))) ∂P
      = ∫⁻ ω, Set.indicator (N0 ⁻¹' {n}) g ω
          * ENNReal.ofReal (Real.exp (θ * level ω n)) ∂P := by
    rw [← lintegral_indicator₀ (hNm n)]
    refine lintegral_congr fun ω => ?_
    by_cases hmem : ω ∈ N0 ⁻¹' {n}
    · have hn : N0 ω = n := Set.mem_singleton_iff.mp hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hN0_eq, hn]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]
  rw [hcongr]
  let ψ₁ : ℝ≥0∞ × (Time → ℝ) × Time → ℝ≥0∞ := fun x =>
    if φ x.2 = n then x.1 else 0
  have hψ₁ : Measurable ψ₁ :=
    Measurable.ite ((hφ_m.comp measurable_snd) (measurableSet_singleton n))
      measurable_fst measurable_const
  let ψ₂ : (ℤ → ℝ) → ℝ≥0∞ := fun L => ENNReal.ofReal (Real.exp (θ * L n))
  have hψ₂ : Measurable ψ₂ :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_pi_apply n)))
  have hind_n : IndepFun (Set.indicator (N0 ⁻¹' {n}) g)
      (fun ω => ENNReal.ofReal (Real.exp (θ * level ω n))) P := by
    refine (hind.comp hψ₁ hψ₂).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    dsimp only [Function.comp_apply, ψ₁, N0]
    by_cases hmem : ω ∈ N0 ⁻¹' {n}
    · have hn : φ (count ω, τ ω) = n := Set.mem_singleton_iff.mp hmem
      rw [ite_eq_left hn, Set.indicator_of_mem hmem]
    · have hn : φ (count ω, τ ω) ≠ n := fun h => hmem (Set.mem_singleton_iff.mpr h)
      rw [ite_eq_right hn, Set.indicator_of_notMem hmem]
  have h1_aem : AEMeasurable (Set.indicator (N0 ⁻¹' {n}) g) P := hg.indicator₀ (hNm n)
  have h2_aem : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (θ * level ω n))) P :=
    hψ₂.comp_aemeasurable hlevel.aemeasurable
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' h1_aem h2_aem hind_n
  dsimp only [Pi.mul_apply] at hmul
  rw [hmul, lintegral_indicator₀ (hNm n)]
  refine mul_le_mul' le_rfl ?_
  have hlaw_n : HasLaw (fun ω => level ω n) μ P := by
    refine ⟨(measurable_pi_apply n).comp_aemeasurable hlevel.aemeasurable, ?_⟩
    change Measure.map ((fun f : ℤ → ℝ => f n) ∘ level) P = μ
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      hlevel.aemeasurable, hlevel.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) n).map_eq]
  have h2eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * level ω n)) ∂P
      = ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂μ := by
    rw [← hlaw_n.map_eq, lintegral_map' (by fun_prop) hlaw_n.aemeasurable]
  rw [h2eq]
  exact hμ.lintegral_exp_le

/-- Exponential rates of the four jitter laws on link `(i, j)`. -/
structure JitterExpRates (m : Told H R) (f : Member m) (i j : H) where
  txRate : ℝ
  ownRate : ℝ
  pktRate : ℝ
  rxRate : ℝ
  tx_pos : 0 < txRate
  own_pos : 0 < ownRate
  pkt_pos : 0 < pktRate
  rx_pos : 0 < rxRate
  tx_law : f.txJitterLaw i = expMeasure txRate
  own_law : f.jitterLaw i j = expMeasure ownRate
  pkt_law : f.pktJitterLaw i j = expMeasure pktRate
  rx_law : f.rxJitterLaw j = expMeasure rxRate

/-- Single-regime product-MGF Chernoff bound for `txJitter + c * ownJitter + pktJitter + rxJitter`
at tilt `θ > 0` (`θ < min txRate (min (ownRate / c) (min pktRate rxRate))`). -/
def jitterMgfRegime (r_tx r_own r_pkt r_rx c θ : ℝ) (E : ℝ → ℝ) (B : ℝ) : ℝ :=
  (r_tx / (r_tx - θ)) * (r_own / (r_own - c * θ))
    * (r_pkt / (r_pkt - θ)) * (r_rx / (r_rx - θ)) * E (θ * B)

theorem jitterMgfRegime_nonneg {r_tx r_own r_pkt r_rx c θ B : ℝ} {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (hθ : 0 < θ) (hB : 0 ≤ B)
    (h1 : θ < r_tx) (h2 : c * θ < r_own) (h3 : θ < r_pkt) (h4 : θ < r_rx)
    (hown0 : 0 ≤ r_own) : 0 ≤ jitterMgfRegime r_tx r_own r_pkt r_rx c θ E B := by
  have hE0 : 0 ≤ E (θ * B) := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hθ.le hB))
  unfold jitterMgfRegime
  have : 0 ≤ r_tx / (r_tx - θ) := div_nonneg (by linarith) (by linarith)
  have : 0 ≤ r_own / (r_own - c * θ) := div_nonneg hown0 (by linarith)
  have : 0 ≤ r_pkt / (r_pkt - θ) := div_nonneg (by linarith) (by linarith)
  have : 0 ≤ r_rx / (r_rx - θ) := div_nonneg (by linarith) (by linarith)
  positivity

/-- The 4-jitter sum inside `Draw.observed f i j s q - s`. -/
def fourJitterSum {m : Told H R} (f : Member m) (d : Draw H R) (i j : H) (s : Time) (q : ℕ) : ℝ :=
  let lv := d.leaves i s
  let rel := d.released i j s
  let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
  let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
  let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
    + (if 0 < chb then f.channelJitterFactor i j else 0)
  d.txJitter i lv + jScale * d.jitter i j rel + d.pktJitter i j q
    + d.rxJitter j (d.arrivesAtRx f i j s q)

/-- Parts determining the storm-jitter scaling factor on `(i, j)` at send time `s`. -/
private def stormScaleParts [DecidableEq H] (m : Told H R) (i : H) : Set (Part H R) :=
  ({.hostPaused i, .mediumStorm i, .channelStorm} : Set (Part H R))
    ∪ (if h : i = m.sender then ∅ else {.split (pairOf i m.sender h)})

private theorem stormScaleParts_countable [DecidableEq H] (m : Told H R) (i : H) :
    Countable (stormScaleParts m i) := by
  have h1 : ({.hostPaused i, .mediumStorm i, .channelStorm} : Set (Part H R)).Countable :=
    (((Set.finite_singleton _).insert _).insert _).countable
  have h2 : (if h : i = m.sender then (∅ : Set (Part H R))
      else {.split (pairOf i m.sender h)}).Countable := by
    split_ifs; exact Set.countable_empty; exact Set.countable_singleton _
  exact (h1.union h2).to_subtype

private theorem mem_stormScaleParts_split_sender [DecidableEq H] (m : Told H R) (i : H)
    (h : i ≠ m.sender) : Part.split (pairOf i m.sender h) ∈ stormScaleParts m i := by
  refine Or.inr ?_; rw [dite_eq_right h]; rfl

private theorem stormScaleParts_sub_arrivesParts [DecidableEq H] (m : Told H R) (i j : H) :
    stormScaleParts m i ⊆ arrivesParts m i j := by
  intro p hp
  rcases hp with hp | hp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inl (Or.inr (by simp))
  · by_cases h : i = m.sender
    · rw [dite_eq_left h] at hp; exact False.elim hp
    · rw [dite_eq_right h] at hp; rcases hp with rfl
      exact mem_arrivesParts_split_sender m i j h

/-- Single-storm-regime conditional product-MGF Chernoff bound on `fourJitterSum`. -/
private theorem measure_inter_fourJitterSum_gt_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (jr : JitterExpRates m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    (s : Time) (q : ℕ) {c θ B : ℝ} (hc : 1 ≤ c) (hθ : 0 < θ) (hB : 0 ≤ B)
    (h1 : θ < jr.txRate) (h2 : c * θ < jr.ownRate) (h3 : θ < jr.pktRate) (h4 : θ < jr.rxRate)
    {A : Set ((p : stormScaleParts m i) → p.1.Val)} (hA : MeasurableSet A)
    (hscale : ∀ ω, (fun p : stormScaleParts m i => (D ω).part (refOrientation H) p.1) ∈ A →
      1 + (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
            then f.stormJitterFactor i j else 0)
        + (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
            then f.channelJitterFactor i j else 0) ≤ c) :
    let E_st : Set Ω :=
      (fun ω (p : stormScaleParts m i) => (D ω).part (refOrientation H) p.1) ⁻¹' A
    P (E_st ∩ {ω | B < fourJitterSum f (D ω) i j s q})
      ≤ P E_st * ENNReal.ofReal
          (jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate c θ E B) := by
  intro E_st
  have _ := hD.prob
  have _ := f.txJitterLaw_prob i
  have _ := f.jitterLaw_prob i j
  have _ := f.pktJitterLaw_prob i j
  have _ := f.rxJitterLaw_prob j
  let o := refOrientation H
  have hsub_arr := stormScaleParts_sub_arrivesParts m i j
  have _ := stormScaleParts_countable m i
  have _ := arrivesParts_countable m i j
  let Z0 : Ω → ℝ≥0∞ := Set.indicator E_st (fun _ => 1)
  let Z1 : Ω → ℝ≥0∞ := fun ω =>
    Z0 ω * ENNReal.ofReal (Real.exp (θ * (D ω).txJitter i ((D ω).leaves i s)))
  let Z2 : Ω → ℝ≥0∞ := fun ω =>
    Z1 ω * ENNReal.ofReal (Real.exp ((c * θ) * (D ω).jitter i j ((D ω).released i j s)))
  let Z3 : Ω → ℝ≥0∞ := fun ω =>
    Z2 ω * ENNReal.ofReal (Real.exp (θ * (D ω).pktJitter i j q))
  let Z4 : Ω → ℝ≥0∞ := fun ω =>
    Z3 ω * ENNReal.ofReal (Real.exp (θ * (D ω).rxJitter j ((D ω).arrivesAtRx f i j s q)))
  let S1 : Set (Part H R) := stormScaleParts m i ∪ {.txJitterCount i}
  let S2 : Set (Part H R) := S1 ∪ {.txJitterLevel i, .linkPaused i j, .jitterCount i j}
  let S3 : Set (Part H R) := S2 ∪ {.jitterLevel i j}
  have _ : Countable S2 :=
    ((((Set.countable_coe_iff.mp (stormScaleParts_countable m i)).union
      (Set.countable_singleton _)).union
      (((Set.finite_singleton _).insert _).insert _).countable)).to_subtype
  have _ : Countable S3 :=
    ((Set.countable_coe_iff.mp (inferInstance : Countable S2)).union
      (Set.countable_singleton _)).to_subtype
  have hS_st_S1 : stormScaleParts m i ⊆ S1 := Set.subset_union_left
  have hS1_S2 : S1 ⊆ S2 := Set.subset_union_left
  have hS2_S3 : S2 ⊆ S3 := Set.subset_union_left
  have hS3_arr : S3 ⊆ arrivesParts m i j := by
    intro p hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact hsub_arr hp
    · rcases hp with rfl; exact Or.inl (Or.inr (by simp))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Or.inl (Or.inr (by simp))
      · exact Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp))
      · exact Or.inl (Or.inr (by simp))
    · rcases hp with rfl; exact Or.inl (Or.inr (by simp))
  have hdisj1 : Disjoint S1 {.txJitterLevel i} := by
    rw [Set.disjoint_singleton_right]; rintro ((h | h) | h)
    · simp at h
    · split_ifs at h <;> simp at h
    · simp at h
  have hdisj2 : Disjoint S2 {.jitterLevel i j} := by
    rw [Set.disjoint_singleton_right]; rintro (((h | h) | h) | h)
    · simp at h
    · split_ifs at h <;> simp at h
    · simp at h
    · simp at h
  have hdisj3 : Disjoint S3 {.pktJitter i j} := by
    rw [Set.disjoint_singleton_right]; rintro ((((h | h) | h) | h) | h)
    · simp at h
    · split_ifs at h <;> simp at h
    · simp at h
    · simp at h
    · simp at h
  have hdisj4 : Disjoint (arrivesParts m i j) {.rxJitterLevel j} := by
    rw [Set.disjoint_singleton_right]; rintro ((hm | hmid) | hsp)
    · unfold msgTimeParts at hm; split_ifs at hm <;> simp at hm
    · simp at hmid
    · split_ifs at hsp <;> simp at hsp
  let φ0 : ((p : stormScaleParts m i) → p.1.Val) → ℝ≥0∞ := Set.indicator A (fun _ => 1)
  have hφ0_m : Measurable φ0 := measurable_const.indicator hA
  have hred_m : ∀ (S : Set (Part H R)) (hc : ((p : S) → p.1.Val) → Time → ℝ)
      (hl : ((p : S) → p.1.Val) → ℤ → ℝ) (hτ : ((p : S) → p.1.Val) → Time),
      Measurable hc → Measurable hl → Measurable hτ →
      Measurable fun x => (hl x) ⌊valueAfter (hc x) (hτ x)⌋ := fun S hc hl hτ hcm hlm hτm => by
    have hfl : Measurable fun x => ⌊valueAfter (hc x) (hτ x)⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_comp hcm hτm)
    have hprod : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    exact hprod.comp (hlm.prodMk hfl)
  have hhp_st : Part.hostPaused (R := R) i ∈ stormScaleParts m i := Or.inl (by simp)
  let φ1V : ((p : S2) → p.1.Val) → ℝ≥0∞ := fun x =>
    φ0 (fun p => x ⟨p.1, hS1_S2 (hS_st_S1 p.2)⟩)
      * ENNReal.ofReal (Real.exp (θ * (x ⟨.txJitterLevel i, Or.inr (Or.inl rfl)⟩ : ℤ → ℝ)
          ⌊valueAfter (x ⟨.txJitterCount i, hS1_S2 (Or.inr rfl)⟩)
            (leavesM (x ⟨.hostPaused i, hS1_S2 (hS_st_S1 hhp_st)⟩) s)⌋))
  have hφ1V_m : Measurable φ1V := by
    have hrest : Measurable (fun (x : (p : S2) → p.1.Val) (p : stormScaleParts m i) =>
        x ⟨p.1, hS1_S2 (hS_st_S1 p.2)⟩) :=
      measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, hS1_S2 (hS_st_S1 p.2)⟩ : S2)
    refine (hφ0_m.comp hrest).mul ?_
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    exact (hred_m S2
      (fun x => x ⟨.txJitterCount i, hS1_S2 (Or.inr rfl)⟩)
      (fun x => x ⟨.txJitterLevel i, Or.inr (Or.inl rfl)⟩)
      (fun x => leavesM (x ⟨.hostPaused i, hS1_S2 (hS_st_S1 hhp_st)⟩) s)
      (measurable_pi_apply _) (measurable_pi_apply _)
      (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)).const_mul θ
  let φ2V : ((p : S3) → p.1.Val) → ℝ≥0∞ := fun x =>
    φ1V (fun p => x ⟨p.1, hS2_S3 p.2⟩)
      * ENNReal.ofReal (Real.exp ((c * θ) * (x ⟨.jitterLevel i j, Or.inr rfl⟩ : ℤ → ℝ)
          ⌊valueAfter (x ⟨.jitterCount i j, hS2_S3 (Or.inr (Or.inr (Or.inr rfl)))⟩)
            (releasedM (x ⟨.hostPaused i, hS2_S3 (hS1_S2 (hS_st_S1 hhp_st))⟩)
              (x ⟨.linkPaused i j, hS2_S3 (Or.inr (Or.inr (Or.inl rfl)))⟩) s)⌋))
  have hφ2V_m : Measurable φ2V := by
    have hrest : Measurable (fun (x : (p : S3) → p.1.Val) (p : S2) => x ⟨p.1, hS2_S3 p.2⟩) :=
      measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, hS2_S3 p.2⟩ : S3)
    refine (hφ1V_m.comp hrest).mul ?_
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    exact (hred_m S3
      (fun x => x ⟨.jitterCount i j, hS2_S3 (Or.inr (Or.inr (Or.inr rfl)))⟩)
      (fun x => x ⟨.jitterLevel i j, Or.inr rfl⟩)
      (fun x => releasedM (x ⟨.hostPaused i, hS2_S3 (hS1_S2 (hS_st_S1 hhp_st))⟩)
        (x ⟨.linkPaused i j, hS2_S3 (Or.inr (Or.inr (Or.inl rfl)))⟩) s)
      (measurable_pi_apply _) (measurable_pi_apply _)
      (measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
        measurable_const)).const_mul (c * θ)
  let φ3V : ((p : arrivesParts m i j) → p.1.Val) → ℝ≥0∞ := fun x =>
    φ2V (fun p => x ⟨p.1, hS3_arr p.2⟩)
      * ENNReal.ofReal (Real.exp (θ * (x ⟨.pktJitter i j, Or.inl (Or.inr (by simp))⟩ q)))
  have hφ3V_m : Measurable φ3V := by
    have hrest : Measurable (fun (x : (p : arrivesParts m i j) → p.1.Val) (p : S3) =>
        x ⟨p.1, hS3_arr p.2⟩) :=
      measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, hS3_arr p.2⟩ : arrivesParts m i j)
    refine (hφ2V_m.comp hrest).mul ?_
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    have hpj : Measurable (fun x : (p : arrivesParts m i j) → p.1.Val =>
        (x ⟨.pktJitter i j, Or.inl (Or.inr (by simp))⟩ : ℕ → ℝ)) :=
      measurable_pi_apply (⟨.pktJitter i j, Or.inl (Or.inr (by simp))⟩ : arrivesParts m i j)
    exact ((measurable_pi_apply q).comp hpj).const_mul θ
  have hZ0_eq : ∀ ω, φ0 (fun p => (D ω).part o p.1) = Z0 ω := fun _ => rfl
  have hZ1_eq : ∀ ω, φ1V (fun p => (D ω).part o p.1) = Z1 ω := fun ω => by
    change φ0 (fun p => (D ω).part o p.1)
      * ENNReal.ofReal (Real.exp (θ * (D ω).txJitterLevel i
          ⌊valueAfter ((D ω).txJitterCount i) (leavesM ((D ω).hostPaused i) s)⌋)) = Z1 ω
    rw [hZ0_eq ω, ← shaped_leaves_eq_M (hD.shaped ω) i s,
      valueAfter_eq ((hD.shaped ω).txJitterCount_right i _)]; rfl
  have hZ2_eq : ∀ ω, φ2V (fun p => (D ω).part o p.1) = Z2 ω := fun ω => by
    change φ1V (fun p => (D ω).part o p.1)
      * ENNReal.ofReal (Real.exp ((c * θ) * (D ω).jitterLevel i j
          ⌊valueAfter ((D ω).jitterCount i j)
            (releasedM ((D ω).hostPaused i) ((D ω).linkPaused i j) s)⌋)) = Z2 ω
    rw [hZ1_eq ω, ← shaped_released_eq_M (hD.shaped ω) i j s,
      valueAfter_eq ((hD.shaped ω).jitterCount_right i j _)]; rfl
  have hZ3_eq : ∀ ω, φ3V (fun p => (D ω).part o p.1) = Z3 ω := fun ω => by
    dsimp only [φ3V, Z3]; rw [hZ2_eq ω]; rfl
  have hpi : ∀ (S : Set (Part H R)) [Countable S],
      AEMeasurable (fun ω (p : S) => (D ω).part o p.1) P := fun S _ =>
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1
  have hZ0_aem : AEMeasurable Z0 P := (hφ0_m.comp_aemeasurable (hpi _)).congr (ae_of_all _ hZ0_eq)
  have hZ1_aem : AEMeasurable Z1 P := (hφ1V_m.comp_aemeasurable (hpi _)).congr (ae_of_all _ hZ1_eq)
  have hZ2_aem : AEMeasurable Z2 P := (hφ2V_m.comp_aemeasurable (hpi _)).congr (ae_of_all _ hZ2_eq)
  have hZ3_aem : AEMeasurable Z3 P := (hφ3V_m.comp_aemeasurable (hpi _)).congr (ae_of_all _ hZ3_eq)
  have hlv_aem : AEMeasurable (fun ω => (D ω).leaves i s) P :=
    ((measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path).congr
      (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
  have hrel_aem : AEMeasurable (fun ω => (D ω).released i j s) P :=
    ((measurable_releasedM_comp measurable_fst measurable_snd measurable_const).comp_aemeasurable
      ((hD.hostPaused_law i).aemeasurable_path.prodMk
        (hD.linkPaused_law i j).aemeasurable_path)).congr
      (ae_of_all _ fun ω => (shaped_released_eq_M (hD.shaped ω) i j s).symm)
  have harr_aem : AEMeasurable (fun ω => (D ω).arrivesAtRx f i j s q) P :=
    ((measurable_arrivesOfParts f i j s q).comp_aemeasurable (hpi _)).congr
      (ae_of_all _ fun ω => arrivesOfParts_eq f i j s q (hD.shaped ω))
  -- Step 1..4: Sequential conditional MGF telescope.
  have hsub_tx : SubExpLaw (f.txJitterLaw i) θ (jr.txRate / (jr.txRate - θ)) := by
    rw [jr.tx_law]; exact expMeasure_subExp jr.tx_pos hθ h1
  have hsub_own : SubExpLaw (f.jitterLaw i j) (c * θ) (jr.ownRate / (jr.ownRate - c * θ)) := by
    rw [jr.own_law]; exact expMeasure_subExp jr.own_pos (mul_pos (by linarith) hθ) h2
  have hsub_pkt : SubExpLaw (f.pktJitterLaw i j) θ (jr.pktRate / (jr.pktRate - θ)) := by
    rw [jr.pkt_law]; exact expMeasure_subExp jr.pkt_pos hθ h3
  have hsub_rx : SubExpLaw (f.rxJitterLaw j) θ (jr.rxRate / (jr.rxRate - θ)) := by
    rw [jr.rx_law]; exact expMeasure_subExp jr.rx_pos hθ h4
  have hstep1 : ∫⁻ ω, Z1 ω ∂P
      ≤ (∫⁻ ω, Z0 ω ∂P) * ENNReal.ofReal (jr.txRate / (jr.txRate - θ)) := by
    have hrest1 : Measurable (fun (x : (p : S1) → p.1.Val) (p : stormScaleParts m i) =>
        x ⟨p.1, hS_st_S1 p.2⟩) :=
      measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, hS_st_S1 p.2⟩ : S1)
    have hind : IndepFun (fun ω => (Z0 ω, (D ω).txJitterCount i, (D ω).leaves i s))
        (fun ω => (D ω).txJitterLevel i) P :=
      (indepFun_parts_of_disjoint hD o hdisj1
        (φ₁ := fun x => (φ0 (fun p => x ⟨p.1, hS_st_S1 p.2⟩),
          x ⟨.txJitterCount i, Or.inr rfl⟩,
          leavesM (x ⟨.hostPaused i, hS_st_S1 hhp_st⟩) s))
        (φ₂ := fun x => (x ⟨.txJitterLevel i, by simp⟩ : ℤ → ℝ))
        ((hφ0_m.comp hrest1).prodMk
          ((measurable_pi_apply _).prodMk
            (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext rfl (Prod.ext rfl (shaped_leaves_eq_M (hD.shaped ω) i s).symm))
        (ae_of_all _ fun _ => rfl)
    exact lintegral_mul_exp_redrawn_le hsub_tx hZ0_aem (hD.txJitterCount_law i).aemeasurable_path
      hlv_aem (fun ω t => (hD.shaped ω).txJitterCount_right i t) (hD.txJitterLevel_law i) hind
  have hstep2 : ∫⁻ ω, Z2 ω ∂P
      ≤ (∫⁻ ω, Z1 ω ∂P) * ENNReal.ofReal (jr.ownRate / (jr.ownRate - c * θ)) := by
    have hind : IndepFun (fun ω => (Z1 ω, (D ω).jitterCount i j, (D ω).released i j s))
        (fun ω => (D ω).jitterLevel i j) P :=
      (indepFun_parts_of_disjoint hD o hdisj2
        (φ₁ := fun x => (φ1V x, x ⟨.jitterCount i j, Or.inr (Or.inr (Or.inr rfl))⟩,
          releasedM (x ⟨.hostPaused i, hS1_S2 (hS_st_S1 hhp_st)⟩)
            (x ⟨.linkPaused i j, Or.inr (Or.inr (Or.inl rfl))⟩) s))
        (φ₂ := fun x => (x ⟨.jitterLevel i j, by simp⟩ : ℤ → ℝ))
        (hφ1V_m.prodMk ((measurable_pi_apply _).prodMk
          (measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
            measurable_const)))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext (hZ1_eq ω)
          (Prod.ext rfl (shaped_released_eq_M (hD.shaped ω) i j s).symm))
        (ae_of_all _ fun _ => rfl)
    exact lintegral_mul_exp_redrawn_le hsub_own hZ1_aem (hD.jitterCount_law i j).aemeasurable_path
      hrel_aem (fun ω t => (hD.shaped ω).jitterCount_right i j t) (hD.jitterLevel_law i j) hind
  have hstep3 : ∫⁻ ω, Z3 ω ∂P
      ≤ (∫⁻ ω, Z2 ω ∂P) * ENNReal.ofReal (jr.pktRate / (jr.pktRate - θ)) := by
    have hind : IndepFun Z2 (fun ω => ENNReal.ofReal (Real.exp (θ * (D ω).pktJitter i j q))) P :=
      (indepFun_parts_of_disjoint hD o hdisj3
        (φ₁ := φ2V)
        (φ₂ := fun x => ENNReal.ofReal (Real.exp (θ * (x ⟨.pktJitter i j, by simp⟩ : ℕ → ℝ) q)))
        hφ2V_m (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_pi_apply q).comp (measurable_pi_apply _)))))).congr
        (ae_of_all _ hZ2_eq) (ae_of_all _ fun _ => rfl)
    have hlaw_pkt := hD.pktJitter_law i j
    have hlaw_q : HasLaw (fun ω => (D ω).pktJitter i j q) (f.pktJitterLaw i j) P := by
      refine ⟨(measurable_pi_apply q).comp_aemeasurable hlaw_pkt.aemeasurable, ?_⟩
      change Measure.map ((fun g : ℕ → ℝ => g q) ∘ fun ω => (D ω).pktJitter i j) P = f.pktJitterLaw i j
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply q).aemeasurable
        hlaw_pkt.aemeasurable, hlaw_pkt.map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw i j) q).map_eq]
    have hq_aem : AEMeasurable
        (fun ω => ENNReal.ofReal (Real.exp (θ * (D ω).pktJitter i j q))) P := by
      have h1 := hlaw_q.aemeasurable
      fun_prop
    rw [show ∫⁻ ω, Z3 ω ∂P = (∫⁻ ω, Z2 ω ∂P)
          * ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (D ω).pktJitter i j q)) ∂P from
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' hZ2_aem hq_aem hind]
    refine mul_le_mul' le_rfl ?_
    have hq_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (D ω).pktJitter i j q)) ∂P
        = ∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂(f.pktJitterLaw i j) := by
      rw [← hlaw_q.map_eq, lintegral_map' (by fun_prop) hlaw_q.aemeasurable]
    rw [hq_eq]
    exact hsub_pkt.lintegral_exp_le
  have hstep4 : ∫⁻ ω, Z4 ω ∂P
      ≤ (∫⁻ ω, Z3 ω ∂P) * ENNReal.ofReal (jr.rxRate / (jr.rxRate - θ)) := by
    have hind : IndepFun (fun ω => (Z3 ω, (D ω).rxJitterCount j, (D ω).arrivesAtRx f i j s q))
        (fun ω => (D ω).rxJitterLevel j) P :=
      (indepFun_parts_of_disjoint hD o hdisj4
        (φ₁ := fun x => (φ3V x, x ⟨.rxJitterCount j, Or.inl (Or.inr (by simp))⟩,
          arrivesOfParts f i j s q x))
        (φ₂ := fun x => (x ⟨.rxJitterLevel j, by simp⟩ : ℤ → ℝ))
        (hφ3V_m.prodMk ((measurable_pi_apply _).prodMk (measurable_arrivesOfParts f i j s q)))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext (hZ3_eq ω)
          (Prod.ext rfl (arrivesOfParts_eq f i j s q (hD.shaped ω))))
        (ae_of_all _ fun _ => rfl)
    exact lintegral_mul_exp_redrawn_le hsub_rx hZ3_aem (hD.rxJitterCount_law j).aemeasurable_path
      harr_aem (fun ω t => (hD.shaped ω).rxJitterCount_right j t) (hD.rxJitterLevel_law j) hind
  have hZ0_int : ∫⁻ ω, Z0 ω ∂P = P E_st := by
    have hEst_nm : NullMeasurableSet E_st P :=
      (hpi _).nullMeasurableSet_preimage hA
    change ∫⁻ ω, E_st.indicator 1 ω ∂P = P E_st
    rw [lintegral_indicator_one₀ hEst_nm]
  have hZ4_aem : AEMeasurable Z4 P := by
    have hrx_aem : AEMeasurable (fun ω => (D ω).rxJitter j ((D ω).arrivesAtRx f i j s q)) P := by
      let φr : ((Time → ℝ) × Time) × (ℤ → ℝ) → ℝ := fun q => q.2 ⌊valueAfter q.1.1 q.1.2⌋
      have hφr_m : Measurable φr :=
        (measurable_from_prod_countable_left (f := fun q : (ℤ → ℝ) × ℤ => q.1 q.2)
          fun n => measurable_pi_apply n).comp
          (measurable_snd.prodMk (Int.measurable_floor.comp
            (measurable_valueAfter_comp (measurable_fst.comp measurable_fst)
              (measurable_snd.comp measurable_fst))))
      exact (hφr_m.comp_aemeasurable (((hD.rxJitterCount_law j).aemeasurable_path.prodMk
        harr_aem).prodMk (hD.rxJitterLevel_law j).aemeasurable)).congr (ae_of_all _ fun ω => by
          dsimp only [Function.comp_apply, φr, Draw.rxJitter, redrawn]
          rw [valueAfter_eq ((hD.shaped ω).rxJitterCount_right j _)])
    exact hZ3_aem.mul (ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.continuous_exp.measurable.comp_aemeasurable (hrx_aem.const_mul θ)))
  have hmarkov : ENNReal.ofReal (Real.exp (θ * B))
        * P (E_st ∩ {ω | B < fourJitterSum f (D ω) i j s q})
      ≤ ∫⁻ ω, Z4 ω ∂P := by
    have hsub : E_st ∩ {ω | B < fourJitterSum f (D ω) i j s q}
        ⊆ {ω | ENNReal.ofReal (Real.exp (θ * B)) ≤ Z4 ω} := fun ω ⟨hEω, hgt⟩ => by
      have hsc := hscale ω hEω
      have hown : 0 ≤ (D ω).jitter i j ((D ω).released i j s) :=
        (hD.shaped ω).jitterLevel_nonneg i j _
      change ENNReal.ofReal (Real.exp (θ * B)) ≤ Z4 ω
      dsimp only [Z4, Z3, Z2, Z1, Z0]
      rw [Set.indicator_of_mem hEω, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (Real.exp_pos _).le),
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      change B < fourJitterSum f (D ω) i j s q at hgt
      unfold fourJitterSum at hgt; dsimp only at hgt
      have hmul := mul_le_mul_of_nonneg_right hsc hown
      nlinarith
    exact (mul_le_mul' le_rfl (measure_mono hsub)).trans (mul_meas_ge_le_lintegral₀ hZ4_aem _)
  have hchain : ∫⁻ ω, Z4 ω ∂P
      ≤ P E_st * ENNReal.ofReal ((jr.txRate / (jr.txRate - θ))
          * (jr.ownRate / (jr.ownRate - c * θ))
          * (jr.pktRate / (jr.pktRate - θ)) * (jr.rxRate / (jr.rxRate - θ))) := by
    have hM1 : 0 ≤ jr.txRate / (jr.txRate - θ) := div_nonneg jr.tx_pos.le (by linarith)
    have hM2 : 0 ≤ jr.ownRate / (jr.ownRate - c * θ) := div_nonneg jr.own_pos.le (by linarith)
    have hM3 : 0 ≤ jr.pktRate / (jr.pktRate - θ) := div_nonneg jr.pkt_pos.le (by linarith)
    have hM4 : 0 ≤ jr.rxRate / (jr.rxRate - θ) := div_nonneg jr.rx_pos.le (by linarith)
    calc ∫⁻ ω, Z4 ω ∂P
        ≤ (∫⁻ ω, Z3 ω ∂P) * ENNReal.ofReal (jr.rxRate / (jr.rxRate - θ)) := hstep4
      _ ≤ ((∫⁻ ω, Z2 ω ∂P) * ENNReal.ofReal (jr.pktRate / (jr.pktRate - θ)))
            * ENNReal.ofReal (jr.rxRate / (jr.rxRate - θ)) := mul_le_mul' hstep3 le_rfl
      _ ≤ (((∫⁻ ω, Z1 ω ∂P) * ENNReal.ofReal (jr.ownRate / (jr.ownRate - c * θ)))
            * ENNReal.ofReal (jr.pktRate / (jr.pktRate - θ)))
            * ENNReal.ofReal (jr.rxRate / (jr.rxRate - θ)) :=
          mul_le_mul' (mul_le_mul' hstep2 le_rfl) le_rfl
      _ ≤ ((((∫⁻ ω, Z0 ω ∂P) * ENNReal.ofReal (jr.txRate / (jr.txRate - θ)))
            * ENNReal.ofReal (jr.ownRate / (jr.ownRate - c * θ)))
            * ENNReal.ofReal (jr.pktRate / (jr.pktRate - θ)))
            * ENNReal.ofReal (jr.rxRate / (jr.rxRate - θ)) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hstep1 le_rfl) le_rfl) le_rfl
      _ = P E_st * ENNReal.ofReal ((jr.txRate / (jr.txRate - θ))
            * (jr.ownRate / (jr.ownRate - c * θ))
            * (jr.pktRate / (jr.pktRate - θ)) * (jr.rxRate / (jr.rxRate - θ))) := by
          rw [hZ0_int, mul_assoc, mul_assoc, mul_assoc,
            ← ENNReal.ofReal_mul hM3, ← ENNReal.ofReal_mul hM2, ← ENNReal.ofReal_mul hM1]
          congr 2; ring
  have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (θ * B)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hne_top : ENNReal.ofReal (Real.exp (θ * B)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_le := hmarkov.trans hchain
  have hinv : ENNReal.ofReal (Real.exp (-(θ * B))) * ENNReal.ofReal (Real.exp (θ * B)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc P (E_st ∩ {ω | B < fourJitterSum f (D ω) i j s q})
      = ENNReal.ofReal (Real.exp (-(θ * B)))
          * (ENNReal.ofReal (Real.exp (θ * B))
              * P (E_st ∩ {ω | B < fourJitterSum f (D ω) i j s q})) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(θ * B)))
          * (P E_st * ENNReal.ofReal ((jr.txRate / (jr.txRate - θ))
              * (jr.ownRate / (jr.ownRate - c * θ))
              * (jr.pktRate / (jr.pktRate - θ)) * (jr.rxRate / (jr.rxRate - θ)))) :=
        mul_le_mul' le_rfl hmul_le
    _ = P E_st * (ENNReal.ofReal ((jr.txRate / (jr.txRate - θ))
            * (jr.ownRate / (jr.ownRate - c * θ))
            * (jr.pktRate / (jr.pktRate - θ)) * (jr.rxRate / (jr.rxRate - θ)))
          * ENNReal.ofReal (Real.exp (-(θ * B)))) := by ring
    _ ≤ P E_st * ENNReal.ofReal
          (jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate c θ E B) := by
        have hM1 : 0 ≤ jr.txRate / (jr.txRate - θ) := div_nonneg jr.tx_pos.le (by linarith)
        have hM2 : 0 ≤ jr.ownRate / (jr.ownRate - c * θ) := div_nonneg jr.own_pos.le (by linarith)
        have hM3 : 0 ≤ jr.pktRate / (jr.pktRate - θ) := div_nonneg jr.pkt_pos.le (by linarith)
        have hM4 : 0 ≤ jr.rxRate / (jr.rxRate - θ) := div_nonneg jr.rx_pos.le (by linarith)
        refine mul_le_mul' le_rfl ?_
        have hM14 : 0 ≤ jr.txRate / (jr.txRate - θ) * (jr.ownRate / (jr.ownRate - c * θ))
            * (jr.pktRate / (jr.pktRate - θ)) * (jr.rxRate / (jr.rxRate - θ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg hM1 hM2) hM3) hM4
        rw [jitterMgfRegime, ← ENNReal.ofReal_mul hM14]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (hE _ (mul_nonneg hθ.le hB)) hM14)

/-- 4-regime storm-conditioned product-MGF Chernoff bound on `fourJitterSum`:
splits on `(0 < mediumStorm, 0 < channelStorm)` with separate tilts `θ₀₀, θ₁₀, θ₀₁, θ₁₁`. -/
def fourJitterMgfBound {m : Told H R} (f : Member m) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jr : JitterExpRates m f i j) (E : ℝ → ℝ)
    (θ₀₀ θ₁₀ θ₀₁ θ₁₁ B : ℝ) : ℝ :=
  let sf := f.stormJitterFactor i j
  let cf := f.channelJitterFactor i j
  jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate 1 θ₀₀ E B
    + (if 0 < sf then ep.mediumStorm.load
        * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + sf) θ₁₀ E B else 0)
    + (if 0 < cf then ep.channelStorm.load
        * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + cf) θ₀₁ E B else 0)
    + (if 0 < sf ∧ 0 < cf then (ep.mediumStorm.load * ep.channelStorm.load)
        * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + sf + cf) θ₁₁ E B else 0)

/-- Helper: single-time medium-storm positive-backlog load. -/
private theorem eval_measure_mediumStorm_pos_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (s : Time) :
    P {ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
      ≤ ENNReal.ofReal ep.mediumStorm.load := by
  have _ := hD.prob
  have hXm : EpisodeProcess ep.mediumStorm.rate ep.mediumStorm.law
      (fun ω => (D ω).mediumStorm i) P := by
    rw [ep.mediumStorm_rate, ep.mediumStorm_law]; exact episodeProcess_mediumStorm hD i
  have hlv_aem : AEMeasurable (fun ω => (D ω).leaves i s) P :=
    ((measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path).congr
      (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
  have hind : IndepFun (fun ω => ((), (D ω).leaves i s)) (fun ω => (D ω).mediumStorm i) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H)
      (by rw [Set.disjoint_singleton_right]; simp :
        Disjoint ({.hostPaused i} : Set (Part H R)) {.mediumStorm i})
      (φ₁ := fun x => ((), leavesM (x ⟨.hostPaused i, by simp⟩) s))
      (φ₂ := fun x => (x ⟨.mediumStorm i, by simp⟩ : Time → ℝ))
      (measurable_const.prodMk (measurable_leavesM_comp (measurable_pi_apply _) measurable_const))
      (measurable_pi_apply _)).congr
      (ae_of_all _ fun ω => Prod.ext rfl (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
      (ae_of_all _ fun _ => rfl)
  have heq := measure_inter_backlogM_gt_eq hXm (hD.mediumStorm_law i).aemeasurable_path
    (aemeasurable_const (b := ())) hlv_aem hind MeasurableSet.univ 0
  simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, measure_univ, one_mul] at heq
  rw [heq]; exact ep.mediumStorm_valid.measure_pos_le hXm 0

/-- Helper: single-time channel-storm and joint medium×channel positive-backlog loads. -/
private theorem eval_measure_storm_loads [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (s : Time) :
    P {ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
        ≤ ENNReal.ofReal ep.mediumStorm.load
      ∧ P {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)}
          ≤ ENNReal.ofReal ep.channelStorm.load
      ∧ P ({ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
            ∩ {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)})
          ≤ ENNReal.ofReal (ep.mediumStorm.load * ep.channelStorm.load) := by
  have _ := hD.prob
  have hPm_le := eval_measure_mediumStorm_pos_le hD ep s
  have hXc : EpisodeProcess ep.channelStorm.rate ep.channelStorm.law
      (fun ω => (D ω).channelStorm) P := by
    rw [ep.channelStorm_rate, ep.channelStorm_law]; exact episodeProcess_channelStorm hD
  let S_mct : Set (Part H R) := ({.hostPaused i, .mediumStorm i} : Set (Part H R))
    ∪ (if h : i = m.sender then ∅ else {.split (pairOf i m.sender h)})
  have _ : Countable S_mct := by
    have h1 : ({.hostPaused i, .mediumStorm i} : Set (Part H R)).Countable :=
      ((Set.finite_singleton _).insert _).countable
    have h2 : (if h : i = m.sender then (∅ : Set (Part H R))
        else {.split (pairOf i m.sender h)}).Countable := by
      split_ifs; exact Set.countable_empty; exact Set.countable_singleton _
    exact (h1.union h2).to_subtype
  have hhp : Part.hostPaused (R := R) i ∈ S_mct := Or.inl (Or.inl rfl)
  have hms : Part.mediumStorm (R := R) i ∈ S_mct := Or.inl (Or.inr rfl)
  have hsp : ∀ h : i ≠ m.sender, Part.split (pairOf i m.sender h) ∈ S_mct := fun h => by
    refine Or.inr ?_; rw [dite_eq_right h]; exact Set.mem_singleton _
  have hdisj_c : Disjoint S_mct {.channelStorm} := by
    rw [Set.disjoint_singleton_right]; rintro (h | h)
    · simp at h
    · split_ifs at h <;> simp at h
  let sbF : ((p : S_mct) → p.1.Val) → ℝ := fun x =>
    backlogM (x ⟨.mediumStorm i, hms⟩) (leavesM (x ⟨.hostPaused i, hhp⟩) s)
  let ctF : ((p : S_mct) → p.1.Val) → Time := fun x =>
    leavesM (x ⟨.hostPaused i, hhp⟩) s + splitOfParts i m.sender S_mct hsp x * f.roundTrip i m.sender
  have hsbF_m : Measurable sbF :=
    measurable_backlogM_comp (measurable_pi_apply _)
      (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)
  have hctF_m : Measurable ctF :=
    (measurable_leavesM_comp (measurable_pi_apply _) measurable_const).add
      ((measurable_splitOfParts i m.sender S_mct hsp).mul measurable_const)
  have hpi : AEMeasurable (fun ω (p : S_mct) => (D ω).part (refOrientation H) p.1) P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD (refOrientation H) p.1
  have hsb_eq : ∀ ω, sbF (fun p => (D ω).part (refOrientation H) p.1)
      = backlogM ((D ω).mediumStorm i) ((D ω).leaves i s) := fun ω => by
    dsimp only [sbF]; rw [shaped_leaves_eq_M (hD.shaped ω) i s]; rfl
  have hct_eq : ∀ ω, ctF (fun p => (D ω).part (refOrientation H) p.1)
      = (D ω).channelTime f i s := fun ω => by
    dsimp only [ctF, Draw.channelTime]
    rw [shaped_leaves_eq_M (hD.shaped ω) i s,
      splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]; rfl
  have hsb_aem : AEMeasurable (fun ω => backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)) P :=
    (hsbF_m.comp_aemeasurable hpi).congr (ae_of_all _ hsb_eq)
  have hct_aem : AEMeasurable (fun ω => (D ω).channelTime f i s) P :=
    (hctF_m.comp_aemeasurable hpi).congr (ae_of_all _ hct_eq)
  have hind_mc : IndepFun (fun ω => (backlogM ((D ω).mediumStorm i) ((D ω).leaves i s),
        (D ω).channelTime f i s)) (fun ω => (D ω).channelStorm) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H) hdisj_c
      (φ₁ := fun x => (sbF x, ctF x))
      (φ₂ := fun x => (x ⟨.channelStorm, rfl⟩ : Time → ℝ))
      (hsbF_m.prodMk hctF_m) (measurable_pi_apply _)).congr
      (ae_of_all _ fun ω => Prod.ext (hsb_eq ω) (hct_eq ω)) (ae_of_all _ fun _ => rfl)
  have hPc_le : P {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)}
      ≤ ENNReal.ofReal ep.channelStorm.load := by
    have heq := measure_inter_backlogM_gt_eq hXc hD.channelStorm_law.aemeasurable_path
      hsb_aem hct_aem hind_mc MeasurableSet.univ 0
    simp only [Set.mem_univ, Set.ofPred_true, Set.univ_inter, measure_univ, one_mul] at heq
    rw [heq]; exact ep.channelStorm_valid.measure_pos_le hXc 0
  have hPmc_le : P ({ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
        ∩ {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)})
      ≤ ENNReal.ofReal (ep.mediumStorm.load * ep.channelStorm.load) := by
    have heq := measure_inter_backlogM_gt_eq hXc hD.channelStorm_law.aemeasurable_path
      hsb_aem hct_aem hind_mc (measurableSet_Ioi (a := (0 : ℝ))) 0
    have hset_eq : {ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
          ∩ {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)}
        = {ω | backlogM ((D ω).mediumStorm i) ((D ω).leaves i s) ∈ Set.Ioi 0}
          ∩ {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)} := rfl
    rw [hset_eq, heq, ENNReal.ofReal_mul ep.mediumStorm_valid.load_nonneg]
    exact mul_le_mul' hPm_le (ep.channelStorm_valid.measure_pos_le hXc 0)
  exact ⟨hPm_le, hPc_le, hPmc_le⟩

/-- **4-regime storm-conditioned product-MGF tail bound on `fourJitterSum`**. -/
theorem measure_fourJitterSum_gt_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) (jr : JitterExpRates m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) (s : Time) (q : ℕ)
    {θ₀₀ θ₁₀ θ₀₁ θ₁₁ B : ℝ} (hB : 0 ≤ B)
    (h00 : 0 < θ₀₀ ∧ θ₀₀ < jr.txRate ∧ θ₀₀ < jr.ownRate ∧ θ₀₀ < jr.pktRate ∧ θ₀₀ < jr.rxRate)
    (h10 : 0 < f.stormJitterFactor i j → 0 < θ₁₀ ∧ θ₁₀ < jr.txRate
      ∧ (1 + f.stormJitterFactor i j) * θ₁₀ < jr.ownRate ∧ θ₁₀ < jr.pktRate ∧ θ₁₀ < jr.rxRate)
    (h01 : 0 < f.channelJitterFactor i j → 0 < θ₀₁ ∧ θ₀₁ < jr.txRate
      ∧ (1 + f.channelJitterFactor i j) * θ₀₁ < jr.ownRate ∧ θ₀₁ < jr.pktRate ∧ θ₀₁ < jr.rxRate)
    (h11 : 0 < f.stormJitterFactor i j ∧ 0 < f.channelJitterFactor i j → 0 < θ₁₁ ∧ θ₁₁ < jr.txRate
      ∧ (1 + f.stormJitterFactor i j + f.channelJitterFactor i j) * θ₁₁ < jr.ownRate
      ∧ θ₁₁ < jr.pktRate ∧ θ₁₁ < jr.rxRate) :
    P {ω | B < fourJitterSum f (D ω) i j s q}
      ≤ ENNReal.ofReal (fourJitterMgfBound f ep jr E θ₀₀ θ₁₀ θ₀₁ θ₁₁ B) := by
  have _ := hD.prob
  let o := refOrientation H
  set sf := f.stormJitterFactor i j
  set cf := f.channelJitterFactor i j
  have hsf0 : 0 ≤ sf := f.stormJitterFactor_nonneg i j
  have hcf0 : 0 ≤ cf := f.channelJitterFactor_nonneg i j
  have _ := stormScaleParts_countable m i
  have hhp_st : Part.hostPaused (R := R) i ∈ stormScaleParts m i := Or.inl (by simp)
  have hms_st : Part.mediumStorm (R := R) i ∈ stormScaleParts m i := Or.inl (by simp)
  have hcs_st : Part.channelStorm (H := H) (R := R) ∈ stormScaleParts m i := Or.inl (by simp)
  let lvOf : ((p : stormScaleParts m i) → p.1.Val) → Time := fun x =>
    leavesM (x ⟨.hostPaused i, hhp_st⟩) s
  let ctOf : ((p : stormScaleParts m i) → p.1.Val) → Time := fun x =>
    lvOf x + splitOfParts i m.sender (stormScaleParts m i)
      (mem_stormScaleParts_split_sender m i) x * f.roundTrip i m.sender
  let sbOf : ((p : stormScaleParts m i) → p.1.Val) → ℝ := fun x =>
    backlogM (x ⟨.mediumStorm i, hms_st⟩) (lvOf x)
  let chOf : ((p : stormScaleParts m i) → p.1.Val) → ℝ := fun x =>
    backlogM (x ⟨.channelStorm, hcs_st⟩) (ctOf x)
  have hlvOf_m : Measurable lvOf :=
    measurable_leavesM_comp (measurable_pi_apply _) measurable_const
  have hctOf_m : Measurable ctOf :=
    hlvOf_m.add ((measurable_splitOfParts i m.sender _ _).mul measurable_const)
  have hsbOf_m : Measurable sbOf := measurable_backlogM_comp (measurable_pi_apply _) hlvOf_m
  have hchOf_m : Measurable chOf := measurable_backlogM_comp (measurable_pi_apply _) hctOf_m
  have hsb_eq : ∀ ω, sbOf (fun p => (D ω).part o p.1)
      = GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s) := fun ω => by
    dsimp only [sbOf, lvOf, o]
    rw [shaped_leaves_eq_M (hD.shaped ω) i s,
      backlog_eq_backlogM ((hD.shaped ω).mediumStorm_monotone i)
        ((hD.shaped ω).mediumStorm_right i)]; rfl
  have hch_eq : ∀ ω, chOf (fun p => (D ω).part o p.1)
      = GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s) := fun ω => by
    dsimp only [chOf, ctOf, lvOf, Draw.channelTime, o]
    rw [shaped_leaves_eq_M (hD.shaped ω) i s,
      splitOfParts_eq i m.sender (D ω) (hD.split_swap ω),
      backlog_eq_backlogM (hD.shaped ω).channelStorm_monotone (hD.shaped ω).channelStorm_right]; rfl
  obtain ⟨hPm_le, hPc_le, hPmc_le⟩ := eval_measure_storm_loads hD ep s
  -- Case-split on whether `sf > 0` and/or `cf > 0`.
  have hA00_m : MeasurableSet {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} := by
    have hm1 : MeasurableSet {x | 0 < sf ∧ 0 < sbOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hsbOf_m)
    have hm2 : MeasurableSet {x | 0 < cf ∧ 0 < chOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hchOf_m)
    exact hm1.compl.inter hm2.compl
  have hA10_m : MeasurableSet {x | (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} := by
    have hm1 : MeasurableSet {x | 0 < sf ∧ 0 < sbOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hsbOf_m)
    have hm2 : MeasurableSet {x | 0 < cf ∧ 0 < chOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hchOf_m)
    exact hm1.inter hm2.compl
  have hA01_m : MeasurableSet {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} := by
    have hm1 : MeasurableSet {x | 0 < sf ∧ 0 < sbOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hsbOf_m)
    have hm2 : MeasurableSet {x | 0 < cf ∧ 0 < chOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hchOf_m)
    exact hm1.compl.inter hm2
  have hA11_m : MeasurableSet {x | (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} := by
    have hm1 : MeasurableSet {x | 0 < sf ∧ 0 < sbOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hsbOf_m)
    have hm2 : MeasurableSet {x | 0 < cf ∧ 0 < chOf x} :=
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const hchOf_m)
    exact hm1.inter hm2
  let proj : Ω → (p : stormScaleParts m i) → p.1.Val := fun ω p => (D ω).part o p.1
  let J : Set Ω := {ω | B < fourJitterSum f (D ω) i j s q}
  have hcov : J ⊆ (proj ⁻¹' {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ∪ (proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ∪ (proj ⁻¹' {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ∪ (proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} ∩ J) := by
    intro ω hJ
    by_cases h1 : 0 < sf ∧ 0 < sbOf (proj ω) <;> by_cases h2 : 0 < cf ∧ 0 < chOf (proj ω)
    · exact Or.inr ⟨⟨h1, h2⟩, hJ⟩
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, hJ⟩))
    · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hJ⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, h2⟩, hJ⟩))
  have hb00 : P (proj ⁻¹' {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ≤ ENNReal.ofReal (jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate 1 θ₀₀ E B) := by
    refine (measure_inter_fourJitterSum_gt_le hD jr hE s q le_rfl h00.1 hB h00.2.1
      (by linarith [h00.2.2.1]) h00.2.2.2.1 h00.2.2.2.2 hA00_m ?_).trans ?_
    · intro ω ⟨hn1, hn2⟩
      rw [hsb_eq ω] at hn1; rw [hch_eq ω] at hn2
      have h1' : (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
          then sf else 0) = 0 := by
        split_ifs with h
        · exact le_antisymm (not_lt.mp fun hs => hn1 ⟨hs, h⟩) hsf0
        · rfl
      have h2' : (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
          then cf else 0) = 0 := by
        split_ifs with h
        · exact le_antisymm (not_lt.mp fun hc => hn2 ⟨hc, h⟩) hcf0
        · rfl
      change 1 + (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
          then sf else 0)
        + (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
          then cf else 0) ≤ 1
      rw [h1', h2']; linarith
    · exact (mul_le_mul' prob_le_one le_rfl).trans_eq (one_mul _)
  have hb10 : P (proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ≤ ENNReal.ofReal (if 0 < sf then ep.mediumStorm.load
          * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + sf) θ₁₀ E B else 0) := by
    by_cases hsf : 0 < sf
    · rw [ite_eq_left hsf]
      have hh := h10 hsf
      refine (measure_inter_fourJitterSum_gt_le hD jr hE s q (by linarith) hh.1 hB hh.2.1
        hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 hA10_m ?_).trans ?_
      · intro ω ⟨_, hn2⟩
        rw [hch_eq ω] at hn2
        have h2' : (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
            then cf else 0) = 0 := by
          split_ifs with h
          · exact le_antisymm (not_lt.mp fun hc => hn2 ⟨hc, h⟩) hcf0
          · rfl
        change 1 + (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
            then sf else 0)
          + (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
            then cf else 0) ≤ 1 + sf
        rw [h2']; split_ifs <;> linarith
      · rw [ENNReal.ofReal_mul ep.mediumStorm_valid.load_nonneg]
        refine mul_le_mul' ?_ le_rfl
        calc P (proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)})
            ≤ P {ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)} :=
              measure_mono fun ω ⟨⟨_, hsb⟩, _⟩ => by
                change 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)
                rw [← backlog_eq_backlogM ((hD.shaped ω).mediumStorm_monotone i)
                  ((hD.shaped ω).mediumStorm_right i)]
                rwa [← hsb_eq ω]
          _ ≤ ENNReal.ofReal ep.mediumStorm.load := hPm_le
    · rw [ite_eq_right hsf, ENNReal.ofReal_zero]
      have hempty : proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ ¬ (0 < cf ∧ 0 < chOf x)} ∩ J = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => hsf h
      rw [hempty, measure_empty]
  have hb01 : P (proj ⁻¹' {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ≤ ENNReal.ofReal (if 0 < cf then ep.channelStorm.load
          * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + cf) θ₀₁ E B else 0) := by
    by_cases hcf : 0 < cf
    · rw [ite_eq_left hcf]
      have hh := h01 hcf
      refine (measure_inter_fourJitterSum_gt_le hD jr hE s q (by linarith) hh.1 hB hh.2.1
        hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 hA01_m ?_).trans ?_
      · intro ω ⟨hn1, _⟩
        rw [hsb_eq ω] at hn1
        have h1' : (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
            then sf else 0) = 0 := by
          split_ifs with h
          · exact le_antisymm (not_lt.mp fun hs => hn1 ⟨hs, h⟩) hsf0
          · rfl
        change 1 + (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
            then sf else 0)
          + (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
            then cf else 0) ≤ 1 + cf
        rw [h1']; split_ifs <;> linarith
      · rw [ENNReal.ofReal_mul ep.channelStorm_valid.load_nonneg]
        refine mul_le_mul' ?_ le_rfl
        calc P (proj ⁻¹' {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)})
            ≤ P {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)} :=
              measure_mono fun ω ⟨_, _, hch⟩ => by
                change 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
                rw [← backlog_eq_backlogM (hD.shaped ω).channelStorm_monotone
                  (hD.shaped ω).channelStorm_right]
                rwa [← hch_eq ω]
          _ ≤ ENNReal.ofReal ep.channelStorm.load := hPc_le
    · rw [ite_eq_right hcf, ENNReal.ofReal_zero]
      have hempty : proj ⁻¹' {x | ¬ (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} ∩ J = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, h, _⟩, _⟩ => hcf h
      rw [hempty, measure_empty]
  have hb11 : P (proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} ∩ J)
      ≤ ENNReal.ofReal (if 0 < sf ∧ 0 < cf then (ep.mediumStorm.load * ep.channelStorm.load)
          * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + sf + cf) θ₁₁ E B
        else 0) := by
    by_cases hsc : 0 < sf ∧ 0 < cf
    · rw [ite_eq_left hsc]
      have hh := h11 hsc
      refine (measure_inter_fourJitterSum_gt_le hD jr hE s q (by linarith) hh.1 hB hh.2.1
        hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 hA11_m ?_).trans ?_
      · intro ω _
        change 1 + (if 0 < GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
            then sf else 0)
          + (if 0 < GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s)
            then cf else 0) ≤ 1 + sf + cf
        split_ifs <;> linarith
      · rw [ENNReal.ofReal_mul (mul_nonneg ep.mediumStorm_valid.load_nonneg
          ep.channelStorm_valid.load_nonneg)]
        refine mul_le_mul' ?_ le_rfl
        calc P (proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)})
            ≤ P ({ω | 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)}
                ∩ {ω | 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)}) :=
              measure_mono fun ω ⟨⟨_, hsb⟩, _, hch⟩ => ⟨by
                change 0 < backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)
                rw [← backlog_eq_backlogM ((hD.shaped ω).mediumStorm_monotone i)
                  ((hD.shaped ω).mediumStorm_right i)]
                rwa [← hsb_eq ω], by
                change 0 < backlogM (D ω).channelStorm ((D ω).channelTime f i s)
                rw [← backlog_eq_backlogM (hD.shaped ω).channelStorm_monotone
                  (hD.shaped ω).channelStorm_right]
                rwa [← hch_eq ω]⟩
          _ ≤ ENNReal.ofReal (ep.mediumStorm.load * ep.channelStorm.load) := hPmc_le
    · rw [ite_eq_right hsc, ENNReal.ofReal_zero]
      have hempty : proj ⁻¹' {x | (0 < sf ∧ 0 < sbOf x) ∧ (0 < cf ∧ 0 < chOf x)} ∩ J = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨⟨⟨h1, _⟩, h2, _⟩, _⟩ => hsc ⟨h1, h2⟩
      rw [hempty, measure_empty]
  have hn00 : 0 ≤ jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate 1 θ₀₀ E B :=
    jitterMgfRegime_nonneg hE h00.1 hB h00.2.1 (by linarith [h00.2.2.1]) h00.2.2.2.1 h00.2.2.2.2
      jr.own_pos.le
  have hn10 : 0 ≤ (if 0 < sf then ep.mediumStorm.load
      * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + sf) θ₁₀ E B else 0) := by
    split_ifs with hsf
    · have hh := h10 hsf
      exact mul_nonneg ep.mediumStorm_valid.load_nonneg
        (jitterMgfRegime_nonneg hE hh.1 hB hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 jr.own_pos.le)
    · exact le_rfl
  have hn01 : 0 ≤ (if 0 < cf then ep.channelStorm.load
      * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + cf) θ₀₁ E B else 0) := by
    split_ifs with hcf
    · have hh := h01 hcf
      exact mul_nonneg ep.channelStorm_valid.load_nonneg
        (jitterMgfRegime_nonneg hE hh.1 hB hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 jr.own_pos.le)
    · exact le_rfl
  have hn11 : 0 ≤ (if 0 < sf ∧ 0 < cf then (ep.mediumStorm.load * ep.channelStorm.load)
      * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate (1 + sf + cf) θ₁₁ E B
      else 0) := by
    split_ifs with hsc
    · have hh := h11 hsc
      exact mul_nonneg (mul_nonneg ep.mediumStorm_valid.load_nonneg
          ep.channelStorm_valid.load_nonneg)
        (jitterMgfRegime_nonneg hE hh.1 hB hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 jr.own_pos.le)
    · exact le_rfl
  refine (measure_mono hcov).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine ((add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hb00 hb10)) hb01)) hb11)).trans_eq ?_
  unfold fourJitterMgfBound; dsimp only
  rw [← ENNReal.ofReal_add hn00 hn10, ← ENNReal.ofReal_add (add_nonneg hn00 hn10) hn01,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hn00 hn10) hn01) hn11]

/-- **Abel DP release-backlog tail bound** on a uniform grid `k ↦ k * h` (`k : Fin (M + 1)`):
given antitone upper bounds `u₁` on `hostTx` and `v₂` on `linkPause`, bounds
`P(k * h < d.released i j s - s) ≤ ofReal (abelConvAt u₁ v₂ k)`. -/
theorem streaming_released_sub_gt_abel_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (ep : DelayEpisodeSpecs m f i j) {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (s : Time) {u₁ v₂ : Fin (M + 1) → ℝ}
    (hu₁0 : ∀ k, 0 ≤ u₁ k) (hv₂0 : ∀ k, 0 ≤ v₂ k) (hv₂1 : ∀ k, v₂ k ≤ 1) (hv₂A : Antitone v₂)
    (hu₁ : ∀ k : Fin (M + 1), min ep.hostTx.load (ep.hostTx.longer E ((k.val : ℝ) * h)) ≤ u₁ k)
    (hv₂ : ∀ k : Fin (M + 1), scaledLonger 1 ep.linkPause E ((k.val : ℝ) * h) ≤ v₂ k)
    (n : Fin (M + 1)) :
    P {ω | (n.val : ℝ) * h < (D ω).released i j s - s} ≤ ENNReal.ofReal (abelConvAt u₁ v₂ n) := by
  have _ := hD.prob
  have hX1 : EpisodeProcess ep.hostTx.rate ep.hostTx.law (fun ω => (D ω).hostPaused i) P := by
    rw [ep.hostTx_rate, ep.hostTx_law]; exact episodeProcess_hostPaused hD i
  have hX2 : EpisodeProcess ep.linkPause.rate ep.linkPause.law
      (fun ω => (D ω).linkPaused i j) P := by
    rw [ep.linkPause_rate, ep.linkPause_law]; exact episodeProcess_linkPaused hD i j
  have hU_aem : AEMeasurable (fun ω => backlogM ((D ω).hostPaused i) s) P :=
    hX1.aemeasurable_backlogM s
  have hτ_aem : AEMeasurable (fun ω => leavesM ((D ω).hostPaused i) s) P :=
    (measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path
  have hind : IndepFun (fun ω => (backlogM ((D ω).hostPaused i) s,
      leavesM ((D ω).hostPaused i) s)) (fun ω => (D ω).linkPaused i j) P :=
    indepFun_parts_of_disjoint hD (refOrientation H)
      (by simp : Disjoint ({Part.hostPaused (R := R) i} : Set (Part H R)) {.linkPaused i j})
      (φ₁ := fun x => (backlogM (x ⟨.hostPaused i, by simp⟩) s,
        leavesM (x ⟨.hostPaused i, by simp⟩) s))
      (φ₂ := fun x => (x ⟨.linkPaused i j, by simp⟩ : Time → ℝ))
      ((measurable_backlogM_comp (measurable_pi_apply _) measurable_const).prodMk
        (measurable_leavesM_comp (measurable_pi_apply _) measurable_const))
      (measurable_pi_apply _)
  have hU_le : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < backlogM ((D ω).hostPaused i) s}
      ≤ ENNReal.ofReal (u₁ k) := fun k => by
    have hk : 0 ≤ (k.val : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
    refine (le_trans ?_ (ENNReal.ofReal_le_ofReal (hu₁ k)))
    rw [ENNReal.ofReal_min]
    refine le_min ?_ (ep.hostTx_valid.measure_gt_le hE hX1 s hk)
    exact (measure_mono fun ω hω => lt_of_le_of_lt hk hω).trans
      (ep.hostTx_valid.measure_pos_le hX1 s)
  have heq : {ω | (n.val : ℝ) * h < (D ω).released i j s - s}
      = {ω | (n.val : ℝ) * h < backlogM ((D ω).hostPaused i) s
          + 1 * backlogM ((D ω).linkPaused i j) (leavesM ((D ω).hostPaused i) s)} := by
    ext ω
    have hrel := shaped_released_eq_M (hD.shaped ω) i j s
    simp only [Set.mem_ofPred_eq, one_mul]
    rw [hrel]; unfold releasedM leavesM; constructor <;> intro h <;> linarith
  rw [heq]
  exact measure_add_scaled_backlogM_gt_le_abel hh zero_le_one ep.linkPause_valid hE hX2
    (hD.linkPaused_law i j).aemeasurable_path hU_aem hτ_aem hind hu₁0 hv₂0 hv₂1 hv₂A hU_le hv₂ n

/-- **5-stage Abel DP convolution + 4-regime product-MGF bound on `observedDelayExceeds`**:
uses explicit certificate arrays `u₁, u₂, u₃, u₄, u₅` (rounded rationals) on the uniform grid
`k ↦ k * h` (`M * h = B_ep`), avoiding nested rational denominator blowup in `norm_num`. -/
theorem streaming_observed_delay_abel_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hij : i ≠ j)
    (ep : DelayEpisodeSpecs m f i j) (jr : JitterExpRates m f i j) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {M : ℕ} {h B_jit Δ : ℝ}
    (hh : 0 ≤ h) (hBjit : 0 ≤ B_jit) (hsum : (M : ℝ) * h + B_jit + f.roundTrip i j ≤ Δ)
    (s : Time) (q : ℕ)
    {u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ : Fin (M + 1) → ℝ} {q_ep q_jit : ℝ}
    (hu₁0 : ∀ k, 0 ≤ u₁ k) (hv₂0 : ∀ k, 0 ≤ v₂ k) (hv₂1 : ∀ k, v₂ k ≤ 1) (hv₂A : Antitone v₂)
    (hu₂0 : ∀ k, 0 ≤ u₂ k) (hv₃0 : ∀ k, 0 ≤ v₃ k) (hv₃1 : ∀ k, v₃ k ≤ 1) (hv₃A : Antitone v₃)
    (hu₃0 : ∀ k, 0 ≤ u₃ k) (hv₄0 : ∀ k, 0 ≤ v₄ k) (hv₄1 : ∀ k, v₄ k ≤ 1) (hv₄A : Antitone v₄)
    (hu₄0 : ∀ k, 0 ≤ u₄ k) (hv₅0 : ∀ k, 0 ≤ v₅ k) (hv₅1 : ∀ k, v₅ k ≤ 1) (hv₅A : Antitone v₅)
    (hqep0 : 0 ≤ q_ep) (hqjit0 : 0 ≤ q_jit)
    (hu₁ : ∀ k, min ep.hostTx.load (ep.hostTx.longer E ((k.val : ℝ) * h)) ≤ u₁ k)
    (hv₂ : ∀ k, scaledLonger 1 ep.linkPause E ((k.val : ℝ) * h) ≤ v₂ k)
    (hstep2 : ∀ k, abelConvAt u₁ v₂ k ≤ u₂ k)
    (hv₃ : ∀ k, scaledLonger (f.stormCoupling i j) ep.mediumStorm E ((k.val : ℝ) * h) ≤ v₃ k)
    (hstep3 : ∀ k, abelConvAt u₂ v₃ k ≤ u₃ k)
    (hv₄ : ∀ k, scaledLonger (f.channelCoupling i j) ep.channelStorm E ((k.val : ℝ) * h) ≤ v₄ k)
    (hstep4 : ∀ k, abelConvAt u₃ v₄ k ≤ u₄ k)
    (hv₅ : ∀ k, scaledLonger 1 ep.hostRx E ((k.val : ℝ) * h) ≤ v₅ k)
    (hstep5 : abelConvAt u₄ v₅ (Fin.last M) ≤ q_ep)
    {θ₀₀ θ₁₀ θ₀₁ θ₁₁ : ℝ}
    (h00 : 0 < θ₀₀ ∧ θ₀₀ < jr.txRate ∧ θ₀₀ < jr.ownRate ∧ θ₀₀ < jr.pktRate ∧ θ₀₀ < jr.rxRate)
    (h10 : 0 < f.stormJitterFactor i j → 0 < θ₁₀ ∧ θ₁₀ < jr.txRate
      ∧ (1 + f.stormJitterFactor i j) * θ₁₀ < jr.ownRate ∧ θ₁₀ < jr.pktRate ∧ θ₁₀ < jr.rxRate)
    (h01 : 0 < f.channelJitterFactor i j → 0 < θ₀₁ ∧ θ₀₁ < jr.txRate
      ∧ (1 + f.channelJitterFactor i j) * θ₀₁ < jr.ownRate ∧ θ₀₁ < jr.pktRate ∧ θ₀₁ < jr.rxRate)
    (h11 : 0 < f.stormJitterFactor i j ∧ 0 < f.channelJitterFactor i j → 0 < θ₁₁ ∧ θ₁₁ < jr.txRate
      ∧ (1 + f.stormJitterFactor i j + f.channelJitterFactor i j) * θ₁₁ < jr.ownRate
      ∧ θ₁₁ < jr.pktRate ∧ θ₁₁ < jr.rxRate)
    (hjit_le : fourJitterMgfBound f ep jr E θ₀₀ θ₁₀ θ₀₁ θ₁₁ B_jit ≤ q_jit) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ} ≤ ENNReal.ofReal (q_ep + q_jit) := by
  have _ := hD.prob
  let o := refOrientation H
  -- Stage 2: release backlog `U2 ω = (D ω).released i j s - s`.
  let U2 : Ω → ℝ := fun ω => (D ω).released i j s - s
  have hU2_le : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < U2 ω} ≤ ENNReal.ofReal (u₂ k) :=
    fun k => (streaming_released_sub_gt_abel_le hD ep hE hh s hu₁0 hv₂0 hv₂1 hv₂A hu₁ hv₂ k).trans
      (ENNReal.ofReal_le_ofReal (hstep2 k))
  have hU2_aem : AEMeasurable U2 P := by
    have hrel_aem : AEMeasurable (fun ω => (D ω).released i j s) P :=
      ((measurable_releasedM_comp measurable_fst measurable_snd measurable_const).comp_aemeasurable
        ((hD.hostPaused_law i).aemeasurable_path.prodMk
          (hD.linkPaused_law i j).aemeasurable_path)).congr
        (ae_of_all _ fun ω => (shaped_released_eq_M (hD.shaped ω) i j s).symm)
    exact hrel_aem.sub aemeasurable_const
  have hlv_aem : AEMeasurable (fun ω => (D ω).leaves i s) P :=
    ((measurable_leavesM_comp measurable_id measurable_const).comp_aemeasurable
      (hD.hostPaused_law i).aemeasurable_path).congr
      (ae_of_all _ fun ω => (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
  -- Stage 3: `U3 ω = U2 ω + sc * backlogM (mediumStorm i) (leaves i s)`.
  let U3 : Ω → ℝ := fun ω =>
    U2 ω + f.stormCoupling i j * backlogM ((D ω).mediumStorm i) ((D ω).leaves i s)
  have hX3 : EpisodeProcess ep.mediumStorm.rate ep.mediumStorm.law
      (fun ω => (D ω).mediumStorm i) P := by
    rw [ep.mediumStorm_rate, ep.mediumStorm_law]; exact episodeProcess_mediumStorm hD i
  have hU3_le : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < U3 ω} ≤ ENNReal.ofReal (u₃ k) := by
    have hind3 : IndepFun (fun ω => (U2 ω, (D ω).leaves i s)) (fun ω => (D ω).mediumStorm i) P :=
      (indepFun_parts_of_disjoint hD o
        (by rw [Set.disjoint_singleton_right]; simp :
          Disjoint ({.hostPaused i, .linkPaused i j} : Set (Part H R)) {.mediumStorm i})
        (φ₁ := fun x => (releasedM (x ⟨.hostPaused i, by simp⟩) (x ⟨.linkPaused i j, by simp⟩) s
          - s, leavesM (x ⟨.hostPaused i, by simp⟩) s))
        (φ₂ := fun x => (x ⟨.mediumStorm i, by simp⟩ : Time → ℝ))
        (((measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
            measurable_const).sub measurable_const).prodMk
          (measurable_leavesM_comp (measurable_pi_apply _) measurable_const))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext (by
          dsimp only [U2, o]; rw [shaped_released_eq_M (hD.shaped ω) i j s]; rfl)
          (shaped_leaves_eq_M (hD.shaped ω) i s).symm)
        (ae_of_all _ fun _ => rfl)
    exact fun k => (measure_add_scaled_backlogM_gt_le_abel hh (f.stormCoupling_nonneg i j)
      ep.mediumStorm_valid hE hX3 (hD.mediumStorm_law i).aemeasurable_path hU2_aem hlv_aem hind3
      hu₂0 hv₃0 hv₃1 hv₃A hU2_le hv₃ k).trans (ENNReal.ofReal_le_ofReal (hstep3 k))
  -- Stage 4: `U4 ω = U3 ω + cc * backlogM channelStorm (channelTime f i s)`.
  let U4 : Ω → ℝ := fun ω =>
    U3 ω + f.channelCoupling i j * backlogM (D ω).channelStorm ((D ω).channelTime f i s)
  have hX4 : EpisodeProcess ep.channelStorm.rate ep.channelStorm.law
      (fun ω => (D ω).channelStorm) P := by
    rw [ep.channelStorm_rate, ep.channelStorm_law]; exact episodeProcess_channelStorm hD
  let S3p : Set (Part H R) := ({.hostPaused i, .linkPaused i j, .mediumStorm i} : Set (Part H R))
    ∪ (if h : i = m.sender then ∅ else {.split (pairOf i m.sender h)})
  have _ : Countable S3p := by
    have h1 : ({.hostPaused i, .linkPaused i j, .mediumStorm i} : Set (Part H R)).Countable :=
      (((Set.finite_singleton _).insert _).insert _).countable
    have h2 : (if h : i = m.sender then (∅ : Set (Part H R))
        else {.split (pairOf i m.sender h)}).Countable := by
      split_ifs; exact Set.countable_empty; exact Set.countable_singleton _
    exact (h1.union h2).to_subtype
  have hS3_sp : ∀ h : i ≠ m.sender, Part.split (pairOf i m.sender h) ∈ S3p := fun h => by
    refine Or.inr ?_; rw [dite_eq_right h]; exact Set.mem_singleton _
  have hU3_aem : AEMeasurable U3 P :=
    hU2_aem.add (((measurable_backlogM_comp measurable_fst measurable_snd).comp_aemeasurable
      ((hD.mediumStorm_law i).aemeasurable_path.prodMk hlv_aem)).const_mul _)
  have hct_aem : AEMeasurable (fun ω => (D ω).channelTime f i s) P := by
    let ctF : ((p : S3p) → p.1.Val) → Time := fun x =>
      leavesM (x ⟨.hostPaused i, Or.inl (by simp)⟩) s
        + splitOfParts i m.sender S3p hS3_sp x * f.roundTrip i m.sender
    have hctF_m : Measurable ctF :=
      (measurable_leavesM_comp (measurable_pi_apply _) measurable_const).add
        ((measurable_splitOfParts i m.sender S3p hS3_sp).mul measurable_const)
    exact (hctF_m.comp_aemeasurable (aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1)).congr
      (ae_of_all _ fun ω => by
        dsimp only [Function.comp_apply, ctF, Draw.channelTime, o]
        rw [shaped_leaves_eq_M (hD.shaped ω) i s,
          splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]; rfl)
  have hU4_le : ∀ k : Fin (M + 1), P {ω | (k.val : ℝ) * h < U4 ω} ≤ ENNReal.ofReal (u₄ k) := by
    have hdisj4 : Disjoint S3p {.channelStorm} := by
      rw [Set.disjoint_singleton_right]; rintro (h | h)
      · simp at h
      · split_ifs at h <;> simp at h
    have hind4 : IndepFun (fun ω => (U3 ω, (D ω).channelTime f i s))
        (fun ω => (D ω).channelStorm) P :=
      (indepFun_parts_of_disjoint hD o hdisj4
        (φ₁ := fun x => (
          (releasedM (x ⟨.hostPaused i, Or.inl (by simp)⟩)
              (x ⟨.linkPaused i j, Or.inl (by simp)⟩) s - s)
            + f.stormCoupling i j * backlogM (x ⟨.mediumStorm i, Or.inl (by simp)⟩)
                (leavesM (x ⟨.hostPaused i, Or.inl (by simp)⟩) s),
          leavesM (x ⟨.hostPaused i, Or.inl (by simp)⟩) s
            + splitOfParts i m.sender S3p hS3_sp x * f.roundTrip i m.sender))
        (φ₂ := fun x => (x ⟨.channelStorm, by simp⟩ : Time → ℝ))
        ((((measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
            measurable_const).sub measurable_const).add
          (measurable_const.mul (measurable_backlogM_comp (measurable_pi_apply _)
            (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)))).prodMk
          ((measurable_leavesM_comp (measurable_pi_apply _) measurable_const).add
            ((measurable_splitOfParts i m.sender S3p hS3_sp).mul measurable_const)))
        (measurable_pi_apply _)).congr
        (ae_of_all _ fun ω => Prod.ext (by
          dsimp only [U3, U2, o]
          rw [shaped_released_eq_M (hD.shaped ω) i j s, shaped_leaves_eq_M (hD.shaped ω) i s]; rfl)
          (by
            dsimp only [Draw.channelTime, o]
            rw [shaped_leaves_eq_M (hD.shaped ω) i s,
              splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]; rfl))
        (ae_of_all _ fun _ => rfl)
    exact fun k => (measure_add_scaled_backlogM_gt_le_abel hh (f.channelCoupling_nonneg i j)
      ep.channelStorm_valid hE hX4 hD.channelStorm_law.aemeasurable_path hU3_aem hct_aem hind4
      hu₃0 hv₄0 hv₄1 hv₄A hU3_le hv₄ k).trans (ENNReal.ofReal_le_ofReal (hstep4 k))
  -- Stage 5: `U5 ω = U4 ω + 1 * backlogM (hostPaused j) (reaches f i j s q)`.
  have hX5 : EpisodeProcess ep.hostRx.rate ep.hostRx.law (fun ω => (D ω).hostPaused j) P := by
    rw [ep.hostRx_rate, ep.hostRx_law]; exact episodeProcess_hostPaused hD j
  have _ := reachesParts_countable m i j
  let S4 := reachesParts m i j
  have hS4_hp : Part.hostPaused (R := R) i ∈ S4 :=
    Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp)))
  have hS4_lp : Part.linkPaused (R := R) i j ∈ S4 :=
    Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp)))
  have hS4_ms : Part.mediumStorm (R := R) i ∈ S4 := Or.inl (Or.inl (Or.inr (by simp)))
  have hS4_cs : Part.channelStorm (H := H) (R := R) ∈ S4 := Or.inl (Or.inl (Or.inr (by simp)))
  let u4Of : ((p : S4) → p.1.Val) → ℝ := fun x =>
    (releasedM (x ⟨.hostPaused i, hS4_hp⟩) (x ⟨.linkPaused i j, hS4_lp⟩) s - s)
      + f.stormCoupling i j * backlogM (x ⟨.mediumStorm i, hS4_ms⟩)
          (leavesM (x ⟨.hostPaused i, hS4_hp⟩) s)
      + f.channelCoupling i j * backlogM (x ⟨.channelStorm, hS4_cs⟩)
          (leavesM (x ⟨.hostPaused i, hS4_hp⟩) s
            + splitOfParts i m.sender S4 (mem_reachesParts_split_sender m i j) x
              * f.roundTrip i m.sender)
  have hu4Of_m : Measurable u4Of :=
    (((measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
        measurable_const).sub measurable_const).add
      (measurable_const.mul (measurable_backlogM_comp (measurable_pi_apply _)
        (measurable_leavesM_comp (measurable_pi_apply _) measurable_const)))).add
      (measurable_const.mul (measurable_backlogM_comp (measurable_pi_apply _)
        ((measurable_leavesM_comp (measurable_pi_apply _) measurable_const).add
          ((measurable_splitOfParts i m.sender S4 (mem_reachesParts_split_sender m i j)).mul
            measurable_const))))
  have hu4_eq : ∀ ω, u4Of (fun p => (D ω).part o p.1) = U4 ω := fun ω => by
    dsimp only [u4Of, U4, U3, U2, Draw.channelTime, o]
    rw [shaped_released_eq_M (hD.shaped ω) i j s, shaped_leaves_eq_M (hD.shaped ω) i s,
      splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]; rfl
  have hpi4 : AEMeasurable (fun ω (p : S4) => (D ω).part o p.1) P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD o p.1
  have hU4_aem : AEMeasurable U4 P := (hu4Of_m.comp_aemeasurable hpi4).congr (ae_of_all _ hu4_eq)
  have hreach_aem : AEMeasurable (fun ω => (D ω).reaches f i j s q) P :=
    ((measurable_reachesOfParts f i j s q).comp_aemeasurable hpi4).congr
      (ae_of_all _ fun ω => reachesOfParts_eq f i j s q (hD.shaped ω))
  have hind5 : IndepFun (fun ω => (U4 ω, (D ω).reaches f i j s q))
      (fun ω => (D ω).hostPaused j) P :=
    (indepFun_parts_of_disjoint hD o (disjoint_reachesParts_hostPaused m hij)
      (φ₁ := fun x => (u4Of x, reachesOfParts f i j s q x))
      (φ₂ := fun x => (x ⟨.hostPaused j, by simp⟩ : Time → ℝ))
      (hu4Of_m.prodMk (measurable_reachesOfParts f i j s q))
      (measurable_pi_apply _)).congr
      (ae_of_all _ fun ω => Prod.ext (hu4_eq ω) (reachesOfParts_eq f i j s q (hD.shaped ω)))
      (ae_of_all _ fun _ => rfl)
  have hEp_le : P {ω | (M : ℝ) * h < U4 ω
        + 1 * backlogM ((D ω).hostPaused j) ((D ω).reaches f i j s q)}
      ≤ ENNReal.ofReal q_ep :=
    (measure_add_scaled_backlogM_gt_le_abel hh zero_le_one ep.hostRx_valid hE hX5
      (hD.hostPaused_law j).aemeasurable_path hU4_aem hreach_aem hind5
      hu₄0 hv₅0 hv₅1 hv₅A hU4_le hv₅ (Fin.last M)).trans (ENNReal.ofReal_le_ofReal hstep5)
  have hJit_le : P {ω | B_jit < fourJitterSum f (D ω) i j s q} ≤ ENNReal.ofReal q_jit :=
    (measure_fourJitterSum_gt_le hD ep jr hE s q hBjit h00 h10 h01 h11).trans
      (ENNReal.ofReal_le_ofReal hjit_le)
  have hcov : {ω | observedDelayExceeds f (D ω) i j s q Δ}
      ⊆ {ω | (M : ℝ) * h < U4 ω + 1 * backlogM ((D ω).hostPaused j) ((D ω).reaches f i j s q)}
        ∪ {ω | B_jit < fourJitterSum f (D ω) i j s q} := by
    intro ω hω
    change Δ < (D ω).observed f i j s q - s at hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, one_mul] at hnot
    rcases hnot with ⟨h1, h2⟩
    have hd := hD.shaped ω
    have hobs := observed_sub_eq_reaches_add f (D ω) i j s q
    have hdec := reaches_sub_eq_decomp f (D ω) i j s q
    dsimp only at hdec
    rw [backlog_eq_backlogM (hd.hostPaused_monotone j) (hd.hostPaused_right j)] at hobs
    have hsp : (D ω).split i j * f.roundTrip i j ≤ f.roundTrip i j := by
      nlinarith [(hd.split_mem i j).2, f.roundTrip_pos i j]
    have hU4_eq' : U4 ω = ((D ω).released i j s - s)
        + f.stormCoupling i j * GenerativeWorld.backlog ((D ω).mediumStorm i) ((D ω).leaves i s)
        + f.channelCoupling i j
            * GenerativeWorld.backlog (D ω).channelStorm ((D ω).channelTime f i s) := by
      dsimp only [U4, U3, U2]
      rw [backlog_eq_backlogM (hd.mediumStorm_monotone i) (hd.mediumStorm_right i),
        backlog_eq_backlogM hd.channelStorm_monotone hd.channelStorm_right]
    have hrel_eq : (D ω).released i j s - s
        = GenerativeWorld.backlog ((D ω).hostPaused i) s
          + GenerativeWorld.backlog ((D ω).linkPaused i j) ((D ω).leaves i s) := by
      unfold Draw.released Draw.leaves; ring
    have hobs_sum : (D ω).observed f i j s q - s
        = U4 ω + backlogM ((D ω).hostPaused j) ((D ω).reaches f i j s q)
          + fourJitterSum f (D ω) i j s q + (D ω).split i j * f.roundTrip i j := by
      rw [hobs, hdec, hU4_eq', hrel_eq]
      unfold fourJitterSum; dsimp only; ring
    linarith
  rw [ENNReal.ofReal_add hqep0 hqjit0]
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add hEp_le hJit_le))

end ProductMgfAndAbelDelay

/-! ## Section 1C — Closed-Form Cramér Busy-Period Survival (`epBusyCramer`) -/

section CramerBusyPeriod

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}

/-- Telescoping upper bound on `backlogM x (u + N * h)` when `backlogM x (u + k * h) > h`
for all `k < N` (so no idle gap of length `h` occurs). -/
private theorem eval_backlogM_grid_telescope {x : Time → ℝ} (hmono : Monotone x)
    (hrc : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (u : Time) {h : ℝ} (hh : 0 ≤ h) :
    ∀ N : ℕ, (∀ k < N, h < backlogM x (u + (k : ℝ) * h)) →
      backlogM x (u + (N : ℝ) * h) ≤ backlogM x u + (x (u + (N : ℝ) * h) - x u) - (N : ℝ) * h
  | 0, _ => by simp
  | n + 1, hall => by
    have ih := eval_backlogM_grid_telescope hmono hrc u hh n (fun k hk => hall k (Nat.lt_succ_of_lt hk))
    have hstep := backlogM_add_le hmono hrc (u + (n : ℝ) * h) hh
    have hpos : 0 ≤ backlogM x (u + (n : ℝ) * h) - h := sub_nonneg.mpr (hall n (Nat.lt_succ_self n)).le
    rw [max_eq_right hpos] at hstep
    have hadd : u + ((n + 1 : ℕ) : ℝ) * h = u + (n : ℝ) * h + h := by push_cast; ring
    rw [hadd]
    have hsub : x (u + (n : ℝ) * h + h) - x u
        = (x (u + (n : ℝ) * h + h) - x (u + (n : ℝ) * h)) + (x (u + (n : ℝ) * h) - x u) := by ring
    push_cast; linarith

private theorem eval_indepFun_past_future_one_inc (hX : EpisodeProcess rate μ X P)
    (cut u₁ u₂ : Time) {α β : Type*} (a : α → Time) (b₁ b₂ : β → Time)
    (ha : ∀ i, a i ≤ cut) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ cut) (hu : cut ≤ u₁ ∧ u₁ ≤ u₂) :
    IndepFun
      (fun ω => (fun i : α => backlogM (X ω) (a i), fun j : β => X ω (b₂ j) - X ω (b₁ j)))
      (fun ω => X ω u₂ - X ω u₁) P := by
  let ι₁ := (α × {r : ℚ // 0 ≤ r}) ⊕ β
  let L₁ : ι₁ → Time := Sum.elim (fun x => a x.1 - ((x.2 : ℚ) : ℝ)) b₁
  let R₁ : ι₁ → Time := Sum.elim (fun x => a x.1) b₂
  have h₁ : ∀ x : ι₁, L₁ x ≤ R₁ x ∧ R₁ x ≤ cut := fun x => by
    cases x with
    | inl x =>
      have hr : (0 : ℝ) ≤ (x.2 : ℚ) := by exact_mod_cast x.2.2
      exact ⟨by dsimp only [L₁, R₁, Sum.elim]; linarith, ha x.1⟩
    | inr j => exact hb j
  have hind := indepFun_past_future_increments hX cut L₁ R₁
    (fun _ : Unit => u₁) (fun _ : Unit => u₂) h₁ (fun _ => hu)
  let bkQ : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g => ⨆ q : {q : ℚ // 0 ≤ q}, g q - ((q : ℚ) : ℝ)
  have hbkQ_m : Measurable bkQ := Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
  let φ₁ : (ι₁ → ℝ) → (α → ℝ) × (β → ℝ) := fun f =>
    (fun i => bkQ (fun r => f (Sum.inl (i, r))), fun j => f (Sum.inr j))
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_iff.mpr fun i => hbkQ_m.comp
      (measurable_pi_iff.mpr fun r => measurable_pi_apply (Sum.inl (i, r)))).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j))
  exact (hind.comp hφ₁ (measurable_pi_apply ())).congr
    (ae_of_all _ fun ω => Prod.ext
      (funext fun i => (backlogM_eq_iSup (hX.rightContinuous ω) (a i)).symm) rfl)
    (ae_of_all _ fun _ => rfl)

/-- **Master discrete-grid first-idle decomposition keeping `0 < backlogM (X ω) u` in `E_busy`**. -/
private theorem measure_past_inter_pos_le_posBusy (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) {u s : Time} (hs : 0 < s)
    {p q d : ℕ} {a : Fin p → Time} {b₁ b₂ : Fin q → Time} {c : Fin d → Time}
    (ha : ∀ i, a i ≤ u) (hb : ∀ j, b₁ j ≤ b₂ j ∧ b₂ j ≤ u) (hc : ∀ l, u + s ≤ c l)
    {A_past : Set ((Fin p → ℝ) × (Fin q → ℝ))} (hA : MeasurableSet A_past) :
    let Z : Ω → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun ω => (fun i => backlogM (X ω) (a i), fun j => X ω (b₂ j) - X ω (b₁ j))
    let E_busy : Set Ω := {ω | 0 < backlogM (X ω) u ∧ 0 < backlogM (X ω) (u + s)
      ∧ backlogM (X ω) (u + s) ≤ backlogM (X ω) u + (X ω (u + s) - X ω u) - s}
    let E_fut : Set Ω := {ω | ∀ l : Fin d, 0 < backlogM (X ω) (c l)}
    P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} ∩ E_fut)
      ≤ P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut := by
  have _ : IsProbabilityMeasure P := hX.prob
  intro Z E_busy E_fut
  have htame_ae : ∀ᵐ ω ∂P, Tame (X ω) := ae_tame_of_subExp hX hμ hstab
  have hSfut_m : MeasurableSet {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} := by
    rw [show {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} = ⋂ l : Fin d, {w | 0 < w l} by ext w; simp]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_pi_apply l)
  have hpost_sub : ∀ cut, (∀ l : Fin d, cut ≤ c l) →
      P {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) cut) (c l)} ≤ P E_fut := fun cut hcut => by
    refine measure_mono_ae ?_
    filter_upwards [htame_ae] with ω htame hall l
    exact lt_of_lt_of_le (hall l) (backlogM_postPath_le (hX.monotone ω) (hX.rightContinuous ω)
      htame (hcut l))
  have hGP_m : ∀ {m : ℕ} (h : ℝ) (lastP : Set ℝ), MeasurableSet lastP →
      MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
        (fun i => v.1 (Sum.inl i), v.2) ∈ A_past
          ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos m⟩)
          ∧ (∀ j : Fin m, h < v.1 (Sum.inr j.castSucc))
          ∧ v.1 (Sum.inr (Fin.last m)) ∈ lastP} := fun {m} h lastP hlast => by
    have hpr : Measurable fun v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) =>
        (fun i : Fin p => v.1 (Sum.inl i), v.2) :=
      (measurable_pi_iff.mpr fun i => (measurable_pi_apply (Sum.inl i)).comp
        measurable_fst).prodMk measurable_snd
    have h1 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
        (fun i => v.1 (Sum.inl i), v.2) ∈ A_past} := hpr hA
    have h2 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
        0 < v.1 (Sum.inr ⟨0, Nat.succ_pos m⟩)} :=
      measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
    have h3 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
        ∀ j : Fin m, h < v.1 (Sum.inr j.castSucc)} := by
      rw [show {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
          ∀ j : Fin m, h < v.1 (Sum.inr j.castSucc)}
        = ⋂ j : Fin m, {v | h < v.1 (Sum.inr j.castSucc)} by ext v; simp]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
    have h4 : MeasurableSet {v : ((Fin p ⊕ Fin (m + 1)) → ℝ) × (Fin q → ℝ) |
        v.1 (Sum.inr (Fin.last m)) ∈ lastP} :=
      ((measurable_pi_apply (Sum.inr (Fin.last m))).comp measurable_fst) hlast
    exact ((h1.inter h2).inter (h3.inter h4)).congr (by ext v; simp [and_assoc])
  have hgrid : ∀ n : ℕ,
      let h : ℝ := s / ((n : ℝ) + 1)
      P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} ∩ E_fut)
        ≤ P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
          + P {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ h}
          + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * ENNReal.ofReal (rate * h)
          + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut := fun n => by
    set N : ℕ := n + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos n
    set h : ℝ := s / (N : ℝ)
    have hh : 0 < h := div_pos hs hNpos
    let g : ℕ → Time := fun k => u + (k : ℝ) * h
    have hg0 : g 0 = u := by simp [g]
    have hgN : g N = u + s := by dsimp only [g, h]; field_simp [hNpos.ne']
    have hg_mono : Monotone g := fun i j hij =>
      add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le) u
    have hg_step : ∀ k, g (k + 1) = g k + h := fun k => by dsimp only [g]; push_cast; ring
    let F : Fin N → Set Ω := fun k =>
      if hk : k.val + 1 < N then
        Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
          ∩ (⋂ j : Fin (k.val + 1), {ω | h < backlogM (X ω) (g j.val)})
          ∩ {ω | backlogM (X ω) (g (k.val + 1)) ≤ h}
      else
        Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
          ∩ (⋂ j : Fin N, {ω | h < backlogM (X ω) (g j.val)})
          ∩ {ω | backlogM (X ω) (g N) = 0}
    have hF_disj : Pairwise fun k₁ k₂ : Fin N => Disjoint (F k₁) (F k₂) := by
      intro k₁ k₂ hne; rw [Set.disjoint_left]; intro ω h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hk1 : k₁.val + 1 < N := by omega
        dsimp only [F] at h1 h2; rw [dite_eq_left hk1] at h1
        have hle : backlogM (X ω) (g (k₁.val + 1)) ≤ h := h1.2
        split_ifs at h2 with hk2
        · have hgt : h < backlogM (X ω) (g (k₁.val + 1)) :=
            Set.mem_iInter.mp h2.1.2 ⟨k₁.val + 1, by omega⟩
          linarith
        · have hgt : h < backlogM (X ω) (g (k₁.val + 1)) :=
            Set.mem_iInter.mp h2.1.2 ⟨k₁.val + 1, hk1⟩
          linarith
      · have hk2 : k₂.val + 1 < N := by omega
        dsimp only [F] at h1 h2; rw [dite_eq_left hk2] at h2
        have hle : backlogM (X ω) (g (k₂.val + 1)) ≤ h := h2.2
        split_ifs at h1 with hk1
        · have hgt : h < backlogM (X ω) (g (k₂.val + 1)) :=
            Set.mem_iInter.mp h1.1.2 ⟨k₂.val + 1, by omega⟩
          linarith
        · have hgt : h < backlogM (X ω) (g (k₂.val + 1)) :=
            Set.mem_iInter.mp h1.1.2 ⟨k₂.val + 1, hk2⟩
          linarith
    have hZ_aem : AEMeasurable Z P :=
      (aemeasurable_pi_iff.mpr fun i => hX.aemeasurable_backlogM (a i)).prodMk
        (aemeasurable_pi_iff.mpr fun j => (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _))
    have hF_nm : ∀ k : Fin N, NullMeasurableSet (F k) P := fun k => by
      dsimp only [F]; split_ifs
      · exact (((hZ_aem.nullMeasurableSet_preimage hA).inter
          ((hX.aemeasurable_backlogM u).nullMeasurableSet_preimage measurableSet_Ioi)).inter
          (NullMeasurableSet.iInter fun j : Fin (k.val + 1) =>
            (hX.aemeasurable_backlogM (g j.val)).nullMeasurableSet_preimage
              measurableSet_Ioi)).inter
          ((hX.aemeasurable_backlogM (g (k.val + 1))).nullMeasurableSet_preimage measurableSet_Iic)
      · exact (((hZ_aem.nullMeasurableSet_preimage hA).inter
          ((hX.aemeasurable_backlogM u).nullMeasurableSet_preimage measurableSet_Ioi)).inter
          (NullMeasurableSet.iInter fun j : Fin N =>
            (hX.aemeasurable_backlogM (g j.val)).nullMeasurableSet_preimage
              measurableSet_Ioi)).inter
          ((hX.aemeasurable_backlogM (g N)).nullMeasurableSet_preimage (measurableSet_singleton 0))
    have hF_sum : ∑ k : Fin N, P (F k) ≤ P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) := by
      rw [← measure_biUnion_finset₀ (s := Finset.univ)
        (fun k₁ _ k₂ _ hne => (hF_disj hne).aedisjoint) (fun k _ => hF_nm k)]
      exact measure_mono (Set.iUnion₂_subset fun k _ => by
        dsimp only [F]; split_ifs <;> exact Set.inter_subset_left.trans Set.inter_subset_left)
    let G : Fin N → Set Ω := fun k =>
      if hk : k.val + 1 < N then F k ∩ {ω | 0 < X ω (g (k.val + 2)) - X ω (g (k.val + 1))} else ∅
    let H : Fin N → Set Ω := fun k =>
      if hk : k.val + 1 < N then
        F k ∩ {ω | X ω (g (k.val + 2)) - X ω (g (k.val + 1)) = 0}
          ∩ {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g (k.val + 2))) (c l)}
      else F k ∩ {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g N)) (c l)}
    have hcover_ae : ∀ᵐ ω ∂P,
        ω ∈ Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u} ∩ E_fut →
        ω ∈ (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
          ∪ {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ h}
          ∪ (⋃ k : Fin N, G k) ∪ (⋃ k : Fin N, H k) := by
      filter_upwards [htame_ae] with ω htame ⟨⟨hZω, hu_pos⟩, hfut⟩
      by_cases h0 : backlogM (X ω) u ≤ h
      · exact Or.inl (Or.inl (Or.inr ⟨hu_pos, h0⟩))
      · push Not at h0
        by_cases hall : ∀ j : Fin N, h < backlogM (X ω) (g j.val)
        · rcases (backlogM_nonneg (hX.rightContinuous ω) (g N)).eq_or_lt with hN0 | hNpos'
          · refine Or.inr (Set.mem_iUnion.mpr
              ⟨⟨N - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩, ?_⟩)
            have hnot : ¬ ((N - 1) + 1 < N) := by omega
            dsimp only [H, F]; rw [dite_eq_right hnot, dite_eq_right hnot]
            refine ⟨⟨⟨⟨hZω, hu_pos⟩, Set.mem_iInter.mpr hall⟩, hN0.symm⟩, fun l => ?_⟩
            rw [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
              (hgN ▸ hc l) hN0.symm]
            exact hfut l
          · refine Or.inl (Or.inl (Or.inl ⟨⟨hZω, hu_pos, ?_⟩, hfut⟩))
            have htel := eval_backlogM_grid_telescope (hX.monotone ω) (hX.rightContinuous ω) u
              hh.le N fun k hk => hall ⟨k, hk⟩
            have hNs : (N : ℝ) * h = s := by dsimp only [h]; field_simp [hNpos.ne']
            rw [hNs] at htel
            change 0 < backlogM (X ω) (u + (N : ℝ) * h) at hNpos'
            rw [hNs] at hNpos'; exact ⟨hNpos', htel⟩
        · push Not at hall
          let Sbad : Finset (Fin N) := Finset.univ.filter fun j => backlogM (X ω) (g j.val) ≤ h
          have hSne : Sbad.Nonempty := by
            obtain ⟨j, hj⟩ := hall; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          let j0 : Fin N := Sbad.min' hSne
          have hj0_le : backlogM (X ω) (g j0.val) ≤ h :=
            (Finset.mem_filter.mp (Sbad.min'_mem hSne)).2
          have hj0_pos : 0 < j0.val := by
            by_contra hje; push Not at hje
            rw [Nat.eq_zero_of_le_zero hje, hg0] at hj0_le; linarith
          let k : Fin N := ⟨j0.val - 1, by omega⟩
          have hklt : k.val + 1 < N := by dsimp only [k]; omega
          have hkeq : k.val + 1 = j0.val := by dsimp only [k]; omega
          have hFk : ω ∈ F k := by
            dsimp only [F]; rw [dite_eq_left hklt]
            refine ⟨⟨⟨hZω, hu_pos⟩, Set.mem_iInter.mpr fun j => ?_⟩, hkeq ▸ hj0_le⟩
            by_contra hnot; change ¬ (h < backlogM (X ω) (g j.val)) at hnot; push Not at hnot
            have hmin := Sbad.min'_le (⟨j.val, by omega⟩ : Fin N)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            change j0.val ≤ j.val at hmin; omega
          have hinc_nn : 0 ≤ X ω (g (k.val + 2)) - X ω (g (k.val + 1)) :=
            sub_nonneg.mpr (hX.monotone ω (hg_mono (by omega)))
          rcases hinc_nn.eq_or_lt with hinc0 | hinc_pos
          · refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
            dsimp only [H]; rw [dite_eq_left hklt]
            refine ⟨⟨hFk, hinc0.symm⟩, fun l => ?_⟩
            have hstep :=
              backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) (g (k.val + 1)) hh.le
            rw [← hg_step (k.val + 1), ← hinc0, zero_add,
              max_eq_left (sub_nonpos.mpr (hkeq ▸ hj0_le))] at hstep
            have hzero : backlogM (X ω) (g (k.val + 2)) = 0 :=
              le_antisymm hstep (backlogM_nonneg (hX.rightContinuous ω) _)
            have hle_c : g (k.val + 2) ≤ c l :=
              (hg_mono (by omega : k.val + 2 ≤ N)).trans (hgN ▸ hc l)
            rw [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
              hle_c hzero]
            exact hfut l
          · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
            dsimp only [G]; rw [dite_eq_left hklt]; exact ⟨hFk, hinc_pos⟩
    have hG_le : ∀ k : Fin N, P (G k) ≤ P (F k) * ENNReal.ofReal (rate * h) := fun k => by
      dsimp only [G]; split_ifs with hk
      · dsimp only [F]; rw [dite_eq_left hk]
        let ak : Fin p ⊕ Fin (k.val + 2) → Time := Sum.elim a (fun j => g j.val)
        have hind := eval_indepFun_past_future_one_inc hX (g (k.val + 1)) (g (k.val + 1))
          (g (k.val + 2)) ak b₁ b₂
          (fun idx => by cases idx with
            | inl i => exact (ha i).trans (hg0 ▸ hg_mono (Nat.zero_le _))
            | inr j => exact hg_mono (by omega))
          (fun j => ⟨(hb j).1, (hb j).2.trans (hg0 ▸ hg_mono (Nat.zero_le _))⟩)
          ⟨le_rfl, hg_mono (by omega)⟩
        let S_F := {v : ((Fin p ⊕ Fin (k.val + 2)) → ℝ) × (Fin q → ℝ) |
          (fun i => v.1 (Sum.inl i), v.2) ∈ A_past
            ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos _⟩)
            ∧ (∀ j : Fin (k.val + 1), h < v.1 (Sum.inr j.castSucc))
            ∧ v.1 (Sum.inr (Fin.last (k.val + 1))) ∈ Set.Iic h}
        have hpre : Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
              ∩ (⋂ j : Fin (k.val + 1), {ω | h < backlogM (X ω) (g j.val)})
              ∩ {ω | backlogM (X ω) (g (k.val + 1)) ≤ h}
            = (fun ω => (fun idx => backlogM (X ω) (ak idx),
                fun j => X ω (b₂ j) - X ω (b₁ j))) ⁻¹' S_F := by
          ext ω; simp only [S_F, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_iInter, Set.mem_Iic, ak, Sum.elim_inl, Sum.elim_inr, hg0, Fin.val_castSucc,
            Fin.val_last]; tauto
        rw [hpre, show {ω | 0 < X ω (g (k.val + 2)) - X ω (g (k.val + 1))}
            = (fun ω => X ω (g (k.val + 2)) - X ω (g (k.val + 1))) ⁻¹' Set.Ioi 0 from rfl,
          hind.measure_inter_preimage_eq_mul S_F (Set.Ioi 0) (hGP_m h _ measurableSet_Iic)
            measurableSet_Ioi]
        refine mul_le_mul' le_rfl ?_
        have hinc_le := measure_increment_pos_le hX (g (k.val + 1)) hh.le
        rw [← hg_step (k.val + 1)] at hinc_le
        exact hinc_le.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(rate * h))]))
      · rw [measure_empty]; exact zero_le
    have hH_le : ∀ k : Fin N, P (H k) ≤ P (F k) * P E_fut := fun k => by
      dsimp only [H]; split_ifs with hk
      · dsimp only [F]; rw [dite_eq_left hk]
        have hle_c : ∀ l, g (k.val + 2) ≤ c l := fun l =>
          (hg_mono (by omega : k.val + 2 ≤ N)).trans (hgN ▸ hc l)
        let ak : Fin p ⊕ Fin (k.val + 2) → Time := Sum.elim a (fun j => g j.val)
        let b₁k : Fin q ⊕ Unit → Time := Sum.elim b₁ (fun _ => g (k.val + 1))
        let b₂k : Fin q ⊕ Unit → Time := Sum.elim b₂ (fun _ => g (k.val + 2))
        have hind := indepFun_past_future_postPath hX (g (k.val + 2)) ak b₁k b₂k c
          (fun idx => by cases idx with
            | inl i => exact (ha i).trans (hg0 ▸ hg_mono (Nat.zero_le _))
            | inr j => exact hg_mono (by omega))
          (fun j => by cases j with
            | inl j => exact ⟨(hb j).1, (hb j).2.trans (hg0 ▸ hg_mono (Nat.zero_le _))⟩
            | inr _ => exact ⟨hg_mono (by omega), le_rfl⟩) hle_c
        let S_F0 : Set (((Fin p ⊕ Fin (k.val + 2)) → ℝ) × ((Fin q ⊕ Unit) → ℝ)) :=
          {v | (fun i => v.1 (Sum.inl i), fun j => v.2 (Sum.inl j)) ∈ A_past
            ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos _⟩)
            ∧ (∀ j : Fin (k.val + 1), h < v.1 (Sum.inr j.castSucc))
            ∧ v.1 (Sum.inr (Fin.last (k.val + 1))) ≤ h ∧ v.2 (Sum.inr ()) = 0}
        have hSF0_m : MeasurableSet S_F0 := by
          have hproj : Measurable fun v : ((Fin p ⊕ Fin (k.val + 2)) → ℝ) × ((Fin q ⊕ Unit) → ℝ) =>
              (v.1, fun j : Fin q => v.2 (Sum.inl j)) :=
            measurable_fst.prodMk
              (measurable_pi_iff.mpr fun j => (measurable_pi_apply (Sum.inl j)).comp measurable_snd)
          have hpr := hproj (hGP_m (m := k.val + 1) h (Set.Iic h) measurableSet_Iic)
          have h0m : MeasurableSet {v : ((Fin p ⊕ Fin (k.val + 2)) → ℝ) × ((Fin q ⊕ Unit) → ℝ) |
              v.2 (Sum.inr ()) = 0} :=
            ((measurable_pi_apply (Sum.inr ())).comp measurable_snd) (measurableSet_singleton 0)
          exact (hpr.inter h0m).congr (by ext v; simp [S_F0, and_assoc])
        have hpre : Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
              ∩ (⋂ j : Fin (k.val + 1), {ω | h < backlogM (X ω) (g j.val)})
              ∩ {ω | backlogM (X ω) (g (k.val + 1)) ≤ h}
              ∩ {ω | X ω (g (k.val + 2)) - X ω (g (k.val + 1)) = 0}
            = (fun ω => (fun idx => backlogM (X ω) (ak idx),
                fun j => X ω (b₂k j) - X ω (b₁k j))) ⁻¹' S_F0 := by
          ext ω; simp only [S_F0, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_iInter, ak, b₁k, b₂k, Sum.elim_inl, Sum.elim_inr, hg0, Fin.val_castSucc,
            Fin.val_last]; tauto
        rw [hpre, show {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g (k.val + 2))) (c l)}
            = (fun ω (l : Fin d) => backlogM (postPath (X ω) (g (k.val + 2))) (c l)) ⁻¹'
                {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} from rfl,
          hind.measure_inter_preimage_eq_mul S_F0 _ hSF0_m hSfut_m, ← hpre]
        exact mul_le_mul' (measure_mono Set.inter_subset_left) (hpost_sub _ hle_c)
      · dsimp only [F]; rw [dite_eq_right hk]
        have hle_c : ∀ l, g N ≤ c l := fun l => hgN ▸ hc l
        let aN : Fin p ⊕ Fin (N + 1) → Time := Sum.elim a (fun j => g j.val)
        have hind := indepFun_past_future_postPath hX (g N) aN b₁ b₂ c
          (fun idx => by cases idx with
            | inl i => exact (ha i).trans (hg0 ▸ hg_mono (Nat.zero_le _))
            | inr j => exact hg_mono (by omega))
          (fun j => ⟨(hb j).1, (hb j).2.trans (hg0 ▸ hg_mono (Nat.zero_le _))⟩) hle_c
        let S_FN := {v : ((Fin p ⊕ Fin (N + 1)) → ℝ) × (Fin q → ℝ) |
          (fun i => v.1 (Sum.inl i), v.2) ∈ A_past
            ∧ 0 < v.1 (Sum.inr ⟨0, Nat.succ_pos N⟩)
            ∧ (∀ j : Fin N, h < v.1 (Sum.inr j.castSucc))
            ∧ v.1 (Sum.inr (Fin.last N)) ∈ ({0} : Set ℝ)}
        have hpre : Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}
              ∩ (⋂ j : Fin N, {ω | h < backlogM (X ω) (g j.val)})
              ∩ {ω | backlogM (X ω) (g N) = 0}
            = (fun ω => (fun idx => backlogM (X ω) (aN idx),
                fun j => X ω (b₂ j) - X ω (b₁ j))) ⁻¹' S_FN := by
          ext ω; simp only [S_FN, Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_iInter, Set.mem_singleton_iff, aN, Sum.elim_inl, Sum.elim_inr, hg0,
            Fin.val_castSucc, Fin.val_last]; tauto
        rw [hpre, show {ω | ∀ l : Fin d, 0 < backlogM (postPath (X ω) (g N)) (c l)}
            = (fun ω (l : Fin d) => backlogM (postPath (X ω) (g N)) (c l)) ⁻¹'
                {w : Fin d → ℝ | ∀ l : Fin d, 0 < w l} from rfl,
          hind.measure_inter_preimage_eq_mul S_FN _ (hGP_m h {0} (measurableSet_singleton 0))
            hSfut_m, ← hpre]
        exact mul_le_mul' le_rfl (hpost_sub _ hle_c)
    have hG_sum : P (⋃ k : Fin N, G k)
        ≤ P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * ENNReal.ofReal (rate * h) := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => hG_le k).trans ?_)
      rw [← Finset.sum_mul]; exact mul_le_mul' hF_sum le_rfl
    have hH_sum : P (⋃ k : Fin N, H k)
        ≤ P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => hH_le k).trans ?_)
      rw [← Finset.sum_mul]; exact mul_le_mul' hF_sum le_rfl
    have h_eq : s / ((n : ℝ) + 1) = h := by dsimp only [h, N]; push_cast; rfl
    dsimp only; rw [h_eq]
    refine (measure_mono_ae hcover_ae).trans ?_
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) hG_sum)) hH_sum)
  have hanti : Antitone fun n : ℕ =>
      {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)} :=
    fun n₁ n₂ hle ω ⟨hpos, hbd⟩ => ⟨hpos, hbd.trans (div_le_div_of_nonneg_left hs.le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1))⟩
  have hinter :
      (⋂ n : ℕ, {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)}) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h0 := Set.mem_iInter.mp hω 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos h0.1 hs)
    have hle := (Set.mem_iInter.mp hω n).2
    have hmul : s / ((n : ℝ) + 1) < backlogM (X ω) u := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (lt_div_iff₀ hs).mp hn
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h1; linarith
    linarith
  have hlim1 : Tendsto (fun n : ℕ =>
      P {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n : ℕ => {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)})
      (fun n : ℕ => ((hX.aemeasurable_backlogM u).nullMeasurableSet_preimage
        measurableSet_Ioi).inter
        ((hX.aemeasurable_backlogM u).nullMeasurableSet_preimage measurableSet_Iic))
      hanti ⟨0, measure_ne_top P _⟩
    rwa [hinter, measure_empty] at h
  have hlim2 : Tendsto (fun n : ℕ => ENNReal.ofReal (rate * (s / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => rate * (s * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (rate * (s * 0))) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s |>.const_mul rate
    simp only [mul_zero, mul_one_div] at h0
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have hlim_rhs : Tendsto (fun n : ℕ =>
      P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
        + P {ω | 0 < backlogM (X ω) u ∧ backlogM (X ω) u ≤ s / ((n : ℝ) + 1)}
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u})
            * ENNReal.ofReal (rate * (s / ((n : ℝ) + 1)))
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut) atTop
      (𝓝 (P (Z ⁻¹' A_past ∩ E_busy ∩ E_fut)
        + 0 + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * 0
        + P (Z ⁻¹' A_past ∩ {ω | 0 < backlogM (X ω) u}) * P E_fut)) :=
    ((tendsto_const_nhds.add hlim1).add
      (ENNReal.Tendsto.const_mul hlim2 (Or.inr (measure_ne_top P _)))).add tendsto_const_nhds
  simp only [add_zero, mul_zero] at hlim_rhs
  exact ge_of_tendsto' hlim_rhs hgrid

private theorem measure_posBusy_shift_eq (hX : EpisodeProcess rate μ X P) (t t' : Time) {s : ℝ}
    (hs : 0 ≤ s) :
    P {ω | 0 < backlogM (X ω) t ∧ s < backlogM (X ω) t + (X ω (t + s) - X ω t)}
      = P {ω | 0 < backlogM (X ω) t' ∧ s < backlogM (X ω) t' + (X ω (t' + s) - X ω t')} := by
  have _ : IsProbabilityMeasure P := hX.prob
  have h1 := identDistrib_backlogM hX t t'
  have h2 : IdentDistrib (fun ω => X ω (t + s) - X ω t) (fun ω => X ω (t' + s) - X ω t') P P := by
    have hl1 := hX.law t (t + s) (by linarith)
    have hl2 := hX.law t' (t' + s) (by linarith)
    rw [add_sub_cancel_left] at hl1 hl2
    exact ⟨hl1.aemeasurable, hl2.aemeasurable, hl1.map_eq.trans hl2.map_eq.symm⟩
  have hind1 := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hs
  have hind2 := indepFun_backlogM_later_increment hX (t := t') (u := t') le_rfl hs
  have hprod : IdentDistrib
      (fun ω => (backlogM (X ω) t, X ω (t + s) - X ω t))
      (fun ω => (backlogM (X ω) t', X ω (t' + s) - X ω t')) P P := by
    refine ⟨(hX.aemeasurable_backlogM t).prodMk h2.aemeasurable_fst,
      (hX.aemeasurable_backlogM t').prodMk h2.aemeasurable_snd, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.aemeasurable_backlogM t)
        h2.aemeasurable_fst).mp hind1,
      (indepFun_iff_map_prod_eq_prod_map_map (hX.aemeasurable_backlogM t')
        h2.aemeasurable_snd).mp hind2, h1.map_eq, h2.map_eq]
  have hm : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ s < q.1 + q.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  exact hprod.measure_mem_eq hm

/-- **Two-time survival bound keeping `0 < backlogM (X ω) t₀` in the busy-period event**. -/
theorem measure_two_backlogM_pos_le_posBusy (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) {t₀ t₁ s : Time}
    (hs : 0 ≤ s) (ht : t₀ + s ≤ t₁) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ P {ω | 0 < backlogM (X ω) 0 ∧ s < backlogM (X ω) 0 + (X ω s - X ω 0)}
        + P {ω | 0 < backlogM (X ω) 0} ^ 2 := by
  have hsh := measure_posBusy_shift_eq hX t₀ 0 hs
  rw [zero_add] at hsh
  rw [← hsh]
  rcases hs.eq_or_lt with rfl | hs_pos
  · refine (measure_mono fun ω hω => ?_).trans (le_add_right le_rfl)
    simp only [Set.mem_ofPred_eq, add_zero, sub_self] at hω ⊢; exact ⟨hω.1, hω.1⟩
  · have hm := measure_past_inter_pos_le_posBusy hX hμ hstab hs_pos
      (p := 0) (q := 0) (d := 1) (a := Fin.elim0) (b₁ := Fin.elim0) (b₂ := Fin.elim0)
      (c := ![t₁]) (fun i => i.elim0) (fun j => j.elim0)
      (fun l => by fin_cases l; exact ht) MeasurableSet.univ
    have hlhs : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
        = (fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
            fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
          ∩ {ω | 0 < backlogM (X ω) t₀}
          ∩ {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₁] l)} := by ext ω; simp
    rw [hlhs]
    refine hm.trans (add_le_add (measure_mono fun ω hω => ?_) ?_)
    · exact ⟨hω.1.2.1, by linarith [hω.1.2.2.1, hω.1.2.2.2]⟩
    · have h1 : P ((fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
          fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
          ∩ {ω | 0 < backlogM (X ω) t₀}) = P {ω | 0 < backlogM (X ω) 0} := by
        rw [Set.preimage_univ, Set.univ_inter]
        exact (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi
      have h2 : P {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₁] l)}
          = P {ω | 0 < backlogM (X ω) 0} := by
        rw [show {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₁] l)}
          = {ω | 0 < backlogM (X ω) t₁} by ext ω; simp]
        exact (identDistrib_backlogM hX t₁ 0).measure_mem_eq measurableSet_Ioi
      rw [h1, h2, sq]

/-- **Three-time survival bound keeping `0 < V t₀` and allowing an independent total span `s₁₂`**
(`s₁ ≤ s₁₂`, `t₀ + s₁ ≤ t₁`, `t₁ + s₂ ≤ t₂`, `t₀ + s₁₂ ≤ t₂`), avoiding double-subtraction of
release backlogs. -/
theorem measure_three_backlogM_pos_le_posBusy (hX : EpisodeProcess rate μ X P)
    (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) < θ) {t₀ t₁ t₂ s₁ s₂ s₁₂ : Time}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁₂ : s₁ ≤ s₁₂)
    (ht₁ : t₀ + s₁ ≤ t₁) (ht₂ : t₁ + s₂ ≤ t₂) (ht₁₂ : t₀ + s₁₂ ≤ t₂) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ P {ω | 0 < backlogM (X ω) 0 ∧ s₁₂ < backlogM (X ω) 0 + (X ω s₁₂ - X ω 0)}
        + P {ω | 0 < backlogM (X ω) 0 ∧ s₁ < backlogM (X ω) 0 + (X ω s₁ - X ω 0)}
            * P {ω | 0 < backlogM (X ω) 0}
        + P {ω | 0 < backlogM (X ω) 0}
            * P {ω | 0 < backlogM (X ω) 0 ∧ s₂ < backlogM (X ω) 0 + (X ω s₂ - X ω 0)}
        + P {ω | 0 < backlogM (X ω) 0} ^ 3 := by
  have _ : IsProbabilityMeasure P := hX.prob
  have hload_eq : ∀ t, P {ω | 0 < backlogM (X ω) t} = P {ω | 0 < backlogM (X ω) 0} := fun t =>
    (identDistrib_backlogM hX t 0).measure_mem_eq measurableSet_Ioi
  rcases hs₁.eq_or_lt with rfl | hs₁_pos
  · simp only [sub_self, add_zero]
    have h0_eq : P {ω | 0 < backlogM (X ω) 0 ∧ 0 < backlogM (X ω) 0}
        = P {ω | 0 < backlogM (X ω) 0} := by
      congr 1; ext ω; simp
    refine ((measure_mono (t := {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₂})
      (by rintro ω ⟨h0, _, h2⟩; exact ⟨h0, h2⟩)).trans
      (measure_two_backlogM_pos_le_posBusy hX hμ hstab hs₁₂ ht₁₂)).trans ?_
    rw [h0_eq, sq]
    exact (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hstep1 := measure_past_inter_pos_le_posBusy hX hμ hstab hs₁_pos
    (p := 0) (q := 0) (d := 2) (a := Fin.elim0) (b₁ := Fin.elim0) (b₂ := Fin.elim0)
    (c := ![t₁, t₂]) (fun i => i.elim0) (fun j => j.elim0)
    (fun l => by fin_cases l; exact ht₁; dsimp; linarith) MeasurableSet.univ
  have hlhs1 : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      = (fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
          fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
        ∩ {ω | 0 < backlogM (X ω) t₀}
        ∩ {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)} := by
    ext ω; simp [Fin.forall_fin_two]
  have htwo12 : P {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
      ≤ P {ω | 0 < backlogM (X ω) 0 ∧ s₂ < backlogM (X ω) 0 + (X ω s₂ - X ω 0)}
        + P {ω | 0 < backlogM (X ω) 0} ^ 2 := by
    rw [show {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
        = {ω | 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂} by ext ω; simp [Fin.forall_fin_two]]
    exact measure_two_backlogM_pos_le_posBusy hX hμ hstab hs₂ ht₂
  have hmid_le : P ((fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
        fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
        ∩ {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) (t₀ + s₁)
            ∧ backlogM (X ω) (t₀ + s₁) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁}
        ∩ {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)})
      ≤ P {ω | 0 < backlogM (X ω) 0 ∧ s₁₂ < backlogM (X ω) 0 + (X ω s₁₂ - X ω 0)}
        + P {ω | 0 < backlogM (X ω) 0 ∧ s₁ < backlogM (X ω) 0 + (X ω s₁ - X ω 0)}
            * P {ω | 0 < backlogM (X ω) 0} := by
    rcases hs₁₂.eq_or_lt with rfl | hs_lt
    · have hsh := measure_posBusy_shift_eq hX t₀ 0 hs₁_pos.le
      rw [zero_add] at hsh
      rw [← hsh]
      refine (measure_mono fun ω hω => ?_).trans (le_add_right le_rfl)
      exact ⟨hω.1.2.1, by linarith [hω.1.2.2.1, hω.1.2.2.2]⟩
    · have hds : 0 < s₁₂ - s₁ := sub_pos.mpr hs_lt
      let S_tel : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
        {v | 0 < v.1 0 ∧ v.1 1 ≤ v.1 0 + v.2 0 - s₁}
      have hStel_m : MeasurableSet S_tel :=
        (measurableSet_lt measurable_const ((measurable_pi_apply (0 : Fin 2)).comp
          measurable_fst)).inter
          (measurableSet_le ((measurable_pi_apply (1 : Fin 2)).comp measurable_fst)
            ((((measurable_pi_apply (0 : Fin 2)).comp measurable_fst).add
              ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)).sub
              (measurable_const (a := s₁))))
      have hstep2 := measure_past_inter_pos_le_posBusy hX hμ hstab hds
        (u := t₀ + s₁) (a := ![t₀, t₀ + s₁]) (b₁ := ![t₀]) (b₂ := ![t₀ + s₁]) (c := ![t₂])
        (fun i => by fin_cases i <;> (dsimp; linarith))
        (fun j => by fin_cases j; exact ⟨by dsimp; linarith, le_rfl⟩)
        (fun l => by fin_cases l; dsimp; linarith) hStel_m
      have hsub1 : (fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
            fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
            ∩ {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) (t₀ + s₁)
                ∧ backlogM (X ω) (t₀ + s₁) ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁}
            ∩ {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
          ⊆ (fun ω => (fun i => backlogM (X ω) (![t₀, t₀ + s₁] i),
              fun j => X ω (![t₀ + s₁] j) - X ω (![t₀] j))) ⁻¹' S_tel
            ∩ {ω | 0 < backlogM (X ω) (t₀ + s₁)}
            ∩ {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₂] l)} := by
        rintro ω ⟨⟨_, h0, hpos, hle⟩, hfut⟩
        exact ⟨⟨⟨h0, hle⟩, hpos⟩, fun l => by fin_cases l; exact hfut 1⟩
      refine (measure_mono hsub1).trans (hstep2.trans (add_le_add ?_ ?_))
      · have hsh := measure_posBusy_shift_eq hX t₀ 0 (hs₁_pos.le.trans hs₁₂)
        rw [zero_add] at hsh; rw [← hsh]
        refine measure_mono fun ω hω => ?_
        have h0 : 0 < backlogM (X ω) t₀ := hω.1.1.1
        have htel1 : backlogM (X ω) (t₀ + s₁)
            ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁ := hω.1.1.2
        have hpos2 : 0 < backlogM (X ω) (t₀ + s₁ + (s₁₂ - s₁)) := hω.1.2.2.1
        have htel2 : backlogM (X ω) (t₀ + s₁ + (s₁₂ - s₁))
            ≤ backlogM (X ω) (t₀ + s₁)
              + (X ω (t₀ + s₁ + (s₁₂ - s₁)) - X ω (t₀ + s₁)) - (s₁₂ - s₁) := hω.1.2.2.2
        have heq : t₀ + s₁ + (s₁₂ - s₁) = t₀ + s₁₂ := by ring
        rw [heq] at hpos2 htel2
        exact ⟨h0, by linarith⟩
      · have hsh := measure_posBusy_shift_eq hX t₀ 0 hs₁_pos.le
        rw [zero_add] at hsh; rw [← hsh]
        refine mul_le_mul' (measure_mono fun ω hω => ?_) ?_
        · have h0 : 0 < backlogM (X ω) t₀ := hω.1.1
          have hle : backlogM (X ω) (t₀ + s₁)
              ≤ backlogM (X ω) t₀ + (X ω (t₀ + s₁) - X ω t₀) - s₁ := hω.1.2
          have hpos : 0 < backlogM (X ω) (t₀ + s₁) := hω.2
          exact ⟨h0, by linarith⟩
        · rw [show {ω | ∀ l : Fin 1, 0 < backlogM (X ω) (![t₂] l)}
            = {ω | 0 < backlogM (X ω) t₂} by ext ω; simp, hload_eq]
  rw [hlhs1]
  refine hstep1.trans ?_
  have h1 : P ((fun ω => (fun i : Fin 0 => backlogM (X ω) (Fin.elim0 i),
        fun j : Fin 0 => X ω (Fin.elim0 j) - X ω (Fin.elim0 j))) ⁻¹' Set.univ
        ∩ {ω | 0 < backlogM (X ω) t₀}) = P {ω | 0 < backlogM (X ω) 0} := by
    rw [Set.preimage_univ, Set.univ_inter, hload_eq]
  rw [h1]
  calc P _ + P {ω | 0 < backlogM (X ω) 0} * P {ω | ∀ l : Fin 2, 0 < backlogM (X ω) (![t₁, t₂] l)}
      ≤ (P {ω | 0 < backlogM (X ω) 0 ∧ s₁₂ < backlogM (X ω) 0 + (X ω s₁₂ - X ω 0)}
          + P {ω | 0 < backlogM (X ω) 0 ∧ s₁ < backlogM (X ω) 0 + (X ω s₁ - X ω 0)}
              * P {ω | 0 < backlogM (X ω) 0})
        + P {ω | 0 < backlogM (X ω) 0}
            * (P {ω | 0 < backlogM (X ω) 0 ∧ s₂ < backlogM (X ω) 0 + (X ω s₂ - X ω 0)}
                + P {ω | 0 < backlogM (X ω) 0} ^ 2) :=
        add_le_add hmid_le (mul_le_mul' le_rfl htwo12)
    _ = _ := by rw [mul_add, ← pow_succ']; simp only [add_assoc]

/-- Exact positive-part exponential MGF of `GenerativeWorld.pauseLaw count μ` on `(0, ∞)`
(dropping the `n = 0` atom at `0` without `ℝ≥0∞` subtraction). -/
private theorem pauseLaw_setLIntegral_Ioi_exp_le (count : ℝ≥0) (hμ : SubExpLaw μ θ M) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (θ * x))
        ∂(GenerativeWorld.pauseLaw count μ)
      ≤ ENNReal.ofReal (Real.exp ((count : ℝ) * (M - 1)) - Real.exp (-(count : ℝ))) := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  have hM0 : 0 ≤ M := zero_le_one.trans hμ.one_le_M
  rw [GenerativeWorld.pauseLaw, Measure.restrict_sum _ measurableSet_Ioi, lintegral_sum_measure,
    tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x))
      ∂((poissonMeasure count {0} • GenerativeWorld.sumLaw μ 0).restrict (Set.Ioi (0 : ℝ))) = 0 := by
    have hdir0 : (Measure.dirac (0 : ℝ)).restrict (Set.Ioi (0 : ℝ)) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [Measure.dirac_apply' _ measurableSet_Ioi]; simp)
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, GenerativeWorld.sumLaw,
      hdir0, lintegral_zero_measure, mul_zero]
  rw [h0, zero_add]
  have hsum_all : HasSum
      (fun n : ℕ => Real.exp (-(count : ℝ)) * (((count : ℝ) * M) ^ n / (n.factorial : ℝ)))
      (Real.exp ((count : ℝ) * (M - 1))) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp ((count : ℝ) * M)).mul_left
      (Real.exp (-(count : ℝ)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
      show -(count : ℝ) + (count : ℝ) * M = (count : ℝ) * (M - 1) by ring] at h1
    exact h1
  have hsum_pos : HasSum
      (fun n : ℕ => Real.exp (-(count : ℝ))
        * (((count : ℝ) * M) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.exp ((count : ℝ) * (M - 1)) - Real.exp (-(count : ℝ))) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum_all
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at h1
    simpa [add_comm] using h1
  refine (tsum_le_tsum fun n => ?_).trans_eq (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_pos.summable,
      hsum_pos.tsum_eq])
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, poissonMeasure_singleton]
  refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
    (sumLaw_lintegral_exp_le hμ (n + 1))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_pow]; ring

/-- Closed-form Cramér busy-period survival bound `epBusyCramer e E s` for
`P(0 < V 0 ∧ s < V 0 + (X s - X 0))` (no `span` cap, no `expPosOct`, no staircase grid!). -/
def epBusyCramer (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (s : ℝ) : ℝ :=
  min e.load (e.longer E s * E (e.rate * s)
    + (e.load / (1 - e.ratio)) * E ((e.tilt - e.rate * (e.mgf - 1)) * s)
        * min 1 (e.rate * e.mgf * s))

theorem epBusyCramer_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ epBusyCramer e E s := by
  have hl := hv.load_nonneg
  have h1r : 0 < 1 - e.ratio := sub_pos.mpr (by
    unfold TwoPhaseEpisodes.ratio; exact (div_lt_one hv.tilt_pos).mpr hv.stable)
  have hdec : 0 ≤ (e.tilt - e.rate * (e.mgf - 1)) * s := mul_nonneg (sub_nonneg.mpr hv.stable.le) hs
  have hM0 : 0 ≤ e.mgf := zero_le_one.trans hv.subExp.one_le_M
  have hE1 : 0 ≤ E (e.rate * s) := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate_nonneg hs))
  have hE2 : 0 ≤ E ((e.tilt - e.rate * (e.mgf - 1)) * s) := (Real.exp_pos _).le.trans (hE _ hdec)
  have hL := hv.longer_nonneg hE hs
  have hmin : 0 ≤ min 1 (e.rate * e.mgf * s) := le_min zero_le_one (mul_nonneg (mul_nonneg hv.rate_nonneg hM0) hs)
  unfold epBusyCramer
  exact le_min hl (add_nonneg (mul_nonneg hL hE1)
    (mul_nonneg (mul_nonneg (div_nonneg hl h1r.le) hE2) hmin))

/-- **Closed-form Cramér busy-period survival bound** (`measure_pos_backlog_add_inc_gt_le`):
`P(0 < V 0 ∧ s < V 0 + (X s - X 0)) ≤ ofReal (epBusyCramer e E s)` via Tonelli,
`measure_backlogM_gt_le_of_load`, and `pauseLaw_setLIntegral_Ioi_exp_le`. -/
theorem measure_pos_backlog_add_inc_gt_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P) {s : ℝ}
    (hs : 0 ≤ s) :
    P {ω | 0 < backlogM (X ω) 0 ∧ s < backlogM (X ω) 0 + (X ω s - X ω 0)}
      ≤ ENNReal.ofReal (epBusyCramer e E s) := by
  have _ : IsProbabilityMeasure P := hX.prob
  have _ : IsProbabilityMeasure e.law := hv.subExp.prob
  unfold epBusyCramer
  rw [ENNReal.ofReal_min]
  refine le_min ((measure_mono fun ω hω => And.left hω).trans (hv.measure_pos_le hX 0)) ?_
  let V : Ω → ℝ := fun ω => backlogM (X ω) 0
  let U : Ω → ℝ := fun ω => X ω s - X ω 0
  have hV_aem : AEMeasurable V P := hX.aemeasurable_backlogM 0
  have hlawU : HasLaw U (GenerativeWorld.pauseLaw (Real.toNNReal (e.rate * s)) e.law) P := by
    have hl := hX.law 0 s hs; rwa [sub_zero] at hl
  have hind : IndepFun V U P := by
    have h := indepFun_backlogM_later_increment hX (t := 0) (u := 0) le_rfl hs
    simpa [V, U, zero_add] using h
  have hU_nn : ∀ᵐ ω ∂P, 0 ≤ U ω := ae_of_all _ fun ω => sub_nonneg.mpr (hX.monotone ω hs)
  have hcov : ∀ᵐ ω ∂P, ω ∈ {ω | 0 < V ω ∧ s < V ω + U ω} →
      ω ∈ ({ω | s < V ω} ∩ {ω | U ω = 0}) ∪ {ω | 0 < V ω ∧ s < V ω + U ω ∧ 0 < U ω} := by
    filter_upwards [hU_nn] with ω hnn hω
    rcases hω with ⟨hV, hsum⟩
    rcases hnn.eq_or_lt with h0 | hpos
    · exact Or.inl ⟨by change s < V ω; linarith, h0.symm⟩
    · exact Or.inr ⟨hV, hsum, hpos⟩
  have hcnt : (Real.toNNReal (e.rate * s) : ℝ) = e.rate * s :=
    Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hs)
  have hlaw_Iic0 : e.law (Set.Iic (0 : ℝ)) = 0 := by
    have h1 : expMeasure e.rate₁ (Set.Iic (0 : ℝ)) = 0 := by
      have hle : expMeasure e.rate₁ (Set.Iic (0 : ℝ)) ≤ hyperExp2Law 1 e.rate₁ e.rate₁ (Set.Iic 0) := by
        simp [hyperExp2Law]
      exact le_antisymm (hle.trans_eq (hyperExp2Law_pos hv.rate₁_pos hv.rate₁_pos)) zero_le
    have h2 : expMeasure e.rate₂ (Set.Iic (0 : ℝ)) = 0 := by
      have hle : expMeasure e.rate₂ (Set.Iic (0 : ℝ)) ≤ hyperExp2Law 1 e.rate₂ e.rate₂ (Set.Iic 0) := by
        simp [hyperExp2Law]
      exact le_antisymm (hle.trans_eq (hyperExp2Law_pos hv.rate₂_pos hv.rate₂_pos)) zero_le
    simp [TwoPhaseEpisodes.law, h1, h2]
  -- Part 1: `U = 0` term `≤ e.longer E s * E (e.rate * s)`.
  have hpart1 : P ({ω | s < V ω} ∩ {ω | U ω = 0})
      ≤ ENNReal.ofReal (e.longer E s * E (e.rate * s)) := by
    change P (V ⁻¹' Set.Ioi s ∩ U ⁻¹' {0}) ≤ _
    rw [hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi (measurableSet_singleton 0),
      ← Measure.map_apply_of_aemeasurable hlawU.aemeasurable (measurableSet_singleton 0),
      hlawU.map_eq, ENNReal.ofReal_mul (hv.longer_nonneg hE hs)]
    refine mul_le_mul' (hv.measure_gt_le hE hX 0 hs) ?_
    have hzero_le : GenerativeWorld.pauseLaw (Real.toNNReal (e.rate * s)) e.law {0}
        ≤ ENNReal.ofReal (Real.exp (-(e.rate * s))) := by
      rw [GenerativeWorld.pauseLaw, Measure.sum_apply _ (measurableSet_singleton 0),
        tsum_eq_zero_add' CompleteLattice.summable]
      have hrest : ∑' n : ℕ, (poissonMeasure (Real.toNNReal (e.rate * s)) {n + 1}
          • GenerativeWorld.sumLaw e.law (n + 1)) {0} = 0 := by
        refine tsum_eq_zero_iff.mpr fun n => ?_
        simp only [smul_apply, smul_eq_mul]
        have hle0 : GenerativeWorld.sumLaw e.law (n + 1) {0} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr le_rfl)
            (sumLaw_Iic_zero hlaw_Iic0 (Nat.succ_pos n))
        rw [hle0, mul_zero]
      rw [hrest, add_zero]
      simp [GenerativeWorld.sumLaw, poissonMeasure_singleton, hcnt]
    exact hzero_le.trans (ENNReal.ofReal_le_ofReal (hE _ (mul_nonneg hv.rate_nonneg hs)))
  -- Part 2: `0 < U` term via Tonelli + `measure_backlogM_gt_le_of_load`.
  have h1r : 0 < 1 - e.ratio := sub_pos.mpr (by
    unfold TwoPhaseEpisodes.ratio; exact (div_lt_one hv.tilt_pos).mpr hv.stable)
  have hM0 : 0 ≤ e.mgf := zero_le_one.trans hv.subExp.one_le_M
  have hZ0 : 0 ≤ e.load / (1 - e.ratio) := div_nonneg hv.load_nonneg h1r.le
  have hload_bd : ∀ B, 0 ≤ B → P {ω | B < V ω}
      ≤ ENNReal.ofReal (e.load / (1 - e.ratio) * Real.exp (-e.tilt * B)) := fun B hB => by
    have hT : ∀ z, 0 ≤ z → ∫⁻ y, ENNReal.ofReal (y - z) ∂e.law
        ≤ ENNReal.ofReal (e.mean * Real.exp (-e.tilt * z)) := fun z hz => by
      refine (hv.lintegral_excess_le hz).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : Real.exp (-e.rate₁ * z) ≤ Real.exp (-e.tilt * z) :=
        Real.exp_le_exp.mpr (by nlinarith [hv.tilt_lt₁])
      have h2 : Real.exp (-e.rate₂ * z) ≤ Real.exp (-e.tilt * z) :=
        Real.exp_le_exp.mpr (by nlinarith [hv.tilt_lt₂])
      have hw1 : 0 ≤ e.weight / e.rate₁ := div_nonneg hv.weight_nonneg hv.rate₁_pos.le
      have hw2 : 0 ≤ (1 - e.weight) / e.rate₂ := div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le
      unfold TwoPhaseEpisodes.mean
      nlinarith
    have hmean0 : 0 ≤ e.mean := add_nonneg (div_nonneg hv.weight_nonneg hv.rate₁_pos.le)
      (div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le)
    simpa [TwoPhaseEpisodes.load, TwoPhaseEpisodes.ratio] using
      measure_backlogM_gt_le_of_load hX hv.subExp hmean0 hT hv.stable 0 hB
  have hpart2 : P {ω | 0 < V ω ∧ s < V ω + U ω ∧ 0 < U ω}
      ≤ ENNReal.ofReal ((e.load / (1 - e.ratio)) * E ((e.tilt - e.rate * (e.mgf - 1)) * s)
          * min 1 (e.rate * e.mgf * s)) := by
    let S : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ s < q.1 + q.2 ∧ 0 < q.2}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          (measurableSet_lt measurable_const measurable_snd))
    have hton : P {ω | 0 < V ω ∧ s < V ω + U ω ∧ 0 < U ω}
        = ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | 0 < V ω ∧ s - u < V ω}
            ∂(GenerativeWorld.pauseLaw (Real.toNNReal (e.rate * s)) e.law) := by
      have _ : IsProbabilityMeasure (P.map V) :=
        (Measure.isProbabilityMeasure_map_iff hV_aem).mpr inferInstance
      have _ : IsProbabilityMeasure (P.map U) :=
        (Measure.isProbabilityMeasure_map_iff hlawU.aemeasurable).mpr inferInstance
      change P ((fun ω => (V ω, U ω)) ⁻¹' S) = _
      rw [← Measure.map_apply_of_aemeasurable (hV_aem.prodMk hlawU.aemeasurable) hS,
        (indepFun_iff_map_prod_eq_prod_map_map hV_aem hlawU.aemeasurable).mp hind,
        Measure.prod_apply_symm hS, hlawU.map_eq, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u => ?_
      by_cases hu : 0 < u
      · rw [Set.indicator_of_mem hu, Measure.map_apply_of_aemeasurable hV_aem
          (measurable_prodMk_right hS)]
        congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hu, and_true]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      · rw [Set.indicator_of_notMem hu]
        have hempty : (fun x : ℝ => (x, u)) ⁻¹' S = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hu h.2.2
        rw [hempty, measure_empty]
    rw [hton]
    have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
        P {ω | 0 < V ω ∧ s - u < V ω}
          ≤ ENNReal.ofReal (e.load / (1 - e.ratio) * Real.exp (-e.tilt * s))
            * ENNReal.ofReal (Real.exp (e.tilt * u)) := fun u _ => by
      rw [← ENNReal.ofReal_mul (mul_nonneg hZ0 (Real.exp_pos _).le), mul_assoc, ← Real.exp_add,
        show -e.tilt * s + e.tilt * u = -e.tilt * (s - u) by ring]
      by_cases hsu : 0 ≤ s - u
      · exact (measure_mono fun _ h => And.right h).trans (hload_bd (s - u) hsu)
      · have hexp_ge : 1 ≤ Real.exp (-e.tilt * (s - u)) :=
          Real.one_le_exp (by nlinarith [hv.tilt_pos])
        refine ((measure_mono fun _ h => And.left h).trans (hload_bd 0 le_rfl)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_zero, Real.exp_zero, mul_one]
        exact le_mul_of_one_le_right hZ0 hexp_ge
    calc ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | 0 < V ω ∧ s - u < V ω}
            ∂(GenerativeWorld.pauseLaw (Real.toNNReal (e.rate * s)) e.law)
        ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (e.load / (1 - e.ratio) * Real.exp (-e.tilt * s))
              * ENNReal.ofReal (Real.exp (e.tilt * u))
            ∂(GenerativeWorld.pauseLaw (Real.toNNReal (e.rate * s)) e.law) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hpt)
      _ = ENNReal.ofReal (e.load / (1 - e.ratio) * Real.exp (-e.tilt * s))
            * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (e.tilt * u))
                ∂(GenerativeWorld.pauseLaw (Real.toNNReal (e.rate * s)) e.law) :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (e.load / (1 - e.ratio) * Real.exp (-e.tilt * s))
            * ENNReal.ofReal (Real.exp ((e.rate * s) * (e.mgf - 1))
                - Real.exp (-(e.rate * s))) := by
          refine mul_le_mul' le_rfl ?_
          simpa [hcnt] using pauseLaw_setLIntegral_Ioi_exp_le (Real.toNNReal (e.rate * s)) hv.subExp
      _ = ENNReal.ofReal ((e.load / (1 - e.ratio))
            * Real.exp (-((e.tilt - e.rate * (e.mgf - 1)) * s))
            * (1 - Real.exp (-(e.rate * e.mgf * s)))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hZ0 (Real.exp_pos _).le)]
          congr 1
          have h1 : Real.exp (-e.tilt * s) * Real.exp (e.rate * s * (e.mgf - 1))
              = Real.exp (-((e.tilt - e.rate * (e.mgf - 1)) * s)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (-e.tilt * s) * Real.exp (-(e.rate * s))
              = Real.exp (-((e.tilt - e.rate * (e.mgf - 1)) * s))
                * Real.exp (-(e.rate * e.mgf * s)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have h3 : e.load / (1 - e.ratio) * Real.exp (-e.tilt * s)
                * (Real.exp (e.rate * s * (e.mgf - 1)) - Real.exp (-(e.rate * s)))
              = e.load / (1 - e.ratio)
                * (Real.exp (-e.tilt * s) * Real.exp (e.rate * s * (e.mgf - 1))
                  - Real.exp (-e.tilt * s) * Real.exp (-(e.rate * s))) := by ring
          rw [h3, h1, h2]; ring
      _ ≤ ENNReal.ofReal ((e.load / (1 - e.ratio)) * E ((e.tilt - e.rate * (e.mgf - 1)) * s)
            * min 1 (e.rate * e.mgf * s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdec : 0 ≤ (e.tilt - e.rate * (e.mgf - 1)) * s :=
            mul_nonneg (sub_nonneg.mpr hv.stable.le) hs
          have hE_ge := hE _ hdec
          have h1m_nn : 0 ≤ 1 - Real.exp (-(e.rate * e.mgf * s)) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg (mul_nonneg hv.rate_nonneg hM0) hs)))
          have h1m_le : 1 - Real.exp (-(e.rate * e.mgf * s)) ≤ min 1 (e.rate * e.mgf * s) :=
            le_min (by linarith [Real.exp_pos (-(e.rate * e.mgf * s))])
              (by linarith [Real.add_one_le_exp (-(e.rate * e.mgf * s))])
          have hE0 : 0 ≤ E ((e.tilt - e.rate * (e.mgf - 1)) * s) :=
            (Real.exp_pos _).le.trans hE_ge
          calc (e.load / (1 - e.ratio)) * Real.exp (-((e.tilt - e.rate * (e.mgf - 1)) * s))
                * (1 - Real.exp (-(e.rate * e.mgf * s)))
              ≤ (e.load / (1 - e.ratio)) * E ((e.tilt - e.rate * (e.mgf - 1)) * s)
                * (1 - Real.exp (-(e.rate * e.mgf * s))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge hZ0) h1m_nn
            _ ≤ _ := mul_le_mul_of_nonneg_left h1m_le (mul_nonneg hZ0 hE0)
  have hdec : 0 ≤ (e.tilt - e.rate * (e.mgf - 1)) * s :=
    mul_nonneg (sub_nonneg.mpr hv.stable.le) hs
  have hE1 : 0 ≤ E (e.rate * s) := (Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate_nonneg hs))
  have hE2 : 0 ≤ E ((e.tilt - e.rate * (e.mgf - 1)) * s) := (Real.exp_pos _).le.trans (hE _ hdec)
  have hmin0 : 0 ≤ min 1 (e.rate * e.mgf * s) := le_min zero_le_one (mul_nonneg (mul_nonneg hv.rate_nonneg hM0) hs)
  rw [ENNReal.ofReal_add (mul_nonneg (hv.longer_nonneg hE hs) hE1)
    (mul_nonneg (mul_nonneg hZ0 hE2) hmin0)]
  exact (measure_mono_ae hcov).trans ((measure_union_le _ _).trans (add_le_add hpart1 hpart2))

/-- Closed-form Cramér two-time positive-backlog bound `epTwiceCramer e E s`. -/
def epTwiceCramer (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (s : ℝ) : ℝ :=
  min e.load (epBusyCramer e E s + e.load ^ 2)

/-- Closed-form Cramér three-time positive-backlog bound with independent total span `s₁₂`. -/
def epThreeCramer (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (s₁ s₂ s₁₂ : ℝ) : ℝ :=
  min (epTwiceCramer e E s₁₂)
    (epBusyCramer e E s₁₂ + epBusyCramer e E s₁ * e.load
      + e.load * epBusyCramer e E s₂ + e.load ^ 3)

theorem epTwiceCramer_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ epTwiceCramer e E s :=
  le_min hv.load_nonneg (add_nonneg (epBusyCramer_nonneg hv hE hs) (sq_nonneg _))

theorem epThreeCramer_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {s₁ s₂ s₁₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁₂ : 0 ≤ s₁₂) :
    0 ≤ epThreeCramer e E s₁ s₂ s₁₂ := by
  have hl := hv.load_nonneg
  have h12 := epBusyCramer_nonneg hv hE hs₁₂
  have h1 := epBusyCramer_nonneg hv hE hs₁
  have h2 := epBusyCramer_nonneg hv hE hs₂
  exact le_min (epTwiceCramer_nonneg hv hE hs₁₂) (by positivity)

theorem measure_epTwo_cramer_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P)
    {t₀ t₁ s : Time} (hs : 0 ≤ s) (ht : t₀ + s ≤ t₁) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ ENNReal.ofReal (epTwiceCramer e E s) := by
  rw [epTwiceCramer, ENNReal.ofReal_min]
  refine le_min ((measure_mono fun _ h => And.left h).trans (hv.measure_pos_le hX t₀)) ?_
  refine (measure_two_backlogM_pos_le_posBusy hX hv.subExp hv.stable hs ht).trans ?_
  rw [ENNReal.ofReal_add (epBusyCramer_nonneg hv hE hs) (sq_nonneg _),
    ENNReal.ofReal_pow hv.load_nonneg]
  exact add_le_add (measure_pos_backlog_add_inc_gt_le hv hE hX hs)
    (pow_le_pow_left' (hv.measure_pos_le hX 0) 2)

theorem measure_epThree_cramer_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P)
    {t₀ t₁ t₂ s₁ s₂ s₁₂ : Time} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁₂ : s₁ ≤ s₁₂)
    (ht₁ : t₀ + s₁ ≤ t₁) (ht₂ : t₁ + s₂ ≤ t₂) (ht₁₂ : t₀ + s₁₂ ≤ t₂) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ ENNReal.ofReal (epThreeCramer e E s₁ s₂ s₁₂) := by
  have hs12_nn : 0 ≤ s₁₂ := hs₁.trans hs₁₂
  rw [epThreeCramer, ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine le_trans ?_ (measure_epTwo_cramer_le hv hE hX hs12_nn ht₁₂)
    exact measure_mono fun _ ⟨h0, _, h2⟩ => ⟨h0, h2⟩
  refine (measure_three_backlogM_pos_le_posBusy hX hv.subExp hv.stable hs₁ hs₂ hs₁₂
    ht₁ ht₂ ht₁₂).trans ?_
  have hl := hv.load_nonneg
  have hb12 := epBusyCramer_nonneg hv hE hs12_nn
  have hb1 := epBusyCramer_nonneg hv hE hs₁
  have hb2 := epBusyCramer_nonneg hv hE hs₂
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hb12 (by positivity),
    ENNReal.ofReal_mul hb1, ENNReal.ofReal_mul hl, ENNReal.ofReal_pow hl]
  exact add_le_add (add_le_add (add_le_add
    (measure_pos_backlog_add_inc_gt_le hv hE hX hs12_nn)
    (mul_le_mul' (measure_pos_backlog_add_inc_gt_le hv hE hX hs₁) (hv.measure_pos_le hX 0)))
    (mul_le_mul' (hv.measure_pos_le hX 0) (measure_pos_backlog_add_inc_gt_le hv hE hX hs₂)))
    (pow_le_pow_left' (hv.measure_pos_le hX 0) 3)

/-- Single-attempt episode-loss bound `lossOnceBound o m c l`. -/
def lossOnceBound (o m c l : TwoPhaseEpisodes) : ℝ :=
  min 1 (o.load + (m.load + c.load) * l.load)

/-- Cramér two-time storm-union bound `stormTwiceCramer E m c s`. -/
def stormTwiceCramer (E : ℝ → ℝ) (m c : TwoPhaseEpisodes) (s : ℝ) : ℝ :=
  min (m.load + c.load) (epTwiceCramer m E s + epTwiceCramer c E s + 2 * (m.load * c.load))

/-- Cramér two-time `EpisodeLoss` bound `lossTwiceCramer E o m c l s`. -/
def lossTwiceCramer (E : ℝ → ℝ) (o m c l : TwoPhaseEpisodes) (s : ℝ) : ℝ :=
  min (lossOnceBound o m c l)
    (epTwiceCramer o E s + stormTwiceCramer E m c s * epTwiceCramer l E s
      + 2 * (o.load * ((m.load + c.load) * l.load)))

/-- Cramér three-time storm-union bound `stormThreeCramer E m c s₁ s₂ s₁₂`. -/
def stormThreeCramer (E : ℝ → ℝ) (m c : TwoPhaseEpisodes) (s₁ s₂ s₁₂ : ℝ) : ℝ :=
  min (stormTwiceCramer E m c s₁₂)
    (epThreeCramer m E s₁ s₂ s₁₂ + epThreeCramer c E s₁ s₂ s₁₂
      + (epTwiceCramer m E s₁ + epTwiceCramer m E s₁₂ + epTwiceCramer m E s₂) * c.load
      + m.load * (epTwiceCramer c E s₂ + epTwiceCramer c E s₁₂ + epTwiceCramer c E s₁))

/-- Cramér three-time `EpisodeLoss` bound `lossThreeCramer E o m c l s₁ s₂ s₁₂`. -/
def lossThreeCramer (E : ℝ → ℝ) (o m c l : TwoPhaseEpisodes) (s₁ s₂ s₁₂ : ℝ) : ℝ :=
  let g1 := (m.load + c.load) * l.load
  let g2 (s : ℝ) := stormTwiceCramer E m c s * epTwiceCramer l E s
  min (lossTwiceCramer E o m c l s₁₂)
    (epThreeCramer o E s₁ s₂ s₁₂ + stormThreeCramer E m c s₁ s₂ s₁₂ * epThreeCramer l E s₁ s₂ s₁₂
      + (epTwiceCramer o E s₁ + epTwiceCramer o E s₁₂ + epTwiceCramer o E s₂) * g1
      + o.load * (g2 s₂ + g2 s₁₂ + g2 s₁))

theorem lossOnceBound_nonneg {o m c l : TwoPhaseEpisodes}
    (ho : o.Valid) (hm : m.Valid) (hc : c.Valid) (hl : l.Valid) :
    0 ≤ lossOnceBound o m c l := by
  have := ho.load_nonneg; have := hm.load_nonneg; have := hc.load_nonneg; have := hl.load_nonneg
  exact le_min zero_le_one (by positivity)

theorem stormTwiceCramer_nonneg {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {m c : TwoPhaseEpisodes} (hm : m.Valid) (hc : c.Valid) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ stormTwiceCramer E m c s := by
  have := hm.load_nonneg; have := hc.load_nonneg
  have := epTwiceCramer_nonneg hm hE hs; have := epTwiceCramer_nonneg hc hE hs
  exact le_min (by positivity) (by positivity)

theorem lossTwiceCramer_nonneg {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {o m c l : TwoPhaseEpisodes} (ho : o.Valid) (hm : m.Valid) (hc : c.Valid) (hl : l.Valid)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lossTwiceCramer E o m c l s := by
  have := ho.load_nonneg; have := hm.load_nonneg; have := hc.load_nonneg; have := hl.load_nonneg
  have := epTwiceCramer_nonneg ho hE hs; have := epTwiceCramer_nonneg hl hE hs
  have := stormTwiceCramer_nonneg hE hm hc hs
  exact le_min (lossOnceBound_nonneg ho hm hc hl) (by positivity)

theorem stormThreeCramer_nonneg {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {m c : TwoPhaseEpisodes} (hm : m.Valid) (hc : c.Valid)
    {s₁ s₂ s₁₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁₂ : 0 ≤ s₁₂) :
    0 ≤ stormThreeCramer E m c s₁ s₂ s₁₂ := by
  have := hm.load_nonneg; have := hc.load_nonneg
  have := epThreeCramer_nonneg hm hE hs₁ hs₂ hs₁₂; have := epThreeCramer_nonneg hc hE hs₁ hs₂ hs₁₂
  have := epTwiceCramer_nonneg hm hE hs₁; have := epTwiceCramer_nonneg hm hE hs₂
  have := epTwiceCramer_nonneg hm hE hs₁₂; have := epTwiceCramer_nonneg hc hE hs₁
  have := epTwiceCramer_nonneg hc hE hs₂; have := epTwiceCramer_nonneg hc hE hs₁₂
  exact le_min (stormTwiceCramer_nonneg hE hm hc hs₁₂) (by positivity)

theorem lossThreeCramer_nonneg {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {o m c l : TwoPhaseEpisodes} (ho : o.Valid) (hm : m.Valid) (hc : c.Valid) (hl : l.Valid)
    {s₁ s₂ s₁₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁₂ : 0 ≤ s₁₂) :
    0 ≤ lossThreeCramer E o m c l s₁ s₂ s₁₂ := by
  have := ho.load_nonneg; have := hm.load_nonneg; have := hc.load_nonneg; have := hl.load_nonneg
  have := epThreeCramer_nonneg ho hE hs₁ hs₂ hs₁₂; have := epThreeCramer_nonneg hl hE hs₁ hs₂ hs₁₂
  have := epTwiceCramer_nonneg ho hE hs₁; have := epTwiceCramer_nonneg ho hE hs₂
  have := epTwiceCramer_nonneg ho hE hs₁₂; have := epTwiceCramer_nonneg hl hE hs₁
  have := epTwiceCramer_nonneg hl hE hs₂; have := epTwiceCramer_nonneg hl hE hs₁₂
  have := stormTwiceCramer_nonneg hE hm hc hs₁; have := stormTwiceCramer_nonneg hE hm hc hs₂
  have := stormTwiceCramer_nonneg hE hm hc hs₁₂
  have := stormThreeCramer_nonneg hE hm hc hs₁ hs₂ hs₁₂
  exact le_min (lossTwiceCramer_nonneg hE ho hm hc hl hs₁₂) (by positivity)

/-- Single-attempt `EpisodeLoss` bound `lossOnceBound o m c l`. -/
theorem measure_one_episodeLoss_cramer_le {o m c l : TwoPhaseEpisodes} {Y : Ω → LossPaths}
    (hY : LossModel o m c l Y P) (τ : MessageTimes) :
    P {ω | EpisodeLoss (Y ω) τ} ≤ ENNReal.ofReal (lossOnceBound o m c l) := by
  have _ : IsProbabilityMeasure P := hY.outage.prob
  unfold lossOnceBound; rw [ENNReal.ofReal_min]
  refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
  have ho := hY.outage_valid.load_nonneg; have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg; have hl := hY.burst_valid.load_nonneg
  rw [ENNReal.ofReal_add ho (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add hm hc]
  have hpos_m : ∀ t : ℝ, MeasurableSet {x : ℝ → ℝ | 0 < backlogM x t} := fun t =>
    measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
  have hcov : {ω | EpisodeLoss (Y ω) τ}
      ⊆ {ω | 0 < backlogM (Y ω).1 τ.1}
        ∪ ((fun ω => (Y ω).2.1) ⁻¹' {x | 0 < backlogM x.1 τ.2.1 ∨ 0 < backlogM x.2 τ.2.2}
          ∩ (fun ω => (Y ω).2.2) ⁻¹' {x | 0 < backlogM x τ.2.1}) := fun _ h => h
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
    (hY.outage_valid.measure_pos_le hY.outage τ.1) ?_))
  have hind := hY.indep_burst.measure_inter_preimage_eq_mul
    {x | 0 < backlogM x.1 τ.2.1 ∨ 0 < backlogM x.2 τ.2.2} {x | 0 < backlogM x τ.2.1}
    ((measurable_fst (hpos_m τ.2.1)).union (measurable_snd (hpos_m τ.2.2))) (hpos_m τ.2.1)
  rw [hind]
  refine mul_le_mul' ?_ (hY.burst_valid.measure_pos_le hY.burst τ.2.1)
  exact (measure_union_le _ _).trans (add_le_add
    (hY.medium_valid.measure_pos_le hY.medium τ.2.1)
    (hY.channel_valid.measure_pos_le hY.channel τ.2.2))

/-- Two-time storm-union bound `stormTwiceCramer`. -/
theorem measure_two_stormUnion_cramer_le {o m c l : TwoPhaseEpisodes} {Y : Ω → LossPaths}
    (hY : LossModel o m c l Y P) {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {τ τ' : MessageTimes} {s : ℝ} (hs : 0 ≤ s) (h : SpacedBy τ τ' s) :
    P {ω | (0 < backlogM (Y ω).2.1.1 τ.2.1 ∨ 0 < backlogM (Y ω).2.1.2 τ.2.2)
        ∧ (0 < backlogM (Y ω).2.1.1 τ'.2.1 ∨ 0 < backlogM (Y ω).2.1.2 τ'.2.2)}
      ≤ ENNReal.ofReal (stormTwiceCramer E m c s) := by
  have hm := hY.medium_valid.load_nonneg; have hc := hY.channel_valid.load_nonneg
  have hm₂ := epTwiceCramer_nonneg hY.medium_valid hE hs
  have hc₂ := epTwiceCramer_nonneg hY.channel_valid hE hs
  unfold stormTwiceCramer; rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · rw [ENNReal.ofReal_add hm hc]
    exact (measure_mono fun _ h => And.left h).trans ((measure_union_le _ _).trans (add_le_add
      (hY.medium_valid.measure_pos_le hY.medium τ.2.1)
      (hY.channel_valid.measure_pos_le hY.channel τ.2.2)))
  · have hpos_m : ∀ t : ℝ, MeasurableSet {x : ℝ → ℝ | 0 < backlogM x t} := fun t =>
      measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
    have hcov : {ω | (0 < backlogM (Y ω).2.1.1 τ.2.1 ∨ 0 < backlogM (Y ω).2.1.2 τ.2.2)
          ∧ (0 < backlogM (Y ω).2.1.1 τ'.2.1 ∨ 0 < backlogM (Y ω).2.1.2 τ'.2.2)}
        ⊆ {ω | 0 < backlogM (Y ω).2.1.1 τ.2.1 ∧ 0 < backlogM (Y ω).2.1.1 τ'.2.1}
          ∪ {ω | 0 < backlogM (Y ω).2.1.2 τ.2.2 ∧ 0 < backlogM (Y ω).2.1.2 τ'.2.2}
          ∪ (((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τ.2.1}
              ∩ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τ'.2.2})
            ∪ ((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τ'.2.1}
              ∩ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τ.2.2})) := by
      rintro ω ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
    rw [ENNReal.ofReal_add (add_nonneg hm₂ hc₂) (by positivity), ENNReal.ofReal_add hm₂ hc₂,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hm, ENNReal.ofReal_ofNat, two_mul]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        (measure_epTwo_cramer_le hY.medium_valid hE hY.medium hs h.2.1)
        (measure_epTwo_cramer_le hY.channel_valid hE hY.channel hs h.2.2))) ?_))
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [hY.indep_storm.measure_inter_preimage_eq_mul _ _ (hpos_m τ.2.1) (hpos_m τ'.2.2)]
      exact mul_le_mul' (hY.medium_valid.measure_pos_le hY.medium τ.2.1)
        (hY.channel_valid.measure_pos_le hY.channel τ'.2.2)
    · rw [hY.indep_storm.measure_inter_preimage_eq_mul _ _ (hpos_m τ'.2.1) (hpos_m τ.2.2)]
      exact mul_le_mul' (hY.medium_valid.measure_pos_le hY.medium τ'.2.1)
        (hY.channel_valid.measure_pos_le hY.channel τ.2.2)

/-- Reusable 8-case expansion for `P((A₀ ∪ B₀) ∩ (A₁ ∪ B₁) ∩ (A₂ ∪ B₂))` when `X ⊥ Y`. -/
private theorem eval_measure_three_union_indep_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} (hind : IndepFun X Y P)
    {A₀ A₁ A₂ : Set α} {B₀ B₁ B₂ : Set β}
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hB₀ : MeasurableSet B₀) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    {a₁ a₂_01 a₂_02 a₂_12 a₃ b₁ b₂_01 b₂_02 b₂_12 b₃ : ℝ≥0∞}
    (ha0 : P (X ⁻¹' A₀) ≤ a₁) (ha1 : P (X ⁻¹' A₁) ≤ a₁) (ha2 : P (X ⁻¹' A₂) ≤ a₁)
    (ha01 : P (X ⁻¹' (A₀ ∩ A₁)) ≤ a₂_01) (ha02 : P (X ⁻¹' (A₀ ∩ A₂)) ≤ a₂_02)
    (ha12 : P (X ⁻¹' (A₁ ∩ A₂)) ≤ a₂_12) (ha3 : P (X ⁻¹' (A₀ ∩ A₁ ∩ A₂)) ≤ a₃)
    (hb0 : P (Y ⁻¹' B₀) ≤ b₁) (hb1 : P (Y ⁻¹' B₁) ≤ b₁) (hb2 : P (Y ⁻¹' B₂) ≤ b₁)
    (hb01 : P (Y ⁻¹' (B₀ ∩ B₁)) ≤ b₂_01) (hb02 : P (Y ⁻¹' (B₀ ∩ B₂)) ≤ b₂_02)
    (hb12 : P (Y ⁻¹' (B₁ ∩ B₂)) ≤ b₂_12) (hb3 : P (Y ⁻¹' (B₀ ∩ B₁ ∩ B₂)) ≤ b₃) :
    P ((X ⁻¹' A₀ ∪ Y ⁻¹' B₀) ∩ (X ⁻¹' A₁ ∪ Y ⁻¹' B₁) ∩ (X ⁻¹' A₂ ∪ Y ⁻¹' B₂))
      ≤ a₃ + b₃ + (a₂_01 + a₂_02 + a₂_12) * b₁ + a₁ * (b₂_12 + b₂_02 + b₂_01) := by
  have hcov : (X ⁻¹' A₀ ∪ Y ⁻¹' B₀) ∩ (X ⁻¹' A₁ ∪ Y ⁻¹' B₁) ∩ (X ⁻¹' A₂ ∪ Y ⁻¹' B₂)
      ⊆ (X ⁻¹' (A₀ ∩ A₁ ∩ A₂) ∪ Y ⁻¹' (B₀ ∩ B₁ ∩ B₂))
        ∪ ((X ⁻¹' (A₀ ∩ A₁) ∩ Y ⁻¹' B₂) ∪ (X ⁻¹' (A₀ ∩ A₂) ∩ Y ⁻¹' B₁)
            ∪ (X ⁻¹' (A₁ ∩ A₂) ∩ Y ⁻¹' B₀))
        ∪ ((X ⁻¹' A₀ ∩ Y ⁻¹' (B₁ ∩ B₂)) ∪ (X ⁻¹' A₁ ∩ Y ⁻¹' (B₀ ∩ B₂))
            ∪ (X ⁻¹' A₂ ∩ Y ⁻¹' (B₀ ∩ B₁))) := by
    rintro ω ⟨⟨h0 | h0, h1 | h1⟩, h2 | h2⟩
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h0, h1⟩, h2⟩))
    · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨⟨h0, h1⟩, h2⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨h0, h2⟩, h1⟩)))
    · exact Or.inr (Or.inl (Or.inl ⟨h0, h1, h2⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨⟨h1, h2⟩, h0⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨h1, h0, h2⟩))
    · exact Or.inr (Or.inr ⟨h2, h0, h1⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h0, h1⟩, h2⟩))
  have hmul : ∀ {S : Set α} {T : Set β}, MeasurableSet S → MeasurableSet T →
      P (X ⁻¹' S ∩ Y ⁻¹' T) = P (X ⁻¹' S) * P (Y ⁻¹' T) :=
    fun {S T} hS hT => hind.measure_inter_preimage_eq_mul S T hS hT
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add ha3 hb3)) ?_)
    rw [add_mul, add_mul]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [hmul (hA₀.inter hA₁) hB₂]; exact mul_le_mul' ha01 hb2
    · rw [hmul (hA₀.inter hA₂) hB₁]; exact mul_le_mul' ha02 hb1
    · rw [hmul (hA₁.inter hA₂) hB₀]; exact mul_le_mul' ha12 hb0
  · rw [mul_add, mul_add]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [hmul hA₀ (hB₁.inter hB₂)]; exact mul_le_mul' ha0 hb12
    · rw [hmul hA₁ (hB₀.inter hB₂)]; exact mul_le_mul' ha1 hb02
    · rw [hmul hA₂ (hB₀.inter hB₁)]; exact mul_le_mul' ha2 hb01

/-- **Closed-form Cramér two-time `EpisodeLoss` bound**. -/
theorem measure_two_episodeLoss_cramer_le {o m c l : TwoPhaseEpisodes} {Y : Ω → LossPaths}
    (hY : LossModel o m c l Y P) {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {τ τ' : MessageTimes} {s : ℝ} (hs : 0 ≤ s) (h : SpacedBy τ τ' s) :
    P {ω | EpisodeLoss (Y ω) τ ∧ EpisodeLoss (Y ω) τ'}
      ≤ ENNReal.ofReal (lossTwiceCramer E o m c l s) := by
  have ho := hY.outage_valid.load_nonneg; have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg; have hl := hY.burst_valid.load_nonneg
  have ho₂ := epTwiceCramer_nonneg hY.outage_valid hE hs
  have hl₂ := epTwiceCramer_nonneg hY.burst_valid hE hs
  have hst₂ := stormTwiceCramer_nonneg hE hY.medium_valid hY.channel_valid hs
  unfold lossTwiceCramer; rw [ENNReal.ofReal_min]
  refine le_min ((measure_mono fun _ h => And.left h).trans (measure_one_episodeLoss_cramer_le hY τ)) ?_
  have hpos_m : ∀ t : ℝ, MeasurableSet {x : ℝ → ℝ | 0 < backlogM x t} := fun t =>
    measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
  let stAt : MessageTimes → Set ((ℝ → ℝ) × (ℝ → ℝ)) := fun t =>
    {x | 0 < backlogM x.1 t.2.1 ∨ 0 < backlogM x.2 t.2.2}
  have hst_m : ∀ t, MeasurableSet (stAt t) := fun t =>
    (measurable_fst (hpos_m t.2.1)).union (measurable_snd (hpos_m t.2.2))
  let gtAt : MessageTimes → Set (((ℝ → ℝ) × (ℝ → ℝ)) × (ℝ → ℝ)) := fun t =>
    {y | y.1 ∈ stAt t ∧ 0 < backlogM y.2 t.2.1}
  have hgt_m : ∀ t, MeasurableSet (gtAt t) := fun t =>
    (measurable_fst (hst_m t)).inter (measurable_snd (hpos_m t.2.1))
  have hgt1 : ∀ t, P ((fun ω => (Y ω).2) ⁻¹' gtAt t)
      ≤ ENNReal.ofReal ((m.load + c.load) * l.load) := fun t => by
    rw [show (fun ω => (Y ω).2) ⁻¹' gtAt t
        = (fun ω => (Y ω).2.1) ⁻¹' stAt t
          ∩ (fun ω => (Y ω).2.2) ⁻¹' {x | 0 < backlogM x t.2.1} from rfl,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _ (hst_m t) (hpos_m t.2.1),
      ENNReal.ofReal_mul (add_nonneg hm hc), ENNReal.ofReal_add hm hc]
    exact mul_le_mul' ((measure_union_le _ _).trans (add_le_add
      (hY.medium_valid.measure_pos_le hY.medium t.2.1)
      (hY.channel_valid.measure_pos_le hY.channel t.2.2)))
      (hY.burst_valid.measure_pos_le hY.burst t.2.1)
  have hgt2 : P ((fun ω => (Y ω).2) ⁻¹' (gtAt τ ∩ gtAt τ'))
      ≤ ENNReal.ofReal (stormTwiceCramer E m c s * epTwiceCramer l E s) := by
    have hind := hY.indep_burst.measure_inter_preimage_eq_mul
      (stAt τ ∩ stAt τ') {x | 0 < backlogM x τ.2.1 ∧ 0 < backlogM x τ'.2.1}
      ((hst_m τ).inter (hst_m τ')) ((hpos_m τ.2.1).inter (hpos_m τ'.2.1))
    rw [show (fun ω => (Y ω).2) ⁻¹' (gtAt τ ∩ gtAt τ')
        = (fun ω => (Y ω).2.1) ⁻¹' (stAt τ ∩ stAt τ')
          ∩ (fun ω => (Y ω).2.2) ⁻¹' {x | 0 < backlogM x τ.2.1 ∧ 0 < backlogM x τ'.2.1} by
        ext ω; simp [gtAt]; tauto,
      hind, ENNReal.ofReal_mul hst₂]
    exact mul_le_mul' (measure_two_stormUnion_cramer_le hY hE hs h)
      (measure_epTwo_cramer_le hY.burst_valid hE hY.burst hs h.2.1)
  have hcov : {ω | EpisodeLoss (Y ω) τ ∧ EpisodeLoss (Y ω) τ'}
      ⊆ {ω | 0 < backlogM (Y ω).1 τ.1 ∧ 0 < backlogM (Y ω).1 τ'.1}
        ∪ ((fun ω => (Y ω).2) ⁻¹' (gtAt τ ∩ gtAt τ'))
        ∪ (((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ.1}
            ∩ (fun ω => (Y ω).2) ⁻¹' gtAt τ')
          ∪ ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ'.1}
            ∩ (fun ω => (Y ω).2) ⁻¹' gtAt τ)) := by
    rintro ω ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  rw [ENNReal.ofReal_add (add_nonneg ho₂ (mul_nonneg hst₂ hl₂)) (by positivity),
    ENNReal.ofReal_add ho₂ (mul_nonneg hst₂ hl₂), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, two_mul, ENNReal.ofReal_mul ho]
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add
      (measure_epTwo_cramer_le hY.outage_valid hE hY.outage hs h.1) hgt2)) ?_))
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [hY.indep_outage.measure_inter_preimage_eq_mul _ _ (hpos_m τ.1) (hgt_m τ')]
    exact mul_le_mul' (hY.outage_valid.measure_pos_le hY.outage τ.1) (hgt1 τ')
  · rw [hY.indep_outage.measure_inter_preimage_eq_mul _ _ (hpos_m τ'.1) (hgt_m τ)]
    exact mul_le_mul' (hY.outage_valid.measure_pos_le hY.outage τ'.1) (hgt1 τ)

/-- **Closed-form Cramér three-time `EpisodeLoss` bound** with independent total span `s₁₂`. -/
theorem measure_three_episodeLoss_cramer_le {o m c l : TwoPhaseEpisodes} {Y : Ω → LossPaths}
    (hY : LossModel o m c l Y P) {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {τ₀ τ₁ τ₂ : MessageTimes} {s₁ s₂ s₁₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁₂ : s₁ ≤ s₁₂)
    (h₁ : SpacedBy τ₀ τ₁ s₁) (h₂ : SpacedBy τ₁ τ₂ s₂) (h₁₂ : SpacedBy τ₀ τ₂ s₁₂) :
    P {ω | EpisodeLoss (Y ω) τ₀ ∧ EpisodeLoss (Y ω) τ₁ ∧ EpisodeLoss (Y ω) τ₂}
      ≤ ENNReal.ofReal (lossThreeCramer E o m c l s₁ s₂ s₁₂) := by
  have hs12_nn : 0 ≤ s₁₂ := hs₁.trans hs₁₂
  unfold lossThreeCramer; dsimp only; rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine le_trans ?_ (measure_two_episodeLoss_cramer_le hY hE hs12_nn h₁₂)
    exact measure_mono fun _ ⟨h0, _, h2⟩ => ⟨h0, h2⟩
  have ho := hY.outage_valid.load_nonneg; have hm := hY.medium_valid.load_nonneg
  have hc := hY.channel_valid.load_nonneg; have hl := hY.burst_valid.load_nonneg
  have hpos_m : ∀ t : ℝ, MeasurableSet {x : ℝ → ℝ | 0 < backlogM x t} := fun t =>
    measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
  let stAt : MessageTimes → Set ((ℝ → ℝ) × (ℝ → ℝ)) := fun t =>
    {x | 0 < backlogM x.1 t.2.1 ∨ 0 < backlogM x.2 t.2.2}
  have hst_m : ∀ t, MeasurableSet (stAt t) := fun t =>
    (measurable_fst (hpos_m t.2.1)).union (measurable_snd (hpos_m t.2.2))
  let gtAt : MessageTimes → Set (((ℝ → ℝ) × (ℝ → ℝ)) × (ℝ → ℝ)) := fun t =>
    {y | y.1 ∈ stAt t ∧ 0 < backlogM y.2 t.2.1}
  have hgt_m : ∀ t, MeasurableSet (gtAt t) := fun t =>
    (measurable_fst (hst_m t)).inter (measurable_snd (hpos_m t.2.1))
  have hst3 : P ((fun ω => (Y ω).2.1) ⁻¹' (stAt τ₀ ∩ stAt τ₁ ∩ stAt τ₂))
      ≤ ENNReal.ofReal (stormThreeCramer E m c s₁ s₂ s₁₂) := by
    unfold stormThreeCramer; rw [ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · refine le_trans ?_ (measure_two_stormUnion_cramer_le hY hE hs12_nn h₁₂)
      exact measure_mono fun _ ⟨⟨h0, _⟩, h2⟩ => ⟨h0, h2⟩
    have hm3 := epThreeCramer_nonneg hY.medium_valid hE hs₁ hs₂ hs12_nn
    have hc3 := epThreeCramer_nonneg hY.channel_valid hE hs₁ hs₂ hs12_nn
    have hm1 := epTwiceCramer_nonneg hY.medium_valid hE hs₁
    have hm12 := epTwiceCramer_nonneg hY.medium_valid hE hs12_nn
    have hm2 := epTwiceCramer_nonneg hY.medium_valid hE hs₂
    have hc1 := epTwiceCramer_nonneg hY.channel_valid hE hs₁
    have hc12 := epTwiceCramer_nonneg hY.channel_valid hE hs12_nn
    have hc2 := epTwiceCramer_nonneg hY.channel_valid hE hs₂
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hm3 hc3,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hm,
      ENNReal.ofReal_add (by positivity) hm2, ENNReal.ofReal_add hm1 hm12,
      ENNReal.ofReal_add (by positivity) hc1, ENNReal.ofReal_add hc2 hc12]
    have hst_eq : (fun ω => (Y ω).2.1) ⁻¹' (stAt τ₀ ∩ stAt τ₁ ∩ stAt τ₂)
        = ((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τ₀.2.1}
            ∪ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τ₀.2.2})
          ∩ ((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τ₁.2.1}
            ∪ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τ₁.2.2})
          ∩ ((fun ω => (Y ω).2.1.1) ⁻¹' {x | 0 < backlogM x τ₂.2.1}
            ∪ (fun ω => (Y ω).2.1.2) ⁻¹' {x | 0 < backlogM x τ₂.2.2}) := rfl
    rw [hst_eq]
    have hm3_bd : P ((fun ω => (Y ω).2.1.1) ⁻¹'
          ({x | 0 < backlogM x τ₀.2.1} ∩ {x | 0 < backlogM x τ₁.2.1} ∩ {x | 0 < backlogM x τ₂.2.1}))
        ≤ ENNReal.ofReal (epThreeCramer m E s₁ s₂ s₁₂) := by
      refine le_trans ?_ (measure_epThree_cramer_le hY.medium_valid hE hY.medium hs₁ hs₂ hs₁₂
        h₁.2.1 h₂.2.1 h₁₂.2.1)
      exact measure_mono fun _ ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩
    have hc3_bd : P ((fun ω => (Y ω).2.1.2) ⁻¹'
          ({x | 0 < backlogM x τ₀.2.2} ∩ {x | 0 < backlogM x τ₁.2.2} ∩ {x | 0 < backlogM x τ₂.2.2}))
        ≤ ENNReal.ofReal (epThreeCramer c E s₁ s₂ s₁₂) := by
      refine le_trans ?_ (measure_epThree_cramer_le hY.channel_valid hE hY.channel hs₁ hs₂ hs₁₂
        h₁.2.2 h₂.2.2 h₁₂.2.2)
      exact measure_mono fun _ ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩
    exact eval_measure_three_union_indep_le hY.indep_storm
      (hpos_m τ₀.2.1) (hpos_m τ₁.2.1) (hpos_m τ₂.2.1)
      (hpos_m τ₀.2.2) (hpos_m τ₁.2.2) (hpos_m τ₂.2.2)
      (hY.medium_valid.measure_pos_le hY.medium τ₀.2.1)
      (hY.medium_valid.measure_pos_le hY.medium τ₁.2.1)
      (hY.medium_valid.measure_pos_le hY.medium τ₂.2.1)
      (measure_epTwo_cramer_le hY.medium_valid hE hY.medium hs₁ h₁.2.1)
      (measure_epTwo_cramer_le hY.medium_valid hE hY.medium hs12_nn h₁₂.2.1)
      (measure_epTwo_cramer_le hY.medium_valid hE hY.medium hs₂ h₂.2.1)
      hm3_bd
      (hY.channel_valid.measure_pos_le hY.channel τ₀.2.2)
      (hY.channel_valid.measure_pos_le hY.channel τ₁.2.2)
      (hY.channel_valid.measure_pos_le hY.channel τ₂.2.2)
      (measure_epTwo_cramer_le hY.channel_valid hE hY.channel hs₁ h₁.2.2)
      (measure_epTwo_cramer_le hY.channel_valid hE hY.channel hs12_nn h₁₂.2.2)
      (measure_epTwo_cramer_le hY.channel_valid hE hY.channel hs₂ h₂.2.2)
      hc3_bd
  have hgt1 : ∀ t, P ((fun ω => (Y ω).2) ⁻¹' gtAt t)
      ≤ ENNReal.ofReal ((m.load + c.load) * l.load) := fun t => by
    rw [show (fun ω => (Y ω).2) ⁻¹' gtAt t
        = (fun ω => (Y ω).2.1) ⁻¹' stAt t
          ∩ (fun ω => (Y ω).2.2) ⁻¹' {x | 0 < backlogM x t.2.1} from rfl,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _ (hst_m t) (hpos_m t.2.1),
      ENNReal.ofReal_mul (add_nonneg hm hc), ENNReal.ofReal_add hm hc]
    exact mul_le_mul' ((measure_union_le _ _).trans (add_le_add
      (hY.medium_valid.measure_pos_le hY.medium t.2.1)
      (hY.channel_valid.measure_pos_le hY.channel t.2.2)))
      (hY.burst_valid.measure_pos_le hY.burst t.2.1)
  have hgt2 : ∀ {t t' : MessageTimes} {s : ℝ} (hs : 0 ≤ s), SpacedBy t t' s →
      P ((fun ω => (Y ω).2) ⁻¹' (gtAt t ∩ gtAt t'))
        ≤ ENNReal.ofReal (stormTwiceCramer E m c s * epTwiceCramer l E s) := fun {t t' s} hs hsp => by
    rw [show (fun ω => (Y ω).2) ⁻¹' (gtAt t ∩ gtAt t')
        = (fun ω => (Y ω).2.1) ⁻¹' (stAt t ∩ stAt t')
          ∩ (fun ω => (Y ω).2.2) ⁻¹' ({x | 0 < backlogM x t.2.1} ∩ {x | 0 < backlogM x t'.2.1}) by
        ext ω; simp [gtAt]; tauto,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _ ((hst_m t).inter (hst_m t'))
        ((hpos_m t.2.1).inter (hpos_m t'.2.1)),
      ENNReal.ofReal_mul (stormTwiceCramer_nonneg hE hY.medium_valid hY.channel_valid hs)]
    exact mul_le_mul' (measure_two_stormUnion_cramer_le hY hE hs hsp)
      (measure_epTwo_cramer_le hY.burst_valid hE hY.burst hs hsp.2.1)
  have hgt3 : P ((fun ω => (Y ω).2) ⁻¹' (gtAt τ₀ ∩ gtAt τ₁ ∩ gtAt τ₂))
      ≤ ENNReal.ofReal (stormThreeCramer E m c s₁ s₂ s₁₂ * epThreeCramer l E s₁ s₂ s₁₂) := by
    rw [show (fun ω => (Y ω).2) ⁻¹' (gtAt τ₀ ∩ gtAt τ₁ ∩ gtAt τ₂)
        = (fun ω => (Y ω).2.1) ⁻¹' (stAt τ₀ ∩ stAt τ₁ ∩ stAt τ₂)
          ∩ (fun ω => (Y ω).2.2) ⁻¹'
            ({x | 0 < backlogM x τ₀.2.1} ∩ ({x | 0 < backlogM x τ₁.2.1} ∩ {x | 0 < backlogM x τ₂.2.1})) by
        ext ω; simp [gtAt]; tauto,
      hY.indep_burst.measure_inter_preimage_eq_mul _ _
        (((hst_m τ₀).inter (hst_m τ₁)).inter (hst_m τ₂))
        ((hpos_m τ₀.2.1).inter ((hpos_m τ₁.2.1).inter (hpos_m τ₂.2.1))),
      ENNReal.ofReal_mul (stormThreeCramer_nonneg hE hY.medium_valid hY.channel_valid hs₁ hs₂ hs12_nn)]
    exact mul_le_mul' hst3
      (measure_epThree_cramer_le hY.burst_valid hE hY.burst hs₁ hs₂ hs₁₂ h₁.2.1 h₂.2.1 h₁₂.2.1)
  have ho3 := epThreeCramer_nonneg hY.outage_valid hE hs₁ hs₂ hs12_nn
  have hl3 := epThreeCramer_nonneg hY.burst_valid hE hs₁ hs₂ hs12_nn
  have hst3n := stormThreeCramer_nonneg hE hY.medium_valid hY.channel_valid hs₁ hs₂ hs12_nn
  have ho1 := epTwiceCramer_nonneg hY.outage_valid hE hs₁
  have ho12 := epTwiceCramer_nonneg hY.outage_valid hE hs12_nn
  have ho2 := epTwiceCramer_nonneg hY.outage_valid hE hs₂
  have hg2_1 := mul_nonneg (stormTwiceCramer_nonneg hE hY.medium_valid hY.channel_valid hs₁)
    (epTwiceCramer_nonneg hY.burst_valid hE hs₁)
  have hg2_2 := mul_nonneg (stormTwiceCramer_nonneg hE hY.medium_valid hY.channel_valid hs₂)
    (epTwiceCramer_nonneg hY.burst_valid hE hs₂)
  have hg2_12 := mul_nonneg (stormTwiceCramer_nonneg hE hY.medium_valid hY.channel_valid hs12_nn)
    (epTwiceCramer_nonneg hY.burst_valid hE hs12_nn)
  have h3a := mul_nonneg hst3n hl3
  have ho123 := add_nonneg (add_nonneg ho1 ho12) ho2
  have hmc_l := mul_nonneg (add_nonneg hm hc) hl
  have hmid1 := mul_nonneg ho123 hmc_l
  have hgs := add_nonneg (add_nonneg hg2_2 hg2_12) hg2_1
  have hmid2 := mul_nonneg ho hgs
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg ho3 h3a) hmid1) hmid2,
    ENNReal.ofReal_add (add_nonneg ho3 h3a) hmid1,
    ENNReal.ofReal_add ho3 h3a,
    ENNReal.ofReal_mul hst3n, ENNReal.ofReal_mul ho123, ENNReal.ofReal_mul ho,
    ENNReal.ofReal_add (add_nonneg ho1 ho12) ho2, ENNReal.ofReal_add ho1 ho12,
    ENNReal.ofReal_add (add_nonneg hg2_2 hg2_12) hg2_1, ENNReal.ofReal_add hg2_2 hg2_12]
  have heq : {ω | EpisodeLoss (Y ω) τ₀ ∧ EpisodeLoss (Y ω) τ₁ ∧ EpisodeLoss (Y ω) τ₂}
      = ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ₀.1}
          ∪ (fun ω => (Y ω).2) ⁻¹' gtAt τ₀)
        ∩ ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ₁.1}
          ∪ (fun ω => (Y ω).2) ⁻¹' gtAt τ₁)
        ∩ ((fun ω => (Y ω).1) ⁻¹' {x | 0 < backlogM x τ₂.1}
          ∪ (fun ω => (Y ω).2) ⁻¹' gtAt τ₂) := by
    ext ω; constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩
  have ho3_bd : P ((fun ω => (Y ω).1) ⁻¹'
        ({x | 0 < backlogM x τ₀.1} ∩ {x | 0 < backlogM x τ₁.1} ∩ {x | 0 < backlogM x τ₂.1}))
      ≤ ENNReal.ofReal (epThreeCramer o E s₁ s₂ s₁₂) := by
    refine le_trans ?_ (measure_epThree_cramer_le hY.outage_valid hE hY.outage hs₁ hs₂ hs₁₂
      h₁.1 h₂.1 h₁₂.1)
    exact measure_mono fun _ ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩
  rw [heq]
  exact eval_measure_three_union_indep_le hY.indep_outage
    (hpos_m τ₀.1) (hpos_m τ₁.1) (hpos_m τ₂.1) (hgt_m τ₀) (hgt_m τ₁) (hgt_m τ₂)
    (hY.outage_valid.measure_pos_le hY.outage τ₀.1)
    (hY.outage_valid.measure_pos_le hY.outage τ₁.1)
    (hY.outage_valid.measure_pos_le hY.outage τ₂.1)
    (measure_epTwo_cramer_le hY.outage_valid hE hY.outage hs₁ h₁.1)
    (measure_epTwo_cramer_le hY.outage_valid hE hY.outage hs12_nn h₁₂.1)
    (measure_epTwo_cramer_le hY.outage_valid hE hY.outage hs₂ h₂.1)
    ho3_bd
    (hgt1 τ₀) (hgt1 τ₁) (hgt1 τ₂) (hgt2 hs₁ h₁) (hgt2 hs12_nn h₁₂) (hgt2 hs₂ h₂)
    (by rw [← ENNReal.ofReal_mul hst3n]; exact hgt3)

end CramerBusyPeriod

/-! ## Section 1D — Exact `K = 1, 2, 3` `(4 + 2, 4)` MDS-FEC + ARQ Joint Loss+Delay Bounds -/

section JointFecArq

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}

/-- Product bound for `S : Finset ι` of independent Bernoulli drop flags (`≤ p ^ S.card`). -/
private theorem measure_finset_drop_le [IsProbabilityMeasure P] {drop : ι → Ω → Bool}
    (hdrop : iIndepFun drop P) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (S : Finset ι) :
    P {ω | ∀ x ∈ S, drop x ω = true} ≤ ENNReal.ofReal (p ^ S.card) := by
  have heq : {ω | ∀ x ∈ S, drop x ω = true} = ⋂ x ∈ S, drop x ⁻¹' {true} := by
    ext ω; simp
  rw [heq, hdrop.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_singleton true),
    ENNReal.ofReal_pow hp0]
  calc ∏ x ∈ S, P (drop x ⁻¹' {true})
      ≤ ∏ _x ∈ S, ENNReal.ofReal p := Finset.prod_le_prod fun x _ => hp x
    _ = ENNReal.ofReal p ^ S.card := Finset.prod_const _

/-- Independence of `W ∈ A` and a finite conjunction `∀ x ∈ S, drop x = true`. -/
private theorem measure_inter_finset_drop_le [IsProbabilityMeasure P] {W : Ω → α}
    {drop : ι → Ω → Bool} (hW : IndepFun W (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p)
    {A : Set α} (hA : MeasurableSet A) (S : Finset ι) :
    P (W ⁻¹' A ∩ {ω | ∀ x ∈ S, drop x ω = true}) ≤ ENNReal.ofReal (p ^ S.card) * P (W ⁻¹' A) := by
  let B : Set (ι → Bool) := {g | ∀ x ∈ S, g x = true}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ x ∈ S, (fun g : ι → Bool => g x) ⁻¹' {true} by ext g; simp [B]]
    exact S.measurableSet_biInter fun x _ => measurable_pi_apply x (measurableSet_singleton true)
  rw [show {ω | ∀ x ∈ S, drop x ω = true} = (fun ω x => drop x ω) ⁻¹' B from rfl,
    hW.measure_inter_preimage_eq_mul A B hA hB, mul_comm]
  exact mul_le_mul' (measure_finset_drop_le hdrop hp0 hp S) le_rfl

/-- **Exact 8-subset `K = 3` MDS-FEC + ARQ block-miss bound** (`fecArq_block_miss_le_three`):
eliminates the unmultiplied `P(T₀ ∩ T₂)` term of `fecArq_block_miss_le` by expanding all 8
subsets of `{0, 1, 2}` directly, separating `p * P(T₀ ∩ T₂)` from `P(T₀ ∩ T₁ ∩ T₂)`. -/
theorem fecArq_block_miss_le_three [IsProbabilityMeasure P] {W : Ω → α} {drop : ι → Ω → Bool}
    {T : ι → Set α} {p : ℝ} (hW : IndepFun W (fun ω x => drop x ω) P)
    (hdrop : iIndepFun drop P) (hp0 : 0 ≤ p)
    (hp : ∀ x, P {ω | drop x ω = true} ≤ ENNReal.ofReal p) (hT : ∀ x, MeasurableSet (T x))
    {k r : ℕ} {sym : Fin (k + r) → ι} (hsym : Function.Injective sym) {ℓ : Fin (k + r)}
    {att : ℕ → ι} (hatt : Set.InjOn att (Set.Iio 3)) (hown : att 0 = sym ℓ)
    (hnew : ∀ i, 1 ≤ i → i < 3 → ∀ j, att i ≠ sym j) {missed : Set Ω}
    (harq : ∀ ω ∈ missed, ∀ i < 3, W ω ∈ T (att i) ∨ drop (att i) ω = true)
    (hfec : ∀ ω ∈ missed, ∃ erased : Fin (k + r) → Bool, ¬ MdsFecRecoverable erased
      ∧ ∀ j, erased j = true → W ω ∈ T (sym j) ∨ drop (sym j) ω = true) :
    P missed ≤ ENNReal.ofReal (p ^ 3)
          * (ENNReal.ofReal (((k + r - 1).choose r : ℝ) * p ^ r)
            + ∑ j ∈ Finset.univ.erase ℓ, P (W ⁻¹' T (sym j)))
        + ENNReal.ofReal (p ^ 2)
          * (P (W ⁻¹' T (att 0)) + P (W ⁻¹' T (att 1)) + P (W ⁻¹' T (att 2)))
        + ENNReal.ofReal p
          * (P (W ⁻¹' (T (att 0) ∩ T (att 1))) + P (W ⁻¹' (T (att 0) ∩ T (att 2)))
            + P (W ⁻¹' (T (att 1) ∩ T (att 2))))
        + P (W ⁻¹' (T (att 0) ∩ T (att 1) ∩ T (att 2))) := by
  classical
  have hne01 : att 0 ≠ att 1 := hatt.ne (by simp) (by simp) (by decide)
  have hne02 : att 0 ≠ att 2 := hatt.ne (by simp) (by simp) (by decide)
  have hne12 : att 1 ≠ att 2 := hatt.ne (by simp) (by simp) (by decide)
  let A3 : Finset ι := {att 0, att 1, att 2}
  have hA3_card : A3.card = 3 := by
    simp [A3, Finset.card_insert_of_notMem, hne01, hne02, hne12]
  have hdisj : ∀ j ∈ Finset.univ.erase ℓ, sym j ∉ A3 := by
    intro j hj hmem
    simp only [A3, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | h2
    · exact (Finset.mem_erase.mp hj).1 (hsym (h0.trans hown))
    · exact hnew 1 (by decide) (by decide) j h1.symm
    · exact hnew 2 (by decide) (by decide) j h2.symm
  -- Event `E000`: all 3 attempts dropped + FEC failure on other symbols.
  let E_allDrop : Set Ω := ⋃ S ∈ (Finset.univ.erase ℓ).powersetCard r,
    {ω | ∀ x ∈ A3 ∪ S.image sym, drop x ω = true}
  let E_otherT : Set Ω := ⋃ j ∈ Finset.univ.erase ℓ,
    (W ⁻¹' T (sym j) ∩ {ω | ∀ x ∈ A3, drop x ω = true})
  let E100 : Set Ω := W ⁻¹' T (att 0) ∩ {ω | ∀ x ∈ ({att 1, att 2} : Finset ι), drop x ω = true}
  let E010 : Set Ω := W ⁻¹' T (att 1) ∩ {ω | ∀ x ∈ ({att 0, att 2} : Finset ι), drop x ω = true}
  let E001 : Set Ω := W ⁻¹' T (att 2) ∩ {ω | ∀ x ∈ ({att 0, att 1} : Finset ι), drop x ω = true}
  let E110 : Set Ω := W ⁻¹' (T (att 0) ∩ T (att 1)) ∩ {ω | ∀ x ∈ ({att 2} : Finset ι), drop x ω = true}
  let E101 : Set Ω := W ⁻¹' (T (att 0) ∩ T (att 2)) ∩ {ω | ∀ x ∈ ({att 1} : Finset ι), drop x ω = true}
  let E011 : Set Ω := W ⁻¹' (T (att 1) ∩ T (att 2)) ∩ {ω | ∀ x ∈ ({att 0} : Finset ι), drop x ω = true}
  let E111 : Set Ω := W ⁻¹' (T (att 0) ∩ T (att 1) ∩ T (att 2))
  have hcov : missed ⊆ (E_allDrop ∪ E_otherT) ∪ ((E100 ∪ E010) ∪ E001)
      ∪ ((E110 ∪ E101) ∪ E011) ∪ E111 := by
    intro ω hω
    have ha0 := harq ω hω 0 (by decide)
    have ha1 := harq ω hω 1 (by decide)
    have ha2 := harq ω hω 2 (by decide)
    by_cases h0 : W ω ∈ T (att 0) <;> by_cases h1 : W ω ∈ T (att 1) <;>
      by_cases h2 : W ω ∈ T (att 2)
    · exact Or.inr ⟨⟨h0, h1⟩, h2⟩
    · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨⟨h0, h1⟩, fun x hx => by
        simp only [Finset.mem_singleton] at hx; rw [hx]; exact ha2.resolve_left h2⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨h0, h2⟩, fun x hx => by
        simp only [Finset.mem_singleton] at hx; rw [hx]; exact ha1.resolve_left h1⟩)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨h0, fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha1.resolve_left h1; exact ha2.resolve_left h2⟩))))
    · exact Or.inl (Or.inr (Or.inr ⟨⟨h1, h2⟩, fun x hx => by
        simp only [Finset.mem_singleton] at hx; rw [hx]; exact ha0.resolve_left h0⟩))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨h1, fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha0.resolve_left h0; exact ha2.resolve_left h2⟩))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨h2, fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha0.resolve_left h0; exact ha1.resolve_left h1⟩)))
    · have hdA3 : ∀ x ∈ A3, drop x ω = true := fun x hx => by
        simp only [A3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha0.resolve_left h0
        · exact ha1.resolve_left h1
        · exact ha2.resolve_left h2
      obtain ⟨erased, hnot, herased⟩ := hfec ω hω
      let Eset : Finset (Fin (k + r)) := (Finset.univ.erase ℓ).filter fun j => erased j = true
      have hcard_er : r + 1 ≤ (Finset.univ.filter fun j => erased j = true).card := by
        unfold MdsFecRecoverable mdsErasureCount at hnot; omega
      have hEset_card : r ≤ Eset.card := by
        have hsub : (Finset.univ.filter fun j => erased j = true) ⊆ insert ℓ Eset := by
          intro j hj
          by_cases hje : j = ℓ
          · subst hje; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hje, Finset.mem_univ _⟩, (Finset.mem_filter.mp hj).2⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le ℓ Eset)
        omega
      by_cases hsome : ∃ j ∈ Eset, W ω ∈ T (sym j)
      · obtain ⟨j, hj, hTj⟩ := hsome
        exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_filter.mp hj).1
          ⟨hTj, hdA3⟩))))
      · push Not at hsome
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hEset_card
        have hSmem : S ∈ (Finset.univ.erase ℓ).powersetCard r :=
          Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩
        refine Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_biUnion hSmem fun x hx => ?_))))
        rcases Finset.mem_union.mp hx with hxA | hxS
        · exact hdA3 x hxA
        · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hxS
          have hjE := hSsub hjS
          exact (herased j (Finset.mem_filter.mp hjE).2).resolve_left (hsome j hjE)
  have hE_allDrop : P E_allDrop
      ≤ ENNReal.ofReal (p ^ 3) * ENNReal.ofReal (((k + r - 1).choose r : ℝ) * p ^ r) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ S ∈ (Finset.univ.erase ℓ).powersetCard r,
            P {ω | ∀ x ∈ A3 ∪ S.image sym, drop x ω = true}
        ≤ ∑ _S ∈ (Finset.univ.erase ℓ).powersetCard r, ENNReal.ofReal (p ^ (3 + r)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
          have hdisjS : Disjoint A3 (S.image sym) :=
            Finset.disjoint_right.mpr fun x hx => by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
              exact hdisj j (hSsub hj)
          have hcard : (A3 ∪ S.image sym).card = 3 + r := by
            rw [Finset.card_union_of_disjoint hdisjS, hA3_card,
              Finset.card_image_of_injective S hsym, hScard]
          simpa [hcard] using measure_finset_drop_le hdrop hp0 hp (A3 ∪ S.image sym)
      _ = ((Finset.univ.erase ℓ).powersetCard r).card * ENNReal.ofReal (p ^ (3 + r)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (p ^ 3) * ENNReal.ofReal (((k + r - 1).choose r : ℝ) * p ^ r) := by
          rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
            Finset.card_univ, Fintype.card_fin, pow_add,
            ENNReal.ofReal_mul (pow_nonneg hp0 3),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          ring
  have hE_otherT : P E_otherT
      ≤ ENNReal.ofReal (p ^ 3) * ∑ j ∈ Finset.univ.erase ℓ, P (W ⁻¹' T (sym j)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa [hA3_card] using measure_inter_finset_drop_le hW hdrop hp0 hp (hT (sym j)) A3
  have hc2 : ∀ {x y : ι}, x ≠ y → ({x, y} : Finset ι).card = 2 := fun hne => by
    simp [Finset.card_insert_of_notMem, hne]
  have h100 : P E100 ≤ ENNReal.ofReal (p ^ 2) * P (W ⁻¹' T (att 0)) := by
    have h := measure_inter_finset_drop_le hW hdrop hp0 hp (hT (att 0)) {att 1, att 2}
    rwa [hc2 hne12] at h
  have h010 : P E010 ≤ ENNReal.ofReal (p ^ 2) * P (W ⁻¹' T (att 1)) := by
    have h := measure_inter_finset_drop_le hW hdrop hp0 hp (hT (att 1)) {att 0, att 2}
    rwa [hc2 hne02] at h
  have h001 : P E001 ≤ ENNReal.ofReal (p ^ 2) * P (W ⁻¹' T (att 2)) := by
    have h := measure_inter_finset_drop_le hW hdrop hp0 hp (hT (att 2)) {att 0, att 1}
    rwa [hc2 hne01] at h
  have h110 : P E110 ≤ ENNReal.ofReal p * P (W ⁻¹' (T (att 0) ∩ T (att 1))) := by
    have h := measure_inter_finset_drop_le hW hdrop hp0 hp ((hT (att 0)).inter (hT (att 1))) {att 2}
    rwa [Finset.card_singleton, pow_one] at h
  have h101 : P E101 ≤ ENNReal.ofReal p * P (W ⁻¹' (T (att 0) ∩ T (att 2))) := by
    have h := measure_inter_finset_drop_le hW hdrop hp0 hp ((hT (att 0)).inter (hT (att 2))) {att 1}
    rwa [Finset.card_singleton, pow_one] at h
  have h011 : P E011 ≤ ENNReal.ofReal p * P (W ⁻¹' (T (att 1) ∩ T (att 2))) := by
    have h := measure_inter_finset_drop_le hW hdrop hp0 hp ((hT (att 1)).inter (hT (att 2))) {att 0}
    rwa [Finset.card_singleton, pow_one] at h
  refine (measure_mono hcov).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_add]; exact (measure_union_le _ _).trans (add_le_add hE_allDrop hE_otherT)
    · rw [mul_add, mul_add]
      exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add h100 h010)) h001)
  · rw [mul_add, mul_add]
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add h110 h101)) h011)

end JointFecArq


/-! ## Section 1E — Streaming Joint Loss+Delay MDS-FEC + ARQ Bounds (`K = 1, 2, 3`) -/

section StreamingJointFecArq

variable {Ω H : Type} [MeasurableSpace Ω] {R : ℕ}

/-- Intersected Tonelli bound for independent `(τ, Y)`: if `P {ω | Q s (Y ω)} ≤ b` for all
`s ∈ A`, then `P {ω | τ ω ∈ A ∧ Q (τ ω) (Y ω)} ≤ P (τ ⁻¹' A) * b`. -/
private theorem measure_inter_mem_le_of_indepFun {γ β : Type*} [MeasurableSpace γ]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → γ} {Y : Ω → β}
    (hτ : AEMeasurable τ P) (hY : AEMeasurable Y P) (hind : IndepFun τ Y P)
    {A : Set γ} (hA : MeasurableSet A) {Q : γ → β → Prop}
    (hQ : MeasurableSet {p : γ × β | Q p.1 p.2}) {b : ℝ≥0∞}
    (hb : ∀ s ∈ A, P {ω | Q s (Y ω)} ≤ b) :
    P {ω | τ ω ∈ A ∧ Q (τ ω) (Y ω)} ≤ P (τ ⁻¹' A) * b := by
  have : IsProbabilityMeasure (P.map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  let S' : Set (γ × β) := (A ×ˢ Set.univ) ∩ {p : γ × β | Q p.1 p.2}
  have hS' : MeasurableSet S' := (hA.prod MeasurableSet.univ).inter hQ
  have heq : P {ω | τ ω ∈ A ∧ Q (τ ω) (Y ω)} = ∫⁻ s, P {ω | (s, Y ω) ∈ S'} ∂(P.map τ) := by
    have hset : {ω | τ ω ∈ A ∧ Q (τ ω) (Y ω)} = (fun ω => (τ ω, Y ω)) ⁻¹' S' := by
      ext ω; simp [S']
    rw [hset, ← Measure.map_apply_of_aemeasurable (hτ.prodMk hY) hS',
      (indepFun_iff_map_prod_eq_prod_map_map hτ hY).mp hind, Measure.prod_apply hS']
    refine lintegral_congr fun s => ?_
    rw [Measure.map_apply_of_aemeasurable hY (measurable_prodMk_left hS')]
    rfl
  rw [heq]
  have hpt : ∀ s, P {ω | (s, Y ω) ∈ S'} ≤ A.indicator (fun _ => b) s := fun s => by
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      refine le_trans ?_ (hb s hs)
      exact measure_mono fun ω hω => hω.2
    · rw [Set.indicator_of_notMem hs]
      have hempty : {ω | (s, Y ω) ∈ S'} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hs hω.1.1
      rw [hempty, measure_empty]
  calc ∫⁻ s, P {ω | (s, Y ω) ∈ S'} ∂(P.map τ)
      ≤ ∫⁻ s, A.indicator (fun _ => b) s ∂(P.map τ) := lintegral_mono hpt
    _ = b * (P.map τ) A := lintegral_indicator_const hA b
    _ = P (τ ⁻¹' A) * b := by rw [mul_comm, Measure.map_apply_of_aemeasurable hτ hA]

private theorem mem_obsParts_hostPaused [DecidableEq H] (m : Told H R) (i j : H) :
    Part.hostPaused (R := R) i ∈ obsParts m i j :=
  Or.inl (Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp))))

private theorem mem_obsParts_linkPaused [DecidableEq H] (m : Told H R) (i j : H) :
    Part.linkPaused (R := R) i j ∈ obsParts m i j :=
  Or.inl (Or.inl (Or.inl (Or.inl (by unfold msgTimeParts; split_ifs <;> simp))))

private theorem mem_obsParts_mediumStorm [DecidableEq H] (m : Told H R) (i j : H) :
    Part.mediumStorm (R := R) i ∈ obsParts m i j :=
  Or.inl (Or.inl (Or.inl (Or.inr (by simp))))

private theorem mem_obsParts_channelStorm [DecidableEq H] (m : Told H R) (i j : H) :
    Part.channelStorm (H := H) (R := R) ∈ obsParts m i j :=
  Or.inl (Or.inl (Or.inl (Or.inr (by simp))))

/-- Single-attempt random-time `EpisodeLoss` bound via `lossOnceBound`. -/
theorem eval_measure_one_episodeLoss_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) (t : Time) :
    P {ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t)}
      ≤ ENNReal.ofReal (lossOnceBound spec.outage spec.medium spec.channel spec.burst) := by
  have _ := hD.prob
  have hY := streamingLossModel hD spec
  have hτ : AEMeasurable (fun ω => streamingMsgTimesM f (D ω) i j t) P :=
    (measurable_pi_apply ()).comp_aemeasurable
      (aemeasurable_streamingMsgTimesM_det hD i j (fun _ : Unit => t))
  have hind : IndepFun (fun ω => streamingMsgTimesM f (D ω) i j t)
      (fun ω => streamingLossPaths (D ω) i j) P :=
    (indepFun_streamingMsgTimesM_lossPaths_det hD i j (fun _ : Unit => t)).comp
      (measurable_pi_apply ()) measurable_id
  exact measure_mem_le_of_indepFun hτ (aemeasurable_streamingLossPaths hD i j) hind
    measurableSet_episodeLoss (fun τ => measure_one_episodeLoss_cramer_le hY τ)

/-- Two-attempt random-time `EpisodeLoss` bound with Abel release-slack staircase. -/
theorem eval_measure_two_episodeLoss_abelRel_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {t₀ t₁ g h_rel : ℝ} (hh : 0 ≤ h_rel) (hg : 0 ≤ g) (ht : t₀ + g ≤ t₁) {M : ℕ}
    {r ff : Fin (M + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k)
    (hR : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < (D ω).released i j t₀ - t₀} ≤ ENNReal.ofReal (r k))
    (hff0 : 0 ≤ ff 0) (hffM : Monotone ff)
    (hffTop : ff (Fin.last M) ≤ lossOnceBound spec.outage spec.medium spec.channel spec.burst)
    (hff_ge : ∀ k : Fin (M + 1),
      lossTwiceCramer E spec.outage spec.medium spec.channel spec.burst
        (max 0 (g - (k.val : ℝ) * h_rel)) ≤ ff k) :
    P {ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
        ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)}
      ≤ ENNReal.ofReal (abelRelBound 1 r ff
          (lossOnceBound spec.outage spec.medium spec.channel spec.burst)) := by
  have _ := hD.prob
  have hY := streamingLossModel hD spec
  let τ : Ω → MessageTimes × MessageTimes := fun ω =>
    (streamingMsgTimesM f (D ω) i j t₀, streamingMsgTimesM f (D ω) i j t₁)
  let t2 : Bool → Time := fun b => cond b t₁ t₀
  have hτ_aem : AEMeasurable τ P :=
    ((measurable_pi_apply false).prodMk (measurable_pi_apply true)).comp_aemeasurable
      (aemeasurable_streamingMsgTimesM_det hD i j t2)
  have hind : IndepFun τ (fun ω => streamingLossPaths (D ω) i j) P :=
    (indepFun_streamingMsgTimesM_lossPaths_det hD i j t2).comp
      ((measurable_pi_apply false).prodMk (measurable_pi_apply true)) measurable_id
  have hR_eq : ∀ ω, (D ω).released i j t₀ - t₀ = (τ ω).1.1 - t₀ := fun ω => by
    dsimp only [τ, streamingMsgTimesM]; rw [shaped_released_eq_M (hD.shaped ω) i j t₀]
  have hR_aem : AEMeasurable (fun ω => (D ω).released i j t₀ - t₀) P :=
    (((measurable_fst.comp measurable_fst).sub measurable_const).comp_aemeasurable hτ_aem).congr
      (ae_of_all _ fun ω => (hR_eq ω).symm)
  have hS2 : MeasurableSet {q : (MessageTimes × MessageTimes) × LossPaths |
      EpisodeLoss q.2 q.1.1 ∧ EpisodeLoss q.2 q.1.2} :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurableSet_episodeLoss).inter
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd) measurableSet_episodeLoss)
  have hslice : ∀ (I : Set ℝ) (b : ℝ), MeasurableSet I → (∀ x ∈ I, x ≤ b) →
      P ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)}
          ∩ (Set.univ ∩ {ω | (D ω).released i j t₀ - t₀ ∈ I}))
        ≤ P (Set.univ ∩ {ω | (D ω).released i j t₀ - t₀ ∈ I})
          * ENNReal.ofReal (lossTwiceCramer E spec.outage spec.medium spec.channel spec.burst
              (max 0 (g - b))) := fun I b hI hb => by
    let A : Set (MessageTimes × MessageTimes) :=
      {q | q.1.1 - t₀ ∈ I ∧ SpacedBy q.1 q.2 (max 0 (g - b))}
    have hA : MeasurableSet A :=
      (((measurable_fst.comp measurable_fst).sub measurable_const) hI).inter
        (measurableSet_spacedBy (max 0 (g - b)))
    have hsub : ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)}
          ∩ (Set.univ ∩ {ω | (D ω).released i j t₀ - t₀ ∈ I}))
        ⊆ {ω | τ ω ∈ A
            ∧ (EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).1
              ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).2)} := fun ω ⟨hL, _, hIω⟩ => by
      refine ⟨⟨by rwa [← hR_eq ω], ?_⟩, hL⟩
      have hsp := spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j hg ht (hb _ hIω)
      rwa [shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₀,
        shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₁] at hsp
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hτ_aem
      (aemeasurable_streamingLossPaths hD i j) hind hA
      (Q := fun q y => EpisodeLoss y q.1 ∧ EpisodeLoss y q.2) hS2
      (fun q hq => measure_two_episodeLoss_cramer_le hY hE (le_max_left _ _) hq.2)).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨trivial, by
      change (D ω).released i j t₀ - t₀ ∈ I; rw [hR_eq ω]; exact hω.1⟩) le_rfl
  have htail : P ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)}
          ∩ (Set.univ ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀}))
        ≤ P (Set.univ ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀})
          * ENNReal.ofReal (lossOnceBound spec.outage spec.medium spec.channel spec.burst) := by
    let A : Set (MessageTimes × MessageTimes) := {q | (M : ℝ) * h_rel < q.1.1 - t₀}
    have hA : MeasurableSet A :=
      measurableSet_lt measurable_const ((measurable_fst.comp measurable_fst).sub measurable_const)
    have hS1 : MeasurableSet {q : (MessageTimes × MessageTimes) × LossPaths |
        EpisodeLoss q.2 q.1.1} :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurableSet_episodeLoss
    have hsub : ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)}
          ∩ (Set.univ ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀}))
        ⊆ {ω | τ ω ∈ A ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).1} :=
      fun ω ⟨hL, _, hgt⟩ => ⟨by change (M : ℝ) * h_rel < (τ ω).1.1 - t₀; rwa [← hR_eq ω], hL.1⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hτ_aem
      (aemeasurable_streamingLossPaths hD i j) hind hA
      (Q := fun q y => EpisodeLoss y q.1) hS1
      (fun q _ => measure_one_episodeLoss_cramer_le hY q.1)).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨trivial, by
      change (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀; rw [hR_eq ω]; exact hω⟩) le_rfl
  have hmain := measure_inter_abelRel_le (E := Set.univ) (R := fun ω => (D ω).released i j t₀ - t₀)
    (B := {ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
      ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)})
    hh hR_aem MeasurableSet.univ.nullMeasurableSet (pE := 1) zero_le_one hr0 hff0 hffM hffTop
    (by simp) hR
    ((hslice (Set.Iic 0) 0 measurableSet_Iic fun _ hx => hx).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by simpa using hff_ge 0))))
    (fun k => (hslice (Set.Ioc ((k.val : ℝ) * h_rel) (((k.val + 1 : ℕ) : ℝ) * h_rel))
      (((k.val + 1 : ℕ) : ℝ) * h_rel) measurableSet_Ioc fun _ hx => hx.2).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hff_ge k.succ))))
    htail
  simpa only [Set.inter_univ] using hmain

/-- Three-attempt random-time `EpisodeLoss` bound with Abel staircase on `max(R₀, R₁)` and
independent total span `g₁₂` (single release-slack subtraction on `g₁₂`!). -/
theorem eval_measure_three_episodeLoss_abelRel_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {t₀ t₁ t₂ g₁ g₂ g₁₂ h_rel : ℝ} (hh : 0 ≤ h_rel) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hg₁₂ : g₁ ≤ g₁₂) (ht₁ : t₀ + g₁ ≤ t₁) (ht₂ : t₁ + g₂ ≤ t₂) (ht₁₂ : t₀ + g₁₂ ≤ t₂)
    {M : ℕ} {r ff : Fin (M + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k)
    (hR0 : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < (D ω).released i j t₀ - t₀} ≤ ENNReal.ofReal (r k))
    (hR1 : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < (D ω).released i j t₁ - t₁} ≤ ENNReal.ofReal (r k))
    (hff0 : 0 ≤ ff 0) (hffM : Monotone ff)
    (hffTop : ff (Fin.last M) ≤ lossOnceBound spec.outage spec.medium spec.channel spec.burst)
    (hff_ge : ∀ k : Fin (M + 1),
      lossThreeCramer E spec.outage spec.medium spec.channel spec.burst
        (max 0 (g₁ - (k.val : ℝ) * h_rel)) (max 0 (g₂ - (k.val : ℝ) * h_rel))
        (max 0 (g₁₂ - (k.val : ℝ) * h_rel)) ≤ ff k) :
    P {ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
        ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)
        ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₂)}
      ≤ ENNReal.ofReal (abelRelBound 1 (fun k => min 1 (2 * r k)) ff
          (lossOnceBound spec.outage spec.medium spec.channel spec.burst)) := by
  have _ := hD.prob
  have hY := streamingLossModel hD spec
  let τ : Ω → MessageTimes × MessageTimes × MessageTimes := fun ω =>
    (streamingMsgTimesM f (D ω) i j t₀, streamingMsgTimesM f (D ω) i j t₁,
      streamingMsgTimesM f (D ω) i j t₂)
  let t3 : Option Bool → Time
    | none => t₀
    | some false => t₁
    | some true => t₂
  have hτ_aem : AEMeasurable τ P :=
    ((measurable_pi_apply (none : Option Bool)).prodMk
      ((measurable_pi_apply (some false)).prodMk (measurable_pi_apply (some true)))).comp_aemeasurable
      (aemeasurable_streamingMsgTimesM_det hD i j t3)
  have hind : IndepFun τ (fun ω => streamingLossPaths (D ω) i j) P :=
    (indepFun_streamingMsgTimesM_lossPaths_det hD i j t3).comp
      ((measurable_pi_apply (none : Option Bool)).prodMk
        ((measurable_pi_apply (some false)).prodMk (measurable_pi_apply (some true))))
      measurable_id
  let Rmax : Ω → ℝ := fun ω => max ((D ω).released i j t₀ - t₀) ((D ω).released i j t₁ - t₁)
  have hRmax_eq : ∀ ω, Rmax ω = max ((τ ω).1.1 - t₀) ((τ ω).2.1.1 - t₁) := fun ω => by
    dsimp only [Rmax, τ, streamingMsgTimesM]
    rw [shaped_released_eq_M (hD.shaped ω) i j t₀, shaped_released_eq_M (hD.shaped ω) i j t₁]
  have hRmax_aem : AEMeasurable Rmax P :=
    ((((measurable_fst.comp measurable_fst).sub measurable_const).max
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub
        measurable_const)).comp_aemeasurable hτ_aem).congr
      (ae_of_all _ fun ω => (hRmax_eq ω).symm)
  have hRmax_bd : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < Rmax ω} ≤ ENNReal.ofReal (min 1 (2 * r k)) := fun k => by
    rw [ENNReal.ofReal_min]
    refine le_min (by rw [ENNReal.ofReal_one]; exact prob_le_one) ?_
    have hcov : {ω | (k.val : ℝ) * h_rel < Rmax ω}
        ⊆ {ω | (k.val : ℝ) * h_rel < (D ω).released i j t₀ - t₀}
          ∪ {ω | (k.val : ℝ) * h_rel < (D ω).released i j t₁ - t₁} := fun ω hω => by
      change (k.val : ℝ) * h_rel < max _ _ at hω; exact lt_max_iff.mp hω
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, two_mul]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add (hR0 k) (hR1 k)))
  have hS3 : MeasurableSet {q : (MessageTimes × MessageTimes × MessageTimes) × LossPaths |
      EpisodeLoss q.2 q.1.1 ∧ EpisodeLoss q.2 q.1.2.1 ∧ EpisodeLoss q.2 q.1.2.2} :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurableSet_episodeLoss).inter
    ((((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      measurableSet_episodeLoss).inter
    (((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      measurableSet_episodeLoss))
  have hslice : ∀ (I : Set ℝ) (b : ℝ), MeasurableSet I → (∀ x ∈ I, x ≤ b) →
      P ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₂)}
          ∩ (Set.univ ∩ {ω | Rmax ω ∈ I}))
        ≤ P (Set.univ ∩ {ω | Rmax ω ∈ I})
          * ENNReal.ofReal (lossThreeCramer E spec.outage spec.medium spec.channel spec.burst
              (max 0 (g₁ - b)) (max 0 (g₂ - b)) (max 0 (g₁₂ - b))) := fun I b hI hb => by
    let s₁ := max 0 (g₁ - b); let s₂ := max 0 (g₂ - b); let s₁₂ := max 0 (g₁₂ - b)
    let A : Set (MessageTimes × MessageTimes × MessageTimes) :=
      {q | max (q.1.1 - t₀) (q.2.1.1 - t₁) ∈ I
        ∧ SpacedBy q.1 q.2.1 s₁ ∧ SpacedBy q.2.1 q.2.2 s₂ ∧ SpacedBy q.1 q.2.2 s₁₂}
    have hA : MeasurableSet A :=
      (((((measurable_fst.comp measurable_fst).sub measurable_const).max
          ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub measurable_const)) hI).inter
      (((measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          (measurableSet_spacedBy s₁)).inter
      ((((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
          (measurableSet_spacedBy s₂)).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd))
          (measurableSet_spacedBy s₁₂)))))
    have hsub : ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₂)}
          ∩ (Set.univ ∩ {ω | Rmax ω ∈ I}))
        ⊆ {ω | τ ω ∈ A
            ∧ (EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).1
              ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).2.1
              ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).2.2)} :=
      fun ω ⟨hL, _, hIω⟩ => by
        have hle := hb _ hIω
        have hle0 : (D ω).released i j t₀ - t₀ ≤ b := le_trans (le_max_left _ _) hle
        have hle1 : (D ω).released i j t₁ - t₁ ≤ b := le_trans (le_max_right _ _) hle
        have hsp1 := spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j hg₁ ht₁ hle0
        have hsp2 := spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j hg₂ ht₂ hle1
        have hsp12 := spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j
          (hg₁.trans hg₁₂) ht₁₂ hle0
        rw [shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₀,
          shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₁] at hsp1
        rw [shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₁,
          shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₂] at hsp2
        rw [shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₀,
          shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₂] at hsp12
        exact ⟨⟨by rwa [← hRmax_eq ω], hsp1, hsp2, hsp12⟩, hL⟩
    have hs12 : s₁ ≤ s₁₂ := max_le_max_left 0 (sub_le_sub_right hg₁₂ b)
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hτ_aem
      (aemeasurable_streamingLossPaths hD i j) hind hA
      (Q := fun q y => EpisodeLoss y q.1 ∧ EpisodeLoss y q.2.1 ∧ EpisodeLoss y q.2.2) hS3
      (fun q hq => measure_three_episodeLoss_cramer_le hY hE (le_max_left _ _) (le_max_left _ _)
        hs12 hq.2.1 hq.2.2.1 hq.2.2.2)).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨trivial, by
      change Rmax ω ∈ I; rw [hRmax_eq ω]; exact hω.1⟩) le_rfl
  have htail : P ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₂)}
          ∩ (Set.univ ∩ {ω | (M : ℝ) * h_rel < Rmax ω}))
        ≤ P (Set.univ ∩ {ω | (M : ℝ) * h_rel < Rmax ω})
          * ENNReal.ofReal (lossOnceBound spec.outage spec.medium spec.channel spec.burst) := by
    let A : Set (MessageTimes × MessageTimes × MessageTimes) :=
      {q | (M : ℝ) * h_rel < max (q.1.1 - t₀) (q.2.1.1 - t₁)}
    have hA : MeasurableSet A :=
      measurableSet_lt measurable_const (((measurable_fst.comp measurable_fst).sub
        measurable_const).max ((measurable_fst.comp (measurable_fst.comp measurable_snd)).sub
          measurable_const))
    have hS1 : MeasurableSet {q : (MessageTimes × MessageTimes × MessageTimes) × LossPaths |
        EpisodeLoss q.2 q.1.1} :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurableSet_episodeLoss
    have hsub : ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₂)}
          ∩ (Set.univ ∩ {ω | (M : ℝ) * h_rel < Rmax ω}))
        ⊆ {ω | τ ω ∈ A ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (τ ω).1} :=
      fun ω ⟨hL, _, hgt⟩ => ⟨by change (M : ℝ) * h_rel < max _ _; rwa [← hRmax_eq ω], hL.1⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hτ_aem
      (aemeasurable_streamingLossPaths hD i j) hind hA
      (Q := fun q y => EpisodeLoss y q.1) hS1
      (fun q _ => measure_one_episodeLoss_cramer_le hY q.1)).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨trivial, by
      change (M : ℝ) * h_rel < Rmax ω; rw [hRmax_eq ω]; exact hω⟩) le_rfl
  have hmain := measure_inter_abelRel_le (E := Set.univ) (R := Rmax)
    (B := {ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₀)
      ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₁)
      ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t₂)})
    hh hRmax_aem MeasurableSet.univ.nullMeasurableSet (pE := 1) zero_le_one
    (fun k => le_min zero_le_one (mul_nonneg zero_le_two (hr0 k))) hff0 hffM hffTop (by simp)
    hRmax_bd
    ((hslice (Set.Iic 0) 0 measurableSet_Iic fun _ hx => hx).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by simpa using hff_ge 0))))
    (fun k => (hslice (Set.Ioc ((k.val : ℝ) * h_rel) (((k.val + 1 : ℕ) : ℝ) * h_rel))
      (((k.val + 1 : ℕ) : ℝ) * h_rel) measurableSet_Ioc fun _ hx => hx.2).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hff_ge k.succ))))
    htail
  simpa only [Set.inter_univ] using hmain

/-- Two-attempt random-time storm-union bound with Abel release-slack staircase. -/
theorem eval_measure_two_stormUnion_abelRel_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {t₀ t₁ g h_rel : ℝ} (hh : 0 ≤ h_rel) (hg : 0 ≤ g) (ht : t₀ + g ≤ t₁) {M : ℕ}
    {r ff : Fin (M + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k)
    (hR : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < (D ω).released i j t₀ - t₀} ≤ ENNReal.ofReal (r k))
    (hff0 : 0 ≤ ff 0) (hffM : Monotone ff)
    (hffTop : ff (Fin.last M) ≤ spec.medium.load + spec.channel.load)
    (hff_ge : ∀ k : Fin (M + 1),
      stormTwiceCramer E spec.medium spec.channel (max 0 (g - (k.val : ℝ) * h_rel)) ≤ ff k) :
    P {ω | (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t₀).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t₀).2.2)
          ∧ (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t₁).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t₁).2.2)}
      ≤ ENNReal.ofReal (abelRelBound 1 r ff (spec.medium.load + spec.channel.load)) := by
  have _ := hD.prob
  have hY := streamingLossModel hD spec
  let τ : Ω → MessageTimes × MessageTimes := fun ω =>
    (streamingMsgTimesM f (D ω) i j t₀, streamingMsgTimesM f (D ω) i j t₁)
  let t2 : Bool → Time := fun b => cond b t₁ t₀
  have hτ_aem : AEMeasurable τ P :=
    ((measurable_pi_apply false).prodMk (measurable_pi_apply true)).comp_aemeasurable
      (aemeasurable_streamingMsgTimesM_det hD i j t2)
  have hind : IndepFun τ (fun ω => streamingLossPaths (D ω) i j) P :=
    (indepFun_streamingMsgTimesM_lossPaths_det hD i j t2).comp
      ((measurable_pi_apply false).prodMk (measurable_pi_apply true)) measurable_id
  have hR_eq : ∀ ω, (D ω).released i j t₀ - t₀ = (τ ω).1.1 - t₀ := fun ω => by
    dsimp only [τ, streamingMsgTimesM]; rw [shaped_released_eq_M (hD.shaped ω) i j t₀]
  have hR_aem : AEMeasurable (fun ω => (D ω).released i j t₀ - t₀) P :=
    (((measurable_fst.comp measurable_fst).sub measurable_const).comp_aemeasurable hτ_aem).congr
      (ae_of_all _ fun ω => (hR_eq ω).symm)
  let stSet : (MessageTimes × MessageTimes) → LossPaths → Prop := fun q y =>
    (0 < backlogM y.2.1.1 q.1.2.1 ∨ 0 < backlogM y.2.1.2 q.1.2.2)
      ∧ (0 < backlogM y.2.1.1 q.2.2.1 ∨ 0 < backlogM y.2.1.2 q.2.2.2)
  have hM_med : Measurable fun p : (MessageTimes × MessageTimes) × LossPaths => p.2.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hM_ch : Measurable fun p : (MessageTimes × MessageTimes) × LossPaths => p.2.2.1.2 :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hM_lv0 : Measurable fun p : (MessageTimes × MessageTimes) × LossPaths => p.1.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hM_ct0 : Measurable fun p : (MessageTimes × MessageTimes) × LossPaths => p.1.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hM_lv1 : Measurable fun p : (MessageTimes × MessageTimes) × LossPaths => p.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hM_ct1 : Measurable fun p : (MessageTimes × MessageTimes) × LossPaths => p.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hS_st : MeasurableSet {p : (MessageTimes × MessageTimes) × LossPaths | stSet p.1 p.2} :=
    ((measurableSet_lt measurable_const (measurable_backlogM_comp hM_med hM_lv0)).union
      (measurableSet_lt measurable_const (measurable_backlogM_comp hM_ch hM_ct0))).inter
    ((measurableSet_lt measurable_const (measurable_backlogM_comp hM_med hM_lv1)).union
      (measurableSet_lt measurable_const (measurable_backlogM_comp hM_ch hM_ct1)))
  have hslice : ∀ (I : Set ℝ) (b : ℝ), MeasurableSet I → (∀ x ∈ I, x ≤ b) →
      P ({ω | stSet (τ ω) (streamingLossPaths (D ω) i j)}
          ∩ (Set.univ ∩ {ω | (D ω).released i j t₀ - t₀ ∈ I}))
        ≤ P (Set.univ ∩ {ω | (D ω).released i j t₀ - t₀ ∈ I})
          * ENNReal.ofReal (stormTwiceCramer E spec.medium spec.channel (max 0 (g - b))) :=
      fun I b hI hb => by
    let A : Set (MessageTimes × MessageTimes) :=
      {q | q.1.1 - t₀ ∈ I ∧ SpacedBy q.1 q.2 (max 0 (g - b))}
    have hA : MeasurableSet A :=
      (((measurable_fst.comp measurable_fst).sub measurable_const) hI).inter
        (measurableSet_spacedBy (max 0 (g - b)))
    have hsub : ({ω | stSet (τ ω) (streamingLossPaths (D ω) i j)}
          ∩ (Set.univ ∩ {ω | (D ω).released i j t₀ - t₀ ∈ I}))
        ⊆ {ω | τ ω ∈ A ∧ stSet (τ ω) (streamingLossPaths (D ω) i j)} :=
      fun ω ⟨hL, _, hIω⟩ => by
        have hsp := spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j hg ht (hb _ hIω)
        rw [shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₀,
          shaped_streamingMsgTimes_eq_M (hD.shaped ω) i j t₁] at hsp
        exact ⟨⟨by rwa [← hR_eq ω], hsp⟩, hL⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hτ_aem
      (aemeasurable_streamingLossPaths hD i j) hind hA (Q := stSet) hS_st
      (fun q hq => measure_two_stormUnion_cramer_le hY hE (le_max_left _ _) hq.2)).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨trivial, by
      change (D ω).released i j t₀ - t₀ ∈ I; rw [hR_eq ω]; exact hω.1⟩) le_rfl
  have htail : P ({ω | stSet (τ ω) (streamingLossPaths (D ω) i j)}
          ∩ (Set.univ ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀}))
        ≤ P (Set.univ ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀})
          * ENNReal.ofReal (spec.medium.load + spec.channel.load) := by
    let A : Set (MessageTimes × MessageTimes) := {q | (M : ℝ) * h_rel < q.1.1 - t₀}
    have hA : MeasurableSet A :=
      measurableSet_lt measurable_const ((measurable_fst.comp measurable_fst).sub measurable_const)
    have hS1 : MeasurableSet {p : (MessageTimes × MessageTimes) × LossPaths |
        0 < backlogM p.2.2.1.1 p.1.1.2.1 ∨ 0 < backlogM p.2.2.1.2 p.1.1.2.2} :=
      (measurableSet_lt measurable_const (measurable_backlogM_comp hM_med hM_lv0)).union
      (measurableSet_lt measurable_const (measurable_backlogM_comp hM_ch hM_ct0))
    have hsub : ({ω | stSet (τ ω) (streamingLossPaths (D ω) i j)}
          ∩ (Set.univ ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀}))
        ⊆ {ω | τ ω ∈ A
            ∧ (0 < backlogM (streamingLossPaths (D ω) i j).2.1.1 (τ ω).1.2.1
              ∨ 0 < backlogM (streamingLossPaths (D ω) i j).2.1.2 (τ ω).1.2.2)} :=
      fun ω ⟨hL, _, hgt⟩ => ⟨by change (M : ℝ) * h_rel < (τ ω).1.1 - t₀; rwa [← hR_eq ω], hL.1⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hτ_aem
      (aemeasurable_streamingLossPaths hD i j) hind hA
      (Q := fun q y => 0 < backlogM y.2.1.1 q.1.2.1 ∨ 0 < backlogM y.2.1.2 q.1.2.2) hS1
      (b := ENNReal.ofReal (spec.medium.load + spec.channel.load))
      (fun q _ => by
        rw [ENNReal.ofReal_add spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg]
        exact (measure_union_le _ _).trans (add_le_add
          (spec.medium_valid.measure_pos_le hY.medium q.1.2.1)
          (spec.channel_valid.measure_pos_le hY.channel q.1.2.2)))).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨trivial, by
      change (M : ℝ) * h_rel < (D ω).released i j t₀ - t₀; rw [hR_eq ω]; exact hω⟩) le_rfl
  have hmain := measure_inter_abelRel_le (E := Set.univ) (R := fun ω => (D ω).released i j t₀ - t₀)
    (B := {ω | stSet (τ ω) (streamingLossPaths (D ω) i j)})
    hh hR_aem MeasurableSet.univ.nullMeasurableSet (pE := 1) zero_le_one hr0 hff0 hffM hffTop
    (by simp) hR
    ((hslice (Set.Iic 0) 0 measurableSet_Iic fun _ hx => hx).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by simpa using hff_ge 0))))
    (fun k => (hslice (Set.Ioc ((k.val : ℝ) * h_rel) (((k.val + 1 : ℕ) : ℝ) * h_rel))
      (((k.val + 1 : ℕ) : ℝ) * h_rel) measurableSet_Ioc fun _ hx => hx.2).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hff_ge k.succ))))
    htail
  simpa only [Set.inter_univ, stSet, τ, streamingLossPaths] using hmain

/-- Single-attempt loss intersected with an `obsParts`-measurable event `E_obs` (such as a delay
exceedance on any attempt): `P(L_a ∩ E_obs) ≤ o.load * pE + l.load * min pE (m.load + c.load)`. -/
theorem eval_measure_loss_inter_obs_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) (t : Time)
    {E_obs : Set ((p : obsParts m i j) → p.1.Val)} (hE : MeasurableSet E_obs) {pE : ℝ}
    (hpE : 0 ≤ pE)
    (hPE : P ((fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) ⁻¹' E_obs)
      ≤ ENNReal.ofReal pE) :
    P ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t)}
        ∩ (fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) ⁻¹' E_obs)
      ≤ ENNReal.ofReal (spec.outage.load * pE
          + spec.burst.load * min pE (spec.medium.load + spec.channel.load)) := by
  have _ := hD.prob
  have _ := obsParts_countable m i j
  have hY := streamingLossModel hD spec
  let obsProj : Ω → (p : obsParts m i j) → p.1.Val :=
    fun ω p => (D ω).part (refOrientation H) p.1
  have hobs_aem : AEMeasurable obsProj P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD (refOrientation H) p.1
  have hhp : Part.hostPaused (R := R) i ∈ obsParts m i j := mem_obsParts_hostPaused m i j
  have hlp : Part.linkPaused (R := R) i j ∈ obsParts m i j := mem_obsParts_linkPaused m i j
  have hms : Part.mediumStorm (R := R) i ∈ obsParts m i j := mem_obsParts_mediumStorm m i j
  have hcs : Part.channelStorm (H := H) (R := R) ∈ obsParts m i j := mem_obsParts_channelStorm m i j
  have hsp : ∀ h : i ≠ m.sender, Part.split (pairOf i m.sender h) ∈ obsParts m i j :=
    fun h => Or.inl (mem_reachesParts_split_sender m i j h)
  let relF : ((p : obsParts m i j) → p.1.Val) → Time :=
    fun x => releasedM (x ⟨.hostPaused i, hhp⟩) (x ⟨.linkPaused i j, hlp⟩) t
  let lvF : ((p : obsParts m i j) → p.1.Val) → Time :=
    fun x => leavesM (x ⟨.hostPaused i, hhp⟩) t
  let ctF : ((p : obsParts m i j) → p.1.Val) → Time :=
    fun x => lvF x + splitOfParts i m.sender (obsParts m i j) hsp x * f.roundTrip i m.sender
  have hrelF_m : Measurable relF :=
    measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _) measurable_const
  have hlvF_m : Measurable lvF :=
    measurable_leavesM_comp (measurable_pi_apply _) measurable_const
  have hctF_m : Measurable ctF :=
    hlvF_m.add ((measurable_splitOfParts i m.sender (obsParts m i j) hsp).mul measurable_const)
  let stObs : Set ((p : obsParts m i j) → p.1.Val) :=
    {x | 0 < backlogM (x ⟨.mediumStorm i, hms⟩) (lvF x)
      ∨ 0 < backlogM (x ⟨.channelStorm, hcs⟩) (ctF x)}
  have hstObs_m : MeasurableSet stObs :=
    (measurableSet_lt measurable_const (measurable_backlogM_comp (measurable_pi_apply _) hlvF_m)).union
    (measurableSet_lt measurable_const (measurable_backlogM_comp (measurable_pi_apply _) hctF_m))
  have hdisj_o : Disjoint (obsParts m i j) {.outage i j} :=
    Set.disjoint_of_subset_right (by simp) (disjoint_obsParts_outage_stormLoss m i j)
  have hdisj_b : Disjoint (obsParts m i j) {.stormLoss i j} :=
    Set.disjoint_of_subset_right (by simp) (disjoint_obsParts_outage_stormLoss m i j)
  have hind_o : IndepFun obsProj (fun ω => (D ω).outage i j) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H) hdisj_o measurable_id
      (measurable_pi_apply (⟨.outage i j, rfl⟩ : ({.outage i j} : Set (Part H R))))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hind_b : IndepFun obsProj (fun ω => (D ω).stormLoss i j) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H) hdisj_b measurable_id
      (measurable_pi_apply (⟨.stormLoss i j, rfl⟩ : ({.stormLoss i j} : Set (Part H R))))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hSo : MeasurableSet {q : ((p : obsParts m i j) → p.1.Val) × (Time → ℝ) |
      0 < backlogM q.2 (relF q.1)} :=
    measurableSet_lt measurable_const
      (measurable_backlogM_comp measurable_snd (hrelF_m.comp measurable_fst))
  have hSb : MeasurableSet {q : ((p : obsParts m i j) → p.1.Val) × (Time → ℝ) |
      0 < backlogM q.2 (lvF q.1)} :=
    measurableSet_lt measurable_const
      (measurable_backlogM_comp measurable_snd (hlvF_m.comp measurable_fst))
  have hO_le : P ({ω | 0 < backlogM ((D ω).outage i j) (streamingMsgTimesM f (D ω) i j t).1}
        ∩ obsProj ⁻¹' E_obs)
      ≤ ENNReal.ofReal (spec.outage.load * pE) := by
    have hsub : ({ω | 0 < backlogM ((D ω).outage i j) (streamingMsgTimesM f (D ω) i j t).1}
          ∩ obsProj ⁻¹' E_obs)
        ⊆ {ω | obsProj ω ∈ E_obs ∧ 0 < backlogM ((D ω).outage i j) (relF (obsProj ω))} :=
      fun ω ⟨ho, he⟩ => ⟨he, ho⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hobs_aem
      (hD.outage_law i j).aemeasurable_path hind_o hE
      (Q := fun x z => 0 < backlogM z (relF x)) hSo
      (fun x _ => spec.outage_valid.measure_pos_le hY.outage (relF x))).trans ?_)
    rw [ENNReal.ofReal_mul spec.outage_valid.load_nonneg, mul_comm (P _)]
    exact mul_le_mul' le_rfl hPE
  have hst_bd : P (obsProj ⁻¹' (E_obs ∩ stObs))
      ≤ ENNReal.ofReal (min pE (spec.medium.load + spec.channel.load)) := by
    rw [ENNReal.ofReal_min]
    refine le_min ((measure_mono (Set.preimage_mono Set.inter_subset_left)).trans hPE) ?_
    have hsub : obsProj ⁻¹' (E_obs ∩ stObs)
        ⊆ {ω | 0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t).2.2} := by
      intro ω ⟨_, hst⟩
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender) at hst
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)] at hst
      exact hst
    refine (measure_mono hsub).trans ?_
    have hτ : AEMeasurable (fun ω => streamingMsgTimesM f (D ω) i j t) P :=
      (measurable_pi_apply ()).comp_aemeasurable
        (aemeasurable_streamingMsgTimesM_det hD i j (fun _ : Unit => t))
    have hind : IndepFun (fun ω => streamingMsgTimesM f (D ω) i j t)
        (fun ω => streamingLossPaths (D ω) i j) P :=
      (indepFun_streamingMsgTimesM_lossPaths_det hD i j (fun _ : Unit => t)).comp
        (measurable_pi_apply ()) measurable_id
    have hS_mc : MeasurableSet {q : MessageTimes × LossPaths |
        0 < backlogM q.2.2.1.1 q.1.2.1 ∨ 0 < backlogM q.2.2.1.2 q.1.2.2} :=
      (measurableSet_lt measurable_const (measurable_backlogM_comp
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))).union
      (measurableSet_lt measurable_const (measurable_backlogM_comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact measure_mem_le_of_indepFun hτ (aemeasurable_streamingLossPaths hD i j) hind hS_mc
      (fun q => by
        rw [ENNReal.ofReal_add spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg]
        exact (measure_union_le _ _).trans (add_le_add
          (spec.medium_valid.measure_pos_le hY.medium q.2.1)
          (spec.channel_valid.measure_pos_le hY.channel q.2.2)))
  have hB_le : P ({ω | (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t).2.2)
          ∧ 0 < backlogM ((D ω).stormLoss i j) (streamingMsgTimesM f (D ω) i j t).2.1}
        ∩ obsProj ⁻¹' E_obs)
      ≤ ENNReal.ofReal (spec.burst.load * min pE (spec.medium.load + spec.channel.load)) := by
    have hsub : ({ω | (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t).2.2)
          ∧ 0 < backlogM ((D ω).stormLoss i j) (streamingMsgTimesM f (D ω) i j t).2.1}
          ∩ obsProj ⁻¹' E_obs)
        ⊆ {ω | obsProj ω ∈ E_obs ∩ stObs ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF (obsProj ω))} :=
      fun ω ⟨⟨hst, hb⟩, he⟩ => by
      refine ⟨⟨he, ?_⟩, hb⟩
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender)
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]
      exact hst
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hobs_aem
      (hD.stormLoss_law i j).aemeasurable_path hind_b (hE.inter hstObs_m)
      (Q := fun x z => 0 < backlogM z (lvF x)) hSb
      (fun x _ => spec.burst_valid.measure_pos_le hY.burst (lvF x))).trans ?_)
    rw [ENNReal.ofReal_mul spec.burst_valid.load_nonneg, mul_comm (P _)]
    exact mul_le_mul' le_rfl hst_bd
  have hcov : ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t)}
        ∩ obsProj ⁻¹' E_obs)
      ⊆ ({ω | 0 < backlogM ((D ω).outage i j) (streamingMsgTimesM f (D ω) i j t).1}
            ∩ obsProj ⁻¹' E_obs)
        ∪ ({ω | (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t).2.1
              ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t).2.2)
            ∧ 0 < backlogM ((D ω).stormLoss i j) (streamingMsgTimesM f (D ω) i j t).2.1}
            ∩ obsProj ⁻¹' E_obs) := by
    rintro ω ⟨ho | hsb, he⟩
    · exact Or.inl ⟨ho, he⟩
    · exact Or.inr ⟨hsb, he⟩
  have hmin0 : 0 ≤ min pE (spec.medium.load + spec.channel.load) :=
    le_min hpE (add_nonneg spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg)
  rw [ENNReal.ofReal_add (mul_nonneg spec.outage_valid.load_nonneg hpE)
    (mul_nonneg spec.burst_valid.load_nonneg hmin0)]
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add hO_le hB_le))

/-- Helper: two-time positive-backlog of an `obsParts`-independent episode process `Z` intersected
with an `obsParts`-measurable event `E_obs`, using an Abel release-slack staircase. -/
private theorem eval_measure_two_indepEp_inter_obs_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {Z : Ω → Time → ℝ} (hZ : EpisodeProcess e.rate e.law Z P)
    (hZ_aem : AEMeasurable Z P)
    (hind_Z : IndepFun (fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) Z P)
    {E : ℝ → ℝ} (hE_exp : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {t_a g h_rel : ℝ} (hh : 0 ≤ h_rel)
    (τaF τbF : ((p : obsParts m i j) → p.1.Val) → Time) (hτa_m : Measurable τaF)
    (hτb_m : Measurable τbF)
    (hτ_sp : ∀ ω (b : ℝ), (D ω).released i j t_a - t_a ≤ b →
      τaF (fun p => (D ω).part (refOrientation H) p.1) + max 0 (g - b)
        ≤ τbF (fun p => (D ω).part (refOrientation H) p.1))
    {E_obs : Set ((p : obsParts m i j) → p.1.Val)} (hE : MeasurableSet E_obs) {pE : ℝ}
    (hpE : 0 ≤ pE)
    (hPE : P ((fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) ⁻¹' E_obs)
      ≤ ENNReal.ofReal pE)
    {M : ℕ} {r ff : Fin (M + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k)
    (hR : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < (D ω).released i j t_a - t_a} ≤ ENNReal.ofReal (r k))
    (hff0 : 0 ≤ ff 0) (hffM : Monotone ff) (hffTop : ff (Fin.last M) ≤ e.load)
    (hff_ge : ∀ k : Fin (M + 1), epTwiceCramer e E (max 0 (g - (k.val : ℝ) * h_rel)) ≤ ff k) :
    P ({ω | 0 < backlogM (Z ω) (τaF (fun p => (D ω).part (refOrientation H) p.1))
          ∧ 0 < backlogM (Z ω) (τbF (fun p => (D ω).part (refOrientation H) p.1))}
        ∩ (fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) ⁻¹' E_obs)
      ≤ ENNReal.ofReal (abelRelBound pE r ff e.load) := by
  have _ := hD.prob
  have _ := obsParts_countable m i j
  let obsProj : Ω → (p : obsParts m i j) → p.1.Val :=
    fun ω p => (D ω).part (refOrientation H) p.1
  have hobs_aem : AEMeasurable obsProj P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD (refOrientation H) p.1
  have hhp : Part.hostPaused (R := R) i ∈ obsParts m i j := mem_obsParts_hostPaused m i j
  have hlp : Part.linkPaused (R := R) i j ∈ obsParts m i j := mem_obsParts_linkPaused m i j
  let relAF : ((p : obsParts m i j) → p.1.Val) → ℝ :=
    fun x => releasedM (x ⟨.hostPaused i, hhp⟩) (x ⟨.linkPaused i j, hlp⟩) t_a - t_a
  have hrelAF_m : Measurable relAF :=
    (measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _)
      measurable_const).sub measurable_const
  have hR_eq : ∀ ω, (D ω).released i j t_a - t_a = relAF (obsProj ω) := fun ω => by
    dsimp only [relAF, obsProj]; rw [shaped_released_eq_M (hD.shaped ω) i j t_a]; rfl
  have hR_aem : AEMeasurable (fun ω => (D ω).released i j t_a - t_a) P :=
    (hrelAF_m.comp_aemeasurable hobs_aem).congr (ae_of_all _ fun ω => (hR_eq ω).symm)
  have hS2 : MeasurableSet {q : ((p : obsParts m i j) → p.1.Val) × (Time → ℝ) |
      0 < backlogM q.2 (τaF q.1) ∧ 0 < backlogM q.2 (τbF q.1)} :=
    (measurableSet_lt measurable_const
      (measurable_backlogM_comp measurable_snd (hτa_m.comp measurable_fst))).inter
    (measurableSet_lt measurable_const
      (measurable_backlogM_comp measurable_snd (hτb_m.comp measurable_fst)))
  have hS1 : MeasurableSet {q : ((p : obsParts m i j) → p.1.Val) × (Time → ℝ) |
      0 < backlogM q.2 (τaF q.1)} :=
    measurableSet_lt measurable_const
      (measurable_backlogM_comp measurable_snd (hτa_m.comp measurable_fst))
  have hslice : ∀ (I : Set ℝ) (b : ℝ), MeasurableSet I → (∀ x ∈ I, x ≤ b) →
      P ({ω | 0 < backlogM (Z ω) (τaF (obsProj ω)) ∧ 0 < backlogM (Z ω) (τbF (obsProj ω))}
          ∩ (obsProj ⁻¹' E_obs ∩ {ω | (D ω).released i j t_a - t_a ∈ I}))
        ≤ P (obsProj ⁻¹' E_obs ∩ {ω | (D ω).released i j t_a - t_a ∈ I})
          * ENNReal.ofReal (epTwiceCramer e E (max 0 (g - b))) := fun I b hI hb => by
    let A : Set ((p : obsParts m i j) → p.1.Val) :=
      E_obs ∩ {x | relAF x ∈ I} ∩ {x | τaF x + max 0 (g - b) ≤ τbF x}
    have hA : MeasurableSet A :=
      (hE.inter (hrelAF_m hI)).inter (measurableSet_le (hτa_m.add measurable_const) hτb_m)
    have hsub : ({ω | 0 < backlogM (Z ω) (τaF (obsProj ω)) ∧ 0 < backlogM (Z ω) (τbF (obsProj ω))}
          ∩ (obsProj ⁻¹' E_obs ∩ {ω | (D ω).released i j t_a - t_a ∈ I}))
        ⊆ {ω | obsProj ω ∈ A
            ∧ (0 < backlogM (Z ω) (τaF (obsProj ω)) ∧ 0 < backlogM (Z ω) (τbF (obsProj ω)))} :=
      fun ω ⟨hZ2, he, hIω⟩ => ⟨⟨⟨he, by change relAF (obsProj ω) ∈ I; rwa [← hR_eq ω]⟩,
        hτ_sp ω b (hb _ hIω)⟩, hZ2⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hobs_aem hZ_aem hind_Z
      hA (Q := fun x z => 0 < backlogM z (τaF x) ∧ 0 < backlogM z (τbF x)) hS2
      (fun x hx => measure_epTwo_cramer_le hv hE_exp hZ (le_max_left _ _) hx.2)).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨hω.1.1, by
      change (D ω).released i j t_a - t_a ∈ I; rw [hR_eq ω]; exact hω.1.2⟩) le_rfl
  have htail : P ({ω | 0 < backlogM (Z ω) (τaF (obsProj ω)) ∧ 0 < backlogM (Z ω) (τbF (obsProj ω))}
          ∩ (obsProj ⁻¹' E_obs ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t_a - t_a}))
        ≤ P (obsProj ⁻¹' E_obs ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t_a - t_a})
          * ENNReal.ofReal e.load := by
    let A : Set ((p : obsParts m i j) → p.1.Val) := E_obs ∩ {x | (M : ℝ) * h_rel < relAF x}
    have hA : MeasurableSet A := hE.inter (measurableSet_lt measurable_const hrelAF_m)
    have hsub : ({ω | 0 < backlogM (Z ω) (τaF (obsProj ω)) ∧ 0 < backlogM (Z ω) (τbF (obsProj ω))}
          ∩ (obsProj ⁻¹' E_obs ∩ {ω | (M : ℝ) * h_rel < (D ω).released i j t_a - t_a}))
        ⊆ {ω | obsProj ω ∈ A ∧ 0 < backlogM (Z ω) (τaF (obsProj ω))} :=
      fun ω ⟨hZ2, he, hgt⟩ => ⟨⟨he, by
        change (M : ℝ) * h_rel < relAF (obsProj ω)
        rwa [← hR_eq ω]⟩, hZ2.1⟩
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hobs_aem hZ_aem hind_Z
      hA (Q := fun x z => 0 < backlogM z (τaF x)) hS1
      (fun x _ => hv.measure_pos_le hZ (τaF x))).trans ?_)
    refine mul_le_mul' (measure_mono fun ω hω => ⟨hω.1, by
      change (M : ℝ) * h_rel < (D ω).released i j t_a - t_a; rw [hR_eq ω]; exact hω.2⟩) le_rfl
  exact measure_inter_abelRel_le hh hR_aem (hobs_aem.nullMeasurableSet_preimage hE) hpE hr0
    hff0 hffM hffTop hPE hR
    ((hslice (Set.Iic 0) 0 measurableSet_Iic fun _ hx => hx).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by simpa using hff_ge 0))))
    (fun k => (hslice (Set.Ioc ((k.val : ℝ) * h_rel) (((k.val + 1 : ℕ) : ℝ) * h_rel))
      (((k.val + 1 : ℕ) : ℝ) * h_rel) measurableSet_Ioc fun _ hx => hx.2).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hff_ge k.succ))))
    htail

/-- Two-attempt loss intersected with an `obsParts`-measurable event `E_obs` (such as delay
exceedance on the third attempt): exact outage + cross + storm-split burst Abel staircase! -/
theorem eval_measure_two_loss_inter_obs_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H}
    (spec : TwoPhaseLinkEpisodes m f i j) {E : ℝ → ℝ} (hE_exp : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z)
    {t_a t_b g h_rel : ℝ} (hh : 0 ≤ h_rel) (hg : 0 ≤ g) (ht : t_a + g ≤ t_b)
    {E_obs : Set ((p : obsParts m i j) → p.1.Val)} (hE : MeasurableSet E_obs) {pE pS : ℝ}
    (hpE : 0 ≤ pE) (hpS : 0 ≤ pS)
    (hPE : P ((fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) ⁻¹' E_obs)
      ≤ ENNReal.ofReal pE)
    (hPS : P {ω | (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t_a).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t_a).2.2)
          ∧ (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t_b).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t_b).2.2)}
      ≤ ENNReal.ofReal pS)
    {M : ℕ} {r fo fl : Fin (M + 1) → ℝ} (hr0 : ∀ k, 0 ≤ r k)
    (hR : ∀ k : Fin (M + 1),
      P {ω | (k.val : ℝ) * h_rel < (D ω).released i j t_a - t_a} ≤ ENNReal.ofReal (r k))
    (hfo0 : 0 ≤ fo 0) (hfoM : Monotone fo) (hfoTop : fo (Fin.last M) ≤ spec.outage.load)
    (hfo_ge : ∀ k : Fin (M + 1),
      epTwiceCramer spec.outage E (max 0 (g - (k.val : ℝ) * h_rel)) ≤ fo k)
    (hfl0 : 0 ≤ fl 0) (hflM : Monotone fl) (hflTop : fl (Fin.last M) ≤ spec.burst.load)
    (hfl_ge : ∀ k : Fin (M + 1),
      epTwiceCramer spec.burst E (max 0 (g - (k.val : ℝ) * h_rel)) ≤ fl k) :
    P ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t_a)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t_b)}
        ∩ (fun ω (p : obsParts m i j) => (D ω).part (refOrientation H) p.1) ⁻¹' E_obs)
      ≤ ENNReal.ofReal (abelRelBound pE r fo spec.outage.load
          + 2 * spec.outage.load * spec.burst.load
              * min pE (spec.medium.load + spec.channel.load)
          + abelRelBound (min pE pS) r fl spec.burst.load) := by
  have _ := hD.prob
  have _ := obsParts_countable m i j
  have hY := streamingLossModel hD spec
  let obsProj : Ω → (p : obsParts m i j) → p.1.Val :=
    fun ω p => (D ω).part (refOrientation H) p.1
  have hobs_aem : AEMeasurable obsProj P :=
    aemeasurable_pi_iff.mpr fun p => aemeasurable_part hD (refOrientation H) p.1
  have hhp : Part.hostPaused (R := R) i ∈ obsParts m i j := mem_obsParts_hostPaused m i j
  have hlp : Part.linkPaused (R := R) i j ∈ obsParts m i j := mem_obsParts_linkPaused m i j
  have hms : Part.mediumStorm (R := R) i ∈ obsParts m i j := mem_obsParts_mediumStorm m i j
  have hcs : Part.channelStorm (H := H) (R := R) ∈ obsParts m i j := mem_obsParts_channelStorm m i j
  have hsp : ∀ h : i ≠ m.sender, Part.split (pairOf i m.sender h) ∈ obsParts m i j :=
    fun h => Or.inl (mem_reachesParts_split_sender m i j h)
  let relF : Time → ((p : obsParts m i j) → p.1.Val) → Time := fun t x =>
    releasedM (x ⟨.hostPaused i, hhp⟩) (x ⟨.linkPaused i j, hlp⟩) t
  let lvF : Time → ((p : obsParts m i j) → p.1.Val) → Time := fun t x =>
    leavesM (x ⟨.hostPaused i, hhp⟩) t
  let ctF : Time → ((p : obsParts m i j) → p.1.Val) → Time := fun t x =>
    lvF t x + splitOfParts i m.sender (obsParts m i j) hsp x * f.roundTrip i m.sender
  have hrelF_m : ∀ t, Measurable (relF t) := fun _ =>
    measurable_releasedM_comp (measurable_pi_apply _) (measurable_pi_apply _) measurable_const
  have hlvF_m : ∀ t, Measurable (lvF t) := fun _ =>
    measurable_leavesM_comp (measurable_pi_apply _) measurable_const
  have hctF_m : ∀ t, Measurable (ctF t) := fun t =>
    (hlvF_m t).add ((measurable_splitOfParts i m.sender (obsParts m i j) hsp).mul measurable_const)
  let stAt : Time → Set ((p : obsParts m i j) → p.1.Val) := fun t =>
    {x | 0 < backlogM (x ⟨.mediumStorm i, hms⟩) (lvF t x)
      ∨ 0 < backlogM (x ⟨.channelStorm, hcs⟩) (ctF t x)}
  have hstAt_m : ∀ t, MeasurableSet (stAt t) := fun t =>
    (measurableSet_lt measurable_const
      (measurable_backlogM_comp (measurable_pi_apply _) (hlvF_m t))).union
    (measurableSet_lt measurable_const
      (measurable_backlogM_comp (measurable_pi_apply _) (hctF_m t)))
  have hdisj_o : Disjoint (obsParts m i j) {.outage i j} :=
    Set.disjoint_of_subset_right (by simp) (disjoint_obsParts_outage_stormLoss m i j)
  have hdisj_b : Disjoint (obsParts m i j) {.stormLoss i j} :=
    Set.disjoint_of_subset_right (by simp) (disjoint_obsParts_outage_stormLoss m i j)
  have hind_o : IndepFun obsProj (fun ω => (D ω).outage i j) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H) hdisj_o measurable_id
      (measurable_pi_apply (⟨.outage i j, rfl⟩ : ({.outage i j} : Set (Part H R))))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hind_b : IndepFun obsProj (fun ω => (D ω).stormLoss i j) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H) hdisj_b measurable_id
      (measurable_pi_apply (⟨.stormLoss i j, rfl⟩ : ({.stormLoss i j} : Set (Part H R))))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hind_ob : IndepFun obsProj (fun ω => ((D ω).outage i j, (D ω).stormLoss i j)) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H) (disjoint_obsParts_outage_stormLoss m i j)
      measurable_id
      (φ₂ := fun x => (x ⟨.outage i j, Or.inl rfl⟩, x ⟨.stormLoss i j, Or.inr rfl⟩))
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hind_o_b : IndepFun (fun ω => (D ω).outage i j) (fun ω => (D ω).stormLoss i j) P :=
    (indepFun_parts_of_disjoint hD (refOrientation H)
      (by rw [Set.disjoint_singleton_right]; simp :
        Disjoint ({.outage i j} : Set (Part H R)) {.stormLoss i j})
      (measurable_pi_apply (⟨.outage i j, rfl⟩ : ({.outage i j} : Set (Part H R))))
      (measurable_pi_apply (⟨.stormLoss i j, rfl⟩ : ({.stormLoss i j} : Set (Part H R))))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hOO : P ({ω | 0 < backlogM ((D ω).outage i j) (relF t_a (obsProj ω))
          ∧ 0 < backlogM ((D ω).outage i j) (relF t_b (obsProj ω))} ∩ obsProj ⁻¹' E_obs)
      ≤ ENNReal.ofReal (abelRelBound pE r fo spec.outage.load) :=
    eval_measure_two_indepEp_inter_obs_le hD spec.outage_valid hY.outage
      (hD.outage_law i j).aemeasurable_path hind_o hE_exp hh (relF t_a) (relF t_b)
      (hrelF_m t_a) (hrelF_m t_b) (fun ω b hb => by
        have hsp := (spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j hg ht hb).1
        change releasedM ((D ω).hostPaused i) ((D ω).linkPaused i j) t_a + max 0 (g - b)
          ≤ releasedM ((D ω).hostPaused i) ((D ω).linkPaused i j) t_b
        rw [← shaped_released_eq_M (hD.shaped ω) i j t_a,
          ← shaped_released_eq_M (hD.shaped ω) i j t_b]; exact hsp)
      hE hpE hPE hr0 hR hfo0 hfoM hfoTop hfo_ge
  have hst1_bd : ∀ t, P (obsProj ⁻¹' (E_obs ∩ stAt t))
      ≤ ENNReal.ofReal (min pE (spec.medium.load + spec.channel.load)) := fun t => by
    rw [ENNReal.ofReal_min]
    refine le_min ((measure_mono (Set.preimage_mono Set.inter_subset_left)).trans hPE) ?_
    have hsub : obsProj ⁻¹' (E_obs ∩ stAt t)
        ⊆ {ω | 0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t).2.1
            ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t).2.2} := by
      intro ω ⟨_, hst⟩
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender) at hst
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)] at hst
      exact hst
    refine (measure_mono hsub).trans ?_
    have hτ : AEMeasurable (fun ω => streamingMsgTimesM f (D ω) i j t) P :=
      (measurable_pi_apply ()).comp_aemeasurable
        (aemeasurable_streamingMsgTimesM_det hD i j (fun _ : Unit => t))
    have hind : IndepFun (fun ω => streamingMsgTimesM f (D ω) i j t)
        (fun ω => streamingLossPaths (D ω) i j) P :=
      (indepFun_streamingMsgTimesM_lossPaths_det hD i j (fun _ : Unit => t)).comp
        (measurable_pi_apply ()) measurable_id
    have hS_mc : MeasurableSet {q : MessageTimes × LossPaths |
        0 < backlogM q.2.2.1.1 q.1.2.1 ∨ 0 < backlogM q.2.2.1.2 q.1.2.2} :=
      (measurableSet_lt measurable_const (measurable_backlogM_comp
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp (measurable_snd.comp measurable_fst)))).union
      (measurableSet_lt measurable_const (measurable_backlogM_comp
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact measure_mem_le_of_indepFun hτ (aemeasurable_streamingLossPaths hD i j) hind hS_mc
      (fun q => by
        rw [ENNReal.ofReal_add spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg]
        exact (measure_union_le _ _).trans (add_le_add
          (spec.medium_valid.measure_pos_le hY.medium q.2.1)
          (spec.channel_valid.measure_pos_le hY.channel q.2.2)))
  have hcross : ∀ (t1 t2 : Time),
      P ({ω | 0 < backlogM ((D ω).outage i j) (relF t1 (obsProj ω))
          ∧ obsProj ω ∈ stAt t2
          ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t2 (obsProj ω))} ∩ obsProj ⁻¹' E_obs)
        ≤ ENNReal.ofReal (spec.outage.load * spec.burst.load
            * min pE (spec.medium.load + spec.channel.load)) := fun t1 t2 => by
    have hS : MeasurableSet {q : ((p : obsParts m i j) → p.1.Val) × ((Time → ℝ) × (Time → ℝ)) |
        0 < backlogM q.2.1 (relF t1 q.1) ∧ 0 < backlogM q.2.2 (lvF t2 q.1)} :=
      (measurableSet_lt measurable_const (measurable_backlogM_comp
        (measurable_fst.comp measurable_snd) ((hrelF_m t1).comp measurable_fst))).inter
      (measurableSet_lt measurable_const (measurable_backlogM_comp
        (measurable_snd.comp measurable_snd) ((hlvF_m t2).comp measurable_fst)))
    have hsub : ({ω | 0 < backlogM ((D ω).outage i j) (relF t1 (obsProj ω))
            ∧ obsProj ω ∈ stAt t2
            ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t2 (obsProj ω))} ∩ obsProj ⁻¹' E_obs)
        ⊆ {ω | obsProj ω ∈ E_obs ∩ stAt t2
            ∧ (0 < backlogM ((D ω).outage i j) (relF t1 (obsProj ω))
              ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t2 (obsProj ω)))} :=
      fun ω ⟨⟨ho, hst, hb⟩, he⟩ => ⟨⟨he, hst⟩, ⟨ho, hb⟩⟩
    have hfix : ∀ x, P {ω | 0 < backlogM ((D ω).outage i j) (relF t1 x)
          ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t2 x)}
        ≤ ENNReal.ofReal (spec.outage.load * spec.burst.load) := fun x => by
      have hm1 : MeasurableSet {y : Time → ℝ | 0 < backlogM y (relF t1 x)} :=
        measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
      have hm2 : MeasurableSet {y : Time → ℝ | 0 < backlogM y (lvF t2 x)} :=
        measurableSet_lt measurable_const (measurable_backlogM_comp measurable_id measurable_const)
      change P ((fun ω => (D ω).outage i j) ⁻¹' {y | 0 < backlogM y (relF t1 x)}
        ∩ (fun ω => (D ω).stormLoss i j) ⁻¹' {y | 0 < backlogM y (lvF t2 x)}) ≤ _
      rw [hind_o_b.measure_inter_preimage_eq_mul _ _ hm1 hm2,
        ENNReal.ofReal_mul spec.outage_valid.load_nonneg]
      exact mul_le_mul' (spec.outage_valid.measure_pos_le hY.outage (relF t1 x))
        (spec.burst_valid.measure_pos_le hY.burst (lvF t2 x))
    refine (measure_mono hsub).trans ((measure_inter_mem_le_of_indepFun hobs_aem
      ((hD.outage_law i j).aemeasurable_path.prodMk (hD.stormLoss_law i j).aemeasurable_path)
      hind_ob (hE.inter (hstAt_m t2))
      (Q := fun x y => 0 < backlogM y.1 (relF t1 x) ∧ 0 < backlogM y.2 (lvF t2 x)) hS
      (fun x _ => hfix x)).trans ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg spec.outage_valid.load_nonneg spec.burst_valid.load_nonneg),
      mul_comm (P _)]
    exact mul_le_mul' le_rfl (hst1_bd t2)
  have hBB : P ({ω | 0 < backlogM ((D ω).stormLoss i j) (lvF t_a (obsProj ω))
          ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t_b (obsProj ω))}
        ∩ obsProj ⁻¹' (E_obs ∩ (stAt t_a ∩ stAt t_b)))
      ≤ ENNReal.ofReal (abelRelBound (min pE pS) r fl spec.burst.load) := by
    have hPE' : P (obsProj ⁻¹' (E_obs ∩ (stAt t_a ∩ stAt t_b))) ≤ ENNReal.ofReal (min pE pS) := by
      rw [ENNReal.ofReal_min]
      refine le_min ((measure_mono (Set.preimage_mono Set.inter_subset_left)).trans hPE) ?_
      refine (measure_mono ?_).trans hPS
      intro ω ⟨_, hsta, hstb⟩
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t_a)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t_a
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender) at hsta
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t_b)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t_b
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender) at hstb
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)] at hsta hstb
      exact ⟨hsta, hstb⟩
    exact eval_measure_two_indepEp_inter_obs_le hD spec.burst_valid hY.burst
      (hD.stormLoss_law i j).aemeasurable_path hind_b hE_exp hh (lvF t_a) (lvF t_b)
      (hlvF_m t_a) (hlvF_m t_b) (fun ω b hb => by
        have hsp := (spacedBy_streamingMsgTimes_of_released_le (hD.shaped ω) i j hg ht hb).2.1
        change leavesM ((D ω).hostPaused i) t_a + max 0 (g - b)
          ≤ leavesM ((D ω).hostPaused i) t_b
        rw [← shaped_leaves_eq_M (hD.shaped ω) i t_a,
          ← shaped_leaves_eq_M (hD.shaped ω) i t_b]; exact hsp)
      (hE.inter ((hstAt_m t_a).inter (hstAt_m t_b))) (le_min hpE hpS) hPE' hr0 hR
      hfl0 hflM hflTop hfl_ge
  have hcov : ({ω | EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t_a)
          ∧ EpisodeLoss (streamingLossPaths (D ω) i j) (streamingMsgTimesM f (D ω) i j t_b)}
        ∩ obsProj ⁻¹' E_obs)
      ⊆ ({ω | 0 < backlogM ((D ω).outage i j) (relF t_a (obsProj ω))
            ∧ 0 < backlogM ((D ω).outage i j) (relF t_b (obsProj ω))} ∩ obsProj ⁻¹' E_obs)
        ∪ (({ω | 0 < backlogM ((D ω).outage i j) (relF t_a (obsProj ω))
              ∧ obsProj ω ∈ stAt t_b
              ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t_b (obsProj ω))} ∩ obsProj ⁻¹' E_obs)
          ∪ ({ω | 0 < backlogM ((D ω).outage i j) (relF t_b (obsProj ω))
              ∧ obsProj ω ∈ stAt t_a
              ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t_a (obsProj ω))} ∩ obsProj ⁻¹' E_obs))
        ∪ ({ω | 0 < backlogM ((D ω).stormLoss i j) (lvF t_a (obsProj ω))
            ∧ 0 < backlogM ((D ω).stormLoss i j) (lvF t_b (obsProj ω))}
          ∩ obsProj ⁻¹' (E_obs ∩ (stAt t_a ∩ stAt t_b))) := by
    rintro ω ⟨⟨ha, hb⟩, he⟩
    have hsta : (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t_a).2.1
        ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t_a).2.2) →
        obsProj ω ∈ stAt t_a := fun h => by
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t_a)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t_a
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender)
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]; exact h
    have hstb : (0 < backlogM ((D ω).mediumStorm i) (streamingMsgTimesM f (D ω) i j t_b).2.1
        ∨ 0 < backlogM (D ω).channelStorm (streamingMsgTimesM f (D ω) i j t_b).2.2) →
        obsProj ω ∈ stAt t_b := fun h => by
      change 0 < backlogM ((D ω).mediumStorm i) (leavesM ((D ω).hostPaused i) t_b)
        ∨ 0 < backlogM (D ω).channelStorm (leavesM ((D ω).hostPaused i) t_b
          + splitOfParts i m.sender (obsParts m i j) hsp (obsProj ω) * f.roundTrip i m.sender)
      rw [splitOfParts_eq i m.sender (D ω) (hD.split_swap ω)]; exact h
    rcases ha with hoa | ⟨hsa, hba⟩ <;> rcases hb with hob | ⟨hsb, hbb⟩
    · exact Or.inl (Or.inl ⟨⟨hoa, hob⟩, he⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨⟨hoa, hstb hsb, hbb⟩, he⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨⟨hob, hsta hsa, hba⟩, he⟩))
    · exact Or.inr ⟨⟨hba, hbb⟩, ⟨he, hsta hsa, hstb hsb⟩⟩
  have hab_nn : ∀ {p0 : ℝ} {g0 : Fin (M + 1) → ℝ} {top : ℝ},
      0 ≤ p0 → 0 ≤ g0 0 → Monotone g0 → g0 (Fin.last M) ≤ top →
      0 ≤ abelRelBound p0 r g0 top := fun {p0 g0 top} hp0 hg0 hgM hgT => by
    unfold abelRelBound
    exact add_nonneg (add_nonneg (mul_nonneg hp0 hg0)
      (Finset.sum_nonneg fun k _ => mul_nonneg (le_min hp0 (hr0 _))
        (sub_nonneg.2 (hgM (Fin.castSucc_le_succ k)))))
      (mul_nonneg (le_min hp0 (hr0 _)) (sub_nonneg.2 hgT))
  have h1_nn := hab_nn hpE hfo0 hfoM hfoTop
  have hmin0 : 0 ≤ min pE (spec.medium.load + spec.channel.load) :=
    le_min hpE (add_nonneg spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg)
  have h2_nn : 0 ≤ 2 * spec.outage.load * spec.burst.load
      * min pE (spec.medium.load + spec.channel.load) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two spec.outage_valid.load_nonneg)
      spec.burst_valid.load_nonneg) hmin0
  have h3_nn := hab_nn (le_min hpE hpS) hfl0 hflM hflTop
  rw [ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) h3_nn, ENNReal.ofReal_add h1_nn h2_nn,
    show 2 * spec.outage.load * spec.burst.load * min pE (spec.medium.load + spec.channel.load)
      = 2 * (spec.outage.load * spec.burst.load
          * min pE (spec.medium.load + spec.channel.load)) by ring,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, two_mul]
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hOO
      ((measure_union_le _ _).trans (add_le_add (hcross t_a t_b) (hcross t_b t_a)))))
    hBB))

/-- Exact playback overhead for speaker `s : Fin 2` of regime `r`:
`speakerLead s + outBlockDur s + 1 / rate` (`109 / 9600` for `s = 0`, `205 / 9600` for `s = 1`). -/
def evalSpeakerOverhead (r : RegimeLayout) (s : Fin 2) : ℝ :=
  r.told.speakerLead s + (r.told.devBlockSize (some s) : ℝ) / r.told.rate + 1 / r.told.rate

theorem evalSpeakerOverhead_zero (r : RegimeLayout) :
    evalSpeakerOverhead r 0 = 109 / 9600 := by
  unfold evalSpeakerOverhead RegimeLayout.told mkRegimeTold
  norm_num [Matrix.cons_val_zero]

theorem evalSpeakerOverhead_one (r : RegimeLayout) :
    evalSpeakerOverhead r 1 = 205 / 9600 := by
  unfold evalSpeakerOverhead RegimeLayout.told mkRegimeTold
  norm_num [Matrix.cons_val_one]

/-- Deterministic `(k = 4, r = 2)` MDS-FEC + `K`-attempt spaced ARQ schedule for a capture block
at `tCap` with playout level `L` on speaker `s : Fin 2` of regime `r`, using exact playback
overhead `evalSpeakerOverhead r s` and FEC formation span `4 / 125 = 3 * blockDur`. -/
structure EvalLinkSchedule (r : RegimeLayout) (s : Fin 2) (L : ℝ) (K : ℕ) (δ : ℝ)
    {ι : Type*} (sendTime : ι → Time) (pktSeq : ι → ℕ)
    (sym : Fin (4 + 2) → ι) (ℓ : Fin (4 + 2)) (att : ℕ → ι) (tCap : Time)
    (D : Ω → Draw (Fin 3) 2) (missed : Set Ω) : Prop where
  pkt_inj : Function.Injective pktSeq
  sym_inj : Function.Injective sym
  att_inj : Set.InjOn att (Set.Iio K)
  own_eq : att 0 = sym ℓ
  new_att : ∀ a, 1 ≤ a → a < K → ∀ j', att a ≠ sym j'
  sym_time : ∀ j', sendTime (sym j') ≤ tCap + 4 / 125
  att_time : ∀ a : Fin K, sendTime (att a.val) ≤ tCap + (a.val : ℝ) * δ
  att_spaced : ∀ a m, 1 ≤ m → a + m < K →
    sendTime (att a) + (m : ℝ) * δ ≤ sendTime (att (a + m))
  rec_arq : ∀ ω (a : Fin K),
    ¬ (D ω).lost (mkRegimeMember r) 0 (r.told.host s) (sendTime (att a.val)) (pktSeq (att a.val)) →
    (D ω).observed (mkRegimeMember r) 0 (r.told.host s) (sendTime (att a.val)) (pktSeq (att a.val))
      ≤ tCap + (L - evalSpeakerOverhead r s) →
    ω ∉ missed
  rec_fec : ∀ ω,
    MdsFecRecoverable (k := 4) (p := 2) (fun j' : Fin (4 + 2) => by
      classical
      exact decide ((D ω).lost (mkRegimeMember r) 0 (r.told.host s) (sendTime (sym j'))
          (pktSeq (sym j'))
        ∨ tCap + (L - evalSpeakerOverhead r s)
          < (D ω).observed (mkRegimeMember r) 0 (r.told.host s) (sendTime (sym j'))
              (pktSeq (sym j')))) →
    ω ∉ missed

private theorem mem_allNonDropParts_split_sender [DecidableEq H] (m : Told H R) (i j : H)
    (h : i ≠ m.sender) : Part.split (pairOf i m.sender h) ∈ allNonDropParts m i j :=
  Or.inl (Or.inl (mem_reachesParts_split_sender m i j h))

/-- Helper: joint non-drop failure set `T_joint x` on `allNonDropParts m i j` combining
`EpisodeLoss` and `deadline < observed`. -/
private def jointFailSet [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (deadline : Time) (t : Time) (q : ℕ) :
    Set ((p : allNonDropParts m i j) → p.1.Val) :=
  let hhp : Part.hostPaused (R := R) i ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_hostPaused m i j)
  let hlp : Part.linkPaused (R := R) i j ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_linkPaused m i j)
  let hms : Part.mediumStorm (R := R) i ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_mediumStorm m i j)
  let hcs : Part.channelStorm (H := H) (R := R) ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_channelStorm m i j)
  let ho : Part.outage (R := R) i j ∈ allNonDropParts m i j := Or.inr (by simp [lossParts])
  let hb : Part.stormLoss (R := R) i j ∈ allNonDropParts m i j := Or.inr (by simp [lossParts])
  {w | EpisodeLoss (w ⟨.outage i j, ho⟩, (w ⟨.mediumStorm i, hms⟩, w ⟨.channelStorm, hcs⟩),
          w ⟨.stormLoss i j, hb⟩)
        (releasedM (w ⟨.hostPaused i, hhp⟩) (w ⟨.linkPaused i j, hlp⟩) t,
          leavesM (w ⟨.hostPaused i, hhp⟩) t,
          leavesM (w ⟨.hostPaused i, hhp⟩) t
            + splitOfParts i m.sender (allNonDropParts m i j)
                (mem_allNonDropParts_split_sender m i j) w * f.roundTrip i m.sender)
      ∨ deadline < observedOfParts f i j t q (fun p => w ⟨p.1, Or.inl p.2⟩)}

private theorem measurableSet_jointFailSet [DecidableEq H] {m : Told H R} (f : Member m) (i j : H)
    (deadline t : Time) (q : ℕ) :
    MeasurableSet (jointFailSet f i j deadline t q) := by
  unfold jointFailSet
  have hobs_m : Measurable (fun (w : (p : allNonDropParts m i j) → p.1.Val) (p : obsParts m i j) =>
      w ⟨p.1, Or.inl p.2⟩) :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply (⟨p.1, Or.inl p.2⟩ : allNonDropParts m i j)
  have hdel_m : MeasurableSet {w : (p : allNonDropParts m i j) → p.1.Val |
      deadline < observedOfParts f i j t q (fun p => w ⟨p.1, Or.inl p.2⟩)} :=
    measurableSet_lt measurable_const ((measurable_observedOfParts f i j t q).comp hobs_m)
  have hhp : Part.hostPaused (R := R) i ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_hostPaused m i j)
  have hlp : Part.linkPaused (R := R) i j ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_linkPaused m i j)
  have hms : Part.mediumStorm (R := R) i ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_mediumStorm m i j)
  have hcs : Part.channelStorm (H := H) (R := R) ∈ allNonDropParts m i j :=
    Or.inl (mem_obsParts_channelStorm m i j)
  have ho : Part.outage (R := R) i j ∈ allNonDropParts m i j := Or.inr (by simp [lossParts])
  have hb : Part.stormLoss (R := R) i j ∈ allNonDropParts m i j := Or.inr (by simp [lossParts])
  have hhp_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      (w ⟨.hostPaused i, hhp⟩ : Time → ℝ)) :=
    measurable_pi_apply (⟨.hostPaused i, hhp⟩ : allNonDropParts m i j)
  have hlp_p_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      (w ⟨.linkPaused i j, hlp⟩ : Time → ℝ)) :=
    measurable_pi_apply (⟨.linkPaused i j, hlp⟩ : allNonDropParts m i j)
  have hlv_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      leavesM (w ⟨.hostPaused i, hhp⟩) t) :=
    measurable_leavesM_comp hhp_m measurable_const
  have hrel_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      releasedM (w ⟨.hostPaused i, hhp⟩) (w ⟨.linkPaused i j, hlp⟩) t) :=
    measurable_releasedM_comp hhp_m hlp_p_m measurable_const
  have hct_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      leavesM (w ⟨.hostPaused i, hhp⟩) t
        + splitOfParts i m.sender (allNonDropParts m i j)
            (mem_allNonDropParts_split_sender m i j) w * f.roundTrip i m.sender) :=
    hlv_m.add ((measurable_splitOfParts i m.sender (allNonDropParts m i j)
      (mem_allNonDropParts_split_sender m i j)).mul measurable_const)
  have hlp_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      ((w ⟨.outage i j, ho⟩, (w ⟨.mediumStorm i, hms⟩, w ⟨.channelStorm, hcs⟩),
        w ⟨.stormLoss i j, hb⟩) : LossPaths)) :=
    (measurable_pi_apply _).prodMk
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk (measurable_pi_apply _))
  have hmt_m : Measurable (fun w : (p : allNonDropParts m i j) → p.1.Val =>
      ((releasedM (w ⟨.hostPaused i, hhp⟩) (w ⟨.linkPaused i j, hlp⟩) t,
        leavesM (w ⟨.hostPaused i, hhp⟩) t,
        leavesM (w ⟨.hostPaused i, hhp⟩) t
          + splitOfParts i m.sender (allNonDropParts m i j)
              (mem_allNonDropParts_split_sender m i j) w * f.roundTrip i m.sender) :
        MessageTimes)) :=
    hrel_m.prodMk (hlv_m.prodMk hct_m)
  exact ((hmt_m.prodMk hlp_m) measurableSet_episodeLoss).union hdel_m

private theorem mem_jointFailSet_iff [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Shaped f) (hswap : ∀ a b, d.split a b + d.split b a = 1) (i j : H)
    (deadline t : Time) (q : ℕ) :
    (fun p : allNonDropParts m i j => d.part (refOrientation H) p.1)
        ∈ jointFailSet f i j deadline t q
      ↔ EpisodeLoss (streamingLossPaths d i j) (streamingMsgTimesM f d i j t)
          ∨ deadline < d.observed f i j t q := by
  change EpisodeLoss (streamingLossPaths d i j)
      (releasedM (d.hostPaused i) (d.linkPaused i j) t, leavesM (d.hostPaused i) t,
        leavesM (d.hostPaused i) t + splitOfParts i m.sender (allNonDropParts m i j)
          (mem_allNonDropParts_split_sender m i j)
          (fun p => d.part (refOrientation H) p.1) * f.roundTrip i m.sender)
      ∨ deadline < observedOfParts f i j t q (fun p => d.part (refOrientation H) p.1) ↔ _
  rw [splitOfParts_eq i m.sender d hswap, observedOfParts_eq f i j t q hd]
  rfl

/-- Pure rational evaluator for the exact `K = 3`, `(4 + 2, 4)` MDS-FEC + ARQ joint miss bound. -/
def fecArqK3MissBound (p pL pDsym pD0 pD1 pD2 pL01 pL02 pL12 pL012
    pL01D2 pL02D1 pL12D0 oLoad lLoad mcLoad : ℝ) : ℝ :=
  let pLD : ℝ → ℝ := fun q => oLoad * q + lLoad * min q mcLoad
  10 * p ^ 5
    + 5 * p ^ 3 * (pL + pDsym)
    + p ^ 2 * (3 * pL + pD0 + pD1 + pD2)
    + p * ((pL01 + pLD pD1 + pLD pD0 + pD0)
          + (pL02 + pLD pD2 + pLD pD0 + pD0)
          + (pL12 + pLD pD2 + pLD pD1 + pD1))
    + (pL012 + pL01D2 + pL02D1 + pL12D0 + pLD pD1 + 2 * pLD pD0 + pD0)

/-- **Joint `(4 + 2, 4)` MDS-FEC + `K = 1` attempt delivery+delay miss bound** in `StreamingWorld`. -/
theorem streaming_fecArq_joint_miss_le_K1 {r : RegimeLayout} {s : Fin 2} {L δ : ℝ}
    {ι : Type*} {sendTime : ι → Time} {pktSeq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    {missed : Set Ω} (hD : Prior r.told (mkRegimeMember r) P D)
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (hsch : EvalLinkSchedule r s L 1 δ sendTime pktSeq sym ℓ att tCap D missed)
    {Dnet pDsym pD0 : ℝ} (hDnet : Dnet ≤ L - evalSpeakerOverhead r s)
    (hpDsym_nn : 0 ≤ pDsym) (hpD0_nn : 0 ≤ pD0)
    (hDsym : ∀ j' : Fin (4 + 2),
      P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
          (sendTime (sym j')) (pktSeq (sym j')) (Dnet - 4 / 125)} ≤ ENNReal.ofReal pDsym)
    (hD0 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        (sendTime (att 0)) (pktSeq (att 0)) Dnet} ≤ ENNReal.ofReal pD0) :
    let p := (r.link 0 (r.told.host s)).loss
    let pL := lossOnceBound spec.outage spec.medium spec.channel spec.burst
    P missed ≤ ENNReal.ofReal (10 * p ^ 3 + 5 * p * (pL + pDsym) + (pL + pD0)) := by
  have _ := hD.prob
  let f := mkRegimeMember r
  let j := r.told.host s
  let p := (r.link 0 j).loss
  let pL := lossOnceBound spec.outage spec.medium spec.channel spec.burst
  let deadline := tCap + (L - evalSpeakerOverhead r s)
  have hp0 : 0 ≤ p := (r.link 0 j).loss_nonneg
  have hpL0 : 0 ≤ pL := lossOnceBound_nonneg spec.outage_valid spec.medium_valid
    spec.channel_valid spec.burst_valid
  let W : Ω → (q : allNonDropParts r.told 0 j) → q.1.Val :=
    fun ω q => (D ω).part (refOrientation (Fin 3)) q.1
  let drop : ι → Ω → Bool := fun x ω => (D ω).dropped 0 j (pktSeq x)
  let T : ι → Set ((q : allNonDropParts r.told 0 j) → q.1.Val) :=
    fun x => jointFailSet f 0 j deadline (sendTime x) (pktSeq x)
  have hW_ind : IndepFun W (fun ω x => drop x ω) P :=
    (indepFun_parts_of_disjoint hD (refOrientation (Fin 3))
      (disjoint_allNonDropParts_dropParts r.told 0 j) measurable_id
      (φ₂ := fun y x => y ⟨.dropped 0 j (pktSeq x), ⟨pktSeq x, rfl⟩⟩)
      (measurable_pi_iff.mpr fun x =>
        measurable_pi_apply (⟨.dropped 0 j (pktSeq x), ⟨pktSeq x, rfl⟩⟩ :
          dropParts (R := 2) 0 j))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hdrop_ind : iIndepFun drop P := iIndepFun_dropped_comp hD 0 j hsch.pkt_inj
  have hfail : ∀ ω x, ((D ω).lost f 0 j (sendTime x) (pktSeq x)
        ∨ deadline < (D ω).observed f 0 j (sendTime x) (pktSeq x)) →
      W ω ∈ T x ∨ drop x ω = true := fun ω x h => by
    rw [mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline]
    rcases h with hlost | hdel
    · rcases (streaming_lost_iff_episodeLossM_or_drop (hD.shaped ω) 0 j (sendTime x)
        (pktSeq x)).mp hlost with hep | hd
      · exact Or.inl (Or.inl hep)
      · exact Or.inr hd
    · exact Or.inl (Or.inr hdel)
  have harq : ∀ ω ∈ missed, ∀ a < 1, W ω ∈ T (att a) ∨ drop (att a) ω = true := fun ω hω a ha => by
    by_contra hnot; push Not at hnot
    have hnd : ¬ ((D ω).lost f 0 j (sendTime (att a)) (pktSeq (att a))
        ∨ deadline < (D ω).observed f 0 j (sendTime (att a)) (pktSeq (att a))) := fun h =>
      (hfail ω (att a) h).elim hnot.1 hnot.2
    push Not at hnd
    exact hsch.rec_arq ω ⟨a, ha⟩ hnd.1 hnd.2 hω
  have hfec : ∀ ω ∈ missed, ∃ erased : Fin (4 + 2) → Bool, ¬ MdsFecRecoverable erased
      ∧ ∀ j', erased j' = true → W ω ∈ T (sym j') ∨ drop (sym j') ω = true := fun ω hω => by
    classical
    refine ⟨fun j' => decide ((D ω).lost f 0 j (sendTime (sym j')) (pktSeq (sym j'))
        ∨ deadline < (D ω).observed f 0 j (sendTime (sym j')) (pktSeq (sym j'))),
      fun hrec => hsch.rec_fec ω hrec hω, fun j' hj' => hfail ω (sym j') (of_decide_eq_true hj')⟩
  have hbase := fecArq_block_miss_le hW_ind hdrop_ind hp0
    (fun x => (measure_dropped_true hD 0 j (pktSeq x)).le)
    (fun x => measurableSet_jointFailSet f 0 j deadline (sendTime x) (pktSeq x))
    hsch.sym_inj hsch.att_inj hsch.own_eq hsch.new_att harq hfec
  simp only [Finset.sum_range_one, pow_one, pow_zero, Nat.sub_self, Nat.sub_zero,
    Set.inter_self, ENNReal.ofReal_one, one_mul, add_zero] at hbase
  have hT_bd : ∀ x Δ qD, 0 ≤ qD → sendTime x + Δ ≤ deadline →
      P {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} ≤ ENNReal.ofReal qD →
      P (W ⁻¹' T x) ≤ ENNReal.ofReal (pL + qD) := fun x Δ qD hqD hΔ hDbd => by
    have hsub : W ⁻¹' T x ⊆
        {ω | EpisodeLoss (streamingLossPaths (D ω) 0 j) (streamingMsgTimesM f (D ω) 0 j (sendTime x))}
        ∪ {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} := fun ω hω => by
      rw [Set.mem_preimage, mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline] at hω
      rcases hω with hep | hdel
      · exact Or.inl hep
      · exact Or.inr (by change Δ < (D ω).observed f 0 j (sendTime x) (pktSeq x) - sendTime x; linarith)
    rw [ENNReal.ofReal_add hpL0 hqD]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (eval_measure_one_episodeLoss_le hD spec (sendTime x)) hDbd))
  have hsym_sum : ∑ j' ∈ (Finset.univ : Finset (Fin (4 + 2))).erase ℓ, P (W ⁻¹' T (sym j'))
      ≤ ENNReal.ofReal (5 * (pL + pDsym)) := by
    refine (Finset.sum_le_sum fun j' _ => hT_bd (sym j') (Dnet - 4 / 125) pDsym hpDsym_nn
      (by linarith [hsch.sym_time j', hDnet]) (hDsym j')).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num),
      show ((4 + 2 - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
  have ha0_bd : P (W ⁻¹' T (att 0)) ≤ ENNReal.ofReal (pL + pD0) :=
    hT_bd (att 0) Dnet pD0 hpD0_nn (by have := hsch.att_time ⟨0, by decide⟩; simp at this; linarith)
      hD0
  have hchoose : (((4 + 2 - 1).choose 2 : ℕ) : ℝ) = 10 := by norm_cast
  have h10 : 0 ≤ 10 * p ^ 2 := mul_nonneg (by norm_num) (sq_nonneg p)
  have h5 : 0 ≤ 5 * (pL + pDsym) := mul_nonneg (by norm_num) (add_nonneg hpL0 hpDsym_nn)
  rw [hchoose] at hbase
  refine hbase.trans ((add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl hsym_sum)) ha0_bd).trans_eq ?_)
  rw [← ENNReal.ofReal_add h10 h5, ← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_add (mul_nonneg hp0 (add_nonneg h10 h5)) (add_nonneg hpL0 hpD0_nn)]
  congr 1; ring

/-- **Joint `(4 + 2, 4)` MDS-FEC + `K = 2` attempts delivery+delay miss bound** in `StreamingWorld`. -/
theorem streaming_fecArq_joint_miss_le_K2 {r : RegimeLayout} {s : Fin 2} {L δ : ℝ}
    {ι : Type*} {sendTime : ι → Time} {pktSeq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    {missed : Set Ω} (hD : Prior r.told (mkRegimeMember r) P D)
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (hsch : EvalLinkSchedule r s L 2 δ sendTime pktSeq sym ℓ att tCap D missed)
    {Dnet pDsym pD0 pD1 pL01 : ℝ} (hDnet : Dnet ≤ L - evalSpeakerOverhead r s)
    (hpDsym_nn : 0 ≤ pDsym) (hpD0_nn : 0 ≤ pD0) (hpD1_nn : 0 ≤ pD1) (hpL01_nn : 0 ≤ pL01)
    (hDsym : ∀ j' : Fin (4 + 2),
      P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
          (sendTime (sym j')) (pktSeq (sym j')) (Dnet - 4 / 125)} ≤ ENNReal.ofReal pDsym)
    (hD0 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        (sendTime (att 0)) (pktSeq (att 0)) Dnet} ≤ ENNReal.ofReal pD0)
    (hD1 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        (sendTime (att 1)) (pktSeq (att 1)) (Dnet - δ)} ≤ ENNReal.ofReal pD1)
    (hL01 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))}
      ≤ ENNReal.ofReal pL01) :
    let p := (r.link 0 (r.told.host s)).loss
    let pL := lossOnceBound spec.outage spec.medium spec.channel spec.burst
    let pLD := fun q => spec.outage.load * q
      + spec.burst.load * min q (spec.medium.load + spec.channel.load)
    P missed ≤ ENNReal.ofReal (10 * p ^ 4 + 5 * p ^ 2 * (pL + pDsym)
      + p * (2 * pL + pD0 + pD1) + (pL01 + pLD pD1 + pLD pD0 + pD0)) := by
  have _ := hD.prob
  let f := mkRegimeMember r
  let j := r.told.host s
  let p := (r.link 0 j).loss
  let pL := lossOnceBound spec.outage spec.medium spec.channel spec.burst
  let deadline := tCap + (L - evalSpeakerOverhead r s)
  let pLD : ℝ → ℝ := fun q => spec.outage.load * q
    + spec.burst.load * min q (spec.medium.load + spec.channel.load)
  have hp0 : 0 ≤ p := (r.link 0 j).loss_nonneg
  have hpL0 : 0 ≤ pL := lossOnceBound_nonneg spec.outage_valid spec.medium_valid
    spec.channel_valid spec.burst_valid
  have hpLD_nn : ∀ {q}, 0 ≤ q → 0 ≤ pLD q := fun {q} hq =>
    add_nonneg (mul_nonneg spec.outage_valid.load_nonneg hq)
      (mul_nonneg spec.burst_valid.load_nonneg
        (le_min hq (add_nonneg spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg)))
  let W : Ω → (q : allNonDropParts r.told 0 j) → q.1.Val :=
    fun ω q => (D ω).part (refOrientation (Fin 3)) q.1
  let drop : ι → Ω → Bool := fun x ω => (D ω).dropped 0 j (pktSeq x)
  let T : ι → Set ((q : allNonDropParts r.told 0 j) → q.1.Val) :=
    fun x => jointFailSet f 0 j deadline (sendTime x) (pktSeq x)
  have hW_ind : IndepFun W (fun ω x => drop x ω) P :=
    (indepFun_parts_of_disjoint hD (refOrientation (Fin 3))
      (disjoint_allNonDropParts_dropParts r.told 0 j) measurable_id
      (φ₂ := fun y x => y ⟨.dropped 0 j (pktSeq x), ⟨pktSeq x, rfl⟩⟩)
      (measurable_pi_iff.mpr fun x =>
        measurable_pi_apply (⟨.dropped 0 j (pktSeq x), ⟨pktSeq x, rfl⟩⟩ :
          dropParts (R := 2) 0 j))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hdrop_ind : iIndepFun drop P := iIndepFun_dropped_comp hD 0 j hsch.pkt_inj
  have hfail : ∀ ω x, ((D ω).lost f 0 j (sendTime x) (pktSeq x)
        ∨ deadline < (D ω).observed f 0 j (sendTime x) (pktSeq x)) →
      W ω ∈ T x ∨ drop x ω = true := fun ω x h => by
    rw [mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline]
    rcases h with hlost | hdel
    · rcases (streaming_lost_iff_episodeLossM_or_drop (hD.shaped ω) 0 j (sendTime x)
        (pktSeq x)).mp hlost with hep | hd
      · exact Or.inl (Or.inl hep)
      · exact Or.inr hd
    · exact Or.inl (Or.inr hdel)
  have harq : ∀ ω ∈ missed, ∀ a < 2, W ω ∈ T (att a) ∨ drop (att a) ω = true := fun ω hω a ha => by
    by_contra hnot; push Not at hnot
    have hnd : ¬ ((D ω).lost f 0 j (sendTime (att a)) (pktSeq (att a))
        ∨ deadline < (D ω).observed f 0 j (sendTime (att a)) (pktSeq (att a))) := fun h =>
      (hfail ω (att a) h).elim hnot.1 hnot.2
    push Not at hnd
    exact hsch.rec_arq ω ⟨a, ha⟩ hnd.1 hnd.2 hω
  have hfec : ∀ ω ∈ missed, ∃ erased : Fin (4 + 2) → Bool, ¬ MdsFecRecoverable erased
      ∧ ∀ j', erased j' = true → W ω ∈ T (sym j') ∨ drop (sym j') ω = true := fun ω hω => by
    classical
    refine ⟨fun j' => decide ((D ω).lost f 0 j (sendTime (sym j')) (pktSeq (sym j'))
        ∨ deadline < (D ω).observed f 0 j (sendTime (sym j')) (pktSeq (sym j'))),
      fun hrec => hsch.rec_fec ω hrec hω, fun j' hj' => hfail ω (sym j') (of_decide_eq_true hj')⟩
  have hbase := fecArq_block_miss_le hW_ind hdrop_ind hp0
    (fun x => (measure_dropped_true hD 0 j (pktSeq x)).le)
    (fun x => measurableSet_jointFailSet f 0 j deadline (sendTime x) (pktSeq x))
    hsch.sym_inj hsch.att_inj hsch.own_eq hsch.new_att harq hfec
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Nat.reduceSub,
    pow_one, pow_zero, Set.inter_self, ENNReal.ofReal_one, one_mul] at hbase
  have hDobs : ∀ x Δ qD, sendTime x + Δ ≤ deadline →
      P {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} ≤ ENNReal.ofReal qD →
      P ((fun ω (p : obsParts r.told 0 j) => (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
          {y | deadline < observedOfParts f 0 j (sendTime x) (pktSeq x) y})
        ≤ ENNReal.ofReal qD := fun x Δ qD hΔ hDbd => by
    refine (measure_mono fun ω hω => ?_).trans hDbd
    change deadline < observedOfParts f 0 j (sendTime x) (pktSeq x) _ at hω
    rw [observedOfParts_eq f 0 j (sendTime x) (pktSeq x) (hD.shaped ω)] at hω
    change Δ < (D ω).observed f 0 j (sendTime x) (pktSeq x) - sendTime x; linarith
  have hDobs_m : ∀ x, MeasurableSet {y : (p : obsParts r.told 0 j) → p.1.Val |
      deadline < observedOfParts f 0 j (sendTime x) (pktSeq x) y} := fun x =>
    measurableSet_lt measurable_const (measurable_observedOfParts f 0 j (sendTime x) (pktSeq x))
  have hT_bd : ∀ x Δ qD, 0 ≤ qD → sendTime x + Δ ≤ deadline →
      P {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} ≤ ENNReal.ofReal qD →
      P (W ⁻¹' T x) ≤ ENNReal.ofReal (pL + qD) := fun x Δ qD hqD hΔ hDbd => by
    have hsub : W ⁻¹' T x ⊆
        {ω | EpisodeLoss (streamingLossPaths (D ω) 0 j) (streamingMsgTimesM f (D ω) 0 j (sendTime x))}
        ∪ {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} := fun ω hω => by
      rw [Set.mem_preimage, mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline] at hω
      rcases hω with hep | hdel
      · exact Or.inl hep
      · exact Or.inr (by change Δ < (D ω).observed f 0 j (sendTime x) (pktSeq x) - sendTime x; linarith)
    rw [ENNReal.ofReal_add hpL0 hqD]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (eval_measure_one_episodeLoss_le hD spec (sendTime x)) hDbd))
  have hΔ0 : sendTime (att 0) + Dnet ≤ deadline := by
    have := hsch.att_time ⟨0, by decide⟩; norm_num at this; linarith
  have hΔ1 : sendTime (att 1) + (Dnet - δ) ≤ deadline := by
    have := hsch.att_time ⟨1, by decide⟩; norm_num at this; linarith
  have h01_bd : P (W ⁻¹' (T (att 0) ∩ T (att 1)))
      ≤ ENNReal.ofReal (pL01 + pLD pD1 + pLD pD0 + pD0) := by
    let obsProj : Ω → (p : obsParts r.told 0 j) → p.1.Val :=
      fun ω p => (D ω).part (refOrientation (Fin 3)) p.1
    let D0s := {y : (p : obsParts r.told 0 j) → p.1.Val |
      deadline < observedOfParts f 0 j (sendTime (att 0)) (pktSeq (att 0)) y}
    let D1s := {y : (p : obsParts r.told 0 j) → p.1.Val |
      deadline < observedOfParts f 0 j (sendTime (att 1)) (pktSeq (att 1)) y}
    have hcov : W ⁻¹' (T (att 0) ∩ T (att 1))
        ⊆ ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime (att 0)))
              ∧ EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime (att 1)))}
          ∪ ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime (att 0)))} ∩ obsProj ⁻¹' D1s))
          ∪ (({ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime (att 1)))} ∩ obsProj ⁻¹' D0s)
            ∪ obsProj ⁻¹' D0s) := by
      rintro ω ⟨h0, h1⟩
      rw [mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline] at h0 h1
      have hd0 : deadline < (D ω).observed f 0 j (sendTime (att 0)) (pktSeq (att 0)) →
          obsProj ω ∈ D0s := fun h => by
        change deadline < observedOfParts f 0 j _ _ _
        rwa [observedOfParts_eq f 0 j _ _ (hD.shaped ω)]
      have hd1 : deadline < (D ω).observed f 0 j (sendTime (att 1)) (pktSeq (att 1)) →
          obsProj ω ∈ D1s := fun h => by
        change deadline < observedOfParts f 0 j _ _ _
        rwa [observedOfParts_eq f 0 j _ _ (hD.shaped ω)]
      rcases h0 with hl0 | hdel0 <;> rcases h1 with hl1 | hdel1
      · exact Or.inl (Or.inl ⟨hl0, hl1⟩)
      · exact Or.inl (Or.inr ⟨hl0, hd1 hdel1⟩)
      · exact Or.inr (Or.inl ⟨hl1, hd0 hdel0⟩)
      · exact Or.inr (Or.inr (hd0 hdel0))
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hpL01_nn (hpLD_nn hpD1_nn))
        (hpLD_nn hpD0_nn)) hpD0_nn,
      ENNReal.ofReal_add (add_nonneg hpL01_nn (hpLD_nn hpD1_nn)) (hpLD_nn hpD0_nn),
      ENNReal.ofReal_add hpL01_nn (hpLD_nn hpD1_nn), add_assoc]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hL01
        (eval_measure_loss_inter_obs_le hD spec (sendTime (att 0)) (hDobs_m (att 1)) hpD1_nn
          (hDobs (att 1) (Dnet - δ) pD1 hΔ1 hD1))))
      ((measure_union_le _ _).trans (add_le_add
        (eval_measure_loss_inter_obs_le hD spec (sendTime (att 1)) (hDobs_m (att 0)) hpD0_nn
          (hDobs (att 0) Dnet pD0 hΔ0 hD0))
        (hDobs (att 0) Dnet pD0 hΔ0 hD0)))))
  have hsym_sum : ∑ j' ∈ (Finset.univ : Finset (Fin (4 + 2))).erase ℓ, P (W ⁻¹' T (sym j'))
      ≤ ENNReal.ofReal (5 * (pL + pDsym)) := by
    refine (Finset.sum_le_sum fun j' _ => hT_bd (sym j') (Dnet - 4 / 125) pDsym hpDsym_nn
      (by linarith [hsch.sym_time j', hDnet]) (hDsym j')).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num),
      show ((4 + 2 - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
  have hchoose : (((4 + 2 - 1).choose 2 : ℕ) : ℝ) = 10 := by norm_cast
  have h1 := hT_bd (att 0) Dnet pD0 hpD0_nn hΔ0 hD0
  have h2 := hT_bd (att 1) (Dnet - δ) pD1 hpD1_nn hΔ1 hD1
  have h10 : 0 ≤ 10 * p ^ 2 := mul_nonneg (by norm_num) (sq_nonneg p)
  have h5 : 0 ≤ 5 * (pL + pDsym) := mul_nonneg (by norm_num) (add_nonneg hpL0 hpDsym_nn)
  have h01n : 0 ≤ pL01 + pLD pD1 + pLD pD0 + pD0 :=
    add_nonneg (add_nonneg (add_nonneg hpL01_nn (hpLD_nn hpD1_nn)) (hpLD_nn hpD0_nn)) hpD0_nn
  have ht1n : 0 ≤ p * (pL + pD0) := mul_nonneg hp0 (add_nonneg hpL0 hpD0_nn)
  have ht2n : 0 ≤ p * (pL + pD1) := mul_nonneg hp0 (add_nonneg hpL0 hpD1_nn)
  rw [hchoose] at hbase
  refine hbase.trans ((add_le_add (mul_le_mul' le_rfl (add_le_add le_rfl hsym_sum))
    (add_le_add (add_le_add (mul_le_mul' le_rfl h1) h01_bd) (mul_le_mul' le_rfl h2))).trans_eq ?_)
  rw [← ENNReal.ofReal_add h10 h5, ← ENNReal.ofReal_mul (sq_nonneg p),
    ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_add ht1n h01n,
    ← ENNReal.ofReal_add (add_nonneg ht1n h01n) ht2n,
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg p) (add_nonneg h10 h5))
      (add_nonneg (add_nonneg ht1n h01n) ht2n)]
  congr 1; ring

/-- **Joint `(4 + 2, 4)` MDS-FEC + `K = 3` attempts delivery+delay miss bound** in `StreamingWorld`,
putting `EpisodeLoss ∪ observedDelayExceeds` inside `fecArq_block_miss_le_three` with exact
8-subset expansion! -/
theorem streaming_fecArq_joint_miss_le_K3 {r : RegimeLayout} {s : Fin 2} {L δ : ℝ}
    {ι : Type*} {sendTime : ι → Time} {pktSeq : ι → ℕ} {sym : Fin (4 + 2) → ι}
    {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time} {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    {missed : Set Ω} (hD : Prior r.told (mkRegimeMember r) P D)
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (hsch : EvalLinkSchedule r s L 3 δ sendTime pktSeq sym ℓ att tCap D missed)
    {Dnet pDsym pD0 pD1 pD2 pL01 pL02 pL12 pL012 pL01D2 pL02D1 pL12D0 : ℝ}
    (hDnet : Dnet ≤ L - evalSpeakerOverhead r s)
    (hpDsym_nn : 0 ≤ pDsym) (hpD0_nn : 0 ≤ pD0) (hpD1_nn : 0 ≤ pD1) (hpD2_nn : 0 ≤ pD2)
    (hpL01_nn : 0 ≤ pL01) (hpL02_nn : 0 ≤ pL02) (hpL12_nn : 0 ≤ pL12) (hpL012_nn : 0 ≤ pL012)
    (hpL01D2_nn : 0 ≤ pL01D2) (hpL02D1_nn : 0 ≤ pL02D1) (hpL12D0_nn : 0 ≤ pL12D0)
    (hDsym : ∀ j' : Fin (4 + 2),
      P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
          (sendTime (sym j')) (pktSeq (sym j')) (Dnet - 4 / 125)} ≤ ENNReal.ofReal pDsym)
    (hD0 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        (sendTime (att 0)) (pktSeq (att 0)) Dnet} ≤ ENNReal.ofReal pD0)
    (hD1 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        (sendTime (att 1)) (pktSeq (att 1)) (Dnet - δ)} ≤ ENNReal.ofReal pD1)
    (hD2 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
        (sendTime (att 2)) (pktSeq (att 2)) (Dnet - 2 * δ)} ≤ ENNReal.ofReal pD2)
    (hL01 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))}
      ≤ ENNReal.ofReal pL01)
    (hL02 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ≤ ENNReal.ofReal pL02)
    (hL12 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ≤ ENNReal.ofReal pL12)
    (hL012 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ≤ ENNReal.ofReal pL012)
    (hL01D2 : P ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
            (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
          ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
            (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))}
        ∩ (fun ω (p : obsParts r.told 0 (r.told.host s)) =>
            (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
          {y | tCap + (L - evalSpeakerOverhead r s)
              < observedOfParts (mkRegimeMember r) 0 (r.told.host s)
                  (sendTime (att 2)) (pktSeq (att 2)) y})
      ≤ ENNReal.ofReal pL01D2)
    (hL02D1 : P ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
            (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
          ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
            (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
        ∩ (fun ω (p : obsParts r.told 0 (r.told.host s)) =>
            (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
          {y | tCap + (L - evalSpeakerOverhead r s)
              < observedOfParts (mkRegimeMember r) 0 (r.told.host s)
                  (sendTime (att 1)) (pktSeq (att 1)) y})
      ≤ ENNReal.ofReal pL02D1)
    (hL12D0 : P ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
            (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))
          ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
            (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
        ∩ (fun ω (p : obsParts r.told 0 (r.told.host s)) =>
            (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
          {y | tCap + (L - evalSpeakerOverhead r s)
              < observedOfParts (mkRegimeMember r) 0 (r.told.host s)
                  (sendTime (att 0)) (pktSeq (att 0)) y})
      ≤ ENNReal.ofReal pL12D0) :
    P missed ≤ ENNReal.ofReal (fecArqK3MissBound ((r.link 0 (r.told.host s)).loss)
      (lossOnceBound spec.outage spec.medium spec.channel spec.burst)
      pDsym pD0 pD1 pD2 pL01 pL02 pL12 pL012 pL01D2 pL02D1 pL12D0
      spec.outage.load spec.burst.load (spec.medium.load + spec.channel.load)) := by
  have _ := hD.prob
  let f := mkRegimeMember r
  let j := r.told.host s
  let p := (r.link 0 j).loss
  let pL := lossOnceBound spec.outage spec.medium spec.channel spec.burst
  let deadline := tCap + (L - evalSpeakerOverhead r s)
  let pLD : ℝ → ℝ := fun q => spec.outage.load * q
    + spec.burst.load * min q (spec.medium.load + spec.channel.load)
  have hp0 : 0 ≤ p := (r.link 0 j).loss_nonneg
  have hpL0 : 0 ≤ pL := lossOnceBound_nonneg spec.outage_valid spec.medium_valid
    spec.channel_valid spec.burst_valid
  have hpLD_nn : ∀ {q}, 0 ≤ q → 0 ≤ pLD q := fun {q} hq =>
    add_nonneg (mul_nonneg spec.outage_valid.load_nonneg hq)
      (mul_nonneg spec.burst_valid.load_nonneg
        (le_min hq (add_nonneg spec.medium_valid.load_nonneg spec.channel_valid.load_nonneg)))
  let W : Ω → (q : allNonDropParts r.told 0 j) → q.1.Val :=
    fun ω q => (D ω).part (refOrientation (Fin 3)) q.1
  let obsProj : Ω → (q : obsParts r.told 0 j) → q.1.Val :=
    fun ω q => (D ω).part (refOrientation (Fin 3)) q.1
  let drop : ι → Ω → Bool := fun x ω => (D ω).dropped 0 j (pktSeq x)
  let T : ι → Set ((q : allNonDropParts r.told 0 j) → q.1.Val) :=
    fun x => jointFailSet f 0 j deadline (sendTime x) (pktSeq x)
  have hW_ind : IndepFun W (fun ω x => drop x ω) P :=
    (indepFun_parts_of_disjoint hD (refOrientation (Fin 3))
      (disjoint_allNonDropParts_dropParts r.told 0 j) measurable_id
      (φ₂ := fun y x => y ⟨.dropped 0 j (pktSeq x), ⟨pktSeq x, rfl⟩⟩)
      (measurable_pi_iff.mpr fun x =>
        measurable_pi_apply (⟨.dropped 0 j (pktSeq x), ⟨pktSeq x, rfl⟩⟩ :
          dropParts (R := 2) 0 j))).congr
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  have hdrop_ind : iIndepFun drop P := iIndepFun_dropped_comp hD 0 j hsch.pkt_inj
  have hfail : ∀ ω x, ((D ω).lost f 0 j (sendTime x) (pktSeq x)
        ∨ deadline < (D ω).observed f 0 j (sendTime x) (pktSeq x)) →
      W ω ∈ T x ∨ drop x ω = true := fun ω x h => by
    rw [mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline]
    rcases h with hlost | hdel
    · rcases (streaming_lost_iff_episodeLossM_or_drop (hD.shaped ω) 0 j (sendTime x)
        (pktSeq x)).mp hlost with hep | hd
      · exact Or.inl (Or.inl hep)
      · exact Or.inr hd
    · exact Or.inl (Or.inr hdel)
  have harq : ∀ ω ∈ missed, ∀ a < 3, W ω ∈ T (att a) ∨ drop (att a) ω = true := fun ω hω a ha => by
    by_contra hnot; push Not at hnot
    have hnd : ¬ ((D ω).lost f 0 j (sendTime (att a)) (pktSeq (att a))
        ∨ deadline < (D ω).observed f 0 j (sendTime (att a)) (pktSeq (att a))) := fun h =>
      (hfail ω (att a) h).elim hnot.1 hnot.2
    push Not at hnd
    exact hsch.rec_arq ω ⟨a, ha⟩ hnd.1 hnd.2 hω
  have hfec : ∀ ω ∈ missed, ∃ erased : Fin (4 + 2) → Bool, ¬ MdsFecRecoverable erased
      ∧ ∀ j', erased j' = true → W ω ∈ T (sym j') ∨ drop (sym j') ω = true := fun ω hω => by
    classical
    refine ⟨fun j' => decide ((D ω).lost f 0 j (sendTime (sym j')) (pktSeq (sym j'))
        ∨ deadline < (D ω).observed f 0 j (sendTime (sym j')) (pktSeq (sym j'))),
      fun hrec => hsch.rec_fec ω hrec hω, fun j' hj' => hfail ω (sym j') (of_decide_eq_true hj')⟩
  have hbase := fecArq_block_miss_le_three hW_ind hdrop_ind hp0
    (fun x => (measure_dropped_true hD 0 j (pktSeq x)).le)
    (fun x => measurableSet_jointFailSet f 0 j deadline (sendTime x) (pktSeq x))
    hsch.sym_inj hsch.att_inj hsch.own_eq hsch.new_att harq hfec
  let Dset : ι → Set ((q : obsParts r.told 0 j) → q.1.Val) := fun x =>
    {y | deadline < observedOfParts f 0 j (sendTime x) (pktSeq x) y}
  have hDset_m : ∀ x, MeasurableSet (Dset x) := fun x =>
    measurableSet_lt measurable_const (measurable_observedOfParts f 0 j (sendTime x) (pktSeq x))
  have hDobs : ∀ x Δ qD, sendTime x + Δ ≤ deadline →
      P {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} ≤ ENNReal.ofReal qD →
      P (obsProj ⁻¹' Dset x) ≤ ENNReal.ofReal qD := fun x Δ qD hΔ hDbd => by
    refine (measure_mono fun ω hω => ?_).trans hDbd
    change deadline < observedOfParts f 0 j (sendTime x) (pktSeq x) _ at hω
    rw [observedOfParts_eq f 0 j (sendTime x) (pktSeq x) (hD.shaped ω)] at hω
    change Δ < (D ω).observed f 0 j (sendTime x) (pktSeq x) - sendTime x; linarith
  have hΔ0 : sendTime (att 0) + Dnet ≤ deadline := by
    have := hsch.att_time ⟨0, by decide⟩; norm_num at this; linarith
  have hΔ1 : sendTime (att 1) + (Dnet - δ) ≤ deadline := by
    have := hsch.att_time ⟨1, by decide⟩; norm_num at this; linarith
  have hΔ2 : sendTime (att 2) + (Dnet - 2 * δ) ≤ deadline := by
    have := hsch.att_time ⟨2, by decide⟩; norm_num at this; linarith
  have hD0o := hDobs (att 0) Dnet pD0 hΔ0 hD0
  have hD1o := hDobs (att 1) (Dnet - δ) pD1 hΔ1 hD1
  have hD2o := hDobs (att 2) (Dnet - 2 * δ) pD2 hΔ2 hD2
  have hT_bd : ∀ x Δ qD, 0 ≤ qD → sendTime x + Δ ≤ deadline →
      P {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} ≤ ENNReal.ofReal qD →
      P (W ⁻¹' T x) ≤ ENNReal.ofReal (pL + qD) := fun x Δ qD hqD hΔ hDbd => by
    have hsub : W ⁻¹' T x ⊆
        {ω | EpisodeLoss (streamingLossPaths (D ω) 0 j) (streamingMsgTimesM f (D ω) 0 j (sendTime x))}
        ∪ {ω | observedDelayExceeds f (D ω) 0 j (sendTime x) (pktSeq x) Δ} := fun ω hω => by
      rw [Set.mem_preimage, mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline] at hω
      rcases hω with hep | hdel
      · exact Or.inl hep
      · exact Or.inr (by change Δ < (D ω).observed f 0 j (sendTime x) (pktSeq x) - sendTime x; linarith)
    rw [ENNReal.ofReal_add hpL0 hqD]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (eval_measure_one_episodeLoss_le hD spec (sendTime x)) hDbd))
  have hpair_bd : ∀ {xa xb : ι} {qLab qDa qDb : ℝ},
      0 ≤ qLab → 0 ≤ qDa → 0 ≤ qDb →
      P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
            (streamingMsgTimesM f (D ω) 0 j (sendTime xa))
          ∧ EpisodeLoss (streamingLossPaths (D ω) 0 j)
            (streamingMsgTimesM f (D ω) 0 j (sendTime xb))} ≤ ENNReal.ofReal qLab →
      P (obsProj ⁻¹' Dset xa) ≤ ENNReal.ofReal qDa →
      P (obsProj ⁻¹' Dset xb) ≤ ENNReal.ofReal qDb →
      P (W ⁻¹' (T xa ∩ T xb)) ≤ ENNReal.ofReal (qLab + pLD qDb + pLD qDa + qDa) :=
      fun {xa xb qLab qDa qDb} hqL hqA hqB hLab hDa hDb => by
    have hcov : W ⁻¹' (T xa ∩ T xb)
        ⊆ ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime xa))
              ∧ EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime xb))}
          ∪ ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime xa))} ∩ obsProj ⁻¹' Dset xb))
          ∪ (({ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
                (streamingMsgTimesM f (D ω) 0 j (sendTime xb))} ∩ obsProj ⁻¹' Dset xa)
            ∪ obsProj ⁻¹' Dset xa) := by
      rintro ω ⟨ha, hb⟩
      rw [mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline] at ha hb
      have hda : deadline < (D ω).observed f 0 j (sendTime xa) (pktSeq xa) →
          obsProj ω ∈ Dset xa := fun h => by
        change deadline < observedOfParts f 0 j _ _ _
        rwa [observedOfParts_eq f 0 j _ _ (hD.shaped ω)]
      have hdb : deadline < (D ω).observed f 0 j (sendTime xb) (pktSeq xb) →
          obsProj ω ∈ Dset xb := fun h => by
        change deadline < observedOfParts f 0 j _ _ _
        rwa [observedOfParts_eq f 0 j _ _ (hD.shaped ω)]
      rcases ha with hla | hdela <;> rcases hb with hlb | hdelb
      · exact Or.inl (Or.inl ⟨hla, hlb⟩)
      · exact Or.inl (Or.inr ⟨hla, hdb hdelb⟩)
      · exact Or.inr (Or.inl ⟨hlb, hda hdela⟩)
      · exact Or.inr (Or.inr (hda hdela))
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hqL (hpLD_nn hqB)) (hpLD_nn hqA)) hqA,
      ENNReal.ofReal_add (add_nonneg hqL (hpLD_nn hqB)) (hpLD_nn hqA),
      ENNReal.ofReal_add hqL (hpLD_nn hqB), add_assoc]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hLab
        (eval_measure_loss_inter_obs_le hD spec (sendTime xa) (hDset_m xb) hqB hDb)))
      ((measure_union_le _ _).trans (add_le_add
        (eval_measure_loss_inter_obs_le hD spec (sendTime xb) (hDset_m xa) hqA hDa) hDa))))
  have h111_bd : P (W ⁻¹' (T (att 0) ∩ T (att 1) ∩ T (att 2)))
      ≤ ENNReal.ofReal (pL012 + pL01D2 + pL02D1 + pL12D0 + pLD pD1 + 2 * pLD pD0 + pD0) := by
    let La : ℕ → Set Ω := fun a =>
      {ω | EpisodeLoss (streamingLossPaths (D ω) 0 j)
        (streamingMsgTimesM f (D ω) 0 j (sendTime (att a)))}
    have hcov : W ⁻¹' (T (att 0) ∩ T (att 1) ∩ T (att 2))
        ⊆ (((La 0 ∩ La 1 ∩ La 2) ∪ ((La 0 ∩ La 1) ∩ obsProj ⁻¹' Dset (att 2)))
            ∪ (((La 0 ∩ La 2) ∩ obsProj ⁻¹' Dset (att 1))
              ∪ ((La 1 ∩ La 2) ∩ obsProj ⁻¹' Dset (att 0))))
          ∪ (((La 0 ∩ obsProj ⁻¹' Dset (att 1)) ∪ (La 1 ∩ obsProj ⁻¹' Dset (att 0)))
            ∪ ((La 2 ∩ obsProj ⁻¹' Dset (att 0)) ∪ obsProj ⁻¹' Dset (att 0))) := by
      rintro ω ⟨⟨h0, h1⟩, h2⟩
      rw [mem_jointFailSet_iff (hD.shaped ω) (hD.split_swap ω) 0 j deadline] at h0 h1 h2
      have hdm : ∀ a, deadline < (D ω).observed f 0 j (sendTime (att a)) (pktSeq (att a)) →
          obsProj ω ∈ Dset (att a) := fun a h => by
        change deadline < observedOfParts f 0 j _ _ _
        rwa [observedOfParts_eq f 0 j _ _ (hD.shaped ω)]
      rcases h0 with hl0 | hd0 <;> rcases h1 with hl1 | hd1 <;> rcases h2 with hl2 | hd2
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hl0, hl1⟩, hl2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hl0, hl1⟩, hdm 2 hd2⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨⟨hl0, hl2⟩, hdm 1 hd1⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨hl0, hdm 1 hd1⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨⟨hl1, hl2⟩, hdm 0 hd0⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hl1, hdm 0 hd0⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hl2, hdm 0 hd0⟩))
      · exact Or.inr (Or.inr (Or.inr (hdm 0 hd0)))
    have hL012' : P (La 0 ∩ La 1 ∩ La 2) ≤ ENNReal.ofReal pL012 := by
      refine le_trans ?_ hL012; exact measure_mono fun _ ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩
    have h1 := add_nonneg hpL012_nn hpL01D2_nn
    have h2 := add_nonneg hpL02D1_nn hpL12D0_nn
    have h3 := add_nonneg (hpLD_nn hpD1_nn) (hpLD_nn hpD0_nn)
    have h4 := add_nonneg (hpLD_nn hpD0_nn) hpD0_nn
    rw [show pL012 + pL01D2 + pL02D1 + pL12D0 + pLD pD1 + 2 * pLD pD0 + pD0
        = ((pL012 + pL01D2) + (pL02D1 + pL12D0)) + ((pLD pD1 + pLD pD0) + (pLD pD0 + pD0)) by ring,
      ENNReal.ofReal_add (add_nonneg h1 h2) (add_nonneg h3 h4),
      ENNReal.ofReal_add h1 h2, ENNReal.ofReal_add hpL012_nn hpL01D2_nn,
      ENNReal.ofReal_add hpL02D1_nn hpL12D0_nn, ENNReal.ofReal_add h3 h4,
      ENNReal.ofReal_add (hpLD_nn hpD1_nn) (hpLD_nn hpD0_nn),
      ENNReal.ofReal_add (hpLD_nn hpD0_nn) hpD0_nn]
    exact (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hL012' hL01D2))
        ((measure_union_le _ _).trans (add_le_add hL02D1 hL12D0))))
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          (eval_measure_loss_inter_obs_le hD spec (sendTime (att 0)) (hDset_m (att 1)) hpD1_nn hD1o)
          (eval_measure_loss_inter_obs_le hD spec (sendTime (att 1)) (hDset_m (att 0)) hpD0_nn hD0o)))
        ((measure_union_le _ _).trans (add_le_add
          (eval_measure_loss_inter_obs_le hD spec (sendTime (att 2)) (hDset_m (att 0)) hpD0_nn hD0o)
          hD0o))))))
  have hsym_sum : ∑ j' ∈ (Finset.univ : Finset (Fin (4 + 2))).erase ℓ, P (W ⁻¹' T (sym j'))
      ≤ ENNReal.ofReal (5 * (pL + pDsym)) := by
    refine (Finset.sum_le_sum fun j' _ => hT_bd (sym j') (Dnet - 4 / 125) pDsym hpDsym_nn
      (by linarith [hsch.sym_time j', hDnet]) (hDsym j')).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num),
      show ((4 + 2 - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
  have hchoose : (((4 + 2 - 1).choose 2 : ℕ) : ℝ) = 10 := by norm_cast
  have h01 := hpair_bd hpL01_nn hpD0_nn hpD1_nn hL01 hD0o hD1o
  have h02 := hpair_bd hpL02_nn hpD0_nn hpD2_nn hL02 hD0o hD2o
  have h12 := hpair_bd hpL12_nn hpD1_nn hpD2_nn hL12 hD1o hD2o
  have ht0 := hT_bd (att 0) Dnet pD0 hpD0_nn hΔ0 hD0
  have ht1 := hT_bd (att 1) (Dnet - δ) pD1 hpD1_nn hΔ1 hD1
  have ht2 := hT_bd (att 2) (Dnet - 2 * δ) pD2 hpD2_nn hΔ2 hD2
  have h10 : 0 ≤ 10 * p ^ 2 := mul_nonneg (by norm_num) (sq_nonneg p)
  have h5 : 0 ≤ 5 * (pL + pDsym) := mul_nonneg (by norm_num) (add_nonneg hpL0 hpDsym_nn)
  have hS01 : 0 ≤ pL01 + pLD pD1 + pLD pD0 + pD0 :=
    add_nonneg (add_nonneg (add_nonneg hpL01_nn (hpLD_nn hpD1_nn)) (hpLD_nn hpD0_nn)) hpD0_nn
  have hS02 : 0 ≤ pL02 + pLD pD2 + pLD pD0 + pD0 :=
    add_nonneg (add_nonneg (add_nonneg hpL02_nn (hpLD_nn hpD2_nn)) (hpLD_nn hpD0_nn)) hpD0_nn
  have hS12 : 0 ≤ pL12 + pLD pD2 + pLD pD1 + pD1 :=
    add_nonneg (add_nonneg (add_nonneg hpL12_nn (hpLD_nn hpD2_nn)) (hpLD_nn hpD1_nn)) hpD1_nn
  have hS3 : 0 ≤ pL012 + pL01D2 + pL02D1 + pL12D0 + pLD pD1 + 2 * pLD pD0 + pD0 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hpL012_nn hpL01D2_nn)
      hpL02D1_nn) hpL12D0_nn) (hpLD_nn hpD1_nn)) (mul_nonneg zero_le_two (hpLD_nn hpD0_nn))) hpD0_nn
  have hA1 : 0 ≤ p ^ 3 * (10 * p ^ 2 + 5 * (pL + pDsym)) :=
    mul_nonneg (pow_nonneg hp0 3) (add_nonneg h10 h5)
  have hTsum : 0 ≤ pL + pD0 + (pL + pD1) + (pL + pD2) :=
    add_nonneg (add_nonneg (add_nonneg hpL0 hpD0_nn) (add_nonneg hpL0 hpD1_nn))
      (add_nonneg hpL0 hpD2_nn)
  have hA2 : 0 ≤ p ^ 2 * (pL + pD0 + (pL + pD1) + (pL + pD2)) := mul_nonneg (sq_nonneg p) hTsum
  have hA3 : 0 ≤ p * ((pL01 + pLD pD1 + pLD pD0 + pD0) + (pL02 + pLD pD2 + pLD pD0 + pD0)
      + (pL12 + pLD pD2 + pLD pD1 + pD1)) :=
    mul_nonneg hp0 (add_nonneg (add_nonneg hS01 hS02) hS12)
  rw [hchoose] at hbase
  refine hbase.trans ((add_le_add (add_le_add (add_le_add
    (mul_le_mul' le_rfl (add_le_add le_rfl hsym_sum))
    (mul_le_mul' le_rfl (add_le_add (add_le_add ht0 ht1) ht2)))
    (mul_le_mul' le_rfl (add_le_add (add_le_add h01 h02) h12))) h111_bd).trans_eq ?_)
  unfold fecArqK3MissBound; dsimp only
  rw [← ENNReal.ofReal_add h10 h5, ← ENNReal.ofReal_mul (pow_nonneg hp0 3),
    ← ENNReal.ofReal_add (add_nonneg hpL0 hpD0_nn) (add_nonneg hpL0 hpD1_nn),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hpL0 hpD0_nn) (add_nonneg hpL0 hpD1_nn))
      (add_nonneg hpL0 hpD2_nn),
    ← ENNReal.ofReal_mul (sq_nonneg p),
    ← ENNReal.ofReal_add hS01 hS02, ← ENNReal.ofReal_add (add_nonneg hS01 hS02) hS12,
    ← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_add hA1 hA2, ← ENNReal.ofReal_add (add_nonneg hA1 hA2) hA3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hA1 hA2) hA3) hS3]
  congr 1; ring

end StreamingJointFecArq



/-! ## Section 2A — 3-Segment Piecewise Grid, `coupledObj` Link & Rational Certificate Engine -/

section PiecewiseGridAndCerts

/-! ### 3-segment piecewise latency grid (`maxLat = 5`, `gridSteps = 120`) -/

/-- Three-segment piecewise latency grid on `[0, 5]` with `120` steps:
- `j ∈ [0, 40]`: `j / 200` (`5 ms` steps on `[0, 0.2]`; `j = 10` hits target `1 / 20`),
- `j ∈ [40, 80]`: `1 / 5 + (j - 40) / 40` (`25 ms` steps on `[0.2, 1.2]`),
- `j ∈ [80, 120]`: `6 / 5 + (19 / 200) * (j - 80)` (`95 ms` steps on `[1.2, 5.0]`). -/
def piecewiseGrid5 (j : Fin 121) : ℝ :=
  if j.val ≤ 40 then (j.val : ℝ) / 200
  else if j.val ≤ 80 then (1 : ℝ) / 5 + ((j.val - 40 : ℕ) : ℝ) / 40
  else (6 : ℝ) / 5 + (19 : ℝ) / 200 * ((j.val - 80 : ℕ) : ℝ)

theorem piecewiseGrid5_zero : piecewiseGrid5 0 = 0 := by
  unfold piecewiseGrid5; norm_num

theorem piecewiseGrid5_ten : piecewiseGrid5 ⟨10, by decide⟩ = 1 / 20 := by
  unfold piecewiseGrid5; norm_num

theorem piecewiseGrid5_forty : piecewiseGrid5 ⟨40, by decide⟩ = 1 / 5 := by
  unfold piecewiseGrid5; norm_num

theorem piecewiseGrid5_eighty : piecewiseGrid5 ⟨80, by decide⟩ = 6 / 5 := by
  unfold piecewiseGrid5; norm_num

theorem piecewiseGrid5_last : piecewiseGrid5 (Fin.last 120) = 5 := by
  unfold piecewiseGrid5; norm_num

theorem piecewiseGrid5_mono : Monotone piecewiseGrid5 := by
  intro a b hab
  have hle : a.val ≤ b.val := hab
  unfold piecewiseGrid5
  split_ifs with ha40 hb40 hb80 ha80 hb40' hb80'
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by norm_num)
  · have ha : (a.val : ℝ) ≤ 40 := by exact_mod_cast ha40
    have hb : (0 : ℝ) ≤ ((b.val - 40 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have ha : (a.val : ℝ) ≤ 40 := by exact_mod_cast ha40
    have hb : (0 : ℝ) ≤ ((b.val - 80 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · omega
  · have hsub : a.val - 40 ≤ b.val - 40 := Nat.sub_le_sub_right hle 40
    have hsub' : ((a.val - 40 : ℕ) : ℝ) ≤ ((b.val - 40 : ℕ) : ℝ) := by exact_mod_cast hsub
    linarith
  · have ha : ((a.val - 40 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast (show a.val - 40 ≤ 40 by omega)
    have hb : (0 : ℝ) ≤ ((b.val - 80 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · omega
  · omega
  · have hsub : a.val - 80 ≤ b.val - 80 := Nat.sub_le_sub_right hle 80
    have hsub' : ((a.val - 80 : ℕ) : ℝ) ≤ ((b.val - 80 : ℕ) : ℝ) := by exact_mod_cast hsub
    linarith

/-! ### `evalMissWeight` and `coupledObj` certificates -/

/-- Combined per-speaker miss-sample + block-discontinuity cost weight (`38,775,000` for both
`lowLatencyWeights` and `lipSyncWeights`). -/
def evalMissWeight (r : RegimeLayout) (c : Weights) : ℝ :=
  (c.missed : ℝ) * r.told.rate + (c.discontinuities : ℝ) * (r.told.rate / (r.told.blockSize : ℝ))

theorem evalMissWeight_lowLatency (r : RegimeLayout) :
    evalMissWeight r lowLatencyWeights = 38775000 := by
  unfold evalMissWeight lowLatencyWeights RegimeLayout.told mkRegimeTold; norm_num

theorem evalMissWeight_lipSync (r : RegimeLayout) :
    evalMissWeight r lipSyncWeights = 38775000 := by
  unfold evalMissWeight lipSyncWeights RegimeLayout.told mkRegimeTold; norm_num

theorem evalMissWeight_nonneg (r : RegimeLayout) (c : Weights) : 0 ≤ evalMissWeight r c := by
  unfold evalMissWeight
  exact add_nonneg (mul_nonneg c.missed.2 r.told.rate_pos.le)
    (mul_nonneg c.discontinuities.2 (div_nonneg r.told.rate_pos.le (by positivity)))

/-- Constant-level bound on `coupledObj 2 c (1 / 20) D (fun _ => L)`. -/
theorem evalCoupledObj_const_le (r : RegimeLayout) (c : Weights) {L p₀ p₁ q : ℝ}
    {D : Fin 2 → ℝ → ℝ} (h0 : D 0 L ≤ evalMissWeight r c * p₀)
    (h1 : D 1 L ≤ evalMissWeight r c * p₁)
    (hq : Optimal.V2.levelPenalty c (1 / 20) L + evalMissWeight r c * ((p₀ + p₁) / 2) ≤ q) :
    coupledObj 2 c (1 / 20) D (fun _ => L) ≤ q := by
  have hvar : Optimal.V2.varFin (fun _ : Fin 2 => L) = 0 := by
    unfold Optimal.V2.varFin Optimal.V2.meanFin; simp
  unfold coupledObj
  rw [hvar, mul_zero, zero_add, Fin.sum_univ_two]
  have h2 : ((2 : ℕ) : ℝ)⁻¹ * (Optimal.V2.levelPenalty c (1 / 20) L + D 0 L
        + (Optimal.V2.levelPenalty c (1 / 20) L + D 1 L))
      ≤ Optimal.V2.levelPenalty c (1 / 20) L + evalMissWeight r c * ((p₀ + p₁) / 2) := by
    push_cast; linarith
  exact h2.trans hq

/-- Any constant grid-level upper bound on `coupledObj` also bounds `coupledGridOpt`. -/
theorem evalCoupledObj_coupledGridOpt_le (c : Weights) (D : Fin 2 → ℝ → ℝ) (j : Fin 121) {q : ℝ}
    (h : coupledObj 2 c (1 / 20) D (fun _ => piecewiseGrid5 j) ≤ q) :
    coupledObj 2 c (1 / 20) D (coupledGridOpt c (1 / 20) piecewiseGrid5 D) ≤ q := by
  refine (coupledObj_coupledGridOpt_le_centre c (1 / 20) piecewiseGrid5 D j (fun _ => j)).trans ?_
  have heq : ((2 : ℕ) : ℝ)⁻¹ * ∑ s : Fin 2, gridCost c (1 / 20) piecewiseGrid5 D s j j
      = coupledObj 2 c (1 / 20) D (fun _ => piecewiseGrid5 j) := by
    have hvar : Optimal.V2.varFin (fun _ : Fin 2 => piecewiseGrid5 j) = 0 := by
      unfold Optimal.V2.varFin Optimal.V2.meanFin; simp
    unfold coupledObj gridCost
    rw [hvar, mul_zero, zero_add]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [heq]; exact h

/-- Direct bridge from per-speaker miss probability bounds `P m₀ ≤ ofReal p₀`, `P m₁ ≤ ofReal p₁`
to both constant-level and `coupledGridOpt` bounds on `coupledObj`. -/
theorem evalCoupledObj_of_miss_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : RegimeLayout) (c : Weights) (j : Fin 121) {m₀ m₁ : Set Ω}
    {p₀ p₁ q : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hm₀ : P m₀ ≤ ENNReal.ofReal p₀) (hm₁ : P m₁ ≤ ENNReal.ofReal p₁)
    {D : Fin 2 → ℝ → ℝ}
    (hD₀ : D 0 (piecewiseGrid5 j) ≤ evalMissWeight r c * (P m₀).toReal)
    (hD₁ : D 1 (piecewiseGrid5 j) ≤ evalMissWeight r c * (P m₁).toReal)
    (hq : Optimal.V2.levelPenalty c (1 / 20) (piecewiseGrid5 j)
      + evalMissWeight r c * ((p₀ + p₁) / 2) ≤ q) :
    coupledObj 2 c (1 / 20) D (fun _ => piecewiseGrid5 j) ≤ q
      ∧ coupledObj 2 c (1 / 20) D (coupledGridOpt c (1 / 20) piecewiseGrid5 D) ≤ q := by
  have hw := evalMissWeight_nonneg r c
  have hc := evalCoupledObj_const_le r c
    (hD₀.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hp₀ hm₀) hw))
    (hD₁.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hp₁ hm₁) hw)) hq
  exact ⟨hc, evalCoupledObj_coupledGridOpt_le c D j hc⟩

/-! ### Finite-grid (`M = 6`, `M = 4`) and Cramér/Abel rational certificate helpers -/

theorem ep_longer1_le {e : TwoPhaseEpisodes} (hv : e.Valid) (hw : e.weight = 1)
    {s u₁ ut b : ℝ} (hs : 0 ≤ s)
    (h1 : 1 ≤ u₁ * expSeries7 (e.rate₁ * s / 4))
    (ht : 1 ≤ ut * expSeries7 (e.tilt * s / 4))
    (hsum : e.rate * (1 / e.rate₁ * u₁ ^ 4)
      + e.load / (1 - e.ratio) * e.ratio * ut ^ 4 ≤ b) :
    e.longer expNegQuad s ≤ b := by
  unfold TwoPhaseEpisodes.longer
  rw [hw, sub_self, zero_div, zero_mul, add_zero]
  have hle1 := expNegQuad_le (mul_nonneg hv.rate₁_pos.le hs) h1
  have hlet := expNegQuad_le (mul_nonneg hv.tilt_pos.le hs) ht
  have h1r : 0 < 1 - e.ratio := sub_pos.mpr (by
    unfold TwoPhaseEpisodes.ratio; exact (div_lt_one hv.tilt_pos).mpr hv.stable)
  have hrm : 0 ≤ e.load / (1 - e.ratio) * e.ratio :=
    mul_nonneg (div_nonneg hv.load_nonneg h1r.le) hv.ratio_nonneg
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_one
      hv.rate₁_pos.le)) hv.rate_nonneg)
    (mul_le_mul_of_nonneg_left hlet hrm)).trans hsum

theorem ep_longer2_le {e : TwoPhaseEpisodes} (hv : e.Valid)
    {s u₁ u₂ ut b : ℝ} (hs : 0 ≤ s)
    (h1 : 1 ≤ u₁ * expSeries7 (e.rate₁ * s / 4))
    (h2 : 1 ≤ u₂ * expSeries7 (e.rate₂ * s / 4))
    (ht : 1 ≤ ut * expSeries7 (e.tilt * s / 4))
    (hsum : e.rate * (e.weight / e.rate₁ * u₁ ^ 4 + (1 - e.weight) / e.rate₂ * u₂ ^ 4)
      + e.load / (1 - e.ratio) * e.ratio * ut ^ 4 ≤ b) :
    e.longer expNegQuad s ≤ b := by
  unfold TwoPhaseEpisodes.longer
  have hle1 := expNegQuad_le (mul_nonneg hv.rate₁_pos.le hs) h1
  have hle2 := expNegQuad_le (mul_nonneg hv.rate₂_pos.le hs) h2
  have hlet := expNegQuad_le (mul_nonneg hv.tilt_pos.le hs) ht
  have h1r : 0 < 1 - e.ratio := sub_pos.mpr (by
    unfold TwoPhaseEpisodes.ratio; exact (div_lt_one hv.tilt_pos).mpr hv.stable)
  have hrm : 0 ≤ e.load / (1 - e.ratio) * e.ratio :=
    mul_nonneg (div_nonneg hv.load_nonneg h1r.le) hv.ratio_nonneg
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hle1 (div_nonneg hv.weight_nonneg hv.rate₁_pos.le))
      (mul_le_mul_of_nonneg_left hle2 (div_nonneg (sub_nonneg.2 hv.weight_le_one)
        hv.rate₂_pos.le))) hv.rate_nonneg)
    (mul_le_mul_of_nonneg_left hlet hrm)).trans hsum

theorem ep_minLonger_load {e : TwoPhaseEpisodes} {s b : ℝ} (hb : e.load ≤ b) :
    min e.load (e.longer expNegQuad s) ≤ b :=
  (min_le_left _ _).trans hb

theorem ep_minLonger_of_longer {e : TwoPhaseEpisodes} {s b : ℝ}
    (h : e.longer expNegQuad s ≤ b) : min e.load (e.longer expNegQuad s) ≤ b :=
  (min_le_right _ _).trans h

theorem ep_scaledLonger_of_pos {c : ℝ} {e : TwoPhaseEpisodes} {x b : ℝ}
    (hc : 0 < c) (h : min e.load (e.longer expNegQuad (x / c)) ≤ b) :
    scaledLonger c e expNegQuad x ≤ b := by
  unfold scaledLonger; simp only [hc, ↓reduceIte]; exact h

theorem ep_scaledLonger_zero_c {e : TwoPhaseEpisodes} {x : ℝ} :
    scaledLonger 0 e expNegQuad x = 0 := by
  unfold scaledLonger; simp

theorem ep_zeroRate_load {e : TwoPhaseEpisodes} (hr : e.rate = 0) : e.load = 0 := by
  unfold TwoPhaseEpisodes.load; rw [hr, zero_mul]

theorem ep_zeroRate_longer {e : TwoPhaseEpisodes} (hr : e.rate = 0) (s : ℝ) :
    e.longer expNegQuad s = 0 := by
  unfold TwoPhaseEpisodes.longer; rw [hr, ep_zeroRate_load hr]; ring

theorem ep_zeroRate_busy {e : TwoPhaseEpisodes} (hr : e.rate = 0) (s : ℝ) :
    epBusyCramer e expNegQuad s = 0 := by
  unfold epBusyCramer; rw [ep_zeroRate_load hr, ep_zeroRate_longer hr]; simp

theorem ep_zeroRate_twice {e : TwoPhaseEpisodes} (hr : e.rate = 0) (s : ℝ) :
    epTwiceCramer e expNegQuad s = 0 := by
  unfold epTwiceCramer; rw [ep_zeroRate_load hr, ep_zeroRate_busy hr]; simp

theorem ep_zeroRate_three {e : TwoPhaseEpisodes} (hr : e.rate = 0) (s₁ s₂ s₁₂ : ℝ) :
    epThreeCramer e expNegQuad s₁ s₂ s₁₂ = 0 := by
  unfold epThreeCramer
  rw [ep_zeroRate_load hr, ep_zeroRate_twice hr, ep_zeroRate_busy hr, ep_zeroRate_busy hr,
    ep_zeroRate_busy hr]
  simp

theorem ep_busy_le {e : TwoPhaseEpisodes} (hv : e.Valid) {s bL uR ud b : ℝ}
    (hs : 0 ≤ s) (hL : e.longer expNegQuad s ≤ bL)
    (hR : 1 ≤ uR * expSeries7 (e.rate * s / 4))
    (hd : 1 ≤ ud * expSeries7 ((e.tilt - e.rate * (e.mgf - 1)) * s / 4))
    (hsum : bL * uR ^ 4
      + e.load / (1 - e.ratio) * ud ^ 4 * min 1 (e.rate * e.mgf * s) ≤ b) :
    epBusyCramer e expNegQuad s ≤ b := by
  unfold epBusyCramer
  refine (min_le_right _ _).trans ?_
  have h1 := expNegQuad_le (mul_nonneg hv.rate_nonneg hs) hR
  have hdec : 0 ≤ (e.tilt - e.rate * (e.mgf - 1)) * s := mul_nonneg (sub_nonneg.mpr hv.stable.le) hs
  have h2 := expNegQuad_le hdec hd
  have hL0 := hv.longer_nonneg (fun _ hx => exp_neg_le_expNegQuad hx) hs
  have hR0 : 0 ≤ expNegQuad (e.rate * s) :=
    (Real.exp_pos _).le.trans (exp_neg_le_expNegQuad (mul_nonneg hv.rate_nonneg hs))
  have h1r : 0 < 1 - e.ratio := sub_pos.mpr (by
    unfold TwoPhaseEpisodes.ratio; exact (div_lt_one hv.tilt_pos).mpr hv.stable)
  have hc0 : 0 ≤ e.load / (1 - e.ratio) := div_nonneg hv.load_nonneg h1r.le
  have hM0 : 0 ≤ e.mgf := zero_le_one.trans hv.subExp.one_le_M
  have hm0 : 0 ≤ min 1 (e.rate * e.mgf * s) :=
    le_min zero_le_one (mul_nonneg (mul_nonneg hv.rate_nonneg hM0) hs)
  refine (add_le_add ?_ ?_).trans hsum
  · exact mul_le_mul hL h1 hR0 (hL0.trans hL)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc0) hm0

theorem ep_twice_le {e : TwoPhaseEpisodes} {s bB b : ℝ}
    (hB : epBusyCramer e expNegQuad s ≤ bB) (hsum : min e.load (bB + e.load ^ 2) ≤ b) :
    epTwiceCramer e expNegQuad s ≤ b :=
  (min_le_min_left e.load (add_le_add hB le_rfl)).trans hsum

theorem ep_three_le {e : TwoPhaseEpisodes} (hv : e.Valid) {s₁ s₂ s₁₂ b12 bB12 bB1 bB2 b : ℝ}
    (h12 : epTwiceCramer e expNegQuad s₁₂ ≤ b12)
    (hB12 : epBusyCramer e expNegQuad s₁₂ ≤ bB12)
    (hB1 : epBusyCramer e expNegQuad s₁ ≤ bB1)
    (hB2 : epBusyCramer e expNegQuad s₂ ≤ bB2)
    (hsum : min b12 (bB12 + bB1 * e.load + e.load * bB2 + e.load ^ 3) ≤ b) :
    epThreeCramer e expNegQuad s₁ s₂ s₁₂ ≤ b := by
  unfold epThreeCramer
  refine (min_le_min h12 ?_).trans hsum
  exact add_le_add (add_le_add (add_le_add hB12
    (mul_le_mul_of_nonneg_right hB1 hv.load_nonneg))
    (mul_le_mul_of_nonneg_left hB2 hv.load_nonneg)) le_rfl

theorem storm_twice_le {m c : TwoPhaseEpisodes} {s bm bc b : ℝ}
    (hm : epTwiceCramer m expNegQuad s ≤ bm) (hc : epTwiceCramer c expNegQuad s ≤ bc)
    (hsum : min (m.load + c.load) (bm + bc + 2 * (m.load * c.load)) ≤ b) :
    stormTwiceCramer expNegQuad m c s ≤ b :=
  (min_le_min_left _ (add_le_add (add_le_add hm hc) le_rfl)).trans hsum

theorem storm_three_le {m c : TwoPhaseEpisodes} (hmv : m.Valid) (hcv : c.Valid)
    {s₁ s₂ s₁₂ bst12 bm3 bc3 bm1 bm12 bm2 bc1 bc12 bc2 b : ℝ}
    (hst12 : stormTwiceCramer expNegQuad m c s₁₂ ≤ bst12)
    (hm3 : epThreeCramer m expNegQuad s₁ s₂ s₁₂ ≤ bm3)
    (hc3 : epThreeCramer c expNegQuad s₁ s₂ s₁₂ ≤ bc3)
    (hm1 : epTwiceCramer m expNegQuad s₁ ≤ bm1)
    (hm12 : epTwiceCramer m expNegQuad s₁₂ ≤ bm12)
    (hm2 : epTwiceCramer m expNegQuad s₂ ≤ bm2)
    (hc1 : epTwiceCramer c expNegQuad s₁ ≤ bc1)
    (hc12 : epTwiceCramer c expNegQuad s₁₂ ≤ bc12)
    (hc2 : epTwiceCramer c expNegQuad s₂ ≤ bc2)
    (hsum : min bst12 (bm3 + bc3 + (bm1 + bm12 + bm2) * c.load
      + m.load * (bc2 + bc12 + bc1)) ≤ b) :
    stormThreeCramer expNegQuad m c s₁ s₂ s₁₂ ≤ b := by
  unfold stormThreeCramer
  refine (min_le_min hst12 ?_).trans hsum
  exact add_le_add (add_le_add (add_le_add hm3 hc3)
    (mul_le_mul_of_nonneg_right (add_le_add (add_le_add hm1 hm12) hm2) hcv.load_nonneg))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc2 hc12) hc1) hmv.load_nonneg)

theorem loss_twice_le {o m c l : TwoPhaseEpisodes} (hmv : m.Valid) (hcv : c.Valid)
    (hlv : l.Valid) {s bo bs bl b : ℝ} (hs : 0 ≤ s)
    (ho : epTwiceCramer o expNegQuad s ≤ bo)
    (hst : stormTwiceCramer expNegQuad m c s ≤ bs)
    (hl : epTwiceCramer l expNegQuad s ≤ bl)
    (hsum : min (lossOnceBound o m c l)
      (bo + bs * bl + 2 * (o.load * ((m.load + c.load) * l.load))) ≤ b) :
    lossTwiceCramer expNegQuad o m c l s ≤ b := by
  unfold lossTwiceCramer
  have hs0 := stormTwiceCramer_nonneg (fun _ hx => exp_neg_le_expNegQuad hx) hmv hcv hs
  have hl0 := epTwiceCramer_nonneg hlv (fun _ hx => exp_neg_le_expNegQuad hx) hs
  refine (min_le_min_left _ (add_le_add (add_le_add ho
    (mul_le_mul hst hl hl0 (hs0.trans hst))) le_rfl)).trans hsum

theorem loss_three_le {o m c l : TwoPhaseEpisodes} (hov : o.Valid) (hmv : m.Valid)
    (hcv : c.Valid) (hlv : l.Valid)
    {s₁ s₂ s₁₂ bl12 bo3 bs3 bl3 bo1 bo12 bo2 bs1 bs12 bs2 bl1 bl12' bl2 b : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs12 : 0 ≤ s₁₂)
    (hl12 : lossTwiceCramer expNegQuad o m c l s₁₂ ≤ bl12)
    (ho3 : epThreeCramer o expNegQuad s₁ s₂ s₁₂ ≤ bo3)
    (hs3 : stormThreeCramer expNegQuad m c s₁ s₂ s₁₂ ≤ bs3)
    (hl3 : epThreeCramer l expNegQuad s₁ s₂ s₁₂ ≤ bl3)
    (ho1 : epTwiceCramer o expNegQuad s₁ ≤ bo1)
    (ho12 : epTwiceCramer o expNegQuad s₁₂ ≤ bo12)
    (ho2 : epTwiceCramer o expNegQuad s₂ ≤ bo2)
    (hst1 : stormTwiceCramer expNegQuad m c s₁ ≤ bs1)
    (hst12 : stormTwiceCramer expNegQuad m c s₁₂ ≤ bs12)
    (hst2 : stormTwiceCramer expNegQuad m c s₂ ≤ bs2)
    (hbl1 : epTwiceCramer l expNegQuad s₁ ≤ bl1)
    (hbl12 : epTwiceCramer l expNegQuad s₁₂ ≤ bl12')
    (hbl2 : epTwiceCramer l expNegQuad s₂ ≤ bl2)
    (hsum : min bl12 (bo3 + bs3 * bl3 + (bo1 + bo12 + bo2) * ((m.load + c.load) * l.load)
      + o.load * (bs2 * bl2 + bs12 * bl12' + bs1 * bl1)) ≤ b) :
    lossThreeCramer expNegQuad o m c l s₁ s₂ s₁₂ ≤ b := by
  unfold lossThreeCramer; dsimp only
  have hmcl : 0 ≤ (m.load + c.load) * l.load :=
    mul_nonneg (add_nonneg hmv.load_nonneg hcv.load_nonneg) hlv.load_nonneg
  have hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ expNegQuad x := fun _ hx => exp_neg_le_expNegQuad hx
  have hs3_0 := stormThreeCramer_nonneg hE hmv hcv hs₁ hs₂ hs12
  have hl3_0 := epThreeCramer_nonneg hlv hE hs₁ hs₂ hs12
  have hs1_0 := stormTwiceCramer_nonneg hE hmv hcv hs₁
  have hs2_0 := stormTwiceCramer_nonneg hE hmv hcv hs₂
  have hs12_0 := stormTwiceCramer_nonneg hE hmv hcv hs12
  have hl1_0 := epTwiceCramer_nonneg hlv hE hs₁
  have hl2_0 := epTwiceCramer_nonneg hlv hE hs₂
  have hl12_0 := epTwiceCramer_nonneg hlv hE hs12
  refine (min_le_min hl12 ?_).trans hsum
  exact add_le_add (add_le_add (add_le_add ho3 (mul_le_mul hs3 hl3 hl3_0 (hs3_0.trans hs3)))
    (mul_le_mul_of_nonneg_right (add_le_add (add_le_add ho1 ho12) ho2) hmcl))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul hst2 hbl2 hl2_0 (hs2_0.trans hst2))
      (mul_le_mul hst12 hbl12 hl12_0 (hs12_0.trans hst12)))
      (mul_le_mul hst1 hbl1 hl1_0 (hs1_0.trans hst1))) hov.load_nonneg)

theorem loss_once_zeroBurst {o m c l : TwoPhaseEpisodes} (ho1 : o.load ≤ 1)
    (hl : l.rate = 0) : lossOnceBound o m c l = o.load := by
  unfold lossOnceBound; rw [ep_zeroRate_load hl, mul_zero, add_zero, min_eq_right ho1]

theorem loss_twice_zeroBurst {o m c l : TwoPhaseEpisodes} (ho1 : o.load ≤ 1)
    (hl : l.rate = 0) (s : ℝ) :
    lossTwiceCramer expNegQuad o m c l s = epTwiceCramer o expNegQuad s := by
  unfold lossTwiceCramer
  rw [loss_once_zeroBurst ho1 hl, ep_zeroRate_load hl, ep_zeroRate_twice hl]
  simp [epTwiceCramer]

theorem loss_three_zeroBurst {o m c l : TwoPhaseEpisodes} (ho1 : o.load ≤ 1)
    (hl : l.rate = 0) (s₁ s₂ s₁₂ : ℝ) :
    lossThreeCramer expNegQuad o m c l s₁ s₂ s₁₂ = epThreeCramer o expNegQuad s₁ s₂ s₁₂ := by
  unfold lossThreeCramer; dsimp only
  rw [loss_twice_zeroBurst ho1 hl, ep_zeroRate_load hl, ep_zeroRate_twice hl, ep_zeroRate_twice hl,
    ep_zeroRate_twice hl, ep_zeroRate_three hl]
  simp [epThreeCramer]

theorem jitterMgfRegime_le_of_u {r_tx r_own r_pkt r_rx c θ B u b : ℝ}
    (htx : θ < r_tx) (hown : c * θ < r_own) (hpkt : θ < r_pkt) (hrx : θ < r_rx)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (h1 : 1 ≤ u * expSeries7 (θ * B / 4))
    (h2 : (r_tx / (r_tx - θ)) * (r_own / (r_own - c * θ))
      * (r_pkt / (r_pkt - θ)) * (r_rx / (r_rx - θ)) * u ^ 4 ≤ b) :
    jitterMgfRegime r_tx r_own r_pkt r_rx c θ expNegQuad B ≤ b := by
  unfold jitterMgfRegime
  have htx0 : 0 ≤ r_tx := by linarith
  have hown0 : 0 ≤ r_own := by linarith [mul_nonneg hc hθ]
  have hpkt0 : 0 ≤ r_pkt := by linarith
  have hrx0 : 0 ≤ r_rx := by linarith
  have hpos : 0 ≤ (r_tx / (r_tx - θ)) * (r_own / (r_own - c * θ))
      * (r_pkt / (r_pkt - θ)) * (r_rx / (r_rx - θ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg htx0 (by linarith))
      (div_nonneg hown0 (by linarith))) (div_nonneg hpkt0 (by linarith)))
      (div_nonneg hrx0 (by linarith))
  exact (mul_le_mul_of_nonneg_left (expNegQuad_le (mul_nonneg hθ hB) h1) hpos).trans h2

/-- Monotonicity of `jitterMgfRegime` in the receiver jitter rate `r_rx` (so Wi-Fi certificates
with `rxRate = 1000` apply verbatim to `hybridWiredWifi` with `rxRate = 5000`). -/
theorem jitterMgfRegime_mono_rx {r_tx r_own r_pkt r_rx r_rx' c θ B : ℝ}
    (htx : 0 < r_tx) (hown : 0 < r_own) (hpkt : 0 < r_pkt)
    (hθ : 0 ≤ θ) (htx_lt : θ < r_tx) (hown_lt : c * θ < r_own) (hpkt_lt : θ < r_pkt)
    (hrx_lt : θ < r_rx) (hrx_le : r_rx ≤ r_rx') (hB : 0 ≤ B) :
    jitterMgfRegime r_tx r_own r_pkt r_rx' c θ expNegQuad B
      ≤ jitterMgfRegime r_tx r_own r_pkt r_rx c θ expNegQuad B := by
  unfold jitterMgfRegime
  have h1 : 0 ≤ (r_tx / (r_tx - θ)) * (r_own / (r_own - c * θ)) * (r_pkt / (r_pkt - θ)) :=
    mul_nonneg (mul_nonneg (div_nonneg htx.le (by linarith)) (div_nonneg hown.le (by linarith)))
      (div_nonneg hpkt.le (by linarith))
  have hE0 : 0 ≤ expNegQuad (θ * B) :=
    (Real.exp_pos _).le.trans (exp_neg_le_expNegQuad (mul_nonneg hθ hB))
  have hfrac : r_rx' / (r_rx' - θ) ≤ r_rx / (r_rx - θ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac h1) hE0

theorem forall_fin7 {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ k : Fin 7, P k := fun k => by fin_cases k <;> assumption

theorem forall_fin5 {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ k : Fin 5, P k := fun k => by
  fin_cases k <;> assumption

theorem antitone_fin7 {v : Fin 7 → ℝ}
    (h01 : v 1 ≤ v 0) (h12 : v 2 ≤ v 1) (h23 : v 3 ≤ v 2)
    (h34 : v 4 ≤ v 3) (h45 : v 5 ≤ v 4) (h56 : v 6 ≤ v 5) : Antitone v := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> linarith

theorem monotone_fin5 {f : Fin 5 → ℝ}
    (h01 : f 0 ≤ f 1) (h12 : f 1 ≤ f 2) (h23 : f 2 ≤ f 3) (h34 : f 3 ≤ f 4) : Monotone f := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> linarith

theorem abelConvAt_zero_right_le {M : ℕ} (u : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    abelConvAt u (fun _ => 0) k ≤ u k := by
  unfold abelConvAt
  split_ifs with hk
  · have h0 : k = 0 := Fin.ext hk; rw [h0]; simp
  · simp

theorem abelConvAt_le_fin7 {u v w : Fin 7 → ℝ}
    (h0 : min 1 (v 0 + u 0 * (1 - v 0)) ≤ w 0)
    (h1 : min 1 (v 1 + u 0 * (v 0 - v 1) + u 1 * (1 - v 0)) ≤ w 1)
    (h2 : min 1 (v 2 + (u 0 * (v 1 - v 2) + u 1 * (v 0 - v 1)) + u 2 * (1 - v 0)) ≤ w 2)
    (h3 : min 1 (v 3 + (u 0 * (v 2 - v 3) + u 1 * (v 1 - v 2) + u 2 * (v 0 - v 1))
      + u 3 * (1 - v 0)) ≤ w 3)
    (h4 : min 1 (v 4 + (u 0 * (v 3 - v 4) + u 1 * (v 2 - v 3) + u 2 * (v 1 - v 2)
      + u 3 * (v 0 - v 1)) + u 4 * (1 - v 0)) ≤ w 4)
    (h5 : min 1 (v 5 + (u 0 * (v 4 - v 5) + u 1 * (v 3 - v 4) + u 2 * (v 2 - v 3)
      + u 3 * (v 1 - v 2) + u 4 * (v 0 - v 1)) + u 5 * (1 - v 0)) ≤ w 5)
    (h6 : min 1 (v 6 + (u 0 * (v 5 - v 6) + u 1 * (v 4 - v 5) + u 2 * (v 3 - v 4)
      + u 3 * (v 2 - v 3) + u 4 * (v 1 - v 2) + u 5 * (v 0 - v 1)) + u 6 * (1 - v 0)) ≤ w 6) :
    ∀ k : Fin 7, abelConvAt u v k ≤ w k := fun k => by
  fin_cases k
  · simpa [abelConvAt] using h0
  · simpa [abelConvAt, Fin.sum_univ_one] using h1
  · simpa [abelConvAt, Fin.sum_univ_two] using h2
  · simpa [abelConvAt, Fin.sum_univ_three] using h3
  · simpa [abelConvAt, Fin.sum_univ_four] using h4
  · simpa [abelConvAt, Fin.sum_univ_five] using h5
  · simpa [abelConvAt, Fin.sum_univ_six] using h6

theorem abelConvAt_last_fin7 {u v : Fin 7 → ℝ} {q : ℝ}
    (h6 : min 1 (v 6 + (u 0 * (v 5 - v 6) + u 1 * (v 4 - v 5) + u 2 * (v 3 - v 4)
      + u 3 * (v 2 - v 3) + u 4 * (v 1 - v 2) + u 5 * (v 0 - v 1)) + u 6 * (1 - v 0)) ≤ q) :
    abelConvAt u v (Fin.last 6) ≤ q := by
  simpa [abelConvAt, Fin.sum_univ_six] using h6

theorem abelConvAt_le_fin5 {u v w : Fin 5 → ℝ}
    (h0 : min 1 (v 0 + u 0 * (1 - v 0)) ≤ w 0)
    (h1 : min 1 (v 1 + u 0 * (v 0 - v 1) + u 1 * (1 - v 0)) ≤ w 1)
    (h2 : min 1 (v 2 + (u 0 * (v 1 - v 2) + u 1 * (v 0 - v 1)) + u 2 * (1 - v 0)) ≤ w 2)
    (h3 : min 1 (v 3 + (u 0 * (v 2 - v 3) + u 1 * (v 1 - v 2) + u 2 * (v 0 - v 1))
      + u 3 * (1 - v 0)) ≤ w 3)
    (h4 : min 1 (v 4 + (u 0 * (v 3 - v 4) + u 1 * (v 2 - v 3) + u 2 * (v 1 - v 2)
      + u 3 * (v 0 - v 1)) + u 4 * (1 - v 0)) ≤ w 4) :
    ∀ k : Fin 5, abelConvAt u v k ≤ w k := fun k => by
  fin_cases k
  · simpa [abelConvAt] using h0
  · simpa [abelConvAt, Fin.sum_univ_one] using h1
  · simpa [abelConvAt, Fin.sum_univ_two] using h2
  · simpa [abelConvAt, Fin.sum_univ_three] using h3
  · simpa [abelConvAt, Fin.sum_univ_four] using h4

theorem abelRelBound_fin5_le {pE fTop q : ℝ} {r f : Fin 5 → ℝ}
    (h : pE * f 0
      + (min pE (r 0) * (f 1 - f 0) + min pE (r 1) * (f 2 - f 1)
        + min pE (r 2) * (f 3 - f 2) + min pE (r 3) * (f 4 - f 3))
      + min pE (r 4) * (fTop - f 4) ≤ q) :
    abelRelBound pE r f fTop ≤ q := by
  simpa [abelRelBound, Fin.sum_univ_four] using h

/-! ### Specialized `M = 6` delay-bound and `M = 4` `K = 3` miss-bound wrappers -/

section DelayWrappers

variable {Ω H : Type} [MeasurableSpace Ω] {R : ℕ}

/-- Zero-storm (`sc = 0, cc = 0, sf = 0, cf = 0`) `M = 6` Abel delay bound (for wired links). -/
theorem obsDelay6_zeroStorm_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hne : i ≠ j)
    (ep : DelayEpisodeSpecs m f i j) (jr : JitterExpRates m f i j)
    (hsc : f.stormCoupling i j = 0) (hcc : f.channelCoupling i j = 0)
    (hsf : f.stormJitterFactor i j = 0) (hcf : f.channelJitterFactor i j = 0)
    {h B_jit Δ q_ep q_jit q_tot θ₀₀ : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B_jit) (hsum : 6 * h + B_jit + f.roundTrip i j ≤ Δ)
    {u₁ v₂ u₂ v₅ : Fin 7 → ℝ}
    (hu₁0 : ∀ k, 0 ≤ u₁ k) (hv₂0 : ∀ k, 0 ≤ v₂ k) (hv₂1 : ∀ k, v₂ k ≤ 1) (hv₂A : Antitone v₂)
    (hu₂0 : ∀ k, 0 ≤ u₂ k) (hv₅0 : ∀ k, 0 ≤ v₅ k) (hv₅1 : ∀ k, v₅ k ≤ 1) (hv₅A : Antitone v₅)
    (hqep0 : 0 ≤ q_ep) (hqjit0 : 0 ≤ q_jit)
    (hu₁ : ∀ k : Fin 7, min ep.hostTx.load (ep.hostTx.longer expNegQuad ((k.val : ℝ) * h)) ≤ u₁ k)
    (hv₂ : ∀ k : Fin 7, scaledLonger 1 ep.linkPause expNegQuad ((k.val : ℝ) * h) ≤ v₂ k)
    (hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k)
    (hv₅ : ∀ k : Fin 7, scaledLonger 1 ep.hostRx expNegQuad ((k.val : ℝ) * h) ≤ v₅ k)
    (hstep5 : abelConvAt u₂ v₅ (Fin.last 6) ≤ q_ep)
    (h00 : 0 < θ₀₀ ∧ θ₀₀ < jr.txRate ∧ θ₀₀ < jr.ownRate ∧ θ₀₀ < jr.pktRate ∧ θ₀₀ < jr.rxRate)
    (hjit : jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate 1 θ₀₀ expNegQuad B_jit
      ≤ q_jit)
    (htot : q_ep + q_jit ≤ q_tot) (s : Time) (q : ℕ) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ} ≤ ENNReal.ofReal q_tot := by
  refine (streaming_observed_delay_abel_le hD hne ep jr (fun _ hx => exp_neg_le_expNegQuad hx)
    (M := 6) hh hB (by simpa using hsum) s q (u₁ := u₁) (v₂ := v₂) (u₂ := u₂)
    (v₃ := fun _ => 0) (u₃ := u₂) (v₄ := fun _ => 0) (u₄ := u₂) (v₅ := v₅)
    hu₁0 hv₂0 hv₂1 hv₂A hu₂0 (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    hu₂0 (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ _ => le_rfl) hu₂0 hv₅0 hv₅1 hv₅A
    hqep0 hqjit0 hu₁ hv₂ hstep2
    (fun k => by rw [hsc, ep_scaledLonger_zero_c])
    (fun k => abelConvAt_zero_right_le u₂ k)
    (fun k => by rw [hcc, ep_scaledLonger_zero_c])
    (fun k => abelConvAt_zero_right_le u₂ k)
    hv₅ hstep5 (θ₀₀ := θ₀₀) (θ₁₀ := 0) (θ₀₁ := 0) (θ₁₁ := 0) h00
    (fun h => absurd h (by linarith)) (fun h => absurd h (by linarith))
    (fun h => absurd h.1 (by linarith)) ?_).trans (ENNReal.ofReal_le_ofReal htot)
  unfold fourJitterMgfBound; dsimp only
  rw [hsf, hcf]; simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero]
  exact hjit

/-- Channel-storm-only (`sc = 0, sf = 0, cc > 0, cf > 0`) `M = 6` Abel delay bound
(for `mixedSpeakerWifi` speaker `1`). -/
theorem obsDelay6_chanStorm_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hne : i ≠ j)
    (ep : DelayEpisodeSpecs m f i j) (jr : JitterExpRates m f i j)
    (hsc : f.stormCoupling i j = 0) (hsf : f.stormJitterFactor i j = 0)
    {h B_jit Δ q_ep q_jit q_tot θ₀₀ θ₀₁ : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B_jit) (hsum : 6 * h + B_jit + f.roundTrip i j ≤ Δ)
    {u₁ v₂ u₂ v₄ u₄ v₅ : Fin 7 → ℝ}
    (hu₁0 : ∀ k, 0 ≤ u₁ k) (hv₂0 : ∀ k, 0 ≤ v₂ k) (hv₂1 : ∀ k, v₂ k ≤ 1) (hv₂A : Antitone v₂)
    (hu₂0 : ∀ k, 0 ≤ u₂ k) (hv₄0 : ∀ k, 0 ≤ v₄ k) (hv₄1 : ∀ k, v₄ k ≤ 1) (hv₄A : Antitone v₄)
    (hu₄0 : ∀ k, 0 ≤ u₄ k) (hv₅0 : ∀ k, 0 ≤ v₅ k) (hv₅1 : ∀ k, v₅ k ≤ 1) (hv₅A : Antitone v₅)
    (hqep0 : 0 ≤ q_ep) (hqjit0 : 0 ≤ q_jit)
    (hu₁ : ∀ k : Fin 7, min ep.hostTx.load (ep.hostTx.longer expNegQuad ((k.val : ℝ) * h)) ≤ u₁ k)
    (hv₂ : ∀ k : Fin 7, scaledLonger 1 ep.linkPause expNegQuad ((k.val : ℝ) * h) ≤ v₂ k)
    (hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k)
    (hv₄ : ∀ k : Fin 7, scaledLonger (f.channelCoupling i j) ep.channelStorm
      expNegQuad ((k.val : ℝ) * h) ≤ v₄ k)
    (hstep4 : ∀ k : Fin 7, abelConvAt u₂ v₄ k ≤ u₄ k)
    (hv₅ : ∀ k : Fin 7, scaledLonger 1 ep.hostRx expNegQuad ((k.val : ℝ) * h) ≤ v₅ k)
    (hstep5 : abelConvAt u₄ v₅ (Fin.last 6) ≤ q_ep)
    (h00 : 0 < θ₀₀ ∧ θ₀₀ < jr.txRate ∧ θ₀₀ < jr.ownRate ∧ θ₀₀ < jr.pktRate ∧ θ₀₀ < jr.rxRate)
    (h01 : 0 < θ₀₁ ∧ θ₀₁ < jr.txRate ∧ (1 + f.channelJitterFactor i j) * θ₀₁ < jr.ownRate
      ∧ θ₀₁ < jr.pktRate ∧ θ₀₁ < jr.rxRate)
    (hjit : jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate 1 θ₀₀ expNegQuad B_jit
      + ep.channelStorm.load * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate
          (1 + f.channelJitterFactor i j) θ₀₁ expNegQuad B_jit ≤ q_jit)
    (htot : q_ep + q_jit ≤ q_tot) (s : Time) (q : ℕ) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ} ≤ ENNReal.ofReal q_tot := by
  refine (streaming_observed_delay_abel_le hD hne ep jr (fun _ hx => exp_neg_le_expNegQuad hx)
    (M := 6) hh hB (by simpa using hsum) s q (u₁ := u₁) (v₂ := v₂) (u₂ := u₂)
    (v₃ := fun _ => 0) (u₃ := u₂) (v₄ := v₄) (u₄ := u₄) (v₅ := v₅)
    hu₁0 hv₂0 hv₂1 hv₂A hu₂0 (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    hu₂0 hv₄0 hv₄1 hv₄A hu₄0 hv₅0 hv₅1 hv₅A hqep0 hqjit0 hu₁ hv₂ hstep2
    (fun k => by rw [hsc, ep_scaledLonger_zero_c])
    (fun k => abelConvAt_zero_right_le u₂ k)
    hv₄ hstep4 hv₅ hstep5 (θ₀₀ := θ₀₀) (θ₁₀ := 0) (θ₀₁ := θ₀₁) (θ₁₁ := 0) h00
    (fun h => absurd h (by linarith)) (fun _ => h01)
    (fun h => absurd h.1 (by linarith)) ?_).trans (ENNReal.ofReal_le_ofReal htot)
  unfold fourJitterMgfBound; dsimp only
  rw [hsf]; simp only [lt_self_iff_false, false_and, ↓reduceIte, add_zero]
  split_ifs with hcf
  · exact hjit
  · have hcf0 : 0 ≤ ep.channelStorm.load * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate
        jr.rxRate (1 + f.channelJitterFactor i j) θ₀₁ expNegQuad B_jit := by
      unfold jitterMgfRegime
      exact mul_nonneg ep.channelStorm_valid.load_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg jr.tx_pos.le (by linarith [h01.2.1]))
          (div_nonneg jr.own_pos.le (by linarith [h01.2.2.1])))
          (div_nonneg jr.pkt_pos.le (by linarith [h01.2.2.2.1])))
          (div_nonneg jr.rx_pos.le (by linarith [h01.2.2.2.2])))
        ((Real.exp_pos _).le.trans (exp_neg_le_expNegQuad (mul_nonneg h01.1.le hB))))
    linarith

/-- Full-storm (`sc > 0, cc > 0, sf > 0, cf > 0`) `M = 6` Abel delay bound (for Wi-Fi links). -/
theorem obsDelay6_fullStorm_le [DecidableEq H] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) {i j : H} (hne : i ≠ j)
    (ep : DelayEpisodeSpecs m f i j) (jr : JitterExpRates m f i j)
    {h B_jit Δ q_ep q_jit q_tot θ₀₀ θ₁₀ θ₀₁ θ₁₁ : ℝ}
    (hh : 0 ≤ h) (hB : 0 ≤ B_jit) (hsum : 6 * h + B_jit + f.roundTrip i j ≤ Δ)
    {u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ : Fin 7 → ℝ}
    (hu₁0 : ∀ k, 0 ≤ u₁ k) (hv₂0 : ∀ k, 0 ≤ v₂ k) (hv₂1 : ∀ k, v₂ k ≤ 1) (hv₂A : Antitone v₂)
    (hu₂0 : ∀ k, 0 ≤ u₂ k) (hv₃0 : ∀ k, 0 ≤ v₃ k) (hv₃1 : ∀ k, v₃ k ≤ 1) (hv₃A : Antitone v₃)
    (hu₃0 : ∀ k, 0 ≤ u₃ k) (hv₄0 : ∀ k, 0 ≤ v₄ k) (hv₄1 : ∀ k, v₄ k ≤ 1) (hv₄A : Antitone v₄)
    (hu₄0 : ∀ k, 0 ≤ u₄ k) (hv₅0 : ∀ k, 0 ≤ v₅ k) (hv₅1 : ∀ k, v₅ k ≤ 1) (hv₅A : Antitone v₅)
    (hqep0 : 0 ≤ q_ep) (hqjit0 : 0 ≤ q_jit)
    (hu₁ : ∀ k : Fin 7, min ep.hostTx.load (ep.hostTx.longer expNegQuad ((k.val : ℝ) * h)) ≤ u₁ k)
    (hv₂ : ∀ k : Fin 7, scaledLonger 1 ep.linkPause expNegQuad ((k.val : ℝ) * h) ≤ v₂ k)
    (hstep2 : ∀ k : Fin 7, abelConvAt u₁ v₂ k ≤ u₂ k)
    (hv₃ : ∀ k : Fin 7, scaledLonger (f.stormCoupling i j) ep.mediumStorm
      expNegQuad ((k.val : ℝ) * h) ≤ v₃ k)
    (hstep3 : ∀ k : Fin 7, abelConvAt u₂ v₃ k ≤ u₃ k)
    (hv₄ : ∀ k : Fin 7, scaledLonger (f.channelCoupling i j) ep.channelStorm
      expNegQuad ((k.val : ℝ) * h) ≤ v₄ k)
    (hstep4 : ∀ k : Fin 7, abelConvAt u₃ v₄ k ≤ u₄ k)
    (hv₅ : ∀ k : Fin 7, scaledLonger 1 ep.hostRx expNegQuad ((k.val : ℝ) * h) ≤ v₅ k)
    (hstep5 : abelConvAt u₄ v₅ (Fin.last 6) ≤ q_ep)
    (h00 : 0 < θ₀₀ ∧ θ₀₀ < jr.txRate ∧ θ₀₀ < jr.ownRate ∧ θ₀₀ < jr.pktRate ∧ θ₀₀ < jr.rxRate)
    (h10 : 0 < θ₁₀ ∧ θ₁₀ < jr.txRate ∧ (1 + f.stormJitterFactor i j) * θ₁₀ < jr.ownRate
      ∧ θ₁₀ < jr.pktRate ∧ θ₁₀ < jr.rxRate)
    (h01 : 0 < θ₀₁ ∧ θ₀₁ < jr.txRate ∧ (1 + f.channelJitterFactor i j) * θ₀₁ < jr.ownRate
      ∧ θ₀₁ < jr.pktRate ∧ θ₀₁ < jr.rxRate)
    (h11 : 0 < θ₁₁ ∧ θ₁₁ < jr.txRate
      ∧ (1 + f.stormJitterFactor i j + f.channelJitterFactor i j) * θ₁₁ < jr.ownRate
      ∧ θ₁₁ < jr.pktRate ∧ θ₁₁ < jr.rxRate)
    (hjit : jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate 1 θ₀₀ expNegQuad B_jit
      + ep.mediumStorm.load * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate
          (1 + f.stormJitterFactor i j) θ₁₀ expNegQuad B_jit
      + ep.channelStorm.load * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate
          (1 + f.channelJitterFactor i j) θ₀₁ expNegQuad B_jit
      + ep.mediumStorm.load * ep.channelStorm.load
          * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate jr.rxRate
            (1 + f.stormJitterFactor i j + f.channelJitterFactor i j) θ₁₁ expNegQuad B_jit
      ≤ q_jit)
    (htot : q_ep + q_jit ≤ q_tot) (s : Time) (q : ℕ) :
    P {ω | observedDelayExceeds f (D ω) i j s q Δ} ≤ ENNReal.ofReal q_tot := by
  refine (streaming_observed_delay_abel_le hD hne ep jr (fun _ hx => exp_neg_le_expNegQuad hx)
    (M := 6) hh hB (by simpa using hsum) s q hu₁0 hv₂0 hv₂1 hv₂A hu₂0 hv₃0 hv₃1 hv₃A hu₃0 hv₄0 hv₄1
    hv₄A hu₄0 hv₅0 hv₅1 hv₅A hqep0 hqjit0 hu₁ hv₂ hstep2 hv₃ hstep3 hv₄ hstep4 hv₅ hstep5 h00
    (fun _ => h10) (fun _ => h01) (fun _ => h11) ?_).trans (ENNReal.ofReal_le_ofReal htot)
  unfold fourJitterMgfBound; dsimp only
  have h10_0 : 0 ≤ ep.mediumStorm.load * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate
      jr.rxRate (1 + f.stormJitterFactor i j) θ₁₀ expNegQuad B_jit := by
    unfold jitterMgfRegime
    exact mul_nonneg ep.mediumStorm_valid.load_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (div_nonneg jr.tx_pos.le (by linarith [h10.2.1]))
        (div_nonneg jr.own_pos.le (by linarith [h10.2.2.1])))
      (div_nonneg jr.pkt_pos.le (by linarith [h10.2.2.2.1])))
      (div_nonneg jr.rx_pos.le (by linarith [h10.2.2.2.2])))
      ((Real.exp_pos _).le.trans (exp_neg_le_expNegQuad (mul_nonneg h10.1.le hB))))
  have h01_0 : 0 ≤ ep.channelStorm.load * jitterMgfRegime jr.txRate jr.ownRate jr.pktRate
      jr.rxRate (1 + f.channelJitterFactor i j) θ₀₁ expNegQuad B_jit := by
    unfold jitterMgfRegime
    exact mul_nonneg ep.channelStorm_valid.load_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (div_nonneg jr.tx_pos.le (by linarith [h01.2.1]))
        (div_nonneg jr.own_pos.le (by linarith [h01.2.2.1])))
      (div_nonneg jr.pkt_pos.le (by linarith [h01.2.2.2.1])))
      (div_nonneg jr.rx_pos.le (by linarith [h01.2.2.2.2])))
      ((Real.exp_pos _).le.trans (exp_neg_le_expNegQuad (mul_nonneg h01.1.le hB))))
  have h11_0 : 0 ≤ ep.mediumStorm.load * ep.channelStorm.load * jitterMgfRegime jr.txRate
      jr.ownRate jr.pktRate jr.rxRate
      (1 + f.stormJitterFactor i j + f.channelJitterFactor i j) θ₁₁ expNegQuad B_jit := by
    unfold jitterMgfRegime
    exact mul_nonneg (mul_nonneg ep.mediumStorm_valid.load_nonneg ep.channelStorm_valid.load_nonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg jr.tx_pos.le (by linarith [h11.2.1]))
        (div_nonneg jr.own_pos.le (by linarith [h11.2.2.1])))
        (div_nonneg jr.pkt_pos.le (by linarith [h11.2.2.2.1])))
        (div_nonneg jr.rx_pos.le (by linarith [h11.2.2.2.2])))
        ((Real.exp_pos _).le.trans (exp_neg_le_expNegQuad (mul_nonneg h11.1.le hB))))
  split_ifs <;> linarith

end DelayWrappers

/-- Helper: observed-parts preimage bound from `observedDelayExceeds`. -/
theorem obsPreimage_le_of_obsDelay {Ω : Type} [MeasurableSpace Ω] {r : RegimeLayout}
    {s : Fin 2} {L : ℝ} {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior r.told (mkRegimeMember r) P D) {tCap st Δ qD : ℝ} {sq : ℕ}
    (hΔ : st + Δ ≤ tCap + (L - evalSpeakerOverhead r s))
    (hbd : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s) st sq Δ}
      ≤ ENNReal.ofReal qD) :
    P ((fun ω (p : obsParts r.told 0 (r.told.host s)) => (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
        {y | tCap + (L - evalSpeakerOverhead r s)
          < observedOfParts (mkRegimeMember r) 0 (r.told.host s) st sq y})
      ≤ ENNReal.ofReal qD := by
  refine (measure_mono fun ω hω => ?_).trans hbd
  change tCap + (L - evalSpeakerOverhead r s)
    < observedOfParts (mkRegimeMember r) 0 (r.told.host s) st sq _ at hω
  rw [observedOfParts_eq (mkRegimeMember r) 0 (r.told.host s) st sq (hD.shaped ω)] at hω
  change Δ < (D ω).observed (mkRegimeMember r) 0 (r.told.host s) st sq - st
  linarith

/-- Master `M_rel = 4`, `K = 3` miss certificate for **zero-burst** links (`spec.burst.rate = 0`:
`wiredLan`, `asymmetricLan`, `mixedSpeakerWifi` spk `0`). Needs only `r, fo1, fo2, fo12`! -/
theorem evalK3_zeroBurst_miss_le {Ω : Type} [MeasurableSpace Ω] {r : RegimeLayout}
    {s : Fin 2} {L δ : ℝ} {ι : Type*} {sendTime : ι → Time} {pktSeq : ι → ℕ}
    {sym : Fin (4 + 2) → ι} {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time}
    {P : Measure Ω} {D : Ω → Draw (Fin 3) 2} {missed : Set Ω}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (ho1 : spec.outage.load ≤ 1) (hburst0 : spec.burst.rate = 0)
    (hsch : EvalLinkSchedule r s L 3 δ sendTime pktSeq sym ℓ att tCap D missed)
    {Dnet pDsym pD0 pD1 pD2 pCert : ℝ}
    (hDnet : Dnet ≤ L - evalSpeakerOverhead r s) (hδ : 0 ≤ δ)
    (hDsym : ∀ j', P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (sym j')) (pktSeq (sym j')) (Dnet - 4 / 125)} ≤ ENNReal.ofReal pDsym)
    (hD0 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (att 0)) (pktSeq (att 0)) Dnet} ≤ ENNReal.ofReal pD0)
    (hD1 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (att 1)) (pktSeq (att 1)) (Dnet - δ)} ≤ ENNReal.ofReal pD1)
    (hD2 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (att 2)) (pktSeq (att 2)) (Dnet - 2 * δ)} ≤ ENNReal.ofReal pD2)
    (hpDsym : 0 ≤ pDsym) (hpD0 : 0 ≤ pD0) (hpD1 : 0 ≤ pD1) (hpD2 : 0 ≤ pD2)
    {uR vR rR fo1 fo2 fo12 : Fin 5 → ℝ}
    (huR0 : ∀ k, 0 ≤ uR k) (hvR0 : ∀ k, 0 ≤ vR k) (hvR1 : ∀ k, vR k ≤ 1) (hvRA : Antitone vR)
    (hrR0 : ∀ k, 0 ≤ rR k)
    (huR : ∀ k : Fin 5,
      min ep.hostTx.load (ep.hostTx.longer expNegQuad ((k.val : ℝ) * (δ / 4))) ≤ uR k)
    (hvR : ∀ k : Fin 5,
      scaledLonger 1 ep.linkPause expNegQuad ((k.val : ℝ) * (δ / 4)) ≤ vR k)
    (hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k)
    (hfo1_0 : 0 ≤ fo1 0) (hfo1_M : Monotone fo1) (hfo1_T : fo1 (Fin.last 4) ≤ spec.outage.load)
    (hfo1_ge : ∀ k : Fin 5, epTwiceCramer spec.outage expNegQuad
      (max 0 (δ - (k.val : ℝ) * (δ / 4))) ≤ fo1 k)
    (hfo2_0 : 0 ≤ fo2 0) (hfo2_M : Monotone fo2) (hfo2_T : fo2 (Fin.last 4) ≤ spec.outage.load)
    (hfo2_ge : ∀ k : Fin 5, epTwiceCramer spec.outage expNegQuad
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fo2 k)
    (hfo12_0 : 0 ≤ fo12 0) (hfo12_M : Monotone fo12)
    (hfo12_T : fo12 (Fin.last 4) ≤ spec.outage.load)
    (hfo12_ge : ∀ k : Fin 5, epThreeCramer spec.outage expNegQuad
      (max 0 (δ - (k.val : ℝ) * (δ / 4))) (max 0 (δ - (k.val : ℝ) * (δ / 4)))
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fo12 k)
    {pL01 pL02 pL012 pL01D2 pL02D1 pL12D0 : ℝ}
    (hpL01_nn : 0 ≤ pL01) (hpL02_nn : 0 ≤ pL02) (hpL012_nn : 0 ≤ pL012)
    (hpL01D2_nn : 0 ≤ pL01D2) (hpL02D1_nn : 0 ≤ pL02D1) (hpL12D0_nn : 0 ≤ pL12D0)
    (hpL01 : abelRelBound 1 rR fo1 spec.outage.load ≤ pL01)
    (hpL02 : abelRelBound 1 rR fo2 spec.outage.load ≤ pL02)
    (hpL012 : abelRelBound 1 (fun k => min 1 (2 * rR k)) fo12 spec.outage.load ≤ pL012)
    (hpL01D2 : abelRelBound pD2 rR fo1 spec.outage.load ≤ pL01D2)
    (hpL02D1 : abelRelBound pD1 rR fo2 spec.outage.load ≤ pL02D1)
    (hpL12D0 : abelRelBound pD0 rR fo1 spec.outage.load ≤ pL12D0)
    (hfinal : fecArqK3MissBound ((r.link 0 (r.told.host s)).loss) spec.outage.load
      pDsym pD0 pD1 pD2 pL01 pL02 pL01 pL012 pL01D2 pL02D1 pL12D0
      spec.outage.load 0 (spec.medium.load + spec.channel.load) ≤ pCert) :
    P missed ≤ ENNReal.ofReal pCert := by
  have hh : 0 ≤ δ / 4 := by linarith
  have hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ expNegQuad x := fun _ hx => exp_neg_le_expNegQuad hx
  have hR : ∀ t (k : Fin 5), P {ω | (k.val : ℝ) * (δ / 4)
      < (D ω).released 0 (r.told.host s) t - t} ≤ ENNReal.ofReal (rR k) := fun t k =>
    (streaming_released_sub_gt_abel_le hD ep hE hh t huR0 hvR0 hvR1 hvRA
      huR hvR k).trans (ENNReal.ofReal_le_ofReal (hstepR k))
  have ht01 : sendTime (att 0) + δ ≤ sendTime (att 1) := by
    have := hsch.att_spaced 0 1 (by decide) (by decide); norm_num at this; exact this
  have ht12 : sendTime (att 1) + δ ≤ sendTime (att 2) := by
    have := hsch.att_spaced 1 1 (by decide) (by decide); norm_num at this; exact this
  have ht02 : sendTime (att 0) + 2 * δ ≤ sendTime (att 2) := by linarith
  have hLonce : lossOnceBound spec.outage spec.medium spec.channel spec.burst = spec.outage.load :=
    loss_once_zeroBurst ho1 hburst0
  have hL01 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
      ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))}
      ≤ ENNReal.ofReal pL01 :=
    (eval_measure_two_episodeLoss_abelRel_le hD spec hE hh hδ ht01 hrR0
      (hR (sendTime (att 0))) hfo1_0 hfo1_M (by rwa [hLonce])
      (fun k => by rw [loss_twice_zeroBurst ho1 hburst0]; exact hfo1_ge k)).trans
      (ENNReal.ofReal_le_ofReal (by rwa [hLonce]))
  have hL12 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))
      ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ≤ ENNReal.ofReal pL01 :=
    (eval_measure_two_episodeLoss_abelRel_le hD spec hE hh hδ ht12 hrR0
      (hR (sendTime (att 1))) hfo1_0 hfo1_M (by rwa [hLonce])
      (fun k => by rw [loss_twice_zeroBurst ho1 hburst0]; exact hfo1_ge k)).trans
      (ENNReal.ofReal_le_ofReal (by rwa [hLonce]))
  have hL02 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
      ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ≤ ENNReal.ofReal pL02 :=
    (eval_measure_two_episodeLoss_abelRel_le hD spec hE hh (by linarith) ht02
      hrR0 (hR (sendTime (att 0))) hfo2_0 hfo2_M (by rwa [hLonce])
      (fun k => by rw [loss_twice_zeroBurst ho1 hburst0]; exact hfo2_ge k)).trans
      (ENNReal.ofReal_le_ofReal (by rwa [hLonce]))
  have hL012 : P {ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
      ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))
      ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
        (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ≤ ENNReal.ofReal pL012 :=
    (eval_measure_three_episodeLoss_abelRel_le hD spec hE hh hδ hδ
      (by linarith) ht01 ht12 ht02 hrR0 (hR (sendTime (att 0))) (hR (sendTime (att 1)))
      hfo12_0 hfo12_M (by rwa [hLonce])
      (fun k => by rw [loss_three_zeroBurst ho1 hburst0]; exact hfo12_ge k)).trans
      (ENNReal.ofReal_le_ofReal (by rwa [hLonce]))
  have hbl0 : spec.burst.load = 0 := ep_zeroRate_load hburst0
  have hS0 : ∀ a b, P {ω | (0 < backlogM ((D ω).mediumStorm 0)
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att a))).2.1
        ∨ 0 < backlogM (D ω).channelStorm
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att a))).2.2)
      ∧ (0 < backlogM ((D ω).mediumStorm 0)
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att b))).2.1
        ∨ 0 < backlogM (D ω).channelStorm
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att b))).2.2)}
      ≤ ENNReal.ofReal 1 := fun _ _ => by have _ := hD.prob; rw [ENNReal.ofReal_one]; exact prob_le_one
  have hfl0 : ∀ k : Fin 5, epTwiceCramer spec.burst expNegQuad
      (max 0 (δ - (k.val : ℝ) * (δ / 4))) ≤ (0 : ℝ) := fun k => by
    rw [ep_zeroRate_twice hburst0]
  have hfl02 : ∀ k : Fin 5, epTwiceCramer spec.burst expNegQuad
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ (0 : ℝ) := fun k => by
    rw [ep_zeroRate_twice hburst0]
  have hab0 : ∀ pE : ℝ, abelRelBound pE rR (fun _ => (0 : ℝ)) 0 = 0 := fun pE => by
    unfold abelRelBound; simp
  have hΔ0 : sendTime (att 0) + Dnet ≤ tCap + (L - evalSpeakerOverhead r s) := by
    have := hsch.att_time ⟨0, by decide⟩; norm_num at this; linarith
  have hΔ1 : sendTime (att 1) + (Dnet - δ) ≤ tCap + (L - evalSpeakerOverhead r s) := by
    have := hsch.att_time ⟨1, by decide⟩; norm_num at this; linarith
  have hΔ2 : sendTime (att 2) + (Dnet - 2 * δ) ≤ tCap + (L - evalSpeakerOverhead r s) := by
    have := hsch.att_time ⟨2, by decide⟩; norm_num at this; linarith
  have hL01D2 : P ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))}
      ∩ (fun ω (p : obsParts r.told 0 (r.told.host s)) =>
          (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
        {y | tCap + (L - evalSpeakerOverhead r s)
          < observedOfParts (mkRegimeMember r) 0 (r.told.host s)
              (sendTime (att 2)) (pktSeq (att 2)) y})
      ≤ ENNReal.ofReal pL01D2 :=
    (eval_measure_two_loss_inter_obs_le hD spec hE hh hδ ht01
      (measurableSet_lt measurable_const (measurable_observedOfParts _ 0 (r.told.host s) _ _))
      hpD2 zero_le_one (obsPreimage_le_of_obsDelay hD hΔ2 hD2) (hS0 0 1) hrR0 (hR (sendTime (att 0)))
      hfo1_0 hfo1_M hfo1_T hfo1_ge le_rfl (fun _ _ _ => le_rfl) (by rw [hbl0]) hfl0).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [hbl0, hab0]; simp only [mul_zero, zero_mul, add_zero]; exact hpL01D2))
  have hL02D1 : P ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 0)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ∩ (fun ω (p : obsParts r.told 0 (r.told.host s)) =>
          (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
        {y | tCap + (L - evalSpeakerOverhead r s)
          < observedOfParts (mkRegimeMember r) 0 (r.told.host s)
              (sendTime (att 1)) (pktSeq (att 1)) y})
      ≤ ENNReal.ofReal pL02D1 :=
    (eval_measure_two_loss_inter_obs_le hD spec hE hh (by linarith)
      ht02 (measurableSet_lt measurable_const (measurable_observedOfParts _ 0 (r.told.host s) _ _))
      hpD1 zero_le_one (obsPreimage_le_of_obsDelay hD hΔ1 hD1) (hS0 0 2) hrR0 (hR (sendTime (att 0)))
      hfo2_0 hfo2_M hfo2_T hfo2_ge le_rfl (fun _ _ _ => le_rfl) (by rw [hbl0]) hfl02).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [hbl0, hab0]; simp only [mul_zero, zero_mul, add_zero]; exact hpL02D1))
  have hL12D0 : P ({ω | EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 1)))
        ∧ EpisodeLoss (streamingLossPaths (D ω) 0 (r.told.host s))
          (streamingMsgTimesM (mkRegimeMember r) (D ω) 0 (r.told.host s) (sendTime (att 2)))}
      ∩ (fun ω (p : obsParts r.told 0 (r.told.host s)) =>
          (D ω).part (refOrientation (Fin 3)) p.1) ⁻¹'
        {y | tCap + (L - evalSpeakerOverhead r s)
          < observedOfParts (mkRegimeMember r) 0 (r.told.host s)
              (sendTime (att 0)) (pktSeq (att 0)) y})
      ≤ ENNReal.ofReal pL12D0 :=
    (eval_measure_two_loss_inter_obs_le hD spec hE hh hδ ht12
      (measurableSet_lt measurable_const (measurable_observedOfParts _ 0 (r.told.host s) _ _))
      hpD0 zero_le_one (obsPreimage_le_of_obsDelay hD hΔ0 hD0) (hS0 1 2) hrR0 (hR (sendTime (att 1)))
      hfo1_0 hfo1_M hfo1_T hfo1_ge le_rfl (fun _ _ _ => le_rfl) (by rw [hbl0]) hfl0).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [hbl0, hab0]; simp only [mul_zero, zero_mul, add_zero]; exact hpL12D0))
  refine (streaming_fecArq_joint_miss_le_K3 hD spec hsch hDnet hpDsym hpD0 hpD1 hpD2
    hpL01_nn hpL02_nn hpL01_nn hpL012_nn hpL01D2_nn hpL02D1_nn hpL12D0_nn
    hDsym hD0 hD1 hD2 hL01 hL02 hL12 hL012 hL01D2 hL02D1 hL12D0).trans ?_
  rw [hLonce, hbl0]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- Master `M_rel = 4`, `K = 3` miss certificate for general links (with active storm & burst
processes: `wifi`, `hybridWiredWifi`, `mixedSpeakerWifi` spk `1`, `clusteredWifi`). -/
theorem evalK3_full_miss_le {Ω : Type} [MeasurableSpace Ω] {r : RegimeLayout}
    {s : Fin 2} {L δ : ℝ} {ι : Type*} {sendTime : ι → Time} {pktSeq : ι → ℕ}
    {sym : Fin (4 + 2) → ι} {ℓ : Fin (4 + 2)} {att : ℕ → ι} {tCap : Time}
    {P : Measure Ω} {D : Ω → Draw (Fin 3) 2} {missed : Set Ω}
    (hD : Prior r.told (mkRegimeMember r) P D)
    (ep : DelayEpisodeSpecs r.told (mkRegimeMember r) 0 (r.told.host s))
    (spec : TwoPhaseLinkEpisodes r.told (mkRegimeMember r) 0 (r.told.host s))
    (hsch : EvalLinkSchedule r s L 3 δ sendTime pktSeq sym ℓ att tCap D missed)
    {Dnet pDsym pD0 pD1 pD2 pCert : ℝ}
    (hDnet : Dnet ≤ L - evalSpeakerOverhead r s) (hδ : 0 ≤ δ)
    (hDsym : ∀ j', P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (sym j')) (pktSeq (sym j')) (Dnet - 4 / 125)} ≤ ENNReal.ofReal pDsym)
    (hD0 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (att 0)) (pktSeq (att 0)) Dnet} ≤ ENNReal.ofReal pD0)
    (hD1 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (att 1)) (pktSeq (att 1)) (Dnet - δ)} ≤ ENNReal.ofReal pD1)
    (hD2 : P {ω | observedDelayExceeds (mkRegimeMember r) (D ω) 0 (r.told.host s)
      (sendTime (att 2)) (pktSeq (att 2)) (Dnet - 2 * δ)} ≤ ENNReal.ofReal pD2)
    (hpDsym : 0 ≤ pDsym) (hpD0 : 0 ≤ pD0) (hpD1 : 0 ≤ pD1) (hpD2 : 0 ≤ pD2)
    {uR vR rR fL01 fL02 fL012 fS01 fS02 fo1 fo2 fl1 fl2 : Fin 5 → ℝ}
    (huR0 : ∀ k, 0 ≤ uR k) (hvR0 : ∀ k, 0 ≤ vR k) (hvR1 : ∀ k, vR k ≤ 1) (hvRA : Antitone vR)
    (hrR0 : ∀ k, 0 ≤ rR k)
    (huR : ∀ k : Fin 5,
      min ep.hostTx.load (ep.hostTx.longer expNegQuad ((k.val : ℝ) * (δ / 4))) ≤ uR k)
    (hvR : ∀ k : Fin 5,
      scaledLonger 1 ep.linkPause expNegQuad ((k.val : ℝ) * (δ / 4)) ≤ vR k)
    (hstepR : ∀ k : Fin 5, abelConvAt uR vR k ≤ rR k)
    (hfL01_0 : 0 ≤ fL01 0) (hfL01_M : Monotone fL01)
    (hfL01_T : fL01 (Fin.last 4) ≤ lossOnceBound spec.outage spec.medium spec.channel spec.burst)
    (hfL01_ge : ∀ k : Fin 5, lossTwiceCramer expNegQuad spec.outage spec.medium spec.channel
      spec.burst (max 0 (δ - (k.val : ℝ) * (δ / 4))) ≤ fL01 k)
    (hfL02_0 : 0 ≤ fL02 0) (hfL02_M : Monotone fL02)
    (hfL02_T : fL02 (Fin.last 4) ≤ lossOnceBound spec.outage spec.medium spec.channel spec.burst)
    (hfL02_ge : ∀ k : Fin 5, lossTwiceCramer expNegQuad spec.outage spec.medium spec.channel
      spec.burst (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fL02 k)
    (hfL012_0 : 0 ≤ fL012 0) (hfL012_M : Monotone fL012)
    (hfL012_T : fL012 (Fin.last 4) ≤ lossOnceBound spec.outage spec.medium spec.channel spec.burst)
    (hfL012_ge : ∀ k : Fin 5, lossThreeCramer expNegQuad spec.outage spec.medium spec.channel
      spec.burst (max 0 (δ - (k.val : ℝ) * (δ / 4))) (max 0 (δ - (k.val : ℝ) * (δ / 4)))
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fL012 k)
    (hfS01_0 : 0 ≤ fS01 0) (hfS01_M : Monotone fS01)
    (hfS01_T : fS01 (Fin.last 4) ≤ spec.medium.load + spec.channel.load)
    (hfS01_ge : ∀ k : Fin 5, stormTwiceCramer expNegQuad spec.medium spec.channel
      (max 0 (δ - (k.val : ℝ) * (δ / 4))) ≤ fS01 k)
    (hfS02_0 : 0 ≤ fS02 0) (hfS02_M : Monotone fS02)
    (hfS02_T : fS02 (Fin.last 4) ≤ spec.medium.load + spec.channel.load)
    (hfS02_ge : ∀ k : Fin 5, stormTwiceCramer expNegQuad spec.medium spec.channel
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fS02 k)
    (hfo1_0 : 0 ≤ fo1 0) (hfo1_M : Monotone fo1) (hfo1_T : fo1 (Fin.last 4) ≤ spec.outage.load)
    (hfo1_ge : ∀ k : Fin 5, epTwiceCramer spec.outage expNegQuad
      (max 0 (δ - (k.val : ℝ) * (δ / 4))) ≤ fo1 k)
    (hfo2_0 : 0 ≤ fo2 0) (hfo2_M : Monotone fo2) (hfo2_T : fo2 (Fin.last 4) ≤ spec.outage.load)
    (hfo2_ge : ∀ k : Fin 5, epTwiceCramer spec.outage expNegQuad
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fo2 k)
    (hfl1_0 : 0 ≤ fl1 0) (hfl1_M : Monotone fl1) (hfl1_T : fl1 (Fin.last 4) ≤ spec.burst.load)
    (hfl1_ge : ∀ k : Fin 5, epTwiceCramer spec.burst expNegQuad
      (max 0 (δ - (k.val : ℝ) * (δ / 4))) ≤ fl1 k)
    (hfl2_0 : 0 ≤ fl2 0) (hfl2_M : Monotone fl2) (hfl2_T : fl2 (Fin.last 4) ≤ spec.burst.load)
    (hfl2_ge : ∀ k : Fin 5, epTwiceCramer spec.burst expNegQuad
      (max 0 (2 * δ - (k.val : ℝ) * (δ / 4))) ≤ fl2 k)
    {pL01 pL02 pL012 pS01 pS02 pL01D2 pL02D1 pL12D0 : ℝ}
    (hpL01_nn : 0 ≤ pL01) (hpL02_nn : 0 ≤ pL02) (hpL012_nn : 0 ≤ pL012)
    (hpS01_nn : 0 ≤ pS01) (hpS02_nn : 0 ≤ pS02)
    (hpL01D2_nn : 0 ≤ pL01D2) (hpL02D1_nn : 0 ≤ pL02D1) (hpL12D0_nn : 0 ≤ pL12D0)
    (hpL01 : abelRelBound 1 rR fL01
      (lossOnceBound spec.outage spec.medium spec.channel spec.burst) ≤ pL01)
    (hpL02 : abelRelBound 1 rR fL02
      (lossOnceBound spec.outage spec.medium spec.channel spec.burst) ≤ pL02)
    (hpL012 : abelRelBound 1 (fun k => min 1 (2 * rR k)) fL012
      (lossOnceBound spec.outage spec.medium spec.channel spec.burst) ≤ pL012)
    (hpS01 : abelRelBound 1 rR fS01 (spec.medium.load + spec.channel.load) ≤ pS01)
    (hpS02 : abelRelBound 1 rR fS02 (spec.medium.load + spec.channel.load) ≤ pS02)
    (hpL01D2 : abelRelBound pD2 rR fo1 spec.outage.load
      + 2 * spec.outage.load * spec.burst.load * min pD2 (spec.medium.load + spec.channel.load)
      + abelRelBound (min pD2 pS01) rR fl1 spec.burst.load ≤ pL01D2)
    (hpL02D1 : abelRelBound pD1 rR fo2 spec.outage.load
      + 2 * spec.outage.load * spec.burst.load * min pD1 (spec.medium.load + spec.channel.load)
      + abelRelBound (min pD1 pS02) rR fl2 spec.burst.load ≤ pL02D1)
    (hpL12D0 : abelRelBound pD0 rR fo1 spec.outage.load
      + 2 * spec.outage.load * spec.burst.load * min pD0 (spec.medium.load + spec.channel.load)
      + abelRelBound (min pD0 pS01) rR fl1 spec.burst.load ≤ pL12D0)
    (hfinal : fecArqK3MissBound ((r.link 0 (r.told.host s)).loss)
      (lossOnceBound spec.outage spec.medium spec.channel spec.burst)
      pDsym pD0 pD1 pD2 pL01 pL02 pL01 pL012 pL01D2 pL02D1 pL12D0
      spec.outage.load spec.burst.load (spec.medium.load + spec.channel.load) ≤ pCert) :
    P missed ≤ ENNReal.ofReal pCert := by
  have hh : 0 ≤ δ / 4 := by linarith
  have hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ expNegQuad x := fun _ hx => exp_neg_le_expNegQuad hx
  have hR : ∀ t (k : Fin 5), P {ω | (k.val : ℝ) * (δ / 4)
      < (D ω).released 0 (r.told.host s) t - t} ≤ ENNReal.ofReal (rR k) := fun t k =>
    (streaming_released_sub_gt_abel_le hD ep hE hh t huR0 hvR0 hvR1 hvRA
      huR hvR k).trans (ENNReal.ofReal_le_ofReal (hstepR k))
  have ht01 : sendTime (att 0) + δ ≤ sendTime (att 1) := by
    have := hsch.att_spaced 0 1 (by decide) (by decide); norm_num at this; exact this
  have ht12 : sendTime (att 1) + δ ≤ sendTime (att 2) := by
    have := hsch.att_spaced 1 1 (by decide) (by decide); norm_num at this; exact this
  have ht02 : sendTime (att 0) + 2 * δ ≤ sendTime (att 2) := by linarith
  have hL01 := (eval_measure_two_episodeLoss_abelRel_le hD spec hE hh hδ ht01
    hrR0 (hR (sendTime (att 0))) hfL01_0 hfL01_M hfL01_T hfL01_ge).trans
    (ENNReal.ofReal_le_ofReal hpL01)
  have hL12 := (eval_measure_two_episodeLoss_abelRel_le hD spec hE hh hδ ht12
    hrR0 (hR (sendTime (att 1))) hfL01_0 hfL01_M hfL01_T hfL01_ge).trans
    (ENNReal.ofReal_le_ofReal hpL01)
  have hL02 := (eval_measure_two_episodeLoss_abelRel_le hD spec hE hh
    (by linarith) ht02 hrR0 (hR (sendTime (att 0))) hfL02_0 hfL02_M hfL02_T hfL02_ge).trans
    (ENNReal.ofReal_le_ofReal hpL02)
  have hL012 := (eval_measure_three_episodeLoss_abelRel_le hD spec hE hh hδ hδ
    (by linarith) ht01 ht12 ht02 hrR0 (hR (sendTime (att 0))) (hR (sendTime (att 1)))
    hfL012_0 hfL012_M hfL012_T hfL012_ge).trans (ENNReal.ofReal_le_ofReal hpL012)
  have hS01 := (eval_measure_two_stormUnion_abelRel_le hD spec hE hh hδ ht01
    hrR0 (hR (sendTime (att 0))) hfS01_0 hfS01_M hfS01_T hfS01_ge).trans
    (ENNReal.ofReal_le_ofReal hpS01)
  have hS12 := (eval_measure_two_stormUnion_abelRel_le hD spec hE hh hδ ht12
    hrR0 (hR (sendTime (att 1))) hfS01_0 hfS01_M hfS01_T hfS01_ge).trans
    (ENNReal.ofReal_le_ofReal hpS01)
  have hS02 := (eval_measure_two_stormUnion_abelRel_le hD spec hE hh
    (by linarith) ht02 hrR0 (hR (sendTime (att 0))) hfS02_0 hfS02_M hfS02_T hfS02_ge).trans
    (ENNReal.ofReal_le_ofReal hpS02)
  have hΔ0 : sendTime (att 0) + Dnet ≤ tCap + (L - evalSpeakerOverhead r s) := by
    have := hsch.att_time ⟨0, by decide⟩; norm_num at this; linarith
  have hΔ1 : sendTime (att 1) + (Dnet - δ) ≤ tCap + (L - evalSpeakerOverhead r s) := by
    have := hsch.att_time ⟨1, by decide⟩; norm_num at this; linarith
  have hΔ2 : sendTime (att 2) + (Dnet - 2 * δ) ≤ tCap + (L - evalSpeakerOverhead r s) := by
    have := hsch.att_time ⟨2, by decide⟩; norm_num at this; linarith
  have hL01D2 := (eval_measure_two_loss_inter_obs_le hD spec hE hh hδ ht01
    (measurableSet_lt measurable_const (measurable_observedOfParts _ 0 (r.told.host s) _ _))
    hpD2 hpS01_nn (obsPreimage_le_of_obsDelay hD hΔ2 hD2) hS01 hrR0 (hR (sendTime (att 0)))
    hfo1_0 hfo1_M hfo1_T hfo1_ge hfl1_0 hfl1_M hfl1_T hfl1_ge).trans
    (ENNReal.ofReal_le_ofReal hpL01D2)
  have hL02D1 := (eval_measure_two_loss_inter_obs_le hD spec hE hh (by linarith)
    ht02 (measurableSet_lt measurable_const (measurable_observedOfParts _ 0 (r.told.host s) _ _))
    hpD1 hpS02_nn (obsPreimage_le_of_obsDelay hD hΔ1 hD1) hS02 hrR0 (hR (sendTime (att 0)))
    hfo2_0 hfo2_M hfo2_T hfo2_ge hfl2_0 hfl2_M hfl2_T hfl2_ge).trans
    (ENNReal.ofReal_le_ofReal hpL02D1)
  have hL12D0 := (eval_measure_two_loss_inter_obs_le hD spec hE hh hδ ht12
    (measurableSet_lt measurable_const (measurable_observedOfParts _ 0 (r.told.host s) _ _))
    hpD0 hpS01_nn (obsPreimage_le_of_obsDelay hD hΔ0 hD0) hS12 hrR0 (hR (sendTime (att 1)))
    hfo1_0 hfo1_M hfo1_T hfo1_ge hfl1_0 hfl1_M hfl1_T hfl1_ge).trans
    (ENNReal.ofReal_le_ofReal hpL12D0)
  exact (streaming_fecArq_joint_miss_le_K3 hD spec hsch hDnet hpDsym hpD0 hpD1 hpD2
    hpL01_nn hpL02_nn hpL01_nn hpL012_nn hpL01D2_nn hpL02D1_nn hpL12D0_nn
    hDsym hD0 hD1 hD2 hL01 hL02 hL12 hL012 hL01D2 hL02D1 hL12D0).trans
    (ENNReal.ofReal_le_ofReal hfinal)

/-! ### Episode library (14 tuned `TwoPhaseEpisodes`) and 6 regime witnesses -/

theorem durationLaw_exponential_law (r : ℝ) (hr : 0 < r) :
    (DurationLaw.exponential r hr).law = expMeasure r := by
  simp [DurationLaw.law, DurationLaw.exponential, hyperExp2Law]

def epRtHost : TwoPhaseEpisodes := ⟨1 / 300, 1, 400, 400, 320, 0⟩
def epLapHost : TwoPhaseEpisodes := ⟨1 / 10, 1, 50, 50, 44, 0⟩
def epWiredLink : TwoPhaseEpisodes := ⟨1 / 10, 1, 50, 50, 44, 0⟩
def epWifiLink : TwoPhaseEpisodes := ⟨1 / 5, 1, 20, 20, 16, 0⟩
def epZero : TwoPhaseEpisodes := ⟨0, 1, 10, 10, 5, 0⟩
def epWifiStorm : TwoPhaseEpisodes := ⟨1 / 10, 1, 10, 10, 8, 0⟩
def epWiredOut : TwoPhaseEpisodes := ⟨1 / 1000, 1, 50, 50, 45, 0⟩
def epWifiOut : TwoPhaseEpisodes := ⟨1 / 20, 1, 20 / 3, 20 / 3, 26 / 5, 0⟩
def epZeroBurst : TwoPhaseEpisodes := ⟨0, 1, 50, 50, 25, 0⟩
def epWifiBurst : TwoPhaseEpisodes := ⟨1 / 2, 1, 25, 25, 20, 0⟩
def epClustMed : TwoPhaseEpisodes := ⟨1 / 2, 9 / 10, 50, 2, 29 / 20, 0⟩
def epClustChan : TwoPhaseEpisodes := ⟨1 / 10, 4 / 5, 10, 1, 18 / 25, 0⟩
def epClustOut : TwoPhaseEpisodes := ⟨1 / 20, 4 / 5, 20, 2, 8 / 5, 0⟩
def epClustBurst : TwoPhaseEpisodes := ⟨4, 1, 40, 40, 24, 0⟩

theorem epRtHost_valid : epRtHost.Valid := by
  refine ⟨by norm_num [epRtHost], by norm_num [epRtHost], by norm_num [epRtHost],
    by norm_num [epRtHost], by norm_num [epRtHost], by norm_num [epRtHost],
    by norm_num [epRtHost, TwoPhaseEpisodes.mgf], by norm_num [epRtHost]⟩

theorem epLapHost_valid : epLapHost.Valid := by
  refine ⟨by norm_num [epLapHost], by norm_num [epLapHost], by norm_num [epLapHost],
    by norm_num [epLapHost], by norm_num [epLapHost], by norm_num [epLapHost],
    by norm_num [epLapHost, TwoPhaseEpisodes.mgf], by norm_num [epLapHost]⟩

theorem epWiredLink_valid : epWiredLink.Valid := epLapHost_valid

theorem epWifiLink_valid : epWifiLink.Valid := by
  refine ⟨by norm_num [epWifiLink], by norm_num [epWifiLink], by norm_num [epWifiLink],
    by norm_num [epWifiLink], by norm_num [epWifiLink], by norm_num [epWifiLink],
    by norm_num [epWifiLink, TwoPhaseEpisodes.mgf], by norm_num [epWifiLink]⟩

theorem epZero_valid : epZero.Valid := by
  refine ⟨by norm_num [epZero], by norm_num [epZero], by norm_num [epZero],
    by norm_num [epZero], by norm_num [epZero], by norm_num [epZero],
    by norm_num [epZero, TwoPhaseEpisodes.mgf], by norm_num [epZero]⟩

theorem epWifiStorm_valid : epWifiStorm.Valid := by
  refine ⟨by norm_num [epWifiStorm], by norm_num [epWifiStorm], by norm_num [epWifiStorm],
    by norm_num [epWifiStorm], by norm_num [epWifiStorm], by norm_num [epWifiStorm],
    by norm_num [epWifiStorm, TwoPhaseEpisodes.mgf], by norm_num [epWifiStorm]⟩

theorem epWiredOut_valid : epWiredOut.Valid := by
  refine ⟨by norm_num [epWiredOut], by norm_num [epWiredOut], by norm_num [epWiredOut],
    by norm_num [epWiredOut], by norm_num [epWiredOut], by norm_num [epWiredOut],
    by norm_num [epWiredOut, TwoPhaseEpisodes.mgf], by norm_num [epWiredOut]⟩

theorem epWifiOut_valid : epWifiOut.Valid := by
  refine ⟨by norm_num [epWifiOut], by norm_num [epWifiOut], by norm_num [epWifiOut],
    by norm_num [epWifiOut], by norm_num [epWifiOut], by norm_num [epWifiOut],
    by norm_num [epWifiOut, TwoPhaseEpisodes.mgf], by norm_num [epWifiOut]⟩

theorem epZeroBurst_valid : epZeroBurst.Valid := by
  refine ⟨by norm_num [epZeroBurst], by norm_num [epZeroBurst], by norm_num [epZeroBurst],
    by norm_num [epZeroBurst], by norm_num [epZeroBurst], by norm_num [epZeroBurst],
    by norm_num [epZeroBurst, TwoPhaseEpisodes.mgf], by norm_num [epZeroBurst]⟩

theorem epWifiBurst_valid : epWifiBurst.Valid := by
  refine ⟨by norm_num [epWifiBurst], by norm_num [epWifiBurst], by norm_num [epWifiBurst],
    by norm_num [epWifiBurst], by norm_num [epWifiBurst], by norm_num [epWifiBurst],
    by norm_num [epWifiBurst, TwoPhaseEpisodes.mgf], by norm_num [epWifiBurst]⟩

theorem epClustMed_valid : epClustMed.Valid := by
  refine ⟨by norm_num [epClustMed], by norm_num [epClustMed], by norm_num [epClustMed],
    by norm_num [epClustMed], by norm_num [epClustMed], by norm_num [epClustMed],
    by norm_num [epClustMed, TwoPhaseEpisodes.mgf], by norm_num [epClustMed]⟩

theorem epClustChan_valid : epClustChan.Valid := by
  refine ⟨by norm_num [epClustChan], by norm_num [epClustChan], by norm_num [epClustChan],
    by norm_num [epClustChan], by norm_num [epClustChan], by norm_num [epClustChan],
    by norm_num [epClustChan, TwoPhaseEpisodes.mgf], by norm_num [epClustChan]⟩

theorem epClustOut_valid : epClustOut.Valid := by
  refine ⟨by norm_num [epClustOut], by norm_num [epClustOut], by norm_num [epClustOut],
    by norm_num [epClustOut], by norm_num [epClustOut], by norm_num [epClustOut],
    by norm_num [epClustOut, TwoPhaseEpisodes.mgf], by norm_num [epClustOut]⟩

theorem epClustBurst_valid : epClustBurst.Valid := by
  refine ⟨by norm_num [epClustBurst], by norm_num [epClustBurst], by norm_num [epClustBurst],
    by norm_num [epClustBurst], by norm_num [epClustBurst], by norm_num [epClustBurst],
    by norm_num [epClustBurst, TwoPhaseEpisodes.mgf], by norm_num [epClustBurst]⟩

def wiredLan_delaySpecs (s : Fin 2) :
    DelayEpisodeSpecs wiredLan.told (mkRegimeMember wiredLan) 0 (wiredLan.told.host s) where
  hostTx := epRtHost; hostTx_valid := epRtHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWiredLink; linkPause_valid := epWiredLink_valid
  linkPause_rate := by fin_cases s <;> rfl
  linkPause_law := by fin_cases s <;> rfl
  mediumStorm := epZero; mediumStorm_valid := epZero_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epZero; channelStorm_valid := epZero_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := by fin_cases s <;> rfl
  hostRx_law := by fin_cases s <;> rfl

def wiredLan_linkEpisodes (s : Fin 2) :
    TwoPhaseLinkEpisodes wiredLan.told (mkRegimeMember wiredLan) 0 (wiredLan.told.host s) where
  outage := epWiredOut; outage_valid := epWiredOut_valid
  outage_rate := by fin_cases s <;> rfl
  outage_law := by fin_cases s <;> rfl
  medium := epZero; medium_valid := epZero_valid
  medium_rate := rfl; medium_law := rfl
  channel := epZero; channel_valid := epZero_valid
  channel_rate := rfl; channel_law := rfl
  burst := epZeroBurst; burst_valid := epZeroBurst_valid
  burst_rate := by fin_cases s <;> rfl
  burst_law := by fin_cases s <;> rfl

def wiredLan_jitterRates (s : Fin 2) :
    JitterExpRates wiredLan.told (mkRegimeMember wiredLan) 0 (wiredLan.told.host s) where
  txRate := 5000; ownRate := 5000; pktRate := 5000; rxRate := 5000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 5000 (by norm_num)
  own_law := by fin_cases s <;> exact durationLaw_exponential_law 5000 (by norm_num)
  pkt_law := by fin_cases s <;> exact durationLaw_exponential_law 5000 (by norm_num)
  rx_law := by fin_cases s <;> exact durationLaw_exponential_law 5000 (by norm_num)

def asymLan_delaySpecs (s : Fin 2) :
    DelayEpisodeSpecs asymmetricLan.told (mkRegimeMember asymmetricLan) 0
      (asymmetricLan.told.host s) where
  hostTx := epRtHost; hostTx_valid := epRtHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWiredLink; linkPause_valid := epWiredLink_valid
  linkPause_rate := by fin_cases s <;> rfl
  linkPause_law := by fin_cases s <;> rfl
  mediumStorm := epZero; mediumStorm_valid := epZero_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epZero; channelStorm_valid := epZero_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := by fin_cases s <;> rfl
  hostRx_law := by fin_cases s <;> rfl

def asymLan_linkEpisodes (s : Fin 2) :
    TwoPhaseLinkEpisodes asymmetricLan.told (mkRegimeMember asymmetricLan) 0
      (asymmetricLan.told.host s) where
  outage := epWiredOut; outage_valid := epWiredOut_valid
  outage_rate := by fin_cases s <;> rfl
  outage_law := by fin_cases s <;> rfl
  medium := epZero; medium_valid := epZero_valid
  medium_rate := rfl; medium_law := rfl
  channel := epZero; channel_valid := epZero_valid
  channel_rate := rfl; channel_law := rfl
  burst := epZeroBurst; burst_valid := epZeroBurst_valid
  burst_rate := by fin_cases s <;> rfl
  burst_law := by fin_cases s <;> rfl

def asymLan_jitterRates (s : Fin 2) :
    JitterExpRates asymmetricLan.told (mkRegimeMember asymmetricLan) 0
      (asymmetricLan.told.host s) where
  txRate := 5000; ownRate := 1000; pktRate := 1000; rxRate := 5000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 5000 (by norm_num)
  own_law := by fin_cases s <;> exact durationLaw_exponential_law 1000 (by norm_num)
  pkt_law := by fin_cases s <;> exact durationLaw_exponential_law 1000 (by norm_num)
  rx_law := by fin_cases s <;> exact durationLaw_exponential_law 5000 (by norm_num)

def wifi_delaySpecs (s : Fin 2) :
    DelayEpisodeSpecs wifi.told (mkRegimeMember wifi) 0 (wifi.told.host s) where
  hostTx := epLapHost; hostTx_valid := epLapHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWifiLink; linkPause_valid := epWifiLink_valid
  linkPause_rate := by fin_cases s <;> rfl
  linkPause_law := by fin_cases s <;> rfl
  mediumStorm := epWifiStorm; mediumStorm_valid := epWifiStorm_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epWifiStorm; channelStorm_valid := epWifiStorm_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := by fin_cases s <;> rfl
  hostRx_law := by fin_cases s <;> rfl

def wifi_linkEpisodes (s : Fin 2) :
    TwoPhaseLinkEpisodes wifi.told (mkRegimeMember wifi) 0 (wifi.told.host s) where
  outage := epWifiOut; outage_valid := epWifiOut_valid
  outage_rate := by fin_cases s <;> rfl
  outage_law := by fin_cases s <;> rfl
  medium := epWifiStorm; medium_valid := epWifiStorm_valid
  medium_rate := rfl; medium_law := rfl
  channel := epWifiStorm; channel_valid := epWifiStorm_valid
  channel_rate := rfl; channel_law := rfl
  burst := epWifiBurst; burst_valid := epWifiBurst_valid
  burst_rate := by fin_cases s <;> rfl
  burst_law := by fin_cases s <;> rfl

def wifi_jitterRates (s : Fin 2) :
    JitterExpRates wifi.told (mkRegimeMember wifi) 0 (wifi.told.host s) where
  txRate := 1000; ownRate := 500; pktRate := 500; rxRate := 1000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 1000 (by norm_num)
  own_law := by fin_cases s <;> exact durationLaw_exponential_law 500 (by norm_num)
  pkt_law := by fin_cases s <;> exact durationLaw_exponential_law 500 (by norm_num)
  rx_law := by fin_cases s <;> exact durationLaw_exponential_law 1000 (by norm_num)

def hybrid_delaySpecs (s : Fin 2) :
    DelayEpisodeSpecs hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) 0
      (hybridWiredWifi.told.host s) where
  hostTx := epLapHost; hostTx_valid := epLapHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWifiLink; linkPause_valid := epWifiLink_valid
  linkPause_rate := by fin_cases s <;> rfl
  linkPause_law := by fin_cases s <;> rfl
  mediumStorm := epWifiStorm; mediumStorm_valid := epWifiStorm_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epWifiStorm; channelStorm_valid := epWifiStorm_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := by fin_cases s <;> rfl
  hostRx_law := by fin_cases s <;> rfl

def hybrid_linkEpisodes (s : Fin 2) :
    TwoPhaseLinkEpisodes hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) 0
      (hybridWiredWifi.told.host s) where
  outage := epWifiOut; outage_valid := epWifiOut_valid
  outage_rate := by fin_cases s <;> rfl
  outage_law := by fin_cases s <;> rfl
  medium := epWifiStorm; medium_valid := epWifiStorm_valid
  medium_rate := rfl; medium_law := rfl
  channel := epWifiStorm; channel_valid := epWifiStorm_valid
  channel_rate := rfl; channel_law := rfl
  burst := epWifiBurst; burst_valid := epWifiBurst_valid
  burst_rate := by fin_cases s <;> rfl
  burst_law := by fin_cases s <;> rfl

def hybrid_jitterRates (s : Fin 2) :
    JitterExpRates hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) 0
      (hybridWiredWifi.told.host s) where
  txRate := 1000; ownRate := 500; pktRate := 500; rxRate := 5000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 1000 (by norm_num)
  own_law := by fin_cases s <;> exact durationLaw_exponential_law 500 (by norm_num)
  pkt_law := by fin_cases s <;> exact durationLaw_exponential_law 500 (by norm_num)
  rx_law := by fin_cases s <;> exact durationLaw_exponential_law 5000 (by norm_num)

def mixed0_delaySpecs :
    DelayEpisodeSpecs mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host 0) where
  hostTx := epRtHost; hostTx_valid := epRtHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWiredLink; linkPause_valid := epWiredLink_valid
  linkPause_rate := rfl; linkPause_law := rfl
  mediumStorm := epZero; mediumStorm_valid := epZero_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epWifiStorm; channelStorm_valid := epWifiStorm_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := rfl; hostRx_law := rfl

def mixed0_linkEpisodes :
    TwoPhaseLinkEpisodes mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host 0) where
  outage := epWiredOut; outage_valid := epWiredOut_valid
  outage_rate := rfl; outage_law := rfl
  medium := epZero; medium_valid := epZero_valid
  medium_rate := rfl; medium_law := rfl
  channel := epWifiStorm; channel_valid := epWifiStorm_valid
  channel_rate := rfl; channel_law := rfl
  burst := epZeroBurst; burst_valid := epZeroBurst_valid
  burst_rate := rfl; burst_law := rfl

def mixed0_jitterRates :
    JitterExpRates mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host 0) where
  txRate := 5000; ownRate := 5000; pktRate := 5000; rxRate := 5000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 5000 (by norm_num)
  own_law := durationLaw_exponential_law 5000 (by norm_num)
  pkt_law := durationLaw_exponential_law 5000 (by norm_num)
  rx_law := durationLaw_exponential_law 5000 (by norm_num)

def mixed1_delaySpecs :
    DelayEpisodeSpecs mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host 1) where
  hostTx := epRtHost; hostTx_valid := epRtHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWifiLink; linkPause_valid := epWifiLink_valid
  linkPause_rate := rfl; linkPause_law := rfl
  mediumStorm := epZero; mediumStorm_valid := epZero_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epWifiStorm; channelStorm_valid := epWifiStorm_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := rfl; hostRx_law := rfl

def mixed1_linkEpisodes :
    TwoPhaseLinkEpisodes mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host 1) where
  outage := epWifiOut; outage_valid := epWifiOut_valid
  outage_rate := rfl; outage_law := rfl
  medium := epZero; medium_valid := epZero_valid
  medium_rate := rfl; medium_law := rfl
  channel := epWifiStorm; channel_valid := epWifiStorm_valid
  channel_rate := rfl; channel_law := rfl
  burst := epWifiBurst; burst_valid := epWifiBurst_valid
  burst_rate := rfl; burst_law := rfl

def mixed1_jitterRates :
    JitterExpRates mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host 1) where
  txRate := 5000; ownRate := 500; pktRate := 500; rxRate := 1000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 5000 (by norm_num)
  own_law := durationLaw_exponential_law 500 (by norm_num)
  pkt_law := durationLaw_exponential_law 500 (by norm_num)
  rx_law := durationLaw_exponential_law 1000 (by norm_num)

def clust_delaySpecs (s : Fin 2) :
    DelayEpisodeSpecs clusteredWifi.told (mkRegimeMember clusteredWifi) 0
      (clusteredWifi.told.host s) where
  hostTx := epLapHost; hostTx_valid := epLapHost_valid
  hostTx_rate := rfl; hostTx_law := rfl
  linkPause := epWifiLink; linkPause_valid := epWifiLink_valid
  linkPause_rate := by fin_cases s <;> rfl
  linkPause_law := by fin_cases s <;> rfl
  mediumStorm := epClustMed; mediumStorm_valid := epClustMed_valid
  mediumStorm_rate := rfl; mediumStorm_law := rfl
  channelStorm := epClustChan; channelStorm_valid := epClustChan_valid
  channelStorm_rate := rfl; channelStorm_law := rfl
  hostRx := epRtHost; hostRx_valid := epRtHost_valid
  hostRx_rate := by fin_cases s <;> rfl
  hostRx_law := by fin_cases s <;> rfl

def clust_linkEpisodes (s : Fin 2) :
    TwoPhaseLinkEpisodes clusteredWifi.told (mkRegimeMember clusteredWifi) 0
      (clusteredWifi.told.host s) where
  outage := epClustOut; outage_valid := epClustOut_valid
  outage_rate := by fin_cases s <;> rfl
  outage_law := by fin_cases s <;> rfl
  medium := epClustMed; medium_valid := epClustMed_valid
  medium_rate := rfl; medium_law := rfl
  channel := epClustChan; channel_valid := epClustChan_valid
  channel_rate := rfl; channel_law := rfl
  burst := epClustBurst; burst_valid := epClustBurst_valid
  burst_rate := by fin_cases s <;> rfl
  burst_law := by fin_cases s <;> rfl

def clust_jitterRates (s : Fin 2) :
    JitterExpRates clusteredWifi.told (mkRegimeMember clusteredWifi) 0
      (clusteredWifi.told.host s) where
  txRate := 1000; ownRate := 500; pktRate := 500; rxRate := 1000
  tx_pos := (by norm_num); own_pos := (by norm_num)
  pkt_pos := (by norm_num); rx_pos := (by norm_num)
  tx_law := durationLaw_exponential_law 1000 (by norm_num)
  own_law := by fin_cases s <;> exact durationLaw_exponential_law 500 (by norm_num)
  pkt_law := by fin_cases s <;> exact durationLaw_exponential_law 500 (by norm_num)
  rx_law := by fin_cases s <;> exact durationLaw_exponential_law 1000 (by norm_num)


/-- Every speaker host in any 3-host `RegimeLayout` is distinct from the sender `0`. -/
theorem regime_host_ne_zero (r : RegimeLayout) (s : Fin 2) :
    (0 : Fin 3) ≠ r.told.host s := by
  fin_cases s <;> simp [RegimeLayout.told, mkRegimeTold]

/-- Speaker playback overhead is at most `205 / 9600` for both speakers of any `RegimeLayout`. -/
theorem evalSpeakerOverhead_le (r : RegimeLayout) (s : Fin 2) :
    evalSpeakerOverhead r s ≤ 205 / 9600 := by
  fin_cases s
  · change evalSpeakerOverhead r 0 ≤ _; rw [evalSpeakerOverhead_zero]; norm_num
  · change evalSpeakerOverhead r 1 ≤ _; rw [evalSpeakerOverhead_one]

/-- Combined single-check certificate for `jitterMgfRegime` with lower-bounded `rxRate`. -/
theorem jitterMgfRegime_mono_rx_le_of_u {r_tx r_own r_pkt r_rx r_rx' c θ B u b : ℝ}
    (hrx_le : r_rx ≤ r_rx')
    (hcheck : 0 < r_tx ∧ 0 < r_own ∧ 0 < r_pkt ∧ 0 ≤ c ∧ 0 ≤ θ ∧ 0 ≤ B
      ∧ θ < r_tx ∧ c * θ < r_own ∧ θ < r_pkt ∧ θ < r_rx
      ∧ 1 ≤ u * expSeries7 (θ * B / 4)
      ∧ (r_tx / (r_tx - θ)) * (r_own / (r_own - c * θ))
          * (r_pkt / (r_pkt - θ)) * (r_rx / (r_rx - θ)) * u ^ 4 ≤ b) :
    jitterMgfRegime r_tx r_own r_pkt r_rx' c θ expNegQuad B ≤ b := by
  rcases hcheck with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact (jitterMgfRegime_mono_rx h1 h2 h3 h5 h7 h8 h9 h10 hrx_le h6).trans
    (jitterMgfRegime_le_of_u h7 h8 h9 h10 h4 h5 h6 h11 h12)

/-- Combined single-check certificate for `jitterMgfRegime` with known rates. -/
theorem jitterMgfRegime_le_of_u_fast {r_tx r_own r_pkt r_rx c θ B u b : ℝ}
    (hcheck : 0 ≤ c ∧ 0 ≤ θ ∧ 0 ≤ B
      ∧ θ < r_tx ∧ c * θ < r_own ∧ θ < r_pkt ∧ θ < r_rx
      ∧ 1 ≤ u * expSeries7 (θ * B / 4)
      ∧ (r_tx / (r_tx - θ)) * (r_own / (r_own - c * θ))
          * (r_pkt / (r_pkt - θ)) * (r_rx / (r_rx - θ)) * u ^ 4 ≤ b) :
    jitterMgfRegime r_tx r_own r_pkt r_rx c θ expNegQuad B ≤ b := by
  rcases hcheck with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact jitterMgfRegime_le_of_u h4 h5 h6 h7 h1 h2 h3 h8 h9

/-- Combined single-check certificate for `0 ≤ v k` on `Fin 7`. -/
theorem fin7_nonneg_of {v : Fin 7 → ℝ}
    (h : 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3 ∧ 0 ≤ v 4 ∧ 0 ≤ v 5 ∧ 0 ≤ v 6) :
    ∀ k : Fin 7, 0 ≤ v k :=
  forall_fin7 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

/-- Combined single-check certificate for `v k ≤ 1` on `Fin 7`. -/
theorem fin7_le_one_of {v : Fin 7 → ℝ}
    (h : v 0 ≤ 1 ∧ v 1 ≤ 1 ∧ v 2 ≤ 1 ∧ v 3 ≤ 1 ∧ v 4 ≤ 1 ∧ v 5 ≤ 1 ∧ v 6 ≤ 1) :
    ∀ k : Fin 7, v k ≤ 1 :=
  forall_fin7 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

/-- Combined single-check antitone certificate on `Fin 7`. -/
theorem fin7_antitone_of {v : Fin 7 → ℝ}
    (h : v 1 ≤ v 0 ∧ v 2 ≤ v 1 ∧ v 3 ≤ v 2 ∧ v 4 ≤ v 3 ∧ v 5 ≤ v 4 ∧ v 6 ≤ v 5) :
    Antitone v :=
  antitone_fin7 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

/-- Combined single-check `abelConvAt` bound on `Fin 7`. -/
theorem abelConvAt_le_fin7_fast {u v w : Fin 7 → ℝ}
    (h : min 1 (v 0 + u 0 * (1 - v 0)) ≤ w 0
      ∧ min 1 (v 1 + u 0 * (v 0 - v 1) + u 1 * (1 - v 0)) ≤ w 1
      ∧ min 1 (v 2 + (u 0 * (v 1 - v 2) + u 1 * (v 0 - v 1)) + u 2 * (1 - v 0)) ≤ w 2
      ∧ min 1 (v 3 + (u 0 * (v 2 - v 3) + u 1 * (v 1 - v 2) + u 2 * (v 0 - v 1))
          + u 3 * (1 - v 0)) ≤ w 3
      ∧ min 1 (v 4 + (u 0 * (v 3 - v 4) + u 1 * (v 2 - v 3) + u 2 * (v 1 - v 2)
          + u 3 * (v 0 - v 1)) + u 4 * (1 - v 0)) ≤ w 4
      ∧ min 1 (v 5 + (u 0 * (v 4 - v 5) + u 1 * (v 3 - v 4) + u 2 * (v 2 - v 3)
          + u 3 * (v 1 - v 2) + u 4 * (v 0 - v 1)) + u 5 * (1 - v 0)) ≤ w 5
      ∧ min 1 (v 6 + (u 0 * (v 5 - v 6) + u 1 * (v 4 - v 5) + u 2 * (v 3 - v 4)
          + u 3 * (v 2 - v 3) + u 4 * (v 1 - v 2) + u 5 * (v 0 - v 1))
          + u 6 * (1 - v 0)) ≤ w 6) :
    ∀ k : Fin 7, abelConvAt u v k ≤ w k :=
  abelConvAt_le_fin7 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

/-- Combined single-check 1-phase `ep_longer1_le` certificate. -/
theorem ep_longer1_le_fast {e : TwoPhaseEpisodes} (hv : e.Valid) (hw : e.weight = 1)
    {s u₁ ut b : ℝ}
    (h : 0 ≤ s ∧ 1 ≤ u₁ * expSeries7 (e.rate₁ * s / 4) ∧ 1 ≤ ut * expSeries7 (e.tilt * s / 4)
      ∧ e.rate * (1 / e.rate₁ * u₁ ^ 4) + e.load / (1 - e.ratio) * e.ratio * ut ^ 4 ≤ b) :
    e.longer expNegQuad s ≤ b :=
  ep_longer1_le hv hw h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Combined single-check 2-phase `ep_longer2_le` certificate. -/
theorem ep_longer2_le_fast {e : TwoPhaseEpisodes} (hv : e.Valid)
    {s u₁ u₂ ut b : ℝ}
    (h : 0 ≤ s ∧ 1 ≤ u₁ * expSeries7 (e.rate₁ * s / 4) ∧ 1 ≤ u₂ * expSeries7 (e.rate₂ * s / 4)
      ∧ 1 ≤ ut * expSeries7 (e.tilt * s / 4)
      ∧ e.rate * (e.weight / e.rate₁ * u₁ ^ 4 + (1 - e.weight) / e.rate₂ * u₂ ^ 4)
          + e.load / (1 - e.ratio) * e.ratio * ut ^ 4 ≤ b) :
    e.longer expNegQuad s ≤ b :=
  ep_longer2_le hv h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end PiecewiseGridAndCerts


end Unisono.Solutions.Adaptive
