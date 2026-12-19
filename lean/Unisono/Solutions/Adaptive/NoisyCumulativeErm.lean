/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CumulativeErmBorelCantelli
public import Unisono.Solutions.Adaptive.RegimeMixCerts
public import Unisono.Solutions.Optimal.PolynomialBufferOpt
public import Unisono.Solutions.Optimal.CostDecompV2

/-!
# Noisy, Padded, and Lagged Cumulative ERM Bridge

Bridges noisy, padded, and lagged empirical cumulative ERM curves (delay estimation error `≤ δ_pad`
outside a rare bad fraction `p_bad`, plus `o(N_e)` feedback lag) into `CumulativeErmBorelCantelli`
and `RegimeMixCerts`, with zero Lipschitz and zero `L_hat ⊥ δ` assumptions.

1. **Deterministic Grid ERM Sandwiches:** `gridErmLevels_sandwich_le`, `_const_le`,
   `_popRisk_sandwich_le`, `_of_abs_le`, `_coupledObj_sandwich_le`, and
   `coupledObj_shiftCurve_const_le`.
2. **Finite-Counting Padded Helpers:** `padOption`, `padObsGood`, `subsetAvg_sandwich_of_bad`,
   `empMiss_sandwich_of_padded_counts`, `_full_`, `realCumulativeEmpMiss_padded_sandwich_of_counts`.
3. **Asymptotic Noisy / Padded Cumulative ERM on `StreamingWorld.Prior`:** `CumulativeMixSetup`,
   `NoisyEmpSandwich` (`.ofPaddedCounts`), `streaming_cumulative_grid_oneSided_ae_eventually`,
   `streaming_noisy_cumulative_erm_ae_limsup_le`, `_lintegral_limsup_le`, and exact padded
   specializations (`G_lo = G`, `G_hi j = G j - 2 * δ_pad`).
4. **Long-Run `expectedCost` & `RegimeMixCert` Wrappers:** `NoisyErmCostHyp`,
   `expectedCost_le_of_noisy_cumulative_erm`, `expectedCost_le_of_padded_cumulative_erm_const`,
   and one-line `RegimeMixCert` instantiations covering all six deployments.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec (World Time Weights)
open Unisono.Spec.StreamingWorld (Told Member Draw Prior
  measurable_draw_split measurable_draw_hostPaused measurable_draw_linkPaused
  measurable_draw_outage measurable_draw_mediumStorm measurable_draw_channelStorm
  measurable_draw_stormLoss measurable_draw_txJitterCount measurable_draw_txJitterLevel
  measurable_draw_jitterCount measurable_draw_jitterLevel measurable_draw_rxJitterCount
  measurable_draw_rxJitterLevel measurable_draw_pktJitter measurable_draw_dropped)
open Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Regimes

/-! ## Section 1: Deterministic Grid ERM Sandwich Lemmas -/

section DeterministicSandwich
variable {R K : ℕ}

/-- Coupled objective at grid indices `idx` with per-grid-point delay-cost table `q`. -/
def gridIdxObj (cw : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (q : Fin R → Fin (K + 1) → ℝ) (idx : Fin R → Fin (K + 1)) : ℝ :=
  (cw.sync : ℝ) * varFin (fun r => G (idx r))
    + (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty cw L_tgt (G (idx r)) + q r (idx r))

/-- Reference centre-pinned grid objective for a grid-indexed delay-cost table `q`. -/
def gridIdxObjRef (cw : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (q : Fin R → Fin (K + 1) → ℝ) (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, ((cw.sync : ℝ) * (G (j_ref r) - G m_ref) ^ 2
    + levelPenalty cw L_tgt (G (j_ref r)) + q r (j_ref r))

/-- Horizontal shift of a delay-cost curve: `shiftCurve δ D r x = D r (x - δ)`. -/
def shiftCurve (δ : ℝ) (D : Fin R → ℝ → ℝ) : Fin R → ℝ → ℝ := fun r x => D r (x - δ)

theorem gridIdxObj_eq_coupledObj (cw : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D : Fin R → ℝ → ℝ) (idx : Fin R → Fin (K + 1)) :
    gridIdxObj cw L_tgt G (fun r j => D r (G j)) idx
      = coupledObj R cw L_tgt D (fun r => G (idx r)) := rfl

theorem gridIdxObjRef_eq_gridObjRef (cw : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D : Fin R → ℝ → ℝ) (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    gridIdxObjRef cw L_tgt G (fun r j => D r (G j)) m_ref j_ref
      = gridObjRef cw L_tgt G D m_ref j_ref := rfl

theorem gridIdxObjRef_const_eq (cw : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (q : Fin R → Fin (K + 1) → ℝ) (j₀ : Fin (K + 1)) :
    gridIdxObjRef cw L_tgt G q j₀ (fun _ => j₀) = gridIdxObj cw L_tgt G q (fun _ => j₀) := by
  unfold gridIdxObjRef gridIdxObj
  rw [varFin_eq_zero_of_const (fun _ _ => rfl), mul_zero, zero_add]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

theorem gridIdxObjRef_nonneg (cw : Weights) (L_tgt : ℝ) {G : Fin (K + 1) → ℝ}
    (hG0 : ∀ j, 0 ≤ G j) {q : Fin R → Fin (K + 1) → ℝ} (hq0 : ∀ r j, 0 ≤ q r j)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    0 ≤ gridIdxObjRef cw L_tgt G q m_ref j_ref := by
  unfold gridIdxObjRef levelPenalty
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg R)) (Finset.sum_nonneg fun r _ =>
    add_nonneg (add_nonneg (mul_nonneg cw.sync.coe_nonneg (sq_nonneg _))
      (add_nonneg (mul_nonneg cw.latency.coe_nonneg (hG0 _))
        (mul_nonneg cw.tracking.coe_nonneg (sq_nonneg _)))) (hq0 r _))

private theorem avg_gridErmCost_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {w_d Δ : ℝ} (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ) (p₁ p₂ : Fin R → Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) (idx : Fin R → Fin (K + 1)) (h : ∀ r, p₁ r (idx r) - p₂ r (idx r) ≤ Δ) :
    (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost cw L_tgt w_d G p₁ r m (idx r)
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost cw L_tgt w_d G p₂ r m (idx r) + w_d * Δ := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsum : ∑ r : Fin R, gridErmCost cw L_tgt w_d G p₁ r m (idx r)
      ≤ ∑ r : Fin R, (gridErmCost cw L_tgt w_d G p₂ r m (idx r) + w_d * Δ) :=
    Finset.sum_le_sum fun r _ => by
      unfold gridErmCost; linarith [mul_le_mul_of_nonneg_left (h r) hw]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hRpos.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul] at hmul; exact hmul

/-- **Deterministic grid ERM sandwich lemma:** if `emp_lo - Δ ≤ emp_hat` everywhere and
`emp_hat ≤ emp_hi + Δ` at `j_ref`, then `gridErmIdx ... emp_hat` achieves
`gridIdxObj (w_d * emp_lo) ≤ gridIdxObjRef (w_d * emp_hi) m_ref j_ref + 2 * w_d * Δ`. -/
theorem gridErmLevels_sandwich_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {w_d Δ : ℝ} (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ)
    (emp_lo emp_hat emp_hi : Fin R → Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (hlo : ∀ r j, emp_lo r j - Δ ≤ emp_hat r j)
    (hhi : ∀ r, emp_hat r (j_ref r) ≤ emp_hi r (j_ref r) + Δ) :
    gridIdxObj cw L_tgt G (fun r j => w_d * emp_lo r j) (gridErmIdx cw L_tgt w_d G emp_hat)
      ≤ gridIdxObjRef cw L_tgt G (fun r j => w_d * emp_hi r j) m_ref j_ref + 2 * w_d * Δ := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set jg := gridErmIdx cw L_tgt w_d G emp_hat
  set m_hat := bestCentreIdx (gridErmCost cw L_tgt w_d G emp_hat)
  have h1 : gridIdxObj cw L_tgt G (fun r j => w_d * emp_lo r j) jg
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost cw L_tgt w_d G emp_lo r m_hat (jg r) := by
    unfold gridIdxObj gridErmCost
    have hsync := mul_le_mul_of_nonneg_left (varFin_le_meanSq (fun r => G (jg r)) (G m_hat))
      cw.sync.coe_nonneg
    have hexp : (R : ℝ)⁻¹ * ∑ r : Fin R, ((cw.sync : ℝ) * (G (jg r) - G m_hat) ^ 2
          + levelPenalty cw L_tgt (G (jg r)) + w_d * emp_lo r (jg r))
        = (cw.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r : Fin R, (G (jg r) - G m_hat) ^ 2)
          + (R : ℝ)⁻¹ * ∑ r : Fin R,
            (levelPenalty cw L_tgt (G (jg r)) + w_d * emp_lo r (jg r)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]; ring
    linarith
  have h2 := avg_gridErmCost_le hR cw L_tgt (Δ := Δ) hw G emp_lo emp_hat m_hat jg
    fun r => by linarith [hlo r (jg r)]
  have h3 : (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost cw L_tgt w_d G emp_hat r m_hat (jg r)
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, gridErmCost cw L_tgt w_d G emp_hat r m_ref (j_ref r) :=
    mul_le_mul_of_nonneg_left (coupledIdx_le (gridErmCost cw L_tgt w_d G emp_hat) m_ref j_ref)
      (inv_nonneg.2 hRpos.le)
  have h4 := avg_gridErmCost_le hR cw L_tgt (Δ := Δ) hw G emp_hat emp_hi m_ref j_ref
    fun r => by linarith [hhi r]
  change _ ≤ gridIdxObjRef cw L_tgt G (fun r j => w_d * emp_hi r j) m_ref j_ref + w_d * Δ at h4
  linarith

/-- Constant-reference (`j_ref = fun _ => j₀`) and population-risk grid ERM sandwiches. -/
theorem gridErmLevels_sandwich_const_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {w_d Δ : ℝ} (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ)
    (emp_lo emp_hat emp_hi : Fin R → Fin (K + 1) → ℝ) (j₀ : Fin (K + 1))
    (hlo : ∀ r j, emp_lo r j - Δ ≤ emp_hat r j) (hhi : ∀ r, emp_hat r j₀ ≤ emp_hi r j₀ + Δ) :
    gridIdxObj cw L_tgt G (fun r j => w_d * emp_lo r j) (gridErmIdx cw L_tgt w_d G emp_hat)
      ≤ gridIdxObj cw L_tgt G (fun r j => w_d * emp_hi r j) (fun _ => j₀) + 2 * w_d * Δ := by
  rw [← gridIdxObjRef_const_eq]
  exact gridErmLevels_sandwich_le hR cw L_tgt hw G emp_lo emp_hat emp_hi j₀ (fun _ => j₀) hlo hhi

theorem gridErmLevels_popRisk_sandwich_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {w_d Δ ε_e : ℝ} (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ)
    (emp_lo emp_hat emp_hi D_lo D_hi : Fin R → Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (hlo_emp : ∀ r j, emp_lo r j - Δ ≤ emp_hat r j)
    (hhi_emp : ∀ r, emp_hat r (j_ref r) ≤ emp_hi r (j_ref r) + Δ)
    (hlo_pop : ∀ r j, D_lo r j - emp_lo r j ≤ ε_e)
    (hhi_pop : ∀ r, emp_hi r (j_ref r) - D_hi r (j_ref r) ≤ ε_e) :
    gridIdxObj cw L_tgt G (fun r j => w_d * D_lo r j) (gridErmIdx cw L_tgt w_d G emp_hat)
      ≤ gridIdxObjRef cw L_tgt G (fun r j => w_d * D_hi r j) m_ref j_ref + 2 * w_d * (Δ + ε_e) :=
  gridErmLevels_sandwich_le hR cw L_tgt hw G D_lo emp_hat D_hi m_ref j_ref
    (fun r j => by linarith [hlo_emp r j, hlo_pop r j])
    (fun r => by linarith [hhi_emp r, hhi_pop r])

theorem gridErmLevels_popRisk_sandwich_of_abs_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {w_d Δ ε_e : ℝ} (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ)
    (emp_lo emp_hat emp_hi D_lo D_hi : Fin R → Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (hlo_emp : ∀ r j, emp_lo r j - Δ ≤ emp_hat r j) (hhi_emp : ∀ r j, emp_hat r j ≤ emp_hi r j + Δ)
    (hlo_abs : ∀ r j, |emp_lo r j - D_lo r j| ≤ ε_e)
    (hhi_abs : ∀ r j, |emp_hi r j - D_hi r j| ≤ ε_e) :
    gridIdxObj cw L_tgt G (fun r j => w_d * D_lo r j) (gridErmIdx cw L_tgt w_d G emp_hat)
      ≤ gridIdxObjRef cw L_tgt G (fun r j => w_d * D_hi r j) m_ref j_ref + 2 * w_d * (Δ + ε_e) :=
  gridErmLevels_popRisk_sandwich_le hR cw L_tgt hw G emp_lo emp_hat emp_hi D_lo D_hi m_ref j_ref
    hlo_emp (fun r => hhi_emp r (j_ref r))
    (fun r j => by linarith [(abs_le.mp (hlo_abs r j)).1]) (fun r => (abs_le.mp (hhi_abs r _)).2)

theorem gridErmLevels_coupledObj_sandwich_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {w_d Δ ε_e : ℝ} (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ)
    (emp_lo emp_hat emp_hi : Fin R → Fin (K + 1) → ℝ) (p_lo p_hi : Fin R → ℝ → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (hlo_emp : ∀ r j, emp_lo r j - Δ ≤ emp_hat r j)
    (hhi_emp : ∀ r, emp_hat r (j_ref r) ≤ emp_hi r (j_ref r) + Δ)
    (hlo_pop : ∀ r j, p_lo r (G j) - emp_lo r j ≤ ε_e)
    (hhi_pop : ∀ r, emp_hi r (j_ref r) - p_hi r (G (j_ref r)) ≤ ε_e) :
    coupledObj R cw L_tgt (fun r x => w_d * p_lo r x) (gridErmLevels cw L_tgt w_d G emp_hat)
      ≤ gridObjRef cw L_tgt G (fun r x => w_d * p_hi r x) m_ref j_ref + 2 * w_d * (Δ + ε_e) :=
  gridErmLevels_popRisk_sandwich_le hR cw L_tgt hw G emp_lo emp_hat emp_hi
    (fun r j => p_lo r (G j)) (fun r j => p_hi r (G j)) m_ref j_ref hlo_emp hhi_emp hlo_pop hhi_pop

/-- Zero-Lipschitz constant-level shift bound for antitone `D r` with `L_ref ≤ x - δ`. -/
theorem coupledObj_shiftCurve_const_le (hR : 0 < R) (cw : Weights) (L_tgt : ℝ)
    {D : Fin R → ℝ → ℝ} (hanti : ∀ r, Antitone (D r)) {x δ L_ref : ℝ} (hle : L_ref ≤ x - δ) :
    coupledObj R cw L_tgt (shiftCurve δ D) (fun _ => x)
      ≤ coupledObj R cw L_tgt D (fun _ => L_ref)
        + (levelPenalty cw L_tgt x - levelPenalty cw L_tgt L_ref) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  unfold coupledObj shiftCurve
  rw [varFin_eq_zero_of_const (fun _ _ => rfl), varFin_eq_zero_of_const (fun _ _ => rfl),
    mul_zero, zero_add, zero_add, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hRpos.ne', one_mul]
  have hsum : ∑ r : Fin R, D r (x - δ) ≤ ∑ r : Fin R, D r L_ref :=
    Finset.sum_le_sum fun r _ => hanti r hle
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hRpos.le)]

end DeterministicSandwich

/-! ## Section 2: Finite-Counting Padded Observation Helpers -/

section PaddedCounting

/-- Add conservative pad `δ_pad` to recovered delays; leave `none` (unrecovered) late. -/
def padOption (δ_pad : ℝ) : Option ℝ → Option ℝ
  | none => none
  | some d => some (d + δ_pad)

/-- Recorded `(o_true, o_hat)` is `δ_pad`-good iff unrecovered matches and
`|d_hat - d_true| ≤ δ_pad`. -/
def padObsGood (δ_pad : ℝ) : Option ℝ → Option ℝ → Prop
  | none, none => True
  | some d_true, some d_hat => |d_hat - d_true| ≤ δ_pad
  | _, _ => False

theorem blockLateReal_padOption_sandwich {δ_pad : ℝ} {o_true o_hat : Option ℝ}
    (hgood : padObsGood δ_pad o_true o_hat) (x : ℝ) :
    blockLateReal x o_true ≤ blockLateReal x (padOption δ_pad o_hat)
      ∧ blockLateReal x (padOption δ_pad o_hat) ≤ blockLateReal (x - 2 * δ_pad) o_true := by
  cases o_true <;> cases o_hat
  · simp [blockLateReal, padOption]
  · exact False.elim hgood
  · exact False.elim hgood
  · have ⟨h1, h2⟩ := abs_le.mp hgood
    simp only [blockLateReal, padOption]; constructor <;> (split_ifs <;> linarith)

private theorem sum_sub_le_card_bad {ι : Type*} [DecidableEq ι] (S bad : Finset ι)
    (hsub : bad ⊆ S) {u v : ι → ℝ} (hu : ∀ k ∈ S, u k ≤ 1) (hv : ∀ k ∈ S, 0 ≤ v k)
    (hgood : ∀ k ∈ S, k ∉ bad → u k ≤ v k) : ∑ k ∈ S, u k - ∑ k ∈ S, v k ≤ (bad.card : ℝ) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hsub]
  have h1 : ∑ k ∈ S \ bad, (u k - v k) ≤ 0 := Finset.sum_nonpos fun k hk => by
    have hm := Finset.mem_sdiff.mp hk; linarith [hgood k hm.1 hm.2]
  have h2 : ∑ k ∈ bad, (u k - v k) ≤ (bad.card : ℝ) :=
    (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k hk => by
      linarith [hu k (hsub hk), hv k (hsub hk)]).trans (by simp)
  linarith

/-- Core `[0, 1]` indicator-average counting sandwich over a recorded subset `S ⊆ Fin N` (`S.card`
denominator, matching `SpeakerStats.empMissRate` under in-flight feedback lag). -/
theorem subsetAvg_sandwich_of_bad {N N_miss N_bad : ℕ} (hN : 0 < N)
    (S bad : Finset (Fin N)) (hS : 0 < S.card) (hbad_sub : bad ⊆ S)
    (hmiss : N - N_miss ≤ S.card) (hbad : bad.card ≤ N_bad)
    {a b c : Fin N → ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k ∈ S, b k ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ k, c k ∈ Set.Icc (0 : ℝ) 1)
    (hgood : ∀ k ∈ S, k ∉ bad → a k ≤ b k ∧ b k ≤ c k) :
    (N : ℝ)⁻¹ * (∑ k : Fin N, a k) - ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ)
        ≤ (S.card : ℝ)⁻¹ * (∑ k ∈ S, b k)
      ∧ (S.card : ℝ)⁻¹ * (∑ k ∈ S, b k)
        ≤ (N : ℝ)⁻¹ * (∑ k : Fin N, c k) + ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hSleN : S.card ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hU_card : (Finset.univ \ S).card = N - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hU_le : ((Finset.univ \ S).card : ℝ) ≤ (N_miss : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
  have hbad_le : (bad.card : ℝ) ≤ (N_bad : ℝ) := by exact_mod_cast hbad
  have hsb_nn : 0 ≤ ∑ k ∈ S, b k := Finset.sum_nonneg fun k hk => (hb k hk).1
  have hsb_le : ∑ k ∈ S, b k ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun k hk => (hb k hk).2).trans (by simp)
  have hinv_le : (N : ℝ)⁻¹ ≤ (S.card : ℝ)⁻¹ := inv_anti₀ hSpos (by exact_mod_cast hSleN)
  have hdiv : (N : ℝ)⁻¹ * ((bad.card : ℝ) + ((Finset.univ \ S).card : ℝ))
      ≤ ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)
  constructor
  · have hsplit : ∑ k : Fin N, a k = ∑ k ∈ S, a k + ∑ k ∈ Finset.univ \ S, a k := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hU_sum : ∑ k ∈ Finset.univ \ S, a k ≤ ((Finset.univ \ S).card : ℝ) :=
      (Finset.sum_le_sum fun k _ => (ha k).2).trans (by simp)
    have hS_ab := sum_sub_le_card_bad S bad hbad_sub (fun k _ => (ha k).2) (fun k hk => (hb k hk).1)
      fun k hk hnb => (hgood k hk hnb).1
    have hmul := mul_le_mul_of_nonneg_left (show ∑ k : Fin N, a k
      ≤ ∑ k ∈ S, b k + ((bad.card : ℝ) + ((Finset.univ \ S).card : ℝ)) by linarith)
      (inv_nonneg.2 hNpos.le)
    linarith [mul_le_mul_of_nonneg_right hinv_le hsb_nn]
  · have hS_bc := sum_sub_le_card_bad S bad hbad_sub (fun k hk => (hb k hk).2) (fun k _ => (hc k).1)
      fun k hk hnb => (hgood k hk hnb).2
    have hSc : ∑ k ∈ S, c k ≤ ∑ k : Fin N, c k := Finset.sum_le_univ_sum_of_nonneg fun k => (hc k).1
    have hgap : ((S.card : ℝ)⁻¹ - (N : ℝ)⁻¹) * ∑ k ∈ S, b k
        ≤ (N : ℝ)⁻¹ * ((Finset.univ \ S).card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsb_le (sub_nonneg.2 hinv_le)
      have h2 : ((S.card : ℝ)⁻¹ - (N : ℝ)⁻¹) * (S.card : ℝ)
          = (N : ℝ)⁻¹ * ((Finset.univ \ S).card : ℝ) := by
        rw [hU_card, Nat.cast_sub hSleN]; field_simp [hSpos.ne', hNpos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left (show ∑ k ∈ S, b k ≤ ∑ k : Fin N, c k + (bad.card : ℝ)
      by linarith) (inv_nonneg.2 hNpos.le)
    linarith

/-- **Elementary finite-counting lemma (`empMiss_sandwich_of_padded_counts`):**
at least `N - N_miss` recorded blocks (`0 < S.card`) with at most `N_bad` failing `padObsGood δ_pad`
sandwiches the padded empirical miss rate in
`[empMiss_true(x) - (N_miss + N_bad)/N, empMiss_true(x - 2*δ_pad) + (N_miss + N_bad)/N]`. -/
theorem empMiss_sandwich_of_padded_counts {N N_miss N_bad : ℕ} (hN : 0 < N) (δ_pad : ℝ)
    (obs_true obs_hat : Fin N → Option ℝ) (S bad : Finset (Fin N))
    (hS : 0 < S.card) (hbad_sub : bad ⊆ S) (hmiss : N - N_miss ≤ S.card) (hbad : bad.card ≤ N_bad)
    (hgood : ∀ k ∈ S, k ∉ bad → padObsGood δ_pad (obs_true k) (obs_hat k)) (x : ℝ) :
    (N : ℝ)⁻¹ * (∑ k : Fin N, blockLateReal x (obs_true k))
          - ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ)
        ≤ (S.card : ℝ)⁻¹ * (∑ k ∈ S, blockLateReal x (padOption δ_pad (obs_hat k)))
      ∧ (S.card : ℝ)⁻¹ * (∑ k ∈ S, blockLateReal x (padOption δ_pad (obs_hat k)))
        ≤ (N : ℝ)⁻¹ * (∑ k : Fin N, blockLateReal (x - 2 * δ_pad) (obs_true k))
          + ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ) :=
  subsetAvg_sandwich_of_bad hN S bad hS hbad_sub hmiss hbad
    (fun _ => blockLateReal_mem_Icc _ _) (fun _ _ => blockLateReal_mem_Icc _ _)
    (fun _ => blockLateReal_mem_Icc _ _)
    (fun k hk hnb => blockLateReal_padOption_sandwich (hgood k hk hnb) x)

/-- Full-`N` counterpart and direct `realCumulativeEmpMiss` plug-in. -/
theorem empMiss_full_sandwich_of_padded_counts {N N_miss N_bad : ℕ} (hN : 0 < N) (δ_pad : ℝ)
    (obs_true obs_hat : Fin N → Option ℝ) (S bad : Finset (Fin N))
    (hmiss : N - N_miss ≤ S.card) (hbad : bad.card ≤ N_bad)
    (hgood : ∀ k ∈ S, k ∉ bad → padObsGood δ_pad (obs_true k) (obs_hat k)) (x : ℝ) :
    (N : ℝ)⁻¹ * (∑ k : Fin N, blockLateReal x (obs_true k))
          - ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ)
        ≤ (N : ℝ)⁻¹ * (∑ k : Fin N, blockLateReal x (padOption δ_pad (obs_hat k)))
      ∧ (N : ℝ)⁻¹ * (∑ k : Fin N, blockLateReal x (padOption δ_pad (obs_hat k)))
        ≤ (N : ℝ)⁻¹ * (∑ k : Fin N, blockLateReal (x - 2 * δ_pad) (obs_true k))
          + ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ) := by
  have hU : (Finset.univ \ S).card ≤ N_miss := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    omega
  have h := subsetAvg_sandwich_of_bad (N_miss := 0) (N_bad := N_miss + N_bad) hN
    Finset.univ (bad ∪ (Finset.univ \ S)) (by simpa using hN) (Finset.subset_univ _)
    (by simp) ((Finset.card_union_le _ _).trans (by omega))
    (fun _ => blockLateReal_mem_Icc _ _) (fun _ _ => blockLateReal_mem_Icc _ _)
    (fun _ => blockLateReal_mem_Icc _ _) fun k _ hk => by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
        not_not] at hk
      exact blockLateReal_padOption_sandwich (hgood k hk.2 hk.1) x
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_zero, zero_add, Nat.cast_add] using h

theorem realCumulativeEmpMiss_padded_sandwich_of_counts {H : Type} {R K N M_pkt N_miss N_bad : ℕ}
    {m : Told H R} (f : Member m) (st : CumulativeStream R M_pkt) (G : Fin (K + 1) → ℝ)
    (d : Draw H R) (L_cap : ℝ) (hN : 0 < N) (δ_pad : ℝ)
    (obs_hat : Fin R → Fin N → Option ℝ) (S bad : Fin R → Finset (Fin N))
    (hS : ∀ r, 0 < (S r).card) (hbad_sub : ∀ r, bad r ⊆ S r)
    (hmiss : ∀ r, N - N_miss ≤ (S r).card) (hbad : ∀ r, (bad r).card ≤ N_bad)
    (hgood : ∀ r, ∀ k ∈ S r, k ∉ bad r → padObsGood δ_pad
      (trueBlockObs f (st.prefixSchedule N) (speakerSplitDelay f d) d r k L_cap) (obs_hat r k))
    (r : Fin R) (j : Fin (K + 1)) :
    realCumulativeEmpMiss f st G d L_cap N r j - ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ)
        ≤ ((S r).card : ℝ)⁻¹ * (∑ k ∈ S r, blockLateReal (G j) (padOption δ_pad (obs_hat r k)))
      ∧ ((S r).card : ℝ)⁻¹ * (∑ k ∈ S r, blockLateReal (G j) (padOption δ_pad (obs_hat r k)))
        ≤ realCumulativeEmpMiss f st (fun i => G i - 2 * δ_pad) d L_cap N r j
          + ((N_miss : ℝ) + (N_bad : ℝ)) / (N : ℝ) :=
  empMiss_sandwich_of_padded_counts hN δ_pad
    (fun k => trueBlockObs f (st.prefixSchedule N) (speakerSplitDelay f d) d r k L_cap)
    (obs_hat r) (S r) (bad r) (hS r) (hbad_sub r) (hmiss r) (hbad r) (hgood r) (G j)

end PaddedCounting

/-! ## Section 3: Asymptotic Noisy / Padded Cumulative ERM on `StreamingWorld.Prior` -/

section AsymptoticNoisyErm

private theorem noisy_measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {g : β × γ → δ}
    {f₁ : α → β} {f₂ : α → γ} (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun a => g (f₁ a, f₂ a) := hg.comp (hf₁.prodMk hf₂)

private theorem noisy_measurable_valueAfter :
    Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

private theorem noisy_measurable_evalRedrawnM_comp {α : Type*} [MeasurableSpace α]
    {c : α → Time → ℝ} {l : α → ℤ → ℝ} {t : α → Time}
    (hc : Measurable c) (hl : Measurable l) (ht : Measurable t) :
    Measurable fun a => evalRedrawnM (c a) (l a) (t a) :=
  (measurable_from_prod_countable_left (f := fun (q : (ℤ → ℝ) × ℤ) => q.1 q.2)
    fun z => measurable_pi_apply z).comp (hl.prodMk (Int.measurable_floor.comp
      (noisy_measurable_comp_prod noisy_measurable_valueAfter hc ht)))

private theorem noisy_measurable_trueCapDeliveryM_pair {H : Type} {R : ℕ} {m : Told H R}
    (f : Member m) (c_ch : ℝ) (i j : H) (s_blk s : Time) (q : ℕ) (L_cap : ℝ) :
    Measurable fun p : ℝ × Draw H R => trueCapDeliveryM f p.1 c_ch p.2 i j s_blk s q L_cap := by
  classical
  have hbm : ∀ {g : ℝ × Draw H R → Time → ℝ} {t : ℝ × Draw H R → Time},
      Measurable g → Measurable t → Measurable fun p => backlogM (g p) (t p) := fun hg ht =>
    noisy_measurable_comp_prod measurable_backlogM hg ht
  have p1 : ∀ {β : Type} [MeasurableSpace β] {g : Draw H R → H → β}, Measurable g → ∀ k,
      Measurable fun p : ℝ × Draw H R => g p.2 k := fun hg k =>
    ((measurable_pi_apply k).comp hg).comp measurable_snd
  have p2 : ∀ {β : Type} [MeasurableSpace β] {g : Draw H R → H → H → β}, Measurable g →
      Measurable fun p : ℝ × Draw H R => g p.2 i j := fun hg =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg)).comp measurable_snd
  have p3 : ∀ {β : Type} [MeasurableSpace β] {g : Draw H R → H → H → ℕ → β}, Measurable g →
      Measurable fun p : ℝ × Draw H R => g p.2 i j q := fun hg =>
    ((measurable_pi_apply q).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp hg))).comp measurable_snd
  let lv : ℝ × Draw H R → Time := fun p => s + backlogM (p.2.hostPaused i) s
  have hlv : Measurable lv :=
    measurable_const.add (hbm (p1 measurable_draw_hostPaused i) measurable_const)
  let rel : ℝ × Draw H R → Time := fun p => lv p + backlogM (p.2.linkPaused i j) (lv p)
  have hrel : Measurable rel := hlv.add (hbm (p2 measurable_draw_linkPaused) hlv)
  let sb : ℝ × Draw H R → ℝ := fun p => backlogM (p.2.mediumStorm i) (lv p)
  have hsb : Measurable sb := hbm (p1 measurable_draw_mediumStorm i) hlv
  let chb : ℝ × Draw H R → ℝ := fun p => backlogM p.2.channelStorm (lv p + c_ch)
  have hchb : Measurable chb :=
    hbm (measurable_draw_channelStorm.comp measurable_snd) (hlv.add measurable_const)
  let jS : ℝ × Draw H R → ℝ := fun p => 1 + (if 0 < sb p then f.stormJitterFactor i j else 0)
    + (if 0 < chb p then f.channelJitterFactor i j else 0)
  have hjS : Measurable jS :=
    (measurable_const.add (Measurable.ite (measurableSet_lt measurable_const hsb)
      measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const)
  let arr : ℝ × Draw H R → Time := fun p =>
    rel p + f.stormCoupling i j * sb p + f.channelCoupling i j * chb p
      + evalRedrawnM (p.2.txJitterCount i) (p.2.txJitterLevel i) (lv p) + p.1
      + jS p * evalRedrawnM (p.2.jitterCount i j) (p.2.jitterLevel i j) (rel p)
      + p.2.pktJitter i j q
  have harr : Measurable arr := ((((((hrel.add (hsb.const_mul _)).add (hchb.const_mul _)).add
    (noisy_measurable_evalRedrawnM_comp (p1 measurable_draw_txJitterCount i)
      (p1 measurable_draw_txJitterLevel i) hlv)).add measurable_fst).add
    (hjS.mul (noisy_measurable_evalRedrawnM_comp (p2 measurable_draw_jitterCount)
      (p2 measurable_draw_jitterLevel) hrel))).add (p3 measurable_draw_pktJitter))
  let rch : ℝ × Draw H R → Time := fun p =>
    arr p + evalRedrawnM (p.2.rxJitterCount j) (p.2.rxJitterLevel j) (arr p)
  have hrch : Measurable rch := harr.add (noisy_measurable_evalRedrawnM_comp
    (p1 measurable_draw_rxJitterCount j) (p1 measurable_draw_rxJitterLevel j) harr)
  let obs : ℝ × Draw H R → Time := fun p => rch p + backlogM (p.2.hostPaused j) (rch p)
  have hobs : Measurable obs := hrch.add (hbm (p1 measurable_draw_hostPaused j) hrch)
  have hcond : MeasurableSet {p : ℝ × Draw H R | (0 < backlogM (p.2.outage i j) (rel p)
      ∨ (p.2.dropped i j q = true ∨ ((0 < sb p ∨ 0 < chb p)
        ∧ 0 < backlogM (p.2.stormLoss i j) (lv p)))) ∨ s_blk + L_cap ≤ obs p} :=
    ((measurableSet_lt measurable_const (hbm (p2 measurable_draw_outage) hrel)).union
      ((measurableSet_eq_fun (p3 measurable_draw_dropped) measurable_const).union
        (((measurableSet_lt measurable_const hsb).union
          (measurableSet_lt measurable_const hchb)).inter
          (measurableSet_lt measurable_const (hbm (p2 measurable_draw_stormLoss) hlv))))).union
      (measurableSet_le measurable_const hobs)
  unfold trueCapDeliveryM
  exact Measurable.ite hcond measurable_const
    (Unisono.Spec.StreamingWorld.RunMeasurable.measurable_some.comp (hobs.sub measurable_const))

/-- Public integrability of split-conditioned stationary block miss probability at any `x : ℝ`. -/
theorem integrable_condStationaryBlockMissAt {H : Type} [DecidableEq H] [Countable H]
    {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (r : Fin R) (x : ℝ) :
    Integrable (fun ω =>
      condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff decode L_cap r x) P := by
  have _ := hD.prob
  have hsp_ae : AEMeasurable (fun ω => speakerSplitDelay f (D ω)) P :=
    (measurable_pi_iff.mpr fun r' => (((measurable_pi_apply (m.host r')).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul_const _)).comp_aemeasurable
      hD.aemeasurable
  let F : (Fin R → ℝ) × Draw H R → ℝ := fun q => blockLateReal x (decode fun u =>
    trueCapDeliveryM f (q.1 r) (senderChannelOffset f) q.2
      m.sender (m.host r) 0 (pktOff r u) u.val L_cap)
  have hFm : Measurable F := (measurable_blockLateReal x).comp (hdec.comp (measurable_pi_iff.mpr
    fun u => noisy_measurable_comp_prod
      (noisy_measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
        0 (pktOff r u) u.val L_cap) ((measurable_pi_apply r).comp measurable_fst) measurable_snd))
  have hcm : Measurable fun c : Fin R → ℝ =>
      condStationaryBlockMissAt P D f c pktOff decode L_cap r x := by
    rw [show (fun c : Fin R → ℝ => condStationaryBlockMissAt P D f c pktOff decode L_cap r x)
      = fun c => ∫ d, F (c, d) ∂(P.map D) from funext fun c =>
        (integral_map hD.aemeasurable
          (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm]
    exact hFm.stronglyMeasurable.integral_prod_right'.measurable
  exact (integrable_const (1 : ℝ)).mono' (hcm.comp_aemeasurable hsp_ae).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      have hI := condStationaryBlockMissAt_mem_Icc hD (speakerSplitDelay f (D ω)) pktOff hdec
        L_cap r x
      rw [Real.norm_of_nonneg hI.1]; exact hI.2)

/-- Public integrability and exact expectation identity for `gridIdxObjRef` on arbitrary `G_hi`. -/
theorem integrable_and_integral_gridIdxObjRef {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (cw : Weights) (L_tgt w_d : ℝ)
    (G G_hi : Fin (K + 1) → ℝ) (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    let q_hi := fun ω r j => w_d * condStationaryBlockMissAt P D f
      (speakerSplitDelay f (D ω)) pktOff decode L_cap r (G_hi j)
    let q_hi_stat := fun r j => w_d * stationaryBlockMissAt P D f pktOff decode L_cap r (G_hi j)
    Integrable (fun ω => gridIdxObjRef cw L_tgt G (q_hi ω) m_ref j_ref) P
      ∧ ∫ ω, gridIdxObjRef cw L_tgt G (q_hi ω) m_ref j_ref ∂P
          = gridIdxObjRef cw L_tgt G q_hi_stat m_ref j_ref := by
  have _ := hD.prob
  intro q_hi q_hi_stat
  have hq_int : ∀ r, Integrable (fun ω => q_hi ω r (j_ref r)) P := fun r =>
    (integrable_condStationaryBlockMissAt hD pktOff hdec L_cap r (G_hi (j_ref r))).const_mul w_d
  have href_eq : (fun ω => gridIdxObjRef cw L_tgt G (q_hi ω) m_ref j_ref)
      = fun ω => gridIdxObjRef cw L_tgt G (fun _ _ => 0) m_ref j_ref
          + (R : ℝ)⁻¹ * ∑ r : Fin R, q_hi ω r (j_ref r) := by
    funext ω; unfold gridIdxObjRef; simp only [add_zero, Finset.sum_add_distrib, mul_add]
  refine ⟨?_, ?_⟩
  · rw [href_eq]; exact (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun r _ => hq_int r).const_mul _)
  · rw [href_eq, integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun r _ => hq_int r).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hq_int r]
    unfold gridIdxObjRef; simp only [add_zero, Finset.sum_add_distrib, mul_add]
    congr 2; refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [q_hi, q_hi_stat]
    rw [integral_const_mul,
      integral_condStationaryBlockMissAt_eq_stationary hD pktOff hdec L_cap r _]

/-- Bundles `StreamingWorld.Prior`, per-speaker link mixing certificates, regular cumulative stream
schedule, and linear sample-count growth `(e + 1) * N_0 ≤ N e ≤ C_N * (e + 2)`. -/
structure CumulativeMixSetup {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (f : Member m) (P : Measure Ω) (D : Ω → Draw H R)
    (st : CumulativeStream R M_pkt) (L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time)
    (N : ℕ → ℕ) where
  hD : Prior m f P D
  hR : 0 < R
  spec : ∀ r : Fin R, LinkMixSpec m f m.sender (m.host r)
  θ_min : ℝ
  hθ : 0 < θ_min
  hdec : ∀ r, (spec r).HasDecayRate θ_min
  δ_blk : Time
  hreg : st.Regular δ_blk L_cap pktOff
  N_0 : ℕ
  C_N : ℝ
  hN0 : 0 < N_0
  hN_lb : ∀ e, (e + 1) * N_0 ≤ N e
  hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2)

/-- Empirical sandwich hypothesis trapping `emp_hat` between `realCumulativeEmpMiss ... G_lo - Δ`
and `realCumulativeEmpMiss ... G_hi + Δ` with asymptotic error cap `Δ_lim ≥ 0`. -/
structure NoisyEmpSandwich {H : Type} {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (f : Member m) (P : Measure Ω) (D : Ω → Draw H R)
    (st : CumulativeStream R M_pkt) (L_cap : Time) (N : ℕ → ℕ)
    (G_lo G_hi : Fin (K + 1) → ℝ) (j_ref : Fin R → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ) (Δ_lim : ℝ) where
  Δ : Ω → ℕ → ℝ
  hΔ_nn : 0 ≤ Δ_lim
  hlo : ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop, ∀ r j,
    realCumulativeEmpMiss f st G_lo (D ω) L_cap (N e) r j - Δ ω e ≤ emp_hat ω e r j
  hhi : ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop, ∀ r,
    emp_hat ω e r (j_ref r)
      ≤ realCumulativeEmpMiss f st G_hi (D ω) L_cap (N e) r (j_ref r) + Δ ω e
  hΔ_lim : ∀ᵐ ω ∂P,
    Filter.limsup (fun e : ℕ => ENNReal.ofReal (Δ ω e)) atTop ≤ ENNReal.ofReal Δ_lim

/-- Build a `NoisyEmpSandwich` on `(G, G - 2 * δ_pad)` directly from Section 2 padded counts. -/
def NoisyEmpSandwich.ofPaddedCounts {H : Type} {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (f : Member m) (P : Measure Ω) (D : Ω → Draw H R)
    (st : CumulativeStream R M_pkt) (L_cap : Time) (N : ℕ → ℕ) (hN : ∀ e, 0 < N e)
    (G : Fin (K + 1) → ℝ) (δ_pad : ℝ) (j_ref : Fin R → Fin (K + 1))
    (obs_hat : Ω → ∀ e, Fin R → Fin (N e) → Option ℝ)
    (S bad : Ω → ∀ e, Fin R → Finset (Fin (N e))) (N_miss N_bad : Ω → ℕ → ℕ)
    {Δ_lim : ℝ} (hΔ_nn : 0 ≤ Δ_lim)
    (hcnt : ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      (∀ r, 0 < (S ω e r).card) ∧ (∀ r, bad ω e r ⊆ S ω e r)
      ∧ (∀ r, N e - N_miss ω e ≤ (S ω e r).card) ∧ (∀ r, (bad ω e r).card ≤ N_bad ω e)
      ∧ (∀ r, ∀ k ∈ S ω e r, k ∉ bad ω e r → padObsGood δ_pad
          (trueBlockObs f (st.prefixSchedule (N e)) (speakerSplitDelay f (D ω)) (D ω) r k L_cap)
          (obs_hat ω e r k)))
    (hlim : ∀ᵐ ω ∂P, Filter.limsup (fun e : ℕ =>
      ENNReal.ofReal (((N_miss ω e : ℝ) + (N_bad ω e : ℝ)) / (N e : ℝ))) atTop
        ≤ ENNReal.ofReal Δ_lim) :
    NoisyEmpSandwich f P D st L_cap N G (fun j => G j - 2 * δ_pad) j_ref
      (fun ω e r j => ((S ω e r).card : ℝ)⁻¹
        * ∑ k ∈ S ω e r, blockLateReal (G j) (padOption δ_pad (obs_hat ω e r k))) Δ_lim where
  Δ := fun ω e => ((N_miss ω e : ℝ) + (N_bad ω e : ℝ)) / (N e : ℝ)
  hΔ_nn := hΔ_nn
  hlo := hcnt.mono fun ω h => h.mono fun e ⟨h1, h2, h3, h4, h5⟩ r j =>
    (realCumulativeEmpMiss_padded_sandwich_of_counts f st G (D ω) L_cap (hN e) δ_pad
      (obs_hat ω e) (S ω e) (bad ω e) h1 h2 h3 h4 h5 r j).1
  hhi := hcnt.mono fun ω h => h.mono fun e ⟨h1, h2, h3, h4, h5⟩ r =>
    (realCumulativeEmpMiss_padded_sandwich_of_counts f st G (D ω) L_cap (hN e) δ_pad
      (obs_hat ω e) (S ω e) (bad ω e) h1 h2 h3 h4 h5 r (j_ref r)).2
  hΔ_lim := hlim

/-- Transparent shorthands for split-conditioned/stationary block-miss penalties and ERM `limsup`.
-/
abbrev noisyCondMiss {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    (f : Member m) (P : Measure Ω) (D : Ω → Draw H R) (st : CumulativeStream R M_pkt)
    (L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time) (w_d : ℝ) (ω : Ω) (r : Fin R) (x : ℝ) : ℝ :=
  w_d * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x

abbrev noisyStatMiss {H : Type} {R M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    (f : Member m) (P : Measure Ω) (D : Ω → Draw H R) (st : CumulativeStream R M_pkt)
    (L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time) (w_d : ℝ) (r : Fin R) (x : ℝ) : ℝ :=
  w_d * stationaryBlockMissAt P D f pktOff st.decode L_cap r x

abbrev noisyGridLimsup {H : Type} {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    (f : Member m) (P : Measure Ω) (D : Ω → Draw H R) (st : CumulativeStream R M_pkt)
    (L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time) (cw : Weights) (L_tgt w_d : ℝ)
    (G G_lo : Fin (K + 1) → ℝ) (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ) (ω : Ω) : ℝ≥0∞ :=
  Filter.limsup (fun e : ℕ => ENNReal.ofReal
    (gridIdxObj cw L_tgt G (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω r (G_lo j))
      (gridErmIdx cw L_tgt w_d G (emp_hat ω e)))) atTop

abbrev paddedObjLimsup {H : Type} {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R}
    (f : Member m) (P : Measure Ω) (D : Ω → Draw H R) (st : CumulativeStream R M_pkt)
    (L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time) (cw : Weights) (L_tgt w_d : ℝ)
    (G : Fin (K + 1) → ℝ) (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ) (ω : Ω) : ℝ≥0∞ :=
  Filter.limsup (fun e : ℕ => ENNReal.ofReal (coupledObj R cw L_tgt
    (noisyCondMiss f P D st L_cap pktOff w_d ω) (gridErmLevels cw L_tgt w_d G (emp_hat ω e)))) atTop

private abbrev oneSidedBadSet {H : Type} {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (f : Member m) (P : Measure Ω) (D : Ω → Draw H R)
    (st : CumulativeStream R M_pkt) (pktOff : Fin R → Fin M_pkt → Time) (L_cap : Time)
    (G : Fin (K + 1) → ℝ) (j_ref : Fin R → Fin (K + 1))
    (emp : Ω → Fin R → Fin (K + 1) → ℝ) (τ : ℝ) : Set Ω :=
  {ω | (∃ r j, τ < condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode
          L_cap r (G j) - emp ω r j)
    ∨ (∃ r, τ < emp ω r (j_ref r) - condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω))
          pktOff st.decode L_cap r (G (j_ref r)))}

private theorem oneSided_event_subset_suffix {H : Type} {R K M_pkt : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {m : Told H R} (f : Member m) (P : Measure Ω) (D : Ω → Draw H R)
    (st : CumulativeStream R M_pkt) (pktOff : Fin R → Fin M_pkt → Time) (L_cap : Time)
    (G : Fin (K + 1) → ℝ) (j_ref : Fin R → Fin (K + 1)) {B N_val : ℕ} (hBN : B < N_val)
    {ε mix : ℝ} (hmix : mix ≤ ε / 3) (hpre : (B : ℝ) / (N_val : ℝ) ≤ ε / 3) :
    oneSidedBadSet f P D st pktOff L_cap G j_ref
        (fun ω => realCumulativeEmpMiss f st G (D ω) L_cap N_val) ε
      ⊆ oneSidedBadSet f P D st pktOff L_cap G j_ref (fun ω => scheduleGridEmpMiss f
          (st.suffixSchedule B N_val) G (speakerSplitDelay f (D ω)) (D ω) L_cap) (ε / 3 + mix) :=
  fun ω hω => by
    by_contra hgood
    simp only [oneSidedBadSet, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hgood
    have hstab : ∀ r j, |realCumulativeEmpMiss f st G (D ω) L_cap N_val r j
        - scheduleGridEmpMiss f (st.suffixSchedule B N_val) G (speakerSplitDelay f (D ω))
            (D ω) L_cap r j| ≤ (B : ℝ) / (N_val : ℝ) := fun r j =>
      abs_prefixAvg_sub_suffixAvg_le hBN (a := fun k => blockLateReal (G j) (st.decode fun u =>
          trueCapDeliveryM f (speakerSplitDelay f (D ω) r) (senderChannelOffset f) (D ω)
            m.sender (m.host r) (st.s_blk k) (st.sendTime r k u) (st.pktSeq r k u) L_cap))
        (fun _ => blockLateReal_mem_Icc _ _)
    rcases hω with ⟨r, j, _⟩ | ⟨r, _⟩
    · linarith [(abs_le.mp (hstab r j)).1, hgood.1 r j, hmix, hpre]
    · linarith [(abs_le.mp (hstab r (j_ref r))).2, hgood.2 r, hmix, hpre]

section NoisyLimsupTheorems

variable {H : Type} [DecidableEq H] [Countable H] {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
  {st : CumulativeStream R M_pkt} {L_cap : Time} {pktOff : Fin R → Fin M_pkt → Time}
  {N : ℕ → ℕ} {w_d Δ_lim : ℝ}

/-- **Unconditional Borel–Cantelli one-sided concentration on any grid `G : Fin (K + 1) → ℝ`**. -/
theorem streaming_cumulative_grid_oneSided_ae_eventually
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N)
    (G : Fin (K + 1) → ℝ) (j_ref : Fin R → Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      (∀ r j, condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r
          (G j) - realCumulativeEmpMiss f st G (D ω) L_cap (N e) r j ≤ ε)
      ∧ (∀ r, realCumulativeEmpMiss f st G (D ω) L_cap (N e) r (j_ref r)
          - condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r
              (G (j_ref r)) ≤ ε) := by
  have _ := hmix.hD.prob
  let E : ℕ → Set Ω := fun e => oneSidedBadSet f P D st pktOff L_cap G j_ref
    (fun ω => realCumulativeEmpMiss f st G (D ω) L_cap (N e)) ε
  suffices hsum : ∑' e : ℕ, P (E e) ≠ ⊤ by
    filter_upwards [ae_eventually_not_mem_of_summable hsum] with ω hω
    exact hω.mono fun e he => by
      simpa only [E, oneSidedBadSet, Set.mem_ofPred_eq, not_or, not_exists, not_lt] using he
  obtain ⟨C_sep, hC_sep_pos, hC_sep_dec, hC_sep_off⟩ :=
    exists_logResidue_coeff (W_off := L_cap + senderChannelOffset f) hmix.hθ hmix.hreg.δ_pos
  set W_e : ℕ → ℝ := fun e =>
    (logResidueStride C_sep e : ℝ) * hmix.δ_blk - (L_cap + senderChannelOffset f)
  obtain ⟨e₀, he₀⟩ := eventually_atTop.mp (show ∀ᶠ e : ℕ in atTop,
      2 * logResidueStride C_sep e ≤ N e ∧ epochLinkMixRate hmix.spec (W_e e) ≤ ε / 3
        ∧ (logResidueStride C_sep e : ℝ) / (N e : ℝ) ≤ ε / 3 by
    filter_upwards [eventually_two_mul_logStride_le (C_sep := C_sep) hmix.hN0 hmix.hN_lb,
      (tendsto_logStride_mixRate_zero hmix.spec hmix.hreg.δ_pos.le hmix.hdec hC_sep_dec
        hC_sep_off).eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 3)),
      (tendsto_logStride_prefixRatio_zero (C_sep := C_sep) hmix.hN0 hmix.hN_lb).eventually
        (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 3))] with e h1 h2 h3
    exact ⟨h1, h2, h3⟩)
  have hsum_mix := summable_logStride_epochMixProb hmix.spec hmix.hreg.δ_pos.le hmix.hdec hC_sep_dec
    hC_sep_off (N := fun e => N e - logResidueStride C_sep e) (C_N := hmix.C_N) fun e =>
      le_trans (by exact_mod_cast Nat.sub_le (N e) (logResidueStride C_sep e)) (hmix.hN_ub e)
  have hsum_hoeff := summable_logStride_gridHoeffding R K hC_sep_pos hmix.hN0 hmix.hN_lb
    (ε := ε / 3) (by positivity)
  let f_bd : ℕ → ℝ := fun e => (if e < e₀ then (1 : ℝ) else 0)
    + (epochMixProb hmix.spec (N e - logResidueStride C_sep e) (W_e e)
      + gridErmHoeffdingBound R K (N e - logResidueStride C_sep e)
          (logResidueParam C_sep e) (ε / 3))
  have hsum_real : Summable f_bd :=
    (summable_of_ne_finset_zero (s := Finset.range e₀) fun e he => by
      simp [Finset.mem_range.not.mp he]).add (hsum_mix.add hsum_hoeff)
  have hterm_le : ∀ e : ℕ, P (E e) ≤ ENNReal.ofReal (f_bd e) := fun e => by
    dsimp only [f_bd]; by_cases he : e < e₀
    · simp only [he, ↓reduceIte]
      exact (prob_le_one.trans_eq ENNReal.ofReal_one.symm).trans (ENNReal.ofReal_le_ofReal (by
        linarith [epochMixProb_nonneg hmix.spec (N e - logResidueStride C_sep e) (W_e e),
          gridErmHoeffdingBound_nonneg R K (N e - logResidueStride C_sep e)
            (logResidueParam C_sep e) (ε / 3)]))
    · simp only [he, ↓reduceIte, zero_add]
      obtain ⟨h2Be, hmix_e, hpre_e⟩ := he₀ e (not_lt.mp he)
      have hBpos := logResidueStride_pos hC_sep_pos e
      exact (measure_mono (oneSided_event_subset_suffix f P D st pktOff L_cap G j_ref
          (by omega) hmix_e hpre_e)).trans
        (streaming_grid_oneSided_gt_le_uncond hmix.hD (by omega) hmix.spec
          (st.suffixSchedule (logResidueStride C_sep e) (N e))
          (hmix.hreg.suffix_wellSpaced f hC_sep_pos hC_sep_off e (N e)) pktOff
          (fun r k u => hmix.hreg.sendTime_eq r (logResidueStride C_sep e + k.val) u) G j_ref
          (by positivity))
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' e : ℕ, f_bd e)) ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun e => add_nonneg (by split_ifs <;> norm_num)
    (add_nonneg (epochMixProb_nonneg hmix.spec _ _) (gridErmHoeffdingBound_nonneg _ _ _ _ _)))
    hsum_real]
  exact tsum_le_tsum hterm_le

/-- **General two-grid asymptotic noisy cumulative ERM bound on `StreamingWorld.Prior`**. -/
theorem streaming_noisy_cumulative_erm_ae_limsup_le
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (cw : Weights) (L_tgt : ℝ)
    (hw : 0 ≤ w_d) (G G_lo G_hi : Fin (K + 1) → ℝ) (m_ref : Fin (K + 1))
    (j_ref : Fin R → Fin (K + 1)) (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G_lo G_hi j_ref emp_hat Δ_lim) :
    ∀ᵐ ω ∂P, noisyGridLimsup f P D st L_cap pktOff cw L_tgt w_d G G_lo emp_hat ω
      ≤ ENNReal.ofReal (gridIdxObjRef cw L_tgt G
        (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω r (G_hi j)) m_ref j_ref
        + 2 * w_d * Δ_lim) := by
  have _ := hmix.hD.prob
  have hconc_lo : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop, ∀ r j,
      condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r (G_lo j)
        - realCumulativeEmpMiss f st G_lo (D ω) L_cap (N e) r j ≤ 1 / ((n : ℝ) + 1) := fun n =>
    (streaming_cumulative_grid_oneSided_ae_eventually hmix G_lo j_ref (by positivity)).mono
      fun _ h => h.mono fun _ he => he.1
  have hconc_hi : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop, ∀ r,
      realCumulativeEmpMiss f st G_hi (D ω) L_cap (N e) r (j_ref r)
        - condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r
            (G_hi (j_ref r)) ≤ 1 / ((n : ℝ) + 1) := fun n =>
    (streaming_cumulative_grid_oneSided_ae_eventually hmix G_hi j_ref (by positivity)).mono
      fun _ h => h.mono fun _ he => he.2
  filter_upwards [ae_all_iff.mpr hconc_lo, ae_all_iff.mpr hconc_hi, hsand.hlo, hsand.hhi,
    hsand.hΔ_lim] with ω hclo hchi hlo_e hhi_e hΔω
  set cMiss := condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap
  set q_hi := fun r j => w_d * cMiss r (G_hi j)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (gridIdxObjRef cw L_tgt G q_hi m_ref j_ref + 2 * w_d * (Δ_lim + 2 * (1 / ((n : ℝ) + 1)))))
      atTop (𝓝 (ENNReal.ofReal (gridIdxObjRef cw L_tgt G q_hi m_ref j_ref + 2 * w_d * Δ_lim))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h0 : Tendsto (fun n : ℕ => 2 * w_d * (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).const_mul (2 * w_d)
    simpa only [add_zero] using ((tendsto_const_nhds
      (x := gridIdxObjRef cw L_tgt G q_hi m_ref j_ref + 2 * w_d * Δ_lim)).add h0).congr
      fun n => by ring
  refine ge_of_tendsto' hlim fun n => Filter.limsup_le_of_le (by isBoundedDefault) ?_
  have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hlt : Filter.limsup (fun e : ℕ => ENNReal.ofReal (hsand.Δ ω e)) atTop
      < ENNReal.ofReal (Δ_lim + 1 / ((n : ℝ) + 1)) :=
    lt_of_le_of_lt hΔω
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hsand.hΔ_nn])).mpr (by linarith))
  have hΔ_ev : ∀ᶠ e : ℕ in atTop, hsand.Δ ω e ≤ Δ_lim + 1 / ((n : ℝ) + 1) := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with e he
    by_contra hgt; push Not at hgt; exact not_le.mpr he (ENNReal.ofReal_le_ofReal hgt.le)
  filter_upwards [hclo n, hchi n, hlo_e, hhi_e, hΔ_ev] with e h1 h2 h3 h4 h5
  refine ENNReal.ofReal_le_ofReal ?_
  have hdet := gridErmLevels_popRisk_sandwich_le hmix.hR cw L_tgt (Δ := Δ_lim + 1 / ((n : ℝ) + 1))
    (ε_e := 1 / ((n : ℝ) + 1)) hw G (realCumulativeEmpMiss f st G_lo (D ω) L_cap (N e))
    (emp_hat ω e) (realCumulativeEmpMiss f st G_hi (D ω) L_cap (N e))
    (fun r j => cMiss r (G_lo j)) (fun r j => cMiss r (G_hi j)) m_ref j_ref
    (fun r j => by linarith [h3 r j, h5]) (fun r => by linarith [h4 r, h5]) h1 h2
  linarith

/-- **Integrated two-grid noisy cumulative ERM bound on `StreamingWorld.Prior`**. -/
theorem streaming_noisy_cumulative_erm_lintegral_limsup_le
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (cw : Weights) (L_tgt : ℝ)
    (hw : 0 ≤ w_d) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j) (G_lo G_hi : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G_lo G_hi j_ref emp_hat Δ_lim) :
    ∫⁻ ω, noisyGridLimsup f P D st L_cap pktOff cw L_tgt w_d G G_lo emp_hat ω ∂P
      ≤ ENNReal.ofReal (gridIdxObjRef cw L_tgt G
        (fun r j => noisyStatMiss f P D st L_cap pktOff w_d r (G_hi j)) m_ref j_ref
        + 2 * w_d * Δ_lim) := by
  have _ := hmix.hD.prob
  have hae := streaming_noisy_cumulative_erm_ae_limsup_le hmix cw L_tgt hw G G_lo G_hi m_ref
    j_ref emp_hat hsand
  obtain ⟨href_int, href_eq⟩ := integrable_and_integral_gridIdxObjRef hmix.hD pktOff
    st.decode_measurable L_cap cw L_tgt w_d G G_hi m_ref j_ref
  have htot_nn : ∀ᵐ ω ∂P, 0 ≤ gridIdxObjRef cw L_tgt G
      (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω r (G_hi j)) m_ref j_ref
      + 2 * w_d * Δ_lim := ae_of_all _ fun ω => add_nonneg (gridIdxObjRef_nonneg cw L_tgt hG0
    (fun r j => mul_nonneg hw (condStationaryBlockMissAt_mem_Icc hmix.hD (speakerSplitDelay f (D ω))
      pktOff st.decode_measurable L_cap r (G_hi j)).1) m_ref j_ref) (mul_nonneg (by positivity)
        hsand.hΔ_nn)
  calc ∫⁻ ω, _ ∂P ≤ ∫⁻ ω, ENNReal.ofReal _ ∂P := lintegral_mono_ae hae
    _ = ENNReal.ofReal (∫ ω, (gridIdxObjRef cw L_tgt G
          (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω r (G_hi j)) m_ref j_ref
          + 2 * w_d * Δ_lim) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (href_int.add (integrable_const _)) htot_nn).symm
    _ = _ := by
        rw [integral_add href_int (integrable_const _), href_eq, integral_const, probReal_univ,
          one_smul]

/-- **Exact padded-delay specializations (`G_lo = G`, `G_hi j = G j - 2 * δ_pad`):**
LHS is **EXACTLY** `coupledObj R cw L_tgt (noisyCondMiss ...) (gridErmLevels ... emp_hat)`,
with zero Lipschitz assumption. -/
theorem streaming_padded_cumulative_erm_ae_limsup_le
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (cw : Weights) (L_tgt : ℝ)
    (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ) (δ_pad : ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G (fun j => G j - 2 * δ_pad) j_ref emp_hat Δ_lim) :
    ∀ᵐ ω ∂P, paddedObjLimsup f P D st L_cap pktOff cw L_tgt w_d G emp_hat ω
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (shiftCurve (2 * δ_pad) (noisyCondMiss f P D st L_cap pktOff w_d ω)) m_ref j_ref
        + 2 * w_d * Δ_lim) :=
  streaming_noisy_cumulative_erm_ae_limsup_le hmix cw L_tgt hw G G (fun j => G j - 2 * δ_pad)
    m_ref j_ref emp_hat hsand

theorem streaming_padded_cumulative_erm_lintegral_limsup_le
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (cw : Weights) (L_tgt : ℝ)
    (hw : 0 ≤ w_d) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j) (δ_pad : ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G (fun j => G j - 2 * δ_pad) j_ref emp_hat Δ_lim) :
    ∫⁻ ω, paddedObjLimsup f P D st L_cap pktOff cw L_tgt w_d G emp_hat ω ∂P
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (shiftCurve (2 * δ_pad) (noisyStatMiss f P D st L_cap pktOff w_d)) m_ref j_ref
        + 2 * w_d * Δ_lim) :=
  streaming_noisy_cumulative_erm_lintegral_limsup_le hmix cw L_tgt hw hG0 G
    (fun j => G j - 2 * δ_pad) m_ref j_ref emp_hat hsand

theorem streaming_padded_cumulative_erm_lintegral_limsup_const_le
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (cw : Weights) (L_tgt : ℝ)
    (hw : 0 ≤ w_d) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j) (δ_pad : ℝ) (j₀ : Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G (fun j => G j - 2 * δ_pad) (fun _ => j₀)
      emp_hat Δ_lim) :
    ∫⁻ ω, paddedObjLimsup f P D st L_cap pktOff cw L_tgt w_d G emp_hat ω ∂P
      ≤ ENNReal.ofReal (coupledObj R cw L_tgt
        (shiftCurve (2 * δ_pad) (noisyStatMiss f P D st L_cap pktOff w_d)) (fun _ => G j₀)
        + 2 * w_d * Δ_lim) := by
  simpa only [gridObjRef_const_eq] using
    streaming_padded_cumulative_erm_lintegral_limsup_le hmix cw L_tgt hw hG0 δ_pad j₀
      (fun _ => j₀) emp_hat hsand

end NoisyLimsupTheorems
end AsymptoticNoisyErm

/-! ## Section 4: Long-Run `expectedCost` Assembly & `RegimeMixCert` Instantiations -/

section NoisyExpectedCost

/-- Execution, perturbation, output, and clock-shift hypotheses for plugging a noisy cumulative ERM
run `gridErmLevels c L_tgt w_d G (emp_hat ω e)` into `expectedCost_le_of_cumulative_erm` (zero
`L_hat ⊥ δ` assumption). -/
structure NoisyErmCostHyp {H : Type} {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} (f : Member m) (P : Measure Ω) (D : Ω → Draw H R)
    (st : CumulativeStream R M_pkt) (L_cap : Time) (pktOff : Fin R → Fin M_pkt → Time)
    (c : Weights) (L_tgt w_d : ℝ) (G : Fin (K + 1) → ℝ)
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (world : Ω → World H R) (plays : Ω → Fin R → ℕ → Option ℝ)
    (W R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep : ℝ) where
  tStart : Ω → Time
  δ : Ω → Fin R → ℝ
  η : Ω → Fin R → ℕ → ℝ
  o_ep : Ω → ℕ → ℝ
  L_det : Fin R → ℝ
  r_out_fn : Ω → ℝ
  S_lim : Ω → ℝ
  T_lim : Ω → ℝ
  hW : 0 < W
  he : 0 ≤ e_rate
  ha : 0 ≤ a_ep
  hS_sync_nn : 0 ≤ S_sync_δ
  hS_track_nn : 0 ≤ S_track_δ
  hSL_nn : 0 ≤ S_L
  hTL_nn : 0 ≤ T_L
  hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤
  hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
    (fun e r => gridErmLevels c L_tgt w_d G (emp_hat ω e) r + δ ω r) (η ω)
  hlev : ∀ ω e r, 0 ≤ gridErmLevels c L_tgt w_d G (emp_hat ω e) r + δ ω r
  hη0 : ∀ ω r n, 0 ≤ η ω r n
  ho0 : ∀ ω e, 0 ≤ o_ep ω e
  htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n → (world ω).target n = L_tgt
  hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
    alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep)
  hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
    alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
      (fun r => gridErmLevels c L_tgt w_d G
        (emp_hat ω (epochOf (tStart ω) W ((world ω).source.capture n))) r + δ ω r)
      L_tgt (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
      ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁)
  hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
    alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
      ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂)
  hout_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      (o_ep ω e - (R : ℝ)⁻¹ * ∑ r : Fin R, noisyCondMiss f P D st L_cap pktOff w_d ω r
        (gridErmLevels c L_tgt w_d G (emp_hat ω e) r)) ≤ r_out_fn ω + ε
  hr_int : Integrable r_out_fn P
  hr_exp : ∫ ω, r_out_fn ω ∂P ≤ R_out
  hS_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      syncCost c (fun r => gridErmLevels c L_tgt w_d G (emp_hat ω e) r - L_det r) ≤ S_lim ω + ε
  hS_lim_int : Integrable S_lim P
  hS_lim_exp : ∫ ω, S_lim ω ∂P ≤ S_L
  hT_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      trackShiftCost c (fun r => gridErmLevels c L_tgt w_d G (emp_hat ω e) r - L_det r)
      ≤ T_lim ω + ε
  hT_lim_int : Integrable T_lim P
  hT_lim_exp : ∫ ω, T_lim ω ∂P ≤ T_L
  hδ_int : ∀ r, Integrable (fun ω => δ ω r) P
  hshift : Integrable (fun ω => shiftCost c (δ ω)) P
  hmean : ∀ r, ∫ ω, δ ω r ∂P = 0
  hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ
  hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ

section ExpectedCostTheorems

variable {H : Type} [DecidableEq H] [Countable H] {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
  {st : CumulativeStream R M_pkt} {L_cap : Time} {pktOff : Fin R → Fin M_pkt → Time}
  {N : ℕ → ℕ} {w_d Δ_lim : ℝ} {world : Ω → World H R} {plays : Ω → Fin R → ℕ → Option ℝ}
  {W R_out S_sync_δ S_track_δ T_L e_rate a_ep : ℝ}

/-- **Master long-run `expectedCost` bound for noisy / lagged cumulative ERM**
(`G_lo = G`, arbitrary `G_hi`; zero `L_hat ⊥ δ`, zero Lipschitz). -/
theorem expectedCost_le_of_noisy_cumulative_erm
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (c : Weights) (L_tgt : ℝ) (hw : 0 ≤ w_d)
    {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j) (G_hi : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G G_hi j_ref emp_hat Δ_lim) {S_L : ℝ}
    (hyp : NoisyErmCostHyp f P D st L_cap pktOff c L_tgt w_d G emp_hat world plays
      W R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W)
        * (gridIdxObjRef c L_tgt G
            (fun r j => noisyStatMiss f P D st L_cap pktOff w_d r (G_hi j)) m_ref j_ref
          + 2 * w_d * Δ_lim + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) := by
  have _ := hmix.hD.prob
  have herm := streaming_noisy_cumulative_erm_ae_limsup_le hmix c L_tgt hw G G G_hi m_ref j_ref
    emp_hat hsand
  obtain ⟨href_int, href_eq⟩ := integrable_and_integral_gridIdxObjRef hmix.hD pktOff
    st.decode_measurable L_cap c L_tgt w_d G G_hi m_ref j_ref
  have hU_nn : ∀ᵐ ω ∂P, 0 ≤ gridIdxObjRef c L_tgt G
      (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω r (G_hi j)) m_ref j_ref
      + 2 * w_d * Δ_lim := ae_of_all _ fun ω => add_nonneg (gridIdxObjRef_nonneg c L_tgt hG0
    (fun r j => mul_nonneg hw (condStationaryBlockMissAt_mem_Icc hmix.hD (speakerSplitDelay f (D ω))
      pktOff st.decode_measurable L_cap r (G_hi j)).1) m_ref j_ref) (mul_nonneg (by positivity)
        hsand.hΔ_nn)
  have hU_eq : ∫ ω, (gridIdxObjRef c L_tgt G (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω
      r (G_hi j)) m_ref j_ref + 2 * w_d * Δ_lim) ∂P
      ≤ gridIdxObjRef c L_tgt G (fun r j => noisyStatMiss f P D st L_cap pktOff w_d r (G_hi j))
          m_ref j_ref + 2 * w_d * Δ_lim := by
    rw [integral_add href_int (integrable_const _), href_eq, integral_const, probReal_univ,
      one_smul]
  exact Adaptive.expectedCost_le_of_cumulative_erm P hmix.hR c L_tgt hyp.hW hyp.tStart
    (fun ω e => gridErmLevels c L_tgt w_d G (emp_hat ω e)) hyp.δ world plays hyp.η hyp.o_ep
    (noisyCondMiss f P D st L_cap pktOff w_d) hyp.L_det
    (fun ω => gridIdxObjRef c L_tgt G (fun r j => noisyCondMiss f P D st L_cap pktOff w_d ω r
      (G_hi j)) m_ref j_ref + 2 * w_d * Δ_lim)
    hyp.r_out_fn hyp.S_lim hyp.T_lim hyp.he hyp.ha hyp.hS_sync_nn hyp.hS_track_nn hyp.hSL_nn
    hyp.hTL_nn hyp.hfin hyp.hlat hyp.hlev hyp.hη0 hyp.ho0 hyp.htgt hyp.hspan hyp.hpert hyp.hout
    herm hU_nn (href_int.add (integrable_const _)) hU_eq hyp.hout_lim hyp.hr_int hyp.hr_exp
    hyp.hS_lim hyp.hS_lim_int hyp.hS_lim_exp hyp.hT_lim hyp.hT_lim_int hyp.hT_lim_exp hyp.hδ_int
    hyp.hshift hyp.hmean hyp.hS_sync hyp.hS_track

/-- **Equalized-level (`S_L = 0`) padded cumulative-ERM `expectedCost` theorem:**
zero `c.sync * Δ²`, zero `L_hat ⊥ δ`, zero Lipschitz. -/
theorem expectedCost_le_of_padded_cumulative_erm_const
    (hmix : CumulativeMixSetup f P D st L_cap pktOff N) (c : Weights) (L_tgt : ℝ) (hw : 0 ≤ w_d)
    {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j) (δ_pad : ℝ) (j₀ : Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin R → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich f P D st L_cap N G (fun j => G j - 2 * δ_pad) (fun _ => j₀)
      emp_hat Δ_lim)
    (hyp : NoisyErmCostHyp f P D st L_cap pktOff c L_tgt w_d G emp_hat world plays
      W R_out S_sync_δ S_track_δ 0 T_L e_rate a_ep) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W)
        * (coupledObj R c L_tgt (shiftCurve (2 * δ_pad) (noisyStatMiss f P D st L_cap pktOff w_d))
            (fun _ => G j₀)
          + 2 * w_d * Δ_lim + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) := by
  have h := expectedCost_le_of_noisy_cumulative_erm hmix c L_tgt hw hG0
    (fun j => G j - 2 * δ_pad) j₀ (fun _ => j₀) emp_hat hsand hyp
  simp only [gridIdxObjRef_const_eq, zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h

end ExpectedCostTheorems

/-! ### `RegimeMixCert` 1-line instantiations (applies directly to all six deployments) -/

section RegimeMixCertNoisy

variable {reg : RegimeLayout} {K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw (Fin 3) 2} {st : CumulativeStream 2 M_pkt}
  {δ_blk L_cap : Time} {pktOff : Fin 2 → Fin M_pkt → Time}
  {N : ℕ → ℕ} {N_0 : ℕ} {C_N w_d Δ_lim : ℝ}

/-- Package any certified deployment `cert : RegimeMixCert reg` into a `CumulativeMixSetup`
(covers all six regimes: `wiredLanMixCert`, `wifiMixCert`, `hybridWiredWifiMixCert`,
`mixedSpeakerWifiMixCert`, `asymmetricLanMixCert`, `clusteredWifiMixCert`). -/
def RegimeMixCert.toMixSetup (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (hreg : st.Regular δ_blk L_cap pktOff)
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2)) :
    CumulativeMixSetup (mkRegimeMember reg) P D st L_cap pktOff N :=
  ⟨hD, by decide, cert.speakerSpec, cert.θ_min, cert.θ_pos, cert.speakerDecay,
    δ_blk, hreg, N_0, C_N, hN0, hN_lb, hN_ub⟩

theorem RegimeMixCert.noisy_cumulative_erm_ae_limsup_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (hreg : st.Regular δ_blk L_cap pktOff)
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ w_d) (G G_lo G_hi : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin 2 → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich (mkRegimeMember reg) P D st L_cap N G_lo G_hi j_ref emp_hat Δ_lim) :
    ∀ᵐ ω ∂P, noisyGridLimsup (mkRegimeMember reg) P D st L_cap pktOff cw L_tgt w_d G G_lo emp_hat ω
      ≤ ENNReal.ofReal (gridIdxObjRef cw L_tgt G
        (fun r j => regimeCondMiss reg P D st L_cap pktOff w_d ω r (G_hi j)) m_ref j_ref
        + 2 * w_d * Δ_lim) :=
  streaming_noisy_cumulative_erm_ae_limsup_le (cert.toMixSetup hD hreg hN0 hN_lb hN_ub)
    cw L_tgt hw G G_lo G_hi m_ref j_ref emp_hat hsand

theorem RegimeMixCert.padded_cumulative_erm_ae_limsup_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (hreg : st.Regular δ_blk L_cap pktOff)
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ w_d) (G : Fin (K + 1) → ℝ) (δ_pad : ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin 2 → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich (mkRegimeMember reg) P D st L_cap N G (fun j => G j - 2 * δ_pad)
      j_ref emp_hat Δ_lim) :
    ∀ᵐ ω ∂P, paddedObjLimsup (mkRegimeMember reg) P D st L_cap pktOff cw L_tgt w_d G emp_hat ω
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (shiftCurve (2 * δ_pad) (regimeCondMiss reg P D st L_cap pktOff w_d ω)) m_ref j_ref
        + 2 * w_d * Δ_lim) :=
  streaming_padded_cumulative_erm_ae_limsup_le (cert.toMixSetup hD hreg hN0 hN_lb hN_ub)
    cw L_tgt hw G δ_pad m_ref j_ref emp_hat hsand

theorem RegimeMixCert.padded_cumulative_erm_lintegral_limsup_const_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (hreg : st.Regular δ_blk L_cap pktOff)
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ w_d) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (δ_pad : ℝ) (j₀ : Fin (K + 1)) (emp_hat : Ω → ℕ → Fin 2 → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich (mkRegimeMember reg) P D st L_cap N G (fun j => G j - 2 * δ_pad)
      (fun _ => j₀) emp_hat Δ_lim) :
    ∫⁻ ω, paddedObjLimsup (mkRegimeMember reg) P D st L_cap pktOff cw L_tgt w_d G emp_hat ω ∂P
      ≤ ENNReal.ofReal (coupledObj 2 cw L_tgt
        (shiftCurve (2 * δ_pad) (regimeStatMiss reg P D st L_cap pktOff w_d)) (fun _ => G j₀)
        + 2 * w_d * Δ_lim) :=
  streaming_padded_cumulative_erm_lintegral_limsup_const_le
    (cert.toMixSetup hD hreg hN0 hN_lb hN_ub) cw L_tgt hw hG0 δ_pad j₀ emp_hat hsand

theorem RegimeMixCert.expectedCost_le_of_noisy_cumulative_erm (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (hreg : st.Regular δ_blk L_cap pktOff)
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (c : Weights) (hw : 0 ≤ w_d) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (G_hi : Fin (K + 1) → ℝ) (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1))
    (emp_hat : Ω → ℕ → Fin 2 → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich (mkRegimeMember reg) P D st L_cap N G G_hi j_ref emp_hat Δ_lim)
    {world : Ω → World (Fin 3) 2} {plays : Ω → Fin 2 → ℕ → Option ℝ}
    {W R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep : ℝ}
    (hyp : NoisyErmCostHyp (mkRegimeMember reg) P D st L_cap pktOff c reg.told.targetLatency w_d G
      emp_hat world plays W R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W)
        * (gridIdxObjRef c reg.told.targetLatency G
            (fun r j => regimeStatMiss reg P D st L_cap pktOff w_d r (G_hi j)) m_ref j_ref
          + 2 * w_d * Δ_lim + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) :=
  Adaptive.expectedCost_le_of_noisy_cumulative_erm (cert.toMixSetup hD hreg hN0 hN_lb hN_ub)
    c reg.told.targetLatency hw hG0 G_hi m_ref j_ref emp_hat hsand hyp

theorem RegimeMixCert.expectedCost_le_of_padded_cumulative_erm_const (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (hreg : st.Regular δ_blk L_cap pktOff)
    (hN0 : 0 < N_0) (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e)
    (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (c : Weights) (hw : 0 ≤ w_d) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (δ_pad : ℝ) (j₀ : Fin (K + 1)) (emp_hat : Ω → ℕ → Fin 2 → Fin (K + 1) → ℝ)
    (hsand : NoisyEmpSandwich (mkRegimeMember reg) P D st L_cap N G (fun j => G j - 2 * δ_pad)
      (fun _ => j₀) emp_hat Δ_lim)
    {world : Ω → World (Fin 3) 2} {plays : Ω → Fin 2 → ℕ → Option ℝ}
    {W R_out S_sync_δ S_track_δ T_L e_rate a_ep : ℝ}
    (hyp : NoisyErmCostHyp (mkRegimeMember reg) P D st L_cap pktOff c reg.told.targetLatency w_d G
      emp_hat world plays W R_out S_sync_δ S_track_δ 0 T_L e_rate a_ep) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W)
        * (coupledObj 2 c reg.told.targetLatency
            (shiftCurve (2 * δ_pad) (regimeStatMiss reg P D st L_cap pktOff w_d)) (fun _ => G j₀)
          + 2 * w_d * Δ_lim + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) :=
  Adaptive.expectedCost_le_of_padded_cumulative_erm_const (cert.toMixSetup hD hreg hN0 hN_lb hN_ub)
    c reg.told.targetLatency hw hG0 δ_pad j₀ emp_hat hsand hyp

end RegimeMixCertNoisy
end NoisyExpectedCost
end Unisono.Solutions.Adaptive
