/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.ForwardDeliveryRate
public import Unisono.Solutions.Adaptive.PauseProcessCellDrift

/-!
# Cells in every stable regime from independent pause processes

`FullCells` (in `ForwardDeliveryRate`) asks for cell arrivals `A k` and quiet cells `Quiet k`
whose data is independent of the past, and for bounds `ρ < 1` and `ρ₂ < 1` on the means and
second moments of the gains of the potential `exp (α (B + c Z))`. This file supplies them when
the pauses come from `m` independent compound-Poisson episode processes `X j` (rate `rate j`,
lengths of law `law j`) and each cell carries a bad-packet flag independent of the pauses, bad
with probability at most `pBad`. Cell `k` covers `[t₀ + k W, t₀ + (k + 1) W)`; its arrivals
`A k` are the pause work arriving in it in whole cells (`mergedCellCeil`, or
`mergedCellCeilStrict` when `strict`), and it is quiet when no pause work arrives in it and its
packet is not bad.

Write `q₀ = quietCellProb rate W 0 = ∏ j, exp (-rate j W)` for the probability that no episode
of any process begins in a cell (a lower bound on the probability of no pause work),
`q = quietCellProb rate W pBad = q₀ (1 - pBad)` (a lower bound on the probability of a quiet
cell), `b = 1` when `strict` and `b = 0` otherwise, and `Mprod = mergedCellMgfProd rate M W` for
bounds `M j` on the moment generating functions of the lengths at the tilt `α c / W`.

* `PausesAndBadPackets.lintegral_busyGain_le`, `PausesAndBadPackets.lintegral_idleGain_le`: the
  busy gain has mean at most `exp (α (1 - c)) (q₀ + exp (α c (1 + b)) (Mprod - q₀))`
  (`busyGainBound`) and the idle gain at most `exp (α (1 + c b)) (Mprod - q)` (`idleGainBound`).
* `pauseProcess_fullCells_of_explicit`: explicit `α, c, ρ, ρ₂` with these closed forms at most
  `ρ < 1` and, at `2 α`, at most `ρ₂ < 1` give `FullCells`.
* `exists_pauseProcess_fullCells`: such `α, c, ρ, ρ₂` exist whenever the lengths have a moment
  bound at some positive tilt, `∑ j, rate j E(length j) + (1 + b) (1 - q₀) < 1` with
  `E(length j)` the mean length of an episode of `X j`, and `q > 0`.
* `pauseProcess_hasHybridRate_forwardWait_quad_tail`: the long-run rate of a quadratic cost of
  the forward waits to quiet slots, which decays as `exp (-α K / 2)` in the threshold `K`.

The initial backlog `Z₀` may be any variable independent of the merged counts and flags of all
cells, with an exponential moment; `Z₀ = 0` is one.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter Finset
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## Cells whose data is independent of the past -/

section IndepCells

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **A sequence after an initial value** (`seqWithInit`): `z` at `none` and `D k` at
`some k`. -/
def seqWithInit {β : Type*} (z : Ω → β) (D : ℕ → Ω → β) : Option ℕ → Ω → β
  | none => z
  | some k => D k

/-- **The filtration of a sequence after an initial value** (`seqWithInitFiltration`): at step
`n`, the σ-algebra of `z` and of `D k` for `k < n`. -/
@[instance_reducible]
def seqWithInitFiltration {β : Type*} [MeasurableSpace β] (z : Ω → β) (D : ℕ → Ω → β)
    (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : Option ℕ | ∀ k ∈ i, k < n}, MeasurableSpace.comap (seqWithInit z D i) inferInstance

/-- **Independence after an initial value** (`iIndepFun_seqWithInit`): if the `D k` are
independent and `z` is independent of the whole sequence, then `z, D 0, D 1, …` are
independent. -/
theorem iIndepFun_seqWithInit {β : Type*} [MeasurableSpace β] {z : Ω → β} {D : ℕ → Ω → β}
    (hD : iIndepFun D P) (hz : IndepFun z (fun ω k => D k ω) P) :
    iIndepFun (seqWithInit z D) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hD ⊢
  intro S sets hsets
  have hrest := hD S.eraseNone (sets := fun k => sets (some k))
    fun k hk => hsets _ (Finset.mem_eraseNone.1 hk)
  by_cases hn : none ∈ S
  · have hm : MeasurableSet (⋂ k ∈ S.eraseNone, (fun f : ℕ → β => f k) ⁻¹' sets (some k)) :=
      Finset.measurableSet_biInter _ fun k hk =>
        measurable_pi_apply k (hsets _ (Finset.mem_eraseNone.1 hk))
    have h := hz.measure_inter_preimage_eq_mul _ _ (hsets none hn) hm
    have hpre : (fun ω k => D k ω) ⁻¹'
        (⋂ k ∈ S.eraseNone, (fun f : ℕ → β => f k) ⁻¹' sets (some k))
        = ⋂ k ∈ S.eraseNone, D k ⁻¹' sets (some k) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter]
    have hinter : (⋂ i ∈ Finset.insertNone S.eraseNone, seqWithInit z D i ⁻¹' sets i)
        = z ⁻¹' sets none ∩ ⋂ k ∈ S.eraseNone, D k ⁻¹' sets (some k) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Option.forall,
        Finset.none_mem_insertNone, Finset.some_mem_insertNone, seqWithInit, forall_const]
    rw [← Finset.insert_eq_of_mem hn, ← Finset.insertNone_eraseNone, Finset.prod_insertNone,
      hinter, ← hpre, h, hpre, hrest]
    rfl
  · have hinter : (⋂ i ∈ S.eraseNone.map Function.Embedding.some, seqWithInit z D i ⁻¹' sets i)
        = ⋂ k ∈ S.eraseNone, D k ⁻¹' sets (some k) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.some_apply,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_preimage, seqWithInit]
    rw [← Finset.erase_eq_of_notMem hn, ← Finset.map_some_eraseNone, Finset.prod_map, hinter,
      hrest]
    rfl

/-- **The filtration of the cells** (`cellFiltration`): at step `n`, the σ-algebra of the
initial backlog `Z₀` and of the data of the cells before `n`. -/
@[instance_reducible]
def cellFiltration (Z₀ : Ω → ℕ) (A : ℕ → Ω → ℕ) (Quiet : ℕ → Ω → Prop) (n : ℕ) :
    MeasurableSpace Ω :=
  seqWithInitFiltration (fun ω => (Z₀ ω, false)) (cellData A Quiet) n

/-- **`FullCells` from independence** (`fullCells_of_indep`): independent cell data, an initial
backlog `Z₀` independent of all of it, and the moment bounds on the gains give `FullCells` for
`cellFiltration`. -/
theorem fullCells_of_indep [IsProbabilityMeasure P] {A : ℕ → Ω → ℕ} {Quiet : ℕ → Ω → Prop}
    {Z₀ : Ω → ℕ} {α c ρ ρ₂ v₀ : ℝ} (hZm : Measurable Z₀)
    (hDm : ∀ k, Measurable (cellData A Quiet k)) (hD : iIndepFun (cellData A Quiet) P)
    (hZ : IndepFun Z₀ (fun ω k => cellData A Quiet k ω) P)
    (hquiet : ∀ k ω, Quiet k ω → A k ω = 0) (hα : 0 < α) (hc : 0 ≤ c)
    (hρ : 0 ≤ ρ ∧ ρ < 1) (hρ₂ : 0 ≤ ρ₂ ∧ ρ₂ < 1)
    (hmgf : ∀ s k, ∫⁻ ω, ENNReal.ofReal (cellGain α c s (cellData A Quiet k ω)) ∂P
      ≤ ENNReal.ofReal ρ)
    (hmgf₂ : ∀ s k, ∫⁻ ω, ENNReal.ofReal (cellGain α c s (cellData A Quiet k ω) ^ 2) ∂P
      ≤ ENNReal.ofReal ρ₂)
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (c * Z₀ ω)) ^ 2) ∂P ≤ ENNReal.ofReal v₀) :
    FullCells P (cellFiltration Z₀ A Quiet) A Quiet Z₀ α c ρ ρ₂ v₀ := by
  have hm : ∀ i, Measurable (seqWithInit (fun ω => (Z₀ ω, false)) (cellData A Quiet) i)
    | none => hZm.prodMk measurable_const
    | some k => hDm k
  have hz : IndepFun (fun ω => (Z₀ ω, false)) (fun ω k => cellData A Quiet k ω) P :=
    hZ.comp (measurable_id.prodMk measurable_const : Measurable fun n : ℕ => (n, false))
      measurable_id
  have hind := (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_seqWithInit hD hz)
  have hle : ∀ (n : ℕ) (i : Option ℕ), (∀ k ∈ i, k < n) →
      MeasurableSpace.comap (seqWithInit (fun ω => (Z₀ ω, false)) (cellData A Quiet) i)
        inferInstance ≤ cellFiltration Z₀ A Quiet n := fun n i hi =>
    le_iSup₂_of_le (f := fun i (_ : i ∈ {i : Option ℕ | ∀ k ∈ i, k < n}) =>
      MeasurableSpace.comap (seqWithInit (fun ω => (Z₀ ω, false)) (cellData A Quiet) i)
        inferInstance) i hi le_rfl
  refine ⟨fun a b hab => biSup_mono fun i hi k hk => (hi k hk).trans_le hab,
    fun n => iSup₂_le fun i _ => (hm i).comap_le, hquiet, hα, hc, hρ.1, hρ.2, hρ₂.1, hρ₂.2,
    measurable_fst.comp (Measurable.of_comap_le (hle 0 none (by simp))),
    fun k => Measurable.of_comap_le (hle (k + 1) (some k) (by simp)), fun n => ?_, hmgf, hmgf₂,
    hinit⟩
  have h := indep_iSup_of_disjoint (fun i => (hm i).comap_le) hind
    (S := {i : Option ℕ | ∀ k ∈ i, k < n}) (T := {some n})
    (Set.disjoint_singleton_right.2 (by simp))
  rw [_root_.iSup_singleton] at h
  exact h

end IndepCells

/-! ## Pause processes and bad packets -/

section PauseCells

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m : ℕ} {rate : Fin m → ℝ}
  {law : Fin m → Measure ℝ} {X : Fin m → Ω → ℝ → ℝ} {badPkt : ℕ → Ω → Bool} {pBad W t₀ : ℝ}

/-- **Independent pause processes and bad-packet flags** (`PausesAndBadPackets`): `m` independent
compound-Poisson episode processes `X j`, with rates `rate j` and lengths of law `law j`, and
flags `badPkt k` independent of the processes, each bad with probability at most `pBad`. -/
structure PausesAndBadPackets (P : Measure Ω) (rate : Fin m → ℝ) (law : Fin m → Measure ℝ)
    (X : Fin m → Ω → ℝ → ℝ) (badPkt : ℕ → Ω → Bool) (pBad : ℝ) : Prop where
  /-- Each `X j` is a compound-Poisson episode process. -/
  episode : ∀ j, EpisodeProcess (rate j) (law j) (X j) P
  /-- Each value `X j · t` is measurable. -/
  measurable : ∀ j t, Measurable fun ω => X j ω t
  /-- The processes are independent. -/
  indep : iIndepFun (fun j ω => X j ω) P
  /-- Each flag is measurable. -/
  measurable_bad : ∀ k, Measurable (badPkt k)
  /-- The flags are independent of the processes. -/
  indep_bad : IndepFun (fun ω j => X j ω) (fun ω k => badPkt k ω) P
  /-- `0 ≤ pBad`. -/
  pBad_nonneg : 0 ≤ pBad
  /-- `pBad ≤ 1`. -/
  pBad_le_one : pBad ≤ 1
  /-- Each flag is bad with probability at most `pBad`. -/
  bad_le : ∀ k, P {ω | badPkt k ω = true} ≤ ENNReal.ofReal pBad

/-- **No bad packets** (`PausesAndBadPackets.noBad`): the same processes with flags that are
never bad. -/
theorem PausesAndBadPackets.noBad [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) :
    PausesAndBadPackets P rate law X (fun _ _ => false) 0 :=
  ⟨h.episode, h.measurable, h.indep, fun _ => measurable_const, indepFun_const_right _ _,
    le_rfl, zero_le_one, fun _ => by simp⟩

/-- **The count of a cell from its merged count** (`bumpCount`): `a`, or `a + 1` for `a ≠ 0`
when `strict`, as in `mergedCellCeilStrict`. -/
def bumpCount (strict : Bool) (a : ℕ) : ℕ := if strict ∧ a ≠ 0 then a + 1 else a

/-- **The size of the bump** (`bumpSize`): `1` when `strict`, else `0`. -/
def bumpSize (strict : Bool) : ℝ := if strict then 1 else 0

/-- **The arrivals of the cells** (`cellArrivals`): the pause work arriving in cell `k`, that is
in `[t₀ + k W, t₀ + (k + 1) W)`, in whole cells (`mergedCellCeil`), bumped by `bumpCount`. -/
def cellArrivals (strict : Bool) (W t₀ : ℝ) (X : Fin m → Ω → ℝ → ℝ) (k : ℕ) (ω : Ω) : ℕ :=
  bumpCount strict (mergedCellCeil W t₀ k fun j => X j ω)

/-- **Quiet cells** (`cellQuiet`): no pause work arrives in cell `k` and its packet is not bad. -/
def cellQuiet (W t₀ : ℝ) (X : Fin m → Ω → ℝ → ℝ) (badPkt : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    Prop :=
  mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false

/-- **Bound on the mean busy gain** (`busyGainBound`):
`exp (α (1 - c)) (q₀ + exp (α c (1 + b)) (Mprod - q₀))`, with `b = bumpSize strict`. -/
def busyGainBound (strict : Bool) (α c q₀ Mprod : ℝ) : ℝ :=
  Real.exp (α * (1 - c)) * (q₀ + Real.exp (α * c * (1 + bumpSize strict)) * (Mprod - q₀))

/-- **Bound on the mean idle gain** (`idleGainBound`): `exp (α (1 + c b)) (Mprod - q)`, with
`b = bumpSize strict`. -/
def idleGainBound (strict : Bool) (α c q Mprod : ℝ) : ℝ :=
  Real.exp (α * (1 + c * bumpSize strict)) * (Mprod - q)

/-- The bumped count vanishes exactly when the merged count does. -/
theorem bumpCount_eq_zero {strict : Bool} {a : ℕ} : bumpCount strict a = 0 ↔ a = 0 := by
  unfold bumpCount
  split_ifs with h
  · simpa using h.2
  · exact Iff.rfl

/-- `slowCellIncr` at `δ = 1` is `0` on quiet cells and `max A 1` otherwise. -/
theorem slowCellIncr_one_bumpCount (strict : Bool) (a : ℕ) (bad : Bool) :
    slowCellIncr 1 (bumpCount strict a) bad
      = if a = 0 ∧ bad = false then 0 else max (bumpCount strict a : ℝ) 1 := by
  simp only [slowCellIncr, bumpCount_eq_zero, Bool.not_eq_true', sub_self, neg_zero, sub_zero]

/-- The exponent of the idle gain: `α (1 + c (n - 1)⁺) = α (1 - c) + α c max n 1`. -/
theorem idle_exponent (α c : ℝ) (n : ℕ) :
    α * (1 + c * ((n - 1 : ℕ) : ℝ)) = α * (1 - c) + α * c * max (n : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero, max_eq_right zero_le_one]
    ring
  · rw [Nat.cast_sub hn, Nat.cast_one, max_eq_left (Nat.one_le_cast.2 hn)]
    ring

/-- `quietCellProb rate W pBad ≤ 1 ≤ mergedCellMgfProd rate M W` for nonnegative rates,
`W ≥ 0`, `M j ≥ 1` and `pBad ≥ 0`. -/
theorem quietCellProb_le_mgfProd {M : Fin m → ℝ} (hr : ∀ j, 0 ≤ rate j) (hW : 0 ≤ W)
    (hM : ∀ j, 1 ≤ M j) (hp0 : 0 ≤ pBad) :
    quietCellProb rate W pBad ≤ mergedCellMgfProd rate M W := by
  unfold quietCellProb mergedCellMgfProd
  rw [← Real.exp_sum, ← Real.exp_sum]
  have h1 : Real.exp (∑ j, -(rate j * W)) ≤ 1 :=
    Real.exp_le_one_iff.2 (Finset.sum_nonpos fun j _ => neg_nonpos.2 (mul_nonneg (hr j) hW))
  have h2 : 1 ≤ Real.exp (∑ j, rate j * W * (M j - 1)) := Real.one_le_exp
    (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hr j) hW) (sub_nonneg.2 (hM j)))
  have h3 := mul_le_mul_of_nonneg_left (show 1 - pBad ≤ 1 by linarith)
    (Real.exp_pos (∑ j, -(rate j * W))).le
  linarith

/-- The square of a gain is the gain at `2 α`. -/
theorem cellGain_sq (α c : ℝ) (s : Bool) (x : ℕ × Bool) :
    cellGain α c s x ^ 2 = cellGain (2 * α) c s x := by
  cases s
  · simp only [cellGain]
    split_ifs
    · simp
    · rw [sq, ← Real.exp_add]
      congr 1
      ring
  · simp only [cellGain]
    rw [sq, ← Real.exp_add]
    congr 1
    ring

/-- **Quiet cells are likely** (`PausesAndBadPackets.quietCellProb_le_measure`): cell `k` is
quiet with probability at least `quietCellProb rate W pBad = (∏ j, exp (-rate j W)) (1 - pBad)`:
no episode of any process begins in it, and its flag is not bad. -/
theorem PausesAndBadPackets.quietCellProb_le_measure [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (hW : 0 < W) (k : ℕ) :
    ENNReal.ofReal (quietCellProb rate W pBad) ≤ P {ω | cellQuiet W t₀ X badPkt k ω} := by
  have hle : t₀ + (k : ℝ) * W ≤ t₀ + ((k + 1 : ℕ) : ℝ) * W := by push_cast; nlinarith
  have hcell : ∀ j, Measurable fun f : Fin m → ℝ → ℝ => cellWork W t₀ k (f j) := fun j => by
    have h1 : Measurable fun f : Fin m → ℝ → ℝ => f j (t₀ + ((k + 1 : ℕ) : ℝ) * W) :=
      (measurable_pi_apply _).comp (measurable_pi_apply j)
    have h2 : Measurable fun f : Fin m → ℝ → ℝ => f j (t₀ + (k : ℝ) * W) :=
      (measurable_pi_apply _).comp (measurable_pi_apply j)
    exact h1.sub h2
  let S1 : Set (Fin m → ℝ → ℝ) := ⋂ j, (fun f : Fin m → ℝ → ℝ => cellWork W t₀ k (f j)) ⁻¹' {0}
  let S2 : Set (ℕ → Bool) := (fun b : ℕ → Bool => b k) ⁻¹' {false}
  have hS1 : MeasurableSet S1 := MeasurableSet.iInter fun j => hcell j (measurableSet_singleton 0)
  have hS2 : MeasurableSet S2 := measurable_pi_apply k (measurableSet_singleton false)
  have hset : {ω | cellQuiet W t₀ X badPkt k ω}
      = (fun ω j => X j ω) ⁻¹' S1 ∩ (fun ω n => badPkt n ω) ⁻¹' S2 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff, S1,
      S2]
    change (mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false) ↔ _
    have hΔ : ∀ j, 0 ≤ cellWork W t₀ k (X j ω) := fun j =>
      sub_nonneg.2 ((h.episode j).monotone ω hle)
    refine and_congr_left fun _ => ⟨fun h0 j => le_antisymm ?_ (hΔ j), fun h0 => ?_⟩
    · have hs := (div_le_iff₀ hW).1 (Nat.ceil_eq_zero.1 h0)
      rw [zero_mul] at hs
      exact (Finset.single_le_sum (fun i _ => hΔ i) (Finset.mem_univ j)).trans hs
    · simp only [mergedCellCeil, h0, Finset.sum_const_zero, zero_div, Nat.ceil_zero]
  rw [hset, h.indep_bad.measure_inter_preimage_eq_mul S1 S2 hS1 hS2]
  have hP1 : ENNReal.ofReal (∏ j, Real.exp (-(rate j * W))) ≤ P ((fun ω j => X j ω) ⁻¹' S1) := by
    have hind : iIndepFun (fun j ω => cellWork W t₀ k (X j ω)) P := h.indep.comp
      (fun _ p => cellWork W t₀ k p) fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hpre : (fun ω j => X j ω) ⁻¹' S1
        = ⋂ j ∈ (Finset.univ : Finset (Fin m)), (fun ω => cellWork W t₀ k (X j ω)) ⁻¹' {0} := by
      ext ω
      simp [S1]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) Finset.univ
      (fun _ _ => measurableSet_singleton 0),
      ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le]
    refine Finset.prod_le_prod fun j _ => ?_
    have hdiff : t₀ + ((k + 1 : ℕ) : ℝ) * W - (t₀ + (k : ℝ) * W) = W := by push_cast; ring
    have hlaw : HasLaw (fun ω => cellWork W t₀ k (X j ω))
        (GenerativeWorld.pauseLaw (Real.toNNReal (rate j * W)) (law j)) P := by
      simpa only [cellWork, hdiff] using (h.episode j).law _ _ hle
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
      hlaw.map_eq]
    have h0 := GenerativeWorld.pauseLaw_ge_dirac (Real.toNNReal (rate j * W)) (law j) {0}
    rw [Real.coe_toNNReal _ (mul_nonneg (h.episode j).rate_nonneg hW.le)] at h0
    simpa using h0
  have hP2 : ENNReal.ofReal (1 - pBad) ≤ P ((fun ω n => badPkt n ω) ⁻¹' S2) := by
    have hc : (fun ω n => badPkt n ω) ⁻¹' S2 = (badPkt k ⁻¹' {true})ᶜ := by
      ext ω
      simp [S2]
    rw [hc, prob_compl_eq_one_sub (h.measurable_bad k (measurableSet_singleton true)),
      ENNReal.ofReal_sub 1 h.pBad_nonneg, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (h.bad_le k) 1
  unfold quietCellProb
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)]
  exact mul_le_mul' hP1 hP2

/-- **Exponential moment off the quiet cells** (`lintegral_exp_slowCellIncr_one_le`): with
`s = 0` on quiet cells and `s = max A 1` otherwise, `∫ exp (θ s) ≤ q + exp (θ (1 + b)) (Mprod -
q)` for `q = quietCellProb rate W pBad` and moment bounds `M j` at the tilt `θ / W`. -/
theorem PausesAndBadPackets.lintegral_exp_slowCellIncr_one_le [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (strict : Bool) (hW : 0 < W) {θ : ℝ}
    (hθ : 0 < θ) {M : Fin m → ℝ} (hSub : ∀ j, SubExpLaw (law j) (θ / W) (M j)) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * slowCellIncr 1 (cellArrivals strict W t₀ X k ω)
        (badPkt k ω))) ∂P
      ≤ ENNReal.ofReal (quietCellProb rate W pBad + Real.exp (θ * (1 + bumpSize strict))
        * (mergedCellMgfProd rate M W - quietCellProb rate W pBad)) := by
  cases strict
  · have h0 := lintegral_exp_slowCellIncr_le (t₀ := t₀) (δ := 1) hW hθ h.episode h.measurable
      h.indep hSub h.measurable_bad h.indep_bad h.pBad_nonneg h.pBad_le_one h.bad_le k
    simpa [cellArrivals, bumpCount, bumpSize, slowCellMgfBound] using h0
  · have h1 := lintegral_exp_slowCellIncr_strict_le (t₀ := t₀) (δ := 1) hW hθ h.episode
      h.measurable h.indep hSub h.measurable_bad h.indep_bad h.pBad_nonneg h.pBad_le_one
      h.bad_le k
    have heq : ∀ ω, cellArrivals true W t₀ X k ω = mergedCellCeilStrict W t₀ k fun j => X j ω :=
      fun ω => by
        simp only [cellArrivals, bumpCount, mergedCellCeilStrict]
        split_ifs <;> simp_all
    simp only [heq]
    convert h1 using 3
    simp only [slowCellMgfBoundStrict, bumpSize, ↓reduceIte, sub_self, mul_zero, Real.exp_zero,
      one_mul]

/-- The merged count of each cell is measurable. -/
theorem PausesAndBadPackets.measurable_mergedCellCeil
    (h : PausesAndBadPackets P rate law X badPkt pBad) (k : ℕ) :
    Measurable fun ω => mergedCellCeil W t₀ k fun j => X j ω :=
  Nat.measurable_ceil.comp ((Finset.measurable_sum Finset.univ fun j _ =>
    (h.measurable j _).sub (h.measurable j _)).div_const W)

/-- **Mean busy gain** (`PausesAndBadPackets.lintegral_busyGain_le`): for `α, c > 0` and moment
bounds `M j` of the lengths at the tilt `α c / W`, the busy gain `exp (α (1 - c + c A k))` has
mean at most `busyGainBound strict α c q₀ (mergedCellMgfProd rate M W)`, with
`q₀ = quietCellProb rate W 0` the probability of no pause work; the flags play no part. -/
theorem PausesAndBadPackets.lintegral_busyGain_le [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (strict : Bool) (hW : 0 < W) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) {M : Fin m → ℝ} (hSub : ∀ j, SubExpLaw (law j) (α * c / W) (M j))
    (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (1 - c + c * cellArrivals strict W t₀ X k ω))) ∂P
      ≤ ENNReal.ofReal (busyGainBound strict α c (quietCellProb rate W 0)
        (mergedCellMgfProd rate M W)) := by
  have hθ : 0 < α * c := mul_pos hα hc
  have hq := h.noBad.lintegral_exp_slowCellIncr_one_le strict hW hθ (t₀ := t₀) hSub k
  set e := ENNReal.ofReal (Real.exp (α * (1 - c))) with he
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (1 - c + c * cellArrivals strict W t₀ X k ω))) ∂P
      ≤ ∫⁻ ω, e * ENNReal.ofReal (Real.exp (α * c
          * slowCellIncr 1 (cellArrivals strict W t₀ X k ω) false)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hA : (cellArrivals strict W t₀ X k ω : ℝ)
            ≤ slowCellIncr 1 (cellArrivals strict W t₀ X k ω) false := by
          rw [cellArrivals, slowCellIncr_one_bumpCount]
          split_ifs with h0
          · simp [bumpCount_eq_zero.2 h0.1]
          · exact le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left hA hθ.le]
    _ = e * ∫⁻ ω, ENNReal.ofReal (Real.exp (α * c
          * slowCellIncr 1 (cellArrivals strict W t₀ X k ω) false)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ e * ENNReal.ofReal (quietCellProb rate W 0 + Real.exp (α * c * (1 + bumpSize strict))
          * (mergedCellMgfProd rate M W - quietCellProb rate W 0)) := mul_le_mul_right hq _
    _ = _ := by
        rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rfl

/-- **Mean idle gain** (`PausesAndBadPackets.lintegral_idleGain_le`): for `α, c > 0` and moment
bounds `M j` of the lengths at the tilt `α c / W`, the idle gain, `0` on quiet cells and
`exp (α (1 + c (A k - 1)⁺))` otherwise, has mean at most
`idleGainBound strict α c q (mergedCellMgfProd rate M W)`, with `q = quietCellProb rate W pBad`
the bound on the probability of a quiet cell (`quietCellProb_le_measure`). -/
theorem PausesAndBadPackets.lintegral_idleGain_le [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (strict : Bool) (hW : 0 < W) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) {M : Fin m → ℝ} (hSub : ∀ j, SubExpLaw (law j) (α * c / W) (M j))
    (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (cellGain α c false
        (cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k ω)) ∂P
      ≤ ENNReal.ofReal (idleGainBound strict α c (quietCellProb rate W pBad)
        (mergedCellMgfProd rate M W)) := by
  classical
  set e := ENNReal.ofReal (Real.exp (α * (1 - c))) with he
  set Q : Set Ω := {ω | cellQuiet W t₀ X badPkt k ω}
  have hq := h.lintegral_exp_slowCellIncr_one_le strict hW (mul_pos hα hc) (t₀ := t₀) hSub k
  have hQ : ENNReal.ofReal (quietCellProb rate W pBad) ≤ P Q := h.quietCellProb_le_measure hW k
  have hQm : MeasurableSet Q := ((h.measurable_mergedCellCeil (W := W) (t₀ := t₀) k)
    (measurableSet_singleton 0)).inter (h.measurable_bad k (measurableSet_singleton _))
  have hpt : ∀ ω, ENNReal.ofReal (cellGain α c false
        (cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k ω))
      + e * Q.indicator 1 ω = e * ENNReal.ofReal (Real.exp (α * c
        * slowCellIncr 1 (cellArrivals strict W t₀ X k ω) (badPkt k ω))) := fun ω => by
    rw [cellArrivals, slowCellIncr_one_bumpCount]
    by_cases hQω : cellQuiet W t₀ X badPkt k ω
    · have hQω' : mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false := hQω
      simp only [hQω', and_self, ↓reduceIte, cellGain, cellData, decide_eq_true_eq, hQω,
        Set.indicator_of_mem (show ω ∈ Q from hQω), Pi.one_apply, mul_one, mul_zero,
        Real.exp_zero, ENNReal.ofReal_zero, ENNReal.ofReal_one, zero_add]
    · have hQω' : ¬(mergedCellCeil W t₀ k (fun j => X j ω) = 0 ∧ badPkt k ω = false) := hQω
      simp only [hQω', ↓reduceIte, cellArrivals, cellGain, cellData, decide_eq_true_eq, hQω,
        Set.indicator_of_notMem (show ω ∉ Q from hQω), mul_zero, add_zero]
      rw [idle_exponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hint : ∫⁻ ω, ENNReal.ofReal (cellGain α c false
        (cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k ω)) ∂P + e * P Q
      ≤ e * ENNReal.ofReal (quietCellProb rate W pBad + Real.exp (α * c * (1 + bumpSize strict))
        * (mergedCellMgfProd rate M W - quietCellProb rate W pBad)) := by
    rw [← lintegral_indicator_one hQm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ ((measurable_one.indicator hQm).const_mul _), lintegral_congr hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hq _
  have hq0 : 0 ≤ quietCellProb rate W pBad :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith [h.pBad_le_one])
  have hMq : 0 ≤ Real.exp (α * c * (1 + bumpSize strict))
      * (mergedCellMgfProd rate M W - quietCellProb rate W pBad) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (quietCellProb_le_mgfProd
      (fun j => (h.episode j).rate_nonneg) hW.le (fun j => (hSub j).one_le_M) h.pBad_nonneg))
  rw [ENNReal.ofReal_add hq0 hMq, mul_add, add_comm (e * ENNReal.ofReal _)] at hint
  have h1 := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).1 ((add_le_add_right (mul_le_mul_right hQ e) _).trans hint)
  refine h1.trans (le_of_eq ?_)
  rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  unfold idleGainBound
  congr 3
  ring

/-- **Mean gains of the pause cells** (`PausesAndBadPackets.lintegral_cellGain_le`): the busy
gain (`true`) has mean at most `busyGainBound` and the idle gain (`false`) at most
`idleGainBound`, as in `lintegral_busyGain_le` and `lintegral_idleGain_le`. -/
theorem PausesAndBadPackets.lintegral_cellGain_le [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (strict : Bool) (hW : 0 < W) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) {M : Fin m → ℝ} (hSub : ∀ j, SubExpLaw (law j) (α * c / W) (M j))
    (s : Bool) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (cellGain α c s
        (cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k ω)) ∂P
      ≤ ENNReal.ofReal (if s then busyGainBound strict α c (quietCellProb rate W 0)
          (mergedCellMgfProd rate M W)
        else idleGainBound strict α c (quietCellProb rate W pBad)
          (mergedCellMgfProd rate M W)) := by
  cases s
  · exact h.lintegral_idleGain_le strict hW hα hc hSub k
  · exact h.lintegral_busyGain_le strict hW hα hc hSub k

/-- **The cell data are independent** (`PausesAndBadPackets.indep_cellData`): the data of the
cells are measurable and independent, and an initial backlog `Z₀` independent of the merged
counts and flags of all cells is independent of their data. -/
theorem PausesAndBadPackets.indep_cellData [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (hbad : iIndepFun badPkt P) (hW : 0 < W)
    (strict : Bool) {Z₀ : Ω → ℕ}
    (hZ : IndepFun Z₀ (fun ω k => (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω)) P) :
    (∀ k, Measurable (cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k))
      ∧ iIndepFun (cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt)) P
      ∧ IndepFun Z₀
        (fun ω k => cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k ω) P := by
  let G : ℕ × Bool → ℕ × Bool := fun p => (bumpCount strict p.1, decide (p.1 = 0 ∧ p.2 = false))
  have hG : ∀ k, cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k
      = G ∘ fun ω => (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω) := fun k => by
    funext ω
    simp only [cellData, Function.comp_apply, G, Prod.mk.injEq]
    exact ⟨rfl, decide_eq_decide.2 Iff.rfl⟩
  have hGm : Measurable G := measurable_of_countable G
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [hG k]
    exact hGm.comp ((h.measurable_mergedCellCeil k).prodMk (h.measurable_bad k))
  · rw [show cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) = _ from funext hG]
    exact (iIndepFun_mergedCell_and_badPkt hW.le h.episode h.indep
      (fun k => (h.measurable_bad k).aemeasurable) hbad h.indep_bad).comp (fun _ => G)
      fun _ => hGm
  · have hfun : (fun ω k => cellData (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) k ω)
        = (fun v (k : ℕ) => G (v k)) ∘ fun ω k =>
          (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω) := by
      funext ω k
      exact congrFun (hG k) ω
    rw [hfun]
    exact hZ.comp measurable_id
      (measurable_pi_iff.2 fun k => hGm.comp (measurable_pi_apply k) :
        Measurable fun (v : ℕ → ℕ × Bool) (k : ℕ) => G (v k))

/-- **`FullCells` for pause cells from explicit constants** (`pauseProcess_fullCells_of_explicit`):
for `α, c > 0`, moment bounds `M₁ j` and `M₂ j` of the lengths at the tilts `α c / W` and
`2 α c / W`, and `ρ, ρ₂` at least the closed forms `busyGainBound` and `idleGainBound` at `α`
and `2 α` respectively, with `ρ, ρ₂ < 1`, the pause cells with an initial backlog `Z₀`
independent of them are `FullCells`. Every hypothesis on the constants is an inequality between
closed forms. -/
theorem pauseProcess_fullCells_of_explicit [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (hbad : iIndepFun badPkt P) (hW : 0 < W)
    (strict : Bool) {α c ρ ρ₂ v₀ : ℝ} (hα : 0 < α) (hc : 0 < c) {M₁ M₂ : Fin m → ℝ}
    (hSub₁ : ∀ j, SubExpLaw (law j) (α * c / W) (M₁ j))
    (hSub₂ : ∀ j, SubExpLaw (law j) (2 * α * c / W) (M₂ j))
    (hρ : busyGainBound strict α c (quietCellProb rate W 0) (mergedCellMgfProd rate M₁ W) ≤ ρ
      ∧ idleGainBound strict α c (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W) ≤ ρ
      ∧ ρ < 1)
    (hρ₂ : busyGainBound strict (2 * α) c (quietCellProb rate W 0) (mergedCellMgfProd rate M₂ W)
        ≤ ρ₂
      ∧ idleGainBound strict (2 * α) c (quietCellProb rate W pBad) (mergedCellMgfProd rate M₂ W)
        ≤ ρ₂
      ∧ ρ₂ < 1)
    {Z₀ : Ω → ℕ} (hZm : Measurable Z₀)
    (hZ : IndepFun Z₀ (fun ω k => (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω)) P)
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (c * Z₀ ω)) ^ 2) ∂P ≤ ENNReal.ofReal v₀) :
    FullCells P (cellFiltration Z₀ (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt))
      (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) Z₀ α c ρ ρ₂ v₀ := by
  obtain ⟨hDm, hD, hZ'⟩ := h.indep_cellData hbad hW strict hZ
  have hnn : ∀ {α' : ℝ} {M : Fin m → ℝ}, (∀ j, SubExpLaw (law j) (α' * c / W) (M j)) →
      0 ≤ idleGainBound strict α' c (quietCellProb rate W pBad) (mergedCellMgfProd rate M W) :=
    fun hS => mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (quietCellProb_le_mgfProd
      (fun j => (h.episode j).rate_nonneg) hW.le (fun j => (hS j).one_le_M) h.pBad_nonneg))
  refine fullCells_of_indep hZm hDm hD hZ' (fun k ω hq => bumpCount_eq_zero.2 hq.1) hα hc.le
    ⟨(hnn hSub₁).trans hρ.2.1, hρ.2.2⟩ ⟨(hnn hSub₂).trans hρ₂.2.1, hρ₂.2.2⟩ (fun s k => ?_)
    (fun s k => ?_) hinit
  · refine (h.lintegral_cellGain_le strict hW hα hc hSub₁ s k).trans
      (ENNReal.ofReal_le_ofReal ?_)
    cases s
    · simpa using hρ.2.1
    · simpa using hρ.1
  · simp only [cellGain_sq]
    refine (h.lintegral_cellGain_le strict hW (by positivity) hc hSub₂ s k).trans
      (ENNReal.ofReal_le_ofReal ?_)
    cases s
    · simpa using hρ₂.2.1
    · simpa using hρ₂.1

/-- `exp (c v) ≤ 1 + c v + c² (exp v - 1 - v)` for `0 ≤ c ≤ 1` and `v ≥ 0`: the terms of degree
`≥ 2` of the exponential series of `c v` are at most `c²` times those of `v`. -/
theorem exp_mul_le_add_sq_tail {c v : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hv : 0 ≤ v) :
    Real.exp (c * v) ≤ 1 + c * v + c ^ 2 * (Real.exp v - 1 - v) := by
  have hsum : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := fun x => by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hsplit : ∀ x : ℝ, Real.exp x = 1 + x
      + ∑' n : ℕ, x ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) := fun x => by
    have hs := hsum x
    have h1 := hs.summable.tsum_eq_zero_add
    have h2 := (hs.summable.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one] at h1 h2
    rw [← hs.tsum_eq, h1, h2, add_assoc]
  rw [hsplit (c * v), hsplit v, show 1 + v + (∑' n : ℕ, v ^ (n + 2)
      / (((n + 2).factorial : ℕ) : ℝ)) - 1 - v
      = ∑' n : ℕ, v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) by ring, ← tsum_mul_left]
  refine add_le_add le_rfl (Summable.tsum_le_tsum (fun n => ?_)
    ((hsum (c * v)).summable.comp_injective fun _ _ h => by omega)
    (((hsum v).summable.comp_injective fun _ _ h => by omega).mul_left (c ^ 2)))
  rw [mul_pow, show c ^ (n + 2) * v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ)
      = c ^ 2 * (c ^ n * (v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ))) by ring]
  have hcn : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1
  have hfac : (0 : ℝ) ≤ v ^ (n + 2) / (((n + 2).factorial : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c)

/-- **Moment bound at a small tilt** (`subExpLaw_small_tilt`): a law of lengths whose moment
generating function is at most `M₀` at the tilt `θ₀` has, at every tilt `0 < t ≤ θ₀`, the bound
`1 + t E x + (M₀ / θ₀²) t²`. -/
theorem subExpLaw_small_tilt {μ : Measure ℝ} {θ₀ M₀ t : ℝ} (hμ : SubExpLaw μ θ₀ M₀)
    (ht0 : 0 < t) (ht : t ≤ θ₀) : SubExpLaw μ t (1 + t * (∫ x, x ∂μ) + M₀ / θ₀ ^ 2 * t ^ 2) := by
  have : IsProbabilityMeasure μ := hμ.prob
  have hmean : Integrable (fun x : ℝ => x) μ := subExpLaw_integrable_id hμ
  have hsub := hμ.mono_theta ht0 ht
  refine ⟨hμ.prob, hμ.nonneg, ht0, hsub.integrable, ?_⟩
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using hμ.nonneg
  have h12 : Integrable (fun x : ℝ => 1 + t * x) μ := (integrable_const 1).add (hmean.const_mul t)
  have hdom : Integrable (fun x : ℝ => 1 + t * x + (t / θ₀) ^ 2 * Real.exp (θ₀ * x)) μ :=
    h12.add (hμ.integrable.const_mul _)
  have hae : ∀ᵐ x ∂μ, Real.exp (t * x) ≤ 1 + t * x + (t / θ₀) ^ 2 * Real.exp (θ₀ * x) := by
    filter_upwards [hnn] with x hx
    have htx : t * x = (t / θ₀) * (θ₀ * x) := by field_simp [hμ.θ_pos.ne']
    rw [htx]
    have h1 := exp_mul_le_add_sq_tail (div_nonneg ht0.le hμ.θ_pos.le)
      ((div_le_one hμ.θ_pos).mpr ht) (mul_nonneg hμ.θ_pos.le hx)
    nlinarith [sq_nonneg (t / θ₀), mul_nonneg hμ.θ_pos.le hx]
  calc ∫ x, Real.exp (t * x) ∂μ
      ≤ ∫ x, (1 + t * x + (t / θ₀) ^ 2 * Real.exp (θ₀ * x)) ∂μ :=
        integral_mono_ae hsub.integrable hdom hae
    _ = 1 + t * (∫ x, x ∂μ) + (t / θ₀) ^ 2 * (∫ x, Real.exp (θ₀ * x) ∂μ) := by
        rw [integral_add h12 (hμ.integrable.const_mul _),
          integral_add (integrable_const 1) (hmean.const_mul t), integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ ≤ 1 + t * (∫ x, x ∂μ) + M₀ / θ₀ ^ 2 * t ^ 2 := by
        rw [div_pow, show M₀ / θ₀ ^ 2 * t ^ 2 = t ^ 2 / θ₀ ^ 2 * M₀ by ring]
        gcongr
        exact hμ.mgf_le

/-- `mergedCellMgfProd` along the small-tilt bounds of `subExpLaw_small_tilt` is
`exp (θ L + θ² C₁)`, with `L = ∑ j, rate j E(length j)` and
`C₁ = ∑ j, rate j M₀ j / (W θ₀ j²)`. -/
theorem mergedCellMgfProd_small_tilt (hW : W ≠ 0) {θ₀ M₀ : Fin m → ℝ} (hθ₀ : ∀ j, θ₀ j ≠ 0)
    (θ : ℝ) :
    mergedCellMgfProd rate
        (fun j => 1 + θ / W * (∫ x, x ∂law j) + M₀ j / θ₀ j ^ 2 * (θ / W) ^ 2) W
      = Real.exp (θ * ∑ j, rate j * (∫ x, x ∂law j)
        + θ ^ 2 * ∑ j, rate j * M₀ j / (W * θ₀ j ^ 2)) := by
  unfold mergedCellMgfProd
  rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hθ₀ j
  field_simp
  ring

/-- A function with a negative derivative at `x` is below its value at `x` just to the right
of `x`. -/
theorem eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (hd : d < 0) : ∀ᶠ y in 𝓝[>] x, f y < f x := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (eventually_lt_nhds hd)
  have hsub : Set.Ioi x ⊆ {x}ᶜ := fun y hy => Set.mem_compl_singleton_iff.2 (ne_of_gt hy)
  filter_upwards [nhdsWithin_mono x hsub h, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hxy), zero_mul] at hy
  linarith

/-- **Small tilts contract both gains** (`eventually_gainBounds_lt_one`): along the bound
`exp (θ L + θ² C₁)` on `mergedCellMgfProd` at the tilt `θ = α c`, if
`c (1 - L - (1 + b) (1 - q₀)) > 1` and `q > 0`, then `busyGainBound` and `idleGainBound` are
below `1` for every small enough `α > 0`: the busy bound is `1` at `α = 0` with derivative
`1 - c (1 - L - (1 + b) (1 - q₀)) < 0`, and the idle bound is `1 - q` at `α = 0`. -/
theorem eventually_gainBounds_lt_one (strict : Bool) {L C₁ q₀ q c : ℝ} (hq : 0 < q)
    (hc : 1 < c * (1 - L - (1 + bumpSize strict) * (1 - q₀))) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ),
      busyGainBound strict α c q₀ (Real.exp (α * c * L + (α * c) ^ 2 * C₁)) < 1
      ∧ idleGainBound strict α c q (Real.exp (α * c * L + (α * c) ^ 2 * C₁)) < 1 := by
  have e1 : HasDerivAt (fun α : ℝ => Real.exp (α * (1 - c))) (1 - c) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (1 - c)).exp
  have e2 : HasDerivAt (fun α : ℝ => Real.exp (α * c * (1 + bumpSize strict)))
      (c * (1 + bumpSize strict)) 0 := by
    simpa [mul_assoc] using ((hasDerivAt_id' (0 : ℝ)).mul_const (c * (1 + bumpSize strict))).exp
  have e3 : HasDerivAt (fun α : ℝ => Real.exp (α * c * L + (α * c) ^ 2 * C₁)) (c * L) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const c).mul_const L).add
      ((((hasDerivAt_id' (0 : ℝ)).mul_const c).pow 2).mul_const C₁)).exp
  have hd : HasDerivAt (fun α => busyGainBound strict α c q₀
      (Real.exp (α * c * L + (α * c) ^ 2 * C₁))) (1 - c * (1 - L - (1 + bumpSize strict)
        * (1 - q₀))) 0 := by
    convert e1.mul ((e2.mul (e3.sub_const q₀)).const_add q₀) using 1
    · rfl
    · simp only [Pi.mul_apply, zero_mul, sq, add_zero, Real.exp_zero]
      ring
  have h0 : busyGainBound strict 0 c q₀ (Real.exp (0 * c * L + (0 * c) ^ 2 * C₁)) = 1 := by
    simp [busyGainBound]
  have hcont : Continuous fun α : ℝ =>
      idleGainBound strict α c q (Real.exp (α * c * L + (α * c) ^ 2 * C₁)) := by
    unfold idleGainBound
    fun_prop
  have hidle : ∀ᶠ α in 𝓝 (0 : ℝ),
      idleGainBound strict α c q (Real.exp (α * c * L + (α * c) ^ 2 * C₁)) < 1 :=
    (hcont.tendsto 0).eventually_lt_const (by simpa [idleGainBound] using hq)
  filter_upwards [eventually_lt_of_hasDerivAt_neg hd (by linarith), nhdsWithin_le_nhds hidle]
    with α h1 h2
  exact ⟨h0 ▸ h1, h2⟩

/-- **`FullCells` for pause cells in every stable regime** (`exists_pauseProcess_fullCells`):
suppose the lengths have a moment bound `M₀ j` at some tilt `θ₀ j > 0`; the pause work is stable
in the sense `∑ j, rate j E(length j) + (1 + b) (1 - q₀) < 1`, with `E(length j)` the mean length
of an episode of `X j`, `b = bumpSize strict` and `q₀ = quietCellProb rate W 0`; the bound
`q = quietCellProb rate W pBad` on the probability of a quiet cell is positive; and the initial
backlog `Z₀` is independent of the merged counts and flags of the cells, with
`∫ exp (γ₀ Z₀) ≤ v₀` for some `γ₀ > 0`. Then some `α, c, ρ, ρ₂` make the pause cells
`FullCells`. The sum is the mean pause work per unit time, and `1 - q₀` bounds the probability
that a cell receives any. -/
theorem exists_pauseProcess_fullCells [IsProbabilityMeasure P]
    (h : PausesAndBadPackets P rate law X badPkt pBad) (hbad : iIndepFun badPkt P) (hW : 0 < W)
    (strict : Bool) {θ₀ M₀ : Fin m → ℝ} (hSub : ∀ j, SubExpLaw (law j) (θ₀ j) (M₀ j))
    (hstab : ∑ j, rate j * (∫ x, x ∂law j)
      + (1 + bumpSize strict) * (1 - quietCellProb rate W 0) < 1)
    (hq : 0 < quietCellProb rate W pBad) {Z₀ : Ω → ℕ} (hZm : Measurable Z₀)
    (hZ : IndepFun Z₀ (fun ω k => (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω)) P)
    {γ₀ v₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hZexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (γ₀ * Z₀ ω)) ∂P ≤ ENNReal.ofReal v₀) :
    ∃ α c ρ ρ₂ : ℝ, FullCells P
      (cellFiltration Z₀ (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt))
      (cellArrivals strict W t₀ X) (cellQuiet W t₀ X badPkt) Z₀ α c ρ ρ₂ v₀ := by
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ j, rate j * (∫ x, x ∂law j) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = ∑ j, rate j * M₀ j / (W * θ₀ j ^ 2) := ⟨_, rfl⟩
  have hε : 0 < 1 - L - (1 + bumpSize strict) * (1 - quietCellProb rate W 0) := by
    rw [hL]
    linarith
  obtain ⟨c, hc_def⟩ : ∃ c, c = 2 / (1 - L - (1 + bumpSize strict)
      * (1 - quietCellProb rate W 0)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hcε : 1 < c * (1 - L - (1 + bumpSize strict) * (1 - quietCellProb rate W 0)) := by
    rw [hc_def, div_mul_cancel₀ _ hε.ne']
    norm_num
  have hev := eventually_gainBounds_lt_one strict (C₁ := C₁) hq hcε
  have h2 : Tendsto (fun α : ℝ => 2 * α) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((by fun_prop : Continuous fun α : ℝ => 2 * α).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact mul_pos two_pos hα
  have htilt : ∀ᶠ α in 𝓝 (0 : ℝ), (∀ j, 2 * α * c / W < θ₀ j) ∧ 2 * α * c < γ₀ := by
    refine (Filter.eventually_all.2 fun j => ?_).and ?_
    · exact ((by fun_prop : Continuous fun α : ℝ => 2 * α * c / W).tendsto 0).eventually_lt_const
        (by simpa using (hSub j).θ_pos)
    · exact ((by fun_prop : Continuous fun α : ℝ => 2 * α * c).tendsto 0).eventually_lt_const
        (by simpa using hγ₀)
  obtain ⟨α, ⟨⟨hB₁, hI₁⟩, ⟨hB₂, hI₂⟩, htj, hγα⟩, hα⟩ := ((hev.and ((h2.eventually hev).and
    (nhdsWithin_le_nhds htilt))).and self_mem_nhdsWithin).exists
  have hα0 : 0 < α := hα
  have hθ₀ : ∀ j, θ₀ j ≠ 0 := fun j => (hSub j).θ_pos.ne'
  have hsub₁ : ∀ j, α * c / W ≤ θ₀ j := fun j => by
    have h1 := htj j
    have hpos : 0 < α * c / W := by positivity
    have heq : 2 * α * c / W = 2 * (α * c / W) := by ring
    linarith
  refine ⟨α, c, max (busyGainBound strict α c (quietCellProb rate W 0)
      (Real.exp (α * c * L + (α * c) ^ 2 * C₁))) (idleGainBound strict α c
        (quietCellProb rate W pBad) (Real.exp (α * c * L + (α * c) ^ 2 * C₁))),
    max (busyGainBound strict (2 * α) c (quietCellProb rate W 0)
      (Real.exp (2 * α * c * L + (2 * α * c) ^ 2 * C₁))) (idleGainBound strict (2 * α) c
        (quietCellProb rate W pBad) (Real.exp (2 * α * c * L + (2 * α * c) ^ 2 * C₁))),
    pauseProcess_fullCells_of_explicit h hbad hW strict hα0 hc
      (fun j => subExpLaw_small_tilt (hSub j) (by positivity) (hsub₁ j))
      (fun j => subExpLaw_small_tilt (hSub j) (by positivity) (htj j).le) ?_ ?_ hZm hZ ?_⟩
  · rw [mergedCellMgfProd_small_tilt hW.ne' hθ₀, ← hL, ← hC₁]
    exact ⟨le_max_left _ _, le_max_right _ _, max_lt hB₁ hI₁⟩
  · rw [mergedCellMgfProd_small_tilt hW.ne' hθ₀, ← hL, ← hC₁]
    exact ⟨le_max_left _ _, le_max_right _ _, max_lt hB₂ hI₂⟩
  · refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans hZexp
    rw [sq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hZ0 : (0 : ℝ) ≤ Z₀ ω := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right hγα.le hZ0]

end PauseCells

/-! ## The rate of the forward waits -/

section Rate

/-- **The rate of the forward waits of pause cells**
(`pauseProcess_hasHybridRate_forwardWait_quad_tail`): for pause cells with explicit constants as
in `pauseProcess_fullCells_of_explicit`, if the accrued process up to second `N` is at most the
cost `quadTail a b K (F k)` of the first `Kc N` forward waits `F k` to quiet slots, with
`Kc N → ∞` and `Kc N ≤ a₀ N + b₀`, then it has long-run rate at most
`a₀ quadTailConst α 1 a b K / (1 - ρ)`, which decays as `exp (-α K / 2)` in the threshold
`K`. -/
theorem pauseProcess_hasHybridRate_forwardWait_quad_tail {H : Type} {R : ℕ} [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {told : Told H R} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → Draw H R} {m : ℕ} {rate : Fin m → ℝ} {law : Fin m → Measure ℝ}
    {X : Fin m → Ω → ℝ → ℝ} {badPkt : ℕ → Ω → Bool} {pBad W t₀ : ℝ}
    (h : PausesAndBadPackets P rate law X badPkt pBad) (hbad : iIndepFun badPkt P) (hW : 0 < W)
    (strict : Bool) {α c ρ ρ₂ v₀ : ℝ} (hα : 0 < α) (hc : 0 < c) {M₁ M₂ : Fin m → ℝ}
    (hSub₁ : ∀ j, SubExpLaw (law j) (α * c / W) (M₁ j))
    (hSub₂ : ∀ j, SubExpLaw (law j) (2 * α * c / W) (M₂ j))
    (hρ : busyGainBound strict α c (quietCellProb rate W 0) (mergedCellMgfProd rate M₁ W) ≤ ρ
      ∧ idleGainBound strict α c (quietCellProb rate W pBad) (mergedCellMgfProd rate M₁ W) ≤ ρ
      ∧ ρ < 1)
    (hρ₂ : busyGainBound strict (2 * α) c (quietCellProb rate W 0) (mergedCellMgfProd rate M₂ W)
        ≤ ρ₂
      ∧ idleGainBound strict (2 * α) c (quietCellProb rate W pBad) (mergedCellMgfProd rate M₂ W)
        ≤ ρ₂
      ∧ ρ₂ < 1)
    {Z₀ : Ω → ℕ} (hZm : Measurable Z₀)
    (hZ : IndepFun Z₀ (fun ω k => (mergedCellCeil W t₀ k (fun j => X j ω), badPkt k ω)) P)
    (hinit : ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (c * Z₀ ω)) ^ 2) ∂P ≤ ENNReal.ofReal v₀)
    {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {Y : Ω → ℕ → ℝ≥0∞} {Kc : ℕ → ℕ}
    (hKt : Tendsto Kc atTop atTop) {a₀ b₀ : ℝ} (hK : ∀ N, (Kc N : ℝ) ≤ a₀ * N + b₀)
    (hY : ∀ᵐ ω ∂P, ∀ N, Y ω N ≤ ∑ k ∈ range (Kc N), ENNReal.ofReal (quadTail a b K
      (forwardWait (quietSlot (Z₀ ω) (cellArrivals strict W t₀ X · ω)
        (cellQuiet W t₀ X badPkt · ω)) k))) :
    HasHybridRate told P D Y (ENNReal.ofReal a₀
      * (ENNReal.ofReal (quadTailConst α 1 a b K) * ENNReal.ofReal (1 / (1 - ρ)))) :=
  hasHybridRate_forwardWait_quad_tail_full_regime (pauseProcess_fullCells_of_explicit h hbad hW
    strict hα hc hSub₁ hSub₂ hρ hρ₂ hZm hZ hinit) ha hb hKt hK hY

end Rate

end Unisono.Solutions.Adaptive
