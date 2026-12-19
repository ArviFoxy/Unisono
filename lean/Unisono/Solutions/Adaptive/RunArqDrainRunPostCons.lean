/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPost

/-!
# `X_rev3` Decoupling, Mask-Invariant Clean Trigger Chain & 6-Case `b0` Split

Completes the deterministic bridge between `RunArqDrainRunPost`, `RunArqDrainRunPiece1Calm`,
and `RunArqDrainWifiPost` for the unconditional Piece-1 assembly in `RunArqDrainRun`:

* **Section 1 — `X_rev3` Scaling & Rate-Zero Processes (`XRev3Decouple`):**
  - `backlogM_eq_zero_of_scale_eq_zero`, `backlogM_sum3_eq_zero`,
    and `episodeProcess_rate_zero_ae_eq_zero`.
* **Section 2 — `handoverOfOptMessage` & Clean Post-`0` Trigger Chain (`CleanTrigChain`):**
  - `handoverOfOptMessage` with `sentIn` and pairwise disjointness lemmas.
  - `epCleanTrig`, `cleanTrigList`, `cleanTrigOpt`, `cleanTrigChosen`, `cleanTrigCount`.
  - `wifi_post_clean_trig_conservation`: unified post-`0` conservation on `p.arqBatchCap * pl.K_L`
    with zero `k_start` case split and zero episode double-counting.
* **Section 3 — Deterministic 6-Case `b0`-Lost Split (`b0_lost_six_cases`):**
  - Splits `d.lost f m.sender j (w.source.handed b) (handoverNumber f p la j b d)` at the
    `baseParts`-determined anchor `t_b0 = readyAtM f b d` into 7 explicit cases (`drop`, `outF`,
    `hp0`, `ms0 & slF`, `cs & slF`, `lpF > H_cap`, `0 < lpF ≤ H_cap ∧ outF` increment).
* **Section 4 — Disjoint Pre-`0` Selectors & Calm Gluing (`PreDisjointAndGlue`):**
  - `preTrigOpt`, `nonTrigSlotOpt`: 100% disjoint `Option ℕ` partition of pre-`0` handover blocks.
  - `goodRevStorm_append`, `goodRevPkt_append`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (pauseLaw pauseLaw_zero)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `X_rev3` Scaling & Rate-Zero Processes -/

section XRev3Decouple

/-- For monotone right-continuous tame `X` and `0 < α ≤ 1` with tame `(1 / α) * X`,
`backlogM ((1 / α) * X) t = 0` implies `backlogM X t = 0`. -/
theorem backlogM_eq_zero_of_scale_eq_zero {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) (htame : GenerativeWorld.Tame X)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (htame_s : GenerativeWorld.Tame (fun u => (1 / α) * X u)) {t : Time}
    (h0 : backlogM (fun u => (1 / α) * X u) t = 0) :
    backlogM X t = 0 := by
  have hs1 : 1 ≤ 1 / α := (one_le_div hα0).2 hα1
  have hge := backlogM_const_mul_ge hmono hrc htame hs1 htame_s t
  have hnn := backlogM_nonneg hrc t
  rw [h0] at hge
  have hle : backlogM X t ≤ 0 := by nlinarith
  exact le_antisymm hle hnn

/-- **3-way `X_rev3` zero-backlog decoupling (`backlogM_sum3_eq_zero`):**
if `α₁, α₂, α₃ ≥ 0`, `α₁ + α₂ + α₃ = 1`, and for each `i ∈ {1, 2, 3}` either
`0 < αᵢ` with `backlogM ((1 / αᵢ) * Xᵢ) t = 0` (and tame `(1 / αᵢ) * Xᵢ`) or
`αᵢ = 0` with `Xᵢ` flat up to `t`, then `backlogM (X₁ + X₂ + X₃) t = 0`. -/
theorem backlogM_sum3_eq_zero {X₁ X₂ X₃ : Time → ℝ}
    (hm1 : Monotone X₁) (hrc1 : ∀ u, ContinuousWithinAt X₁ (Set.Ici u) u)
    (hm2 : Monotone X₂) (hrc2 : ∀ u, ContinuousWithinAt X₂ (Set.Ici u) u)
    (hm3 : Monotone X₃) (hrc3 : ∀ u, ContinuousWithinAt X₃ (Set.Ici u) u)
    {α₁ α₂ α₃ : ℝ} (hα1 : 0 ≤ α₁) (hα2 : 0 ≤ α₂) (hα3 : 0 ≤ α₃)
    (hsum : α₁ + α₂ + α₃ = 1) {t : Time}
    (h1 : (0 < α₁ ∧ GenerativeWorld.Tame (fun u => (1 / α₁) * X₁ u)
            ∧ backlogM (fun u => (1 / α₁) * X₁ u) t = 0)
          ∨ (α₁ = 0 ∧ ∀ u ≤ t, X₁ t - X₁ u = 0))
    (h2 : (0 < α₂ ∧ GenerativeWorld.Tame (fun u => (1 / α₂) * X₂ u)
            ∧ backlogM (fun u => (1 / α₂) * X₂ u) t = 0)
          ∨ (α₂ = 0 ∧ ∀ u ≤ t, X₂ t - X₂ u = 0))
    (h3 : (0 < α₃ ∧ GenerativeWorld.Tame (fun u => (1 / α₃) * X₃ u)
            ∧ backlogM (fun u => (1 / α₃) * X₃ u) t = 0)
          ∨ (α₃ = 0 ∧ ∀ u ≤ t, X₃ t - X₃ u = 0)) :
    backlogM (fun u => X₁ u + X₂ u + X₃ u) t = 0 := by
  have hrc_all : ∀ u, ContinuousWithinAt (fun v => X₁ v + X₂ v + X₃ v) (Set.Ici u) u := fun u =>
    ((hrc1 u).add (hrc2 u)).add (hrc3 u)
  have hbound : ∀ {X : Time → ℝ} {α : ℝ}, Monotone X →
      (∀ u, ContinuousWithinAt X (Set.Ici u) u) → 0 ≤ α →
      ((0 < α ∧ GenerativeWorld.Tame (fun u => (1 / α) * X u)
          ∧ backlogM (fun u => (1 / α) * X u) t = 0)
        ∨ (α = 0 ∧ ∀ u ≤ t, X t - X u = 0)) →
      ∀ u ≤ t, X t - X u ≤ α * (t - u) := by
    intro X α hm hrc _ hc u hut
    rcases hc with ⟨hα, htame_s, hbl0⟩ | ⟨rfl, hflat⟩
    · have hm_s : Monotone (fun v => (1 / α) * X v) := fun a b hab =>
        mul_le_mul_of_nonneg_left (hm hab) (one_div_nonneg.2 hα.le)
      have hrc_s : ∀ v, ContinuousWithinAt (fun w => (1 / α) * X w) (Set.Ici v) v := fun v =>
        continuousWithinAt_const.mul (hrc v)
      have hbl_eq := backlog_eq_backlogM hm_s hrc_s t
      have his := GenerativeWorld.isBacklog_backlog htame_s hm_s t
      have hle : (1 / α) * X t - (1 / α) * X u - (t - u) ≤ 0 := by
        have := his.1 ⟨u, hut, rfl⟩
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle hα.le
      have hsimp : α * ((1 / α) * X t - (1 / α) * X u - (t - u))
          = (X t - X u) - α * (t - u) := by field_simp [hα.ne']
      linarith
    · rw [hflat u hut, zero_mul]
  have hb1 := hbound hm1 hrc1 hα1 h1
  have hb2 := hbound hm2 hrc2 hα2 h2
  have hb3 := hbound hm3 hrc3 hα3 h3
  refine le_antisymm ?_ (backlogM_nonneg hrc_all t)
  rw [backlogM_eq_iSup hrc_all]
  refine ciSup_le fun q => ?_
  have hq : 0 ≤ (q.1 : ℝ) := by exact_mod_cast q.2
  have hle : t - (q.1 : ℝ) ≤ t := by linarith
  have ha1 := hb1 (t - (q.1 : ℝ)) hle
  have ha2 := hb2 (t - (q.1 : ℝ)) hle
  have ha3 := hb3 (t - (q.1 : ℝ)) hle
  have hdt : t - (t - (q.1 : ℝ)) = (q.1 : ℝ) := by ring
  rw [hdt] at ha1 ha2 ha3
  nlinarith

/-- Any `EpisodeProcess` with rate `0` is identically zero everywhere almost surely. -/
theorem episodeProcess_rate_zero_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {law : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess 0 law X P) :
    ∀ᵐ ω ∂P, ∀ t : Time, X ω t = 0 := by
  have _ := hX.prob
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, X ω (q : ℝ) = 0 := fun q => by
    by_cases hq0 : 0 ≤ (q : ℝ)
    · have hlaw := hX.law 0 (q : ℝ) hq0
      have hsub : (fun ω => X ω (q : ℝ) - X ω 0) = fun ω => X ω (q : ℝ) :=
        funext fun ω => by rw [hX.zero ω, sub_zero]
      rw [hsub, zero_mul, Real.toNNReal_zero, pauseLaw_zero] at hlaw
      have hm : P {ω | X ω (q : ℝ) ≠ 0} = 0 := by
        have hS : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
        have hpre : {ω | X ω (q : ℝ) ≠ 0} = (fun ω => X ω (q : ℝ)) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS, hlaw.map_eq,
          Measure.dirac_apply' _ hS]
        simp
      exact ae_iff.2 (by simpa using hm)
    · push Not at hq0
      have hlaw := hX.law (q : ℝ) 0 hq0.le
      have hsub : (fun ω => X ω 0 - X ω (q : ℝ)) = fun ω => -X ω (q : ℝ) :=
        funext fun ω => by rw [hX.zero ω, zero_sub]
      rw [hsub, zero_mul, Real.toNNReal_zero, pauseLaw_zero] at hlaw
      have hm : P {ω | -X ω (q : ℝ) ≠ 0} = 0 := by
        have hS : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
        have hpre : {ω | -X ω (q : ℝ) ≠ 0} = (fun ω => -X ω (q : ℝ)) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS, hlaw.map_eq,
          Measure.dirac_apply' _ hS]
        simp
      filter_upwards [ae_iff.2 (by simpa using hm)] with ω hneg
      linarith
  filter_upwards [ae_all_iff.2 hq] with ω hω t
  obtain ⟨q₁, hq₁⟩ := exists_rat_lt t
  obtain ⟨q₂, hq₂⟩ := exists_rat_gt t
  have h1 := hX.monotone ω hq₁.le
  have h2 := hX.monotone ω hq₂.le
  rw [hω q₁] at h1; rw [hω q₂] at h2
  linarith

end XRev3Decouple

/-! ## Section 2 — `handoverOfOptMessage` & Mask-Invariant Clean Post-`0` Trigger Chain -/

section CleanTrigChain

variable {H : Type} {R : ℕ}

/-- `Option ℕ` generalization of `handoverOfMessage`: selects the handover send of block `s`
whenever `sOpt d = some s`, and selects nothing when `sOpt d = none`. -/
def handoverOfOptMessage [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} (p : ProtocolParams ℝ) (la : ℕ+)
    (j : H) {sOpt : Draw H R → Option ℕ} (hs_m : Measurable sOpt) (hs_inv : MaskInvariantFun sOpt) :
    ChosenMessage (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la) where
  link := (m.sender, j)
  isAt t := ⋃ s : ℕ, {d | sOpt d = some s} ∩ ((handoverRule f p j s).message
    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
    (handoverRule_decided f p j s)).isAt t
  known t := by
    refine KnownAt.iUnion (knownAt_sentBefore _ m f la t) fun s =>
      KnownAt.inter (knownAt_sentBefore _ m f la t)
        ((hs_inv.preimage_maskInvariant hs_m (measurableSet_singleton (some s))).knownAt
          (knownAt_sentBefore _ m f la t))
        (((handoverRule f p j s).message _ m f la (handoverRule_decided f p j s)).known t)
  unique t t' hne := by
    refine Set.disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨s₁, hs₁, h1⟩ := Set.mem_iUnion.1 hd
    obtain ⟨s₂, hs₂, h2⟩ := Set.mem_iUnion.1 hd'
    have hseq : s₁ = s₂ := Option.some.inj (hs₁.symm.trans hs₂)
    subst hseq
    exact Set.disjoint_left.1 (((handoverRule f p j s₁).message _ m f la
      (handoverRule_decided f p j s₁)).unique t t' hne) h1 h2
  next t t' htt d hd := by
    obtain ⟨s, -, hs⟩ := Set.mem_iUnion.1 hd
    exact ((handoverRule f p j s).message _ m f la
      (handoverRule_decided f p j s)).next t t' htt d hs

theorem handoverOfOptMessage_sentIn [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {la : ℕ+}
    {j : H} {sOpt : Draw H R → Option ℕ} (hs_m : Measurable sOpt) (hs_inv : MaskInvariantFun sOpt)
    {d : Draw H R} {s : ℕ} {t : ℕ ×ₗ ℕ} {A : Set (ℝ × Bool)}
    (hs : sOpt d = some s)
    (hfat : d ∈ (handoverRule f p j s).firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
      m f la t)
    (hmem : drawOf (m.sender, j) (handoverNumber f p la j s d) d ∈ A) :
    d ∈ (handoverOfOptMessage (m := m) (f := f) p la j hs_m hs_inv).sentIn Set.univ A := by
  refine ⟨t, Set.mem_univ t, Set.mem_iUnion.2 ⟨s, hs, hfat⟩, ?_⟩
  change drawOf (m.sender, j) (sentBefore _ m f la t d (m.sender, j)) d ∈ A
  rwa [← handoverNumber_eq hfat]

/-- Two `handoverOfOptMessage`s are pairwise disjoint whenever their `Option ℕ` block selectors
never simultaneously return the same `some s`. -/
theorem handoverOfOptMessage_disjoint [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {la : ℕ+}
    {j : H} {s₁ s₂ : Draw H R → Option ℕ} (hm₁ : Measurable s₁) (hi₁ : MaskInvariantFun s₁)
    (hm₂ : Measurable s₂) (hi₂ : MaskInvariantFun s₂)
    (hdis : ∀ d s, ¬ (s₁ d = some s ∧ s₂ d = some s)) (t : ℕ ×ₗ ℕ) :
    Disjoint ((handoverOfOptMessage (m := m) (f := f) p la j hm₁ hi₁).isAt t)
      ((handoverOfOptMessage (m := m) (f := f) p la j hm₂ hi₂).isAt t) := by
  refine Set.disjoint_left.2 fun d hd₁ hd₂ => ?_
  obtain ⟨a₁, ha₁, h1⟩ := Set.mem_iUnion.1 hd₁
  obtain ⟨a₂, ha₂, h2⟩ := Set.mem_iUnion.1 hd₂
  by_cases heq : a₁ = a₂
  · subst heq; exact hdis d a₁ ⟨ha₁, ha₂⟩
  · exact Set.disjoint_left.1 (freshOwnRule_disjoint_message
      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) la p
      (ToldConfig.ofTold m).capBlock m.sender j
      (fun s => handoverRule_decided f p j s) heq t) h1 h2

/-- A `handoverOfOptMessage` is disjoint from a `handoverOfMessage` whenever `sOpt` never
selects `some (sOf d)`. -/
theorem handoverOfOptMessage_disjoint_msg [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {la : ℕ+}
    {j : H} {sOpt : Draw H R → Option ℕ} (hm₁ : Measurable sOpt) (hi₁ : MaskInvariantFun sOpt)
    {sOf : Draw H R → ℕ} (hm₂ : Measurable sOf) (hi₂ : MaskInvariantFun sOf)
    (hdis : ∀ d, sOpt d ≠ some (sOf d)) (t : ℕ ×ₗ ℕ) :
    Disjoint ((handoverOfOptMessage (m := m) (f := f) p la j hm₁ hi₁).isAt t)
      ((handoverOfMessage (m := m) (f := f) p la j hm₂ hi₂).isAt t) := by
  refine Set.disjoint_left.2 fun d hd₁ hd₂ => ?_
  obtain ⟨a₁, ha₁, h1⟩ := Set.mem_iUnion.1 hd₁
  obtain ⟨a₂, ha₂, h2⟩ := Set.mem_iUnion.1 hd₂
  by_cases heq : a₁ = a₂
  · subst heq; exact hdis d (ha₁.trans (congrArg some ha₂.symm))
  · exact Set.disjoint_left.1 (freshOwnRule_disjoint_message
      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) la p
      (ToldConfig.ofTold m).capBlock m.sender j
      (fun s => handoverRule_decided f p j s) heq t) h1 h2

/-- Forward + receiver-host episode-clean condition for post-`0` trigger `r : Fin pl.K_L`
(`s_r = sTrig (r - 1)`, arriving before `u_{r.1}` under `GoodPiece0Jit` + `GoodPiece1Calm`). -/
def epCleanTrig [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (r : Fin pl.K_L) (d : Draw H R) : Prop :=
  let um := pl.gridTime b ((r.1 : ℤ) - 1) d
  let ur := pl.gridTime b (r.1 : ℤ) d
  (∀ t, um - pl.D_trig - blkHi1 m ≤ t → t ≤ um - pl.D_trig + pl.τ_can → FwdEpFree f j d t)
    ∧ ∀ t, um - pl.D_trig - blkHi1 m ≤ t → t ≤ ur → backlogM (d.hostPaused j) t = 0

/-- Delivery lemma for an episode-clean post-`0` trigger `r : Fin pl.K_L`: under `GoodPiece0Jit`,
`GoodPiece1Calm`, and `epCleanTrig`, if trigger `s_r = rTrig r.1` does NOT arrive strictly before
`u_{r.1}`, then `d.dropped s_r = true ∨ D_pkt_tr < d.pktJitter s_r`. -/
theorem postTrig_deliver_or_bad [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp esp) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b K_start M_trig : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hgood0 : GoodPiece0Jit ps w la b d)
    (hcalm1 : GoodPiece1Calm sp ps la b K_start M_trig d)
    {D_pkt_tr : ℝ}
    (hD_pkt_lt : D_pkt_tr < pl.D_trig + pl.tickLo - pl.τ_can - f.roundTrip m.sender j
        - ps.D_txF - ps.D_ownF - ps.D_rxj)
    (r : Fin pl.K_L) (hep : epCleanTrig pl b r d) :
    let s_r := rTrig pl b (postTrigKt pl.K_L) r.1 d
    (CanSend (ToldConfig.ofTold m) p w la j s_r
        ∧ ¬ d.lost f m.sender j (w.source.handed s_r) (handoverNumber f p la j s_r d)
        ∧ d.observed f m.sender j (w.source.handed s_r) (handoverNumber f p la j s_r d)
            < pl.gridTime b (r.1 : ℤ) d)
      ∨ (CanSend (ToldConfig.ofTold m) p w la j s_r
          ∧ (d.dropped m.sender j (handoverNumber f p la j s_r d) = true
              ∨ D_pkt_tr < d.pktJitter m.sender j (handoverNumber f p la j s_r d))) := by
  intro s_r
  have hd := hR.regular
  have hsh := hR.shaped
  have hr_lt : r.1 < pl.K_L + 1 := Nat.lt_succ_of_lt r.2
  have hs_eq : s_r = pl.sTrig b ((r.1 : ℤ) - 1) d :=
    rTrig_eq_sTrig_of_regular pl su.htick b (postTrigKt pl.K_L)
      (fun _ => by simp [postTrigKt]) (fun a c hac => by unfold postTrigKt; simp at hac ⊢; omega)
      hd hr_lt
  have hge_m1 : (-1 : ℤ) ≤ (r.1 : ℤ) - 1 := by omega
  obtain ⟨hbc_pos, hb_lt_sr⟩ := sTrig_gt_b_of_ge_neg_one pl su.htick (b := b) hd hge_m1
  rw [← hs_eq] at hb_lt_sr
  set um := pl.gridTime b ((r.1 : ℤ) - 1) d
  set ur := pl.gridTime b (r.1 : ℤ) d
  obtain ⟨hcap_le, hcap_ge⟩ :=
    blockCountAtM_pred_bounds hd (by omega : 1 ≤ blockCountAtM f d (um - pl.D_trig))
  have hcap_le' : d.captureAt f ((s_r + 1) * m.devBlockSize none - 1) ≤ um - pl.D_trig := by
    simpa only [hs_eq, WifiArqPlan.sTrig] using hcap_le
  have hcap_ge' :
      um - pl.D_trig - blkHi1 m ≤ d.captureAt f ((s_r + 1) * m.devBlockSize none - 1) := by
    have h1 : um - pl.D_trig - d.captureAt f ((s_r + 1) * m.devBlockSize none - 1) ≤ blkHi1 m := by
      unfold blkHi1; simpa only [hs_eq, WifiArqPlan.sTrig] using hcap_ge
    linarith
  have hcap_le_rd : d.captureAt f ((s_r + 1) * m.devBlockSize none - 1) ≤ readyAtM f s_r d := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s_r) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hrd_le : readyAtM f s_r d
      ≤ d.captureAt f ((s_r + 1) * m.devBlockSize none - 1) + pl.τ_can := by
    have h := hcalm1.2.2.2.2.2.2.2 ⟨r.1, hr_lt⟩
    simpa only [Draw.captureAtM_eq hd, s_r] using h
  have hfep : FwdEpFree f j d (readyAtM f s_r d) :=
    hep.1 (readyAtM f s_r d) (by linarith) (by linarith)
  have hhand_eq : w.source.handed s_r = readyAtM f s_r d := by
    rw [handed_eq_handedAtM hB su.hex hd hsh s_r]
    change readyAtM f s_r d + backlogM (d.hostPaused m.sender) (readyAtM f s_r d) = readyAtM f s_r d
    rw [hfep.1, add_zero]
  have hkept : w.source.kept s_r = true := by
    rw [hB.toDevices.capture_kept s_r, hB.toDevices.capture_first,
      devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
    have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
    have h1 : (s_r + 1) * m.devBlockSize none - 1
        < (s_r + m.captureBuffer) * m.devBlockSize none := by
      have : (s_r + 1) * m.devBlockSize none ≤ (s_r + m.captureBuffer) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have hpos : 1 ≤ (s_r + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s_r) hbs
      omega
    have hdev_diff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
    have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
        ≤ (((s_r + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - (((s_r + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hmul : (m.captureBuffer - 1) * m.devBlockSize none
          = (s_r + m.captureBuffer) * m.devBlockSize none - (s_r + 1) * m.devBlockSize none := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
    have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
        = Real.exp (-m.clockTolerance)
          * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
      unfold WifiArqPlan.blkLo; ring
    unfold Draw.captureAt at *; linarith [cp.hτ_lt_capBuf]
  have hcan : CanSend (ToldConfig.ofTold m) p w la j s_r :=
    canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept su.hmsg_fr su.hfr_fr su.hN_fr
  set q := handoverNumber f p la j s_r d
  by_cases hbad : d.dropped m.sender j q = true ∨ D_pkt_tr < d.pktJitter m.sender j q
  · exact Or.inr ⟨hcan, hbad⟩
  push Not at hbad
  obtain ⟨hndrop, hpkt_le⟩ := hbad
  obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep q
  have hnlost : ¬ d.lost f m.sender j (w.source.handed s_r) q := by
    rw [hhand_eq, hlost_iff]; exact hndrop
  -- Bound `tCap b ≤ readyAtM s_r ≤ arr ≤ ur ≤ tCap b + L` to apply `GoodPiece0Jit` redrawn bounds!
  have htcap_le_cap : pl.tCap b d ≤ d.captureAt f ((s_r + 1) * m.devBlockSize none - 1) := by
    unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
    have hsm : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm.le_iff_le.1 ?_; rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    have hidx : b * m.devBlockSize none ≤ (s_r + 1) * m.devBlockSize none - 1 := by
      have hbs := m.devBlockSize_pos none
      have : (b + 1) * m.devBlockSize none ≤ (s_r + 1) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have : b * m.devBlockSize none + m.devBlockSize none = (b + 1) * m.devBlockSize none := by
        ring
      omega
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
  have hur_le_end : ur ≤ pl.tCap b d + L := by
    have hfit := gridTime_post_fit pl su.htick (b := b) hd (k := (r.1 : ℤ)) (by exact_mod_cast r.2)
    linarith [pl.hD_rev, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
  have hstep_lo : um + pl.tickLo ≤ ur := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b
      (k₁ := (r.1 : ℤ) - 1) (k₂ := (r.1 : ℤ)) (by omega)).1
    have hsub : (((r.1 : ℤ) - ((r.1 : ℤ) - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul] at h1; linarith
  have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
    have := mul_le_mul_of_nonneg_right (hd.split_mem m.sender j).2.le
      (f.roundTrip_pos m.sender j).le
    linarith
  have hrd_le_end : readyAtM f s_r d ≤ pl.tCap b d + L := by
    have htk_nn : 0 ≤ pl.tickLo := mul_nonneg (Real.exp_pos _).le su.htick.le
    have htx0 : 0 ≤ d.txJitter m.sender (readyAtM f s_r d) := by
      unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
    have hown0 : 0 ≤ d.jitter m.sender j (readyAtM f s_r d) := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    have hrx0 : 0 ≤ d.rxJitter j (readyAtM f s_r d) := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
    have h1 : readyAtM f s_r d ≤ um - pl.D_trig + pl.τ_can := by linarith
    have h2 : 0 ≤ ps.D_txF + ps.D_ownF + ps.D_rxj := by
      linarith [ps.hD_txF, ps.hD_ownF, ps.hD_rxj]
    have hpkt0 := hd.pktJitter_nonneg m.sender j q
    linarith [f.roundTrip_pos m.sender j]
  have hjit_rd := hgood0.2.2.2.1 (readyAtM f s_r d) (htcap_le_cap.trans hcap_le_rd) hrd_le_end
  set arr := d.arrivesAtRx f m.sender j (readyAtM f s_r d) q
  have harr_ge : readyAtM f s_r d ≤ arr := by
    rw [harr_eq]
    have htx0 : 0 ≤ d.txJitter m.sender (readyAtM f s_r d) := by
      unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
    have hown0 : 0 ≤ d.jitter m.sender j (readyAtM f s_r d) := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    have hsp0 := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have hpkt0 := hd.pktJitter_nonneg m.sender j q
    linarith
  have harr_lt_ur : arr + ps.D_rxj < ur := by
    rw [harr_eq]; linarith [hjit_rd.1, hjit_rd.2.1]
  have hjit_arr := hgood0.2.2.2.1 arr ((htcap_le_cap.trans hcap_le_rd).trans harr_ge)
    (by linarith [ps.hD_rxj])
  have hrch_lt_ur : d.reaches f m.sender j (readyAtM f s_r d) q < ur := by
    rw [hrch_eq]; linarith [hjit_arr.2.2]
  have hrch_ge : um - pl.D_trig - blkHi1 m ≤ d.reaches f m.sender j (readyAtM f s_r d) q := by
    rw [hrch_eq]
    have hrx0 : 0 ≤ d.rxJitter j arr := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
    linarith
  have hhpj0 : backlogM (d.hostPaused j) (d.reaches f m.sender j (readyAtM f s_r d) q) = 0 :=
    hep.2 _ hrch_ge hrch_lt_ur.le
  have hobs_lt : d.observed f m.sender j (w.source.handed s_r) q < ur := by
    rw [hhand_eq]; unfold Draw.observed
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j), hhpj0, add_zero]
    exact hrch_lt_ur
  exact Or.inl ⟨hcan, hnlost, hobs_lt⟩

open Classical in
/-- Strictly increasing list of episode-clean post-`0` trigger indices in `Fin K_L`. -/
def cleanTrigList (K_L : ℕ) (epClean : Fin K_L → Draw H R → Prop) (d : Draw H R) :
    List (Fin K_L) :=
  (List.finRange K_L).filter fun r => decide (epClean r d)

open Classical in
theorem cleanTrigList_pairwise_lt (K_L : ℕ) (epClean : Fin K_L → Draw H R → Prop) (d : Draw H R) :
    (cleanTrigList K_L epClean d).Pairwise (· < ·) := by
  have hfr : (List.finRange K_L).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.getElem_finRange]
    exact Fin.mk_lt_mk.2 hlt
  exact List.Pairwise.filter _ hfr

open Classical in
theorem cleanTrigList_length_le (K_L : ℕ) (epClean : Fin K_L → Draw H R → Prop) (d : Draw H R) :
    (cleanTrigList K_L epClean d).length ≤ K_L := by
  unfold cleanTrigList
  exact (List.length_filter_le _ _).trans (by simp)

open Classical in
/-- `idx`-th episode-clean post-`0` trigger block (`none` if fewer than `idx + 1` exist). -/
def cleanTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (epClean : Fin pl.K_L → Draw H R → Prop)
    (idx : Fin pl.K_L) (d : Draw H R) : Option ℕ :=
  ((cleanTrigList pl.K_L epClean d)[idx.1]?).map fun r => rTrig pl b (postTrigKt pl.K_L) r.1 d

open Classical in
theorem cleanTrigOpt_gt_b {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {b : ℕ} {epClean : Fin pl.K_L → Draw H R → Prop}
    {idx : Fin pl.K_L} {d : Draw H R} {s : ℕ}
    (hs : cleanTrigOpt pl b epClean idx d = some s) : b < s := by
  unfold cleanTrigOpt at hs
  cases hget : (cleanTrigList pl.K_L epClean d)[idx.1]? with
  | none => rw [hget] at hs; cases hs
  | some r =>
    rw [hget] at hs; simp only [Option.map_some, Option.some.injEq] at hs
    rw [← hs]; exact rTrig_gt_b pl b (postTrigKt pl.K_L) r.1 d

open Classical in
theorem cleanTrigOpt_ge_rTrig0 {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {epClean : Fin pl.K_L → Draw H R → Prop}
    {idx : Fin pl.K_L} {d : Draw H R} {s : ℕ}
    (hs : cleanTrigOpt pl b epClean idx d = some s) :
    rTrig pl b (postTrigKt pl.K_L) 0 d ≤ s := by
  unfold cleanTrigOpt at hs
  cases hget : (cleanTrigList pl.K_L epClean d)[idx.1]? with
  | none => rw [hget] at hs; cases hs
  | some r =>
    rw [hget] at hs; simp only [Option.map_some, Option.some.injEq] at hs
    rw [← hs]
    rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
    · rw [h0]
    · exact (rTrig_strictMono pl b (postTrigKt pl.K_L) hpos d).le

open Classical in
theorem cleanTrigOpt_lt_of_lt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {epClean : Fin pl.K_L → Draw H R → Prop}
    {i₁ i₂ : Fin pl.K_L} (hlt : i₁ < i₂) {d : Draw H R} {s₁ s₂ : ℕ}
    (h1 : cleanTrigOpt pl b epClean i₁ d = some s₁)
    (h2 : cleanTrigOpt pl b epClean i₂ d = some s₂) : s₁ < s₂ := by
  unfold cleanTrigOpt at h1 h2
  cases hg1 : (cleanTrigList pl.K_L epClean d)[i₁.1]? with
  | none => rw [hg1] at h1; cases h1
  | some r₁ =>
    cases hg2 : (cleanTrigList pl.K_L epClean d)[i₂.1]? with
    | none => rw [hg2] at h2; cases h2
    | some r₂ =>
      rw [hg1] at h1; rw [hg2] at h2
      simp only [Option.map_some, Option.some.injEq] at h1 h2
      rw [← h1, ← h2]
      have hlen1 : i₁.1 < (cleanTrigList pl.K_L epClean d).length := by
        by_contra hge; rw [List.getElem?_eq_none (not_lt.1 hge)] at hg1; cases hg1
      have hlen2 : i₂.1 < (cleanTrigList pl.K_L epClean d).length := by
        by_contra hge; rw [List.getElem?_eq_none (not_lt.1 hge)] at hg2; cases hg2
      have hr1 : (cleanTrigList pl.K_L epClean d)[i₁.1] = r₁ := by
        rw [List.getElem?_eq_getElem hlen1] at hg1; exact Option.some.inj hg1
      have hr2 : (cleanTrigList pl.K_L epClean d)[i₂.1] = r₂ := by
        rw [List.getElem?_eq_getElem hlen2] at hg2; exact Option.some.inj hg2
      have hr_lt : r₁ < r₂ := by
        rw [← hr1, ← hr2]
        exact List.pairwise_iff_getElem.1 (cleanTrigList_pairwise_lt pl.K_L epClean d)
          i₁.1 i₂.1 hlen1 hlen2 hlt
      exact rTrig_strictMono pl b (postTrigKt pl.K_L) hr_lt d

open Classical in
theorem cleanTrigOpt_maskDraw [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ)
    {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d}) (idx : Fin pl.K_L) :
    MaskInvariantFun (cleanTrigOpt pl b epClean idx) := fun c d => by
  have hlist : cleanTrigList pl.K_L epClean (maskDraw c d) = cleanTrigList pl.K_L epClean d := by
    unfold cleanTrigList
    congr 1; funext r
    have heq : epClean r (maskDraw c d) ↔ epClean r d := (hep_inv r).2 c d
    by_cases h : epClean r d <;> simp [h, heq]
  unfold cleanTrigOpt; rw [hlist]
  cases (cleanTrigList pl.K_L epClean d)[idx.1]? with
  | none => rfl
  | some r => simp only [Option.map_some, rTrig_maskDraw]

open Classical in
theorem measurable_cleanTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d}) (idx : Fin pl.K_L) :
    Measurable (cleanTrigOpt pl b epClean idx) := by
  have hget_aux : ∀ (l : List (Fin pl.K_L)) (n : ℕ),
      Measurable fun d : Draw H R => (l.filter fun r => decide (epClean r d))[n]? := by
    intro l; induction l with
    | nil => intro n; exact measurable_const
    | cons a l ih =>
      intro n
      have heq : (fun d : Draw H R => ((a :: l).filter fun r => decide (epClean r d))[n]?)
          = fun d => if epClean a d then
              (match n with | 0 => some a | m + 1 => (l.filter fun r => decide (epClean r d))[m]?)
            else (l.filter fun r => decide (epClean r d))[n]? := by
        funext d; by_cases h : epClean a d
        · cases n <;> simp [h]
        · simp [h]
      rw [heq]
      refine Measurable.ite (hep_m a) ?_ (ih n)
      cases n with
      | zero => exact measurable_const
      | succ m => exact ih m
  have hget_m : Measurable fun d : Draw H R => (cleanTrigList pl.K_L epClean d)[idx.1]? :=
    hget_aux (List.finRange pl.K_L) idx.1
  -- Rewrite as a finite case split over `r : Fin pl.K_L`!
  have heq : cleanTrigOpt pl b epClean idx
      = fun d => match (cleanTrigList pl.K_L epClean d)[idx.1]? with
          | none => none
          | some r => some (rTrig pl b (postTrigKt pl.K_L) r.1 d) := by
    funext d; unfold cleanTrigOpt; cases (cleanTrigList pl.K_L epClean d)[idx.1]? <;> rfl
  rw [heq]
  have hpair : Measurable fun d : Draw H R =>
      ((cleanTrigList pl.K_L epClean d)[idx.1]?,
        fun r : Fin pl.K_L => rTrig pl b (postTrigKt pl.K_L) r.1 d) :=
    hget_m.prodMk (measurable_pi_iff.2 fun r => measurable_rTrig pl b (postTrigKt pl.K_L) r.1)
  have hcomb : Measurable fun z : Option (Fin pl.K_L) × (Fin pl.K_L → ℕ) =>
      match z.1 with | none => none | some r => some (z.2 r) :=
    measurable_from_prod_countable_right fun o => by
      cases o with
      | none => exact measurable_const
      | some r => exact measurable_from_top.comp (measurable_pi_apply r)
  exact hcomb.comp hpair

open Classical in
/-- `idx`-th episode-clean post-`0` trigger `ChosenMessage`. -/
def cleanTrigChosen [Countable H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d})
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d}) (idx : Fin pl.K_L) :
    ChosenMessage (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la) :=
  handoverOfOptMessage p la j (measurable_cleanTrigOpt pl b hep_m idx)
    (cleanTrigOpt_maskDraw pl b hep_inv idx)

open Classical in
theorem cleanTrigChosen_disjoint [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ)
    {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d})
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d})
    {i₁ i₂ : Fin pl.K_L} (hne : i₁ ≠ i₂) (t : ℕ ×ₗ ℕ) :
    Disjoint ((cleanTrigChosen pl la b hep_m hep_inv i₁).isAt t)
      ((cleanTrigChosen pl la b hep_m hep_inv i₂).isAt t) :=
  handoverOfOptMessage_disjoint _ _ _ _ (fun d s ⟨h1, h2⟩ => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl s (cleanTrigOpt_lt_of_lt pl hlt h1 h2)
    · exact lt_irrefl s (cleanTrigOpt_lt_of_lt pl hgt h2 h1)) t

open Classical in
/-- Length of the longest leading prefix of `cleanTrigChosen` landing in `A_tr`. -/
def cleanTrigCount [Countable H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d})
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d})
    (A_tr : Set (ℝ × Bool)) (d : Draw H R) : ℕ :=
  if h : ∃ idx : Fin pl.K_L, d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr
  then (Finset.univ.filter fun idx : Fin pl.K_L =>
      d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr).min'
      (by obtain ⟨idx, hidx⟩ := h; exact ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hidx⟩⟩)
  else pl.K_L

open Classical in
theorem cleanTrigCount_le [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ)
    {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d})
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d})
    (A_tr : Set (ℝ × Bool)) (d : Draw H R) :
    cleanTrigCount pl la b hep_m hep_inv A_tr d ≤ pl.K_L := by
  unfold cleanTrigCount
  split_ifs with h
  · exact (Fin.isLt _).le
  · exact le_rfl

open Classical in
theorem cleanTrigCount_chain [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ)
    {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d})
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d})
    (A_tr : Set (ℝ × Bool)) (d : Draw H R) (k : Fin pl.K_L)
    (hk : k.1 + 1 ≤ cleanTrigCount pl la b hep_m hep_inv A_tr d)
    (i : Fin pl.K_L) (hi : i.1 ≤ k.1) :
    d ∈ (cleanTrigChosen pl la b hep_m hep_inv i).sentIn Set.univ A_tr := by
  by_contra hnot
  have hex : ∃ idx : Fin pl.K_L,
      d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr := ⟨i, hnot⟩
  unfold cleanTrigCount at hk
  rw [dite_eq_left hex] at hk
  have hle := Finset.min'_le
    (Finset.univ.filter fun idx : Fin pl.K_L =>
      d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr)
    i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩)
  have hle' : ((Finset.univ.filter fun idx : Fin pl.K_L =>
      d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr).min' _).1 ≤ i.1 := hle
  omega

open Classical in
/-- **Unified post-`0` slack conservation with clean-trigger geometric chain
(`wifi_post_clean_trig_conservation`):**
eliminates any `k_start` case split and any double-counting of episode-dirty post-`0` ticks,
valid unconditionally whether any post-`0` trigger succeeds or all fail! -/
theorem wifi_post_clean_trig_conservation [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    {esp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp esp) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b K_start M_trig : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hkept_b : w.source.brings b ≠ [])
    (hgood0 : GoodPiece0Jit ps w la b d)
    (hcalm1 : GoodPiece1Calm sp ps la b K_start M_trig d)
    (hgood_red : GoodRedBSlack cp b d)
    {D_pkt_tr : ℝ}
    (hD_pkt_lt : D_pkt_tr < pl.D_trig + pl.tickLo - pl.τ_can - f.roundTrip m.sender j
        - ps.D_txF - ps.D_ownF - ps.D_rxj)
    {epClean : Fin pl.K_L → Draw H R → Prop}
    (hep_m : ∀ r, MeasurableSet {d | epClean r d})
    (hep_inv : ∀ r, MaskInvariant {d | epClean r d})
    (hep_imp : ∀ r, epClean r d → epCleanTrig pl b r d) :
    let W_jit_post := ∑ q ∈ Finset.Ico (0 : ℤ) (qPostCount pl : ℤ),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJitPost sp la b q l d).card
    let Eb_jit_card := ((Finset.range (N_cd pl)).filter fun c => EvEbJit cp la b c d).card
    let A_tr : Set (ℝ × Bool) := {z | z.2 = true ∨ D_pkt_tr < z.1}
    p.arqBatchCap * pl.K_L
      ≤ (QAlive pl w la b d (pl.z0 b d)).card
        + W_jit_post
        + (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap * Eb_jit_card
        + p.arqBatchCap * cleanTrigCount pl la b hep_m hep_inv A_tr d
        + p.arqBatchCap * ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ epClean r d)).card
        + p.arqBatchCap * ((Finset.Ico (-3 : ℤ) (pl.K_L : ℤ)).filter fun k =>
            EvRevPos cp la b k d).card := by
  intro W_jit_post Eb_jit_card A_tr
  let TrigOk : Fin pl.K_L → Prop := fun r =>
    let s_r := rTrig pl b (postTrigKt pl.K_L) r.1 d
    CanSend (ToldConfig.ofTold m) p w la j s_r
      ∧ ¬ d.lost f m.sender j (w.source.handed s_r) (handoverNumber f p la j s_r d)
      ∧ d.observed f m.sender j (w.source.handed s_r) (handoverNumber f p la j s_r d)
          < pl.gridTime b (r.1 : ℤ) d
  -- Key helper: if every `r' < k` fails `TrigOk`, then all episode-clean `r' < k` form a
  -- leading prefix of `cleanTrigList` whose `cleanTrigChosen` all land in `A_tr`!
  have hprefix_le : ∀ k ≤ pl.K_L, (∀ r : Fin pl.K_L, r.1 < k → ¬ TrigOk r) →
      ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < k ∧ epClean r d).card
        ≤ cleanTrigCount pl la b hep_m hep_inv A_tr d := by
    intro k hk hfail_k
    let cl := cleanTrigList pl.K_L epClean d
    let S_cl := (Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < k ∧ epClean r d
    have hcl_nodup : cl.Nodup := (cleanTrigList_pairwise_lt pl.K_L epClean d).imp ne_of_lt
    -- Every `r ∈ S_cl` lies in `cl` and appears BEFORE every element of `cl` with `r'.1 ≥ k`.
    have hmem_cl : ∀ r : Fin pl.K_L, r ∈ cl ↔ epClean r d := fun r => by
      simp [cl, cleanTrigList, List.mem_finRange]
    have hcard_eq : S_cl.card = (cl.filter fun r => decide (r.1 < k)).length := by
      have hnd : (cl.filter fun r => decide (r.1 < k)).Nodup :=
        List.filter_sublist.nodup hcl_nodup
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext r
      simp [S_cl, hmem_cl, and_comm]
    -- Because `cl` is strictly increasing, the first `S_cl.card` entries of `cl` all have `.1 < k`!
    have hlen_ge : S_cl.card ≤ cl.length := by
      rw [hcard_eq]; exact List.length_filter_le _ _
    have hlt_at : ∀ idx : ℕ, idx < S_cl.card →
        ∃ hlen : idx < cl.length, (cl[idx]).1 < k := by
      intro idx hidx
      have hlen : idx < cl.length := lt_of_lt_of_le hidx hlen_ge
      refine ⟨hlen, ?_⟩
      by_contra hge; push Not at hge
      have hall_ge : ∀ j (hj : j < cl.length), idx ≤ j → k ≤ (cl[j]).1 := fun j hj hij => by
        rcases hij.eq_or_lt with rfl | hlt
        · exact hge
        · have hlt_r := List.pairwise_iff_getElem.1
            (cleanTrigList_pairwise_lt pl.K_L epClean d) idx j hlen hj hlt
          exact hge.trans (Fin.lt_def.1 hlt_r).le
      have hsub : (cl.filter fun r => decide (r.1 < k)).length ≤ idx := by
        have htake : cl.filter (fun r => decide (r.1 < k))
            = (cl.take idx).filter (fun r => decide (r.1 < k)) := by
          conv_lhs => rw [← List.take_append_drop idx cl]
          rw [List.filter_append]
          have hdrop0 : (cl.drop idx).filter (fun r => decide (r.1 < k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro r hr
            obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hr
            have hlt_d : idx + t < cl.length := by
              rw [List.length_drop] at ht; omega
            rw [List.getElem_drop]
            simp only [decide_eq_true_eq, not_lt]
            exact hall_ge (idx + t) hlt_d (Nat.le_add_right idx t)
          rw [hdrop0, List.append_nil]
        rw [htake]
        exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
      omega
    -- Every `idx < S_cl.card` lands in `A_tr`!
    have hsent : ∀ idx : Fin pl.K_L, idx.1 < S_cl.card →
        d ∈ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr := by
      intro idx hidx
      obtain ⟨hlen, hr_lt⟩ := hlt_at idx.1 hidx
      set r := cl[idx.1]
      have hr_ep : epClean r d := (hmem_cl r).1 (List.getElem_mem hlen)
      have hopt : cleanTrigOpt pl b epClean idx d
          = some (rTrig pl b (postTrigKt pl.K_L) r.1 d) := by
        unfold cleanTrigOpt; simp only [cl, List.getElem?_eq_getElem hlen, Option.map_some, r]
      rcases postTrig_deliver_or_bad ps su hB hR hgood0 hcalm1 hD_pkt_lt r (hep_imp r hr_ep) with
        hok | ⟨hcan, hbad⟩
      · exact absurd hok (hfail_k r hr_lt)
      · obtain ⟨n_s, l_s, _, _, _, _, hfat, -, -, -⟩ := handoverNumber_spec_cs hR su.hj_rem hcan
        exact handoverOfOptMessage_sentIn _ _ hopt hfat hbad
    by_contra hlt_c; push Not at hlt_c
    have hex : ∃ idx : Fin pl.K_L,
        d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr := by
      by_contra hno
      unfold cleanTrigCount at hlt_c
      rw [dite_eq_right hno] at hlt_c
      have hle_tot : S_cl.card ≤ pl.K_L :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      dsimp only [S_cl] at hle_tot hlt_c
      omega
    unfold cleanTrigCount at hlt_c
    rw [dite_eq_left hex] at hlt_c
    set T_miss := Finset.univ.filter fun idx : Fin pl.K_L =>
      d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx).sentIn Set.univ A_tr
    have hT_ne : T_miss.Nonempty := by
      obtain ⟨idx, hidx⟩ := hex; exact ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hidx⟩⟩
    set idx0 : Fin pl.K_L := T_miss.min' hT_ne
    have hnot0 : d ∉ (cleanTrigChosen pl la b hep_m hep_inv idx0).sentIn Set.univ A_tr :=
      (Finset.mem_filter.1 (Finset.min'_mem T_miss hT_ne)).2
    exact hnot0 (hsent idx0 hlt_c)
  -- Split on whether ANY post-`0` trigger `r : Fin pl.K_L` succeeds!
  by_cases hex_ok : ∃ r : Fin pl.K_L, TrigOk r
  · let S_ok := (Finset.univ : Finset (Fin pl.K_L)).filter TrigOk
    have hne_ok : S_ok.Nonempty := by
      obtain ⟨r, hr⟩ := hex_ok; exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    let r_star : Fin pl.K_L := S_ok.min' hne_ok
    have hr_ok : TrigOk r_star := (Finset.mem_filter.1 (Finset.min'_mem S_ok hne_ok)).2
    have hfail_lt : ∀ r : Fin pl.K_L, r.1 < r_star.1 → ¬ TrigOk r := fun r hlt hok => by
      have hle := Finset.min'_le S_ok r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hok⟩)
      have hle' : r_star.1 ≤ r.1 := hle
      omega
    have hcons := wifi_post_conservation_slack sp cp su hB hR htame3 htame_ms0 htame_cs hcms hcch
      hnot_held hkept_b hgood0.1 hgood_red hcalm1.2.2.2.2.1 hgood0.2.2.2.2.1
      hgood0.2.2.2.2.2.2.1 hgood0.2.2.2.2.2.2.2.1 r_star.2.le
      (rTrig_gt_b pl b (postTrigKt pl.K_L) r_star.1 d) hr_ok.1 hr_ok.2.1 hr_ok.2.2
    -- Partition `Fin pl.K_L` at `r_star.1` with ZERO overlap!
    have hpre_split : r_star.1
        = ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < r_star.1 ∧ epClean r d).card
          + ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
              r.1 < r_star.1 ∧ ¬ epClean r d).card := by
      have h1 : ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < r_star.1).card
          = r_star.1 := by
        have hbij : ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < r_star.1).image
            Fin.val = Finset.range r_star.1 := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hn => ⟨⟨n, lt_trans hn r_star.2⟩, hn, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < r_star.1)
        (p := fun r => epClean r d)
      simp only [Finset.filter_filter] at h2; omega
    have hpost_card_le : ((Finset.Ico (r_star.1 : ℤ) (pl.K_L : ℤ)).filter fun k =>
          ¬ IsCleanTickPostSlack sp cp la b k d).card
        ≤ ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            r_star.1 ≤ r.1 ∧ ¬ IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d).card := by
      let φ : ℤ → Fin pl.K_L := fun k =>
        if h : 0 ≤ k ∧ k.toNat < pl.K_L then ⟨k.toNat, h.2⟩
        else ⟨0, by have := pl.hKL_pos; omega⟩
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro k hk
        obtain ⟨hkI, hnc⟩ := Finset.mem_filter.1 hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hkI
        have hcond : 0 ≤ k ∧ k.toNat < pl.K_L := ⟨by omega, by omega⟩
        have hkeq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hcond.1
        change φ k ∈ _
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [φ, dite_eq_left hcond]
        exact ⟨by omega, by simpa [hkeq] using hnc⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hk₁).1
        obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.1 (Finset.mem_filter.1 hk₂).1
        have hc1 : 0 ≤ k₁ ∧ k₁.toNat < pl.K_L := ⟨by omega, by omega⟩
        have hc2 : 0 ≤ k₂ ∧ k₂.toNat < pl.K_L := ⟨by omega, by omega⟩
        simp only [φ, dite_eq_left hc1, dite_eq_left hc2, Fin.mk.injEq] at heq
        omega
    have hdisj_dirty : ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            r.1 < r_star.1 ∧ ¬ epClean r d).card
          + ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
              r_star.1 ≤ r.1 ∧ ¬ IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d).card
        ≤ ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ epClean r d)).card := by
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < r_star.1 ∧ ¬ epClean r d)
          ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            r_star.1 ≤ r.1 ∧ ¬ IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        have a1 := (Finset.mem_filter.1 h1).2.1
        have a2 := (Finset.mem_filter.1 h2).2.1
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun r hr => ?_
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hr with h1 | h2
      · intro ⟨_, hep⟩; exact (Finset.mem_filter.1 h1).2.2 hep
      · intro ⟨hcl, _⟩; exact (Finset.mem_filter.1 h2).2.2 hcl
    have hpref := hprefix_le r_star.1 r_star.2.le hfail_lt
    have hKL_eq : pl.K_L = (pl.K_L - r_star.1) + r_star.1 := by omega
    have hmul_KL : p.arqBatchCap * pl.K_L
        = p.arqBatchCap * (pl.K_L - r_star.1) + p.arqBatchCap * r_star.1 := by
      conv_lhs => rw [hKL_eq]
      rw [Nat.mul_add]
    have hmul_rs : p.arqBatchCap * r_star.1
        = p.arqBatchCap * ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
              r.1 < r_star.1 ∧ epClean r d).card
          + p.arqBatchCap * ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
              r.1 < r_star.1 ∧ ¬ epClean r d).card := by
      conv_lhs => rw [hpre_split]
      rw [Nat.mul_add]
    have hmul_pref := Nat.mul_le_mul_left p.arqBatchCap hpref
    have hmul_post := Nat.mul_le_mul_left p.arqBatchCap hpost_card_le
    have hmul_dirty := Nat.mul_le_mul_left p.arqBatchCap hdisj_dirty
    rw [Nat.mul_add] at hmul_dirty
    dsimp only [W_jit_post, Eb_jit_card] at hcons ⊢
    omega
  · push Not at hex_ok
    have hpref := hprefix_le pl.K_L le_rfl (fun r _ => hex_ok r)
    have hsplit : pl.K_L
        = ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < pl.K_L ∧ epClean r d).card
          + ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => ¬ epClean r d).card := by
      have h1 : ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => r.1 < pl.K_L ∧ epClean r d)
          = (Finset.univ : Finset (Fin pl.K_L)).filter fun r => epClean r d := by
        ext r; simp
      rw [h1]
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin pl.K_L))) (p := fun r => epClean r d)
      rw [Finset.card_univ, Fintype.card_fin] at h2; omega
    have hsub_d : ((Finset.univ : Finset (Fin pl.K_L)).filter fun r => ¬ epClean r d).card
        ≤ ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ epClean r d)).card :=
      Finset.card_le_card fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun ⟨_, hep⟩ => (Finset.mem_filter.1 hr).2 hep⟩
    have hle_KL : pl.K_L ≤ cleanTrigCount pl la b hep_m hep_inv A_tr d
        + ((Finset.univ : Finset (Fin pl.K_L)).filter fun r =>
            ¬ (IsCleanTickPostSlack sp cp la b (r.1 : ℤ) d ∧ epClean r d)).card := by omega
    have hmul := Nat.mul_le_mul_left p.arqBatchCap hle_KL
    rw [Nat.mul_add] at hmul
    omega

end CleanTrigChain

/-! ## Section 3 — Deterministic 6-Case Split of `b0` Lost -/

section B0LostSplit

variable {H : Type} {R : ℕ}

/-- **Deterministic 6-case split of `b0` lost (`b0_lost_six_cases`):**
under `GoodPiece0Jit`, `hp0(cap + τ_can) ≤ H_hp0_b`, `hH_hp0_cap`, and `d.lost b0`, splits
into 7 explicit cases anchored at the `baseParts`-determined timestamp `t_b0 := readyAtM f b d`:
1. `drop`: `b0` lands in `(handoverOfMessage (fun _ => b)).sentIn univ {z | z.2 = true}`;
2. `outF`: `0 < backlogM (d.outage m.sender j) t_b0`;
3. `hp0`: `0 < backlogM (d.hostPaused m.sender) t_b0`;
4. `ms0 & slF`: `0 < backlogM (d.mediumStorm m.sender) t_b0 ∧ 0 < backlogM (d.stormLoss ...) t_b0`;
5. `cs & slF`: `0 < backlogM d.channelStorm (t_b0 + c0) ∧ 0 < backlogM (d.stormLoss ...) t_b0`;
6a. `H_lpF_cap < backlogM (d.linkPaused m.sender j) t_b0`;
6b. `0 < backlogM (d.linkPaused m.sender j) t_b0 ∧ 0 < d.outage m.sender j (t_b0 + H_lpF_cap)
    - d.outage m.sender j t_b0`. -/
theorem b0_lost_six_cases [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp esp) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hgood0 : GoodPiece0Jit ps w la b d) {H_hp0_b H_lpF_cap : ℝ}
    (hhp0_b : backlogM (d.hostPaused m.sender)
      (d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can) ≤ H_hp0_b)
    (hH_hp0_cap : pl.τ_can + H_hp0_b < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo)
    (hH_lpF : 0 < H_lpF_cap)
    (hlost : d.lost f m.sender j (w.source.handed b) (handoverNumber f p la j b d)) :
    let t_b0 := readyAtM f b d
    let c0 := (1 / 2 : ℝ) * f.roundTrip m.sender m.sender
    d ∈ (handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b) measurable_const
          (fun _ _ => rfl)).sentIn Set.univ {z : ℝ × Bool | z.2 = true}
      ∨ 0 < backlogM (d.outage m.sender j) t_b0
      ∨ 0 < backlogM (d.hostPaused m.sender) t_b0
      ∨ (0 < backlogM (d.mediumStorm m.sender) t_b0 ∧ 0 < backlogM (d.stormLoss m.sender j) t_b0)
      ∨ (0 < backlogM d.channelStorm (t_b0 + c0) ∧ 0 < backlogM (d.stormLoss m.sender j) t_b0)
      ∨ H_lpF_cap < backlogM (d.linkPaused m.sender j) t_b0
      ∨ (0 < backlogM (d.linkPaused m.sender j) t_b0
          ∧ 0 < d.outage m.sender j (t_b0 + H_lpF_cap) - d.outage m.sender j t_b0) := by
  intro t_b0 c0
  have hd := hR.regular
  have hsh := hR.shaped
  by_cases hhp0 : 0 < backlogM (d.hostPaused m.sender) t_b0
  · exact Or.inr (Or.inr (Or.inl hhp0))
  have hhp0_eq : backlogM (d.hostPaused m.sender) t_b0 = 0 :=
    le_antisymm (not_lt.1 hhp0) (backlogM_nonneg (hsh.hostPaused_right m.sender) t_b0)
  have hhand_eq : w.source.handed b = t_b0 := by
    rw [handed_eq_handedAtM hB su.hex hd hsh b]
    change t_b0 + backlogM (d.hostPaused m.sender) t_b0 = t_b0
    rw [hhp0_eq, add_zero]
  have hlv_eq : d.leaves m.sender (w.source.handed b) = t_b0 := by
    rw [hhand_eq]; unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender),
      hhp0_eq, add_zero]
  have hrel_eq : d.released m.sender j (w.source.handed b)
      = t_b0 + backlogM (d.linkPaused m.sender j) t_b0 := by
    unfold Draw.released; rw [hlv_eq,
      backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j)]
  have hs0 : d.split m.sender m.sender = 1 / 2 := by
    linarith [hsh.split_swap m.sender m.sender]
  have hct_eq : d.channelTime f m.sender (w.source.handed b) = t_b0 + c0 := by
    unfold Draw.channelTime; rw [hlv_eq, hs0]
  have hkept : w.source.kept b = true := by
    rw [hB.toDevices.capture_kept b, hB.toDevices.capture_first,
      devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
    have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
    have h1 : (b + 1) * m.devBlockSize none - 1 < (b + m.captureBuffer) * m.devBlockSize none := by
      have : (b + 1) * m.devBlockSize none ≤ (b + m.captureBuffer) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have hpos : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
      omega
    have hdev_diff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
    have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
        ≤ (((b + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hmul : (m.captureBuffer - 1) * m.devBlockSize none
          = (b + m.captureBuffer) * m.devBlockSize none - (b + 1) * m.devBlockSize none := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
    have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
        = Real.exp (-m.clockTolerance)
          * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
      unfold WifiArqPlan.blkLo; ring
    have hrd_le : t_b0 ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can := by
      have := hgood0.2.1; rwa [Draw.captureAtM_eq hd] at this
    have hhp0_nn := backlogM_nonneg (hsh.hostPaused_right m.sender)
      (d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
    unfold Draw.captureAt at *; linarith
  have hcan : CanSend (ToldConfig.ofTold m) p w la j b :=
    canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept su.hmsg_fr su.hfr_fr su.hN_fr
  unfold Draw.lost at hlost
  rw [hrel_eq, hlv_eq, hct_eq,
    backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j),
    backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender) (hsh.mediumStorm_right m.sender),
    backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right,
    backlog_eq_backlogM (hsh.stormLoss_monotone m.sender j) (hsh.stormLoss_right m.sender j)]
    at hlost
  rcases hlost with hout_rel | hdrop | ⟨hms_or_cs, hsl⟩
  · by_cases hout0 : 0 < backlogM (d.outage m.sender j) t_b0
    · exact Or.inr (Or.inl hout0)
    have hout0_eq : backlogM (d.outage m.sender j) t_b0 = 0 :=
      le_antisymm (not_lt.1 hout0) (backlogM_nonneg (hsh.outage_right m.sender j) t_b0)
    have hlp_pos : 0 < backlogM (d.linkPaused m.sender j) t_b0 := by
      by_contra hle; push Not at hle
      have hlp0 : backlogM (d.linkPaused m.sender j) t_b0 = 0 :=
        le_antisymm hle (backlogM_nonneg (hsh.linkPaused_right m.sender j) t_b0)
      rw [hlp0, add_zero] at hout_rel; linarith
    by_cases hcap : H_lpF_cap < backlogM (d.linkPaused m.sender j) t_b0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcap)))))
    push Not at hcap
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hlp_pos, ?_⟩)))))
    by_contra hinc0; push Not at hinc0
    have hinc_eq : d.outage m.sender j (t_b0 + H_lpF_cap) - d.outage m.sender j t_b0 = 0 :=
      le_antisymm hinc0 (sub_nonneg.2 (hsh.outage_monotone m.sender j (by linarith)))
    have hclean : cleanPast (d.outage m.sender j) (fun _ : Unit => t_b0)
        (fun _ : Unit => t_b0 + H_lpF_cap) () := ⟨hout0_eq, hinc_eq⟩
    have hzero := cleanPast_imp_backlogM_eq_zero (hsh.outage_monotone m.sender j)
      (hsh.outage_right m.sender j) hclean
      (t := t_b0 + backlogM (d.linkPaused m.sender j) t_b0) (by linarith) (by linarith)
    linarith
  · left
    obtain ⟨n_s, l_s, _, _, _, _, hfat, -, -, -⟩ := handoverNumber_spec_cs hR su.hj_rem hcan
    exact handoverOfMessage_sentIn (sOf := fun _ => b) measurable_const (fun _ _ => rfl) hfat hdrop
  · rcases hms_or_cs with hms | hcs
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hms, hsl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcs, hsl⟩))))

end B0LostSplit

/-! ## Section 4 — Disjoint Pre-`0` Selectors & Calm Gluing -/

section PreDisjointAndGlue

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Strictly increasing pre-`0` trigger selector `preTrigOpt pl b K_start k d : Option ℕ`:
selects `some (pl.sTrig b k d)` iff `1 ≤ blockCountAtM (u_k - D_trig)`, `sTrig k < b`, and it
strictly exceeds every earlier active `sTrig k'` in `Ico (-K_start) k` (always satisfied on
regular draws whenever `1 ≤ blockCountAtM ∧ sTrig k < b`). -/
def preTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k : ℤ) (d : Draw H R) : Option ℕ :=
  if 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)
      ∧ pl.sTrig b k d < b
      ∧ ∀ k' ∈ Finset.Ico (-(K_start : ℤ)) k,
          1 ≤ blockCountAtM f d (pl.gridTime b k' d - pl.D_trig) →
          pl.sTrig b k' d < pl.sTrig b k d
  then some (pl.sTrig b k d)
  else none

omit [DecidableEq H] in
theorem preTrigOpt_lt_b {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {b K_start : ℕ} {k : ℤ} {d : Draw H R} {s : ℕ}
    (hs : preTrigOpt pl b K_start k d = some s) : s < b := by
  unfold preTrigOpt at hs; split_ifs at hs with h
  · cases hs; exact h.2.1

omit [DecidableEq H] in
theorem preTrigOpt_disjoint_of_ne {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b K_start : ℕ} {k₁ k₂ : ℤ}
    (hk1 : k₁ ∈ Finset.Ico (-(K_start : ℤ)) 0) (hk2 : k₂ ∈ Finset.Ico (-(K_start : ℤ)) 0)
    (hne : k₁ ≠ k₂) {d : Draw H R} {s : ℕ}
    (h1 : preTrigOpt pl b K_start k₁ d = some s)
    (h2 : preTrigOpt pl b K_start k₂ d = some s) : False := by
  unfold preTrigOpt at h1 h2
  split_ifs at h1 with c1; split_ifs at h2 with c2
  have heq : pl.sTrig b k₁ d = pl.sTrig b k₂ d := Option.some.inj (h1.trans h2.symm)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_s := c2.2.2 k₁ (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk1).1, hlt⟩) c1.1
    omega
  · have hlt_s := c1.2.2 k₂ (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk2).1, hgt⟩) c2.1
    omega

omit [DecidableEq H] in
theorem preTrigOpt_eq_some_of_regular {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b K_start : ℕ} {k : ℤ}
    {d : Draw H R} (hd : d.Regular f)
    (hs_lt : pl.sTrig b k d < b) (hbc : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)) :
    preTrigOpt pl b K_start k d = some (pl.sTrig b k d) := by
  unfold preTrigOpt
  refine ite_eq_left ⟨hbc, hs_lt, fun k' hk' hbc' => ?_⟩
  exact sTrig_strictMono_of_pos pl htick hd (Finset.mem_Ico.1 hk').2 hbc'

theorem preTrigOpt_keepDraw_clockSplit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k : ℤ) (d : Draw H R) :
    preTrigOpt pl b K_start k (keepDraw (clockSplitParts H R) d) = preTrigOpt pl b K_start k d := by
  have hbc : ∀ k' : ℤ, blockCountAtM f (keepDraw (clockSplitParts H R) d)
        (pl.gridTime b k' (keepDraw (clockSplitParts H R) d) - pl.D_trig)
      = blockCountAtM f d (pl.gridTime b k' d - pl.D_trig) := fun k' => by
    rw [pl.gridTime_keepDraw_clockSplit, blockCountAtM_keepDraw_clockSplit]
  unfold preTrigOpt
  simp only [hbc, pl.sTrig_keepDraw_clockSplit]

theorem preTrigOpt_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k : ℤ) :
    MaskInvariantFun (preTrigOpt pl b K_start k) := fun c d => by
  rw [← preTrigOpt_keepDraw_clockSplit pl b K_start k (maskDraw c d),
    keepDraw_clockSplit_maskDraw, preTrigOpt_keepDraw_clockSplit]

omit [DecidableEq H] in
theorem measurable_preTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k : ℤ) :
    Measurable (preTrigOpt pl b K_start k) := by
  unfold preTrigOpt
  have hbc_m : ∀ k' : ℤ,
      Measurable fun d : Draw H R => blockCountAtM f d (pl.gridTime b k' d - pl.D_trig) :=
    fun k' => measurable_blockCountAtM f ((pl.measurable_gridTime b k').sub_const _)
  have hm1 : MeasurableSet {d : Draw H R |
      1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)} :=
    measurableSet_le measurable_const (hbc_m k)
  have hm2 : MeasurableSet {d : Draw H R | pl.sTrig b k d < b} :=
    measurableSet_lt (pl.measurable_sTrig b k) measurable_const
  have hm3 : MeasurableSet {d : Draw H R | ∀ k' ∈ Finset.Ico (-(K_start : ℤ)) k,
      1 ≤ blockCountAtM f d (pl.gridTime b k' d - pl.D_trig) →
      pl.sTrig b k' d < pl.sTrig b k d} := by
    have heq : {d : Draw H R | ∀ k' ∈ Finset.Ico (-(K_start : ℤ)) k,
          1 ≤ blockCountAtM f d (pl.gridTime b k' d - pl.D_trig) →
          pl.sTrig b k' d < pl.sTrig b k d}
        = ⋂ k' ∈ Finset.Ico (-(K_start : ℤ)) k,
            ({d | 1 ≤ blockCountAtM f d (pl.gridTime b k' d - pl.D_trig)}ᶜ
              ∪ {d | pl.sTrig b k' d < pl.sTrig b k d}) := by
      ext d; simp [imp_iff_not_or]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun k' _ =>
      (measurableSet_le measurable_const (hbc_m k')).compl.union
        (measurableSet_lt (pl.measurable_sTrig b k') (pl.measurable_sTrig b k))
  exact Measurable.ite (hm1.inter (hm2.inter hm3))
    (measurable_from_top.comp (pl.measurable_sTrig b k)) measurable_const

/-- Non-trigger pre-`0` slot selector: returns `slotBlockOpt pl b k' q' d` except when that block
is already claimed by some `preTrigOpt pl b K_start k d` (`k ∈ Ico (-K_start) 0`). -/
def nonTrigSlotOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k' : ℤ) (q' : Fin 5) (d : Draw H R) :
    Option ℕ :=
  match slotBlockOpt pl b k' q' d with
  | none => none
  | some s =>
    if ∀ k ∈ Finset.Ico (-(K_start : ℤ)) 0, preTrigOpt pl b K_start k d ≠ some s
    then some s
    else none

theorem nonTrigSlotOpt_lt_b {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {b K_start : ℕ} {k' : ℤ} {q' : Fin 5} {d : Draw H R} {s : ℕ}
    (hs : nonTrigSlotOpt pl b K_start k' q' d = some s) : s < b := by
  unfold nonTrigSlotOpt at hs
  cases h : slotBlockOpt pl b k' q' d with
  | none => rw [h] at hs; cases hs
  | some s' =>
    rw [h] at hs; dsimp only at hs
    split_ifs at hs with hc
    · cases hs; exact (slotBlockOpt_some_props pl h).1

theorem nonTrigSlotOpt_disjoint_of_ne {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {b K_start : ℕ} {k₁ k₂ : ℤ} {q₁ q₂ : Fin 5}
    (hne : (k₁, q₁) ≠ (k₂, q₂)) {d : Draw H R} {s : ℕ}
    (h1 : nonTrigSlotOpt pl b K_start k₁ q₁ d = some s)
    (h2 : nonTrigSlotOpt pl b K_start k₂ q₂ d = some s) : False := by
  have toSlot : ∀ k q, nonTrigSlotOpt pl b K_start k q d = some s →
      slotBlockOpt pl b k q d = some s := fun k q h => by
    unfold nonTrigSlotOpt at h
    cases hs : slotBlockOpt pl b k q d with
    | none => rw [hs] at h; cases h
    | some s' =>
      rw [hs] at h; dsimp only at h; split_ifs at h
      · exact h
  obtain ⟨rfl, rfl⟩ := slotBlockOpt_disjoint_of_ne pl (toSlot k₁ q₁ h1) (toSlot k₂ q₂ h2)
  exact hne rfl

theorem nonTrigSlotOpt_disjoint_preTrigOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) {b K_start : ℕ} {k' k : ℤ}
    (hk : k ∈ Finset.Ico (-(K_start : ℤ)) 0) {q' : Fin 5} {d : Draw H R} {s : ℕ}
    (h1 : nonTrigSlotOpt pl b K_start k' q' d = some s)
    (h2 : preTrigOpt pl b K_start k d = some s) : False := by
  unfold nonTrigSlotOpt at h1
  cases hs : slotBlockOpt pl b k' q' d with
  | none => rw [hs] at h1; cases h1
  | some s' =>
    rw [hs] at h1; dsimp only at h1; split_ifs at h1 with hc
    · cases h1; exact hc k hk h2

theorem slotBlockOpt_eq_nonTrig_or_preTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) {b K_start : ℕ} {k' : ℤ} {q' : Fin 5}
    {d : Draw H R} {s : ℕ} (hs : slotBlockOpt pl b k' q' d = some s) :
    nonTrigSlotOpt pl b K_start k' q' d = some s
      ∨ ∃ k ∈ Finset.Ico (-(K_start : ℤ)) 0, preTrigOpt pl b K_start k d = some s := by
  by_cases h : ∀ k ∈ Finset.Ico (-(K_start : ℤ)) 0, preTrigOpt pl b K_start k d ≠ some s
  · left; unfold nonTrigSlotOpt; rw [hs]; dsimp only; exact ite_eq_left h
  · right; push Not at h; exact h

theorem nonTrigSlotOpt_keepDraw_clockSplit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k' : ℤ) (q' : Fin 5)
    (d : Draw H R) :
    nonTrigSlotOpt pl b K_start k' q' (keepDraw (clockSplitParts H R) d)
      = nonTrigSlotOpt pl b K_start k' q' d := by
  unfold nonTrigSlotOpt
  rw [slotBlockOpt_keepDraw_clockSplit]
  cases slotBlockOpt pl b k' q' d with
  | none => rfl
  | some s => simp only [preTrigOpt_keepDraw_clockSplit]

theorem nonTrigSlotOpt_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k' : ℤ) (q' : Fin 5) :
    MaskInvariantFun (nonTrigSlotOpt pl b K_start k' q') := fun c d => by
  rw [← nonTrigSlotOpt_keepDraw_clockSplit pl b K_start k' q' (maskDraw c d),
    keepDraw_clockSplit_maskDraw, nonTrigSlotOpt_keepDraw_clockSplit]

theorem measurable_nonTrigSlotOpt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b K_start : ℕ) (k' : ℤ) (q' : Fin 5) :
    Measurable (nonTrigSlotOpt pl b K_start k' q') := by
  have hcond : MeasurableSet {d : Draw H R |
      ∀ k ∈ Finset.Ico (-(K_start : ℤ)) 0,
        preTrigOpt pl b K_start k d ≠ slotBlockOpt pl b k' q' d} := by
    have heq : {d : Draw H R | ∀ k ∈ Finset.Ico (-(K_start : ℤ)) 0,
          preTrigOpt pl b K_start k d ≠ slotBlockOpt pl b k' q' d}
        = ⋂ k ∈ Finset.Ico (-(K_start : ℤ)) 0,
            {d | preTrigOpt pl b K_start k d = slotBlockOpt pl b k' q' d}ᶜ := by
      ext d; simp
    rw [heq]
    refine Finset.measurableSet_biInter _ fun k _ =>
      (measurableSet_eq_fun (measurable_preTrigOpt pl b K_start k)
        (measurable_slotBlockOpt pl b k' q')).compl
  have hfun : nonTrigSlotOpt pl b K_start k' q'
      = fun d => if ∀ k ∈ Finset.Ico (-(K_start : ℤ)) 0,
            preTrigOpt pl b K_start k d ≠ slotBlockOpt pl b k' q' d
          then slotBlockOpt pl b k' q' d else none := by
    funext d; unfold nonTrigSlotOpt
    cases hs : slotBlockOpt pl b k' q' d with
    | none => simp
    | some s => simp
  rw [hfun]
  exact Measurable.ite hcond (measurable_slotBlockOpt pl b k' q') measurable_const

open Classical in
/-- Sharpened `qLoss_one_step_all`: skips the `+ B` dirty penalty whenever
`blockCountAtM (u_k - D_trig) = 0` (since `QAlive(z_0 + k) = ∅`). -/
theorem qLoss_one_step_pos [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b K_start K_prev : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame3 : GenerativeWorld.Tame (X_rev3 f j d))
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (ht34_le_cd : 3 * p.tick / 4 ≤ p.retxCooldown)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    (hstorm : GoodRevStorm cp (pl.gridTime b (-(K_start : ℤ) - (K_prev : ℤ)) d)
      (pl.tCap b d + L) d)
    (hpkt : GoodRevPkt cp la b (-(K_start : ℤ) - (K_prev : ℤ)) (pl.K_L : ℤ) d)
    (hno_anc : NoAncientRev pl la b K_start K_prev d)
    {k : ℤ} (hk_lo : -(K_start : ℤ) ≤ k) (hk_lt0 : k < 0) :
    let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let W_k := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter
        (fun q => pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
          ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
        ((Finset.range p.arqBatchCap).filter fun l => EvWJitPre sp la b q l d).card
    (Qk1.card : ℝ) ≤ max 0 ((Qk.card : ℝ) - (p.arqBatchCap : ℝ))
      + ((Qk1 \ Qk).card : ℝ)
      + (W_k : ℝ)
      + (if (1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) →
              IsCleanTickPreSlack sp cp la b k d
                ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d)
          then (0 : ℝ) else (p.arqBatchCap : ℝ)) := by
  intro Qk Qk1 W_k
  by_cases hbc : 1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig)
  · have h := qLoss_one_step_all sp cp su hB hR htame3 htame_ms0 htame_cs hcms hcch hblk_trig
      hτ_trig ht34_le_cd hjit hstorm hpkt hno_anc hk_lo hk_lt0
    by_cases hc : IsCleanTickPreSlack sp cp la b k d
        ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d
    · rw [ite_eq_left hc] at h
      rw [ite_eq_left (fun _ => hc)]
      exact h
    · rw [ite_eq_right hc] at h
      rw [ite_eq_right (fun f => hc (f hbc))]
      exact h
  · have h0 : pl.sTrig b k d = 0 := by unfold WifiArqPlan.sTrig; omega
    have hQA : QAlive pl w la b d (pl.z0 b d + k) = ∅ :=
      QAlive_empty_of_sTrig_zero pl (by rwa [show pl.z0 b d + k - pl.z0 b d = k by ring])
    have hQk : Qk = ∅ := by
      unfold Qk QLoss; rw [hQA]; simp
    have hdiff : Qk1 \ Qk = Qk1 := by rw [hQk, Finset.sdiff_empty]
    rw [hdiff]
    have h1 : (0 : ℝ) ≤ max 0 ((Qk.card : ℝ) - (p.arqBatchCap : ℝ)) := le_max_left _ _
    have h2 : (0 : ℝ) ≤ (W_k : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ if (1 ≤ blockCountAtM f d (pl.gridTime b k d - pl.D_trig) →
        IsCleanTickPreSlack sp cp la b k d
          ∧ ∀ k' ∈ Finset.Ico (k - 3) k, ¬ EvRevPos cp la b k' d)
        then (0 : ℝ) else (p.arqBatchCap : ℝ) := by split_ifs <;> positivity
    linarith

omit [DecidableEq H] in
/-- Glues `GoodRevStorm` across adjacent intervals `[t₁, t₂]` and `[t₂, t₃]`. -/
theorem goodRevStorm_append {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {t₁ t₂ t₃ : Time} {d : Draw H R}
    (h1 : GoodRevStorm cp t₁ t₂ d) (h2 : GoodRevStorm cp t₂ t₃ d) :
    GoodRevStorm cp t₁ t₃ d := by
  refine ⟨fun t ht1 ht3 => ?_, fun t ht1 ht3 => ?_, fun t ht1 ht3 => ?_⟩
  · rcases le_total t t₂ with hle | hge
    · exact h1.1 t ht1 hle
    · exact h2.1 t hge ht3
  · rcases le_total t t₂ with hle | hge
    · exact h1.2.1 t ht1 hle
    · exact h2.2.1 t hge ht3
  · rcases le_total t t₂ with hle | hge
    · exact h1.2.2 t ht1 hle
    · exact h2.2.2 t hge ht3

/-- Glues `GoodRevPkt` across adjacent index intervals `[a, c)` and `[c, e)`. -/
theorem goodRevPkt_append {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {la : ℕ+} {b : ℕ} {a c e : ℤ}
    {d : Draw H R}
    (h1 : GoodRevPkt cp la b a c d) (h2 : GoodRevPkt cp la b c e d) :
    GoodRevPkt cp la b a e d := fun k hk1 hk2 => by
  rcases lt_or_ge k c with hlt | hge
  · exact h1 k hk1 hlt
  · exact h2 k hge hk2

end PreDisjointAndGlue

end Unisono.Solutions.Adaptive

