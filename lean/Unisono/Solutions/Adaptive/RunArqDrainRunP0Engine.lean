/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunP0Tools

/-!
# Piece-0 Chosen-Message, `NoAncientRev` & 9-Group Conditioning Engine

Provides the reusable probabilistic machinery shared by `RunArqDrainRunPiece0` and
`RunArqDrainRun`:

* **Section 1 — `WifiEpSpecs`, `add_backlogM_mono` & `epIntervalHit`:**
  - `WifiEpSpecs`: bundles the 11 `TwoPhaseEpisodes` specs (forward & reverse outage, link pause,
    medium storm, storm loss, shared channel storm, sender/receiver host pauses), forward/reverse
    `ExpTailSpec` jitter tails, and capture device-jitter `SubExpLaw`.
  - `add_backlogM_mono`: `backlogM` version of `add_backlog_mono`.
  - `epIntervalHit`: countable rational representation of `∃ t ∈ [a, b], h < backlogM X t`
    that is manifestly jointly measurable in `(a, b, X)`.
* **Section 2 — `handoverOfMessage`, `cpRetxRule` & `Extra`-Preserving Drop Peeling:**
  - `handoverOfMessage`: `ChosenMessage` for any measurable `MaskInvariantFun` block index `sOf`.
  - `cpRetxAnchor`, `cpRetxRule`: 2-subwindow cooldown-wide ARQ retransmission rules that are
    pairwise disjoint for ALL draws (via recursive `max`) and exact on regular draws.
  - `measure_maskInvariant_subset_drop_extra_le`: `Extra`-preserving upgrade of
    `measure_maskInvariant_subset_drop_le`.
* **Section 3 — 5-Stage Geometric-Series Bound for `NoAncientRev`:**
  - `noAncientRevProb`, `measure_not_noAncientRev_le`: closed-form geometric-series bound on
    `P (¬ NoAncientRev pl la b k_busy K_prev)` valid for all `k_busy : ℕ`.
* **Section 4 — 9-Group `clockSplitParts` Conditioning & `subsetConvFin` Engine:**
  - `wifiGroupParts`, `wifiGroupPaths`, `subsetConvFin`, and `measure_clockSplit_subsetConv_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `WifiEpSpecs`, `add_backlogM_mono` & `epIntervalHit` -/

section WifiSpecsAndInterval

variable {H : Type} {R : ℕ}

/-- Full 11-process episode and 8-channel exponential-jitter specification for a sender-receiver
pair `(m.sender, j)`. -/
structure WifiEpSpecs (m : Told H R) (f : Member m) (j : H) where
  outF : TwoPhaseEpisodes
  houtF : outF.Valid
  houtF_r : outF.rate = f.outageRate m.sender j
  houtF_l : outF.law = f.outageLength m.sender j
  lpF : TwoPhaseEpisodes
  hlpF : lpF.Valid
  hlpF_r : lpF.rate = f.linkPauseRate m.sender j
  hlpF_l : lpF.law = f.linkPauseLength m.sender j
  ms0 : TwoPhaseEpisodes
  hms0 : ms0.Valid
  hms0_r : ms0.rate = f.stormRate m.sender
  hms0_l : ms0.law = f.stormLaw m.sender
  slF : TwoPhaseEpisodes
  hslF : slF.Valid
  hslF_r : slF.rate = f.stormLossRate m.sender j
  hslF_l : slF.law = f.stormLossLaw m.sender j
  cs : TwoPhaseEpisodes
  hcs : cs.Valid
  hcs_r : cs.rate = f.channelStormRate
  hcs_l : cs.law = f.channelStormLaw
  hp0 : TwoPhaseEpisodes
  hhp0 : hp0.Valid
  hhp0_r : hp0.rate = f.hostPauseRate m.sender
  hhp0_l : hp0.law = f.hostPauseLength m.sender
  hp1 : TwoPhaseEpisodes
  hhp1 : hp1.Valid
  hhp1_r : hp1.rate = f.hostPauseRate j
  hhp1_l : hp1.law = f.hostPauseLength j
  outR : TwoPhaseEpisodes
  houtR : outR.Valid
  houtR_r : outR.rate = f.outageRate j m.sender
  houtR_l : outR.law = f.outageLength j m.sender
  lpR : TwoPhaseEpisodes
  hlpR : lpR.Valid
  hlpR_r : lpR.rate = f.linkPauseRate j m.sender
  hlpR_l : lpR.law = f.linkPauseLength j m.sender
  ms1 : TwoPhaseEpisodes
  hms1 : ms1.Valid
  hms1_r : ms1.rate = f.stormRate j
  hms1_l : ms1.law = f.stormLaw j
  slR : TwoPhaseEpisodes
  hslR : slR.Valid
  hslR_r : slR.rate = f.stormLossRate j m.sender
  hslR_l : slR.law = f.stormLossLaw j m.sender
  txF_exp : ExpTailSpec (f.txJitterLaw m.sender)
  ownF_exp : ExpTailSpec (f.jitterLaw m.sender j)
  pktF_exp : ExpTailSpec (f.pktJitterLaw m.sender j)
  rxj_exp : ExpTailSpec (f.rxJitterLaw j)
  txR_exp : ExpTailSpec (f.txJitterLaw j)
  ownR_exp : ExpTailSpec (f.jitterLaw j m.sender)
  pktR_exp : ExpTailSpec (f.pktJitterLaw j m.sender)
  rx0_exp : ExpTailSpec (f.rxJitterLaw m.sender)
  θd : ℝ
  Md : ℝ
  hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md

/-- `backlogM` version of `add_backlog_mono`. -/
theorem add_backlogM_mono {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) {s t : Time} (hst : s ≤ t) :
    s + backlogM X s ≤ t + backlogM X t := by
  rw [← backlog_eq_backlogM hmono hrc, ← backlog_eq_backlogM hmono hrc]
  exact add_backlog_mono hmono hst

/-- Countable rational representation of `∃ t ∈ [a, b], h < backlogM X t`: either `h < backlogM X b`
or `h < backlogM X q` for some rational `q ∈ (a, b)`. -/
def epIntervalHit (a b h : ℝ) (X : Time → ℝ) : Prop :=
  h < backlogM X b ∨ ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ h < backlogM X (q : ℝ)

theorem measurableSet_epIntervalHit {α : Type*} [MeasurableSpace α]
    {a b h : α → ℝ} {X : α → Time → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hh : Measurable h) (hX : Measurable X) :
    MeasurableSet {z : α | epIntervalHit (a z) (b z) (h z) (X z)} := by
  have heq : {z : α | epIntervalHit (a z) (b z) (h z) (X z)}
      = {z | h z < backlogM (X z) (b z)}
        ∪ ⋃ q : ℚ, ({z | a z < (q : ℝ)} ∩ {z | (q : ℝ) < b z}
            ∩ {z | h z < backlogM (X z) (q : ℝ)}) := by
    ext z; simp [epIntervalHit, and_assoc]
  rw [heq]
  refine (measurableSet_lt hh (measurable_backlogM_comp hX hb)).union
    (MeasurableSet.iUnion fun q => ?_)
  exact ((measurableSet_lt ha measurable_const).inter (measurableSet_lt measurable_const hb)).inter
    (measurableSet_lt hh (measurable_backlogM_comp hX measurable_const))

theorem epIntervalHit_imp_exists {a b h : ℝ} {X : Time → ℝ} (hab : a ≤ b)
    (hhit : epIntervalHit a b h X) :
    ∃ t ∈ Set.Icc a b, h < backlogM X t := by
  rcases hhit with hb | ⟨q, h1, h2, h3⟩
  · exact ⟨b, Set.right_mem_Icc.2 hab, hb⟩
  · exact ⟨(q : ℝ), ⟨h1.le, h2.le⟩, h3⟩

theorem exists_imp_epIntervalHit {a b h : ℝ} {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) (htame : GenerativeWorld.Tame X)
    (hex : ∃ t ∈ Set.Icc a b, h < backlogM X t) :
    epIntervalHit a b h X := by
  obtain ⟨t, ⟨ht1, ht2⟩, hgt⟩ := hex
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · exact Or.inl hgt
  · right
    rw [backlogM_eq_iSup hrc t] at hgt
    have : Nonempty {r : ℚ // 0 ≤ r} := ⟨⟨0, le_rfl⟩⟩
    obtain ⟨⟨r, hr0⟩, hrgt⟩ : ∃ r : {r : ℚ // 0 ≤ r}, h < X t - X (t - (r.1 : ℝ)) - (r.1 : ℝ) := by
      by_contra hall; push Not at hall
      exact not_lt.2 (ciSup_le hall) hgt
    set ε : ℝ := (X t - X (t - (r : ℝ)) - (r : ℝ)) - h
    have hε : 0 < ε := sub_pos.2 hrgt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min b (t + ε / 3) by
      exact lt_min hlt (by linarith))
    have hqb : (q : ℝ) < b := lt_of_lt_of_le hq2 (min_le_left _ _)
    have hqε : (q : ℝ) < t + ε / 3 := lt_of_lt_of_le hq2 (min_le_right _ _)
    obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn
      (show (r : ℝ) + ((q : ℝ) - t) < (r : ℝ) + ε / 2 by linarith)
    have hr'0 : (0 : ℚ) ≤ r' := by
      have hr_r : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      have : (0 : ℝ) ≤ (r' : ℝ) := by linarith
      exact_mod_cast this
    have hbdd_q : BddAbove (Set.range fun u : {u : ℚ // 0 ≤ u} =>
        X (q : ℝ) - X ((q : ℝ) - (u.1 : ℝ)) - (u.1 : ℝ)) := by
      obtain ⟨B, hB⟩ := htame.bddAbove hmono (q : ℝ)
      exact ⟨B, by
        rintro _ ⟨u, rfl⟩
        exact hB ⟨(q : ℝ) - (u.1 : ℝ),
          by { have : (0 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast u.2
               linarith },
          by ring⟩⟩
    refine ⟨q, lt_of_le_of_lt ht1 hq1, hqb, ?_⟩
    rw [backlogM_eq_iSup hrc (q : ℝ)]
    refine lt_of_lt_of_le ?_ (le_ciSup hbdd_q ⟨r', hr'0⟩)
    have hX1 : X t ≤ X (q : ℝ) := hmono hq1.le
    have hX2 : X ((q : ℝ) - (r' : ℝ)) ≤ X (t - (r : ℝ)) := hmono (by linarith)
    dsimp only; linarith

end WifiSpecsAndInterval

/-! ## Section 2 — `handoverOfMessage`, `cpRetxRule` & `Extra`-Preserving Drop Peeling -/

section ChosenEngine

variable {H : Type} {R : ℕ}

/-- `KnownAt` closed under countable unions. -/
theorem KnownAt.iUnion {ι : Sort*} [Countable ι] {q : Draw H R → H × H → ℕ}
    {E : ι → Set (Draw H R)} (hq : KnownAt q Set.univ) (hE : ∀ i, KnownAt q (E i)) :
    KnownAt q (⋃ i, E i) := by
  have hcompl : (⋃ i, E i) = (⋂ i, (E i)ᶜ)ᶜ := by rw [Set.compl_iInter]; simp
  rw [hcompl]
  exact KnownAt.compl hq (KnownAt.iInter hq fun i => KnownAt.compl hq (hE i))

variable [DecidableEq H]

/-- `ChosenMessage` selecting the fresh handover systematic symbol of a random `MaskInvariant`
measurable block index `sOf : Draw H R → ℕ`. -/
def handoverOfMessage [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} (p : ProtocolParams ℝ) (la : ℕ+) (j : H)
    {sOf : Draw H R → ℕ} (hs_m : Measurable sOf) (hs_inv : MaskInvariantFun sOf) :
    ChosenMessage (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la) where
  link := (m.sender, j)
  isAt t := ⋃ s : ℕ, {d | sOf d = s} ∩ ((handoverRule f p j s).message
    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
    (handoverRule_decided f p j s)).isAt t
  known t := by
    refine KnownAt.iUnion (knownAt_sentBefore _ m f la t) fun s =>
      KnownAt.inter (knownAt_sentBefore _ m f la t)
        ((hs_inv.preimage_maskInvariant hs_m (measurableSet_singleton s)).knownAt
          (knownAt_sentBefore _ m f la t))
        (((handoverRule f p j s).message _ m f la (handoverRule_decided f p j s)).known t)
  unique t t' hne := by
    refine Set.disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨s₁, hs₁, h1⟩ := Set.mem_iUnion.1 hd
    obtain ⟨s₂, hs₂, h2⟩ := Set.mem_iUnion.1 hd'
    have hseq : s₁ = s₂ := hs₁.symm.trans hs₂
    subst hseq
    exact Set.disjoint_left.1 (((handoverRule f p j s₁).message _ m f la
      (handoverRule_decided f p j s₁)).unique t t' hne) h1 h2
  next t t' htt d hd := by
    obtain ⟨s, -, hs⟩ := Set.mem_iUnion.1 hd
    exact ((handoverRule f p j s).message _ m f la
      (handoverRule_decided f p j s)).next t t' htt d hs

theorem handoverOfMessage_sentIn [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {la : ℕ+} {j : H}
    {sOf : Draw H R → ℕ} (hs_m : Measurable sOf) (hs_inv : MaskInvariantFun sOf)
    {d : Draw H R} {t : ℕ ×ₗ ℕ} {A : Set (ℝ × Bool)}
    (hfat : d ∈ (handoverRule f p j (sOf d)).firstAt
      (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
    (hA : drawOf (m.sender, j) (handoverNumber f p la j (sOf d) d) d ∈ A) :
    d ∈ (handoverOfMessage (m := m) (f := f) p la j hs_m hs_inv).sentIn Set.univ A := by
  refine ⟨t, Set.mem_univ t, Set.mem_iUnion.2 ⟨sOf d, rfl, hfat⟩, ?_⟩
  change drawOf (m.sender, j) (sentBefore _ m f la t d (m.sender, j)) d ∈ A
  rwa [← handoverNumber_eq hfat]

theorem handoverOfMessage_disjoint_of_ne [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} (p : ProtocolParams ℝ) (la : ℕ+)
    (j : H) {s₁ s₂ : Draw H R → ℕ} (hm₁ : Measurable s₁) (hi₁ : MaskInvariantFun s₁)
    (hm₂ : Measurable s₂) (hi₂ : MaskInvariantFun s₂) (hne : ∀ d, s₁ d ≠ s₂ d) (t : ℕ ×ₗ ℕ) :
    Disjoint ((handoverOfMessage (m := m) (f := f) p la j hm₁ hi₁).isAt t)
      ((handoverOfMessage (m := m) (f := f) p la j hm₂ hi₂).isAt t) := by
  refine Set.disjoint_left.2 fun d h1 h2 => ?_
  obtain ⟨u₁, hu₁, h1'⟩ := Set.mem_iUnion.1 h1
  obtain ⟨u₂, hu₂, h2'⟩ := Set.mem_iUnion.1 h2
  have hne' : u₁ ≠ u₂ := by rw [← hu₁, ← hu₂]; exact hne d
  exact Set.disjoint_left.1 (freshOwnRule_disjoint_message
    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) la p
    (ToldConfig.ofTold m).capBlock m.sender j
    (fun s => handoverRule_decided f p j s) hne' t) h1' h2'

theorem handoverOfMessage_disjoint_retx [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} (p : ProtocolParams ℝ) (la : ℕ+)
    (j : H) {sOf : Draw H R → ℕ} (hs_m : Measurable sOf) (hs_inv : MaskInvariantFun sOf)
    {b : ℕ} {tStart tStop : Draw H R → ℝ}
    (hdec : (retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b tStart tStop).Decided)
    (t : ℕ ×ₗ ℕ) :
    Disjoint ((handoverOfMessage (m := m) (f := f) p la j hs_m hs_inv).isAt t)
      (((retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b tStart tStop).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la hdec).isAt t) := by
  refine Set.disjoint_left.2 fun d h1 h2 => ?_
  obtain ⟨u, -, h1'⟩ := Set.mem_iUnion.1 h1
  exact Set.disjoint_left.1 (SendRule.disjoint_message
    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
    (handoverRule_decided f p j u) hdec
    (Or.inr (Or.inr (Or.inl (disjoint_freshOwn_retxBlock p _ u b)))) t) h1' h2

theorem handoverOfMessage_disjoint_fb [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} (p : ProtocolParams ℝ) (la : ℕ+)
    {j : H} (hj : j ≠ m.sender) {sOf : Draw H R → ℕ} (hs_m : Measurable sOf)
    (hs_inv : MaskInvariantFun sOf) {zOf : Draw H R → ℤ}
    (hdec : (gridFbRule (m := m) p j zOf).Decided) (t : ℕ ×ₗ ℕ) :
    Disjoint ((handoverOfMessage (m := m) (f := f) p la j hs_m hs_inv).isAt t)
      (((gridFbRule (m := m) p j zOf).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la hdec).isAt t) := by
  refine Set.disjoint_left.2 fun d h1 h2 => ?_
  obtain ⟨u, -, h1'⟩ := Set.mem_iUnion.1 h1
  exact Set.disjoint_left.1 (SendRule.disjoint_message
    (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
    (handoverRule_decided f p j u) hdec (Or.inl hj.symm) t) h1' h2

/-- Recursively monotone sender-clock anchor for checkpoint list `ks : Fin M_cp → ℤ`, separated by
at least `2 * p.retxCooldown` for EVERY draw `d : Draw H R`, and equal to
`d.readingAtM f m.sender (pl.gridTime b (ks i) d)` on every regular draw. -/
def cpRetxAnchor {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ) :
    ℕ → Draw H R → ℝ
  | 0, d => if h : 0 < M_cp then d.readingAtM f m.sender (pl.gridTime b (ks ⟨0, h⟩) d) else 0
  | i + 1, d =>
    max (cpRetxAnchor pl b ks i d + 2 * p.retxCooldown)
      (if h : i + 1 < M_cp then d.readingAtM f m.sender (pl.gridTime b (ks ⟨i + 1, h⟩) d) else 0)

omit [DecidableEq H] in
theorem cpRetxAnchor_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ) (i : ℕ) :
    Measurable (cpRetxAnchor pl b ks i) := by
  induction i with
  | zero =>
    change Measurable fun (d : Draw H R) => if h : 0 < M_cp then
      d.readingAtM f m.sender (pl.gridTime b (ks ⟨0, h⟩) d) else 0
    by_cases h : 0 < M_cp
    · simp only [h, ↓reduceDIte]
      exact measurable_readingAtM f m.sender (pl.measurable_gridTime b (ks ⟨0, h⟩))
    · simp only [h, ↓reduceDIte]; exact measurable_const
  | succ i ih =>
    change Measurable fun (d : Draw H R) => max (cpRetxAnchor pl b ks i d + 2 * p.retxCooldown)
      (if h : i + 1 < M_cp then d.readingAtM f m.sender (pl.gridTime b (ks ⟨i + 1, h⟩) d) else 0)
    refine (ih.add_const (2 * p.retxCooldown)).max ?_
    by_cases h : i + 1 < M_cp
    · simp only [h, ↓reduceDIte]
      exact measurable_readingAtM f m.sender (pl.measurable_gridTime b (ks ⟨i + 1, h⟩))
    · simp only [h, ↓reduceDIte]; exact measurable_const

private theorem gridTime_maskDraw_eq {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (c : H × H → ℕ) (d : Draw H R) :
    pl.gridTime b k (maskDraw c d) = pl.gridTime b k d := by
  rw [← pl.gridTime_keepDraw_clockSplit b k (maskDraw c d), keepDraw_clockSplit_maskDraw,
    pl.gridTime_keepDraw_clockSplit]

theorem cpRetxAnchor_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : ℕ) (c : H × H → ℕ) (d : Draw H R) :
    cpRetxAnchor pl b ks i (maskDraw c d) = cpRetxAnchor pl b ks i d := by
  induction i with
  | zero =>
    dsimp only [cpRetxAnchor]
    by_cases h : 0 < M_cp
    · simp only [h, ↓reduceDIte, gridTime_maskDraw_eq]; rfl
    · simp only [h, ↓reduceDIte]
  | succ i ih =>
    dsimp only [cpRetxAnchor]; rw [ih]
    by_cases h : i + 1 < M_cp
    · simp only [h, ↓reduceDIte, gridTime_maskDraw_eq]; rfl
    · simp only [h, ↓reduceDIte]

omit [DecidableEq H] in
theorem cpRetxAnchor_sep {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (hcd : 0 ≤ p.retxCooldown) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    {i₁ i₂ : ℕ} (hlt : i₁ < i₂) (d : Draw H R) :
    cpRetxAnchor pl b ks i₁ d + 2 * p.retxCooldown ≤ cpRetxAnchor pl b ks i₂ d := by
  induction i₂ with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
    · exact le_max_left _ _
    · have h1 := ih hlt'
      have h2 : cpRetxAnchor pl b ks n d + 2 * p.retxCooldown
          ≤ cpRetxAnchor pl b ks (n + 1) d := le_max_left _ _
      linarith

omit [DecidableEq H] in
theorem cpRetxAnchor_eq_of_regular {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hcd : 0 ≤ p.retxCooldown)
    (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < M_cp),
      2 * p.retxCooldown ≤ ((ks ⟨i + 1, hi⟩ - ks ⟨i, by omega⟩ : ℤ) : ℝ)
        * (Real.exp (-2 * m.clockTolerance) * p.tick))
    {d : Draw H R} (hd : d.Regular f) {i : ℕ} (hi : i < M_cp) :
    cpRetxAnchor pl b ks i d = d.readingAtM f m.sender (pl.gridTime b (ks ⟨i, hi⟩) d) := by
  induction i with
  | zero => simp [cpRetxAnchor, hi]
  | succ n ih =>
    have hn : n < M_cp := by omega
    have hprev := ih hn
    simp only [cpRetxAnchor, hi, ↓reduceDIte, hprev]
    refine max_eq_right ?_
    have hk_le : ks ⟨n, hn⟩ ≤ ks ⟨n + 1, hi⟩ := by
      by_contra hlt; push Not at hlt
      have hdiff_neg : ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) < 0 := by
        exact_mod_cast sub_neg.2 hlt
      have hpos : 0 < Real.exp (-2 * m.clockTolerance) * p.tick :=
        mul_pos (Real.exp_pos _) htick
      have hprod_neg : ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ)
          * (Real.exp (-2 * m.clockTolerance) * p.tick) < 0 :=
        mul_neg_of_neg_of_pos hdiff_neg hpos
      linarith [hsep n hi]
    have hgt := (pl.gridTime_diff_bounds htick hd b hk_le).1
    have hle_t : pl.gridTime b (ks ⟨n, hn⟩) d ≤ pl.gridTime b (ks ⟨n + 1, hi⟩) d := by
      have h0 : (0 : ℝ) ≤ ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast sub_nonneg.2 hk_le)
          (mul_nonneg (Real.exp_pos _).le htick.le)
      linarith
    have hrd := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).1
    rw [Draw.readingAtM_eq hd, Draw.readingAtM_eq hd]
    have h2 : Real.exp (-m.clockTolerance)
          * (((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * pl.tickLo)
        ≤ Real.exp (-m.clockTolerance)
          * (pl.gridTime b (ks ⟨n + 1, hi⟩) d - pl.gridTime b (ks ⟨n, hn⟩) d) :=
      mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
    have hexp : Real.exp (-m.clockTolerance) * pl.tickLo
        = Real.exp (-2 * m.clockTolerance) * p.tick := by
      unfold WifiArqPlan.tickLo
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h3 : ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ)
          * (Real.exp (-2 * m.clockTolerance) * p.tick)
        ≤ d.reading f m.sender (pl.gridTime b (ks ⟨n + 1, hi⟩) d)
          - d.reading f m.sender (pl.gridTime b (ks ⟨n, hn⟩) d) := by
      calc ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * (Real.exp (-2 * m.clockTolerance) * p.tick)
          = Real.exp (-m.clockTolerance)
              * (((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * pl.tickLo) := by
            rw [← hexp]; ring
        _ ≤ Real.exp (-m.clockTolerance)
              * (pl.gridTime b (ks ⟨n + 1, hi⟩) d - pl.gridTime b (ks ⟨n, hn⟩) d) := h2
        _ ≤ _ := hrd
    linarith [hsep n hi]

/-- Lower endpoint of 2-subwindow cooldown-wide ARQ retransmission window `(i, sub)`. -/
def cpRetxStart {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) (d : Draw H R) : ℝ :=
  if sub then cpRetxAnchor pl b ks i.1 d - 3 * p.tick / 4
  else cpRetxAnchor pl b ks i.1 d - p.retxCooldown - 3 * p.tick / 4

/-- Upper endpoint of 2-subwindow cooldown-wide ARQ retransmission window `(i, sub)`. -/
def cpRetxStop {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) (d : Draw H R) : ℝ :=
  if sub then cpRetxAnchor pl b ks i.1 d + p.retxCooldown - 3 * p.tick / 4
  else cpRetxAnchor pl b ks i.1 d - 3 * p.tick / 4

/-- 2-subwindow ARQ retransmission `SendRule` for block `b` around checkpoint `ks i`. -/
def cpRetxRule {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) : SendRule H R (Msg H R ℝ) :=
  retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b
    (cpRetxStart pl b ks i sub) (cpRetxStop pl b ks i sub)

omit [DecidableEq H] in
theorem cpRetxRule_width_eq {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) (d : Draw H R) :
    cpRetxStop pl b ks i sub d - cpRetxStart pl b ks i sub d = p.retxCooldown := by
  unfold cpRetxStart cpRetxStop; cases sub <;> simp

omit [DecidableEq H] in
theorem cpRetxStart_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) : Measurable (cpRetxStart pl b ks i sub) := by
  unfold cpRetxStart; cases sub
  · exact ((cpRetxAnchor_measurable pl b ks i.1).sub_const _).sub_const _
  · exact (cpRetxAnchor_measurable pl b ks i.1).sub_const _

omit [DecidableEq H] in
theorem cpRetxStop_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) : Measurable (cpRetxStop pl b ks i sub) := by
  unfold cpRetxStop; cases sub
  · exact (cpRetxAnchor_measurable pl b ks i.1).sub_const _
  · exact ((cpRetxAnchor_measurable pl b ks i.1).add_const _).sub_const _

theorem cpRetxStart_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) (c : H × H → ℕ) (d : Draw H R) :
    cpRetxStart pl b ks i sub (maskDraw c d) = cpRetxStart pl b ks i sub d := by
  unfold cpRetxStart; cases sub <;> simp [cpRetxAnchor_maskDraw]

theorem cpRetxStop_maskDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {M_cp : ℕ} (ks : Fin M_cp → ℤ)
    (i : Fin M_cp) (sub : Bool) (c : H × H → ℕ) (d : Draw H R) :
    cpRetxStop pl b ks i sub (maskDraw c d) = cpRetxStop pl b ks i sub d := by
  unfold cpRetxStop; cases sub <;> simp [cpRetxAnchor_maskDraw]

theorem cpRetxRule_decided [MeasurableSpace H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ)
    {M_cp : ℕ} (ks : Fin M_cp → ℤ) (i : Fin M_cp) (sub : Bool) :
    (cpRetxRule pl b ks i sub).Decided :=
  retxBlockRule_decided p _ m.sender j b (cpRetxStart_measurable pl b ks i sub)
    (cpRetxStop_measurable pl b ks i sub) (cpRetxStart_maskDraw pl b ks i sub)
    (cpRetxStop_maskDraw pl b ks i sub)

theorem cpRetxRule_disjoint_message [Countable H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (hcd : 0 ≤ p.retxCooldown) (la : ℕ+) (b : ℕ)
    {M_cp : ℕ} (ks : Fin M_cp → ℤ) {i₁ i₂ : Fin M_cp} {sub₁ sub₂ : Bool}
    (hne : (i₁, sub₁) ≠ (i₂, sub₂)) (t : ℕ ×ₗ ℕ) :
    Disjoint
      (((cpRetxRule pl b ks i₁ sub₁).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
        (cpRetxRule_decided pl b ks i₁ sub₁)).isAt t)
      (((cpRetxRule pl b ks i₂ sub₂).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
        (cpRetxRule_decided pl b ks i₂ sub₂)).isAt t) := by
  refine SendRule.disjoint_message _ (cpRetxRule_decided pl b ks i₁ sub₁)
    (cpRetxRule_decided pl b ks i₂ sub₂) (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))) t
  have hord : ∀ (a₁ a₂ : Fin M_cp) (s₁ s₂ : Bool),
      a₁.1 < a₂.1 → ∀ d, cpRetxStop pl b ks a₁ s₁ d ≤ cpRetxStart pl b ks a₂ s₂ d := by
    intro a₁ a₂ s₁ s₂ hlt d
    have hsep := cpRetxAnchor_sep pl hcd b ks hlt d
    unfold cpRetxStart cpRetxStop; cases s₁ <;> cases s₂ <;> simp <;> linarith
  by_cases hi : i₁ = i₂
  · subst hi
    have hs : sub₁ ≠ sub₂ := fun h => hne (by simp [h])
    cases sub₁ <;> cases sub₂
    · exact absurd rfl hs
    · exact Or.inl fun d => le_of_eq (by
        unfold cpRetxRule retxBlockRule cpRetxStart cpRetxStop; rfl)
    · exact Or.inr fun d => le_of_eq (by
        unfold cpRetxRule retxBlockRule cpRetxStart cpRetxStop; rfl)
    · exact absurd rfl hs
  · rcases lt_or_gt_of_ne (fun h => hi (Fin.ext h)) with hlt | hlt
    · exact Or.inl (hord i₁ i₂ sub₁ sub₂ hlt)
    · exact Or.inr (hord i₂ i₁ sub₂ sub₁ hlt)

/-- **`Extra`-preserving subset-convolution lifting of `measure_chosen_groups_le`:**
keeps a global `MaskInvariant` event `G_extra` active on EVERY subset `S ⊆ Finset.univ` (including
`S = ∅` when all checkpoints fail via chosen drops). -/
theorem measure_maskInvariant_subset_drop_extra_le [Finite H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {T : Type} [LinearOrder T] [Countable T] {q : T → Draw H R → H × H → ℕ}
    (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ]
    (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A) {pm : κ → ℝ≥0∞}
    (hpm : ∀ a, drawLaw f (x a).link A ≤ pm a)
    {G_extra : Set (Draw H R)} (hG : MaskInvariant G_extra)
    {k : ℕ} {EpFail : Fin k → Set (Draw H R)} (hEp : ∀ i, MaskInvariant (EpFail i))
    {M : Fin k → Finset κ} (hM : ∀ i j : Fin k, i ≠ j → Disjoint (M i) (M j))
    {p_drop : Fin k → ℝ} (hp_nn : ∀ i, 0 ≤ p_drop i)
    (hp_sum : ∀ i, ∑ a ∈ M i, pm a ≤ ENNReal.ofReal (p_drop i))
    {epBound : Finset (Fin k) → ℝ} (heb_nn : ∀ S, 0 ≤ epBound S)
    (heb : ∀ S : Finset (Fin k),
      P {ω | D ω ∈ G_extra ∧ ∀ i ∈ S, D ω ∈ EpFail i} ≤ ENNReal.ofReal (epBound S)) :
    P {ω | D ω ∈ G_extra ∧ ∀ i : Fin k, D ω ∈ EpFail i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A}
      ≤ ENNReal.ofReal
          (subsetConv epBound (fun U : Finset (Fin k) => ∏ i ∈ U, p_drop i) Finset.univ) := by
  have _ := hD.prob
  unfold subsetConv
  rcases le_total 1 (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      epBound S * ∏ i ∈ Finset.univ \ S, p_drop i) with hmin | hmin
  · rw [min_eq_left hmin, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hmin]
  have hcov : {ω | D ω ∈ G_extra ∧ ∀ i : Fin k,
        D ω ∈ EpFail i ∨ ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A}
      ⊆ ⋃ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          {ω | (D ω ∈ G_extra ∧ ∀ i ∈ S, D ω ∈ EpFail i)
            ∧ ∀ i ∈ Finset.univ \ S, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A} := by
    classical
    intro ω ⟨hωG, hω⟩
    let S : Finset (Fin k) := Finset.univ.filter fun i => D ω ∈ EpFail i
    refine Set.mem_iUnion₂.2 ⟨S, Finset.mem_powerset.2 (Finset.subset_univ S),
      ⟨hωG, fun i hi => (Finset.mem_filter.1 hi).2⟩, fun i hi => ?_⟩
    have hn : D ω ∉ EpFail i := fun h => (Finset.mem_sdiff.1 hi).2
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    exact (hω i).resolve_left hn
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ =>
    mul_nonneg (heb_nn S) (Finset.prod_nonneg fun i _ => hp_nn i))]
  refine Finset.sum_le_sum fun S _ => ?_
  let F : Set (Draw H R) := G_extra ∩ ⋂ i ∈ S, EpFail i
  have hF_inv : MaskInvariant F := by
    refine ⟨hG.1.inter (Finset.measurableSet_biInter S fun i _ => (hEp i).1), fun c d => ?_⟩
    simp only [F, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr (hG.2 c d) (forall₂_congr fun i _ => (hEp i).2 c d)
  let J : Finset ℕ := (Finset.univ \ S).image Fin.val
  let M' : ℕ → Finset κ := fun n => if h : n < k then M ⟨n, h⟩ else ∅
  have hM' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (M' i) (M' j) := by
    intro i hi j hj hij
    obtain ⟨fi, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨fj, -, rfl⟩ := Finset.mem_image.1 hj
    simp only [M', fi.isLt, fj.isLt, ↓reduceDIte]
    exact hM fi fj (fun h => hij (congrArg Fin.val h))
  have hsub_ev : {ω | (D ω ∈ G_extra ∧ ∀ i ∈ S, D ω ∈ EpFail i)
        ∧ ∀ i ∈ Finset.univ \ S, ∃ a ∈ M i, D ω ∈ (x a).sentIn Set.univ A}
      ⊆ {ω | D ω ∈ F ∧ (∀ n ∈ J, ∃ a ∈ M' n, D ω ∈ (x a).sentIn Set.univ A)
          ∧ ∀ a ∈ (∅ : Finset κ), D ω ∈ (x a).sentIn Set.univ A} := by
    intro ω ⟨⟨hωG, hS⟩, hC⟩
    refine ⟨⟨hωG, Set.mem_iInter₂.2 hS⟩, fun n hn => ?_,
      fun _ ha => absurd ha (Finset.notMem_empty _)⟩
    obtain ⟨fi, hfi, rfl⟩ := Finset.mem_image.1 hn
    simp only [M', fi.isLt, ↓reduceDIte]
    exact hC fi hfi
  have hgrp := measure_chosen_groups_le hD hq hqm hmono x hdis hA hpm J M' ∅ hM'
    (fun _ _ => Finset.disjoint_empty_right _) hF_inv
  simp only [Finset.prod_empty, mul_one] at hgrp
  have hprod_le : ∏ n ∈ J, ∑ a ∈ M' n, pm a
      ≤ ENNReal.ofReal (∏ i ∈ Finset.univ \ S, p_drop i) := by
    rw [Finset.prod_image (fun a _ b _ h => Fin.ext h)]
    have heq : ∀ i ∈ Finset.univ \ S, ∑ a ∈ M' i.val, pm a = ∑ a ∈ M i, pm a := fun i _ => by
      simp only [M', i.isLt, ↓reduceDIte]
    rw [Finset.prod_congr rfl heq, ENNReal.ofReal_prod_of_nonneg (fun i _ => hp_nn i)]
    exact Finset.prod_le_prod fun i _ => hp_sum i
  have hF_eq : {ω | D ω ∈ F} = {ω | D ω ∈ G_extra ∧ ∀ i ∈ S, D ω ∈ EpFail i} := by
    ext ω; simp [F]
  rw [hF_eq] at hgrp
  refine (measure_mono hsub_ev).trans (hgrp.trans ?_)
  rw [ENNReal.ofReal_mul (heb_nn S)]
  exact mul_le_mul' (heb S) hprod_le

end ChosenEngine

/-! ## Section 3 — 5-Stage Geometric-Series Bound for `NoAncientRev` -/

section NoAncientRevBound

variable {H : Type} {R : ℕ}

/-- Exact closed-form geometric series for `∑' n : ℕ, ofReal (A * exp (-β * (D₀ + n * δ)))`. -/
theorem tsum_exp_decay_le {A β D₀ δ : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hδ : 0 < δ) :
    (∑' n : ℕ, ENNReal.ofReal (A * Real.exp (-β * (D₀ + (n : ℝ) * δ))))
      ≤ ENNReal.ofReal (A * Real.exp (-β * D₀) / (1 - Real.exp (-β * δ))) := by
  set q : ℝ := Real.exp (-β * δ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hterm : ∀ n : ℕ, A * Real.exp (-β * (D₀ + (n : ℝ) * δ))
      = (A * Real.exp (-β * D₀)) * q ^ n := fun n => by
    have h1 : Real.exp (-β * (D₀ + (n : ℝ) * δ)) = Real.exp (-β * D₀) * q ^ n := by
      rw [show q ^ n = Real.exp ((n : ℝ) * (-β * δ)) from (Real.exp_natCast_mul n (-β * δ)).symm,
        ← Real.exp_add]; congr 1; ring
    rw [h1, mul_assoc]
  have hsum : HasSum (fun n : ℕ => (A * Real.exp (-β * D₀)) * q ^ n)
      (A * Real.exp (-β * D₀) / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A * Real.exp (-β * D₀))
  have hnn : ∀ n : ℕ, 0 ≤ (A * Real.exp (-β * D₀)) * q ^ n := fun n =>
    mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (pow_nonneg hq0 n)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]

/-- Exact closed-form series for
`∑' n : ℕ, ofReal ((A + B * (D₀ + n * δ)) * exp (-β * (D₀ + n * δ)))`. -/
theorem tsum_linear_exp_decay_le {A B β D₀ δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D₀)
    (hβ : 0 < β) (hδ : 0 < δ) :
    (∑' n : ℕ, ENNReal.ofReal ((A + B * (D₀ + (n : ℝ) * δ))
        * Real.exp (-β * (D₀ + (n : ℝ) * δ))))
      ≤ ENNReal.ofReal (((A + B * D₀) / (1 - Real.exp (-β * δ))
          + B * δ * Real.exp (-β * δ) / (1 - Real.exp (-β * δ)) ^ 2)
        * Real.exp (-β * D₀)) := by
  set q : ℝ := Real.exp (-β * δ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hterm : ∀ n : ℕ, (A + B * (D₀ + (n : ℝ) * δ)) * Real.exp (-β * (D₀ + (n : ℝ) * δ))
      = ((A + B * D₀) * Real.exp (-β * D₀)) * q ^ n
        + (B * δ * Real.exp (-β * D₀)) * ((n : ℝ) * q ^ n) := fun n => by
    have h1 : Real.exp (-β * (D₀ + (n : ℝ) * δ)) = Real.exp (-β * D₀) * q ^ n := by
      rw [show q ^ n = Real.exp ((n : ℝ) * (-β * δ)) from (Real.exp_natCast_mul n (-β * δ)).symm,
        ← Real.exp_add]; congr 1; ring
    rw [h1]; ring
  have hsum1 : HasSum (fun n : ℕ => ((A + B * D₀) * Real.exp (-β * D₀)) * q ^ n)
      (((A + B * D₀) * Real.exp (-β * D₀)) / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hsum_nq : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])
    simpa only [div_eq_mul_inv] using h1
  have hsum2 : HasSum (fun n : ℕ => (B * δ * Real.exp (-β * D₀)) * ((n : ℝ) * q ^ n))
      ((B * δ * Real.exp (-β * D₀)) * (q / (1 - q) ^ 2)) :=
    hsum_nq.mul_left _
  have hsum := hsum1.add hsum2
  have hnn : ∀ n : ℕ, 0 ≤ ((A + B * D₀) * Real.exp (-β * D₀)) * q ^ n
      + (B * δ * Real.exp (-β * D₀)) * ((n : ℝ) * q ^ n) := fun n => by positivity
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  refine le_of_eq (congrArg ENNReal.ofReal ?_); ring

/-- Closed-form exponential decay helper for `e.longer (exp (-·))` summed over `D₀ + n * δ`. -/
def epLongerGeomSum (e : TwoPhaseEpisodes) (s_lin shift D₀ δ : ℝ) : ℝ :=
  (e.rate * (e.weight / e.rate₁))
      * Real.exp (-e.rate₁ * (s_lin * D₀ - shift)) / (1 - Real.exp (-e.rate₁ * s_lin * δ))
    + (e.rate * ((1 - e.weight) / e.rate₂))
      * Real.exp (-e.rate₂ * (s_lin * D₀ - shift)) / (1 - Real.exp (-e.rate₂ * s_lin * δ))
    + (e.load / (1 - e.ratio) * e.ratio)
      * Real.exp (-e.tilt * (s_lin * D₀ - shift)) / (1 - Real.exp (-e.tilt * s_lin * δ))

theorem epLongerGeomSum_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {s_lin shift D₀ δ : ℝ}
    (hs : 0 < s_lin) (hδ : 0 < δ) : 0 ≤ epLongerGeomSum e s_lin shift D₀ δ := by
  unfold epLongerGeomSum TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
  have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg; have h3 := hv.one_sub_weight_nonneg
  have h4 := hv.rate₁_pos; have h5 := hv.rate₂_pos; have hr := hv.ratio_nonneg
  have h6 : 0 < 1 - e.ratio := sub_pos.2 hv.ratio_lt_one
  have h7a : 0 < 1 - Real.exp (-e.rate₁ * s_lin * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < e.rate₁ * s_lin * δ := by positivity
      linarith))
  have h7b : 0 < 1 - Real.exp (-e.rate₂ * s_lin * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < e.rate₂ * s_lin * δ := by positivity
      linarith))
  have h7c : 0 < 1 - Real.exp (-e.tilt * s_lin * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < e.tilt * s_lin * δ := mul_pos (mul_pos hv.tilt_pos hs) hδ; linarith))
  positivity

private theorem tsum_single_exp_shift_le {A r s_lin shift D₀ δ : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hs : 0 < s_lin) (hδ : 0 < δ) :
    (∑' n : ℕ, ENNReal.ofReal (A * Real.exp (-(r * (s_lin * (D₀ + (n : ℝ) * δ) - shift)))))
      ≤ ENNReal.ofReal (A * Real.exp (-r * (s_lin * D₀ - shift))
          / (1 - Real.exp (-r * s_lin * δ))) := by
  have hterm : ∀ n : ℕ, A * Real.exp (-(r * (s_lin * (D₀ + (n : ℝ) * δ) - shift)))
      = (A * Real.exp (r * shift)) * Real.exp (-(r * s_lin) * (D₀ + (n : ℝ) * δ)) := fun n => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hterm]
  refine (tsum_exp_decay_le (mul_nonneg hA (Real.exp_pos _).le) (mul_pos hr hs) hδ).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  have he : Real.exp (r * shift) * Real.exp (-(r * s_lin) * D₀)
      = Real.exp (-r * (s_lin * D₀ - shift)) := by rw [← Real.exp_add]; congr 1; ring
  have hden : -(r * s_lin) * δ = -r * s_lin * δ := by ring
  rw [mul_assoc, he, hden]

theorem tsum_epLonger_le {e : TwoPhaseEpisodes} (hv : e.Valid) {s_lin shift D₀ δ : ℝ}
    (hs : 0 < s_lin) (hδ : 0 < δ) :
    (∑' n : ℕ, ENNReal.ofReal (e.longer (fun z => Real.exp (-z))
        (s_lin * (D₀ + (n : ℝ) * δ) - shift)))
      ≤ ENNReal.ofReal (epLongerGeomSum e s_lin shift D₀ δ) := by
  have hA1 : 0 ≤ e.rate * (e.weight / e.rate₁) := by
    have := hv.rate_nonneg; have := hv.weight_nonneg; have := hv.rate₁_pos; positivity
  have hA2 : 0 ≤ e.rate * ((1 - e.weight) / e.rate₂) := by
    have := hv.rate_nonneg; have := hv.one_sub_weight_nonneg; have := hv.rate₂_pos; positivity
  have hA3 : 0 ≤ e.load / (1 - e.ratio) * e.ratio := by
    unfold TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
    have := hv.rate_nonneg; have := hv.weight_nonneg; have := hv.one_sub_weight_nonneg
    have := hv.rate₁_pos; have := hv.rate₂_pos; have := hv.ratio_nonneg
    have : 0 < 1 - e.ratio := sub_pos.2 hv.ratio_lt_one; positivity
  have hsplit : ∀ n : ℕ, ENNReal.ofReal (e.longer (fun z => Real.exp (-z))
        (s_lin * (D₀ + (n : ℝ) * δ) - shift))
      = ENNReal.ofReal ((e.rate * (e.weight / e.rate₁))
          * Real.exp (-(e.rate₁ * (s_lin * (D₀ + (n : ℝ) * δ) - shift))))
        + ENNReal.ofReal ((e.rate * ((1 - e.weight) / e.rate₂))
          * Real.exp (-(e.rate₂ * (s_lin * (D₀ + (n : ℝ) * δ) - shift))))
        + ENNReal.ofReal ((e.load / (1 - e.ratio) * e.ratio)
          * Real.exp (-(e.tilt * (s_lin * (D₀ + (n : ℝ) * δ) - shift)))) := fun n => by
    have hnn1 : 0 ≤ (e.rate * (e.weight / e.rate₁))
        * Real.exp (-(e.rate₁ * (s_lin * (D₀ + (n : ℝ) * δ) - shift))) := by positivity
    have hnn2 : 0 ≤ (e.rate * ((1 - e.weight) / e.rate₂))
        * Real.exp (-(e.rate₂ * (s_lin * (D₀ + (n : ℝ) * δ) - shift))) := by positivity
    have hnn3 : 0 ≤ (e.load / (1 - e.ratio) * e.ratio)
        * Real.exp (-(e.tilt * (s_lin * (D₀ + (n : ℝ) * δ) - shift))) := by positivity
    rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
    congr 1; unfold TwoPhaseEpisodes.longer; ring
  simp_rw [hsplit]
  rw [tsum_add, tsum_add]
  have hb1 := tsum_single_exp_shift_le (shift := shift) (D₀ := D₀) hA1 hv.rate₁_pos hs hδ
  have hb2 := tsum_single_exp_shift_le (shift := shift) (D₀ := D₀) hA2 hv.rate₂_pos hs hδ
  have hb3 := tsum_single_exp_shift_le (shift := shift) (D₀ := D₀) hA3 hv.tilt_pos hs hδ
  refine (add_le_add (add_le_add hb1 hb2) hb3).trans ?_
  have hd1 : 0 < 1 - Real.exp (-e.rate₁ * s_lin * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < e.rate₁ * s_lin * δ := mul_pos (mul_pos hv.rate₁_pos hs) hδ; linarith))
  have hd2 : 0 < 1 - Real.exp (-e.rate₂ * s_lin * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < e.rate₂ * s_lin * δ := mul_pos (mul_pos hv.rate₂_pos hs) hδ; linarith))
  have hd3 : 0 < 1 - Real.exp (-e.tilt * s_lin * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by
      have : 0 < e.tilt * s_lin * δ := mul_pos (mul_pos hv.tilt_pos hs) hδ; linarith))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

/-- Closed-form series helper for a redrawn jitter tail summed over `D₀ + n * δ`. -/
def redrawnGeomSum (rate w_lin C θ s_lin shift D₀ δ : ℝ) : ℝ :=
  let β := θ * s_lin
  let q := Real.exp (-β * δ)
  ((1 + rate * w_lin * D₀) / (1 - q) + rate * w_lin * δ * q / (1 - q) ^ 2)
    * (C * Real.exp (θ * shift) * Real.exp (-β * D₀))

theorem redrawnGeomSum_nonneg {rate w_lin C θ s_lin shift D₀ δ : ℝ}
    (hr : 0 ≤ rate) (hw : 0 ≤ w_lin) (hC : 0 ≤ C) (hθ : 0 < θ) (hs : 0 < s_lin)
    (hD : 0 ≤ D₀) (hδ : 0 < δ) :
    0 ≤ redrawnGeomSum rate w_lin C θ s_lin shift D₀ δ := by
  unfold redrawnGeomSum; dsimp only
  have hq : 0 < 1 - Real.exp (-(θ * s_lin) * δ) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hθ hs]))
  positivity

variable [DecidableEq H]

/-- Closed-form geometric-series bound on `P (¬ NoAncientRev pl la b k_busy K_prev)` using the
5-stage split `(1/20, 1/5, 1/5, 1/5, 3/20, 1/10, 1/10)`. -/
def noAncientRevProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (sp : WifiEpSpecs m f j) (K_prev : ℕ) : ℝ :=
  let δ := pl.tickLo
  let D₀ := ((K_prev + 1 : ℕ) : ℝ) * δ - t34 m p
  let rtt := f.roundTrip j m.sender
  let c_ms := f.stormCoupling j m.sender
  let c_cs := f.channelCoupling j m.sender
  let J_rev := 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender
  let p_hp1 := epLongerGeomSum sp.hp1 (1 / 20) 0 D₀ δ
  let p_lpR := epLongerGeomSum sp.lpR (1 / 5) 0 D₀ δ
  let p_ms1 := if 0 < c_ms then epLongerGeomSum sp.ms1 (1 / (5 * c_ms) - 1 / 20) 0 D₀ δ else 0
  let p_cs := if 0 < c_cs then epLongerGeomSum sp.cs (1 / (5 * c_cs) - 1 / 20) rtt D₀ δ else 0
  let p_tx := redrawnGeomSum (f.txJitterRate j) (1 / 20) sp.txR_exp.C sp.txR_exp.θ
    (1 / 20) (rtt / 3) D₀ δ
  let p_own := redrawnGeomSum (f.jitterRate j m.sender) (13 / 20) sp.ownR_exp.C sp.ownR_exp.θ
    (1 / (20 * J_rev)) (rtt / (3 * J_rev)) D₀ δ
  let p_pkt := 2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * rtt / 3)
    * Real.exp (-(sp.pktR_exp.θ / 20) * D₀) / (1 - Real.exp (-(sp.pktR_exp.θ / 20) * δ))
  let p_rx := redrawnGeomSum (f.rxJitterRate m.sender) (4 / 5) sp.rx0_exp.C sp.rx0_exp.θ
    (1 / 10) 0 D₀ δ
  let p_hp0 := epLongerGeomSum sp.hp0 (1 / 10) 0 D₀ δ
  p_hp1 + p_lpR + p_ms1 + p_cs + p_tx + p_own + p_pkt + p_rx + p_hp0

/-- Single-`k'` packet-jitter tail for `fbNum pl la b k'`: handles both hit (`gridFbRule` via
`measure_chosen_one_upper_le`) and non-hit (`fbNum = 0` via `pktJitter_law`). -/
theorem measure_pktJitter_fbNum_gt_le [Fintype H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (pl : WifiArqPlan m f p j L) (la : ℕ+) (b : ℕ) (k' : ℤ) (u : ℝ) :
    P {ω | u < (D ω).pktJitter j m.sender (fbNum pl la b k' (D ω))}
      ≤ 2 * f.pktJitterLaw j m.sender (Set.Ioi u) := by
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
  have _ := hD.prob
  set cfg := ToldConfig.ofTold m
  have hσ := adaptiveCodedSolution_codedMeasurable cfg p
  set zOf : Draw H R → ℤ := fun d => pl.z0 b d + k'
  have hz_m : Measurable zOf := (pl.measurable_z0 b).add_const k'
  have hz_inv : ∀ c d, zOf (maskDraw c d) = zOf d := fun c d => by simp [zOf, pl.z0_maskDraw]
  set r := gridFbRule (m := m) p j zOf
  have hr_dec : r.Decided := gridFbRule_decided (m := m) p j hz_m hz_inv
  set x := r.message hσ m f la hr_dec
  have hcov : {ω | u < (D ω).pktJitter j m.sender (fbNum pl la b k' (D ω))}
      ⊆ {ω | D ω ∈ Set.univ ∧ D ω ∈ x.sentIn Set.univ (Set.Ioi u ×ˢ Set.univ)}
        ∪ {ω | u < (D ω).pktJitter j m.sender 0} := by
    intro ω hω
    by_cases hhit : ∃ t, D ω ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la t
    · obtain ⟨t, ht⟩ := hhit
      left; refine ⟨trivial, t, Set.mem_univ t, ht, ?_⟩
      change (D ω).pktJitter j m.sender (sentBefore _ m f la t (D ω) (j, m.sender)) > u ∧ True
      refine ⟨?_, trivial⟩
      have hnum : fbNum pl la b k' (D ω) = sentBefore _ m f la t (D ω) (j, m.sender) :=
        SendRule.number_eq ht
      rwa [← hnum]
    · right
      have h0 : fbNum pl la b k' (D ω) = 0 := by
        classical
        change (if h : ∃ t, D ω ∈ r.firstAt (adaptiveCodedSolution cfg p) m f la t
          then _ else 0) = 0
        exact dite_eq_right hhit
      change u < (D ω).pktJitter j m.sender 0
      rwa [← h0]
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  have h1 : P {ω | D ω ∈ Set.univ ∧ D ω ∈ x.sentIn Set.univ (Set.Ioi u ×ˢ Set.univ)}
      ≤ f.pktJitterLaw j m.sender (Set.Ioi u) := by
    have hA : MeasurableSet (Set.Ioi u ×ˢ (Set.univ : Set Bool)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have hdl : drawLaw f x.link (Set.Ioi u ×ˢ (Set.univ : Set Bool))
        ≤ f.pktJitterLaw j m.sender (Set.Ioi u) := by
      have _ := dropLaw_prob (f.lossProbability_nonneg j m.sender)
        (f.lossProbability_lt_one j m.sender).le
      change (f.pktJitterLaw j m.sender).prod (dropLaw (f.lossProbability j m.sender))
        (Set.Ioi u ×ˢ Set.univ) ≤ _
      rw [Measure.prod_prod, measure_univ, mul_one]
    have hm := measure_chosen_one_upper_le (S := Set.univ) hD (knownAt_sentBefore _ m f la)
      (measurable_sentBefore hσ) x hA hdl MeasurableSet.univ
      (fun t _ => knownAt_sentBefore _ m f la t)
    simpa only [Set.mem_univ, Set.ofPred_true, measure_univ, one_mul] using hm
  have h2 : P {ω | u < (D ω).pktJitter j m.sender 0}
      = f.pktJitterLaw j m.sender (Set.Ioi u) := by
    have _ : ∀ _ : ℕ, IsProbabilityMeasure (f.pktJitterLaw j m.sender) :=
      fun _ => f.pktJitterLaw_prob j m.sender
    have hpi := hD.pktJitter_law j m.sender
    have hpre : {ω | u < (D ω).pktJitter j m.sender 0}
        = (fun ω => (D ω).pktJitter j m.sender) ⁻¹' ((fun g : ℕ → ℝ => g 0) ⁻¹' Set.Ioi u) := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable
      ((measurable_pi_apply (0 : ℕ)) measurableSet_Ioi), hpi.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw j m.sender) 0)
        |>.measure_preimage measurableSet_Ioi.nullMeasurableSet]
  rw [h2, two_mul]
  exact add_le_add h1 le_rfl

/-- Independence of any `clockSplitParts`-determined time `τ` from a single non-`clockSplit` part
`pt`. -/
theorem indepFun_clockSplit_part [Fintype H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) {pt : Part H R} (hpt : pt ∉ clockSplitParts H R)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d)
    {α : Type*} [MeasurableSpace α] {g : Draw H R → α} (hg : Measurable g)
    (hg_pt : ∀ d, g (keepDraw {pt} d) = g d) :
    IndepFun (fun ω => τ (D ω)) (fun ω => g (D ω)) P := by
  have hdis : Disjoint (clockSplitParts H R) ({pt} : Set (Part H R)) :=
    Set.disjoint_singleton_right.2 hpt
  exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hτ hg).congr
    (ae_of_all _ fun ω => hτ_cs (D ω)) (ae_of_all _ fun ω => hg_pt (D ω))

/-- `backlogM` tail at an independent `clockSplitParts`-determined random time `τ`. -/
theorem measure_backlogM_gt_clockSplit_le [Fintype H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) {e : TwoPhaseEpisodes} (hv : e.Valid)
    {pt : Part H R} (hpt : pt ∉ clockSplitParts H R)
    {X : Draw H R → Time → ℝ} (hXm : Measurable X)
    (hX : EpisodeProcess e.rate e.law (fun ω => X (D ω)) P)
    (hX_pt : ∀ d, X (keepDraw {pt} d) = X d)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u < backlogM (X (D ω)) (τ (D ω))}
      ≤ ENNReal.ofReal (e.longer (fun z => Real.exp (-z)) u) := by
  have _ := hD.prob
  have hind := indepFun_clockSplit_part hD hpt hτ hτ_cs hXm hX_pt
  have hSm : MeasurableSet {q : Time × (Time → ℝ) | u < backlogM q.2 q.1} :=
    measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
  exact measure_mem_le_of_indepFun (hτ.comp_aemeasurable hD.aemeasurable)
    (hXm.comp_aemeasurable hD.aemeasurable) hind hSm fun t =>
      hv.measure_gt_le (fun _ _ => le_rfl) hX t hu

/-- Redrawn-supremum tail on `[τ, τ + W]` for a `clockSplitParts`-determined time `τ` and any
`(countPart, levelPart)` pair disjoint from `clockSplitParts`. -/
theorem measure_redrawn_clockSplit_gt_le [Fintype H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {ptC ptL : Part H R} (hC_cs : ptC ∉ clockSplitParts H R) (hL_cs : ptL ∉ clockSplitParts H R)
    (hne : ptC ≠ ptL) {r W : ℝ} (hW : 0 ≤ W) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable L)
    (hC_pt : ∀ d, C (keepDraw {ptC} d) = C d) (hL_pt : ∀ d, L (keepDraw {ptL} d) = L d)
    (hC_pair : ∀ d, C (keepDraw {ptC, ptL} d) = C d)
    (hL_pair : ∀ d, L (keepDraw {ptC, ptL} d) = L d)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) (fun ω => C (D ω)) P)
    (hL_law : HasLaw (fun ω => L (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d) (B : ℝ) :
    P {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W), B < redrawn (C (D ω)) (L (D ω)) t}
      ≤ (1 + ENNReal.ofReal (r * W)) * μ (Set.Ioi B) := by
  have _ := hD.prob
  have hdisCL : Disjoint ({ptC} : Set (Part H R)) ({ptL} : Set (Part H R)) :=
    Set.disjoint_singleton.2 hne
  have hindCL : IndepFun (fun ω => C (D ω)) (fun ω => L (D ω)) P :=
    ((indepFun_keepDraw_of_disjoint hD hdisCL).comp hCm hLm).congr
      (ae_of_all _ fun ω => hC_pt (D ω)) (ae_of_all _ fun ω => hL_pt (D ω))
  have hdisτ : Disjoint (clockSplitParts H R) ({ptC, ptL} : Set (Part H R)) := by
    rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]; exact ⟨hC_cs, hL_cs⟩
  have hindτ : IndepFun (fun ω => τ (D ω)) (fun ω => (C (D ω), L (D ω))) P :=
    ((indepFun_keepDraw_of_disjoint hD hdisτ).comp hτ (hCm.prodMk hLm)).congr
      (ae_of_all _ fun ω => hτ_cs (D ω))
      (ae_of_all _ fun ω => Prod.ext (hC_pair (D ω)) (hL_pair (D ω)))
  exact measure_redrawn_sup_gt_le hW hC_ep (hCm.comp_aemeasurable hD.aemeasurable) hL_law hindCL
    (hτ.comp_aemeasurable hD.aemeasurable) hindτ B

/-- Countable-union geometric bound for a redrawn jitter process over `D_n = D₀ + n * δ`. -/
private theorem measure_iUnion_redrawn_geom_le [Fintype H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {ptC ptL : Part H R} (hC_cs : ptC ∉ clockSplitParts H R) (hL_cs : ptL ∉ clockSplitParts H R)
    (hne : ptC ≠ ptL) {r : ℝ} (hr : 0 ≤ r) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ex : ExpTailSpec μ) {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable L)
    (hC_pt : ∀ d, C (keepDraw {ptC} d) = C d) (hL_pt : ∀ d, L (keepDraw {ptL} d) = L d)
    (hC_pair : ∀ d, C (keepDraw {ptC, ptL} d) = C d)
    (hL_pair : ∀ d, L (keepDraw {ptC, ptL} d) = L d)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) (fun ω => C (D ω)) P)
    (hL_law : HasLaw (fun ω => L (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    {uOf : ℕ → Draw H R → Time} (hu_m : ∀ n, Measurable (uOf n))
    (hu_cs : ∀ n d, uOf n (keepDraw (clockSplitParts H R) d) = uOf n d)
    {w_lin s_lin shift D₀ δ : ℝ} (hw : 0 ≤ w_lin) (hs : 0 < s_lin) (hD0 : 0 < D₀) (hδ : 0 < δ)
    (hB0 : 0 ≤ s_lin * D₀ - shift) :
    P (⋃ n : ℕ, {ω | ∃ t ∈ Set.Icc (uOf n (D ω)) (uOf n (D ω) + w_lin * (D₀ + (n : ℝ) * δ)),
        s_lin * (D₀ + (n : ℝ) * δ) - shift < redrawn (C (D ω)) (L (D ω)) t})
      ≤ ENNReal.ofReal (redrawnGeomSum r w_lin ex.C ex.θ s_lin shift D₀ δ) := by
  have _ := hD.prob
  have hA : 0 ≤ ex.C * Real.exp (ex.θ * shift) := mul_nonneg ex.hC (Real.exp_pos _).le
  have hB : 0 ≤ r * w_lin * (ex.C * Real.exp (ex.θ * shift)) := by positivity
  have hterm : ∀ n : ℕ,
      P {ω | ∃ t ∈ Set.Icc (uOf n (D ω)) (uOf n (D ω) + w_lin * (D₀ + (n : ℝ) * δ)),
          s_lin * (D₀ + (n : ℝ) * δ) - shift < redrawn (C (D ω)) (L (D ω)) t}
        ≤ ENNReal.ofReal ((ex.C * Real.exp (ex.θ * shift)
              + r * w_lin * (ex.C * Real.exp (ex.θ * shift)) * (D₀ + (n : ℝ) * δ))
            * Real.exp (-(ex.θ * s_lin) * (D₀ + (n : ℝ) * δ))) := fun n => by
    set Dn := D₀ + (n : ℝ) * δ
    have hW : 0 ≤ w_lin * Dn := mul_nonneg hw (by positivity)
    have hBn : 0 ≤ s_lin * Dn - shift := by
      have : 0 ≤ s_lin * ((n : ℝ) * δ) := by positivity
      dsimp only [Dn]; linarith
    have h1 := measure_redrawn_clockSplit_gt_le hD hC_cs hL_cs hne hW hCm hLm hC_pt hL_pt
      hC_pair hL_pair hC_ep hL_law (hu_m n) (hu_cs n) (s_lin * Dn - shift)
    refine h1.trans ((mul_le_mul' le_rfl (ex.bound _ hBn)).trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hr hW),
      ← ENNReal.ofReal_mul (by nlinarith [mul_nonneg hr hW])]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have hexp : Real.exp (-ex.θ * (s_lin * Dn - shift))
        = Real.exp (ex.θ * shift) * Real.exp (-(ex.θ * s_lin) * Dn) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans ?_)
  refine (tsum_linear_exp_decay_le hA hB hD0.le (mul_pos ex.hθ hs) hδ).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  unfold redrawnGeomSum; dsimp only; ring

/-- Deterministic 5-stage covering for `¬ NoAncientRev` on any regular shaped draw `d`. -/
private theorem not_noAncientRev_five_stage {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (la : ℕ+)
    (b k_busy K_prev : ℕ) {d : Draw H R} (hreg : d.Regular f) (hsh : d.Shaped f)
    (hD₀_pos : 0 < ((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p)
    (hnot : ¬ NoAncientRev pl la b k_busy K_prev d) :
    let δ := pl.tickLo
    let D₀ := ((K_prev + 1 : ℕ) : ℝ) * δ - t34 m p
    let rtt := f.roundTrip j m.sender
    let c_ms := f.stormCoupling j m.sender
    let c_cs := f.channelCoupling j m.sender
    let J_rev := 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender
    ∃ n : ℕ,
      let k' : ℤ := -(k_busy : ℤ) - (K_prev : ℤ) - 1 - (n : ℤ)
      let Dn := D₀ + (n : ℝ) * δ
      let u := pl.gridTime b k' d
      ((1 / 20) * Dn < backlogM (d.hostPaused j) u)
      ∨ ((1 / 5) * Dn < backlogM (d.linkPaused j m.sender) (u + (1 / 20) * Dn))
      ∨ (0 < c_ms ∧ (1 / (5 * c_ms) - 1 / 20) * Dn < backlogM (d.mediumStorm j) (u + (1 / 20) * Dn))
      ∨ (0 < c_cs ∧ (1 / (5 * c_cs) - 1 / 20) * Dn - rtt
          < backlogM d.channelStorm (u + (1 / 20) * Dn + rtt))
      ∨ (∃ t ∈ Set.Icc u (u + (1 / 20) * Dn),
          (1 / 20) * Dn - rtt / 3 < redrawn (d.txJitterCount j) (d.txJitterLevel j) t)
      ∨ (∃ t ∈ Set.Icc u (u + (13 / 20) * Dn),
          (1 / (20 * J_rev)) * Dn - rtt / (3 * J_rev)
            < redrawn (d.jitterCount j m.sender) (d.jitterLevel j m.sender) t)
      ∨ ((1 / 20) * Dn - rtt / 3 < d.pktJitter j m.sender (fbNum pl la b k' d))
      ∨ (∃ t ∈ Set.Icc u (u + (4 / 5) * Dn),
          (1 / 10) * Dn < redrawn (d.rxJitterCount m.sender) (d.rxJitterLevel m.sender) t)
      ∨ ((1 / 10) * Dn < backlogM (d.hostPaused m.sender) (u + (9 / 10) * Dn)) := by
  intro δ D₀ rtt c_ms c_cs J_rev
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) htick
  have hJ_pos : 0 < J_rev := by
    have := f.stormJitterFactor_nonneg j m.sender
    have := f.channelJitterFactor_nonneg j m.sender
    dsimp only [J_rev]; linarith
  have hcms_nn : 0 ≤ c_ms := f.stormCoupling_nonneg j m.sender
  have hccs_nn : 0 ≤ c_cs := f.channelCoupling_nonneg j m.sender
  unfold NoAncientRev at hnot; push Not at hnot
  obtain ⟨k', hk'_lt, -, hobs_gt⟩ := hnot
  set n : ℕ := (-(k_busy : ℤ) - (K_prev : ℤ) - 1 - k').toNat
  have hk'_eq : k' = -(k_busy : ℤ) - (K_prev : ℤ) - 1 - (n : ℤ) := by dsimp only [n]; omega
  refine ⟨n, ?_⟩
  set Dn := D₀ + (n : ℝ) * δ
  set u := pl.gridTime b k' d
  rw [← hk'_eq]
  have hDn_pos : 0 < Dn := by dsimp only [Dn]; positivity
  have hgap : Dn ≤ pl.gridTime b (-(k_busy : ℤ)) d - t34 m p - u := by
    have h1 := (pl.gridTime_diff_bounds htick hreg b
      (k₁ := k') (k₂ := -(k_busy : ℤ)) (by omega)).1
    have hsub : ((-(k_busy : ℤ) - k' : ℤ) : ℝ) = ((K_prev + 1 : ℕ) : ℝ) + (n : ℝ) := by
      rw [hk'_eq]; push_cast; ring
    rw [hsub] at h1; dsimp only [Dn, D₀, u, δ] at *; linarith
  set q := fbNum pl la b k' d
  have hobs_s5 : u + Dn < d.observed f j m.sender u q := by linarith
  set s1 := u + (1 / 20) * Dn; set s2 := u + (13 / 20) * Dn
  set s3 := u + (4 / 5) * Dn; set s4 := u + (9 / 10) * Dn
  set lv := d.leaves j u
  by_cases hlv : s1 < lv
  · left
    dsimp only [s1, lv, Draw.leaves] at hlv
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)] at hlv; linarith
  push Not at hlv
  have hu_le_lv : u ≤ lv := le_add_of_nonneg_right (backlog_nonneg _ _)
  set rel := d.released j m.sender u
  set sb := GenerativeWorld.backlog (d.mediumStorm j) lv
  set chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f j u)
  by_cases hst2 : s2 < rel + c_ms * sb + c_cs * chb
  · right
    have hrel_le : rel ≤ s1 + backlogM (d.linkPaused j m.sender) s1 := by
      dsimp only [rel, Draw.released]
      rw [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender)]
      exact add_backlogM_mono (hsh.linkPaused_monotone j m.sender)
        (hsh.linkPaused_right j m.sender) hlv
    have hsb_le : sb ≤ (1 / 20) * Dn + backlogM (d.mediumStorm j) s1 := by
      have h1 := add_backlogM_mono (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j) hlv
      rw [← backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j)] at h1
      dsimp only [sb, s1] at h1 ⊢; linarith
    have hct_le : d.channelTime f j u ≤ s1 + rtt := by
      have := (hreg.split_mem j m.sender).2; have := (f.roundTrip_pos j m.sender).le
      dsimp only [Draw.channelTime, rtt]; nlinarith
    have hu_le_ct : u ≤ d.channelTime f j u := by
      have := (hreg.split_mem j m.sender).1.le; have := (f.roundTrip_pos j m.sender).le
      dsimp only [Draw.channelTime, rtt]; nlinarith
    have hchb_le : chb ≤ (1 / 20) * Dn + rtt + backlogM d.channelStorm (s1 + rtt) := by
      have h1 := add_backlogM_mono hsh.channelStorm_monotone hsh.channelStorm_right hct_le
      rw [← backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right] at h1
      dsimp only [chb, s1] at h1 ⊢; linarith
    by_cases h2a : (1 / 5) * Dn < backlogM (d.linkPaused j m.sender) s1
    · left; exact h2a
    by_cases h2b : (1 / 5) * Dn < c_ms * sb
    · right; left
      have hpos : 0 < c_ms := by
        by_contra h0; push Not at h0
        rw [le_antisymm h0 hcms_nn, zero_mul] at h2b; linarith
      refine ⟨hpos, ?_⟩
      have hdiv : (1 / (5 * c_ms)) * Dn < sb := by
        have : (1 / (5 * c_ms)) * Dn * c_ms = (1 / 5) * Dn := by field_simp [hpos.ne']
        nlinarith
      linarith
    · right; right; left
      have h2c : (1 / 5) * Dn < c_cs * chb := by dsimp only [s1, s2] at hst2 hrel_le ⊢; linarith
      have hpos : 0 < c_cs := by
        by_contra h0; push Not at h0
        rw [le_antisymm h0 hccs_nn, zero_mul] at h2c; linarith
      refine ⟨hpos, ?_⟩
      have hdiv : (1 / (5 * c_cs)) * Dn < chb := by
        have : (1 / (5 * c_cs)) * Dn * c_cs = (1 / 5) * Dn := by field_simp [hpos.ne']
        nlinarith
      linarith
  push Not at hst2
  have hu_le_rel : u ≤ rel := hu_le_lv.trans (le_add_of_nonneg_right (backlog_nonneg _ _))
  have hrel_s2 : rel ≤ s2 := by
    have h1 := mul_nonneg hcms_nn (backlog_nonneg (d.mediumStorm j) lv)
    have h2 := mul_nonneg hccs_nn (backlog_nonneg d.channelStorm (d.channelTime f j u))
    linarith
  set arr := d.arrivesAtRx f j m.sender u q
  by_cases harr : s3 < arr
  · right; right; right; right
    have hjsc_le : 1 + (if 0 < sb then f.stormJitterFactor j m.sender else 0)
        + (if 0 < chb then f.channelJitterFactor j m.sender else 0) ≤ J_rev := by
      have := f.stormJitterFactor_nonneg j m.sender
      have := f.channelJitterFactor_nonneg j m.sender
      dsimp only [J_rev]; split_ifs <;> linarith
    have hown_nn : 0 ≤ d.jitter j m.sender rel := by
      unfold Draw.jitter; exact hreg.jitter_nonneg j m.sender _
    have hsp_le : d.split j m.sender * f.roundTrip j m.sender ≤ rtt := by
      have := (hreg.split_mem j m.sender).2.le; have := (f.roundTrip_pos j m.sender).le
      dsimp only [rtt]; nlinarith
    have hsum_gt : (3 / 20) * Dn - rtt
        < d.txJitter j lv + J_rev * d.jitter j m.sender rel + d.pktJitter j m.sender q := by
      have harr_eq : arr = rel + c_ms * sb + c_cs * chb + d.txJitter j lv
          + d.split j m.sender * f.roundTrip j m.sender
          + (1 + (if 0 < sb then f.stormJitterFactor j m.sender else 0)
              + (if 0 < chb then f.channelJitterFactor j m.sender else 0))
            * d.jitter j m.sender rel + d.pktJitter j m.sender q := rfl
      have := mul_le_mul_of_nonneg_right hjsc_le hown_nn
      dsimp only [s2, s3] at hst2 harr; linarith
    by_cases htx : (1 / 20) * Dn - rtt / 3 < d.txJitter j lv
    · left; exact ⟨lv, ⟨hu_le_lv, hlv⟩, htx⟩
    by_cases hown : (1 / 20) * Dn - rtt / 3 < J_rev * d.jitter j m.sender rel
    · right; left; refine ⟨rel, ⟨hu_le_rel, hrel_s2⟩, ?_⟩
      change (1 / (20 * J_rev)) * Dn - rtt / (3 * J_rev) < d.jitter j m.sender rel
      have hmul : ((1 / (20 * J_rev)) * Dn - rtt / (3 * J_rev)) * J_rev
          = (1 / 20) * Dn - rtt / 3 := by field_simp [hJ_pos.ne']
      nlinarith
    · right; right; left; linarith
  push Not at harr
  have hu_le_arr : u ≤ arr := by
    have h1 := mul_nonneg hcms_nn (backlog_nonneg (d.mediumStorm j) lv)
    have h2 := mul_nonneg hccs_nn (backlog_nonneg d.channelStorm (d.channelTime f j u))
    have h3 : 0 ≤ d.txJitter j lv := by unfold Draw.txJitter; exact hreg.txJitter_nonneg j _
    have h4 := mul_nonneg (hreg.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have h5 : 0 ≤ (1 + (if 0 < sb then f.stormJitterFactor j m.sender else 0)
          + (if 0 < chb then f.channelJitterFactor j m.sender else 0))
        * d.jitter j m.sender rel := by
      have ha := f.stormJitterFactor_nonneg j m.sender
      have hb := f.channelJitterFactor_nonneg j m.sender
      have hc : 0 ≤ d.jitter j m.sender rel := by
        unfold Draw.jitter; exact hreg.jitter_nonneg j m.sender _
      refine mul_nonneg ?_ hc; split_ifs <;> linarith
    have h6 := hreg.pktJitter_nonneg j m.sender q
    change u ≤ rel + c_ms * sb + c_cs * chb + d.txJitter j lv
      + d.split j m.sender * f.roundTrip j m.sender + _ + d.pktJitter j m.sender q
    linarith
  set rch := d.reaches f j m.sender u q
  by_cases hrch : s4 < rch
  · right; right; right; right; right; right; right; left
    refine ⟨arr, ⟨hu_le_arr, harr⟩, ?_⟩
    change (1 / 10) * Dn < d.rxJitter m.sender arr
    dsimp only [rch, Draw.reaches, s3, s4] at hrch harr ⊢; linarith
  push Not at hrch
  right; right; right; right; right; right; right; right
  have hobs_le : d.observed f j m.sender u q ≤ s4 + backlogM (d.hostPaused m.sender) s4 := by
    unfold Draw.observed
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    exact add_backlogM_mono (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) hrch
  dsimp only [s4] at hobs_le ⊢; linarith

/-- **5-stage geometric-series bound on `¬ NoAncientRev pl la b k_busy K_prev`**
(`measure_not_noAncientRev_le`): holds unconditionally for any `k_busy : ℕ` and `K_prev : ℕ` once
the initial separation `D₀ = (K_prev + 1) * pl.tickLo - t34 m p` clears the reverse RTT and
coupling slack. -/
theorem measure_not_noAncientRev_le [Fintype H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (pl : WifiArqPlan m f p j L) (sp : WifiEpSpecs m f j)
    (htick : 0 < p.tick) (la : ℕ+) (b k_busy K_prev : ℕ)
    (hD₀_pos : 0 < ((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p)
    (hcms_lt : f.stormCoupling j m.sender < 4)
    (hccs_lt : f.channelCoupling j m.sender < 4)
    (hrtt_cs : f.channelCoupling j m.sender > 0 →
      f.roundTrip j m.sender ≤ (1 / (5 * f.channelCoupling j m.sender) - 1 / 20)
        * (((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p))
    (hrtt_jit : f.roundTrip j m.sender ≤ (3 / 20)
      * (((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p)) :
    P {ω | ¬ NoAncientRev pl la b k_busy K_prev (D ω)}
      ≤ ENNReal.ofReal (noAncientRevProb pl sp K_prev) := by
  have _ := hD.prob
  set δ := pl.tickLo
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) htick
  set D₀ := ((K_prev + 1 : ℕ) : ℝ) * δ - t34 m p
  set rtt := f.roundTrip j m.sender
  set c_ms := f.stormCoupling j m.sender
  set c_cs := f.channelCoupling j m.sender
  set J_rev := 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender
  have hJ_pos : 0 < J_rev := by
    have := f.stormJitterFactor_nonneg j m.sender
    have := f.channelJitterFactor_nonneg j m.sender
    dsimp only [J_rev]; linarith
  let kOf : ℕ → ℤ := fun n => -(k_busy : ℤ) - (K_prev : ℤ) - 1 - (n : ℤ)
  let DOf : ℕ → ℝ := fun n => D₀ + (n : ℝ) * δ
  let uOf : ℕ → Draw H R → Time := fun n d => pl.gridTime b (kOf n) d
  have hu_m : ∀ n, Measurable (uOf n) := fun n => pl.measurable_gridTime b (kOf n)
  have hu_cs : ∀ n d, uOf n (keepDraw (clockSplitParts H R) d) = uOf n d := fun n d =>
    pl.gridTime_keepDraw_clockSplit b (kOf n) d
  let E1 : ℕ → Set Ω := fun n =>
    {ω | (1 / 20) * DOf n < backlogM ((D ω).hostPaused j) (uOf n (D ω))}
  let E2 : ℕ → Set Ω := fun n =>
    {ω | (1 / 5) * DOf n < backlogM ((D ω).linkPaused j m.sender) (uOf n (D ω) + (1 / 20) * DOf n)}
  let E3 : ℕ → Set Ω := fun n => {ω | 0 < c_ms ∧ (1 / (5 * c_ms) - 1 / 20) * DOf n
      < backlogM ((D ω).mediumStorm j) (uOf n (D ω) + (1 / 20) * DOf n)}
  let E4 : ℕ → Set Ω := fun n => {ω | 0 < c_cs ∧ (1 / (5 * c_cs) - 1 / 20) * DOf n - rtt
      < backlogM (D ω).channelStorm (uOf n (D ω) + (1 / 20) * DOf n + rtt)}
  let E5 : ℕ → Set Ω := fun n => {ω | ∃ t ∈ Set.Icc (uOf n (D ω)) (uOf n (D ω) + (1 / 20) * DOf n),
      (1 / 20) * DOf n - rtt / 3 < redrawn ((D ω).txJitterCount j) ((D ω).txJitterLevel j) t}
  let E6 : ℕ → Set Ω := fun n => {ω | ∃ t ∈ Set.Icc (uOf n (D ω)) (uOf n (D ω) + (13 / 20) * DOf n),
      (1 / (20 * J_rev)) * DOf n - rtt / (3 * J_rev)
        < redrawn ((D ω).jitterCount j m.sender) ((D ω).jitterLevel j m.sender) t}
  let E7 : ℕ → Set Ω := fun n => {ω | (1 / 20) * DOf n - rtt / 3
      < (D ω).pktJitter j m.sender (fbNum pl la b (kOf n) (D ω))}
  let E8 : ℕ → Set Ω := fun n => {ω | ∃ t ∈ Set.Icc (uOf n (D ω)) (uOf n (D ω) + (4 / 5) * DOf n),
      (1 / 10) * DOf n < redrawn ((D ω).rxJitterCount m.sender) ((D ω).rxJitterLevel m.sender) t}
  let E9 : ℕ → Set Ω := fun n => {ω | (1 / 10) * DOf n
      < backlogM ((D ω).hostPaused m.sender) (uOf n (D ω) + (9 / 10) * DOf n)}
  have hcov : ∀ᵐ ω ∂P, ω ∈ {ω | ¬ NoAncientRev pl la b k_busy K_prev (D ω)} →
      ω ∈ (⋃ n, E1 n) ∪ (⋃ n, E2 n) ∪ (⋃ n, E3 n) ∪ (⋃ n, E4 n) ∪ (⋃ n, E5 n)
        ∪ (⋃ n, E6 n) ∪ (⋃ n, E7 n) ∪ (⋃ n, E8 n) ∪ (⋃ n, E9 n) := by
    filter_upwards [hD.ae_regular] with ω hreg hnot
    obtain ⟨n, hst⟩ := not_noAncientRev_five_stage pl htick la b k_busy K_prev hreg
      (hD.shaped ω) hD₀_pos hnot
    rcases hst with h | h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_iUnion.2 ⟨n, h⟩))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.2 ⟨n, h⟩))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩))))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩)))
    · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, h⟩))
    · exact Or.inr (Set.mem_iUnion.2 ⟨n, h⟩)
  have hEp_hp1 : EpisodeProcess sp.hp1.rate sp.hp1.law (fun ω => (D ω).hostPaused j) P := by
    rw [sp.hhp1_r, sp.hhp1_l]; exact episodeProcess_hostPaused hD j
  have hEp_lpR :
      EpisodeProcess sp.lpR.rate sp.lpR.law (fun ω => (D ω).linkPaused j m.sender) P := by
    rw [sp.hlpR_r, sp.hlpR_l]; exact episodeProcess_linkPaused hD j m.sender
  have hEp_ms1 : EpisodeProcess sp.ms1.rate sp.ms1.law (fun ω => (D ω).mediumStorm j) P := by
    rw [sp.hms1_r, sp.hms1_l]; exact episodeProcess_mediumStorm hD j
  have hEp_cs : EpisodeProcess sp.cs.rate sp.cs.law (fun ω => (D ω).channelStorm) P := by
    rw [sp.hcs_r, sp.hcs_l]; exact episodeProcess_channelStorm hD
  have hEp_hp0 : EpisodeProcess sp.hp0.rate sp.hp0.law (fun ω => (D ω).hostPaused m.sender) P := by
    rw [sp.hhp0_r, sp.hhp0_l]; exact episodeProcess_hostPaused hD m.sender
  have hB1 : P (⋃ n, E1 n) ≤ ENNReal.ofReal (epLongerGeomSum sp.hp1 (1 / 20) 0 D₀ δ) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum fun n => ?_).trans
      (tsum_epLonger_le sp.hhp1 (by norm_num) hδ))
    rw [sub_zero]
    exact measure_backlogM_gt_clockSplit_le hD sp.hhp1 (pt := .hostPaused j)
      (by simp [clockSplitParts]) ((measurable_pi_apply j).comp measurable_draw_hostPaused) hEp_hp1
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (hu_m n) (hu_cs n) (by dsimp only [DOf]; positivity)
  have hB2 : P (⋃ n, E2 n) ≤ ENNReal.ofReal (epLongerGeomSum sp.lpR (1 / 5) 0 D₀ δ) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum fun n => ?_).trans
      (tsum_epLonger_le sp.hlpR (by norm_num) hδ))
    rw [sub_zero]
    exact measure_backlogM_gt_clockSplit_le hD sp.hlpR (pt := .linkPaused j m.sender)
      (by simp [clockSplitParts])
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_linkPaused))
      hEp_lpR (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      ((hu_m n).add_const _) (fun d => by simp [hu_cs]) (by dsimp only [DOf]; positivity)
  have hB3 : P (⋃ n, E3 n) ≤ ENNReal.ofReal
      (if 0 < c_ms then epLongerGeomSum sp.ms1 (1 / (5 * c_ms) - 1 / 20) 0 D₀ δ else 0) := by
    by_cases hc : 0 < c_ms
    · rw [ite_eq_left hc]
      have hs_pos : 0 < 1 / (5 * c_ms) - 1 / 20 := by
        rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]; linarith
      refine (measure_iUnion_le _).trans ((tsum_le_tsum fun n => ?_).trans
        (tsum_epLonger_le sp.hms1 hs_pos hδ))
      refine (measure_mono (show E3 n ⊆ {ω | (1 / (5 * c_ms) - 1 / 20) * DOf n
          < backlogM ((D ω).mediumStorm j) (uOf n (D ω) + (1 / 20) * DOf n)}
        from fun ω hω => hω.2)).trans ?_
      rw [sub_zero]
      exact measure_backlogM_gt_clockSplit_le hD sp.hms1 (pt := .mediumStorm j)
        (by simp [clockSplitParts]) ((measurable_pi_apply j).comp measurable_draw_mediumStorm)
        hEp_ms1 (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
        ((hu_m n).add_const _) (fun d => by simp [hu_cs]) (by dsimp only [DOf]; positivity)
    · rw [ite_eq_right hc, ENNReal.ofReal_zero]
      have hemp : (⋃ n, E3 n) = ∅ := by ext ω; simp [E3, hc]
      rw [hemp, measure_empty]
  have hB4 : P (⋃ n, E4 n) ≤ ENNReal.ofReal
      (if 0 < c_cs then epLongerGeomSum sp.cs (1 / (5 * c_cs) - 1 / 20) rtt D₀ δ else 0) := by
    by_cases hc : 0 < c_cs
    · rw [ite_eq_left hc]
      have hs_pos : 0 < 1 / (5 * c_cs) - 1 / 20 := by
        rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]; linarith
      have h0_nn : 0 ≤ (1 / (5 * c_cs) - 1 / 20) * D₀ - rtt := sub_nonneg.2 (hrtt_cs hc)
      refine (measure_iUnion_le _).trans ((tsum_le_tsum fun n => ?_).trans
        (tsum_epLonger_le sp.hcs hs_pos hδ))
      refine (measure_mono (show E4 n ⊆ {ω | (1 / (5 * c_cs) - 1 / 20) * DOf n - rtt
          < backlogM (D ω).channelStorm (uOf n (D ω) + (1 / 20) * DOf n + rtt)}
        from fun ω hω => hω.2)).trans ?_
      exact measure_backlogM_gt_clockSplit_le hD sp.hcs (pt := .channelStorm)
        (by simp [clockSplitParts]) measurable_draw_channelStorm hEp_cs
        (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
        (((hu_m n).add_const _).add_const rtt) (fun d => by simp [hu_cs])
        (by
          have : 0 ≤ (1 / (5 * c_cs) - 1 / 20) * ((n : ℝ) * δ) := by positivity
          dsimp only [DOf]; linarith)
    · rw [ite_eq_right hc, ENNReal.ofReal_zero]
      have hemp : (⋃ n, E4 n) = ∅ := by ext ω; simp [E4, hc]
      rw [hemp, measure_empty]
  have hB5 : P (⋃ n, E5 n) ≤ ENNReal.ofReal (redrawnGeomSum (f.txJitterRate j) (1 / 20)
      sp.txR_exp.C sp.txR_exp.θ (1 / 20) (rtt / 3) D₀ δ) := by
    have _ := f.txJitterLaw_prob j
    exact measure_iUnion_redrawn_geom_le hD (ptC := .txJitterCount j) (ptL := .txJitterLevel j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.txJitterRate_nonneg j) sp.txR_exp
      ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
      ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
      (hD.txJitterLevel_law j) hu_m hu_cs (by norm_num) (by norm_num) hD₀_pos hδ
      (by have : (1 / 20) * D₀ - rtt / 3 = ((3 / 20) * D₀ - rtt) / 3 := by ring
          linarith)
  have hB6 : P (⋃ n, E6 n) ≤ ENNReal.ofReal (redrawnGeomSum (f.jitterRate j m.sender) (13 / 20)
      sp.ownR_exp.C sp.ownR_exp.θ (1 / (20 * J_rev)) (rtt / (3 * J_rev)) D₀ δ) := by
    have _ := f.jitterLaw_prob j m.sender
    refine measure_iUnion_redrawn_geom_le hD (ptC := .jitterCount j m.sender)
      (ptL := .jitterLevel j m.sender) (by simp [clockSplitParts]) (by simp [clockSplitParts])
      (by intro h; cases h) (f.jitterRate_pos j m.sender).le sp.ownR_exp
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount))
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
        (hD.jitterCount_law j m.sender))
      (hD.jitterLevel_law j m.sender) hu_m hu_cs (by norm_num) (by positivity) hD₀_pos hδ ?_
    have hmul : (1 / (20 * J_rev) * D₀ - rtt / (3 * J_rev)) * (3 * J_rev)
        = (3 / 20) * D₀ - rtt := by field_simp [hJ_pos.ne']
    nlinarith
  have hB7 : P (⋃ n, E7 n) ≤ ENNReal.ofReal (2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * rtt / 3)
      * Real.exp (-(sp.pktR_exp.θ / 20) * D₀) / (1 - Real.exp (-(sp.pktR_exp.θ / 20) * δ))) := by
    have hterm : ∀ n : ℕ, P (E7 n) ≤ ENNReal.ofReal
        ((2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * rtt / 3))
          * Real.exp (-(sp.pktR_exp.θ / 20) * (D₀ + (n : ℝ) * δ))) := fun n => by
      have hB : 0 ≤ (1 / 20) * DOf n - rtt / 3 := by
        have h1 : (1 / 20) * D₀ - rtt / 3 = ((3 / 20) * D₀ - rtt) / 3 := by ring
        have h2 : 0 ≤ (1 / 20) * ((n : ℝ) * δ) := by positivity
        dsimp only [DOf]; linarith
      refine (measure_pktJitter_fbNum_gt_le hD pl la b (kOf n) _).trans ?_
      refine (mul_le_mul' le_rfl (sp.pktR_exp.bound _ hB)).trans ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      have hexp : Real.exp (-sp.pktR_exp.θ * ((1 / 20) * DOf n - rtt / 3))
          = Real.exp (sp.pktR_exp.θ * rtt / 3) * Real.exp (-(sp.pktR_exp.θ / 20) * DOf n) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; dsimp only [DOf]; ring
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans ?_)
    have hsum := tsum_exp_decay_le
      (A := 2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * rtt / 3))
      (β := sp.pktR_exp.θ / 20) (D₀ := D₀) (δ := δ)
      (by have := sp.pktR_exp.hC; positivity) (div_pos sp.pktR_exp.hθ (by norm_num)) hδ
    exact hsum.trans (le_of_eq (congrArg ENNReal.ofReal (by ring)))
  have hB8 : P (⋃ n, E8 n) ≤ ENNReal.ofReal (redrawnGeomSum (f.rxJitterRate m.sender) (4 / 5)
      sp.rx0_exp.C sp.rx0_exp.θ (1 / 10) 0 D₀ δ) := by
    have _ := f.rxJitterLaw_prob m.sender
    have h1 := measure_iUnion_redrawn_geom_le hD (ptC := .rxJitterCount m.sender)
      (ptL := .rxJitterLevel m.sender) (by simp [clockSplitParts]) (by simp [clockSplitParts])
      (by intro h; cases h) (f.rxJitterRate_nonneg m.sender) sp.rx0_exp
      ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
      ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg m.sender)
        (hD.rxJitterCount_law m.sender))
      (hD.rxJitterLevel_law m.sender) hu_m hu_cs (w_lin := 4 / 5) (s_lin := 1 / 10) (shift := 0)
      (by norm_num) (by norm_num) hD₀_pos hδ (by linarith)
    simpa only [sub_zero, Function.comp_apply] using h1
  have hB9 : P (⋃ n, E9 n) ≤ ENNReal.ofReal (epLongerGeomSum sp.hp0 (1 / 10) 0 D₀ δ) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum fun n => ?_).trans
      (tsum_epLonger_le sp.hhp0 (by norm_num) hδ))
    rw [sub_zero]
    exact measure_backlogM_gt_clockSplit_le hD sp.hhp0 (pt := .hostPaused m.sender)
      (by simp [clockSplitParts]) ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)
      hEp_hp0 (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      ((hu_m n).add_const _) (fun d => by simp [hu_cs]) (by dsimp only [DOf]; positivity)
  have hu_le : P {ω | ¬ NoAncientRev pl la b k_busy K_prev (D ω)}
      ≤ P (⋃ n, E1 n) + P (⋃ n, E2 n) + P (⋃ n, E3 n) + P (⋃ n, E4 n) + P (⋃ n, E5 n)
        + P (⋃ n, E6 n) + P (⋃ n, E7 n) + P (⋃ n, E8 n) + P (⋃ n, E9 n) := by
    refine (measure_mono_ae hcov).trans ?_
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add
                ((measure_union_le _ _).trans (add_le_add
                  (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
          le_rfl)) le_rfl)) le_rfl)
  refine hu_le.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add hB1 hB2) hB3) hB4) hB5) hB6) hB7) hB8) hB9).trans ?_)
  unfold noAncientRevProb; dsimp only
  have h1_nn := epLongerGeomSum_nonneg sp.hhp1 (s_lin := 1 / 20) (shift := 0) (D₀ := D₀)
    (by norm_num) hδ
  have h2_nn := epLongerGeomSum_nonneg sp.hlpR (s_lin := 1 / 5) (shift := 0) (D₀ := D₀)
    (by norm_num) hδ
  have h3_nn : 0 ≤ (if 0 < c_ms then epLongerGeomSum sp.ms1 (1 / (5 * c_ms) - 1 / 20) 0 D₀ δ
      else 0) := by
    split_ifs with hc
    · exact epLongerGeomSum_nonneg sp.hms1 (by
        rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]; linarith) hδ
    · exact le_rfl
  have h4_nn : 0 ≤ (if 0 < c_cs then epLongerGeomSum sp.cs (1 / (5 * c_cs) - 1 / 20) rtt D₀ δ
      else 0) := by
    split_ifs with hc
    · exact epLongerGeomSum_nonneg sp.hcs (by
        rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]; linarith) hδ
    · exact le_rfl
  have h5_nn := redrawnGeomSum_nonneg (f.txJitterRate_nonneg j) (w_lin := 1 / 20) (by norm_num)
    sp.txR_exp.hC sp.txR_exp.hθ (s_lin := 1 / 20) (by norm_num) (shift := rtt / 3) hD₀_pos.le hδ
  have h6_nn := redrawnGeomSum_nonneg (f.jitterRate_pos j m.sender).le (w_lin := 13 / 20)
    (by norm_num) sp.ownR_exp.hC sp.ownR_exp.hθ (s_lin := 1 / (20 * J_rev)) (by positivity)
    (shift := rtt / (3 * J_rev)) hD₀_pos.le hδ
  have h7_nn : 0 ≤ 2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * rtt / 3)
      * Real.exp (-(sp.pktR_exp.θ / 20) * D₀)
      / (1 - Real.exp (-(sp.pktR_exp.θ / 20) * δ)) := by
    have hq : 0 < 1 - Real.exp (-(sp.pktR_exp.θ / 20) * δ) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by
        have : 0 < sp.pktR_exp.θ / 20 * δ := mul_pos (div_pos sp.pktR_exp.hθ (by norm_num)) hδ
        linarith))
    have := sp.pktR_exp.hC; positivity
  have h8_nn := redrawnGeomSum_nonneg (f.rxJitterRate_nonneg m.sender) (w_lin := 4 / 5)
    (by norm_num) sp.rx0_exp.hC sp.rx0_exp.hθ (s_lin := 1 / 10) (by norm_num) (shift := 0)
    hD₀_pos.le hδ
  have h9_nn := epLongerGeomSum_nonneg sp.hhp0 (s_lin := 1 / 10) (shift := 0) (D₀ := D₀)
    (by norm_num) hδ
  rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) h3_nn,
    ← ENNReal.ofReal_add (by linarith) h4_nn, ← ENNReal.ofReal_add (by linarith) h5_nn,
    ← ENNReal.ofReal_add (by linarith) h6_nn, ← ENNReal.ofReal_add (by linarith) h7_nn,
    ← ENNReal.ofReal_add (by linarith) h8_nn, ← ENNReal.ofReal_add (by linarith) h9_nn]

end NoAncientRevBound

/-! ## Section 4 — 9-Group `clockSplitParts` Conditioning & `subsetConvFin` Engine -/

section ClockSplitSubsetConv

variable {H : Type} {R : ℕ}

/-- The 9 pairwise-disjoint episode-part groups for link pair `(m.sender, j)`:
0: `outF`, 1: `lpF`, 2: `(ms0, slF)`, 3: `cs`, 4: `hp0`, 5: `hp1`, 6: `outR`, 7: `lpR`,
8: `(ms1, slR)`. -/
def wifiGroupParts (m : Told H R) (j : H) : Fin 9 → Set (Part H R)
  | ⟨0, _⟩ => {.outage m.sender j}
  | ⟨1, _⟩ => {.linkPaused m.sender j}
  | ⟨2, _⟩ => {.mediumStorm m.sender, .stormLoss m.sender j}
  | ⟨3, _⟩ => {.channelStorm}
  | ⟨4, _⟩ => {.hostPaused m.sender}
  | ⟨5, _⟩ => {.hostPaused j}
  | ⟨6, _⟩ => {.outage j m.sender}
  | ⟨7, _⟩ => {.linkPaused j m.sender}
  | ⟨8, _⟩ => {.mediumStorm j, .stormLoss j m.sender}

/-- The 9 episode path-pairs corresponding to `wifiGroupParts m j`. -/
def wifiGroupPaths (m : Told H R) (j : H) (d : Draw H R) : Fin 9 → (Time → ℝ) × (Time → ℝ)
  | ⟨0, _⟩ => (d.outage m.sender j, fun _ => 0)
  | ⟨1, _⟩ => (d.linkPaused m.sender j, fun _ => 0)
  | ⟨2, _⟩ => (d.mediumStorm m.sender, d.stormLoss m.sender j)
  | ⟨3, _⟩ => (d.channelStorm, fun _ => 0)
  | ⟨4, _⟩ => (d.hostPaused m.sender, fun _ => 0)
  | ⟨5, _⟩ => (d.hostPaused j, fun _ => 0)
  | ⟨6, _⟩ => (d.outage j m.sender, fun _ => 0)
  | ⟨7, _⟩ => (d.linkPaused j m.sender, fun _ => 0)
  | ⟨8, _⟩ => (d.mediumStorm j, d.stormLoss j m.sender)

theorem measurable_wifiGroupPaths_at (m : Told H R) (j : H) (r : Fin 9) :
    Measurable (fun d : Draw H R => wifiGroupPaths m j d r) := by
  fin_cases r
  · exact (((measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp
      measurable_draw_outage))).prodMk measurable_const
  · exact (((measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp
      measurable_draw_linkPaused))).prodMk measurable_const
  · exact ((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm).prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply m.sender).comp measurable_draw_stormLoss))
  · exact measurable_draw_channelStorm.prodMk measurable_const
  · exact ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused).prodMk measurable_const
  · exact ((measurable_pi_apply j).comp measurable_draw_hostPaused).prodMk measurable_const
  · exact (((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp
      measurable_draw_outage))).prodMk measurable_const
  · exact (((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp
      measurable_draw_linkPaused))).prodMk measurable_const
  · exact ((measurable_pi_apply j).comp measurable_draw_mediumStorm).prodMk
      ((measurable_pi_apply m.sender).comp ((measurable_pi_apply j).comp measurable_draw_stormLoss))

theorem measurable_wifiGroupPaths (m : Told H R) (j : H) :
    Measurable (wifiGroupPaths m j) :=
  measurable_pi_iff.mpr (measurable_wifiGroupPaths_at m j)

theorem wifiGroupPaths_maskDraw (m : Told H R) (j : H) (c : H × H → ℕ) (d : Draw H R) :
    wifiGroupPaths m j (maskDraw c d) = wifiGroupPaths m j d := by
  funext r; fin_cases r <;> rfl

theorem wifiGroupPaths_keepDraw_of_subset [DecidableEq H] (m : Told H R) (j : H) (r : Fin 9)
    {S : Set (Part H R)} (hsub : wifiGroupParts m j r ⊆ S) (d : Draw H R) :
    wifiGroupPaths m j (keepDraw S d) r = wifiGroupPaths m j d r := by
  classical
  fin_cases r
  · have h1 : Part.outage (R := R) m.sender j ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.linkPaused (R := R) m.sender j ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.mediumStorm (R := R) m.sender ∈ S := hsub (Set.mem_insert _ _)
    have h2 : Part.stormLoss (R := R) m.sender j ∈ S :=
      hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1, h2]
  · have h1 : Part.channelStorm (H := H) (R := R) ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.hostPaused (R := R) m.sender ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.hostPaused (R := R) j ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.outage (R := R) j m.sender ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.linkPaused (R := R) j m.sender ∈ S := hsub (Set.mem_singleton _)
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1]
  · have h1 : Part.mediumStorm (R := R) j ∈ S := hsub (Set.mem_insert _ _)
    have h2 : Part.stormLoss (R := R) j m.sender ∈ S :=
      hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simp [wifiGroupPaths, keepDraw, keepParts, Draw.ofParts, Draw.part, h1, h2]

private def wifiGroupIdx [DecidableEq H] (m : Told H R) (j : H) : Part H R → Option (Fin 9)
  | .outage a b => if a = m.sender ∧ b = j then some 0
      else if a = j ∧ b = m.sender then some 6 else none
  | .linkPaused a b => if a = m.sender ∧ b = j then some 1
      else if a = j ∧ b = m.sender then some 7 else none
  | .mediumStorm h => if h = m.sender then some 2 else if h = j then some 8 else none
  | .stormLoss a b => if a = m.sender ∧ b = j then some 2
      else if a = j ∧ b = m.sender then some 8 else none
  | .channelStorm => some 3
  | .hostPaused h => if h = m.sender then some 4 else if h = j then some 5 else none
  | _ => none

theorem wifiGroupParts_disjoint (m : Told H R) {j : H} (hj : j ≠ m.sender)
    {a b : Fin 9} (hne : a ≠ b) :
    Disjoint (wifiGroupParts m j a) (wifiGroupParts m j b) := by
  classical
  have hidx : ∀ r : Fin 9, ∀ pt ∈ wifiGroupParts m j r, wifiGroupIdx m j pt = some r := by
    intro r pt hpt
    fin_cases r <;> simp only [wifiGroupParts, Set.mem_singleton_iff, Set.mem_insert_iff] at hpt
    · subst hpt; simp [wifiGroupIdx]
    · subst hpt; simp [wifiGroupIdx]
    · rcases hpt with rfl | rfl <;> simp [wifiGroupIdx]
    · subst hpt; simp [wifiGroupIdx]
    · subst hpt; simp [wifiGroupIdx]
    · subst hpt; simp [wifiGroupIdx, hj]
    · subst hpt; simp [wifiGroupIdx, hj]
    · subst hpt; simp [wifiGroupIdx, hj]
    · rcases hpt with rfl | rfl <;> simp [wifiGroupIdx, hj]
  refine Set.disjoint_left.2 fun pt ha hb => hne ?_
  exact Option.some.inj ((hidx a pt ha).symm.trans (hidx b pt hb))

theorem disjoint_clockSplit_wifiGroupParts (m : Told H R) (j : H) :
    Disjoint (clockSplitParts H R) (⋃ r : Fin 9, wifiGroupParts m j r) := by
  refine Set.disjoint_left.2 fun pt hcs hgp => ?_
  obtain ⟨r, hr⟩ := Set.mem_iUnion.1 hgp
  fin_cases r <;> simp only [wifiGroupParts] at hr
  all_goals
    first
    | (rw [Set.mem_singleton_iff] at hr; subst hr; exact hcs)
    | (rcases hr with rfl | rfl <;> exact hcs)

theorem indepFun_clockSplit_wifiGroupPaths [Fintype H] [DecidableEq H] {m : Told H R}
    {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (j : H) :
    IndepFun (fun ω => keepDraw (clockSplitParts H R) (D ω))
      (fun ω => wifiGroupPaths m j (D ω)) P := by
  have hind := indepFun_keepDraw_of_disjoint hD (disjoint_clockSplit_wifiGroupParts m j)
  refine (hind.comp measurable_id (measurable_wifiGroupPaths m j)).congr (ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun ω => ?_)
  funext r
  exact wifiGroupPaths_keepDraw_of_subset m j r (Set.subset_iUnion (wifiGroupParts m j) r) (D ω)

theorem indepFun_wifiGroupPaths_prefix [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {j : H} (hj : j ≠ m.sender) (r : ℕ) (hr : r < 9) :
    IndepFun (fun ω => fun s : Fin r => wifiGroupPaths m j (D ω) ⟨s.1, lt_trans s.2 hr⟩)
      (fun ω => wifiGroupPaths m j (D ω) ⟨r, hr⟩) P := by
  set S : Set (Part H R) := ⋃ s : Fin r, wifiGroupParts m j ⟨s.1, lt_trans s.2 hr⟩
  set T : Set (Part H R) := wifiGroupParts m j ⟨r, hr⟩
  have hdis : Disjoint S T := by
    refine Set.disjoint_left.2 fun pt hS hT => ?_
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hS
    exact Set.disjoint_left.1
      (wifiGroupParts_disjoint m hj (a := ⟨s.1, lt_trans s.2 hr⟩) (b := ⟨r, hr⟩)
        (fun h => (Nat.ne_of_lt s.2) (congrArg Fin.val h))) hs hT
  have hpref_m : Measurable fun d : Draw H R =>
      fun s : Fin r => wifiGroupPaths m j d ⟨s.1, lt_trans s.2 hr⟩ :=
    measurable_pi_iff.mpr fun s => measurable_wifiGroupPaths_at m j ⟨s.1, lt_trans s.2 hr⟩
  refine ((indepFun_keepDraw_of_disjoint hD hdis).comp hpref_m
    (measurable_wifiGroupPaths_at m j ⟨r, hr⟩)).congr
    (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · funext s
    exact wifiGroupPaths_keepDraw_of_subset m j ⟨s.1, lt_trans s.2 hr⟩
      (Set.subset_iUnion (fun u : Fin r => wifiGroupParts m j ⟨u.1, lt_trans u.2 hr⟩) s) (D ω)
  · exact wifiGroupPaths_keepDraw_of_subset m j ⟨r, hr⟩ Set.Subset.rfl (D ω)

/-- **`Extra`-preserving soundness of `subsetConv`** (`subsetConv_extra_sound`):
for two independent `(Extra, family)` pairs `(ExtraA, A)` and `(ExtraB, B)`,
`P ((ExtraA ∩ ExtraB) ∩ ⋂ i ∈ S, (A i ∪ B i)) ≤ ofReal (subsetConv pA pB S)`. -/
theorem subsetConv_extra_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {ExtraA ExtraB : Set Ω} {A B : Fin k → Set Ω}
    {pA pB : Finset (Fin k) → ℝ}
    (hind : ∀ S₁ S₂ : Finset (Fin k),
      P ((ExtraA ∩ ⋂ i ∈ S₁, A i) ∩ (ExtraB ∩ ⋂ i ∈ S₂, B i))
        = P (ExtraA ∩ ⋂ i ∈ S₁, A i) * P (ExtraB ∩ ⋂ i ∈ S₂, B i))
    (hA_nn : ∀ T, 0 ≤ pA T) (hB_nn : ∀ T, 0 ≤ pB T)
    (hA : ∀ T, P (ExtraA ∩ ⋂ i ∈ T, A i) ≤ ENNReal.ofReal (pA T))
    (hB : ∀ T, P (ExtraB ∩ ⋂ i ∈ T, B i) ≤ ENNReal.ofReal (pB T))
    (S : Finset (Fin k)) :
    P ((ExtraA ∩ ExtraB) ∩ ⋂ i ∈ S, (A i ∪ B i)) ≤ ENNReal.ofReal (subsetConv pA pB S) := by
  unfold subsetConv
  rcases le_total 1 (∑ T ∈ S.powerset, pA T * pB (S \ T)) with hmin | hmin
  · rw [min_eq_left hmin, ENNReal.ofReal_one]; exact prob_le_one
  rw [min_eq_right hmin]
  have hcov : ((ExtraA ∩ ExtraB) ∩ ⋂ i ∈ S, (A i ∪ B i))
      ⊆ ⋃ T ∈ S.powerset, ((ExtraA ∩ ⋂ i ∈ T, A i) ∩ (ExtraB ∩ ⋂ i ∈ S \ T, B i)) := by
    classical
    intro ω ⟨⟨hEA, hEB⟩, hω⟩
    let T : Finset (Fin k) := S.filter fun i => ω ∈ A i
    refine Set.mem_iUnion₂.2 ⟨T, Finset.mem_powerset.2 (Finset.filter_subset _ _),
      ⟨hEA, Set.mem_iInter₂.2 fun i hi => (Finset.mem_filter.1 hi).2⟩,
      ⟨hEB, Set.mem_iInter₂.2 fun i hi => ?_⟩⟩
    obtain ⟨hiS, hinT⟩ := Finset.mem_sdiff.1 hi
    exact (Set.mem_iInter₂.1 hω i hiS).resolve_left fun hAi =>
      hinT (Finset.mem_filter.2 ⟨hiS, hAi⟩)
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => mul_nonneg (hA_nn T) (hB_nn (S \ T)))]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [hind T (S \ T), ENNReal.ofReal_mul (hA_nn T)]
  exact mul_le_mul' (hA T) (hB (S \ T))

/-- Multi-way fold of `subsetConv` across `n` independent groups `Fin n`. -/
def subsetConvFin {k : ℕ} : ∀ {n : ℕ}, (Fin n → Finset (Fin k) → ℝ) → Finset (Fin k) → ℝ
  | 0, _, S => if S = ∅ then 1 else 0
  | n + 1, p, S => subsetConv (subsetConvFin (fun r : Fin n => p r.castSucc)) (p (Fin.last n)) S

theorem subsetConvFin_nonneg {k : ℕ} : ∀ {n : ℕ} {p : Fin n → Finset (Fin k) → ℝ},
    (∀ r T, 0 ≤ p r T) → ∀ S, 0 ≤ subsetConvFin p S
  | 0, _, _, S => by unfold subsetConvFin; split_ifs <;> norm_num
  | n + 1, p, hp, S =>
    subsetConv_nonneg (subsetConvFin_nonneg fun r T => hp r.castSucc T) (hp (Fin.last n)) S

theorem subsetConvFin_le_one {k : ℕ} : ∀ {n : ℕ} (p : Fin n → Finset (Fin k) → ℝ)
    (S : Finset (Fin k)), subsetConvFin p S ≤ 1
  | 0, _, S => by unfold subsetConvFin; split_ifs <;> norm_num
  | n + 1, p, S => subsetConv_le_one _ _ S

/-- Soundness of `subsetConvFin` across `n` sequentially independent random coordinates
`X : Fin n → Ω → α`. -/
theorem subsetConvFin_sound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} :
    ∀ {n : ℕ} {X : Fin n → Ω → α}
      (_hXm : ∀ r, AEMeasurable (X r) P)
      (_hind : ∀ (r : ℕ) (hr : r < n),
        IndepFun (fun ω => fun s : Fin r => X ⟨s.1, lt_trans s.2 hr⟩ ω) (X ⟨r, hr⟩) P)
      {Extra : Fin n → Set α} (_hExm : ∀ r, MeasurableSet (Extra r))
      {Ev : Fin n → Fin k → Set α} (_hEvm : ∀ r i, MeasurableSet (Ev r i))
      {p : Fin n → Finset (Fin k) → ℝ} (_hp_nn : ∀ r T, 0 ≤ p r T)
      (_hp : ∀ r T, P {ω | X r ω ∈ Extra r ∧ ∀ i ∈ T, X r ω ∈ Ev r i} ≤ ENNReal.ofReal (p r T))
      (S : Finset (Fin k)),
      P {ω | (∀ r : Fin n, X r ω ∈ Extra r) ∧ ∀ i ∈ S, ∃ r : Fin n, X r ω ∈ Ev r i}
        ≤ ENNReal.ofReal (subsetConvFin p S)
  | 0, X, _, _, Extra, _, Ev, _, _, _, _, S => by
    unfold subsetConvFin
    by_cases hS : S = ∅
    · subst hS; rw [ite_eq_left rfl, ENNReal.ofReal_one]; exact prob_le_one
    · rw [ite_eq_right hS, ENNReal.ofReal_zero]
      obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.1 hS
      have hemp : {ω : Ω | (∀ r : Fin 0, X r ω ∈ Extra r)
            ∧ ∀ i ∈ S, ∃ r : Fin 0, X r ω ∈ Ev r i} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; obtain ⟨r, -⟩ := h.2 i₀ hi₀; exact r.elim0
      rw [hemp, measure_empty]
  | n + 1, X, hXm, hind, Extra, hExm, Ev, hEvm, p, hp_nn, hp, S => by
    let Xpre : Fin n → Ω → α := fun r => X r.castSucc
    let Xlast : Ω → α := X (Fin.last n)
    have hpref_ind : ∀ (r : ℕ) (hr : r < n),
        IndepFun (fun ω => fun s : Fin r => Xpre ⟨s.1, lt_trans s.2 hr⟩ ω) (Xpre ⟨r, hr⟩) P :=
      fun r hr => hind r (Nat.lt_succ_of_lt hr)
    have hIH := subsetConvFin_sound (X := Xpre) (fun r => hXm r.castSucc) hpref_ind
      (Extra := fun r => Extra r.castSucc) (fun r => hExm r.castSucc)
      (Ev := fun r => Ev r.castSucc) (fun r i => hEvm r.castSucc i)
      (p := fun r => p r.castSucc) (fun r T => hp_nn r.castSucc T)
      (fun r T => hp r.castSucc T)
    let ExtraA : Set Ω := {ω | ∀ r : Fin n, Xpre r ω ∈ Extra r.castSucc}
    let A : Fin k → Set Ω := fun i => {ω | ∃ r : Fin n, Xpre r ω ∈ Ev r.castSucc i}
    let ExtraB : Set Ω := {ω | Xlast ω ∈ Extra (Fin.last n)}
    let B : Fin k → Set Ω := fun i => {ω | Xlast ω ∈ Ev (Fin.last n) i}
    have hlast_ind : IndepFun (fun ω => fun s : Fin n => Xpre s ω) Xlast P :=
      hind n (Nat.lt_succ_self n)
    have hind_AB : ∀ S₁ S₂ : Finset (Fin k),
        P ((ExtraA ∩ ⋂ i ∈ S₁, A i) ∩ (ExtraB ∩ ⋂ i ∈ S₂, B i))
          = P (ExtraA ∩ ⋂ i ∈ S₁, A i) * P (ExtraB ∩ ⋂ i ∈ S₂, B i) := fun S₁ S₂ => by
      let U₁ : Set (Fin n → α) :=
        (⋂ r : Fin n, (fun g : Fin n → α => g r) ⁻¹' Extra r.castSucc)
          ∩ (⋂ i ∈ S₁, ⋃ r : Fin n, (fun g : Fin n → α => g r) ⁻¹' Ev r.castSucc i)
      let U₂ : Set α := Extra (Fin.last n) ∩ ⋂ i ∈ S₂, Ev (Fin.last n) i
      have hU₁ : MeasurableSet U₁ :=
        (MeasurableSet.iInter fun r : Fin n => (measurable_pi_apply r) (hExm r.castSucc)).inter
          (Finset.measurableSet_biInter S₁ fun i _ => MeasurableSet.iUnion fun r : Fin n =>
            (measurable_pi_apply r) (hEvm r.castSucc i))
      have hU₂ : MeasurableSet U₂ :=
        (hExm (Fin.last n)).inter (Finset.measurableSet_biInter S₂ fun i _ => hEvm (Fin.last n) i)
      have h1 : ExtraA ∩ ⋂ i ∈ S₁, A i = (fun ω => fun s : Fin n => Xpre s ω) ⁻¹' U₁ := by
        ext ω; simp [ExtraA, A, U₁]
      have h2 : ExtraB ∩ ⋂ i ∈ S₂, B i = Xlast ⁻¹' U₂ := by
        ext ω; simp [ExtraB, B, U₂]
      rw [h1, h2]
      exact hlast_ind.measure_inter_preimage_eq_mul U₁ U₂ hU₁ hU₂
    have hcov : {ω | (∀ r : Fin (n + 1), X r ω ∈ Extra r)
          ∧ ∀ i ∈ S, ∃ r : Fin (n + 1), X r ω ∈ Ev r i}
        ⊆ (ExtraA ∩ ExtraB) ∩ ⋂ i ∈ S, (A i ∪ B i) := by
      intro ω ⟨hEx, hEv⟩
      refine ⟨⟨fun r => hEx r.castSucc, hEx (Fin.last n)⟩, Set.mem_iInter₂.2 fun i hi => ?_⟩
      obtain ⟨r, hr⟩ := hEv i hi
      refine Fin.lastCases ?_ ?_ r hr
      · intro h; exact Or.inr h
      · intro r' h; exact Or.inl ⟨r', h⟩
    refine (measure_mono hcov).trans ?_
    refine subsetConv_extra_sound hind_AB
      (subsetConvFin_nonneg fun r T => hp_nn r.castSucc T) (hp_nn (Fin.last n))
      (fun T => ?_) (fun T => ?_) S
    · have heq : ExtraA ∩ ⋂ i ∈ T, A i
          = {ω | (∀ r : Fin n, Xpre r ω ∈ Extra r.castSucc)
              ∧ ∀ i ∈ T, ∃ r : Fin n, Xpre r ω ∈ Ev r.castSucc i} := by
        ext ω; simp [ExtraA, A]
      rw [heq]; exact hIH T
    · have heq : ExtraB ∩ ⋂ i ∈ T, B i
          = {ω | X (Fin.last n) ω ∈ Extra (Fin.last n)
              ∧ ∀ i ∈ T, X (Fin.last n) ω ∈ Ev (Fin.last n) i} := by
        ext ω; simp [ExtraB, B, Xlast]
      rw [heq]; exact hp (Fin.last n) T

/-- **9-Group `clockSplitParts`-conditioned `subsetConvFin` engine
(`measure_clockSplit_subsetConv_le`):** conditions on `d_cs = keepDraw (clockSplitParts H R) (D ω)`
via `measure_mem_le_of_indepFun` and folds `subsetConvFin_sound` across the 9 independent episode
groups `wifiGroupPaths m j`. -/
theorem measure_clockSplit_subsetConv_le [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {j : H} (hj : j ≠ m.sender) {k : ℕ}
    {GoodCS : Set (Draw H R)} (hGood_m : MeasurableSet GoodCS)
    {Extra : Fin 9 → Draw H R → Set ((Time → ℝ) × (Time → ℝ))}
    (hEx_m : ∀ r, MeasurableSet {q : Draw H R × ((Time → ℝ) × (Time → ℝ)) | q.2 ∈ Extra r q.1})
    {Ev : Fin 9 → Fin k → Draw H R → Set ((Time → ℝ) × (Time → ℝ))}
    (hEv_m : ∀ r i, MeasurableSet {q : Draw H R × ((Time → ℝ) × (Time → ℝ)) | q.2 ∈ Ev r i q.1})
    {p : Fin 9 → Finset (Fin k) → ℝ} (hp_nn : ∀ r T, 0 ≤ p r T)
    (hp : ∀ d_cs ∈ GoodCS, ∀ r T,
      P {ω | wifiGroupPaths m j (D ω) r ∈ Extra r d_cs
          ∧ ∀ i ∈ T, wifiGroupPaths m j (D ω) r ∈ Ev r i d_cs}
        ≤ ENNReal.ofReal (p r T))
    (S : Finset (Fin k)) :
    P {ω | keepDraw (clockSplitParts H R) (D ω) ∈ GoodCS
        ∧ (∀ r : Fin 9, wifiGroupPaths m j (D ω) r
            ∈ Extra r (keepDraw (clockSplitParts H R) (D ω)))
        ∧ ∀ i ∈ S, ∃ r : Fin 9, wifiGroupPaths m j (D ω) r
            ∈ Ev r i (keepDraw (clockSplitParts H R) (D ω))}
      ≤ ENNReal.ofReal (subsetConvFin p S) := by
  have _ := hD.prob
  let E_joint : Set (Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ))) :=
    {q | q.1 ∈ GoodCS ∧ (∀ r : Fin 9, q.2 r ∈ Extra r q.1)
      ∧ ∀ i ∈ S, ∃ r : Fin 9, q.2 r ∈ Ev r i q.1}
  have hEj_m : MeasurableSet E_joint := by
    have h1 : MeasurableSet {q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) | q.1 ∈ GoodCS} :=
      hGood_m.preimage measurable_fst
    have h2 : MeasurableSet {q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) |
        ∀ r : Fin 9, q.2 r ∈ Extra r q.1} := by
      have : {q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) |
            ∀ r : Fin 9, q.2 r ∈ Extra r q.1}
          = ⋂ r : Fin 9, (fun q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) =>
              (q.1, q.2 r)) ⁻¹' {u | u.2 ∈ Extra r u.1} := by ext q; simp
      rw [this]
      exact MeasurableSet.iInter fun r =>
        (hEx_m r).preimage (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
    have h3 : MeasurableSet {q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) |
        ∀ i ∈ S, ∃ r : Fin 9, q.2 r ∈ Ev r i q.1} := by
      have : {q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) |
            ∀ i ∈ S, ∃ r : Fin 9, q.2 r ∈ Ev r i q.1}
          = ⋂ i ∈ S, ⋃ r : Fin 9,
              (fun q : Draw H R × (Fin 9 → (Time → ℝ) × (Time → ℝ)) => (q.1, q.2 r)) ⁻¹'
                {u | u.2 ∈ Ev r i u.1} := by ext q; simp
      rw [this]
      exact Finset.measurableSet_biInter S fun i _ => MeasurableSet.iUnion fun r =>
        (hEv_m r i).preimage (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))
    exact h1.inter (h2.inter h3)
  refine measure_mem_le_of_indepFun
    ((measurable_keepDraw (clockSplitParts H R)).comp_aemeasurable hD.aemeasurable)
    ((measurable_wifiGroupPaths m j).comp_aemeasurable hD.aemeasurable)
    (indepFun_clockSplit_wifiGroupPaths hD j) hEj_m fun d_cs => ?_
  dsimp only [Function.comp_apply]
  by_cases hG : d_cs ∈ GoodCS
  · have hslice : {ω | (d_cs, wifiGroupPaths m j (D ω)) ∈ E_joint}
        = {ω | (∀ r : Fin 9, wifiGroupPaths m j (D ω) r ∈ Extra r d_cs)
            ∧ ∀ i ∈ S, ∃ r : Fin 9, wifiGroupPaths m j (D ω) r ∈ Ev r i d_cs} := by
      ext ω; simp [E_joint, hG]
    rw [hslice]
    have hEx_slice : ∀ r, MeasurableSet (Extra r d_cs) := fun r =>
      (hEx_m r).preimage (measurable_const.prodMk measurable_id)
    have hEv_slice : ∀ r i, MeasurableSet (Ev r i d_cs) := fun r i =>
      (hEv_m r i).preimage (measurable_const.prodMk measurable_id)
    exact subsetConvFin_sound
      (X := fun r ω => wifiGroupPaths m j (D ω) r)
      (fun r => (measurable_wifiGroupPaths_at m j r).comp_aemeasurable hD.aemeasurable)
      (fun r hr => indepFun_wifiGroupPaths_prefix hD hj r hr)
      hEx_slice hEv_slice hp_nn (hp d_cs hG) S
  · have hemp : {ω | (d_cs, wifiGroupPaths m j (D ω)) ∈ E_joint} = ∅ := by
      ext ω; simp [E_joint, hG]
    rw [hemp, measure_empty]; exact bot_le

end ClockSplitSubsetConv

end Unisono.Solutions.Adaptive
