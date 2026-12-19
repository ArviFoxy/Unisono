/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece0

/-!
# Piece-0 Deterministic `j* - k*` Dichotomy & Slot-Window Algebra

Builds the deterministic half of Piece 0 for the unconditional Wi-Fi / hybrid / clustered-Wi-Fi
block-delivery theorem (closed probabilistically in `RunArqDrainRunPiece0Prob`):

* **Section 1 — `P0Slot`, 9-Group Windows, Unified `ChosenMessage` Family & `p0ExtraEvent`:**
  - `P0Slot`, `P0MsgIdx`, `p0ChosenMsg`, `p0ChosenMsg_disjoint`: unified `ChosenMessage` family
    covering `b0`, every trigger `rTrig i`, every feedback tick `ks i`, and every ARQ retx
    subwindow `(i, sub)`.
  - `p0WinA`, `p0WinB`, `p0WinW`, `p0Allowed`, `p0EpFail`: exact constant-width windows and
    `MaskInvariant` 9-group episode-failure predicate.
  - `p0HRev`, `p0ExtraEvent`: optional reverse-backlog `Extra` event for `BranchB1`.
* **Section 2 — Deterministic `j* - k*` Dichotomy (`piece0_jstar_kstar_decomp`):**
  - Covers `{¬ blockHeldAt b (tCap b + L) ∧ (QAlive z_0).card < p.arqBatchCap ∧ GoodPiece0Jit
    ∧ backlogM hp0 (cap(b) + τ_can) ≤ H_hp0_b}` by `B0Del`, `BranchA`, `BranchB0 j*`, and
    `BranchB1 j* k*` (with optional reverse branch `br : Fin 3`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `P0Slot`, 9-Group Windows, Unified `ChosenMessage`s & `p0ExtraEvent` -/

section Piece0SlotsAndMessages

variable {H : Type} {R : ℕ}

/-- Active checkpoint slot in a Piece-0 branch: fresh `b0`, trigger `rTrig i`, or ARQ `u_{ks i}`. -/
inductive P0Slot (K : ℕ) where
  | b0
  | trig (i : Fin K)
  | arq (i : Fin K)
deriving DecidableEq

/-- Strict ordering of Piece-0 slots along the timeline. -/
def P0Slot.lt {K : ℕ} : P0Slot K → P0Slot K → Prop
  | .b0, .trig _ => True
  | .b0, .arq _ => True
  | .trig i₁, .trig i₂ => i₁ < i₂
  | .trig i₁, .arq i₂ => i₁ < i₂
  | .arq i₁, .arq i₂ => i₁ < i₂
  | _, _ => False

theorem P0Slot.ne_of_lt {K : ℕ} {s₁ s₂ : P0Slot K} (h : P0Slot.lt s₁ s₂) : s₁ ≠ s₂ := by
  cases s₁ <;> cases s₂ <;> simp [P0Slot.lt] at h ⊢ <;> exact _root_.ne_of_lt h

/-- Unified `ChosenMessage` index across `b0`, triggers, feedback ticks, and ARQ retx windows. -/
inductive P0MsgIdx (K N_retx : ℕ) where
  | b0
  | trig (i : Fin K)
  | fb (i : Fin K)
  | retx (i : Fin K) (sub : Fin N_retx)
deriving DecidableEq

/-- The `Finset` of `P0MsgIdx` messages whose drop / large `pktJitter` can fail slot `s`. -/
def p0SlotMsgs {K N_retx : ℕ} : P0Slot K → Finset (P0MsgIdx K N_retx)
  | .b0 => {.b0}
  | .trig i => {.trig i}
  | .arq i => insert (.fb i) (Finset.univ.image (P0MsgIdx.retx i))

theorem p0SlotMsgs_disjoint {K N_retx : ℕ} {s₁ s₂ : P0Slot K} (hne : s₁ ≠ s₂) :
    Disjoint (p0SlotMsgs (N_retx := N_retx) s₁) (p0SlotMsgs (N_retx := N_retx) s₂) := by
  refine Finset.disjoint_left.2 fun a ha hb => hne ?_
  cases s₁ <;> cases s₂ <;> simp only [p0SlotMsgs, Finset.mem_singleton, Finset.mem_insert,
    Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  · rfl
  · rw [ha] at hb; cases hb
  · rw [ha] at hb; rcases hb with h | ⟨_, h⟩ <;> cases h
  · rw [ha] at hb; cases hb
  · rw [ha] at hb; cases hb; rfl
  · rw [ha] at hb; rcases hb with h | ⟨_, h⟩ <;> cases h
  · rw [hb] at ha; rcases ha with h | ⟨_, h⟩ <;> cases h
  · rw [hb] at ha; rcases ha with h | ⟨_, h⟩ <;> cases h
  · rcases ha with rfl | ⟨_, rfl⟩ <;> rcases hb with h | ⟨_, h⟩ <;> cases h <;> rfl

/-- Shared Piece-0 chosen-message bad set `{z : ℝ × Bool | z.2 = true ∨ D_pkt_cp < z.1}`. -/
def p0BadDraw (D_pkt_cp : ℝ) : Set (ℝ × Bool) :=
  {z | z.2 = true ∨ D_pkt_cp < z.1}

theorem measurableSet_p0BadDraw (D_pkt_cp : ℝ) : MeasurableSet (p0BadDraw D_pkt_cp) :=
  (measurable_snd (measurableSet_singleton true)).union (measurableSet_Ioi.preimage measurable_fst)

/-- Unified `ChosenMessage` family for all `idx : P0MsgIdx ps.K ps.N_retx`. -/
def p0ChosenMsg [Countable H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (la : ℕ+) (b : ℕ) :
    P0MsgIdx ps.K ps.N_retx →
      ChosenMessage (sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
  | .b0 => handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b) measurable_const
      (fun _ _ => rfl)
  | .trig i => handoverOfMessage (m := m) (f := f) p la j (sOf := rTrig pl b ps.kt i.1)
      (measurable_rTrig pl b ps.kt i.1) (rTrig_maskDraw pl b ps.kt i.1)
  | .fb i => (gridFbRule (m := m) p j (fun d => pl.z0 b d + ps.ks i)).message
      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
      (gridFbRule_decided (m := m) p j ((pl.measurable_z0 b).add_const (ps.ks i))
        (fun c d => by simp [pl.z0_maskDraw]))
  | .retx i sub => (cpRetxRuleN pl b ps.N_retx ps.ks i sub).message
      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
      (cpRetxRuleN_decided pl b ps.N_retx ps.ks i sub)

theorem ps_ks_strictMono {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (htick : 0 < p.tick) (hcd : 0 < p.retxCooldown) :
    StrictMono ps.ks := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < ps.K), ps.ks ⟨i, by omega⟩ < ps.ks ⟨i + 1, hi⟩ := by
    intro i hi
    have hsep := ps.hks_sep i hi
    have hpos_l : 0 < (ps.N_retx : ℝ) * p.retxCooldown :=
      mul_pos (by exact_mod_cast (show 0 < ps.N_retx by have := ps.hN_retx; omega)) hcd
    have hpos_r : 0 < Real.exp (-2 * m.clockTolerance) * p.tick :=
      mul_pos (Real.exp_pos _) htick
    have hdiff_pos : 0 < ((ps.ks ⟨i + 1, hi⟩ - ps.ks ⟨i, by omega⟩ : ℤ) : ℝ) := by
      by_contra hle; push Not at hle
      have : ((ps.ks ⟨i + 1, hi⟩ - ps.ks ⟨i, by omega⟩ : ℤ) : ℝ)
          * (Real.exp (-2 * m.clockTolerance) * p.tick) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hpos_r.le
      linarith
    have hdiff_z : (0 : ℤ) < ps.ks ⟨i + 1, hi⟩ - ps.ks ⟨i, by omega⟩ := by exact_mod_cast hdiff_pos
    omega
  intro a b hab
  have hlt : a.1 < b.1 := hab
  have hind : ∀ n (hn : n < ps.K), a.1 < n → ps.ks a < ps.ks ⟨n, hn⟩ := by
    intro n; induction n with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk hlt'
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt') with heq | hlt''
      · have ha_eq : a = ⟨k, by omega⟩ := Fin.ext heq
        rw [ha_eq]; exact hstep k hk
      · exact (ih (by omega) hlt'').trans (hstep k hk)
  exact hind b.1 b.2 hlt

theorem p0ChosenMsg_disjoint [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) (la : ℕ+) (b : ℕ)
    {a₁ a₂ : P0MsgIdx ps.K ps.N_retx} (hne : a₁ ≠ a₂) (t : ℕ ×ₗ ℕ) :
    Disjoint ((p0ChosenMsg ps la b a₁).isAt t) ((p0ChosenMsg ps la b a₂).isAt t) := by
  have hks := ps_ks_strictMono ps su.htick su.hcd_pos
  have hfb_dis : ∀ (i₁ i₂ : Fin ps.K), i₁ ≠ i₂ →
      Disjoint ((p0ChosenMsg ps la b (.fb i₁)).isAt t) ((p0ChosenMsg ps la b (.fb i₂)).isAt t) := by
    intro i₁ i₂ hne_i
    unfold p0ChosenMsg; dsimp only
    refine SendRule.disjoint_message
      (x := gridFbRule (m := m) p j (fun d => pl.z0 b d + ps.ks i₁))
      (y := gridFbRule (m := m) p j (fun d => pl.z0 b d + ps.ks i₂))
      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
      _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))) t
    rcases lt_or_gt_of_ne (fun h => hne_i (Fin.ext h)) with hlt | hlt
    · refine Or.inl fun d => ?_
      have hkz : ps.ks i₁ + 1 ≤ ps.ks i₂ := hks (Fin.mk_lt_mk.2 hlt)
      have hkr : ((pl.z0 b d + ps.ks i₁ : ℤ) : ℝ) + 1 ≤ ((pl.z0 b d + ps.ks i₂ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : pl.z0 b d + ps.ks i₁ + 1 ≤ pl.z0 b d + ps.ks i₂)
      change ((pl.z0 b d + ps.ks i₁ : ℤ) : ℝ) * p.tick + p.tick / 2
        ≤ ((pl.z0 b d + ps.ks i₂ : ℤ) : ℝ) * p.tick - p.tick / 2
      nlinarith [su.htick]
    · refine Or.inr fun d => ?_
      have hkz : ps.ks i₂ + 1 ≤ ps.ks i₁ := hks (Fin.mk_lt_mk.2 hlt)
      have hkr : ((pl.z0 b d + ps.ks i₂ : ℤ) : ℝ) + 1 ≤ ((pl.z0 b d + ps.ks i₁ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : pl.z0 b d + ps.ks i₂ + 1 ≤ pl.z0 b d + ps.ks i₁)
      change ((pl.z0 b d + ps.ks i₂ : ℤ) : ℝ) * p.tick + p.tick / 2
        ≤ ((pl.z0 b d + ps.ks i₁ : ℤ) : ℝ) * p.tick - p.tick / 2
      nlinarith [su.htick]
  have hfb_dec : ∀ i : Fin ps.K,
      (gridFbRule (m := m) p j (fun d => pl.z0 b d + ps.ks i)).Decided := fun i =>
    gridFbRule_decided (m := m) p j ((pl.measurable_z0 b).add_const (ps.ks i))
      (fun c d => by simp [pl.z0_maskDraw])
  cases a₁ with
  | b0 => cases a₂ with
    | b0 => exact absurd rfl hne
    | trig i =>
      exact handoverOfMessage_disjoint_of_ne p la j measurable_const (fun _ _ => rfl)
        (measurable_rTrig pl b ps.kt i.1) (rTrig_maskDraw pl b ps.kt i.1)
        (fun d => (rTrig_gt_b pl b ps.kt i.1 d).ne) t
    | fb i =>
      exact handoverOfMessage_disjoint_fb p la su.hj measurable_const (fun _ _ => rfl)
        (hfb_dec i) t
    | retx i sub =>
      exact handoverOfMessage_disjoint_retx p la j measurable_const (fun _ _ => rfl)
        (cpRetxRuleN_decided pl b ps.N_retx ps.ks i sub) t
  | trig i₁ => cases a₂ with
    | b0 =>
      exact (handoverOfMessage_disjoint_of_ne p la j measurable_const (fun _ _ => rfl)
        (measurable_rTrig pl b ps.kt i₁.1) (rTrig_maskDraw pl b ps.kt i₁.1)
        (fun d => (rTrig_gt_b pl b ps.kt i₁.1 d).ne) t).symm
    | trig i₂ =>
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      exact handoverOfMessage_disjoint_of_ne p la j (measurable_rTrig pl b ps.kt i₁.1)
        (rTrig_maskDraw pl b ps.kt i₁.1) (measurable_rTrig pl b ps.kt i₂.1)
        (rTrig_maskDraw pl b ps.kt i₂.1) (fun d => by
          rcases lt_or_gt_of_ne (fun h => hi (Fin.ext h)) with hlt | hlt
          · exact (rTrig_strictMono pl b ps.kt hlt d).ne
          · exact (rTrig_strictMono pl b ps.kt hlt d).ne') t
    | fb i₂ =>
      exact handoverOfMessage_disjoint_fb p la su.hj (measurable_rTrig pl b ps.kt i₁.1)
        (rTrig_maskDraw pl b ps.kt i₁.1) (hfb_dec i₂) t
    | retx i₂ sub₂ =>
      exact handoverOfMessage_disjoint_retx p la j (measurable_rTrig pl b ps.kt i₁.1)
        (rTrig_maskDraw pl b ps.kt i₁.1) (cpRetxRuleN_decided pl b ps.N_retx ps.ks i₂ sub₂) t
  | fb i₁ => cases a₂ with
    | b0 =>
      exact (handoverOfMessage_disjoint_fb p la su.hj measurable_const (fun _ _ => rfl)
        (hfb_dec i₁) t).symm
    | trig i₂ =>
      exact (handoverOfMessage_disjoint_fb p la su.hj (measurable_rTrig pl b ps.kt i₂.1)
        (rTrig_maskDraw pl b ps.kt i₂.1) (hfb_dec i₁) t).symm
    | fb i₂ => exact hfb_dis i₁ i₂ (fun h => hne (by subst h; rfl))
    | retx i₂ sub₂ =>
      exact SendRule.disjoint_message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
        (hfb_dec i₁) (cpRetxRuleN_decided pl b ps.N_retx ps.ks i₂ sub₂) (Or.inl su.hj) t
  | retx i₁ sub₁ => cases a₂ with
    | b0 => exact (handoverOfMessage_disjoint_retx p la j measurable_const (fun _ _ => rfl)
        (cpRetxRuleN_decided pl b ps.N_retx ps.ks i₁ sub₁) t).symm
    | trig i₂ =>
      exact (handoverOfMessage_disjoint_retx p la j (measurable_rTrig pl b ps.kt i₂.1)
        (rTrig_maskDraw pl b ps.kt i₂.1) (cpRetxRuleN_decided pl b ps.N_retx ps.ks i₁ sub₁) t).symm
    | fb i₂ =>
      exact (SendRule.disjoint_message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
        (hfb_dec i₂) (cpRetxRuleN_decided pl b ps.N_retx ps.ks i₁ sub₁) (Or.inl su.hj) t).symm
    | retx i₂ sub₂ =>
      exact cpRetxRuleN_disjoint_message pl su.hcd_pos.le la b ps.N_retx ps.ks
        (fun h => hne (by cases h; rfl)) t

/-- Whether episode group `r : Fin 9` can fire in Piece-0 slot `s`. -/
def p0Allowed {K : ℕ} (r : Fin 9) (s : P0Slot K) : Bool :=
  match r.1, s with
  | 5, .b0 => false
  | 6, .b0 => false
  | 6, .trig _ => false
  | 7, .b0 => false
  | 7, .trig _ => false
  | 8, .b0 => false
  | 8, .trig _ => false
  | _, _ => true

/-- Exact constant-width lower endpoint `a(r, s, d)` for Piece-0 episode group `r` and slot `s`. -/
def p0WinA {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) : Time :=
  let c_s0 := (1 / 2 : ℝ) * f.roundTrip m.sender m.sender
  let shift := if r.1 = 3 then c_s0 else 0
  if r.1 ≤ 4 then
    match s with
    | .b0 => d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + shift
    | .trig i =>
        d.captureAtM f ((rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1) + shift
    | .arq i => pl.gridTime b (ps.ks i) d - W_cd m p + shift
  else if r.1 = 5 then
    match s with
    | .b0 => 0
    | .trig i => pl.gridTime b (ps.kt i) d - pl.Δ
    | .arq i => pl.gridTime b (ps.ks i) d
  else
    match s with
    | .arq i => pl.gridTime b (ps.ks i) d
    | _ => 0

/-- Exact constant width `w(r, s)` for Piece-0 episode group `r` and slot `s`. -/
def p0WinW {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (r : Fin 9) (s : P0Slot ps.K) : ℝ :=
  if r.1 ≤ 4 then
    match s with
    | .b0 => pl.τ_can
    | .trig _ => pl.τ_can
    | .arq _ => W_cd m p + ps.D_rev_p0
  else if r.1 = 5 then
    match s with
    | .trig _ => pl.Δ
    | _ => 0
  else 0

/-- Upper endpoint `b(r, s, d) = a(r, s, d) + w(r, s)` (exact constant width!). -/
def p0WinB {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) : Time :=
  p0WinA ps b r s d + p0WinW ps r s

theorem p0WinW_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (htick : 0 < p.tick) (hcd : 0 ≤ p.retxCooldown)
    (r : Fin 9) (s : P0Slot ps.K) : 0 ≤ p0WinW ps r s := by
  unfold p0WinW W_cd
  split_ifs
  · cases s <;> [exact pl.hτ_can; exact pl.hτ_can;
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) ps.hD_rev_p0]
  · cases s <;> [exact le_rfl; exact pl.hΔ_pos.le; exact le_rfl]
  · exact le_rfl

theorem p0WinA_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) :
    p0WinA ps b r s (keepDraw (clockSplitParts H R) d) = p0WinA ps b r s d := by
  unfold p0WinA
  by_cases h1 : r.1 ≤ 4
  · simp only [h1, ↓reduceIte]
    cases s with
    | b0 => simp [keepDraw_clockSplit_captureAtM]
    | trig i => simp [rTrig_keepDraw_clockSplit, keepDraw_clockSplit_captureAtM]
    | arq i => simp [pl.gridTime_keepDraw_clockSplit]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.1 = 5
    · simp only [h2, ↓reduceIte]
      cases s with
      | b0 => rfl
      | trig i => simp [pl.gridTime_keepDraw_clockSplit]
      | arq i => simp [pl.gridTime_keepDraw_clockSplit]
    · simp only [h2, ↓reduceIte]
      cases s with
      | arq i => simp [pl.gridTime_keepDraw_clockSplit]
      | _ => rfl

theorem p0WinB_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) :
    p0WinB ps b r s (keepDraw (clockSplitParts H R) d) = p0WinB ps b r s d := by
  unfold p0WinB; rw [p0WinA_keepDraw_clockSplit]

theorem p0WinA_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) :
    Measurable (p0WinA ps b r s) := by
  unfold p0WinA
  by_cases h1 : r.1 ≤ 4
  · simp only [h1, ↓reduceIte]
    cases s with
    | b0 => exact (measurable_captureAtM f _).add_const _
    | trig i =>
      have hm_idx : Measurable fun d : Draw H R =>
          (rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1 :=
        (((measurable_rTrig pl b ps.kt i.1).add_const 1).mul_const _).sub_const 1
      have hm_cap : Measurable fun d : Draw H R =>
          d.captureAtM f ((rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1) := by
        intro s hs
        have heq : (fun d : Draw H R =>
              d.captureAtM f ((rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1)) ⁻¹' s
            = ⋃ n : ℕ, {d | (rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1 = n}
                ∩ (fun d => d.captureAtM f n) ⁻¹' s := by
          ext d; simp
        rw [heq]
        exact MeasurableSet.iUnion fun n =>
          (hm_idx (measurableSet_singleton n)).inter (measurable_captureAtM f n hs)
      exact hm_cap.add_const _
    | arq i => exact ((pl.measurable_gridTime b (ps.ks i)).sub_const _).add_const _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.1 = 5
    · simp only [h2, ↓reduceIte]
      cases s with
      | b0 => exact measurable_const
      | trig i => exact (pl.measurable_gridTime b (ps.kt i)).sub_const _
      | arq i => exact pl.measurable_gridTime b (ps.ks i)
    · simp only [h2, ↓reduceIte]
      cases s with
      | arq i => exact pl.measurable_gridTime b (ps.ks i)
      | _ => exact measurable_const

theorem p0WinB_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) :
    Measurable (p0WinB ps b r s) :=
  (p0WinA_measurable ps b r s).add_const _

/-- `MaskInvariant` 9-group episode-failure event for Piece-0 slot `s`. -/
def p0EpFail {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (s : P0Slot ps.K) : Set (Draw H R) :=
  {d | ∃ r : Fin 9, p0Allowed r s = true
    ∧ epIntervalHit (p0WinA ps b r s d) (p0WinB ps b r s d) 0 ((wifiGroupPaths m j d r).1)}

theorem p0EpFail_maskInvariant [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (s : P0Slot ps.K) : MaskInvariant (p0EpFail ps b s) := by
  refine ⟨?_, fun c d => ?_⟩
  · have heq : p0EpFail ps b s = ⋃ r : Fin 9,
        (if p0Allowed r s = true then
          {d | epIntervalHit (p0WinA ps b r s d) (p0WinB ps b r s d) 0
            ((wifiGroupPaths m j d r).1)} else ∅) := by
      ext d; simp only [p0EpFail, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨r, hal, hhit⟩; exact ⟨r, by simp [hal, hhit]⟩
      · rintro ⟨r, hr⟩
        by_cases hal : p0Allowed r s = true
        · simp only [hal, ↓reduceIte] at hr; exact ⟨r, hal, hr⟩
        · simp [hal] at hr
    rw [heq]
    refine MeasurableSet.iUnion fun r => ?_
    split_ifs
    · exact measurableSet_epIntervalHit (p0WinA_measurable ps b r s) (p0WinB_measurable ps b r s)
        measurable_const (measurable_fst.comp (measurable_wifiGroupPaths_at m j r))
    · exact MeasurableSet.empty
  · have hA : ∀ r, p0WinA ps b r s (maskDraw c d) = p0WinA ps b r s d := fun r => by
      rw [← p0WinA_keepDraw_clockSplit ps b r s (maskDraw c d), keepDraw_clockSplit_maskDraw,
        p0WinA_keepDraw_clockSplit]
    have hB : ∀ r, p0WinB ps b r s (maskDraw c d) = p0WinB ps b r s d := fun r => by
      unfold p0WinB; rw [hA r]
    simp only [p0EpFail, Set.mem_ofPred_eq, hA, hB, wifiGroupPaths_maskDraw]

/-- Reverse-backlog threshold `H_rev(j*, k*)` for `BranchB1`. -/
def p0HRev {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar kstar : Fin ps.K) : ℝ :=
  ((ps.ks kstar - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickLo - t34 m p - ps.H_hpj - cp.B_st

/-- Reverse group index (`7 = lpR`, `8 = ms1`, `3 = cs`) for `BranchB1` branch `br : Fin 3`. -/
def p0RevGroup : Fin 3 → Fin 9
  | ⟨0, _⟩ => ⟨7, by omega⟩
  | ⟨1, _⟩ => ⟨8, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩

/-- Reverse coupling `c`, height share `α`, and drain share `β` for branch `br : Fin 3`. -/
def p0RevParams {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) : Fin 3 → ℝ × ℝ × ℝ
  | ⟨0, _⟩ => (1, ps.α₁, ps.β₁)
  | ⟨1, _⟩ => (f.stormCoupling j m.sender, ps.α₂, ps.β₂)
  | ⟨2, _⟩ => (f.channelCoupling j m.sender, ps.α₃, ps.β₃)

/-- `clockSplitParts`-determined time `t_f(j*, br, d)` for the `BranchB1` reverse-backlog event. -/
def p0RevTf [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (jstar : Fin ps.K) (br : Fin 3) (d : Draw H R) : Time :=
  pl.gridTime b (ps.kt jstar - 1) d + ps.H_hpj
    + (if br.1 = 2 then splitPart d j m.sender * f.roundTrip j m.sender else 0)

theorem p0RevTf_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (jstar : Fin ps.K) (br : Fin 3) (d : Draw H R) :
    p0RevTf ps b jstar br (keepDraw (clockSplitParts H R) d) = p0RevTf ps b jstar br d := by
  unfold p0RevTf
  rw [pl.gridTime_keepDraw_clockSplit]
  split_ifs <;> simp [splitPart_keepDraw_clockSplit]

theorem p0RevTf_measurable [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (jstar : Fin ps.K) (br : Fin 3) : Measurable (p0RevTf ps b jstar br) := by
  unfold p0RevTf
  refine ((pl.measurable_gridTime b (ps.kt jstar - 1)).add_const _).add ?_
  by_cases h2 : br.1 = 2
  · simp only [h2, ↓reduceIte]; exact (measurable_splitPart j m.sender).mul_const _
  · simp only [h2, ↓reduceIte]; exact measurable_const

/-- `MaskInvariant` `Extra` reverse-backlog event for `BranchB1 (jstar, kstar, br)`:
unscaled (`c ≤ β`) or `(c / β)`-scaled (`β < c`) at `p0RevTf ps b jstar br d`. -/
def p0ExtraEvent [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (jstar kstar : Fin ps.K) (br : Fin 3) : Set (Draw H R) :=
  let (c, α, β) := p0RevParams ps br
  let H := p0HRev ps jstar kstar
  let r := p0RevGroup br
  if 0 < c ∧ 0 < H then
    if c ≤ β then
      {d | α * H / c < backlogM ((wifiGroupPaths m j d r).1) (p0RevTf ps b jstar br d)}
    else
      {d | α * H / β
          < backlogM (fun u => (c / β) * (wifiGroupPaths m j d r).1 u) (p0RevTf ps b jstar br d)}
  else ∅

theorem p0ExtraEvent_maskInvariant [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (jstar kstar : Fin ps.K) (br : Fin 3) :
    MaskInvariant (p0ExtraEvent ps b jstar kstar br) := by
  unfold p0ExtraEvent; dsimp only
  split_ifs with h1 h2
  · refine ⟨measurableSet_Ioi.preimage (measurable_backlogM_comp
        (measurable_fst.comp (measurable_wifiGroupPaths_at m j (p0RevGroup br)))
        (p0RevTf_measurable ps b jstar br)), fun c d => ?_⟩
    have htf : p0RevTf ps b jstar br (maskDraw c d) = p0RevTf ps b jstar br d := by
      rw [← p0RevTf_keepDraw_clockSplit ps b jstar br (maskDraw c d),
        keepDraw_clockSplit_maskDraw, p0RevTf_keepDraw_clockSplit]
    simp only [Set.mem_ofPred_eq, wifiGroupPaths_maskDraw, htf]
  · refine ⟨measurableSet_Ioi.preimage (measurable_backlogM_comp ?_
        (p0RevTf_measurable ps b jstar br)), fun c d => ?_⟩
    · refine measurable_pi_iff.2 fun u =>
        measurable_const.mul ((measurable_pi_apply u).comp
          (measurable_fst.comp (measurable_wifiGroupPaths_at m j (p0RevGroup br))))
    · have htf : p0RevTf ps b jstar br (maskDraw c d) = p0RevTf ps b jstar br d := by
        rw [← p0RevTf_keepDraw_clockSplit ps b jstar br (maskDraw c d),
          keepDraw_clockSplit_maskDraw, p0RevTf_keepDraw_clockSplit]
      simp only [Set.mem_ofPred_eq, wifiGroupPaths_maskDraw, htf]
  · exact ⟨MeasurableSet.empty, fun _ _ => Iff.rfl⟩

end Piece0SlotsAndMessages

/-! ## Section 2 — Deterministic `j* - k*` Dichotomy (`piece0_jstar_kstar_decomp`) -/

section Piece0DetDecomp

variable {H : Type} {R : ℕ}

/-- Slot failure predicate combining episode failure and chosen-message drop / large `pktJitter`. -/
def p0SlotFail [Countable H] [DecidableEq H] [MeasurableSpace H] [DiscreteMeasurableSpace H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (la : ℕ+) (b : ℕ) (s : P0Slot ps.K) (d : Draw H R) : Prop :=
  d ∈ p0EpFail ps b s
    ∨ ∃ a ∈ p0SlotMsgs s, d ∈ (p0ChosenMsg ps la b a).sentIn Set.univ (p0BadDraw ps.D_pkt_cp)

/-- Tameness bundle for the 5 non-pause episode processes and optional scaled reverse processes
used by Piece 0 (all hold almost everywhere via `ae_tame_of_subExp`). -/
structure P0Tame {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (d : Draw H R) : Prop where
  outF : GenerativeWorld.Tame (d.outage m.sender j)
  outR : GenerativeWorld.Tame (d.outage j m.sender)
  ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender)
  ms1 : GenerativeWorld.Tame (d.mediumStorm j)
  cs : GenerativeWorld.Tame d.channelStorm
  lpR_sc : ps.β₁ < 1 →
    GenerativeWorld.Tame (fun u => (1 / ps.β₁) * d.linkPaused j m.sender u)
  ms1_sc : ps.β₂ < f.stormCoupling j m.sender →
    GenerativeWorld.Tame (fun u => (f.stormCoupling j m.sender / ps.β₂) * d.mediumStorm j u)
  cs_sc : ps.β₃ < f.channelCoupling j m.sender →
    GenerativeWorld.Tame (fun u => (f.channelCoupling j m.sender / ps.β₃) * d.channelStorm u)

/-- Helper: a delivered systematic FEC send of block `b` arriving by `t_dead` implies
`blockHeldAt ... t_dead b`. -/
private theorem blockHeldAt_of_sendsAt_fec [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {n l b : ℕ} {msg : Msg H R ℝ} {t_arr : Time}
    (hget : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]? =
      some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
        (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ)))))
    (hdel : w.network.deliver m.sender j
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
        (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender) l j)
        = some t_arr)
    {t_dead : Time} (hle : t_arr ≤ t_dead) :
    blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la (m.devBlockSize none)
      j t_dead b := by
  let cfg := ToldConfig.ofTold m
  obtain ⟨msg_in, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
  have hneeds : (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))).needs (b % (p.fecK : ℕ))
      ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender :=
    symbol_needs_held cfg p w la hR.sender hR.first n (List.mem_of_getElem? hget)
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
      (b % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)) := by
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  dsimp only at hmsg_cont; dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
    p.fecK cfg.capBlock b n_a q_a msg_in (b % (p.fecK : ℕ)) he_a hq_a
    (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
  rw [hmsg_dest] at hsub
  intro x hx
  refine ⟨n_a, by linarith, ?_⟩
  rw [← capBlock_ofTold m] at hx; exact hsub hx

/-- Helper: if `¬ FwdEpFree f j d t` for some `t ∈ [a, b]` on a regular shaped draw, then one of
the 5 forward groups `{0,1,2,3,4}` fires in `p0EpFail` at `s` (for `.b0`, `.trig`, or `.arq`). -/
private theorem not_fwdEpFree_imp_p0EpFail [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (s : P0Slot ps.K) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (htame : P0Tame ps d) {t : Time}
    (ht_lo : p0WinA ps b ⟨0, by omega⟩ s d ≤ t) (ht_hi : t ≤ p0WinB ps b ⟨0, by omega⟩ s d)
    (hnot : ¬ FwdEpFree f j d t) :
    d ∈ p0EpFail ps b s := by
  have hA_eq : ∀ r : Fin 9, r.1 ≤ 4 → r.1 ≠ 3 →
      p0WinA ps b r s d = p0WinA ps b ⟨0, by omega⟩ s d := fun r hr h3 => by
    unfold p0WinA; simp only [hr, h3, ↓reduceIte, Nat.zero_le, Nat.zero_ne_add_one]
  have hB_eq : ∀ r : Fin 9, r.1 ≤ 4 → r.1 ≠ 3 →
      p0WinB ps b r s d = p0WinB ps b ⟨0, by omega⟩ s d := fun r hr h3 => by
    unfold p0WinB p0WinW; rw [hA_eq r hr h3]; simp only [hr, ↓reduceIte, Nat.zero_le]
  have hs0 : d.split m.sender m.sender = 1 / 2 := by linarith [hsh.split_swap m.sender m.sender]
  have hA3 : p0WinA ps b ⟨3, by omega⟩ s d
      = p0WinA ps b ⟨0, by omega⟩ s d + (1 / 2 : ℝ) * f.roundTrip m.sender m.sender := by
    unfold p0WinA; cases s <;> simp
  have hB3 : p0WinB ps b ⟨3, by omega⟩ s d
      = p0WinB ps b ⟨0, by omega⟩ s d + (1 / 2 : ℝ) * f.roundTrip m.sender m.sender := by
    unfold p0WinB p0WinW; rw [hA3]; cases s <;> simp <;> ring
  unfold FwdEpFree at hnot; push Not at hnot
  by_cases h4 : 0 < backlogM (d.hostPaused m.sender) t
  · refine ⟨⟨4, by omega⟩, by cases s <;> rfl, exists_imp_epIntervalHit
      (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
      (hd.hostPaused_tame m.sender) ⟨t,
        ⟨by rw [hA_eq ⟨4, by omega⟩ (by decide) (by decide)]; exact ht_lo,
         by rw [hB_eq ⟨4, by omega⟩ (by decide) (by decide)]; exact ht_hi⟩, h4⟩⟩
  have h4' := le_antisymm (not_lt.1 h4) (backlogM_nonneg (hsh.hostPaused_right m.sender) t)
  by_cases h1 : 0 < backlogM (d.linkPaused m.sender j) t
  · refine ⟨⟨1, by omega⟩, by cases s <;> rfl, exists_imp_epIntervalHit
      (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j)
      (hd.linkPaused_tame m.sender j) ⟨t,
        ⟨by rw [hA_eq ⟨1, by omega⟩ (by decide) (by decide)]; exact ht_lo,
         by rw [hB_eq ⟨1, by omega⟩ (by decide) (by decide)]; exact ht_hi⟩, h1⟩⟩
  have h1' := le_antisymm (not_lt.1 h1) (backlogM_nonneg (hsh.linkPaused_right m.sender j) t)
  by_cases h2 : 0 < backlogM (d.mediumStorm m.sender) t
  · refine ⟨⟨2, by omega⟩, by cases s <;> rfl, exists_imp_epIntervalHit
      (hsh.mediumStorm_monotone m.sender) (hsh.mediumStorm_right m.sender)
      htame.ms0 ⟨t,
        ⟨by rw [hA_eq ⟨2, by omega⟩ (by decide) (by decide)]; exact ht_lo,
         by rw [hB_eq ⟨2, by omega⟩ (by decide) (by decide)]; exact ht_hi⟩, h2⟩⟩
  have h2' := le_antisymm (not_lt.1 h2) (backlogM_nonneg (hsh.mediumStorm_right m.sender) t)
  by_cases h0 : 0 < backlogM (d.outage m.sender j) t
  · refine ⟨⟨0, by omega⟩, by cases s <;> rfl, exists_imp_epIntervalHit
      (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)
      htame.outF ⟨t, ⟨ht_lo, ht_hi⟩, h0⟩⟩
  have h0' := le_antisymm (not_lt.1 h0) (backlogM_nonneg (hsh.outage_right m.sender j) t)
  have h3_ne := hnot h4' h1' h2' h0'
  have h3_pos : 0 < backlogM d.channelStorm
      (t + (1 / 2 : ℝ) * f.roundTrip m.sender m.sender) := by
    rw [← hs0]
    exact lt_of_le_of_ne (backlogM_nonneg hsh.channelStorm_right _) (Ne.symm h3_ne)
  refine ⟨⟨3, by omega⟩, by cases s <;> rfl, exists_imp_epIntervalHit
    hsh.channelStorm_monotone hsh.channelStorm_right htame.cs
    ⟨t + (1 / 2 : ℝ) * f.roundTrip m.sender m.sender,
      ⟨by rw [hA3]; linarith, by rw [hB3]; linarith⟩, h3_pos⟩⟩

/-- Helper: if `¬ RevEpFree f j d u_{ks i}` on a regular shaped draw, then `d ∈ p0EpFail (.arq i)`.
Uses `ps.hcs0_le_retx` and `ps.hrtt_r_le_p0` to embed `u_{ks i} + c_r` into Group 3's window! -/
private theorem not_revEpFree_imp_p0EpFail [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (i : Fin ps.K) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f)
    (htame : P0Tame ps d) (hnot : ¬ RevEpFree f j d (pl.gridTime b (ps.ks i) d)) :
    d ∈ p0EpFail ps b (.arq i) := by
  set uk := pl.gridTime b (ps.ks i) d
  unfold RevEpFree at hnot; push Not at hnot
  by_cases h5 : 0 < backlogM (d.hostPaused j) uk
  · refine ⟨⟨5, by omega⟩, rfl, exists_imp_epIntervalHit (hsh.hostPaused_monotone j)
      (hsh.hostPaused_right j) (hd.hostPaused_tame j)
      ⟨uk, ⟨by simp [p0WinA, uk], by simp [p0WinB, p0WinA, p0WinW, uk]⟩, h5⟩⟩
  have h5' := le_antisymm (not_lt.1 h5) (backlogM_nonneg (hsh.hostPaused_right j) uk)
  by_cases h7 : 0 < backlogM (d.linkPaused j m.sender) uk
  · refine ⟨⟨7, by omega⟩, rfl, exists_imp_epIntervalHit (hsh.linkPaused_monotone j m.sender)
      (hsh.linkPaused_right j m.sender) (hd.linkPaused_tame j m.sender)
      ⟨uk, ⟨by simp [p0WinA, uk], by simp [p0WinB, p0WinA, p0WinW, uk]⟩, h7⟩⟩
  have h7' := le_antisymm (not_lt.1 h7) (backlogM_nonneg (hsh.linkPaused_right j m.sender) uk)
  by_cases h8 : 0 < backlogM (d.mediumStorm j) uk
  · refine ⟨⟨8, by omega⟩, rfl, exists_imp_epIntervalHit (hsh.mediumStorm_monotone j)
      (hsh.mediumStorm_right j) htame.ms1
      ⟨uk, ⟨by simp [p0WinA, uk], by simp [p0WinB, p0WinA, p0WinW, uk]⟩, h8⟩⟩
  have h8' := le_antisymm (not_lt.1 h8) (backlogM_nonneg (hsh.mediumStorm_right j) uk)
  by_cases h6 : 0 < backlogM (d.outage j m.sender) uk
  · refine ⟨⟨6, by omega⟩, rfl, exists_imp_epIntervalHit (hsh.outage_monotone j m.sender)
      (hsh.outage_right j m.sender) htame.outR
      ⟨uk, ⟨by simp [p0WinA, uk], by simp [p0WinB, p0WinA, p0WinW, uk]⟩, h6⟩⟩
  have h6' := le_antisymm (not_lt.1 h6) (backlogM_nonneg (hsh.outage_right j m.sender) uk)
  have h3_ne := hnot h5' h7' h8' h6'
  have h3_pos : 0 < backlogM d.channelStorm
      (uk + d.split j m.sender * f.roundTrip j m.sender) :=
    lt_of_le_of_ne (backlogM_nonneg hsh.channelStorm_right _) (Ne.symm h3_ne)
  have hcr_nn : 0 ≤ d.split j m.sender * f.roundTrip j m.sender :=
    mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
  have hcr_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip j m.sender := by
    nlinarith [(hd.split_mem j m.sender).2, (f.roundTrip_pos j m.sender).le]
  have hcs0_nn : 0 ≤ (1 / 2 : ℝ) * f.roundTrip m.sender m.sender :=
    mul_nonneg (by norm_num) (f.roundTrip_pos m.sender m.sender).le
  have hW_eq : W_cd m p = Real.exp m.clockTolerance * p.retxCooldown + t34 m p := by
    unfold W_cd t34; ring
  have hA3 : p0WinA ps b ⟨3, by omega⟩ (.arq i) d
      = uk - W_cd m p + (1 / 2 : ℝ) * f.roundTrip m.sender m.sender := by
    simp [p0WinA, uk]
  have hB3 : p0WinB ps b ⟨3, by omega⟩ (.arq i) d
      = uk + ps.D_rev_p0 + (1 / 2 : ℝ) * f.roundTrip m.sender m.sender := by
    unfold p0WinB p0WinW; rw [hA3]; simp; ring
  refine ⟨⟨3, by omega⟩, rfl, exists_imp_epIntervalHit hsh.channelStorm_monotone
    hsh.channelStorm_right htame.cs
    ⟨uk + d.split j m.sender * f.roundTrip j m.sender,
      ⟨by rw [hA3]; linarith [ps.hcs0_le_retx, hW_eq],
        by rw [hB3]; linarith [ps.hrtt_r_le_p0]⟩, h3_pos⟩⟩

/-- Helper 1: under `¬ p0SlotFail (.arq i)`, `GoodPiece0Jit`, and a prior trigger arrival
`< u_{kt j*}`, tick `ks i` (`i ≥ j*`) emits feedback at `n_fb` (`eventTime = u_{ks i}`) with
`b ∈ miss`, arriving at `m_k` with `u_{ks i} ≤ eventTime m_k ≤ u_{ks i} + D_rev_p0`. -/
private theorem piece0_arq_emits_feedback [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htame : P0Tame ps d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hgood : GoodPiece0Jit ps w la b d) {jstar i : Fin ps.K} (hji : jstar ≤ i)
    (hcan_tr : CanSend (ToldConfig.ofTold m) p w la j (rTrig pl b ps.kt jstar.1 d))
    (hnlost_tr : ¬ d.lost f m.sender j (w.source.handed (rTrig pl b ps.kt jstar.1 d))
      (handoverNumber f p la j (rTrig pl b ps.kt jstar.1 d) d))
    (harr_tr : d.observed f m.sender j (w.source.handed (rTrig pl b ps.kt jstar.1 d))
        (handoverNumber f p la j (rTrig pl b ps.kt jstar.1 d) d)
      < pl.gridTime b (ps.kt jstar) d)
    (hnfail : ¬ p0SlotFail ps la b (.arq i) d) :
    let cfg := ToldConfig.ofTold m
    ∃ n_fb m_k ep miss stats cs br stp,
      (adaptiveCodedSolution cfg p).eventTime w la n_fb = pl.gridTime b (ps.ks i) d
      ∧ HandlesAt (adaptiveCodedSolution cfg p) w la m_k m.sender
          (.received j (.feedback ep miss stats, cs) br stp)
      ∧ pl.gridTime b (ps.ks i) d ≤ (adaptiveCodedSolution cfg p).eventTime w la m_k
      ∧ (adaptiveCodedSolution cfg p).eventTime w la m_k
          ≤ pl.gridTime b (ps.ks i) d + ps.D_rev_p0
      ∧ miss = (hostAt cfg p w la n_fb j).missing
      ∧ b ∈ miss := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  set uk := pl.gridTime b (ps.ks i) d
  have hrev : RevEpFree f j d uk := by
    by_contra hno; exact hnfail (Or.inl (not_revEpFree_imp_p0EpFail ps b i hd hsh htame hno))
  have hkt_le : ps.kt jstar ≤ ps.ks i :=
    (ps.hkt_str.monotone hji).trans (ps.hkt_le_ks i)
  have hukt_le_uk : pl.gridTime b (ps.kt jstar) d ≤ uk := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b hkt_le).1
    have hnn : 0 ≤ ((ps.ks i - ps.kt jstar : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast sub_nonneg.2 hkt_le)
        (mul_nonneg (Real.exp_pos _).le su.htick.le)
    linarith
  have harr_lt_uk : d.observed f m.sender j (w.source.handed (rTrig pl b ps.kt jstar.1 d))
      (handoverNumber f p la j (rTrig pl b ps.kt jstar.1 d) d) < uk :=
    lt_of_lt_of_le harr_tr hukt_le_uk
  -- Trigger arrival forces receiver timer step `n_fb` at `u_{ks i}` with `b ∈ missing`.
  set s_t := rTrig pl b ps.kt jstar.1 d
  obtain ⟨n_s, l_s, _, _, _, _, -, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem hcan_tr
  have hdel_s : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed s_t)
          (handoverNumber f p la j s_t d)) := by
    rw [ht_s, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j s_t d := hnum_s.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_tr, ↓reduceIte]
  obtain ⟨msg_s, hmsg_in, hmsg_arr, -, hmsg_dest, -⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_s hdel_s
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  obtain ⟨br_a, stp_a, hat_a, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest] at hat_a
  have hread_lt : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_a)
      < ((pl.z0 b d + ps.ks i : ℤ) : ℝ) * p.tick := by
    have hlt_t : (adaptiveCodedSolution cfg p).eventTime w la n_a
        < d.timeOf f j (((pl.z0 b d + ps.ks i : ℤ) : ℝ) * p.tick) := by
      have : uk = d.timeOf f j (((pl.z0 b d + ps.ks i : ℤ) : ℝ) * p.tick) :=
        Draw.timeOfM_eq hd j _
      linarith
    have h1 := (w.clock j).strictMono hlt_t
    conv_rhs at h1 => rw [hR.clock, hd.reading_timeOf]
    exact h1
  obtain ⟨n_fb, hat_fb, hread_fb⟩ :=
    timer_on_grid cfg p su.htick w la (hsurj j) hR.passes hat_a (z := pl.z0 b d + ps.ks i) hread_lt
  have ht_fb : (adaptiveCodedSolution cfg p).eventTime w la n_fb = uk := by
    refine (w.clock j).strictMono.injective ?_
    rw [hread_fb, hR.clock]; dsimp only [uk]; unfold WifiArqPlan.gridTime
    rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
  have hfit := gridTime_post_fit pl su.htick (b := b) hd (ps.hks_lt_KL i)
  have hfb_le_dead : (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ pl.tCap b d + L := by
    rw [ht_fb]; linarith [pl.hD_rev, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
  have hb_miss : b ∈ (hostAt cfg p w la n_fb j).missing :=
    trigger_arrived_imp_mem_missing pl su.hj su.hj_rem hR hnot_held
      (rTrig_gt_b pl b ps.kt jstar.1 d) hfb_le_dead hcan_tr hnlost_tr (ht_fb ▸ harr_lt_uk)
  have hroom_fb := always_hasRoom_timerFeedback hsurj su.htick su.hj su.hfb_room hat_fb
  obtain ⟨ep, stats, hmem_fb⟩ := timer_feedback_sent su.hj hb_miss hroom_fb
  obtain ⟨l_fb, hl_fb⟩ := List.mem_iff_getElem?.1 (mem_sendsAt_of_mem_sends hat_fb hmem_fb)
  dsimp only [codedSendOf] at hl_fb
  obtain ⟨hfat_fb, hnum_fb⟩ := gridFbRule_firstAt hR su.htick su.hj
    ((pl.measurable_z0 b).add_const (ps.ks i)) (fun c' d' => by simp [pl.z0_maskDraw])
    hl_fb hread_fb
  -- Since `¬ p0SlotFail (.arq i)`, `fb i` is NOT in `p0BadDraw ps.D_pkt_cp`!
  have hnbad_fb : ¬ (d.dropped j m.sender (fbNum pl la b (ps.ks i) d) = true
      ∨ ps.D_pkt_cp < d.pktJitter j m.sender (fbNum pl la b (ps.ks i) d)) := by
    intro hbad
    refine hnfail (Or.inr ⟨.fb i, Finset.mem_insert_self _ _, ?_⟩)
    refine ⟨toLex (n_fb, l_fb), Set.mem_univ _, hfat_fb, ?_⟩
    have hsb_eq :
        sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n_fb, l_fb)) d (j, m.sender)
        = fbNum pl la b (ps.ks i) d := by
      rw [sentBefore_eq_numberAt hR.states n_fb l_fb j m.sender, ← hnum_fb]; rfl
    change drawOf (j, m.sender)
      (sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n_fb, l_fb)) d (j, m.sender)) d
      ∈ p0BadDraw ps.D_pkt_cp
    rw [hsb_eq]; exact hbad
  push Not at hnbad_fb
  obtain ⟨hndrop, hpkt_le⟩ := hnbad_fb
  obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ :=
    rev_clean_delivery hsh hrev (fbNum pl la b (ps.ks i) d)
  have hnlost_fb : ¬ d.lost f j m.sender uk (fbNum pl la b (ps.ks i) d) := by
    rw [hlost_iff]; exact hndrop
  -- Deliver feedback to `m_k` and bound `eventTime m_k ≤ u_{ks i} + D_rev_p0`.
  have hdel_fb : w.network.deliver j m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
      (((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender)
      = some (d.observed f j m.sender uk (fbNum pl la b (ps.ks i) d)) := by
    rw [ht_fb, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_fb).sentCount j m.sender
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j) l_fb m.sender
        = fbNum pl la b (ps.ks i) d := hnum_fb.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_fb, ↓reduceIte]
  obtain ⟨msg_f, hmf_in, hmf_arr, hmf_orig, hmf_dest, hmf_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hl_fb hdel_fb
  obtain ⟨m_k, q_k, -, he_k, hq_k, ht_k⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmf_in
  obtain ⟨br_k, stp_k, hat_k, -⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_k hq_k
  rw [hmf_orig, hmf_dest, hmf_cont] at hat_k; dsimp only at hat_k
  obtain ⟨htx_cp, hown_cp, hrx_cp⟩ := hgood.2.2.2.2.2.1 i
  have hsp_nn : 0 ≤ d.split j m.sender * f.roundTrip j m.sender :=
    mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
  have hsp_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip j m.sender := by
    nlinarith [(hd.split_mem j m.sender).2, (f.roundTrip_pos j m.sender).le]
  have htx_nn : 0 ≤ d.txJitter j uk := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
  have hown_nn : 0 ≤ d.jitter j m.sender uk := by
    unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
  have hpkt_nn := hd.pktJitter_nonneg j m.sender (fbNum pl la b (ps.ks i) d)
  set arr := d.arrivesAtRx f j m.sender uk (fbNum pl la b (ps.ks i) d)
  have harr_ge : uk ≤ arr := by linarith [harr_eq]
  have harr_le : arr ≤ uk + ps.D_rev_p0 := by linarith [harr_eq, ps.hrev_cp_fit, ps.hD_rx0_cp]
  have hrx_le : d.rxJitter m.sender arr ≤ ps.D_rx0_cp := hrx_cp arr harr_ge harr_le
  have hrx_nn : 0 ≤ d.rxJitter m.sender arr := by
    unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
  set rch := d.reaches f j m.sender uk (fbNum pl la b (ps.ks i) d)
  have hrch_ge : uk ≤ rch := by linarith [hrch_eq]
  have hrch_le : rch ≤ uk + ps.D_rev_p0 := by linarith [harr_eq, hrch_eq, ps.hrev_cp_fit]
  have hhp0_zero : backlogM (d.hostPaused m.sender) rch = 0 := by
    by_contra hne
    have hpos : 0 < backlogM (d.hostPaused m.sender) rch :=
      lt_of_le_of_ne (backlogM_nonneg (hsh.hostPaused_right m.sender) rch) (Ne.symm hne)
    refine hnfail (Or.inl ⟨⟨4, by omega⟩, rfl, exists_imp_epIntervalHit
      (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
      (hd.hostPaused_tame m.sender) ⟨rch, ⟨?_, ?_⟩, hpos⟩⟩)
    · have hW0 : 0 ≤ W_cd m p :=
        mul_nonneg (Real.exp_pos _).le (by linarith [su.hcd_pos, su.htick])
      simp [p0WinA]; linarith
    · simp [p0WinB, p0WinA, p0WinW]; linarith
  have hobs_eq : d.observed f j m.sender uk (fbNum pl la b (ps.ks i) d) = rch := by
    unfold Draw.observed
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    change rch + backlogM (d.hostPaused m.sender) rch = rch
    rw [hhp0_zero, add_zero]
  exact ⟨n_fb, m_k, ep, (hostAt cfg p w la n_fb j).missing, stats, _, br_k, stp_k, ht_fb, hat_k,
    by linarith [ht_k, hmf_arr], by linarith [ht_k, hmf_arr], rfl, hb_miss⟩

/-- Helper 2: given ANY paced feedback step `n_p` on `m.sender` handling feedback from tick
`k' ≥ ps.kt jstar` (`u_{k'} ≤ eventTime n_p`,
`u_{ks i} - t34 < eventTime n_p ≤ u_{ks i} + D_rev_p0`), under `GoodPiece0Jit`, `QAlive < B`,
`brings b ≠ []`, `handed b < eventTime n_p`, and `¬ blockHeldAt b (tCap b + L)`, forces
`p0SlotFail ps la b (.arq i) d`! -/
private theorem piece0_paced_fb_imp_arqFail [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame : P0Tame ps d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hkept_b : w.source.brings b ≠ [])
    (hQ_lt : (QAlive pl w la b d (pl.z0 b d)).card < p.arqBatchCap)
    (hgood : GoodPiece0Jit ps w la b d) {i : Fin ps.K}
    (hb_hand : w.source.handed b < pl.gridTime b (ps.ks i) d - t34 m p)
    {k' : ℤ} (hk'_nn : 0 ≤ k') {n_fb' n_p ep' : ℕ} {miss' : List ℕ}
    {stats' : List (Fin R × SpeakerStats)} {cs' : CodedSend} {br' : Finset ℕ} {stp' : ℝ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb'
      = pl.gridTime b k' d)
    (hnp_ge_fb : pl.gridTime b k' d
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_p)
    (hnp_lo : pl.gridTime b (ps.ks i) d - t34 m p
      < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_p)
    (hnp_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_p
      ≤ pl.gridTime b (ps.ks i) d + ps.D_rev_p0)
    (hread_lo : (w.clock m.sender).read (pl.gridTime b (ps.ks i) d) - 3 * p.tick / 4
      < (w.clock m.sender).read
          ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_p))
    (hmiss_eq : miss' = (hostAt (ToldConfig.ofTold m) p w la n_fb' j).missing)
    (hb_miss : b ∈ miss')
    (hat_p : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_p m.sender
      (.received j (.feedback ep' miss' stats', cs') br' stp'))
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la n_p m.sender) j
      ((w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_p)) = true) :
    p0SlotFail ps la b (.arq i) d := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  set uk := pl.gridTime b (ps.ks i) d
  have huk_fit : uk + ps.D_rev_p0 + f.roundTrip m.sender j + pl.D_red_b + pl.D_hpj_b
      ≤ pl.tCap b d + L := by
    have hsm : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hu_m2_le : pl.gridTime b (-2) d
        ≤ d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      refine hsm.le_iff_le.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
      rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
      set q := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
      have h1 : (((⌊q⌋ + 2 + (-2 : ℤ) : ℤ) : ℝ)) = (⌊q⌋ : ℝ) := by push_cast; ring
      rw [h1]; exact (le_div_iff₀ su.htick).1 (Int.floor_le q)
    have hle2 : (-2 : ℤ) ≤ ps.ks i := by
      have ha := ps.hkt0 ps.hK_pos
      have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from
        Fin.le_def.2 (Nat.zero_le i.1))
      have hc := ps.hkt_le_ks i; omega
    have hdiff := (pl.gridTime_diff_bounds su.htick hd b hle2).2
    have hcast2 : ((ps.ks i - (-2 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 2 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast2] at hdiff
    have hcap3 : d.captureAt f ((b + 2) * m.devBlockSize none) - pl.tCap b d
        ≤ Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate) := by
      unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
      have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2
          (Nat.mul_le_mul_right (m.devBlockSize none) (by omega : b ≤ b + 2)))
          m.rate_pos.le)).2
      have hgap : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
          ≤ (((3 : ℕ) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ m.rate_pos.le
        push_cast; nlinarith [m.devBlockSize_pos none]
      have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
      unfold Draw.captureAt at hdev ⊢; linarith
    linarith [ps.hks_last_fit i]
  have hnp_le_L : (adaptiveCodedSolution cfg p).eventTime w la n_p ≤ pl.tCap b d + L := by
    linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
  have hb_cache := b_mem_cache_fresh_at pl su.hcap hB hR hkept_b hgood.1 (n := n_p)
    (lt_trans hb_hand hnp_lo) hnp_le_L
  -- Emit `b` at `n_p` or trace `onRetxCooldown` to an earlier retx `n_b ≤ n_p`.
  have hex_nb : ∃ n_b ≤ n_p, ∃ msg,
      (j, msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
        ∈ sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender
      ∧ msg.lane = .audioRetx
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_p)
          - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_b)
          ≤ p.retxCooldown := by
    rcases post_emits_b_or_onCooldown_of_QAlive_lt pl su hR hQ_lt hk'_nn hfb_time hnp_ge_fb
      hmiss_eq hat_p hpaced hb_miss hb_cache with hcd | ⟨msg, hsend⟩
    · obtain ⟨n_b, hnb_lt, msg, hsend, hlane, hdt⟩ := onRetxCooldown_imp_retx_sent su hcd
      exact ⟨n_b, hnb_lt.le, msg, hsend, hlane, hdt⟩
    · exact ⟨n_p, le_rfl, msg, hsend, feedback_send_imp_audioRetx cfg p w la hat_p hsend,
        by linarith [su.hcd_pos]⟩
  obtain ⟨n_b, hnb_le, msg, hsend, hlane, hdt_r⟩ := hex_nb
  set t_nb := (adaptiveCodedSolution cfg p).eventTime w la n_b
  set t_np := (adaptiveCodedSolution cfg p).eventTime w la n_p
  have hnb_mono : t_nb ≤ t_np :=
    CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnb_le
  have hclk_nb := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hnb_mono).1
  rw [← hR.clock, ← hR.clock] at hclk_nb
  have hdt_real : t_np - t_nb ≤ Real.exp m.clockTolerance * p.retxCooldown := by
    have h1 := mul_le_mul_of_nonneg_left (hclk_nb.trans hdt_r) (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1; exact h1
  have hW_eq : W_cd m p = Real.exp m.clockTolerance * p.retxCooldown + t34 m p := by
    unfold W_cd t34; ring
  have htnb_lo : uk - W_cd m p ≤ t_nb := by linarith
  have htnb_hi : t_nb ≤ uk + ps.D_rev_p0 := by linarith
  -- Match `n_b` into a unique subwindow `sub : Fin ps.N_retx` of `cpRetxRuleN`.
  have hanc_eq : cpRetxAnchorN pl b ps.N_retx ps.ks i.1 d = (w.clock m.sender).read uk := by
    rw [cpRetxAnchorN_eq_of_regular pl su.htick su.hcd_pos.le b ps.N_retx ps.ks ps.hks_sep hd i.2,
      Draw.readingAtM_eq hd, hR.clock]
  have hr_lo : cpRetxAnchorN pl b ps.N_retx ps.ks i.1 d - p.retxCooldown - 3 * p.tick / 4
      ≤ (w.clock m.sender).read t_nb := by rw [hanc_eq]; linarith
  have hr_hi : (w.clock m.sender).read t_nb
      < cpRetxAnchorN pl b ps.N_retx ps.ks i.1 d
        + ((ps.N_retx : ℝ) - 1) * p.retxCooldown - 3 * p.tick / 4 := by
    rw [hanc_eq]
    have hclk_hi : (w.clock m.sender).read t_nb - (w.clock m.sender).read uk
        ≤ Real.exp m.clockTolerance * ps.D_rev_p0 := by
      rcases le_total uk t_nb with hle | hle
      · have h1 := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle).2
        rw [← hR.clock, ← hR.clock] at h1
        have h2 := mul_le_mul_of_nonneg_left (show t_nb - uk ≤ ps.D_rev_p0 by linarith)
          (Real.exp_pos m.clockTolerance).le
        linarith
      · have h1 := (w.clock m.sender).strictMono.monotone hle
        have h2 : 0 ≤ Real.exp m.clockTolerance * ps.D_rev_p0 :=
          mul_nonneg (Real.exp_pos _).le ps.hD_rev_p0
        linarith
    linarith [ps.hD_rev_p0_retx]
  obtain ⟨sub, hsub_lo, hsub_hi⟩ :=
    exists_cpRetxSubN pl su.hcd_pos b ps.N_retx ps.ks i d hr_lo hr_hi
  obtain ⟨l, hget, hfat_nb, hnum_nb⟩ := retxBlockWindow_unique_firstAt hR su.htick su.hpace_win
    su.hmsg_retx su.hfr_retx su.hcap_big (cpRetxStartN_measurable pl b ps.N_retx ps.ks i sub)
    (cpRetxStopN_measurable pl b ps.N_retx ps.ks i sub)
    (cpRetxStartN_maskDraw pl b ps.N_retx ps.ks i sub)
    (cpRetxStopN_maskDraw pl b ps.N_retx ps.ks i sub)
    (le_of_eq (cpRetxRuleN_width_eq pl b ps.N_retx ps.ks i sub d)) hsend hlane hsub_lo hsub_hi
  set q := numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_b l
  -- Check `FwdEpFree` at `t_nb`; if it fails, `p0EpFail (.arq i)` holds immediately!
  by_cases hfep : FwdEpFree f j d t_nb
  · -- Otherwise `n_b` must fail via `dropped = true` or `pktJitter > ps.D_pkt_cp`!
    obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep q
    have hfail_nb : d.lost f m.sender j t_nb q
        ∨ pl.tCap b d + L < d.observed f m.sender j t_nb q := by
      by_cases hl : d.lost f m.sender j t_nb q
      · exact Or.inl hl
      · right; by_contra hle; push Not at hle
        have hdel : w.network.deliver m.sender j t_nb
            (((adaptiveCodedSolution cfg p).states w la n_b).sentCount m.sender j
              + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender) l j)
            = some (d.observed f m.sender j t_nb q) := by
          have hq_eq : ((adaptiveCodedSolution cfg p).states w la n_b).sentCount m.sender j
              + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_b m.sender) l j = q := rfl
          rw [hq_eq, hR.deliver]; unfold Draw.delivery; simp only [hl, ↓reduceIte]
        exact hnot_held (blockHeldAt_of_sendsAt_fec hR hget hdel hle)
    have hbad_nb : d.dropped m.sender j q = true ∨ ps.D_pkt_cp < d.pktJitter m.sender j q := by
      by_cases hdrop : d.dropped m.sender j q = true
      · exact Or.inl hdrop
      · right; by_contra hpkt_le; push Not at hpkt_le
        have hnl : ¬ d.lost f m.sender j t_nb q := by rw [hlost_iff]; exact hdrop
        have hobs_gt : pl.tCap b d + L < d.observed f m.sender j t_nb q := hfail_nb.resolve_left hnl
        -- Show `t_nb ∈ [tCap b, tCap b + L]` using `ps.hgap_b0_arq i`!
        have htcap_le_tnb : pl.tCap b d ≤ t_nb := by
          have hsm : StrictMono (d.reading f j) := fun a c hac => by
            have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
            linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
          have hu_m1_gt : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
              < pl.gridTime b (-1) d := by
            unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
            refine hsm.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
            rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
            set q0 := d.reading f j
              (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
            have h1 : q0 < (⌊q0⌋ : ℝ) + 1 := Int.lt_floor_add_one q0
            have h2 : (⌊q0⌋ : ℝ) + 1 = (((⌊q0⌋ + 2 + (-1 : ℤ) : ℤ) : ℝ)) := by push_cast; ring
            rw [← h2]; exact (div_lt_iff₀ su.htick).1 h1
          have hle_m1 : (-1 : ℤ) ≤ ps.ks i := by
            have ha := ps.hkt0 ps.hK_pos
            have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from
              Fin.le_def.2 (Nat.zero_le i.1))
            have hc := ps.hkt_le_ks i; omega
          have hdiff := (pl.gridTime_diff_bounds su.htick hd b hle_m1).1
          have hcast : ((ps.ks i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 1 : ℤ) : ℝ) := by
            push_cast; ring
          rw [hcast] at hdiff
          have hcap_ge : pl.tCap b d + pl.blkLo
              ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
            unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
            have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
              (div_le_div_of_nonneg_right (Nat.cast_le.2
                (Nat.mul_le_mul_right (m.devBlockSize none) (by omega : b ≤ b + 2)))
                m.rate_pos.le)).1
            have hgap : (m.devBlockSize none : ℝ) / m.rate
                ≤ (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
                  - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
              rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ m.rate_pos.le
              push_cast; nlinarith [m.devBlockSize_pos none]
            have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
            unfold Draw.captureAt at hdev ⊢; unfold WifiArqPlan.blkLo; linarith
          linarith [ps.hgap_b0_arq i, pl.hτ_can]
        have htnb_le_L : t_nb ≤ pl.tCap b d + L := by
          linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
        have htx_le := (hgood.2.2.2.1 t_nb htcap_le_tnb htnb_le_L).1
        have hown_le := (hgood.2.2.2.1 t_nb htcap_le_tnb htnb_le_L).2.1
        have hsp_nn : 0 ≤ d.split m.sender j * f.roundTrip m.sender j :=
          mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
        have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
          nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
        have htx_nn : 0 ≤ d.txJitter m.sender t_nb := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown_nn : 0 ≤ d.jitter m.sender j t_nb := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have hpkt_nn := hd.pktJitter_nonneg m.sender j q
        set arr := d.arrivesAtRx f m.sender j t_nb q
        have harr_ge : pl.tCap b d ≤ arr := by linarith [harr_eq]
        have harr_le : arr ≤ pl.tCap b d + L := by
          linarith [harr_eq, ps.hretx_jit_fit, ps.hD_rxj, pl.hD_hpj_b]
        have hrx_le := (hgood.2.2.2.1 arr harr_ge harr_le).2.2
        have hrch_le : d.reaches f m.sender j t_nb q ≤ pl.tCap b d + L - pl.D_hpj_b := by
          linarith [harr_eq, hrch_eq, ps.hretx_jit_fit]
        have hm := add_backlogM_mono (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) hrch_le
        have hobs_le : d.observed f m.sender j t_nb q ≤ pl.tCap b d + L := by
          unfold Draw.observed
          rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
          linarith [hgood.2.2.2.2.2.2.2.2.1]
        linarith
    refine Or.inr ⟨.retx i sub,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ sub)),
      ⟨toLex (n_b, l), Set.mem_univ _, hfat_nb, ?_⟩⟩
    have hsb : sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n_b, l)) d (m.sender, j)
        = q := sentBefore_eq_numberAt hR.states n_b l m.sender j
    change drawOf (m.sender, j)
      (sentBefore (adaptiveCodedSolution cfg p) m f la (toLex (n_b, l)) d (m.sender, j)) d
      ∈ p0BadDraw ps.D_pkt_cp
    rw [hsb]; exact hbad_nb
  · exact Or.inl (not_fwdEpFree_imp_p0EpFail ps b (.arq i) hd hsh htame
      (by simp [p0WinA]; linarith)
      (by simp [p0WinB, p0WinA, p0WinW]; linarith) hfep)

/-- Helper 3: when `¬ p0SlotFail (.arq k*)`, `GoodPiece0Jit` holds, `k' < ps.kt jstar`,
`u_{ks k*} - t34 < d.observed(u_{k'}, fbNum k')`, and `0 < p0HRev ps jstar kstar`, deduces one of
the 3 reverse-backlog `p0ExtraEvent` branches (`br : Fin 3`). -/
private theorem piece0_ancient_imp_extra [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (htame : P0Tame ps d)
    (hgood : GoodPiece0Jit ps w la b d) {jstar kstar : Fin ps.K}
    (hH_pos : 0 < p0HRev ps jstar kstar)
    (hnfail : ¬ p0SlotFail ps la b (.arq kstar) d)
    {k' : ℤ} (hk'_lt : k' < ps.kt jstar)
    (hnlost : ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d))
    (hobs_gt : pl.gridTime b (ps.ks kstar) d - t34 m p
      < d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d))
    (hobs_le : d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
      ≤ pl.tCap b d + L) :
    ∃ br : Fin 3, d ∈ p0ExtraEvent ps b jstar kstar br := by
  have hd := hR.regular
  have hsh := hR.shaped
  set uk := pl.gridTime b (ps.ks kstar) d
  set uk' := pl.gridTime b k' d
  set q' := fbNum pl la b k' d
  -- 1. `NoAncientRev` at `k_busy = 0` forces `-(ps.K_prev : ℤ) ≤ k'`.
  have hk'_ge : -(ps.K_prev : ℤ) ≤ k' := by
    by_contra hlt; push Not at hlt
    have hanc := hgood.2.2.2.2.2.2.2.1 k' (by omega) hnlost
    have hks_nn : (0 : ℤ) ≤ ps.ks kstar := by
      have ha := ps.hkt0 ps.hK_pos
      have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ kstar from
        Fin.le_def.2 (Nat.zero_le kstar.1))
      have hc := ps.hkt_le_ks kstar; omega
    have hu0_le : pl.gridTime b (-(0 : ℕ) : ℤ) d ≤ uk := by
      have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := 0) (k₂ := ps.ks kstar) hks_nn).1
      have hnn : 0 ≤ ((ps.ks kstar - 0 : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by rw [sub_zero]; exact_mod_cast hks_nn)
          (mul_nonneg (Real.exp_pos _).le su.htick.le)
      simp only [Nat.cast_zero, neg_zero]; linarith
    linarith
  have hk'_lt_KL : k' < (pl.K_L : ℤ) := by
    have := ps.hkt_le_ks jstar; have := ps.hks_lt_KL jstar; omega
  -- 2. `hp0` at `uk - t34` is 0 (else `p0EpFail (.arq kstar)` via Group 4), so `uk - t34 < rch`.
  have hhp0_zero : backlogM (d.hostPaused m.sender) (uk - t34 m p) = 0 := by
    by_contra hne
    have hpos : 0 < backlogM (d.hostPaused m.sender) (uk - t34 m p) :=
      lt_of_le_of_ne (backlogM_nonneg (hsh.hostPaused_right m.sender) _) (Ne.symm hne)
    have hW_eq : W_cd m p = Real.exp m.clockTolerance * p.retxCooldown + t34 m p := by
      unfold W_cd t34; ring
    have ht34_nn : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])
    refine hnfail (Or.inl ⟨⟨4, by omega⟩, rfl, exists_imp_epIntervalHit
      (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
      (hd.hostPaused_tame m.sender) ⟨uk - t34 m p, ⟨?_, ?_⟩, hpos⟩⟩)
    · have hcd0 := mul_nonneg (Real.exp_pos m.clockTolerance).le su.hcd_pos.le
      simp [p0WinA]; linarith [hW_eq]
    · simp [p0WinB, p0WinA, p0WinW]; linarith [ps.hD_rev_p0]
  have hrch_gt : uk - t34 m p < d.reaches f j m.sender uk' q' := by
    by_contra hle; push Not at hle
    have hm := add_backlogM_mono (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) hle
    have hobs_eq : d.observed f j m.sender uk' q'
        = d.reaches f j m.sender uk' q'
          + backlogM (d.hostPaused m.sender) (d.reaches f j m.sender uk' q') := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    linarith
  -- 3. `lv := d.leaves j uk' ≤ u_{kt j* - 1} + H_hpj =: t1`.
  set t1 := pl.gridTime b (ps.kt jstar - 1) d + ps.H_hpj
  set lv := d.leaves j uk'
  have huk'_le : uk' ≤ pl.gridTime b (ps.kt jstar - 1) d := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k') (k₂ := ps.kt jstar - 1)
      (by omega)).1
    have hnn : 0 ≤ (((ps.kt jstar - 1) - k' : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ps.kt jstar - 1 - k'))
        (mul_nonneg (Real.exp_pos _).le su.htick.le)
    linarith
  have hlv_le : lv ≤ t1 := by
    dsimp only [lv, t1]; unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
    have hm := add_backlogM_mono (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) huk'_le
    linarith [hgood.2.2.2.2.2.2.2.2.2 jstar]
  -- 4. Bound `reaches` via `GoodRevStorm` & `GoodRevPkt` by `lv + lpR + c_ms*ms1 + c_cs*cs + B_st`.
  have hstorm := hgood.2.2.2.2.1
  have hpkt_le : d.pktJitter j m.sender q' ≤ cp.D_pkt_st := hgood.2.2.2.2.2.2.1 k' hk'_ge hk'_lt_KL
  have huPre_le_uk' : pl.gridTime b (-(ps.K_prev : ℤ)) d ≤ uk' := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b hk'_ge).1
    have hnn : 0 ≤ ((k' - -(ps.K_prev : ℤ) : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast sub_nonneg.2 hk'_ge)
        (mul_nonneg (Real.exp_pos _).le su.htick.le)
    linarith
  have hlv_ge : pl.gridTime b (-(ps.K_prev : ℤ)) d ≤ lv :=
    huPre_le_uk'.trans
      (by dsimp only [lv]; unfold Draw.leaves; linarith [backlog_nonneg (d.hostPaused j) uk'])
  set rel := d.released j m.sender uk'
  set arr := d.arrivesAtRx f j m.sender uk' q'
  set rch := d.reaches f j m.sender uk' q'
  have hrel_ge : lv ≤ rel := by
    dsimp only [rel]; unfold Draw.released; linarith [backlog_nonneg (d.linkPaused j m.sender) lv]
  have harr_ge : rel ≤ arr := by
    dsimp only [arr]; unfold Draw.arrivesAtRx
    have h1 : 0 ≤ f.stormCoupling j m.sender * GenerativeWorld.backlog (d.mediumStorm j) lv :=
      mul_nonneg (f.stormCoupling_nonneg j m.sender) (backlog_nonneg _ _)
    have h2 : 0 ≤ f.channelCoupling j m.sender
        * GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk') :=
      mul_nonneg (f.channelCoupling_nonneg j m.sender) (backlog_nonneg _ _)
    have h3 : 0 ≤ d.txJitter j lv := by unfold Draw.txJitter; exact hd.txJitter_nonneg j _
    have h4 : 0 ≤ d.split j m.sender * f.roundTrip j m.sender :=
      mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have h5 : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv then
          f.stormJitterFactor j m.sender else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk') then
          f.channelJitterFactor j m.sender else 0)) * d.jitter j m.sender rel := by
      have ha : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv then
          f.stormJitterFactor j m.sender else 0 := by
        split_ifs <;> [exact f.stormJitterFactor_nonneg j m.sender; exact le_rfl]
      have hb : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk') then
          f.channelJitterFactor j m.sender else 0 := by
        split_ifs <;> [exact f.channelJitterFactor_nonneg j m.sender; exact le_rfl]
      have hown0 : 0 ≤ d.jitter j m.sender rel := by
        unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
      exact mul_nonneg (by linarith) hown0
    have h6 := hd.pktJitter_nonneg j m.sender q'
    change rel ≤ rel + _ + _ + _ + _ + _ + _
    linarith
  have hrch_ge : arr ≤ rch := by
    dsimp only [rch]; unfold Draw.reaches
    have hrx0 : 0 ≤ d.rxJitter m.sender arr := by
      unfold Draw.rxJitter; exact hd.rxJitter_nonneg m.sender _
    linarith
  have hrch_le_L : rch ≤ pl.tCap b d + L := by
    have hobs_ge : rch ≤ d.observed f j m.sender uk' q' := by
      unfold Draw.observed; linarith [backlog_nonneg (d.hostPaused m.sender) rch]
    exact hobs_ge.trans hobs_le
  have htx_le : d.txJitter j lv ≤ cp.D_tx_st :=
    hstorm.1 lv hlv_ge (hrel_ge.trans (harr_ge.trans (hrch_ge.trans hrch_le_L)))
  have hown_le : d.jitter j m.sender rel ≤ cp.D_own_st :=
    hstorm.2.1 rel (hlv_ge.trans hrel_ge) (harr_ge.trans (hrch_ge.trans hrch_le_L))
  have hrx_le : d.rxJitter m.sender arr ≤ cp.D_rx_st :=
    hstorm.2.2 arr (hlv_ge.trans (hrel_ge.trans harr_ge)) (hrch_ge.trans hrch_le_L)
  set cr := d.split j m.sender * f.roundTrip j m.sender
  have hcr_eq : splitPart d j m.sender * f.roundTrip j m.sender = cr := by
    rw [splitPart_eq_split hsh su.hj]
  have hcr_le : cr ≤ f.roundTrip j m.sender := by
    nlinarith [(hd.split_mem j m.sender).2, (f.roundTrip_pos j m.sender).le]
  have hfac_le : (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv then
        f.stormJitterFactor j m.sender else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk') then
        f.channelJitterFactor j m.sender else 0)) * d.jitter j m.sender rel
      ≤ (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender) * cp.D_own_st := by
    have hsj := f.stormJitterFactor_nonneg j m.sender
    have hcj := f.channelJitterFactor_nonneg j m.sender
    have hf1 : (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv then
        f.stormJitterFactor j m.sender else 0) ≤ f.stormJitterFactor j m.sender := by
      split_ifs <;> [exact le_rfl; exact hsj]
    have hf2 : (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk') then
        f.channelJitterFactor j m.sender else 0) ≤ f.channelJitterFactor j m.sender := by
      split_ifs <;> [exact le_rfl; exact hcj]
    have hown0 : 0 ≤ d.jitter j m.sender rel := by
      unfold Draw.jitter; exact hd.jitter_nonneg j m.sender _
    exact mul_le_mul (by linarith) hown_le hown0 (by linarith)
  have hrel_eq : rel = lv + backlogM (d.linkPaused j m.sender) lv := by
    dsimp only [rel]; unfold Draw.released
    rw [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender) (hsh.linkPaused_right j m.sender)]
  have hms_eq : GenerativeWorld.backlog (d.mediumStorm j) lv = backlogM (d.mediumStorm j) lv :=
    backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j) lv
  have hcs_eq : GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk')
      = backlogM d.channelStorm (lv + cr) := by
    unfold Draw.channelTime
    rw [backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right]
  have hrch_ub : rch ≤ lv + backlogM (d.linkPaused j m.sender) lv
      + f.stormCoupling j m.sender * backlogM (d.mediumStorm j) lv
      + f.channelCoupling j m.sender * backlogM d.channelStorm (lv + cr) + cp.B_st := by
    have hdef : rch = rel
        + f.stormCoupling j m.sender * GenerativeWorld.backlog (d.mediumStorm j) lv
        + f.channelCoupling j m.sender
            * GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk')
        + d.txJitter j lv + cr
        + (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm j) lv then
              f.stormJitterFactor j m.sender else 0)
            + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk') then
              f.channelJitterFactor j m.sender else 0)) * d.jitter j m.sender rel
        + d.pktJitter j m.sender q' + d.rxJitter m.sender arr := rfl
    have h1 : f.stormCoupling j m.sender * GenerativeWorld.backlog (d.mediumStorm j) lv
        = f.stormCoupling j m.sender * backlogM (d.mediumStorm j) lv := by rw [hms_eq]
    have h2 : f.channelCoupling j m.sender
          * GenerativeWorld.backlog d.channelStorm (d.channelTime f j uk')
        = f.channelCoupling j m.sender * backlogM d.channelStorm (lv + cr) := by rw [hcs_eq]
    linarith only [hdef, hrel_eq, h1, h2, htx_le, hcr_le, hfac_le, hpkt_le, hrx_le, cp.hB_st_ge]
  -- 5. Combine with `uk - t34 ≥ t1 + p0HRev + B_st` and split across the 3 reverse processes!
  have hgap_uk : ((ps.ks kstar - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickLo
      ≤ uk - pl.gridTime b (ps.kt jstar - 1) d := by
    have hle_k : ps.kt jstar - 1 ≤ ps.ks kstar := by
      by_contra hlt; push Not at hlt
      have hneg : ((ps.ks kstar - (ps.kt jstar - 1) : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast (by omega : ps.ks kstar - (ps.kt jstar - 1) ≤ 0)
      have htk : 0 ≤ pl.tickLo := (mul_pos (Real.exp_pos _) su.htick).le
      have ht34 : 0 ≤ t34 m p := mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])
      have : ((ps.ks kstar - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickLo ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg htk
      unfold p0HRev at hH_pos; linarith [ps.hH_hpj, cp.B_st_nonneg]
    exact (pl.gridTime_diff_bounds su.htick hd b hle_k).1
  set H := p0HRev ps jstar kstar
  set c2 := f.stormCoupling j m.sender
  set c3 := f.channelCoupling j m.sender
  have hsum_gt : H + (t1 - lv)
      < 1 * backlogM (d.linkPaused j m.sender) lv
        + c2 * backlogM (d.mediumStorm j) lv
        + c3 * backlogM d.channelStorm (lv + cr) := by
    have hH_def : H = ((ps.ks kstar - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickLo
      - t34 m p - ps.H_hpj - cp.B_st := rfl
    linarith only [hrch_gt, hrch_ub, hgap_uk, hH_def]
  have hsplit : (ps.α₁ * H + ps.β₁ * (t1 - lv) < 1 * backlogM (d.linkPaused j m.sender) lv)
      ∨ (0 < c2 ∧ ps.α₂ * H + ps.β₂ * (t1 - lv) < c2 * backlogM (d.mediumStorm j) lv)
      ∨ (0 < c3 ∧ ps.α₃ * H + ps.β₃ * (t1 - lv) < c3 * backlogM d.channelStorm (lv + cr)) := by
    by_contra hno; push Not at hno
    obtain ⟨h1, h2, h3⟩ := hno
    have h2' : c2 * backlogM (d.mediumStorm j) lv
        ≤ (if 0 < c2 then ps.α₂ else 0) * H + (if 0 < c2 then ps.β₂ else 0) * (t1 - lv) := by
      by_cases hc : 0 < c2
      · rw [ite_eq_left hc, ite_eq_left hc]; exact h2 hc
      · rw [ite_eq_right hc, ite_eq_right hc, zero_mul, zero_mul, add_zero,
          le_antisymm (not_lt.1 hc) (f.stormCoupling_nonneg j m.sender), zero_mul]
    have h3' : c3 * backlogM d.channelStorm (lv + cr)
        ≤ (if 0 < c3 then ps.α₃ else 0) * H + (if 0 < c3 then ps.β₃ else 0) * (t1 - lv) := by
      by_cases hc : 0 < c3
      · rw [ite_eq_left hc, ite_eq_left hc]; exact h3 hc
      · rw [ite_eq_right hc, ite_eq_right hc, zero_mul, zero_mul, add_zero,
          le_antisymm (not_lt.1 hc) (f.channelCoupling_nonneg j m.sender), zero_mul]
    have hα : ps.α₁ * H + (if 0 < c2 then ps.α₂ else 0) * H + (if 0 < c3 then ps.α₃ else 0) * H
        = H := by
      have : ps.α₁ * H + (if 0 < c2 then ps.α₂ else 0) * H + (if 0 < c3 then ps.α₃ else 0) * H
          = (ps.α₁ + (if 0 < c2 then ps.α₂ else 0) + (if 0 < c3 then ps.α₃ else 0)) * H := by ring
      rw [this, ps.hα_sum, one_mul]
    have hβ : ps.β₁ * (t1 - lv) + (if 0 < c2 then ps.β₂ else 0) * (t1 - lv)
        + (if 0 < c3 then ps.β₃ else 0) * (t1 - lv) = t1 - lv := by
      have : ps.β₁ * (t1 - lv) + (if 0 < c2 then ps.β₂ else 0) * (t1 - lv)
          + (if 0 < c3 then ps.β₃ else 0) * (t1 - lv)
          = (ps.β₁ + (if 0 < c2 then ps.β₂ else 0) + (if 0 < c3 then ps.β₃ else 0))
            * (t1 - lv) := by ring
      rw [this, ps.hβ_sum, one_mul]
    linarith only [hsum_gt, h1, h2', h3', hα, hβ]
  rcases hsplit with h1 | ⟨hc2, h2⟩ | ⟨hc3, h3⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    obtain ⟨_, hle, hgt⟩ := backlogM_past_gt_imp_scaled (hsh.linkPaused_monotone j m.sender)
      (hsh.linkPaused_right j m.sender) (hd.linkPaused_tame j m.sender) hlv_le
      (mul_nonneg ps.hα₁ hH_pos.le) ps.hβ₁ zero_le_one h1
    unfold p0ExtraEvent p0RevParams p0RevGroup p0RevTf; dsimp only
    rw [ite_eq_left ⟨zero_lt_one, hH_pos⟩]
    by_cases hcb : (1 : ℝ) ≤ ps.β₁
    · rw [ite_eq_left hcb]
      simpa only [Set.mem_ofPred_eq, wifiGroupPaths, OfNat.zero_ne_ofNat, ↓reduceIte,
        add_zero] using hle hcb
    · rw [ite_eq_right hcb]
      simpa only [Set.mem_ofPred_eq, wifiGroupPaths, OfNat.zero_ne_ofNat, ↓reduceIte,
        add_zero] using hgt (not_le.1 hcb) (htame.lpR_sc (not_le.1 hcb))
  · refine ⟨⟨1, by omega⟩, ?_⟩
    obtain ⟨_, hle, hgt⟩ := backlogM_past_gt_imp_scaled (hsh.mediumStorm_monotone j)
      (hsh.mediumStorm_right j) htame.ms1 hlv_le
      (mul_nonneg ps.hα₂ hH_pos.le) (ps.hβ₂_pos hc2) hc2.le h2
    unfold p0ExtraEvent p0RevParams p0RevGroup p0RevTf; dsimp only
    rw [ite_eq_left ⟨hc2, hH_pos⟩]
    by_cases hcb : c2 ≤ ps.β₂
    · rw [ite_eq_left hcb]
      simpa only [Set.mem_ofPred_eq, wifiGroupPaths, OfNat.one_ne_ofNat, ↓reduceIte,
        add_zero] using hle hcb
    · rw [ite_eq_right hcb]
      simpa only [Set.mem_ofPred_eq, wifiGroupPaths, OfNat.one_ne_ofNat, ↓reduceIte,
        add_zero] using hgt (not_le.1 hcb) (htame.ms1_sc (not_le.1 hcb))
  · refine ⟨⟨2, by omega⟩, ?_⟩
    have hlv_cr : lv + cr ≤ t1 + cr := by linarith
    have hsub_eq : (t1 + cr) - (lv + cr) = t1 - lv := by ring
    obtain ⟨_, hle, hgt⟩ := backlogM_past_gt_imp_scaled hsh.channelStorm_monotone
      hsh.channelStorm_right htame.cs hlv_cr
      (mul_nonneg ps.hα₃ hH_pos.le) (ps.hβ₃_pos hc3) hc3.le (hsub_eq.symm ▸ h3)
    unfold p0ExtraEvent p0RevParams p0RevGroup p0RevTf; dsimp only
    rw [ite_eq_left ⟨hc3, hH_pos⟩]
    by_cases hcb : c3 ≤ ps.β₃
    · rw [ite_eq_left hcb]
      simpa only [Set.mem_ofPred_eq, wifiGroupPaths, ↓reduceIte, hcr_eq] using hle hcb
    · rw [ite_eq_right hcb]
      simpa only [Set.mem_ofPred_eq, wifiGroupPaths, ↓reduceIte, hcr_eq] using
        hgt (not_le.1 hcb) (htame.cs_sc (not_le.1 hcb))

/-- **Deterministic Piece-0 `j* - k*` Dichotomy (`piece0_jstar_kstar_decomp`):**
under `¬ blockHeldAt b (tCap b + L)`, `(QAlive z_0).card < p.arqBatchCap`, `GoodPiece0Jit`,
and `backlogM hp0 (cap(b) + τ_can) ≤ H_hp0_b`, proves that EITHER `B0Del`, OR `BranchA`
(`b0` + all triggers fail), OR `∃ j*, BranchB0 j*` (`b0` + `r_0..r_{j*-1}`
+ `u_{ks j*}..u_{ks (K-1)}`), OR `∃ j* ≤ k*`, (`b0` + `r_0..r_{j*-1}`
+ `u_{ks (k*+1)}..u_{ks (K-1)}` AND if `0 < p0HRev j* k*` then one of the 3 `p0ExtraEvent`
reverse-backlog branches holds). -/
theorem piece0_jstar_kstar_decomp [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame : P0Tame ps d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
      (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hQ_lt : (QAlive pl w la b d (pl.z0 b d)).card < p.arqBatchCap)
    (hgood : GoodPiece0Jit ps w la b d)
    {H_hp0_b : ℝ}
    (hhp0_b : backlogM (d.hostPaused m.sender)
      (d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can) ≤ H_hp0_b)
    (hH_hp0_cap : pl.τ_can + H_hp0_b < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo)
    (hH_hp0_ks0 : pl.τ_can + H_hp0_b
      < ((ps.ks ⟨0, ps.hK_pos⟩ + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig - t34 m p) :
    (CanSend (ToldConfig.ofTold m) p w la j b
        ∧ ¬ d.lost f m.sender j (w.source.handed b) (handoverNumber f p la j b d)
        ∧ pl.tCap b d + L
            < d.observed f m.sender j (w.source.handed b) (handoverNumber f p la j b d))
      ∨ (p0SlotFail ps la b .b0 d ∧ ∀ i : Fin ps.K, p0SlotFail ps la b (.trig i) d)
      ∨ (∃ jstar : Fin ps.K, p0SlotFail ps la b .b0 d
          ∧ (∀ i : Fin ps.K, i < jstar → p0SlotFail ps la b (.trig i) d)
          ∧ (∀ i : Fin ps.K, jstar ≤ i → p0SlotFail ps la b (.arq i) d))
      ∨ (∃ jstar kstar : Fin ps.K, jstar ≤ kstar
          ∧ p0SlotFail ps la b .b0 d
          ∧ (∀ i : Fin ps.K, i < jstar → p0SlotFail ps la b (.trig i) d)
          ∧ (∀ i : Fin ps.K, kstar < i → p0SlotFail ps la b (.arq i) d)
          ∧ (0 < p0HRev ps jstar kstar → ∃ br : Fin 3, d ∈ p0ExtraEvent ps b jstar kstar br)) := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hks_str := ps_ks_strictMono ps su.htick su.hcd_pos
  -- Step 0: Check `B0Del`!
  by_cases hb0_ok : CanSend cfg p w la j b
      ∧ ¬ d.lost f m.sender j (w.source.handed b) (handoverNumber f p la j b d)
  · left; refine ⟨hb0_ok.1, hb0_ok.2, ?_⟩
    by_contra hle; push Not at hle
    obtain ⟨n_s, l_s, _, _, _, _, -, hget_s, ht_s, hnum_s⟩ :=
      handoverNumber_spec_cs hR su.hj_rem hb0_ok.1
    have hdel : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
        (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
        = some (d.observed f m.sender j (w.source.handed b) (handoverNumber f p la j b d)) := by
      rw [ht_s, hR.deliver]
      have : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
          = handoverNumber f p la j b d := hnum_s.symm
      rw [this]; unfold Draw.delivery; simp only [hb0_ok.2, ↓reduceIte]
    exact hnot_held (blockHeldAt_of_sendsAt_fec hR hget_s hdel hle)
  -- Otherwise `¬ CanSend b ∨ d.lost b`, so `p0SlotFail .b0` holds!
  have hb0_fail : p0SlotFail ps la b .b0 d := by
    have hcap_le_rd : d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ readyAtM f b d := by
      have h0 := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
      rw [sub_self, mul_zero, add_zero] at h0; exact h0
    by_cases hfep : FwdEpFree f j d (readyAtM f b d)
    · have hhand_eq : w.source.handed b = readyAtM f b d := by
        rw [handed_eq_handedAtM hB su.hex hd hsh b]
        change readyAtM f b d + backlogM (d.hostPaused m.sender) (readyAtM f b d) = readyAtM f b d
        rw [hfep.1, add_zero]
      have hkept : w.source.kept b = true := by
        rw [hB.toDevices.capture_kept b, hB.toDevices.capture_first,
          devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
        have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
        have h1 : (b + 1) * m.devBlockSize none - 1
            < (b + m.captureBuffer) * m.devBlockSize none := by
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
        have hrd_le : readyAtM f b d
            ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can := by
          have := hgood.2.1; rwa [Draw.captureAtM_eq hd] at this
        unfold Draw.captureAt at *; linarith [cp.hτ_lt_capBuf]
      have hcan : CanSend cfg p w la j b :=
        canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept su.hmsg_fr su.hfr_fr su.hN_fr
      have hlost : d.lost f m.sender j (w.source.handed b) (handoverNumber f p la j b d) := by
        by_contra hnl; exact hb0_ok ⟨hcan, hnl⟩
      rw [hhand_eq] at hlost
      have hdrop : d.dropped m.sender j (handoverNumber f p la j b d) = true :=
        (fwd_clean_delivery hsh hfep (handoverNumber f p la j b d)).2.2.1.1 hlost
      obtain ⟨n_s, l_s, _, _, _, _, hfat, _, _, _⟩ := handoverNumber_spec_cs hR su.hj_rem hcan
      exact Or.inr ⟨.b0, Finset.mem_singleton_self _, handoverOfMessage_sentIn (sOf := fun _ => b)
        measurable_const (fun _ _ => rfl) hfat (Or.inl hdrop)⟩
    · exact Or.inl (not_fwdEpFree_imp_p0EpFail ps b .b0 hd hsh htame
        (by simp [p0WinA, Draw.captureAtM_eq hd]; exact hcap_le_rd)
        (by simp [p0WinB, p0WinA, p0WinW]; exact hgood.2.1) hfep)
  -- Step 1: Establish `w.source.brings b ≠ []` and `w.source.handed b < u_{ks 0} - t34`.
  have hhand_b_ub : w.source.handed b
      ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can + H_hp0_b := by
    rw [handed_eq_handedAtM hB su.hex hd hsh b]
    have hm := add_backlogM_mono (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)
      hgood.2.1
    rw [Draw.captureAtM_eq hd] at hm hhp0_b
    change readyAtM f b d + backlogM (d.hostPaused m.sender) (readyAtM f b d) ≤ _
    linarith
  have hkept_b : w.source.brings b ≠ [] := by
    have hk : w.source.kept b = true := by
      rw [hB.toDevices.capture_kept b, hB.toDevices.capture_first,
        devices_capture_eq_captureAt hB.toDevices hd]
      have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
      have h1 : (b + 1) * m.devBlockSize none - 1
          < (b + m.captureBuffer) * m.devBlockSize none := by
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
      unfold Draw.captureAt at *; linarith
    have hmem : w.source.first b ∈ w.source.block b := by
      unfold CaptureDevice.block; rw [List.mem_range'_1]
      have := w.source.first_strictMono (Nat.lt_add_one b); omega
    simp [CaptureDevice.brings, hk]; exact List.ne_nil_of_mem hmem
  have hhand_lt_ks : ∀ i : Fin ps.K, w.source.handed b < pl.gridTime b (ps.ks i) d - t34 m p := by
    intro i
    have hsm : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hu_m1_gt : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
        < pl.gridTime b (-1) d := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      refine hsm.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
      rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
      set q0 := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
      have h1 : q0 < (⌊q0⌋ : ℝ) + 1 := Int.lt_floor_add_one q0
      have h2 : (⌊q0⌋ : ℝ) + 1 = (((⌊q0⌋ + 2 + (-1 : ℤ) : ℤ) : ℝ)) := by push_cast; ring
      rw [← h2]; exact (div_lt_iff₀ su.htick).1 h1
    have hks0_le : ps.ks ⟨0, ps.hK_pos⟩ ≤ ps.ks i :=
      hks_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from Fin.le_def.2 (Nat.zero_le i.1))
    have hle_m1 : (-1 : ℤ) ≤ ps.ks ⟨0, ps.hK_pos⟩ := by
      have := ps.hkt0 ps.hK_pos; have := ps.hkt_le_ks ⟨0, ps.hK_pos⟩; omega
    have hd1 := (pl.gridTime_diff_bounds su.htick hd b hle_m1).1
    have hcast : ((ps.ks ⟨0, ps.hK_pos⟩ - (-1 : ℤ) : ℤ) : ℝ)
        = ((ps.ks ⟨0, ps.hK_pos⟩ + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast] at hd1
    have hd2 := (pl.gridTime_diff_bounds su.htick hd b hks0_le).1
    have hnn2 : 0 ≤ ((ps.ks i - ps.ks ⟨0, ps.hK_pos⟩ : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast sub_nonneg.2 hks0_le)
        (mul_nonneg (Real.exp_pos _).le su.htick.le)
    have hcap_ge : d.captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.blkLo
        ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
      have hbs := m.devBlockSize_pos none
      have hle_n : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
        have : (b + 2) * m.devBlockSize none
            = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
        omega
      have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le)).1
      have hgap : (m.devBlockSize none : ℝ) / m.rate
          ≤ (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
            - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
        rw [← sub_div, ← Nat.cast_sub hle_n]
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
        have : (b + 2) * m.devBlockSize none
            = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
        omega
      have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
      unfold Draw.captureAt at hdev ⊢; unfold WifiArqPlan.blkLo; linarith
    linarith
  -- Step 2: Helper showing any failed trigger `rTrig i` implies `p0SlotFail (.trig i)`.
  have htrig_fail_imp : ∀ i : Fin ps.K,
      (¬ CanSend cfg p w la j (rTrig pl b ps.kt i.1 d)
        ∨ d.lost f m.sender j (w.source.handed (rTrig pl b ps.kt i.1 d))
            (handoverNumber f p la j (rTrig pl b ps.kt i.1 d) d)
        ∨ pl.gridTime b (ps.kt i) d
            ≤ d.observed f m.sender j (w.source.handed (rTrig pl b ps.kt i.1 d))
                (handoverNumber f p la j (rTrig pl b ps.kt i.1 d) d)) →
      p0SlotFail ps la b (.trig i) d := by
    intro i hfail
    set s := rTrig pl b ps.kt i.1 d
    have hs_eq : s = pl.sTrig b (ps.kt i) d := rTrig_eq_sTrig_of_regular pl su.htick b ps.kt
      (fun h => by linarith [ps.hkt0 h]) ps.hkt_str hd i.2
    have hkt_ge : (-1 : ℤ) ≤ ps.kt i := by
      have ha := ps.hkt0 ps.hK_pos
      have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from
        Fin.le_def.2 (Nat.zero_le i.1))
      omega
    have hbc_ge : 1 ≤ blockCountAtM f d (pl.gridTime b (ps.kt i) d - pl.D_trig) := by
      have := (sTrig_gt_b_of_ge_neg_one pl su.htick (b := b) hd hkt_ge).1; omega
    have hcap_le_t : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
        ≤ pl.gridTime b (ps.kt i) d - pl.D_trig := by
      rw [hs_eq]; exact (blockCountAtM_pred_bounds hd hbc_ge).1
    have htcap_le_s : pl.tCap b d ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) := by
      unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
      have hsm_d : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      refine hsm_d.le_iff_le.1 ?_; rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      have hbs := m.devBlockSize_pos none
      have hgt : b < s := rTrig_gt_b pl b ps.kt i.1 d
      have hle_n : b * m.devBlockSize none ≤ (s + 1) * m.devBlockSize none - 1 := by
        have : b * m.devBlockSize none + m.devBlockSize none ≤ (s + 1) * m.devBlockSize none := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le]
    have hdead_le : d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
        ≤ pl.gridTime b (ps.kt i) d := by
      linarith [ps.htrig_jit_fit, ps.hD_txF, ps.hD_ownF, ps.hD_rxj, ps.hD_pkt_cp,
        (f.roundTrip_pos m.sender j).le]
    have hukt_le_L : pl.gridTime b (ps.kt i) d ≤ pl.tCap b d + L := by
      have hfit := gridTime_post_fit pl su.htick (b := b) hd
        (lt_of_le_of_lt (ps.hkt_le_ks i) (ps.hks_lt_KL i))
      linarith [pl.hD_rev, (f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
    rcases block_fail_cases cp hB su.hex su.hnodup hR su.hmsg_fr su.hfr_fr su.hN_fr
      htcap_le_s hdead_le hfail with hdev | ⟨h1, h2, hfep⟩ | ⟨t, ht1, ht2, hhp1⟩ | hdj
    · exfalso
      have hgood_i := hgood.2.2.1 i; rw [Draw.captureAtM_eq hd] at hgood_i; linarith
    · exact Or.inl (not_fwdEpFree_imp_p0EpFail ps b (.trig i) hd hsh htame
        (by simp [p0WinA, Draw.captureAtM_eq hd]; exact h1)
        (by simp [p0WinB, p0WinA, p0WinW, Draw.captureAtM_eq hd]; exact h2) hfep)
    · exact Or.inl ⟨⟨5, by omega⟩, rfl, exists_imp_epIntervalHit (hsh.hostPaused_monotone j)
        (hsh.hostPaused_right j) (hd.hostPaused_tame j)
        ⟨t, ⟨by simp [p0WinA]; linarith, by simp [p0WinB, p0WinA, p0WinW]; linarith⟩, hhp1⟩⟩
    · -- Drop or large `pktJitter`!
      have hbad_s : d.dropped m.sender j (handoverNumber f p la j s d) = true
          ∨ ps.D_pkt_cp < d.pktJitter m.sender j (handoverNumber f p la j s d) := by
        rcases hdj with hdrop | ⟨t_tx, t_own, t_rx, h1, h2, h3, h4, h5, h6, hsum⟩
        · exact Or.inl hdrop
        · right
          have htx := (hgood.2.2.2.1 t_tx h1 (h2.trans hukt_le_L)).1
          have hown := (hgood.2.2.2.1 t_own h3 (h4.trans hukt_le_L)).2.1
          have hrx := (hgood.2.2.2.1 t_rx h5 (h6.trans hukt_le_L)).2.2
          have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
            nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
          linarith [ps.htrig_jit_fit]
      -- Note: if `¬ CanSend s`, then `FwdEpFree` must have failed (handled in `block_fail_cases`),
      -- so wait: `block_fail_cases` ONLY reaches branch 4 when `CanSend s` holds!
      by_cases hcan_s : CanSend cfg p w la j s
      · obtain ⟨n_s, l_s, _, _, _, _, hfat, _, _, _⟩ := handoverNumber_spec_cs hR su.hj_rem hcan_s
        exact Or.inr ⟨.trig i, Finset.mem_singleton_self _,
          handoverOfMessage_sentIn (sOf := rTrig pl b ps.kt i.1)
            (measurable_rTrig pl b ps.kt i.1) (rTrig_maskDraw pl b ps.kt i.1) hfat hbad_s⟩
      · -- If `¬ CanSend s`, then `FwdEpFree` fails at `readyAtM f s d` (same as `b0`)!
        have hfep_s : ¬ FwdEpFree f j d (readyAtM f s d) := by
          intro hfep
          have hhand_eq : w.source.handed s = readyAtM f s d := by
            rw [handed_eq_handedAtM hB su.hex hd hsh s]
            change readyAtM f s d + backlogM (d.hostPaused m.sender) (readyAtM f s d)
              = readyAtM f s d
            rw [hfep.1, add_zero]
          have hkept : w.source.kept s = true := by
            rw [hB.toDevices.capture_kept s, hB.toDevices.capture_first,
              devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
            have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
            have h1 : (s + 1) * m.devBlockSize none - 1
                < (s + m.captureBuffer) * m.devBlockSize none := by
              have : (s + 1) * m.devBlockSize none ≤ (s + m.captureBuffer) * m.devBlockSize none :=
                Nat.mul_le_mul_right _ (by omega)
              have hpos : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s) hbs
              omega
            have hdev_diff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
              (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
            have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
                ≤ (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
                  - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
              rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
              refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
              have hmul : (m.captureBuffer - 1) * m.devBlockSize none
                  = (s + m.captureBuffer) * m.devBlockSize none
                    - (s + 1) * m.devBlockSize none := by
                rw [← Nat.sub_mul]; congr 1; omega
              omega
            have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
            have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
                = Real.exp (-m.clockTolerance)
                  * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
              unfold WifiArqPlan.blkLo; ring
            have hrd_le := hgood.2.2.1 i; rw [Draw.captureAtM_eq hd] at hrd_le
            unfold Draw.captureAt at *; linarith [cp.hτ_lt_capBuf]
          exact hcan_s (canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept
            su.hmsg_fr su.hfr_fr su.hN_fr)
        have hcap_le_rd : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d := by
          have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
          rw [sub_self, mul_zero, add_zero] at h0; exact h0
        exact Or.inl (not_fwdEpFree_imp_p0EpFail ps b (.trig i) hd hsh htame
          (by simp [p0WinA, Draw.captureAtM_eq hd]; exact hcap_le_rd)
          (by simp [p0WinB, p0WinA, p0WinW]; exact hgood.2.2.1 i) hfep_s)
  -- Step 3: Split on whether ANY trigger succeeds!
  let TrigOk : Fin ps.K → Prop := fun i =>
    CanSend cfg p w la j (rTrig pl b ps.kt i.1 d)
      ∧ ¬ d.lost f m.sender j (w.source.handed (rTrig pl b ps.kt i.1 d))
          (handoverNumber f p la j (rTrig pl b ps.kt i.1 d) d)
      ∧ d.observed f m.sender j (w.source.handed (rTrig pl b ps.kt i.1 d))
          (handoverNumber f p la j (rTrig pl b ps.kt i.1 d) d)
        < pl.gridTime b (ps.kt i) d
  by_cases hex_tr : ∃ i : Fin ps.K, TrigOk i
  · -- Pick the LEAST `jstar` with `TrigOk jstar`!
    classical
    let S_tr : Finset (Fin ps.K) := Finset.univ.filter TrigOk
    have hSne : S_tr.Nonempty := by
      obtain ⟨i, hi⟩ := hex_tr; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    let jstar := S_tr.min' hSne
    have hjstar_ok : TrigOk jstar := (Finset.mem_filter.1 (Finset.min'_mem S_tr hSne)).2
    have hpre_tr : ∀ i : Fin ps.K, i < jstar → p0SlotFail ps la b (.trig i) d := by
      intro i hlt
      have hnot_ok : ¬ TrigOk i := fun hok =>
        not_le.2 hlt (Finset.min'_le S_tr i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hok⟩))
      refine htrig_fail_imp i ?_
      dsimp only [TrigOk] at hnot_ok; push Not at hnot_ok
      by_cases h1 : CanSend cfg p w la j (rTrig pl b ps.kt i.1 d)
      · by_cases h2 : d.lost f m.sender j (w.source.handed (rTrig pl b ps.kt i.1 d))
            (handoverNumber f p la j (rTrig pl b ps.kt i.1 d) d)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hnot_ok h1 h2))
      · exact Or.inl h1
    -- Step 4: Split on whether ALL `i ≥ jstar` satisfy `p0SlotFail (.arq i)`!
    by_cases hall_arq : ∀ i : Fin ps.K, jstar ≤ i → p0SlotFail ps la b (.arq i) d
    · exact Or.inr (Or.inr (Or.inl ⟨jstar, hb0_fail, hpre_tr, hall_arq⟩))
    · -- Pick the LARGEST `kstar ≥ jstar` with `¬ p0SlotFail (.arq kstar)`!
      let S_nf : Finset (Fin ps.K) :=
        Finset.univ.filter fun i => jstar ≤ i ∧ ¬ p0SlotFail ps la b (.arq i) d
      have hnf_ne : S_nf.Nonempty := by
        push Not at hall_arq; obtain ⟨i, h1, h2⟩ := hall_arq
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h1, h2⟩⟩
      let kstar := S_nf.max' hnf_ne
      obtain ⟨hjk, hnf_k⟩ := (Finset.mem_filter.1 (Finset.max'_mem S_nf hnf_ne)).2
      have hpost_arq : ∀ i : Fin ps.K, kstar < i → p0SlotFail ps la b (.arq i) d := by
        intro i hlt
        by_contra hnf_i
        have hmem : i ∈ S_nf := Finset.mem_filter.2 ⟨Finset.mem_univ i, hjk.trans hlt.le, hnf_i⟩
        exact not_le.2 hlt (Finset.le_max' S_nf i hmem)
      right; right; right
      refine ⟨jstar, kstar, hjk, hb0_fail, hpre_tr, hpost_arq, fun hH_pos => ?_⟩
      -- Emit feedback at `ks kstar` arriving at `m_k` in `[u_{ks k*}, u_{ks k*} + D_rev_p0]`.
      obtain ⟨n_fb, m_k, ep, miss, stats, cs, br, stp, hfb_t, hat_mk, hmk_lo, hmk_hi, hmiss_eq,
        hb_miss⟩ := piece0_arq_emits_feedback ps su hR htame hnot_held hgood hjk
          hjstar_ok.1 hjstar_ok.2.1 hjstar_ok.2.2 hnf_k
      -- `m_k` CANNOT be paced, otherwise `piece0_paced_fb_imp_arqFail` contradicts `hnf_k`!
      have hks_nn : 0 ≤ ps.ks kstar := by
        have ha := ps.hkt0 ps.hK_pos
        have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ kstar from
          Fin.le_def.2 (Nat.zero_le kstar.1))
        have hc := ps.hkt_le_ks kstar; omega
      have hmono_clk : ∀ n' ≤ m_k, (w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la n')
          ≤ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k) :=
        fun n' hn' => (w.clock cfg.sender).strictMono.monotone
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn')
      rcases exists_paced_retx_in_window cfg p w la j m_k hmono_clk with hpaced_mk |
          ⟨n', hn'_lt, ep', miss', stats', cs', br', stp', hat_n', hwin_lo, hwin_hi, hpaced_n'⟩
      · exfalso
        have ht34_pos : 0 < t34 m p := mul_pos (Real.exp_pos _) (by linarith [su.htick])
        have hread_mk : (w.clock m.sender).read (pl.gridTime b (ps.ks kstar) d) - 3 * p.tick / 4
            < (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k) := by
          have := (w.clock m.sender).strictMono.monotone hmk_lo
          linarith [su.htick]
        exact hnf_k (piece0_paced_fb_imp_arqFail ps su hB hR htame hnot_held hkept_b hQ_lt hgood
          (hhand_lt_ks kstar) hks_nn hfb_t hmk_lo (by linarith) hmk_hi hread_mk hmiss_eq hb_miss
          hat_mk hpaced_mk)
      · -- Trace earlier paced feedback `n' < m_k` back to its receiver grid offset `k'`!
        have hcs : cfg.sender = m.sender := rfl
        rw [hcs] at hwin_lo hwin_hi hat_n'
        have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
          ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
        obtain ⟨n_fb', -, l_fb', hat_fb', hget_fb', hmiss_fb', hdel_fb'⟩ :=
          feedback_received_imp_timer_sent cfg p w la su.hj hat_n'
        obtain ⟨z', hz'_read⟩ := timer_reading_grid hsurj su.htick hat_fb'
        let k' : ℤ := z' - pl.z0 b d
        have hz'_eq : pl.z0 b d + k' = z' := by dsimp only [k']; ring
        have ht_fb' : (adaptiveCodedSolution cfg p).eventTime w la n_fb' = pl.gridTime b k' d := by
          refine (w.clock j).strictMono.injective ?_
          rw [hz'_read, hR.clock]; unfold WifiArqPlan.gridTime
          rw [Draw.timeOfM_eq hd, hd.reading_timeOf, hz'_eq]
        have hnum_fb' : fbNum pl la b k' d
            = numberAt (adaptiveCodedSolution cfg p) w la j m.sender n_fb' l_fb' := by
          have hread_k' : (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n_fb')
              = ((pl.z0 b d + k' : ℤ) : ℝ) * p.tick := by rw [hz'_read, hz'_eq]
          exact (gridFbRule_firstAt hR su.htick su.hj ((pl.measurable_z0 b).add_const k')
            (fun c' d' => by simp [pl.z0_maskDraw]) hget_fb' hread_k').2
        have hnlost_k' : ¬ d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
            ∧ (adaptiveCodedSolution cfg p).eventTime w la n'
                = d.observed f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d) := by
          have hdel' := hdel_fb'
          rw [hcs, ht_fb', hR.deliver, ← hnum_fb'] at hdel'
          unfold Draw.delivery at hdel'
          by_cases hl : d.lost f j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          · simp only [hl, ↓reduceIte] at hdel'; cases hdel'
          · simp only [hl, ↓reduceIte] at hdel'; exact ⟨hl, (Option.some.inj hdel').symm⟩
        have hdt_n' : (adaptiveCodedSolution cfg p).eventTime w la m_k
            - (adaptiveCodedSolution cfg p).eventTime w la n' < t34 m p := by
          have ht := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'_lt.le
          have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender ht).1
          rw [← hR.clock, ← hR.clock] at hclk
          have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
          rw [← mul_assoc, hexp, one_mul] at h1
          have h2 := mul_lt_mul_of_pos_left (show (w.clock m.sender).read
                ((adaptiveCodedSolution cfg p).eventTime w la m_k)
              - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n')
              < 3 * p.tick / 4 by linarith) (Real.exp_pos m.clockTolerance)
          unfold t34; linarith
        have hn'_lo : pl.gridTime b (ps.ks kstar) d - t34 m p
            < (adaptiveCodedSolution cfg p).eventTime w la n' := by linarith
        have hn'_hi : (adaptiveCodedSolution cfg p).eventTime w la n'
            ≤ pl.gridTime b (ps.ks kstar) d + ps.D_rev_p0 :=
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'_lt.le).trans hmk_hi
        have hn'_ge_fb : pl.gridTime b k' d ≤ (adaptiveCodedSolution cfg p).eventTime w la n' := by
          rw [hnlost_k'.2]
          have hobs_ge := observed_ge_split hd j m.sender (pl.gridTime b k' d) (fbNum pl la b k' d)
          have hsp := mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
          linarith
        have hmk_le_L : pl.gridTime b (ps.ks kstar) d + ps.D_rev_p0 ≤ pl.tCap b d + L := by
          have hsm : StrictMono (d.reading f j) := fun a c hac => by
            have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
            linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
          have hu_m2_le : pl.gridTime b (-2) d
              ≤ d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
            unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
            refine hsm.le_iff_le.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
            rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
            set q := d.reading f j
              (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
            have h1 : (((⌊q⌋ + 2 + (-2 : ℤ) : ℤ) : ℝ)) = (⌊q⌋ : ℝ) := by push_cast; ring
            rw [h1]; exact (le_div_iff₀ su.htick).1 (Int.floor_le q)
          have hdiff := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -2) (k₂ := ps.ks kstar)
            (by omega)).2
          have hcast2 : ((ps.ks kstar - (-2 : ℤ) : ℤ) : ℝ) = ((ps.ks kstar + 2 : ℤ) : ℝ) := by
            push_cast; ring
          rw [hcast2] at hdiff
          have hcap3 : d.captureAt f ((b + 2) * m.devBlockSize none) - pl.tCap b d
              ≤ Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate) := by
            unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
            have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
              (div_le_div_of_nonneg_right (Nat.cast_le.2
                (Nat.mul_le_mul_right (m.devBlockSize none) (by omega : b ≤ b + 2)))
                m.rate_pos.le)).2
            have hgap : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
                - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
                ≤ (((3 : ℕ) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
              rw [← sub_div]; refine div_le_div_of_nonneg_right ?_ m.rate_pos.le
              push_cast; nlinarith [m.devBlockSize_pos none]
            have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
            unfold Draw.captureAt at hdev ⊢; linarith
          have hrtt0 := (f.roundTrip_pos m.sender j).le
          linarith [ps.hks_last_fit kstar, pl.hD_red_b, pl.hD_hpj_b]
        by_cases hk'_ge_kt : ps.kt jstar ≤ k'
        · -- `k' ≥ kt j*` → `b ∈ miss'` at `n'`, contradicting `hnf_k`!
          exfalso
          have hkt_le_k' : pl.gridTime b (ps.kt jstar) d ≤ pl.gridTime b k' d := by
            have h1 := (pl.gridTime_diff_bounds su.htick hd b hk'_ge_kt).1
            have hnn : 0 ≤ ((k' - ps.kt jstar : ℤ) : ℝ) * pl.tickLo :=
              mul_nonneg (by exact_mod_cast sub_nonneg.2 hk'_ge_kt)
                (mul_nonneg (Real.exp_pos _).le su.htick.le)
            linarith
          have hb_miss' : b ∈ miss' := by
            rw [hmiss_fb']
            exact trigger_arrived_imp_mem_missing pl su.hj su.hj_rem hR hnot_held
              (rTrig_gt_b pl b ps.kt jstar.1 d)
              (ht_fb'.symm ▸ (hn'_ge_fb.trans (hn'_hi.trans hmk_le_L)))
              hjstar_ok.1 hjstar_ok.2.1 (ht_fb'.symm ▸ lt_of_lt_of_le hjstar_ok.2.2 hkt_le_k')
          have hk'_nn : 0 ≤ k' := by
            have ha := ps.hkt0 ps.hK_pos
            have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ jstar from
              Fin.le_def.2 (Nat.zero_le jstar.1))
            omega
          have hread_n' : (w.clock m.sender).read (pl.gridTime b (ps.ks kstar) d) - 3 * p.tick / 4
              < (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n') := by
            have h1 : (w.clock m.sender).read (pl.gridTime b (ps.ks kstar) d)
                ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m_k) :=
              (w.clock m.sender).strictMono.monotone hmk_lo
            linarith
          exact hnf_k (piece0_paced_fb_imp_arqFail ps su hB hR htame hnot_held hkept_b hQ_lt hgood
            (hhand_lt_ks kstar) hk'_nn ht_fb' hn'_ge_fb hn'_lo hn'_hi hread_n' hmiss_fb' hb_miss'
            hat_n' hpaced_n')
        · -- `k' < kt j*` → apply `piece0_ancient_imp_extra`!
          exact piece0_ancient_imp_extra ps su hR htame hgood hH_pos hnf_k (not_le.1 hk'_ge_kt)
            hnlost_k'.1 (hnlost_k'.2 ▸ hn'_lo) ((hnlost_k'.2 ▸ hn'_hi).trans hmk_le_L)
  · -- No trigger succeeded → `BranchA`!
    right; left
    refine ⟨hb0_fail, fun i => htrig_fail_imp i ?_⟩
    have hnot_ok : ¬ TrigOk i := fun h => hex_tr ⟨i, h⟩
    dsimp only [TrigOk] at hnot_ok; push Not at hnot_ok
    by_cases h1 : CanSend cfg p w la j (rTrig pl b ps.kt i.1 d)
    · by_cases h2 : d.lost f m.sender j (w.source.handed (rTrig pl b ps.kt i.1 d))
          (handoverNumber f p la j (rTrig pl b ps.kt i.1 d) d)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hnot_ok h1 h2))
    · exact Or.inl h1

end Piece0DetDecomp

end Unisono.Solutions.Adaptive
