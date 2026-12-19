/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevChernoffSpec

/-!
# Speaker & Capture Instantiations of Macro-Frozen Device Chernoff & `slowRing` Bounds
(`UnifiedRemoteClosedLoopDevChernoffInst`)

Instantiates the generic pure-chunk fixed-`ξ_os ≤ z_os` fast-window and `slowRing` bounds from
`UnifiedRemoteClosedLoopDevChernoffSpec` for both audio devices of `UnifiedWorld`:

1. **Section 1 (`DevInstShared`):** shared failure-rate formulas (`devInstWinFailProb`,
   `devInstSlowFailProb`), shared read-error ceilings (`devInstNoSlowReadErr`,
   `devInstSlowReadErr`), conjunction bad/exit lintegral combiner, and capture-clamp error
   preservation (`capRead_clamp_preserve_err`).
2. **Section 2 (`SpeakerDevInst`):** `OutNoSlowGood` and `OutSlowGood` predicates, deterministic
   `StaticClockOk` read-error theorems (`outNoSlowGood_implies_readErr`,
   `outSlowGood_implies_readErr`), and macro-frozen fixed-`ξ_os ≤ z_os` bad-block & exit-block
   lintegral theorems (`unified_outNoSlow_bad_and_exit_at_xiOs_le`,
   `unified_outSlow_bad_and_exit_at_xiOs_le`).
3. **Section 3 (`CaptureDevInst`):** `CapNoSlowGood` and `CapSlowGood` predicates, deterministic
   `StaticClockOk` raw + clamped read-error theorems (`capNoSlowGood_implies_readErr`,
   `capSlowGood_implies_readErr`), and macro-frozen fixed-`ξ_os ≤ z_os` bad-block & exit-block
   lintegral theorems (`unified_capNoSlow_bad_and_exit_at_xiOs_le`,
   `unified_capSlow_bad_and_exit_at_xiOs_le`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ENNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld
open Unisono.Solutions.Adaptive
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ}

/-! ## Section 1: Shared formulas, conjunction combiner, and clamp helper -/

section DevInstShared

/-- Fast-window chunk failure probability instantiated with exact block-duration spans for any
device with nominal block duration `D`. -/
def devInstWinFailProb (z_os : ℝ) (knobs : UnifiedKnobs ℝ) (D : ℝ) (ap : DevWinParams) : ℝ :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let L_step := Real.exp maxClockLogRate * D
  let L_base := Real.exp maxClockLogRate * (((win + ap.L_blk - 2 : ℕ) : ℝ) * D)
  let L_cb := Real.exp maxClockLogRate * (((win + ap.L_blk + ap.s_skip - 2 : ℕ) : ℝ) * D)
  let L_h := ((win + ap.L_blk - 2 : ℕ) : ℝ) * L_step
  devWinChunkFailProb z_os win D L_base L_cb L_base L_h ap

/-- `slowRing` chunk failure probability instantiated with exact block-duration spans for any
device with nominal block duration `D`. -/
def devInstSlowFailProb (z_os : ℝ) (knobs : UnifiedKnobs ℝ) (D δ_cb : ℝ) (sp : DevSlowParams) :
    ℝ :=
  let stride := devSlowStride Nat.floor knobs.slowStrideDur D
  let span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  let L_step := Real.exp maxClockLogRate * D
  let L_base := Real.exp maxClockLogRate * (((span_blk + sp.L_exit - 2 : ℕ) : ℝ) * D)
  let L_cb := Real.exp maxClockLogRate * (((span_blk + sp.L_exit + sp.s_skip_s - 2 : ℕ) : ℝ) * D)
  let L_hf := ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) * L_step
  devSlowChunkFailProb z_os knobs.devSlowCap stride D δ_cb L_base L_cb L_hf L_base L_base sp

/-- `StaticClockOk` `noSlow` read-error ceiling for a device with block duration `D` and
intra-block offset bound `extraNom` (`D` for speakers, `0` for capture). -/
def devInstNoSlowReadErr (z_os z_w z_sk : ℝ) (knobs : UnifiedKnobs ℝ) (D extraNom : ℝ)
    (ap : DevWinParams) : ℝ :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let ε_err := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
  let C_W := staticWanderSlopeCap z_w z_sk
  let err_s := maxRelSkew + (Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1)
  ε_err + (err_s + C_W) * (((win + devWinTailGap ap : ℕ) : ℝ) * D + extraNom)

/-- `StaticClockOk` `slowRing` read-error ceiling for a device with block duration `D` and
intra-block offset bound `extraNom` (`D` for speakers, `0` for capture). -/
def devInstSlowReadErr (z_os z_w z_sk : ℝ) (knobs : UnifiedKnobs ℝ) (D extraNom : ℝ)
    (ap : DevWinParams) (sp : DevSlowParams) : ℝ :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let stride := devSlowStride Nat.floor knobs.slowStrideDur D
  let ε_err := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
  let ε_slow := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h)
  let C_W := staticWanderSlopeCap z_w z_sk
  let err_s := (2 * ε_slow)
    / (((((knobs.devSlowCap : ℕ) - (knobs.devSlowCap : ℕ) / 2) * stride : ℕ) : ℝ) * D) + C_W
  ε_err + (err_s + C_W) * (((win + devWinTailGap ap : ℕ) : ℝ) * D + extraNom)

theorem devInstWinFailProb_bounds {z_os : ℝ} {knobs : UnifiedKnobs ℝ} {D : ℝ} {ap : DevWinParams}
    (hv : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1) D) :
    0 ≤ devInstWinFailProb z_os knobs D ap ∧ devInstWinFailProb z_os knobs D ap ≤ 1 := by
  have hD0 : 0 ≤ D := hv.D_pos.le
  unfold devInstWinFailProb
  exact devWinChunkFailProb_bounds hv
    (by positivity) (by positivity) (by positivity) (by positivity)

theorem devInstSlowFailProb_bounds {z_os : ℝ} {knobs : UnifiedKnobs ℝ} {D δ_cb : ℝ}
    {sp : DevSlowParams}
    (hv : DevSlowValid sp z_os knobs.devSlowCap (devSlowStride Nat.floor knobs.slowStrideDur D)
      (2 * (knobs.devWinHalf : ℕ) + 1) D δ_cb) :
    0 ≤ devInstSlowFailProb z_os knobs D δ_cb sp
      ∧ devInstSlowFailProb z_os knobs D δ_cb sp ≤ 1 := by
  have hD0 : 0 ≤ D := hv.hD.le
  unfold devInstSlowFailProb
  exact devSlowChunkFailProb_bounds hv (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)

open Classical in
/-- Combines bad-block and exit-block `HasMeasMajorant` bounds for a conjunction `A ∧ B`. -/
private theorem and_bad_and_exit_hasMeasMajorant
    {A B : UnifiedSpace H R → ℕ → Prop} {bA eA bB eB : ℝ}
    (hbA0 : 0 ≤ bA) (hbB0 : 0 ≤ bB) (heA0 : 0 ≤ eA) (heB0 : 0 ≤ eB) (N_b : ℕ)
    (hA : HasMeasMajorant unifiedMeasure
          (fun p : UnifiedSpace H R =>
            ((((Finset.range N_b).filter fun b => ¬ A p b).card : ℕ) : ℝ≥0∞))
          (ENNReal.ofReal bA)
        ∧ HasMeasMajorant unifiedMeasure
          (fun p : UnifiedSpace H R =>
            ((((Finset.range N_b).filter fun b =>
              0 < b ∧ ¬ A p (b - 1) ∧ A p b).card : ℕ) : ℝ≥0∞))
          (ENNReal.ofReal eA))
    (hB : HasMeasMajorant unifiedMeasure
          (fun p : UnifiedSpace H R =>
            ((((Finset.range N_b).filter fun b => ¬ B p b).card : ℕ) : ℝ≥0∞))
          (ENNReal.ofReal bB)
        ∧ HasMeasMajorant unifiedMeasure
          (fun p : UnifiedSpace H R =>
            ((((Finset.range N_b).filter fun b =>
              0 < b ∧ ¬ B p (b - 1) ∧ B p b).card : ℕ) : ℝ≥0∞))
          (ENNReal.ofReal eB)) :
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ (A p b ∧ B p b)).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal (bA + bB))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ (A p (b - 1) ∧ B p (b - 1)) ∧ (A p b ∧ B p b)).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal (eA + eB)) := by
  have hle_bad : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b => ¬ (A p b ∧ B p b)).card : ℕ) : ℝ≥0∞)
        ≤ ((((Finset.range N_b).filter fun b => ¬ A p b).card : ℕ) : ℝ≥0∞)
          + ((((Finset.range N_b).filter fun b => ¬ B p b).card : ℕ) : ℝ≥0∞) := fun p => by
    rw [← Nat.cast_add]; exact_mod_cast
      ((Finset.card_le_card fun b hb => by
        obtain ⟨hbr, hnot⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases ha : A p b
        · exact Or.inr ⟨hbr, fun hb' => hnot ⟨ha, hb'⟩⟩
        · exact Or.inl ⟨hbr, ha⟩).trans (Finset.card_union_le _ _))
  have hle_ex : ∀ p : UnifiedSpace H R,
      ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ (A p (b - 1) ∧ B p (b - 1)) ∧ (A p b ∧ B p b)).card : ℕ) : ℝ≥0∞)
        ≤ ((((Finset.range N_b).filter fun b =>
            0 < b ∧ ¬ A p (b - 1) ∧ A p b).card : ℕ) : ℝ≥0∞)
          + ((((Finset.range N_b).filter fun b =>
            0 < b ∧ ¬ B p (b - 1) ∧ B p b).card : ℕ) : ℝ≥0∞) := fun p => by
    rw [← Nat.cast_add]; exact_mod_cast
      ((Finset.card_le_card fun b hb => by
        obtain ⟨hbr, hpos, hnot, ha, hb'⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases ha0 : A p (b - 1)
        · exact Or.inr ⟨hbr, hpos, fun hb0 => hnot ⟨ha0, hb0⟩, hb'⟩
        · exact Or.inl ⟨hbr, hpos, ha0, ha⟩).trans (Finset.card_union_le _ _))
  exact ⟨((hA.1.add hB.1).mono hle_bad).le_bound (by rw [ENNReal.ofReal_add hbA0 hbB0]),
    ((hA.2.add hB.2).mono hle_ex).le_bound (by rw [ENNReal.ofReal_add heA0 heB0])⟩

private theorem list_gap_of_eq {l₁ l₂ : List (ℕ × ℝ)} {stride : ℕ} (heq : l₁ = l₂)
    (h : ∀ i (hi : i + 1 < l₂.length), l₂[i].1 + stride ≤ l₂[i + 1].1) :
    ∀ i (hi : i + 1 < l₁.length), l₁[i].1 + stride ≤ l₁[i + 1].1 := by
  subst heq; exact h

private theorem hv_os_cast {Ph : HyperCoord H R → Prop}
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) {h₁ h₂ : H} (heq : h₁ = h₂)
    {z_os : ℝ} (hPh : Ph (.xiHostOs h₂)) (hv : v ⟨.xiHostOs h₂, hPh⟩ ≤ z_os) :
    v ⟨.xiHostOs h₁, heq ▸ hPh⟩ ≤ z_os := by
  subst heq; exact hv

/-- Clamping a raw capture-read estimate to `[now - 2 * capBufDur, now]` preserves any error
bound `capErr` whenever `w.source.kept b = true`. -/
private theorem capRead_clamp_preserve_err [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R)
    (b : ℕ) {val capErr : ℝ}
    (hraw : |val - ((unifiedWorld dep p).clock dep.sender).read
        ((unifiedWorld dep p).source.capture (b * dep.devBlockSize none))| ≤ capErr)
    (hkept : (unifiedWorld dep p).source.kept b = true) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let now := (w.clock dep.sender).read (w.source.handed b)
    |max (now - 2 * cfg.capBufDur) (min now val)
        - (w.clock dep.sender).read (w.source.capture (b * dep.devBlockSize none))| ≤ capErr := by
  intro w cfg now
  set θ := extractHyper p.1; set ω := extractDyn p.2; set hreg := extractRegular p.1 p.2
  set B := dep.devBlockSize none; set ch := PathSample.hostReading θ ω dep.sender
  have hBpos : 1 ≤ B := dep.devBlockSize_pos none
  have hclk_bds : ∀ {s t : Time}, s ≤ t →
      Real.exp (-maxClockLogRate) * (t - s) ≤ ch t - ch s
      ∧ ch t - ch s ≤ Real.exp maxClockLogRate * (t - s) := fun {s t} hst => by
    have hsub := StreamingWorld.clockAdvance_sub_bounds
      (PathSample.continuous_hostLogRateAt θ ω hreg dep.sender)
      (PathSample.abs_hostLogRateAt_le θ ω dep.sender) hst
    have heq : ch t - ch s
        = clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) t
          - clockAdvance (PathSample.hostLogRateAt θ ω dep.sender) s := by
      unfold ch PathSample.hostReading; ring
    rw [heq]; exact hsub
  have hha : PathSample.captureAt θ ω dep ((b + 1) * B - 1) ≤ w.source.handed b :=
    w.source.handed_after b
  have ht_le : PathSample.captureAt θ ω dep (b * B) ≤ w.source.handed b := by
    have ht1 : PathSample.captureAt θ ω dep (b * B)
        ≤ PathSample.captureAt θ ω dep ((b + 1) * B - 1) :=
      (PathSample.captureAt_strictMono θ ω hreg dep).monotone
        (by have : b * B + 1 ≤ (b + 1) * B := by nlinarith
            omega)
    exact ht1.trans hha
  have hle_now : ch (PathSample.captureAt θ ω dep (b * B)) ≤ now := by
    have h1 := (hclk_bds ht_le).1
    have h2 := mul_nonneg (Real.exp_pos (-maxClockLogRate)).le (sub_nonneg.mpr ht_le)
    change ch (PathSample.captureAt θ ω dep (b * B)) ≤ ch (w.source.handed b)
    linarith
  have hge_lo : now - 2 * cfg.capBufDur ≤ ch (PathSample.captureAt θ ω dep (b * B)) := by
    have hlt : w.source.handed b < PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B) := by
      change decide _ = true at hkept; exact of_decide_eq_true hkept
    have hdiff_c := (hclk_bds ht_le).2
    have hdiff_t : PathSample.captureAt θ ω dep ((b + dep.captureBuffer) * B)
        - PathSample.captureAt θ ω dep (b * B)
        ≤ Real.exp maxClockLogRate * cfg.capBufDur := by
      have hle : ((b * B : ℕ) : ℝ) / dep.rate
          ≤ (((b + dep.captureBuffer) * B : ℕ) : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.mul_le_mul_right B (Nat.le_add_right _ _)) dep.rate_pos.le
      have hsub : (((b + dep.captureBuffer) * B : ℕ) : ℝ) / dep.rate
          - ((b * B : ℕ) : ℝ) / dep.rate = cfg.capBufDur := by
        dsimp only [cfg]; unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
          UnifiedConfig.capBlock UnifiedConfig.ofDeployment
        rw [Nat.max_eq_right hBpos]; push_cast; ring
      have hsb := (devTimeOf_sub_bounds θ ω hreg dep none 0 hle).2
      rwa [hsub] at hsb
    have he2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
        = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
    have he2_le2 : Real.exp (2 * maxClockLogRate) ≤ 2 := by
      have := exp_two_kappa_sub_one_le_two_maxRelSkew
      unfold maxRelSkew at this; linarith
    have hbuf0 : 0 ≤ cfg.capBufDur := by
      dsimp only [cfg]; unfold UnifiedConfig.capBufDur UnifiedConfig.blockDur
        UnifiedConfig.ofDeployment
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)
    have h1 : ch (w.source.handed b) - ch (PathSample.captureAt θ ω dep (b * B))
        ≤ Real.exp maxClockLogRate * (Real.exp maxClockLogRate * cfg.capBufDur) :=
      hdiff_c.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    rw [← mul_assoc, he2] at h1
    change ch (w.source.handed b) - 2 * cfg.capBufDur ≤ ch (PathSample.captureAt θ ω dep (b * B))
    nlinarith only [h1, he2_le2, hbuf0]
  change |val - ch (PathSample.captureAt θ ω dep (b * B))| ≤ capErr at hraw
  obtain ⟨hlo, hhi⟩ := abs_le.mp hraw
  have hcap0 : 0 ≤ capErr := (abs_nonneg _).trans hraw
  change |max (now - 2 * cfg.capBufDur) (min now val)
      - ch (PathSample.captureAt θ ω dep (b * B))| ≤ capErr
  rw [abs_le]
  have hmin_ge : ch (PathSample.captureAt θ ω dep (b * B)) - capErr ≤ min now val :=
    le_min (by linarith) (by linarith)
  have hmin_le : min now val ≤ ch (PathSample.captureAt θ ω dep (b * B)) + capErr :=
    (min_le_right _ _).trans (by linarith)
  constructor <;> linarith [le_max_right (now - 2 * cfg.capBufDur) (min now val),
    max_le (show now - 2 * cfg.capBufDur ≤ ch (PathSample.captureAt θ ω dep (b * B)) + capErr
      by linarith) hmin_le]

end DevInstShared

/-! ## Section 2: Speaker-device instantiations (`OutNoSlowGood` & `OutSlowGood`) -/

section SpeakerDevInst

/-- Pure-chunk fast-window goodness predicate for speaker `r : Fin R`. -/
def OutNoSlowGood (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (z_os : ℝ)
    (ap : DevWinParams) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let B := dep.devBlockSize (some (dep.device r))
  DevWinGood dep (some (dep.device r))
    (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
    (fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
    (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * ap.L_blk + 1 - win) * B))
    (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * ap.L_blk + ap.L_blk - 1) * B))
    (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
    win z_os ap p b

/-- Pure-chunk fast-window + `slowRing` goodness predicate for speaker `r : Fin R`. -/
def OutSlowGood [DecidableEq H] (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (z_os : ℝ)
    (ap : DevWinParams) (sp : DevSlowParams) (r : Fin R) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let B := dep.devBlockSize (some (dep.device r))
  let D := (B : ℝ) / dep.rate
  let stride := devSlowStride Nat.floor knobs.slowStrideDur D
  let span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  let tol := gateTol physRateBound win D
  OutNoSlowGood dep knobs z_os ap r p b
    ∧ DevSlowGood dep (some (dep.device r)) knobs.devSlowCap stride win tol D
        (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
        (fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
        (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
          ((idx * sp.L_exit + 1 - span_blk) * B))
        (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
          ((idx * sp.L_exit + sp.L_exit - 1) * B))
        (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
        (fun q j => ((unifiedWorld dep q).speaker r).asked j)
        z_os ap.δ_cb sp p b

/-- Helper: `requestAt` step lower and upper bounds for speaker `r`. -/
private theorem out_requestAt_step (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R)
    {i k : ℕ} (hik : i ≤ k) :
    let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
      ≤ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
    ∧ PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r k
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i
      ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
  intro D
  set B := dep.devBlockSize (some (dep.device r))
  have hle : (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      ≤ (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) := by
    have : (i * B : ℕ) ≤ k * B := Nat.mul_le_mul_right B hik
    linarith [div_le_div_of_nonneg_right (show ((i * B : ℕ) : ℝ) ≤ ((k * B : ℕ) : ℝ) by
      exact_mod_cast this) dep.rate_pos.le]
  have hdiff : (((k * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r)
      - (((i * B : ℕ) : ℝ) / dep.rate - dep.speakerLead r) = ((k : ℝ) - (i : ℝ)) * D := by
    dsimp only [D, B]; push_cast; ring
  have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
  rwa [hdiff] at hsb

/-- Helper: `outAt (· * B)` step lower and upper bounds for speaker `r`. -/
private theorem out_outAt_step (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R)
    {i k : ℕ} (hik : i ≤ k) :
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
      ≤ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (k * B)
        - PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (i * B)
    ∧ PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (k * B)
        - PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (i * B)
      ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
  intro B D
  have hle : ((i * B : ℕ) : ℝ) / dep.rate ≤ ((k * B : ℕ) : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right B hik) dep.rate_pos.le
  have hdiff : ((k * B : ℕ) : ℝ) / dep.rate - ((i * B : ℕ) : ℝ) / dep.rate
      = ((k : ℝ) - (i : ℝ)) * D := by dsimp only [D]; push_cast; ring
  have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r)) hle
  rwa [hdiff] at hsb

/-- Helper: `requestAt ≤ speakerPrePause`. -/
private theorem out_req_le_pre (dep : Deployment H R) (r : Fin R) (p : UnifiedSpace H R) (j : ℕ) :
    PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
      ≤ PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j := by
  unfold PathSample.speakerPrePause; dsimp only
  refine le_trans (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg (extractHyper p.1)
    (extractDyn p.2) dep (some (dep.device r)) j
    (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j))) ?_
  exact StreamingWorld.le_fifoMax (fun b' =>
    PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
      + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r)) b'
          (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')) j

/-- Helper: under `StaticClockOk`, clean speaker callback delay implies `pauseGateAccepts = true`
and clean report error implies `unifiedOutSafeRep = reported`. -/
private theorem out_clean_gate_and_safe [DecidableEq H] (dep : Deployment H R) {z_w z_sk : ℝ}
    {knobs : UnifiedKnobs ℝ} (r : Fin R) (p : UnifiedSpace H R)
    (hh : StaticClockHostOk z_w z_sk (dep.host r) p)
    (hd : StaticClockDevOk z_w z_sk (some (dep.device r)) p)
    {δ_gate δ_safe ε_err : ℝ} (hδg0 : 0 ≤ δ_gate)
    (hgate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * δ_gate
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D
        ≤ gateTol physRateBound win D)
    (hhi :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      ε_err + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r|
        ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
    (hlo :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * δ_safe
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r| + ε_err
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (dep.speakerLead r))) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    let tcbCh := fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i)
    let trueRes := fun j =>
      PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (dep.host r)
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B)) - (j : ℝ) * D
    (∀ j, (w.speaker r).asked j - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
        ≤ δ_gate → pauseGateAccepts win (gateTol physRateBound win D) D tcbCh j = true)
    ∧ (∀ j, (w.speaker r).asked j - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j
          ≤ δ_safe →
        |PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep
            (some (dep.device r)) j (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (j * B)) (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j)|
          ≤ ε_err →
        |unifiedOutSafeRep dep knobs w r j - (j : ℝ) * D - trueRes j| ≤ ε_err) := by
  intro w win B D tcbCh trueRes
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg B) dep.rate_pos.le
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hh' : StaticClockHostOk z_w z_sk (PathSample.devHost dep (some (dep.device r))) p := by
    rwa [hhost]
  have hge : ∀ i : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep
      (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
      ((i : ℝ) * D + (-dep.speakerLead r)) ≤ (w.speaker r).asked i := fun i => by
    have heq : PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
        (PathSample.devStartTime (extractDyn p.2) (dep.device r))
        ((i : ℝ) * D + (-dep.speakerLead r))
        = PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r i := by
      unfold PathSample.requestAt; congr 1; dsimp only [D, B]; push_cast; ring
    rw [heq]
    exact (out_req_le_pre dep r p i).trans
      (le_handledAt (switchedCox_tame ..) (switchedCox_monotone ..) _)
  refine ⟨fun j hdel => ?_, fun j hdel herr => ?_⟩
  · have hdel' : (w.speaker r).asked j - PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2)
        dep (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
        ((j : ℝ) * D + (-dep.speakerLead r)) ≤ δ_gate := by
      have heq : PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r))
          ((j : ℝ) * D + (-dep.speakerLead r))
          = PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j := by
        unfold PathSample.requestAt; congr 1; dsimp only [D, B]; push_cast; ring
      rwa [heq]
    have hp := staticClockOk_pauseGateAccepts_true_of_delay_le dep hh' hd hD0 hδg0 hgate hge hdel'
    rw [hhost] at hp; exact hp
  · have heq_s : (j : ℝ) * D - dep.speakerLead r = (j : ℝ) * D + (-dep.speakerLead r) := by ring
    have heq_req : PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep
        (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
        ((j : ℝ) * D - dep.speakerLead r)
        = PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j := by
      unfold PathSample.requestAt; congr 1; dsimp only [D, B]; push_cast; ring
    have heq_out : PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep
        (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
        ((j : ℝ) * D)
        = PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B) := by
      unfold PathSample.outAt; congr 1; dsimp only [D, B]; push_cast; ring
    have hsafe := devSafeReport_eq_of_staticClockOk dep hh' hd
      (cbJitterTol := knobs.cbJitterTol)
      (biasTol := devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
      (refOff := dep.speakerLead r)
      (t₀ := PathSample.devStartTime (extractDyn p.2) (dep.device r))
      (sRep := (j : ℝ) * D) (δ_d := δ_safe) (ε_err := ε_err)
      (tcb := (w.speaker r).asked j)
      (by rw [heq_s]; exact hge j) (by rw [heq_req]; exact hdel) herr hhi hlo
    have hsafe' : unifiedOutSafeRep dep knobs w r j = (w.speaker r).reported j := by
      unfold unifiedOutSafeRep; dsimp only at hsafe ⊢
      rw [hhost, heq_out] at hsafe; exact hsafe
    rw [hsafe']
    have hsub : (w.speaker r).reported j - (j : ℝ) * D - trueRes j
        = PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep
            (some (dep.device r)) j (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r
              (j * B))
            (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j) := by
      change (PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (dep.host r)
        (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B)) + _) - _
        - (PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (dep.host r)
            (PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B)) - _) = _
      ring
    rw [hsub]; exact herr

/-- **Deterministic `noSlow` speaker read-error theorem (`outNoSlowGood_implies_readErr`).** -/
theorem outNoSlowGood_implies_readErr [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} {z_os z_w z_sk : ℝ} (hz_sk : 0 ≤ z_sk) {ap : DevWinParams} (r : Fin R)
    (hv : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (p : UnifiedSpace H R) {stride b : ℕ}
    (hxos : p.1 (.xiHostOs (dep.host r)) ≤ z_os)
    (hh : StaticClockHostOk z_w z_sk (dep.host r) p)
    (hd : StaticClockDevOk z_w z_sk (some (dep.device r)) p)
    (hgate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D
        ≤ gateTol physRateBound win D)
    (hhi :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      ε + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r|
        ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
    (hlo :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r| + ε
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (dep.speakerLead r)))
    (hgood : OutNoSlowGood dep knobs z_os ap r p b)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i))
      (unifiedOutSafeRep dep knobs w r) b
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ ∀ k, b * B ≤ k → k < (b + 1) * B →
          |e.readAt dep.rate D k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
            ≤ devInstNoSlowReadErr z_os z_w z_sk knobs D D ap := by
  classical
  intro w win B D ring
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hh' : StaticClockHostOk z_w z_sk (PathSample.devHost dep (some (dep.device r))) p := by
    rwa [hhost]
  have hD : 0 < D := hv.D_pos
  have hε0 : 0 ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb :=
    devChernoffErrCore_nonneg hv.z_g_nonneg hv.δ_cb_pos.le
  obtain ⟨_, hmaj_raw, htail_raw⟩ := devWinGood_imp_maj_and_tail dep (some (dep.device r)) hv p
    (by rwa [hhost]) (out_req_le_pre dep r p)
    (fun {i j} hij => (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right B hij))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hb_ge : (b / ap.L_blk) * ap.L_blk ≤ b := Nat.div_mul_le_self b ap.L_blk
      have hb_lt : b < (b / ap.L_blk + 1) * ap.L_blk := by
        have hdm : ap.L_blk * (b / ap.L_blk) + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
        have hml := Nat.mod_lt b hv.L_blk_pos
        have hcomm : (b / ap.L_blk + 1) * ap.L_blk = ap.L_blk * (b / ap.L_blk) + ap.L_blk := by ring
        omega
      have hcomm2 : (b / ap.L_blk + 1) * ap.L_blk = (b / ap.L_blk) * ap.L_blk + ap.L_blk := by ring
      have hmo := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone
      exact ⟨hmo (Nat.mul_le_mul_right B (by omega)),
        hmo (Nat.mul_le_mul_right B (by have := hv.L_blk_pos; omega))⟩)
    hgood
  obtain ⟨hclean_g, hclean_s⟩ := out_clean_gate_and_safe dep r p hh hd hv.δ_cb_pos.le hgate hhi hlo
  have htr_eq : ∀ j : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep
      (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
      ((j : ℝ) * D + 0) = PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B) :=
    fun j => by unfold PathSample.outAt; congr 1; dsimp only [D, B]; push_cast; ring
  have hmaj : win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      pauseGateAccepts win (gateTol physRateBound win D) D
        (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i)) j = true
      ∧ |unifiedOutSafeRep dep knobs w r j - (j : ℝ) * D
          - (PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
              (PathSample.devHost dep (some (dep.device r)))
              (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
                (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((j : ℝ) * D + 0))
              - (j : ℝ) * D)|
        ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb).card := by
    refine lt_of_lt_of_le hmaj_raw (Finset.card_le_card fun j hj => ?_)
    obtain ⟨hj_icc, hdel, herr⟩ := Finset.mem_filter.mp hj
    have hdel' : (w.speaker r).asked j
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j ≤ ap.δ_cb := by
      rw [hhost] at hdel; exact hdel
    refine Finset.mem_filter.mpr ⟨hj_icc, hclean_g j hdel', ?_⟩
    simpa only [hhost, htr_eq j] using hclean_s j hdel' herr
  have htail : ∃ j ∈ Finset.Icc (b + 1 - min win (devWinTailGap ap + 1)) b,
      pauseGateAccepts win (gateTol physRateBound win D) D
        (fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i)) j = true := by
    obtain ⟨j, hj, hdel⟩ := htail_raw
    rw [hhost] at hdel; exact ⟨j, hj, hclean_g j hdel⟩
  obtain ⟨e, he, herr_nom⟩ := deviceFilterWithSlow_noSlow_readErr dep hh' hd (knobs := knobs)
    (stride := stride) (b := b) (tailGap := devWinTailGap ap)
    (D := D) (t₀ := PathSample.devStartTime (extractDyn p.2) (dep.device r)) (sOff := 0)
    (tol := gateTol physRateBound win D)
    (ε_err := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb)
    hD hε0 slowRing hmaj htail
  refine ⟨e, he, fun k hk1 hk2 => ?_⟩
  have hnom_bd : |(k : ℝ) / dep.rate - (b : ℝ) * D| ≤ D := by
    have h1 : (b : ℝ) * D ≤ (k : ℝ) / dep.rate := by
      have : ((b * B : ℕ) : ℝ) / dep.rate ≤ (k : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk1) dep.rate_pos.le
      have hc : ((b * B : ℕ) : ℝ) / dep.rate = (b : ℝ) * D := by dsimp only [D]; push_cast; ring
      linarith
    have h2 : (k : ℝ) / dep.rate ≤ ((b : ℝ) + 1) * D := by
      have : (k : ℝ) / dep.rate ≤ (((b + 1) * B : ℕ) : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk2.le) dep.rate_pos.le
      have hc : (((b + 1) * B : ℕ) : ℝ) / dep.rate = ((b : ℝ) + 1) * D := by
        dsimp only [D]; push_cast; ring
      linarith
    rw [abs_le]; constructor <;> linarith
  have hk_err := herr_nom ((k : ℝ) / dep.rate) hnom_bd
  have hclk_eq : PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep (some (dep.device r)))
        (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((k : ℝ) / dep.rate + 0))
      = (w.clock (dep.host r)).read ((w.speaker r).out k) := by
    rw [hhost, add_zero]; rfl
  have hread_eq : e.readAt dep.rate D k
      = e.origin + (k : ℝ) / dep.rate + e.devSlope * ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D) :=
    rfl
  rw [hread_eq, ← hclk_eq]
  refine hk_err.trans ?_
  unfold devInstNoSlowReadErr; dsimp only
  have hcoef_nn : 0 ≤ maxRelSkew
      + (Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1)
      + staticWanderSlopeCap z_w z_sk := by
    have h1 : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
    have h2 : 0 ≤ Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1 := by
      have hsk : 0 ≤ staticSkewCap z_sk := staticSkewCap_nonneg hz_sk
      have hk0 : (0 : ℝ) ≤ maxClockLogRate := by unfold maxClockLogRate; norm_num
      exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) (le_min hk0 hsk)))
    have h3 : 0 ≤ staticWanderSlopeCap z_w z_sk := staticWanderSlopeCap_nonneg z_w z_sk
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_left hnom_bd (((win + devWinTailGap ap : ℕ) : ℝ) * D)) hcoef_nn
  linarith

/-- **Deterministic `slowRing` speaker read-error theorem (`outSlowGood_implies_readErr`).** -/
theorem outSlowGood_implies_readErr [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} {z_os z_w z_sk : ℝ} {ap : DevWinParams} {sp : DevSlowParams}
    (r : Fin R)
    (hva : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (hvs : DevSlowValid sp z_os knobs.devSlowCap
      (devSlowStride Nat.floor knobs.slowStrideDur
        ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
      (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) ap.δ_cb)
    (hminA : 2 ≤ (knobs.slowMinAnchors : ℕ))
    (hcap_ge : (knobs.slowMinAnchors : ℕ) ≤ (knobs.devSlowCap : ℕ))
    (hs₀_skew : Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1 ≤ maxRelSkew)
    (p : UnifiedSpace H R) {b : ℕ}
    (hxos : p.1 (.xiHostOs (dep.host r)) ≤ z_os)
    (hh : StaticClockHostOk z_w z_sk (dep.host r) p)
    (hd : StaticClockDevOk z_w z_sk (some (dep.device r)) p)
    (hgate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D
        ≤ gateTol physRateBound win D)
    (hhi :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      ε + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r|
        ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
    (hlo :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r| + ε
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (dep.speakerLead r)))
    (hhi_s :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε_s := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h)
      ε_s + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r|
        ≤ devBiasTol knobs.biasTolFloor D (dep.speakerLead r))
    (hlo_s :
      let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
      let ε_s := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h)
      Real.exp (staticKappaEff z_w z_sk) * (sp.δ_cb_s + sp.P_h)
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * |dep.speakerLead r| + ε_s
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (dep.speakerLead r)))
    (hgood : OutSlowGood dep knobs z_os ap sp r p b) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize (some (dep.device r))
    let D := (B : ℝ) / dep.rate
    let stride := devSlowStride Nat.floor knobs.slowStrideDur D
    let tol := gateTol physRateBound win D
    let tcbCh := fun i => (w.clock (dep.host r)).read ((w.speaker r).asked i)
    let ring := deviceRing (2 * win) tcbCh (unifiedOutSafeRep dep knobs w r) b
    let slowRing := devSlowRingAt knobs.devSlowCap stride win tol D tcbCh
      (unifiedOutSafeRep dep knobs w r) b
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride tol D ring
        slowRing).1 = some e
      ∧ ∀ k, b * B ≤ k → k < (b + 1) * B →
          |e.readAt dep.rate D k - (w.clock (dep.host r)).read ((w.speaker r).out k)|
            ≤ devInstSlowReadErr z_os z_w z_sk knobs D D ap sp := by
  classical
  intro w win B D stride tol tcbCh ring slowRing
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hh' : StaticClockHostOk z_w z_sk (PathSample.devHost dep (some (dep.device r))) p := by
    rwa [hhost]
  have hD : 0 < D := hva.D_pos
  have hε0 : 0 ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb :=
    devChernoffErrCore_nonneg hva.z_g_nonneg hva.δ_cb_pos.le
  have hεs0 : 0 ≤ devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h) :=
    devChernoffErrCore_nonneg hvs.hzg (by linarith [hvs.hδ_s, hvs.hP_h])
  have htr_eq : ∀ j : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep
      (some (dep.device r)) (PathSample.devStartTime (extractDyn p.2) (dep.device r))
      ((j : ℝ) * D + 0) = PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r (j * B) :=
    fun j => by unfold PathSample.outAt; congr 1; dsimp only [D, B]; push_cast; ring
  obtain ⟨_, hmaj_raw, htail_raw⟩ := devWinGood_imp_maj_and_tail dep (some (dep.device r)) hva p
    (by rwa [hhost]) (out_req_le_pre dep r p)
    (fun {i j} hij => (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right B hij))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hb_ge : (b / ap.L_blk) * ap.L_blk ≤ b := Nat.div_mul_le_self b ap.L_blk
      have hb_lt : b < (b / ap.L_blk + 1) * ap.L_blk := by
        have hdm : ap.L_blk * (b / ap.L_blk) + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
        have hml := Nat.mod_lt b hva.L_blk_pos
        have hcomm : (b / ap.L_blk + 1) * ap.L_blk = ap.L_blk * (b / ap.L_blk) + ap.L_blk := by ring
        omega
      have hcomm2 : (b / ap.L_blk + 1) * ap.L_blk = (b / ap.L_blk) * ap.L_blk + ap.L_blk := by ring
      have hmo := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone
      exact ⟨hmo (Nat.mul_le_mul_right B (by omega)),
        hmo (Nat.mul_le_mul_right B (by have := hva.L_blk_pos; omega))⟩)
    hgood.1
  obtain ⟨hclean_g, hclean_s⟩ := out_clean_gate_and_safe dep r p hh hd hva.δ_cb_pos.le hgate hhi hlo
  obtain ⟨_, hclean_ss⟩ := out_clean_gate_and_safe dep r p hh hd hva.δ_cb_pos.le hgate hhi_s hlo_s
  have hmaj : win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      pauseGateAccepts win tol D tcbCh j = true
      ∧ |unifiedOutSafeRep dep knobs w r j - (j : ℝ) * D
          - (PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
              (PathSample.devHost dep (some (dep.device r)))
              (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
                (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((j : ℝ) * D + 0))
              - (j : ℝ) * D)|
        ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb).card := by
    refine lt_of_lt_of_le hmaj_raw (Finset.card_le_card fun j hj => ?_)
    obtain ⟨hj_icc, hdel, herr⟩ := Finset.mem_filter.mp hj
    have hdel' : (w.speaker r).asked j
        - PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r j ≤ ap.δ_cb := by
      rw [hhost] at hdel; exact hdel
    refine Finset.mem_filter.mpr ⟨hj_icc, hclean_g j hdel', ?_⟩
    simpa only [hhost, htr_eq j] using hclean_s j hdel' herr
  have htail : ∃ j ∈ Finset.Icc (b + 1 - min win (devWinTailGap ap + 1)) b,
      pauseGateAccepts win tol D tcbCh j = true := by
    obtain ⟨j, hj, hdel⟩ := htail_raw
    rw [hhost] at hdel; exact ⟨j, hj, hclean_g j hdel⟩
  set span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  have hsr_props := devSlowGood_imp_sr_props dep (some (dep.device r)) knobs.devSlowCap hvs (b := b)
    (tBase := fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
    (t0 := fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
    (tRegLo := fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * sp.L_exit + 1 - span_blk) * B))
    (tRegHi := fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * sp.L_exit + sp.L_exit - 1) * B))
    (qPre := fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
    (safeRep := fun q => unifiedOutSafeRep dep knobs (unifiedWorld dep q) r)
    (trueRes := fun q j =>
      PathSample.hostReading (extractHyper q.1) (extractDyn q.2)
        (PathSample.devHost dep (some (dep.device r)))
        (PathSample.devTimeOf (extractHyper q.1) (extractDyn q.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn q.2) (dep.device r)) ((j : ℝ) * D + 0))
      - (j : ℝ) * D)
    p (by rwa [hhost]) hgood.1.1 (out_req_le_pre dep r p)
    (fun j hj1 hj2 => by
      have hmo := (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep r).monotone
      have hcomm : (b / sp.L_exit + 1) * sp.L_exit = (b / sp.L_exit) * sp.L_exit + sp.L_exit := by
        ring
      have hle2 : j ≤ (b / sp.L_exit) * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      exact ⟨hmo (Nat.mul_le_mul_right B hj1), hmo (Nat.mul_le_mul_right B hle2)⟩)
    (fun j _ hdel => by
      rw [hhost] at hdel ⊢; exact hclean_g j hdel)
    (fun j hdel herr => by
      rw [hhost] at hdel; simpa only [hhost, htr_eq j] using hclean_ss j hdel herr)
    (by
      have heq_tcb : (fun q' j => handledAt (PathSample.hostPaused (extractHyper q'.1)
            (extractDyn q'.2) (PathSample.devHost dep (some (dep.device r))))
            (PathSample.speakerPrePause (extractHyper q'.1) (extractDyn q'.2) dep r j))
          = (fun q' j => ((unifiedWorld dep q').speaker r).asked j) := by
        funext q' j; simp only [hhost]; rfl
      rw [heq_tcb]; exact hgood.2)
  have hsr_eq : devSlowStep knobs.devSlowCap stride win tol D tcbCh
        (unifiedOutSafeRep dep knobs w r) b slowRing
      = devSlowRingAt knobs.devSlowCap stride win tol D
          (fun j => PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
            (PathSample.devHost dep (some (dep.device r)))
            (handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
              (PathSample.devHost dep (some (dep.device r))))
              (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j)))
          (unifiedOutSafeRep dep knobs w r) (b + 1) := by
    have htcb_eq : tcbCh = fun j => PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep (some (dep.device r)))
        (handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
          (PathSample.devHost dep (some (dep.device r))))
          (PathSample.speakerPrePause (extractHyper p.1) (extractDyn p.2) dep r j)) := by
      funext j; simp only [tcbCh, hhost]; rfl
    dsimp only [slowRing]; rw [htcb_eq]; rfl
  obtain ⟨e, he, herr_nom⟩ := deviceFilterWithSlow_slowRing_readErr dep hh' hd hs₀_skew
    (knobs := knobs) (stride := stride) (b := b) (tailGap := devWinTailGap ap)
    (D := D) (t₀ := PathSample.devStartTime (extractDyn p.2) (dep.device r)) (sOff := 0)
    (tol := tol)
    (ε_err := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb)
    (ε_slow := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h))
    hD hvs.hstr hε0 hεs0 hminA
    (by rw [hsr_eq, hsr_props.1]; exact hcap_ge)
    (list_gap_of_eq hsr_eq hsr_props.2.1)
    (by rw [hsr_eq]; exact hsr_props.2.2)
    hmaj htail
  refine ⟨e, he, fun k hk1 hk2 => ?_⟩
  have hnom_bd : |(k : ℝ) / dep.rate - (b : ℝ) * D| ≤ D := by
    have h1 : (b : ℝ) * D ≤ (k : ℝ) / dep.rate := by
      have : ((b * B : ℕ) : ℝ) / dep.rate ≤ (k : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk1) dep.rate_pos.le
      have hc : ((b * B : ℕ) : ℝ) / dep.rate = (b : ℝ) * D := by dsimp only [D]; push_cast; ring
      linarith
    have h2 : (k : ℝ) / dep.rate ≤ ((b : ℝ) + 1) * D := by
      have : (k : ℝ) / dep.rate ≤ (((b + 1) * B : ℕ) : ℝ) / dep.rate :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk2.le) dep.rate_pos.le
      have hc : (((b + 1) * B : ℕ) : ℝ) / dep.rate = ((b : ℝ) + 1) * D := by
        dsimp only [D]; push_cast; ring
      linarith
    rw [abs_le]; constructor <;> linarith
  have hk_err := herr_nom ((k : ℝ) / dep.rate) hnom_bd
  have hclk_eq : PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
        (PathSample.devHost dep (some (dep.device r)))
        (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep (some (dep.device r))
          (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ((k : ℝ) / dep.rate + 0))
      = (w.clock (dep.host r)).read ((w.speaker r).out k) := by
    rw [hhost, add_zero]; rfl
  have hread_eq : e.readAt dep.rate D k
      = e.origin + (k : ℝ) / dep.rate + e.devSlope * ((k : ℝ) / dep.rate - (e.refBlock : ℝ) * D) :=
    rfl
  rw [hread_eq, ← hclk_eq]
  refine hk_err.trans ?_
  have hlen_eq : (devSlowStep knobs.devSlowCap stride win tol D tcbCh
      (unifiedOutSafeRep dep knobs w r) b slowRing).length = (knobs.devSlowCap : ℕ) := by
    rw [hsr_eq]; exact hsr_props.1
  dsimp only [devInstSlowReadErr]
  rw [hlen_eq]
  have hcw0 : 0 ≤ staticWanderSlopeCap z_w z_sk := staticWanderSlopeCap_nonneg z_w z_sk
  have hcoef_nn : 0 ≤ (2 * devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s
        (sp.δ_cb_s + sp.P_h))
      / (((((knobs.devSlowCap : ℕ) - (knobs.devSlowCap : ℕ) / 2) * stride : ℕ) : ℝ) * D)
      + staticWanderSlopeCap z_w z_sk + staticWanderSlopeCap z_w z_sk := by
    have hden0 : 0 ≤ (((((knobs.devSlowCap : ℕ) - (knobs.devSlowCap : ℕ) / 2) * stride : ℕ) : ℝ)
        * D) := mul_nonneg (Nat.cast_nonneg _) hD.le
    have hdiv0 : 0 ≤ (2 * devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s
        (sp.δ_cb_s + sp.P_h))
      / (((((knobs.devSlowCap : ℕ) - (knobs.devSlowCap : ℕ) / 2) * stride : ℕ) : ℝ) * D) :=
      div_nonneg (by linarith) hden0
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (add_le_add_left hnom_bd (((win + devWinTailGap ap : ℕ) : ℝ) * D)) hcoef_nn
  linarith

open Classical in
/-- **Macro-frozen fixed-`ξ_os ≤ z_os` speaker `noSlow` bad-block and exit-block lintegral bounds**
(`unified_outNoSlow_bad_and_exit_at_xiOs_le`). -/
theorem unified_outNoSlow_bad_and_exit_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (r : Fin R)
    (hPh_os : Ph (.xiHostOs (dep.host r)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (dep.host r), hPh_os⟩ ≤ z_os)
    {ap : DevWinParams}
    (hv : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let Good := fun p b => OutNoSlowGood dep knobs z_os ap r (unifiedFreezeHyper Ph v p) b
    let p_ch := devInstWinFailProb z_os knobs D ap
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2)) := by
  intro win D Good p_ch
  set B := dep.devBlockSize (some (dep.device r))
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hD : 0 < D := hv.D_pos
  have hwin3 : 3 ≤ win := by have := knobs.devWinHalf.pos; dsimp only [win]; omega
  set L_step := Real.exp maxClockLogRate * D
  set L_base := Real.exp maxClockLogRate * (((win + ap.L_blk - 2 : ℕ) : ℝ) * D)
  set L_cb := Real.exp maxClockLogRate * (((win + ap.L_blk + ap.s_skip - 2 : ℕ) : ℝ) * D)
  set L_h := ((win + ap.L_blk - 2 : ℕ) : ℝ) * L_step
  have hLh_pos : 0 < L_h := mul_pos (Nat.cast_pos.mpr (by have := hv.L_blk_pos; omega))
    (mul_pos (Real.exp_pos _) hD)
  have hPh_os' : Ph (.xiHostOs (PathSample.devHost dep (some (dep.device r)))) :=
    hhost ▸ hPh_os
  have hv_os' : v ⟨.xiHostOs (PathSample.devHost dep (some (dep.device r))), hPh_os'⟩ ≤ z_os :=
    hv_os_cast v hhost hPh_os hv_os
  have hres := unified_devWin_bad_and_exit_at_xiOs_le hPh v dep (some (dep.device r)) hPh_os'
    hv_os' (tBase := fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
    (t0 := fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
    (tRegLo := fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * ap.L_blk + 1 - win) * B))
    (tRegHi := fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * ap.L_blk + ap.L_blk - 1) * B))
    (L_step := L_step) (L_reg := L_base) (L_ch_cb := L_cb) (L_ch_bias := L_base) (L_ch_h := L_h)
    hv (by positivity) (by positivity) (by positivity) (by positivity) hLh_pos
    (fun b => measurable_requestAt dep r b)
    (fun b _ _ hH hD' => requestAt_clockDev_only dep r b hH hD')
    (fun p {i k} hik => (out_requestAt_step dep r p hik).1)
    (fun p k => by
      have h1 := (out_requestAt_step dep r p (Nat.le_succ k)).2
      have hd : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hd, one_mul] at h1; exact h1)
    (fun b => (unifiedWorld_measurableWorld dep).out r (b * B))
    (fun b _ _ hH hD' => outAt_clockDev_only dep r (b * B) hH hD')
    (fun p {i k} hik => (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r).monotone (Nat.mul_le_mul_right B hik))
    (fun q => (unifiedWorld_measurableWorld dep).out r _)
    (fun q => (unifiedWorld_measurableWorld dep).out r _)
    (fun q _ _ hH hD' => outAt_clockDev_only dep r _ hH hD')
    (fun q _ _ hH hD' => outAt_clockDev_only dep r _ hH hD')
    (fun p q => (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r).monotone
      (Nat.mul_le_mul_right B (by have := hv.L_blk_pos; omega)))
    (fun p q => by
      have hle : q * ap.L_blk + 1 - win ≤ q * ap.L_blk + ap.L_blk - 1 := by
        have := hv.L_blk_pos; omega
      have h1 := (out_outAt_step dep r p hle).2
      have hdiff : ((q * ap.L_blk + ap.L_blk - 1 : ℕ) : ℝ) - ((q * ap.L_blk + 1 - win : ℕ) : ℝ)
          ≤ ((win + ap.L_blk - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]; exact_mod_cast (show (q * ap.L_blk + ap.L_blk - 1)
          - (q * ap.L_blk + 1 - win) ≤ win + ap.L_blk - 2 by have := hv.L_blk_pos; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hqL : 2 * win + ap.s_skip ≤ q * ap.L_blk := by
        have h1 : (2 * win + ap.s_skip) / ap.L_blk + 1 ≤ q := hq
        have hdm := Nat.div_add_mod (2 * win + ap.s_skip) ap.L_blk
        have hml := Nat.mod_lt (2 * win + ap.s_skip) hv.L_blk_pos
        have hmul := Nat.mul_le_mul_right ap.L_blk h1
        have hcomm : ((2 * win + ap.s_skip) / ap.L_blk + 1) * ap.L_blk
            = ap.L_blk * ((2 * win + ap.s_skip) / ap.L_blk) + ap.L_blk := by ring
        omega
      have hle : (q * ap.L_blk + 1 - win) - ap.s_skip
          ≤ (q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 := by have := hv.L_blk_pos; omega
      have h1 := (out_requestAt_step dep r p hle).2
      have hdiff : (((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 : ℕ) : ℝ)
          - (((q * ap.L_blk + 1 - win) - ap.s_skip : ℕ) : ℝ)
          ≤ ((win + ap.L_blk + ap.s_skip - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show ((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1)
          - ((q * ap.L_blk + 1 - win) - ap.s_skip) ≤ win + ap.L_blk + ap.s_skip - 2 by
            have := hv.L_blk_pos; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hle : q * ap.L_blk + 1 - win
          ≤ (q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 := by have := hv.L_blk_pos; omega
      have h1 := (out_outAt_step dep r p hle).2
      have hdiff : (((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 : ℕ) : ℝ)
          - ((q * ap.L_blk + 1 - win : ℕ) : ℝ) ≤ ((win + ap.L_blk - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show ((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1)
          - (q * ap.L_blk + 1 - win) ≤ win + ap.L_blk - 2 by have := hv.L_blk_pos; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (by
      have heq : win + ap.L_blk - 1 - 1 = win + ap.L_blk - 2 := by omega
      rw [heq])
    N_b
  exact hres

/-- Measurability of macro-frozen host-clock callback timestamps for speaker `r`. -/
private theorem out_tcbCh_measurable [DecidableEq H]
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (r : Fin R) (j : ℕ) :
    Measurable fun p : UnifiedSpace H R =>
      PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
        (PathSample.devHost dep (some (dep.device r)))
        (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            (PathSample.devHost dep (some (dep.device r))))
          (StreamingWorld.fifoMax (fun b' =>
            PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                dep (some (dep.device r)) b'
                (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')) j)) := by
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hmw := unifiedWorld_measurableWorld dep
  have hraw := (hmw.clock_read (dep.host r)).comp (measurable_id.prodMk (hmw.asked r j))
  have hcomp := hraw.comp (measurable_unifiedFreezeHyper Ph v)
  have heq : (fun p : UnifiedSpace H R =>
        PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          (PathSample.devHost dep (some (dep.device r)))
          (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
              (PathSample.devHost dep (some (dep.device r))))
            (StreamingWorld.fifoMax (fun b' =>
              PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b'
              + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                  dep (some (dep.device r)) b'
                  (PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b')) j)))
      = ((fun q : UnifiedSpace H R × Time => ((unifiedWorld dep q.1).clock (dep.host r)).read q.2)
          ∘ fun q => (q, ((unifiedWorld dep q).speaker r).asked j))
        ∘ unifiedFreezeHyper Ph v := by
    funext p
    have htB_eq : ∀ b', PathSample.requestAt (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) dep r b'
        = PathSample.requestAt (extractHyper p.1) (extractDyn p.2) dep r b' := fun b' =>
      unifiedFreezeHyper_clockDev_eq hPh v
        (fun _ _ hH hD' => requestAt_clockDev_only dep r b' hH hD') p
    simp only [Function.comp_apply]
    have h1 : ((unifiedWorld dep (unifiedFreezeHyper Ph v p)).clock (dep.host r)).read
          (((unifiedWorld dep (unifiedFreezeHyper Ph v p)).speaker r).asked j)
        = PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            (dep.host r) (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) (dep.host r))
              (PathSample.speakerPrePause (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) dep r j)) := rfl
    rw [h1, hhost]; unfold PathSample.speakerPrePause; dsimp only
    congr 1; congr 1
    exact congrFun (congrArg StreamingWorld.fifoMax (funext fun b' => by rw [htB_eq b'])) j
  rw [heq]; exact hcomp

open Classical in
/-- **Macro-frozen fixed-`ξ_os ≤ z_os` speaker `slowRing` bad/exit lintegral bounds**
(`unified_outSlow_bad_and_exit_at_xiOs_le`). -/
theorem unified_outSlow_bad_and_exit_at_xiOs_le [DecidableEq H]
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (r : Fin R)
    (hPh_os : Ph (.xiHostOs (dep.host r)))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs (dep.host r), hPh_os⟩ ≤ z_os)
    {ap : DevWinParams} {sp : DevSlowParams}
    (hva : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
    (hvs : DevSlowValid sp z_os knobs.devSlowCap
      (devSlowStride Nat.floor knobs.slowStrideDur
        ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate))
      (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate) ap.δ_cb)
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let D := (dep.devBlockSize (some (dep.device r)) : ℝ) / dep.rate
    let stride := devSlowStride Nat.floor knobs.slowStrideDur D
    let Good := fun p b => OutSlowGood dep knobs z_os ap sp r (unifiedFreezeHyper Ph v p) b
    let p_ch := devInstWinFailProb z_os knobs D ap
    let p_s := devInstSlowFailProb z_os knobs D ap.δ_cb sp
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch + p_s)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)
          + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ) + p_s / (sp.L_exit : ℝ)) + 4)) := by
  intro win D stride Good p_ch p_s
  set B := dep.devBlockSize (some (dep.device r))
  set span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  set tol := gateTol physRateBound win D
  have hhost : PathSample.devHost dep (some (dep.device r)) = dep.host r := dep.device_host r
  have hD : 0 < D := hva.D_pos
  have hspan_ge2 : 2 ≤ span_blk := by
    have h1 := knobs.devSlowCap.pos; have h2 := hvs.hstr
    have hmul : 2 ≤ ((knobs.devSlowCap : ℕ) + 1) * stride := by nlinarith
    dsimp only [span_blk, devSlowSpanBlk]; omega
  set L_step := Real.exp maxClockLogRate * D
  set L_base := Real.exp maxClockLogRate * (((span_blk + sp.L_exit - 2 : ℕ) : ℝ) * D)
  set L_cb := Real.exp maxClockLogRate * (((span_blk + sp.L_exit + sp.s_skip_s - 2 : ℕ) : ℝ) * D)
  set L_hf := ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) * L_step
  have hLhf_pos : 0 < L_hf := mul_pos (Nat.cast_pos.mpr (by have := hvs.hL_exit; omega))
    (mul_pos (Real.exp_pos _) hD)
  have hPh_os' : Ph (.xiHostOs (PathSample.devHost dep (some (dep.device r)))) :=
    hhost ▸ hPh_os
  have hv_os' : v ⟨.xiHostOs (PathSample.devHost dep (some (dep.device r))), hPh_os'⟩ ≤ z_os :=
    hv_os_cast v hhost hPh_os hv_os
  have hA := unified_outNoSlow_bad_and_exit_at_xiOs_le hPh v dep knobs r hPh_os hv_os hva N_b
  have hB := unified_devSlow_bad_and_exit_at_xiOs_le hPh v dep (some (dep.device r)) hPh_os'
    hv_os' (slowCap := knobs.devSlowCap) (stride := stride) (win := win) (tol := tol)
    (D := D) (δ_cb := ap.δ_cb) (L_step := L_step) (L_reg_s := L_base) (L_cb_s := L_cb)
    (L_h_f := L_hf) (L_bias_s := L_base) (L_h_s := L_base)
    (tBase := fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
    (t0 := fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
    (tRegLo := fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * sp.L_exit + 1 - span_blk) * B))
    (tRegHi := fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
      ((idx * sp.L_exit + sp.L_exit - 1) * B))
    hvs (by positivity) (by positivity) (by positivity) hLhf_pos (by positivity) (by positivity)
    (fun b => measurable_requestAt dep r b)
    (fun b _ _ hH hD' => requestAt_clockDev_only dep r b hH hD')
    (fun p {i k} hik => (out_requestAt_step dep r p hik).1)
    (fun p k => by
      have h1 := (out_requestAt_step dep r p (Nat.le_succ k)).2
      have hd : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hd, one_mul] at h1; exact h1)
    (fun b => (unifiedWorld_measurableWorld dep).out r (b * B))
    (fun b _ _ hH hD' => outAt_clockDev_only dep r (b * B) hH hD')
    (fun p {i k} hik => (out_outAt_step dep r p hik).1)
    (fun q => (unifiedWorld_measurableWorld dep).out r _)
    (fun q => (unifiedWorld_measurableWorld dep).out r _)
    (fun q _ _ hH hD' => outAt_clockDev_only dep r _ hH hD')
    (fun q _ _ hH hD' => outAt_clockDev_only dep r _ hH hD')
    (fun p q => (PathSample.outAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep r).monotone
      (Nat.mul_le_mul_right B (by have := hvs.hL_exit; omega)))
    (fun p q => by
      have hle : q * sp.L_exit + 1 - span_blk ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (out_outAt_step dep r p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - ((q * sp.L_exit + 1 - span_blk : ℕ) : ℝ) ≤ ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1) - (q * sp.L_exit + 1 - span_blk)
          ≤ span_blk + sp.L_exit - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hb0_ge : 2 * win + span_blk + sp.s_skip_s ≤ q * sp.L_exit := by
        have h1 : (2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1 ≤ q := hq
        have hdm := Nat.div_add_mod (2 * win + span_blk + sp.s_skip_s) sp.L_exit
        have hml := Nat.mod_lt (2 * win + span_blk + sp.s_skip_s) hvs.hL_exit
        have hmul := Nat.mul_le_mul_right sp.L_exit h1
        have hcomm : ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1) * sp.L_exit
            = sp.L_exit * ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit) + sp.L_exit := by ring
        omega
      have hle : (q * sp.L_exit + 1 - span_blk) - sp.s_skip_s ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (out_requestAt_step dep r p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - (((q * sp.L_exit + 1 - span_blk) - sp.s_skip_s : ℕ) : ℝ)
          ≤ ((span_blk + sp.L_exit + sp.s_skip_s - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1)
          - ((q * sp.L_exit + 1 - span_blk) - sp.s_skip_s)
          ≤ span_blk + sp.L_exit + sp.s_skip_s - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (by
      have heq : span_blk + sp.L_exit - 1 - 1 = span_blk + sp.L_exit - 2 := by omega
      rw [heq])
    (fun p q hq => by
      have hle : q * sp.L_exit + 1 - span_blk ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (out_outAt_step dep r p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - ((q * sp.L_exit + 1 - span_blk : ℕ) : ℝ) ≤ ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1) - (q * sp.L_exit + 1 - span_blk)
          ≤ span_blk + sp.L_exit - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hle : q * sp.L_exit + 1 - span_blk ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (out_requestAt_step dep r p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - ((q * sp.L_exit + 1 - span_blk : ℕ) : ℝ) ≤ ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1) - (q * sp.L_exit + 1 - span_blk)
          ≤ span_blk + sp.L_exit - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun j => out_tcbCh_measurable hPh v dep r j)
    N_b
  have hB' : HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          ¬ DevSlowGood dep (some (dep.device r)) knobs.devSlowCap stride win tol D
              (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
              (fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
              (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
                ((idx * sp.L_exit + 1 - span_blk) * B))
              (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
                ((idx * sp.L_exit + sp.L_exit - 1) * B))
              (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
              (fun q j => ((unifiedWorld dep q).speaker r).asked j)
              z_os ap.δ_cb sp (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * p_s
          + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ DevSlowGood dep (some (dep.device r)) knobs.devSlowCap stride win tol D
              (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
              (fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
              (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
                ((idx * sp.L_exit + 1 - span_blk) * B))
              (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
                ((idx * sp.L_exit + sp.L_exit - 1) * B))
              (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
              (fun q j => ((unifiedWorld dep q).speaker r).asked j)
              z_os ap.δ_cb sp (unifiedFreezeHyper Ph v p) (b - 1)
            ∧ DevSlowGood dep (some (dep.device r)) knobs.devSlowCap stride win tol D
              (fun q i => PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r i)
              (fun q i => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r (i * B))
              (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
                ((idx * sp.L_exit + 1 - span_blk) * B))
              (fun q idx => PathSample.outAt (extractHyper q.1) (extractDyn q.2) dep r
                ((idx * sp.L_exit + sp.L_exit - 1) * B))
              (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j)
              (fun q j => ((unifiedWorld dep q).speaker r).asked j)
              z_os ap.δ_cb sp (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_s / (sp.L_exit : ℝ)) + 2)) := by
    have heq_tcb : (fun (q : UnifiedSpace H R) (j : ℕ) => handledAt (PathSample.hostPaused
          (extractHyper q.1) (extractDyn q.2) (PathSample.devHost dep (some (dep.device r))))
          (StreamingWorld.fifoMax (fun b' => PathSample.requestAt (extractHyper q.1)
            (extractDyn q.2) dep r b' + PathSample.devCbJitter (extractHyper q.1) (extractDyn q.2)
              dep (some (dep.device r)) b' (PathSample.requestAt (extractHyper q.1)
                (extractDyn q.2) dep r b')) j))
        = (fun q j => ((unifiedWorld dep q).speaker r).asked j) := by
      funext q j; simp only [hhost]; rfl
    have heq_pre : (fun (q : UnifiedSpace H R) (j : ℕ) => StreamingWorld.fifoMax (fun b' =>
          PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r b'
          + PathSample.devCbJitter (extractHyper q.1) (extractDyn q.2) dep (some (dep.device r)) b'
              (PathSample.requestAt (extractHyper q.1) (extractDyn q.2) dep r b')) j)
        = (fun q j => PathSample.speakerPrePause (extractHyper q.1) (extractDyn q.2) dep r j) := rfl
    change HasMeasMajorant unifiedMeasure _ (ENNReal.ofReal ((N_b : ℝ) * p_s
        + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ)))
      ∧ HasMeasMajorant unifiedMeasure _ (ENNReal.ofReal ((N_b : ℝ) * (p_s / (sp.L_exit : ℝ)) + 2))
      at hB
    rw [heq_tcb, heq_pre] at hB; exact hB
  have hA' : HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          ¬ OutNoSlowGood dep knobs z_os ap r (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ OutNoSlowGood dep knobs z_os ap r (unifiedFreezeHyper Ph v p) (b - 1)
            ∧ OutNoSlowGood dep knobs z_os ap r (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2)) := hA
  have hpch0 : 0 ≤ p_ch := (devInstWinFailProb_bounds hva).1
  have hps0 : 0 ≤ p_s := (devInstSlowFailProb_bounds hvs).1
  have hkq0 : 0 ≤ komatsuTail ap.z_q := komatsuTail_nonneg ap.z_q
  have hcomb := and_bad_and_exit_hasMeasMajorant
    (by positivity) (by positivity) (by positivity) (by positivity) N_b hA' hB'
  have hle1 : (N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
        + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)
        + ((N_b : ℝ) * p_s
          + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ))
      ≤ (N_b : ℝ) * (komatsuTail ap.z_q + p_ch + p_s)
        + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)
        + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ) := by
    linarith
  have hle2 : (N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2 + ((N_b : ℝ) * (p_s / (sp.L_exit : ℝ)) + 2)
      ≤ (N_b : ℝ) * (p_ch / (ap.L_blk : ℝ) + p_s / (sp.L_exit : ℝ)) + 4 := by ring_nf; linarith
  refine ⟨(hcomb.1.mono fun p => ?_).le_bound (ENNReal.ofReal_le_ofReal hle1),
    (hcomb.2.mono fun p => ?_).le_bound (ENNReal.ofReal_le_ofReal hle2)⟩
  · exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞)) (congrArg Finset.card
      (Finset.filter_congr fun _ _ => Iff.rfl)))
  · exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞)) (congrArg Finset.card
      (Finset.filter_congr fun _ _ => Iff.rfl)))

end SpeakerDevInst

/-! ## Section 3: Capture-device instantiations (`CapNoSlowGood` & `CapSlowGood`) -/

section CaptureDevInst

/-- Pure-chunk fast-window goodness predicate for the capture device (`none`). -/
def CapNoSlowGood (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (z_os : ℝ)
    (ap : DevWinParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let B := dep.devBlockSize none
  DevWinGood dep none
    (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep ((i + 1) * B - 1))
    (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
    (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * ap.L_blk + 1 - win) * B))
    (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * ap.L_blk + ap.L_blk - 1) * B))
    (fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
    win z_os ap p b

/-- Pure-chunk fast-window + `slowRing` goodness predicate for the capture device (`none`). -/
def CapSlowGood [DecidableEq H] (dep : Deployment H R) (knobs : UnifiedKnobs ℝ) (z_os : ℝ)
    (ap : DevWinParams) (sp : DevSlowParams) (p : UnifiedSpace H R) (b : ℕ) : Prop :=
  let win := 2 * (knobs.devWinHalf : ℕ) + 1
  let B := dep.devBlockSize none
  let D := (B : ℝ) / dep.rate
  let stride := devSlowStride Nat.floor knobs.slowStrideDur D
  let span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  let tol := gateTol physRateBound win D
  CapNoSlowGood dep knobs z_os ap p b
    ∧ DevSlowGood dep none knobs.devSlowCap stride win tol D
        (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep ((i + 1) * B - 1))
        (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
        (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
          ((idx * sp.L_exit + 1 - span_blk) * B))
        (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
          ((idx * sp.L_exit + sp.L_exit - 1) * B))
        (fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
        (fun q j => (unifiedWorld dep q).source.handed j)
        z_os ap.δ_cb sp p b

/-- Helper: `captureAt ((· + 1) * B - 1)` step lower and upper bounds. -/
private theorem cap_tBase_step (dep : Deployment H R) (p : UnifiedSpace H R)
    {i k : ℕ} (hik : i ≤ k) :
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
      ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B - 1)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B - 1)
    ∧ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((k + 1) * B - 1)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B - 1)
      ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
  intro B D
  have hBpos : 0 < B := dep.devBlockSize_pos none
  have h1i : 1 ≤ (i + 1) * B := Nat.mul_pos (Nat.succ_pos i) hBpos
  have h1k : 1 ≤ (k + 1) * B := Nat.mul_pos (Nat.succ_pos k) hBpos
  have hnat : (i + 1) * B - 1 ≤ (k + 1) * B - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right B (Nat.add_le_add_right hik 1)) 1
  have hle : (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate
      ≤ (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (by exact_mod_cast hnat) dep.rate_pos.le
  have hdiff : (((k + 1) * B - 1 : ℕ) : ℝ) / dep.rate - (((i + 1) * B - 1 : ℕ) : ℝ) / dep.rate
      = ((k : ℝ) - (i : ℝ)) * D := by
    rw [Nat.cast_sub h1k, Nat.cast_sub h1i]; dsimp only [D]; push_cast; ring
  have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep none 0 hle
  rwa [hdiff] at hsb

/-- Helper: `captureAt (· * B)` step lower and upper bounds. -/
private theorem cap_t0_step (dep : Deployment H R) (p : UnifiedSpace H R)
    {i k : ℕ} (hik : i ≤ k) :
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    Real.exp (-maxClockLogRate) * (((k : ℝ) - (i : ℝ)) * D)
      ≤ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (k * B)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (i * B)
    ∧ PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (k * B)
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (i * B)
      ≤ Real.exp maxClockLogRate * (((k : ℝ) - (i : ℝ)) * D) := by
  intro B D
  have hle : ((i * B : ℕ) : ℝ) / dep.rate ≤ ((k * B : ℕ) : ℝ) / dep.rate :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right B hik) dep.rate_pos.le
  have hdiff : ((k * B : ℕ) : ℝ) / dep.rate - ((i * B : ℕ) : ℝ) / dep.rate
      = ((k : ℝ) - (i : ℝ)) * D := by dsimp only [D]; push_cast; ring
  have hsb := devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) (extractRegular p.1 p.2)
    dep none 0 hle
  rwa [hdiff] at hsb

/-- Helper: `captureAt ((j + 1) * B - 1) ≤ capturePrePause j`. -/
private theorem cap_base_le_pre (dep : Deployment H R) (p : UnifiedSpace H R) (j : ℕ) :
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((j + 1) * dep.devBlockSize none - 1)
      ≤ PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep j := by
  unfold PathSample.capturePrePause; dsimp only
  refine le_trans (le_add_of_nonneg_right (PathSample.devCbJitter_nonneg (extractHyper p.1)
    (extractDyn p.2) dep none j (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
      ((j + 1) * dep.devBlockSize none - 1)))) ?_
  exact StreamingWorld.le_fifoMax (fun b' =>
    PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
        ((b' + 1) * dep.devBlockSize none - 1)
      + PathSample.devCbJitter (extractHyper p.1) (extractDyn p.2) dep none b'
          (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
            ((b' + 1) * dep.devBlockSize none - 1))) j

/-- Helper: under `StaticClockOk`, clean capture callback delay implies `pauseGateAccepts = true`
and clean report error implies `unifiedCapSafeRep = reported`. -/
private theorem cap_clean_gate_and_safe [DecidableEq H] (dep : Deployment H R) {z_w z_sk : ℝ}
    {knobs : UnifiedKnobs ℝ} (p : UnifiedSpace H R)
    (hh : StaticClockHostOk z_w z_sk dep.sender p)
    (hd : StaticClockDevOk z_w z_sk none p)
    {δ_gate δ_safe ε_err : ℝ} (hδg0 : 0 ≤ δ_gate)
    (hgate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * δ_gate
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D
        ≤ gateTol physRateBound win D)
    (hhi :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      ε_err + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate
        ≤ devBiasTol knobs.biasTolFloor D (-D))
    (hlo :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * δ_safe
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate + ε_err
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D))) :
    let w := unifiedWorld dep p
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let tcbCh := fun i => (w.clock dep.sender).read (w.source.handed i)
    let trueRes := fun j =>
      PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
        (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * B)) - (j : ℝ) * D
    (∀ j, w.source.handed j
        - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((j + 1) * B - 1) ≤ δ_gate →
        pauseGateAccepts win (gateTol physRateBound win D) D tcbCh j = true)
    ∧ (∀ j, w.source.handed j
          - PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((j + 1) * B - 1)
            ≤ δ_safe →
        |PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep none j
            (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * B))
            (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep j)| ≤ ε_err →
        |unifiedCapSafeRep dep knobs w j - (j : ℝ) * D - trueRes j| ≤ ε_err) := by
  intro w win B D tcbCh trueRes
  have hBpos : 1 ≤ B := dep.devBlockSize_pos none
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg B) dep.rate_pos.le
  set sOff := D - 1 / dep.rate
  have hsOff_eq : ∀ i : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0
      ((i : ℝ) * D + sOff)
      = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((i + 1) * B - 1) := by
    intro i
    unfold PathSample.captureAt; congr 1
    have h1 : 1 ≤ (i + 1) * B := Nat.mul_pos (Nat.succ_pos i) hBpos
    rw [Nat.cast_sub h1]; dsimp only [D, sOff]; push_cast; ring
  have hge : ∀ i : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0
      ((i : ℝ) * D + sOff) ≤ w.source.handed i := fun i => by
    rw [hsOff_eq i]; exact w.source.handed_after i
  refine ⟨fun j hdel => ?_, fun j hdel herr => ?_⟩
  · exact staticClockOk_pauseGateAccepts_true_of_delay_le dep (x := none) hh hd hD0 hδg0 hgate hge
      (by rwa [hsOff_eq j])
  · set θ := extractHyper p.1; set ω := extractDyn p.2
    set ch := PathSample.hostReading θ ω dep.sender
    set κ := staticKappaEff z_w z_sk
    have hκ0 : 0 ≤ κ := by
      have : 0 ≤ |PathSample.hostLogRateAt θ ω dep.sender 0| := abs_nonneg _
      linarith [(staticClockHostOk_logRate_bounds hh 0).2.2]
    have hD_ge : 1 / dep.rate ≤ D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hBpos) dep.rate_pos.le
    have hha : PathSample.captureAt θ ω dep ((j + 1) * B - 1) ≤ w.source.handed j :=
      w.source.handed_after j
    have hcb_lo : 0 ≤ ch (w.source.handed j)
        - ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1)) := by
      have hsb := staticClockOk_hostReading_diff_bounds hh hha
      have hnn : 0 ≤ Real.exp (-κ) * (w.source.handed j
          - PathSample.captureAt θ ω dep ((j + 1) * B - 1)) :=
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hha)
      linarith [hsb.1]
    have hcb_hi : ch (w.source.handed j) - ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))
        ≤ Real.exp κ * δ_safe :=
      (staticClockOk_hostReading_diff_bounds hh hha).2.trans
        (mul_le_mul_of_nonneg_left hdel (Real.exp_pos _).le)
    have hdt_sub : (j : ℝ) * D ≤ (j : ℝ) * D + sOff := by dsimp only [sOff]; linarith
    have hdt_bds := staticClockOk_devTimeOf_sub_bounds dep hh hd 0 hdt_sub
    have hdt_diff : ((j : ℝ) * D + sOff) - (j : ℝ) * D = sOff := by ring
    rw [hdt_diff, hsOff_eq j] at hdt_bds
    have hcap0_eq : PathSample.devTimeOf θ ω dep none 0 ((j : ℝ) * D)
        = PathSample.captureAt θ ω dep (j * B) := by
      unfold PathSample.captureAt; congr 1; dsimp only [D]; push_cast; ring
    rw [hcap0_eq] at hdt_bds
    have hdt_le : PathSample.captureAt θ ω dep (j * B)
        ≤ PathSample.captureAt θ ω dep ((j + 1) * B - 1) := by
      have hs0 : 0 ≤ sOff := by dsimp only [sOff]; linarith
      have := mul_nonneg (Real.exp_pos (-κ)).le hs0; linarith [hdt_bds.1]
    have hch_bds := staticClockOk_hostReading_diff_bounds hh hdt_le
    have he2 : Real.exp κ * Real.exp κ = Real.exp (2 * κ) := by rw [← Real.exp_add]; congr 1; ring
    have he2m : Real.exp (-κ) * Real.exp (-κ) = Real.exp (-2 * κ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsOff_nn : 0 ≤ sOff := by dsimp only [sOff]; linarith
    have hch_hi : ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))
        - ch (PathSample.captureAt θ ω dep (j * B)) ≤ Real.exp (2 * κ) * sOff := by
      have h1 := hch_bds.2.trans (mul_le_mul_of_nonneg_left hdt_bds.2 (Real.exp_pos _).le)
      rwa [← mul_assoc, he2] at h1
    have hch_lo : Real.exp (-2 * κ) * sOff
        ≤ ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))
          - ch (PathSample.captureAt θ ω dep (j * B)) := by
      have h1 := (mul_le_mul_of_nonneg_left hdt_bds.1 (Real.exp_pos _).le).trans hch_bds.1
      rwa [← mul_assoc, he2m] at h1
    have hinv_le : 1 - Real.exp (-2 * κ) ≤ Real.exp (2 * κ) - 1 := by
      have hmul : (Real.exp (2 * κ) - 1) * (1 - Real.exp (-2 * κ)) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      have hprod : Real.exp (2 * κ) * Real.exp (-2 * κ) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hkap_nn : 0 ≤ Real.exp (2 * κ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    have hsOff_leD : sOff ≤ D := by dsimp only [sOff]; linarith [div_pos one_pos dep.rate_pos]
    have href_err : |(ch (PathSample.captureAt θ ω dep (j * B))
          - ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))) - (-D)|
        ≤ (Real.exp (2 * κ) - 1) * D + 1 / dep.rate := by
      have h1 : |ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))
          - ch (PathSample.captureAt θ ω dep (j * B)) - sOff| ≤ (Real.exp (2 * κ) - 1) * sOff := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 : (Real.exp (2 * κ) - 1) * sOff ≤ (Real.exp (2 * κ) - 1) * D :=
        mul_le_mul_of_nonneg_left hsOff_leD hkap_nn
      have hde : (ch (PathSample.captureAt θ ω dep (j * B))
          - ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))) - (-D)
          = -(ch (PathSample.captureAt θ ω dep ((j + 1) * B - 1))
              - ch (PathSample.captureAt θ ω dep (j * B)) - sOff) + 1 / dep.rate := by
        dsimp only [sOff]; ring
      rw [hde]
      exact (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact h1.trans h2)
        (by rw [abs_of_pos (div_pos one_pos dep.rate_pos)]))
    obtain ⟨hr1, hr2⟩ := abs_le.mp href_err
    obtain ⟨he1, he2'⟩ := abs_le.mp herr
    have hsafe_eq : unifiedCapSafeRep dep knobs w j = w.source.reported j := by
      unfold unifiedCapSafeRep; dsimp only
      change devSafeReport knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D)) (-D)
        (ch (w.source.handed j)) (ch (PathSample.captureAt θ ω dep (j * B))
          + PathSample.devTotalReportErr θ ω dep none j (PathSample.captureAt θ ω dep (j * B))
              (PathSample.capturePrePause θ ω dep j)) = _
      exact devSafeReport_eq_self_of_bounds (by linarith) (by linarith)
    rw [hsafe_eq]
    have hsub : w.source.reported j - (j : ℝ) * D - trueRes j
        = PathSample.devTotalReportErr θ ω dep none j (PathSample.captureAt θ ω dep (j * B))
            (PathSample.capturePrePause θ ω dep j) := by
      change (ch (PathSample.captureAt θ ω dep (j * B)) + _) - _
        - (ch (PathSample.captureAt θ ω dep (j * B)) - _) = _
      ring
    rw [hsub]; exact herr

/-- **Deterministic `noSlow` capture raw + clamped read-error theorem
(`capNoSlowGood_implies_readErr`).** -/
theorem capNoSlowGood_implies_readErr [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} {z_os z_w z_sk : ℝ} {ap : DevWinParams}
    (hv : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (p : UnifiedSpace H R) {stride b : ℕ}
    (hxos : p.1 (.xiHostOs dep.sender) ≤ z_os)
    (hh : StaticClockHostOk z_w z_sk dep.sender p)
    (hd : StaticClockDevOk z_w z_sk none p)
    (hgate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D
        ≤ gateTol physRateBound win D)
    (hhi :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      ε + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate
        ≤ devBiasTol knobs.biasTolFloor D (-D))
    (hlo :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate + ε
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D)))
    (hgood : CapNoSlowGood dep knobs z_os ap p b)
    (slowRing : List (ℕ × ℝ)) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let ring := deviceRing (2 * win) (fun i => (w.clock dep.sender).read (w.source.handed i))
      (unifiedCapSafeRep dep knobs w) b
    let now := (w.clock dep.sender).read (w.source.handed b)
    let capErr := devInstNoSlowReadErr z_os z_w z_sk knobs D 0 ap
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride
        (gateTol physRateBound win D) D ring slowRing).1 = some e
      ∧ |e.readAt dep.rate D (b * B) - (w.clock dep.sender).read (w.source.capture (b * B))|
          ≤ capErr
      ∧ (w.source.kept b = true →
          |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
              - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr) := by
  classical
  intro w cfg win B D ring now capErr
  have hD : 0 < D := hv.D_pos
  have hε0 : 0 ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb :=
    devChernoffErrCore_nonneg hv.z_g_nonneg hv.δ_cb_pos.le
  obtain ⟨_, hmaj_raw, htail_raw⟩ := devWinGood_imp_maj_and_tail dep none hv p hxos
    (cap_base_le_pre dep p)
    (fun {i j} hij => (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right B hij))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hb_ge : (b / ap.L_blk) * ap.L_blk ≤ b := Nat.div_mul_le_self b ap.L_blk
      have hb_lt : b < (b / ap.L_blk + 1) * ap.L_blk := by
        have hdm : ap.L_blk * (b / ap.L_blk) + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
        have hml := Nat.mod_lt b hv.L_blk_pos
        have hcomm : (b / ap.L_blk + 1) * ap.L_blk = ap.L_blk * (b / ap.L_blk) + ap.L_blk := by ring
        omega
      have hcomm2 : (b / ap.L_blk + 1) * ap.L_blk = (b / ap.L_blk) * ap.L_blk + ap.L_blk := by ring
      have hmo := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone
      exact ⟨hmo (Nat.mul_le_mul_right B (by omega)),
        hmo (Nat.mul_le_mul_right B (by have := hv.L_blk_pos; omega))⟩)
    hgood
  obtain ⟨hclean_g, hclean_s⟩ := cap_clean_gate_and_safe dep p hh hd hv.δ_cb_pos.le hgate hhi hlo
  have htr_eq : ∀ j : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0
      ((j : ℝ) * D + 0) = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * B) :=
    fun j => by unfold PathSample.captureAt; congr 1; dsimp only [D, B]; push_cast; ring
  have hmaj : win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      pauseGateAccepts win (gateTol physRateBound win D) D
        (fun i => (w.clock dep.sender).read (w.source.handed i)) j = true
      ∧ |unifiedCapSafeRep dep knobs w j - (j : ℝ) * D
          - (PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
              (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0
                ((j : ℝ) * D + 0)) - (j : ℝ) * D)|
        ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb).card := by
    refine lt_of_lt_of_le hmaj_raw (Finset.card_le_card fun j hj => ?_)
    obtain ⟨hj_icc, hdel, herr⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj_icc, hclean_g j hdel, ?_⟩
    simpa only [htr_eq j] using hclean_s j hdel herr
  have htail : ∃ j ∈ Finset.Icc (b + 1 - min win (devWinTailGap ap + 1)) b,
      pauseGateAccepts win (gateTol physRateBound win D) D
        (fun i => (w.clock dep.sender).read (w.source.handed i)) j = true := by
    obtain ⟨j, hj, hdel⟩ := htail_raw
    exact ⟨j, hj, hclean_g j hdel⟩
  obtain ⟨e, he, herr_nom⟩ := deviceFilterWithSlow_noSlow_readErr dep (x := none) hh hd
    (knobs := knobs) (stride := stride) (b := b) (tailGap := devWinTailGap ap)
    (D := D) (t₀ := 0) (sOff := 0) (tol := gateTol physRateBound win D)
    (ε_err := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb)
    hD hε0 slowRing hmaj htail
  have hnom_eq : ((b * B : ℕ) : ℝ) / dep.rate = (b : ℝ) * D := by dsimp only [D]; push_cast; ring
  have hraw : |e.readAt dep.rate D (b * B)
      - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr := by
    have h0 := herr_nom ((b : ℝ) * D) (by rw [sub_self, abs_zero]; exact hD.le)
    rw [sub_self, abs_zero] at h0
    have hread : e.readAt dep.rate D (b * B)
        = e.origin + (b : ℝ) * D + e.devSlope * ((b : ℝ) * D - (e.refBlock : ℝ) * D) := by
      unfold DevEst.readAt; rw [hnom_eq]
    rw [hread]
    rw [htr_eq b] at h0; exact h0
  exact ⟨e, he, hraw, capRead_clamp_preserve_err dep p b hraw⟩

/-- **Deterministic `slowRing` capture raw + clamped read-error theorem
(`capSlowGood_implies_readErr`).** -/
theorem capSlowGood_implies_readErr [DecidableEq H] (dep : Deployment H R)
    {knobs : UnifiedKnobs ℝ} {z_os z_w z_sk : ℝ} {ap : DevWinParams} {sp : DevSlowParams}
    (hva : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (hvs : DevSlowValid sp z_os knobs.devSlowCap
      (devSlowStride Nat.floor knobs.slowStrideDur ((dep.devBlockSize none : ℝ) / dep.rate))
      (2 * (knobs.devWinHalf : ℕ) + 1) ((dep.devBlockSize none : ℝ) / dep.rate) ap.δ_cb)
    (hminA : 2 ≤ (knobs.slowMinAnchors : ℕ))
    (hcap_ge : (knobs.slowMinAnchors : ℕ) ≤ (knobs.devSlowCap : ℕ))
    (hs₀_skew : Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1 ≤ maxRelSkew)
    (p : UnifiedSpace H R) {b : ℕ}
    (hxos : p.1 (.xiHostOs dep.sender) ≤ z_os)
    (hh : StaticClockHostOk z_w z_sk dep.sender p)
    (hd : StaticClockDevOk z_w z_sk none p)
    (hgate :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (win : ℝ) * (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D
        ≤ gateTol physRateBound win D)
    (hhi :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      ε + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate
        ≤ devBiasTol knobs.biasTolFloor D (-D))
    (hlo :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb
      Real.exp (staticKappaEff z_w z_sk) * ap.δ_cb
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate + ε
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D)))
    (hhi_s :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε_s := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h)
      ε_s + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate
        ≤ devBiasTol knobs.biasTolFloor D (-D))
    (hlo_s :
      let D := (dep.devBlockSize none : ℝ) / dep.rate
      let ε_s := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h)
      Real.exp (staticKappaEff z_w z_sk) * (sp.δ_cb_s + sp.P_h)
        + (Real.exp (2 * staticKappaEff z_w z_sk) - 1) * D + 1 / dep.rate + ε_s
        ≤ max knobs.cbJitterTol (devBiasTol knobs.biasTolFloor D (-D)))
    (hgood : CapSlowGood dep knobs z_os ap sp p b) :
    let w := unifiedWorld dep p
    let cfg := UnifiedConfig.ofDeployment dep
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let B := dep.devBlockSize none
    let D := (B : ℝ) / dep.rate
    let stride := devSlowStride Nat.floor knobs.slowStrideDur D
    let tol := gateTol physRateBound win D
    let tcbCh := fun i => (w.clock dep.sender).read (w.source.handed i)
    let ring := deviceRing (2 * win) tcbCh (unifiedCapSafeRep dep knobs w) b
    let slowRing := devSlowRingAt knobs.devSlowCap stride win tol D tcbCh
      (unifiedCapSafeRep dep knobs w) b
    let now := (w.clock dep.sender).read (w.source.handed b)
    let capErr := devInstSlowReadErr z_os z_w z_sk knobs D 0 ap sp
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride tol D ring
        slowRing).1 = some e
      ∧ |e.readAt dep.rate D (b * B) - (w.clock dep.sender).read (w.source.capture (b * B))|
          ≤ capErr
      ∧ (w.source.kept b = true →
          |max (now - 2 * cfg.capBufDur) (min now (e.readAt dep.rate D (b * B)))
              - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr) := by
  classical
  intro w cfg win B D stride tol tcbCh ring slowRing now capErr
  have hD : 0 < D := hva.D_pos
  have hε0 : 0 ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb :=
    devChernoffErrCore_nonneg hva.z_g_nonneg hva.δ_cb_pos.le
  have hεs0 : 0 ≤ devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h) :=
    devChernoffErrCore_nonneg hvs.hzg (by linarith [hvs.hδ_s, hvs.hP_h])
  have htr_eq : ∀ j : ℕ, PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0
      ((j : ℝ) * D + 0) = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep (j * B) :=
    fun j => by unfold PathSample.captureAt; congr 1; dsimp only [D, B]; push_cast; ring
  obtain ⟨_, hmaj_raw, htail_raw⟩ := devWinGood_imp_maj_and_tail dep none hva p hxos
    (cap_base_le_pre dep p)
    (fun {i j} hij => (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right B hij))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hb_ge : (b / ap.L_blk) * ap.L_blk ≤ b := Nat.div_mul_le_self b ap.L_blk
      have hb_lt : b < (b / ap.L_blk + 1) * ap.L_blk := by
        have hdm : ap.L_blk * (b / ap.L_blk) + b % ap.L_blk = b := Nat.div_add_mod b ap.L_blk
        have hml := Nat.mod_lt b hva.L_blk_pos
        have hcomm : (b / ap.L_blk + 1) * ap.L_blk = ap.L_blk * (b / ap.L_blk) + ap.L_blk := by ring
        omega
      have hcomm2 : (b / ap.L_blk + 1) * ap.L_blk = (b / ap.L_blk) * ap.L_blk + ap.L_blk := by ring
      have hmo := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone
      exact ⟨hmo (Nat.mul_le_mul_right B (by omega)),
        hmo (Nat.mul_le_mul_right B (by have := hva.L_blk_pos; omega))⟩)
    hgood.1
  obtain ⟨hclean_g, hclean_s⟩ := cap_clean_gate_and_safe dep p hh hd hva.δ_cb_pos.le hgate hhi hlo
  obtain ⟨_, hclean_ss⟩ := cap_clean_gate_and_safe dep p hh hd hva.δ_cb_pos.le hgate hhi_s hlo_s
  have hmaj : win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
      pauseGateAccepts win tol D tcbCh j = true
      ∧ |unifiedCapSafeRep dep knobs w j - (j : ℝ) * D
          - (PathSample.hostReading (extractHyper p.1) (extractDyn p.2) dep.sender
              (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0
                ((j : ℝ) * D + 0)) - (j : ℝ) * D)|
        ≤ devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb).card := by
    refine lt_of_lt_of_le hmaj_raw (Finset.card_le_card fun j hj => ?_)
    obtain ⟨hj_icc, hdel, herr⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj_icc, hclean_g j hdel, ?_⟩
    simpa only [htr_eq j] using hclean_s j hdel herr
  have htail : ∃ j ∈ Finset.Icc (b + 1 - min win (devWinTailGap ap + 1)) b,
      pauseGateAccepts win tol D tcbCh j = true := by
    obtain ⟨j, hj, hdel⟩ := htail_raw
    exact ⟨j, hj, hclean_g j hdel⟩
  set span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  have hsr_props := devSlowGood_imp_sr_props dep none knobs.devSlowCap hvs (b := b)
    (tBase := fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((i + 1) * B - 1))
    (t0 := fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
    (tRegLo := fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * sp.L_exit + 1 - span_blk) * B))
    (tRegHi := fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * sp.L_exit + sp.L_exit - 1) * B))
    (qPre := fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
    (safeRep := fun q => unifiedCapSafeRep dep knobs (unifiedWorld dep q))
    (trueRes := fun q j =>
      PathSample.hostReading (extractHyper q.1) (extractDyn q.2) dep.sender
        (PathSample.devTimeOf (extractHyper q.1) (extractDyn q.2) dep none 0
          ((j : ℝ) * D + 0)) - (j : ℝ) * D)
    p hxos hgood.1.1 (cap_base_le_pre dep p)
    (fun j hj1 hj2 => by
      have hmo := (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
        (extractRegular p.1 p.2) dep).monotone
      have hcomm : (b / sp.L_exit + 1) * sp.L_exit = (b / sp.L_exit) * sp.L_exit + sp.L_exit := by
        ring
      exact ⟨hmo (Nat.mul_le_mul_right B hj1),
        hmo (Nat.mul_le_mul_right B (by have := hvs.hL_exit; omega))⟩)
    (fun j _ hdel => hclean_g j hdel)
    (fun j hdel herr => by simpa only [htr_eq j] using hclean_ss j hdel herr)
    hgood.2
  have hsr_eq : devSlowStep knobs.devSlowCap stride win tol D tcbCh
        (unifiedCapSafeRep dep knobs w) b slowRing
      = devSlowRingAt knobs.devSlowCap stride win tol D
          (fun j => PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
            (PathSample.devHost dep none)
            (handledAt (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
              (PathSample.devHost dep none))
              (PathSample.capturePrePause (extractHyper p.1) (extractDyn p.2) dep j)))
          (unifiedCapSafeRep dep knobs w) (b + 1) := rfl
  obtain ⟨e, he, herr_nom⟩ := deviceFilterWithSlow_slowRing_readErr dep (x := none) hh hd hs₀_skew
    (knobs := knobs) (stride := stride) (b := b) (tailGap := devWinTailGap ap)
    (D := D) (t₀ := 0) (sOff := 0) (tol := tol)
    (ε_err := devChernoffErrCore z_os ap.z_r ap.z_q ap.z_p ap.z_g ap.δ_cb)
    (ε_slow := devChernoffErrCore z_os sp.z_r_s ap.z_q sp.z_p_s sp.z_g_s (sp.δ_cb_s + sp.P_h))
    hD hvs.hstr hε0 hεs0 hminA
    (by rw [hsr_eq, hsr_props.1]; exact hcap_ge)
    (list_gap_of_eq hsr_eq hsr_props.2.1)
    (by rw [hsr_eq]; exact hsr_props.2.2)
    hmaj htail
  have hnom_eq : ((b * B : ℕ) : ℝ) / dep.rate = (b : ℝ) * D := by dsimp only [D]; push_cast; ring
  have hraw : |e.readAt dep.rate D (b * B)
      - (w.clock dep.sender).read (w.source.capture (b * B))| ≤ capErr := by
    have h0 := herr_nom ((b : ℝ) * D) (by rw [sub_self, abs_zero]; exact hD.le)
    rw [sub_self, abs_zero, hsr_eq, hsr_props.1] at h0
    have hread : e.readAt dep.rate D (b * B)
        = e.origin + (b : ℝ) * D + e.devSlope * ((b : ℝ) * D - (e.refBlock : ℝ) * D) := by
      unfold DevEst.readAt; rw [hnom_eq]
    rw [hread]
    rw [htr_eq b] at h0; exact h0
  exact ⟨e, he, hraw, capRead_clamp_preserve_err dep p b hraw⟩

open Classical in
/-- **Macro-frozen fixed-`ξ_os ≤ z_os` capture `noSlow` bad-block and exit-block lintegral bounds**
(`unified_capNoSlow_bad_and_exit_at_xiOs_le`). -/
theorem unified_capNoSlow_bad_and_exit_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    (hPh_os : Ph (.xiHostOs dep.sender))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs dep.sender, hPh_os⟩ ≤ z_os)
    {ap : DevWinParams}
    (hv : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let D := (dep.devBlockSize none : ℝ) / dep.rate
    let Good := fun p b => CapNoSlowGood dep knobs z_os ap (unifiedFreezeHyper Ph v p) b
    let p_ch := devInstWinFailProb z_os knobs D ap
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2)) := by
  intro win D Good p_ch
  set B := dep.devBlockSize none
  have hD : 0 < D := hv.D_pos
  have hwin3 : 3 ≤ win := by have := knobs.devWinHalf.pos; dsimp only [win]; omega
  set L_step := Real.exp maxClockLogRate * D
  set L_base := Real.exp maxClockLogRate * (((win + ap.L_blk - 2 : ℕ) : ℝ) * D)
  set L_cb := Real.exp maxClockLogRate * (((win + ap.L_blk + ap.s_skip - 2 : ℕ) : ℝ) * D)
  set L_h := ((win + ap.L_blk - 2 : ℕ) : ℝ) * L_step
  have hLh_pos : 0 < L_h := mul_pos (Nat.cast_pos.mpr (by have := hv.L_blk_pos; omega))
    (mul_pos (Real.exp_pos _) hD)
  exact unified_devWin_bad_and_exit_at_xiOs_le hPh v dep none hPh_os hv_os
    (tBase := fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((i + 1) * B - 1))
    (t0 := fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
    (tRegLo := fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * ap.L_blk + 1 - win) * B))
    (tRegHi := fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * ap.L_blk + ap.L_blk - 1) * B))
    (L_step := L_step) (L_reg := L_base) (L_ch_cb := L_cb) (L_ch_bias := L_base) (L_ch_h := L_h)
    hv (by positivity) (by positivity) (by positivity) (by positivity) hLh_pos
    (fun b => measurable_captureAt dep ((b + 1) * B - 1))
    (fun b _ _ hH hD' => captureAt_clockDev_only dep ((b + 1) * B - 1) hH hD')
    (fun p {i k} hik => (cap_tBase_step dep p hik).1)
    (fun p k => by
      have h1 := (cap_tBase_step dep p (Nat.le_succ k)).2
      have hd : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hd, one_mul] at h1; exact h1)
    (fun b => measurable_captureAt dep (b * B))
    (fun b _ _ hH hD' => captureAt_clockDev_only dep (b * B) hH hD')
    (fun p {i k} hik => (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep).monotone (Nat.mul_le_mul_right B hik))
    (fun q => measurable_captureAt dep _)
    (fun q => measurable_captureAt dep _)
    (fun q _ _ hH hD' => captureAt_clockDev_only dep _ hH hD')
    (fun q _ _ hH hD' => captureAt_clockDev_only dep _ hH hD')
    (fun p q => (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep).monotone
      (Nat.mul_le_mul_right B (by have := hv.L_blk_pos; omega)))
    (fun p q => by
      have hle : q * ap.L_blk + 1 - win ≤ q * ap.L_blk + ap.L_blk - 1 := by
        have := hv.L_blk_pos; omega
      have h1 := (cap_t0_step dep p hle).2
      have hdiff : ((q * ap.L_blk + ap.L_blk - 1 : ℕ) : ℝ) - ((q * ap.L_blk + 1 - win : ℕ) : ℝ)
          ≤ ((win + ap.L_blk - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]; exact_mod_cast (show (q * ap.L_blk + ap.L_blk - 1)
          - (q * ap.L_blk + 1 - win) ≤ win + ap.L_blk - 2 by have := hv.L_blk_pos; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hqL : 2 * win + ap.s_skip ≤ q * ap.L_blk := by
        have h1 : (2 * win + ap.s_skip) / ap.L_blk + 1 ≤ q := hq
        have hdm := Nat.div_add_mod (2 * win + ap.s_skip) ap.L_blk
        have hml := Nat.mod_lt (2 * win + ap.s_skip) hv.L_blk_pos
        have hmul := Nat.mul_le_mul_right ap.L_blk h1
        have hcomm : ((2 * win + ap.s_skip) / ap.L_blk + 1) * ap.L_blk
            = ap.L_blk * ((2 * win + ap.s_skip) / ap.L_blk) + ap.L_blk := by ring
        omega
      have hle : (q * ap.L_blk + 1 - win) - ap.s_skip
          ≤ (q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 := by have := hv.L_blk_pos; omega
      have h1 := (cap_tBase_step dep p hle).2
      have hdiff : (((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 : ℕ) : ℝ)
          - (((q * ap.L_blk + 1 - win) - ap.s_skip : ℕ) : ℝ)
          ≤ ((win + ap.L_blk + ap.s_skip - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show ((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1)
          - ((q * ap.L_blk + 1 - win) - ap.s_skip) ≤ win + ap.L_blk + ap.s_skip - 2 by
            have := hv.L_blk_pos; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hle : q * ap.L_blk + 1 - win
          ≤ (q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 := by have := hv.L_blk_pos; omega
      have h1 := (cap_t0_step dep p hle).2
      have hdiff : (((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1 : ℕ) : ℝ)
          - ((q * ap.L_blk + 1 - win : ℕ) : ℝ) ≤ ((win + ap.L_blk - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show ((q * ap.L_blk + 1 - win) + (win + ap.L_blk - 1) - 1)
          - (q * ap.L_blk + 1 - win) ≤ win + ap.L_blk - 2 by have := hv.L_blk_pos; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (by
      have heq : win + ap.L_blk - 1 - 1 = win + ap.L_blk - 2 := by omega
      rw [heq])
    N_b

/-- Measurability of macro-frozen host-clock callback timestamps for capture (`none`). -/
private theorem cap_tcbCh_measurable [DecidableEq H]
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (j : ℕ) :
    let B := dep.devBlockSize none
    Measurable fun p : UnifiedSpace H R =>
      PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
        dep.sender
        (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep.sender)
          (StreamingWorld.fifoMax (fun b' =>
            PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b' + 1) * B - 1)
            + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                dep none b' (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                  ((b' + 1) * B - 1))) j)) := by
  intro B
  have hmw := unifiedWorld_measurableWorld dep
  have hraw := (hmw.clock_read dep.sender).comp (measurable_id.prodMk (hmw.handed j))
  have hcomp := hraw.comp (measurable_unifiedFreezeHyper Ph v)
  have heq : (fun p : UnifiedSpace H R =>
        PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
          dep.sender
          (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
              dep.sender)
            (StreamingWorld.fifoMax (fun b' =>
              PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b' + 1) * B - 1)
              + PathSample.devCbJitter (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
                  dep none b' (PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep
                    ((b' + 1) * B - 1))) j)))
      = ((fun q : UnifiedSpace H R × Time => ((unifiedWorld dep q.1).clock dep.sender).read q.2)
          ∘ fun q => (q, (unifiedWorld dep q).source.handed j))
        ∘ unifiedFreezeHyper Ph v := by
    funext p
    have htB_eq : ∀ b', PathSample.captureAt (extractHyper (hyperFreeze Ph v p.1))
          (extractDyn p.2) dep ((b' + 1) * B - 1)
        = PathSample.captureAt (extractHyper p.1) (extractDyn p.2) dep ((b' + 1) * B - 1) :=
      fun b' => unifiedFreezeHyper_clockDev_eq hPh v
        (fun _ _ hH hD' => captureAt_clockDev_only dep ((b' + 1) * B - 1) hH hD') p
    simp only [Function.comp_apply]
    have h1 : ((unifiedWorld dep (unifiedFreezeHyper Ph v p)).clock dep.sender).read
          ((unifiedWorld dep (unifiedFreezeHyper Ph v p)).source.handed j)
        = PathSample.hostReading (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2)
            dep.sender (handledAt (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
              (extractDyn p.2) dep.sender)
              (PathSample.capturePrePause (extractHyper (hyperFreeze Ph v p.1))
                (extractDyn p.2) dep j)) := rfl
    rw [h1]; unfold PathSample.capturePrePause; dsimp only
    congr 1; congr 1
    exact congrFun (congrArg StreamingWorld.fifoMax (funext fun b' => by rw [htB_eq b'])) j
  rw [heq]; exact hcomp

open Classical in
/-- **Macro-frozen fixed-`ξ_os ≤ z_os` capture `slowRing` bad/exit lintegral bounds**
(`unified_capSlow_bad_and_exit_at_xiOs_le`). -/
theorem unified_capSlow_bad_and_exit_at_xiOs_le [DecidableEq H]
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (dep : Deployment H R) (knobs : UnifiedKnobs ℝ)
    (hPh_os : Ph (.xiHostOs dep.sender))
    {z_os : ℝ} (hv_os : v ⟨.xiHostOs dep.sender, hPh_os⟩ ≤ z_os)
    {ap : DevWinParams} {sp : DevSlowParams}
    (hva : DevWinValid ap z_os (2 * (knobs.devWinHalf : ℕ) + 1)
      ((dep.devBlockSize none : ℝ) / dep.rate))
    (hvs : DevSlowValid sp z_os knobs.devSlowCap
      (devSlowStride Nat.floor knobs.slowStrideDur ((dep.devBlockSize none : ℝ) / dep.rate))
      (2 * (knobs.devWinHalf : ℕ) + 1) ((dep.devBlockSize none : ℝ) / dep.rate) ap.δ_cb)
    (N_b : ℕ) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let D := (dep.devBlockSize none : ℝ) / dep.rate
    let stride := devSlowStride Nat.floor knobs.slowStrideDur D
    let Good := fun p b => CapSlowGood dep knobs z_os ap sp (unifiedFreezeHyper Ph v p) b
    let p_ch := devInstWinFailProb z_os knobs D ap
    let p_s := devInstSlowFailProb z_os knobs D ap.δ_cb sp
    HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b => ¬ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch + p_s)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)
          + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ Good p (b - 1) ∧ Good p b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ) + p_s / (sp.L_exit : ℝ)) + 4)) := by
  intro win D stride Good p_ch p_s
  set B := dep.devBlockSize none
  set span_blk := devSlowSpanBlk knobs.devSlowCap stride sp
  set tol := gateTol physRateBound win D
  have hD : 0 < D := hva.D_pos
  have hspan_ge2 : 2 ≤ span_blk := by
    have h1 := knobs.devSlowCap.pos; have h2 := hvs.hstr
    have hmul : 2 ≤ ((knobs.devSlowCap : ℕ) + 1) * stride := by nlinarith
    dsimp only [span_blk, devSlowSpanBlk]; omega
  set L_step := Real.exp maxClockLogRate * D
  set L_base := Real.exp maxClockLogRate * (((span_blk + sp.L_exit - 2 : ℕ) : ℝ) * D)
  set L_cb := Real.exp maxClockLogRate * (((span_blk + sp.L_exit + sp.s_skip_s - 2 : ℕ) : ℝ) * D)
  set L_hf := ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) * L_step
  have hLhf_pos : 0 < L_hf := mul_pos (Nat.cast_pos.mpr (by have := hvs.hL_exit; omega))
    (mul_pos (Real.exp_pos _) hD)
  have hA := unified_capNoSlow_bad_and_exit_at_xiOs_le hPh v dep knobs hPh_os hv_os hva N_b
  have hB := unified_devSlow_bad_and_exit_at_xiOs_le hPh v dep none hPh_os hv_os
    (slowCap := knobs.devSlowCap) (stride := stride) (win := win) (tol := tol)
    (D := D) (δ_cb := ap.δ_cb) (L_step := L_step) (L_reg_s := L_base) (L_cb_s := L_cb)
    (L_h_f := L_hf) (L_bias_s := L_base) (L_h_s := L_base)
    (tBase := fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((i + 1) * B - 1))
    (t0 := fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
    (tRegLo := fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * sp.L_exit + 1 - span_blk) * B))
    (tRegHi := fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
      ((idx * sp.L_exit + sp.L_exit - 1) * B))
    hvs (by positivity) (by positivity) (by positivity) hLhf_pos (by positivity) (by positivity)
    (fun b => measurable_captureAt dep ((b + 1) * B - 1))
    (fun b _ _ hH hD' => captureAt_clockDev_only dep ((b + 1) * B - 1) hH hD')
    (fun p {i k} hik => (cap_tBase_step dep p hik).1)
    (fun p k => by
      have h1 := (cap_tBase_step dep p (Nat.le_succ k)).2
      have hd : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hd, one_mul] at h1; exact h1)
    (fun b => measurable_captureAt dep (b * B))
    (fun b _ _ hH hD' => captureAt_clockDev_only dep (b * B) hH hD')
    (fun p {i k} hik => (cap_t0_step dep p hik).1)
    (fun q => measurable_captureAt dep _)
    (fun q => measurable_captureAt dep _)
    (fun q _ _ hH hD' => captureAt_clockDev_only dep _ hH hD')
    (fun q _ _ hH hD' => captureAt_clockDev_only dep _ hH hD')
    (fun p q => (PathSample.captureAt_strictMono (extractHyper p.1) (extractDyn p.2)
      (extractRegular p.1 p.2) dep).monotone
      (Nat.mul_le_mul_right B (by have := hvs.hL_exit; omega)))
    (fun p q => by
      have hle : q * sp.L_exit + 1 - span_blk ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (cap_t0_step dep p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - ((q * sp.L_exit + 1 - span_blk : ℕ) : ℝ) ≤ ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1) - (q * sp.L_exit + 1 - span_blk)
          ≤ span_blk + sp.L_exit - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hb0_ge : 2 * win + span_blk + sp.s_skip_s ≤ q * sp.L_exit := by
        have h1 : (2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1 ≤ q := hq
        have hdm := Nat.div_add_mod (2 * win + span_blk + sp.s_skip_s) sp.L_exit
        have hml := Nat.mod_lt (2 * win + span_blk + sp.s_skip_s) hvs.hL_exit
        have hmul := Nat.mul_le_mul_right sp.L_exit h1
        have hcomm : ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit + 1) * sp.L_exit
            = sp.L_exit * ((2 * win + span_blk + sp.s_skip_s) / sp.L_exit) + sp.L_exit := by ring
        omega
      have hle : (q * sp.L_exit + 1 - span_blk) - sp.s_skip_s ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (cap_tBase_step dep p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - (((q * sp.L_exit + 1 - span_blk) - sp.s_skip_s : ℕ) : ℝ)
          ≤ ((span_blk + sp.L_exit + sp.s_skip_s - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1)
          - ((q * sp.L_exit + 1 - span_blk) - sp.s_skip_s)
          ≤ span_blk + sp.L_exit + sp.s_skip_s - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (by
      have heq : span_blk + sp.L_exit - 1 - 1 = span_blk + sp.L_exit - 2 := by omega
      rw [heq])
    (fun p q hq => by
      have hle : q * sp.L_exit + 1 - span_blk ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (cap_t0_step dep p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - ((q * sp.L_exit + 1 - span_blk : ℕ) : ℝ) ≤ ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1) - (q * sp.L_exit + 1 - span_blk)
          ≤ span_blk + sp.L_exit - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun p q hq => by
      have hle : q * sp.L_exit + 1 - span_blk ≤ q * sp.L_exit + sp.L_exit - 1 := by
        have := hvs.hL_exit; omega
      have h1 := (cap_tBase_step dep p hle).2
      have hdiff : ((q * sp.L_exit + sp.L_exit - 1 : ℕ) : ℝ)
          - ((q * sp.L_exit + 1 - span_blk : ℕ) : ℝ) ≤ ((span_blk + sp.L_exit - 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sub hle]
        exact_mod_cast (show (q * sp.L_exit + sp.L_exit - 1) - (q * sp.L_exit + 1 - span_blk)
          ≤ span_blk + sp.L_exit - 2 by have := hvs.hL_exit; omega)
      exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff hD.le)
        (Real.exp_pos _).le))
    (fun j => cap_tcbCh_measurable hPh v dep j)
    N_b
  have hB' : HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          ¬ DevSlowGood dep none knobs.devSlowCap stride win tol D
              (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((i + 1) * B - 1))
              (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
              (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((idx * sp.L_exit + 1 - span_blk) * B))
              (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((idx * sp.L_exit + sp.L_exit - 1) * B))
              (fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
              (fun q j => (unifiedWorld dep q).source.handed j)
              z_os ap.δ_cb sp (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * p_s
          + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ DevSlowGood dep none knobs.devSlowCap stride win tol D
              (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((i + 1) * B - 1))
              (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
              (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((idx * sp.L_exit + 1 - span_blk) * B))
              (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((idx * sp.L_exit + sp.L_exit - 1) * B))
              (fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
              (fun q j => (unifiedWorld dep q).source.handed j)
              z_os ap.δ_cb sp (unifiedFreezeHyper Ph v p) (b - 1)
            ∧ DevSlowGood dep none knobs.devSlowCap stride win tol D
              (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((i + 1) * B - 1))
              (fun q i => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep (i * B))
              (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((idx * sp.L_exit + 1 - span_blk) * B))
              (fun q idx => PathSample.captureAt (extractHyper q.1) (extractDyn q.2) dep
                ((idx * sp.L_exit + sp.L_exit - 1) * B))
              (fun q j => PathSample.capturePrePause (extractHyper q.1) (extractDyn q.2) dep j)
              (fun q j => (unifiedWorld dep q).source.handed j)
              z_os ap.δ_cb sp (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_s / (sp.L_exit : ℝ)) + 2)) := hB
  have hA' : HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          ¬ CapNoSlowGood dep knobs z_os ap (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
          + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)))
    ∧ HasMeasMajorant unifiedMeasure
      (fun p : UnifiedSpace H R =>
        ((((Finset.range N_b).filter fun b =>
          0 < b ∧ ¬ CapNoSlowGood dep knobs z_os ap (unifiedFreezeHyper Ph v p) (b - 1)
            ∧ CapNoSlowGood dep knobs z_os ap (unifiedFreezeHyper Ph v p) b).card : ℕ) : ℝ≥0∞))
      (ENNReal.ofReal ((N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2)) := hA
  have hpch0 : 0 ≤ p_ch := (devInstWinFailProb_bounds hva).1
  have hps0 : 0 ≤ p_s := (devInstSlowFailProb_bounds hvs).1
  have hkq0 : 0 ≤ komatsuTail ap.z_q := komatsuTail_nonneg ap.z_q
  have hcomb := and_bad_and_exit_hasMeasMajorant
    (by positivity) (by positivity) (by positivity) (by positivity) N_b hA' hB'
  have hle1 : (N_b : ℝ) * (komatsuTail ap.z_q + p_ch)
        + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)
        + ((N_b : ℝ) * p_s
          + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ))
      ≤ (N_b : ℝ) * (komatsuTail ap.z_q + p_ch + p_s)
        + (((devWinWarmChunks win ap + 1) * ap.L_blk : ℕ) : ℝ)
        + (((devSlowWarmChunks knobs.devSlowCap stride win sp + 1) * sp.L_exit : ℕ) : ℝ) := by
    linarith
  have hle2 : (N_b : ℝ) * (p_ch / (ap.L_blk : ℝ)) + 2 + ((N_b : ℝ) * (p_s / (sp.L_exit : ℝ)) + 2)
      ≤ (N_b : ℝ) * (p_ch / (ap.L_blk : ℝ) + p_s / (sp.L_exit : ℝ)) + 4 := by ring_nf; linarith
  refine ⟨(hcomb.1.mono fun p => ?_).le_bound (ENNReal.ofReal_le_ofReal hle1),
    (hcomb.2.mono fun p => ?_).le_bound (ENNReal.ofReal_le_ofReal hle2)⟩
  · exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞)) (congrArg Finset.card
      (Finset.filter_congr fun _ _ => Iff.rfl)))
  · exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞)) (congrArg Finset.card
      (Finset.filter_congr fun _ _ => Iff.rfl)))

end CaptureDevInst

end Unisono.Solutions.Adaptive.Unified
